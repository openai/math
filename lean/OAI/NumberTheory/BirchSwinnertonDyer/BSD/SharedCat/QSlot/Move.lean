module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend

/-!
# Moving between slots by a nonnegative fee

Moving with fee `d` is allowed exactly if each source defining cut,
plus `d`, vanishes on the target slot. Then the arrow of slots with
numerator just that fee exists, by descending; e.g. restriction,
multiplication, tail inclusion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat.QSlot

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Preadditive C] [HasCokernels C]
variable {F G : T ⥤ C} {d e x y z : T} {ps qs rs : List (Cut T)} {p q : Cut T}

structure Move (F : T ⥤ C) (ps qs : List (Cut T)) (d : T) : Prop where
  nonneg : 0 ≤ d
  kills : ∀ p ∈ ps, Killed (QSlot F qs) (p + ⟨d,nonneg⟩)

namespace Move

theorem le (h : Move F ps qs d) (hxy : x + d ≤ y) : x ≤ y :=
  le_trans (le_add_of_nonneg_right h.nonneg) hxy

theorem mono (h : Move F ps qs d) (hde : d ≤ e) : Move F ps qs e :=
  ⟨h.nonneg.trans hde, fun p hp => (h.kills p hp).mono
    (show p.val + d ≤ p.val + e from add_le_add_right hde _)⟩

@[simp]
theorem zero : Move F ps qs 0 ↔ Restr F ps qs :=
  ⟨fun h p hp => by simpa [show (⟨0,le_rfl⟩ : Cut T) = 0 from rfl] using h.kills p hp,
   fun h => ⟨le_rfl,fun p hp => by simpa [show (⟨0,le_rfl⟩ : Cut T) = 0 from rfl] using h p hp⟩⟩

theorem refl (F : T ⥤ C) (ps : List (Cut T)) : Move F ps ps 0 :=
  zero.mpr (.refl _ _)

theorem nil (hd : 0 ≤ d) : Move F [] qs d := ⟨hd,by simp⟩

def sat (h : Move F ps qs d) : Sat (QSlot F ps) (QSlot F qs) d :=
  descSat ps ((Sat.ofNat (π F qs)).relax h.nonneg) (by
    intro x y hxy p hp
    rw [Sat.relax_app,Sat.ofNat_app]
    unfold inc
    rw [(π ..).naturality_assoc, ← Functor.map_comp,
      (h.kills p hp).eq_zero _ (by
        change x - (p : T) + ((p : T) + d) ≤ y
        rwa [← add_assoc,sub_add_cancel]),comp_zero])

@[reassoc]
theorem π_sat (h : Move F ps qs d) (x y : T) (hxy) :
    (π F ps).app x ≫ h.sat.app x y hxy =
      (π F qs).app x ≫ (QSlot F qs).map (homOfLE (h.le hxy)) := by
  rw [sat, π_descSat]
  rfl

theorem killed (h : Move F ps qs d) (hk : Killed (QSlot F ps) p) :
    Killed (QSlot F qs) (p + ⟨d,h.nonneg⟩) := by
  intro y
  let x := y - ((p + ⟨d,h.nonneg⟩ : Cut T) : T)
  have h1 : x + d ≤ y := by
    dsimp [x]
    change y - ((p : T) + d) + d ≤ y
    rw [sub_add_eq_sub_sub, sub_add_cancel]
    exact sub_le_self _ p.prop
  have h2 : x + p + d ≤ y := by
    dsimp [x]
    change y - ((p : T) + d) + _ + _ ≤ y
    rw [add_assoc,sub_add_cancel]
  rw [← cancel_epi ((π F qs).app x), ← h.π_sat x y h1,
    ← h.sat.pre (homOfLE (le_add_of_nonneg_right p.prop)) h2,
    hk.eq_zero _ le_rfl, zero_comp,comp_zero,comp_zero]

theorem trans (h : Move F ps qs d) (k : Move F qs rs e) :
    Move F ps rs (d + e) :=
  ⟨add_nonneg h.nonneg k.nonneg, fun p hp => by
    simpa only [add_assoc] using! k.killed (h.kills p hp)⟩

@[simp]
theorem sat_zero (h : Move F ps qs 0) :
    h.sat = Sat.ofNat (res F ps qs (zero.mp h)) := by
  ext x y hxy
  rw [← cancel_epi ((π F ps).app x), π_sat, Sat.ofNat_app, π_res_app_assoc]

theorem sat_app (h : Move F ps qs d) (k : Move F ps qs e) (x y) (hxy) (hxy') :
    h.sat.app x y hxy = k.sat.app x y hxy' := by
  rw [← cancel_epi ((π F ps).app x), π_sat, π_sat]

@[simp]
theorem sat_refl (h : Move F ps ps d) (x y) (hxy) :
    h.sat.app x y hxy = (QSlot F ps).map (homOfLE (h.le hxy)) := by
  rw [← cancel_epi ((π F ps).app x), π_sat]

@[simp]
theorem sat_comp (h : Move F ps qs d) (k : Move F qs rs e) :
    h.sat.comp k.sat = (h.trans k).sat := by
  ext x z hxz
  rw [Sat.comp_app', ← cancel_epi ((π F ps).app x), π_sat, π_sat_assoc,
    Sat.pre, π_sat]

@[reassoc]
theorem res_sat (h : Move F ps qs d) (hf : Restr F rs ps)
    (hg : Restr F rs qs) (x y) (hxy) :
    (res F rs ps hf).app x ≫ h.sat.app x y hxy =
      (res F rs qs hg).app x ≫ (QSlot F qs).map (homOfLE (h.le hxy)) := by
  rw [← cancel_epi ((π F rs).app x)]
  simp [π_sat]

@[reassoc]
theorem sat_descend {d' : T} (h : Move F ps qs d) (k : Move G ps qs d')
    (f : Sat (QSlot F rs) (QSlot G rs) e)
    (hf : Restr F rs ps) (hg : Restr G rs ps)
    (hf' : Restr F rs qs) (hg' : Restr G rs qs)
    (x y y' z : T) (hxy hyz hxy' hy'z) :
    h.sat.app x y hxy ≫ (f.descend hf' hg').app y z hyz =
      (f.descend hf hg).app x y' hxy' ≫ k.sat.app y' z hy'z := by
  rw [← cancel_epi ((res F rs ps hf).app x), h.res_sat_assoc hf hf',
    Sat.pre, Sat.res_descend, Sat.res_descend_assoc, k.res_sat hg hg',
    ← (res ..).naturality, Sat.post_assoc]

@[reassoc]
theorem sat_qslot {d' : T} (h : Move F ps qs d) (k : Move G ps qs d')
    (f : Sat F G e)
    (x y y' z : T) (hxy hyz hxy' hy'z) :
    h.sat.app x y hxy ≫ (f.qslot qs).app y z hyz =
      (f.qslot ps).app x y' hxy' ≫ k.sat.app y' z hy'z := by
  rw [← cancel_epi ((π F ps).app x), π_sat_assoc, Sat.pre, Sat.π_qslot,
    Sat.π_qslot_assoc, π_sat, ← (π ..).naturality, Sat.post_assoc]


theorem add_mem (h : Move F ps qs d) (hsub : rs ⊆ qs)
    {ps'} (hps : ps' ⊆ ps ++ rs) : Move F ps' qs d :=
  ⟨h.nonneg, fun p hp =>
    (List.mem_append.mp (hps hp)).elim (h.kills p)
      (fun hp => (QSlot.killed F (hsub hp)).mono (le_add_of_nonneg_right h.nonneg : (p : T) ≤ _))⟩

theorem append (h : Move F ps qs d) (rs : List (Cut T)) :
    Move F (ps ++ rs) (qs ++ rs) d := by
  have h' : Move F ps (qs ++ rs) d := by
    simpa using h.trans (zero.mpr (killed_of_subset _ (List.subset_append_left qs rs)))
  exact h'.add_mem (List.subset_append_right ..) (by exact fun _ => id)

end Move

/-- Vertical step between slots. -/
def Step (F : T ⥤ C) (x : T) (ps : List (Cut T)) (y : T) (qs : List (Cut T)) : Prop :=
  Move F ps qs (y-x)

namespace Step

theorem move (h : Step F x ps y qs) : Move F ps qs (y-x) := h

theorem le (h : Step F x ps y qs) : x ≤ y := sub_nonneg.mp h.move.nonneg

theorem ofMove (h : Move F ps qs d) (hxy : x + d ≤ y) : Step F x ps y qs :=
  h.mono (le_sub_iff_add_le'.mpr hxy)

theorem inc (hxy : x ≤ y) : Step F x ps y ps :=
  ofMove (.refl _ _) (by simpa)

theorem refl (F : T ⥤ C) (x ps) : Step F x ps x ps := inc le_rfl

@[simp]
theorem self : Step F x ps x qs ↔ Restr F ps qs := by simp [Step]

theorem trans (h : Step F x ps y qs) (k : Step F y qs z rs) : Step F x ps z rs :=
  ofMove (h.move.trans k.move) (by rw [← add_assoc,add_sub_cancel,add_sub_cancel])

theorem append (h : Step F x ps y qs) (rs) : Step F x (ps ++ rs) y (qs ++ rs) :=
  h.move.append rs

theorem shift (h : Step F x ps y qs) {x' y' : T}
    (hxy : y - x ≤ y' - x') : Step F x' ps y' qs :=
  h.move.mono hxy

def hom (h : Step F x ps y qs) : (QSlot F ps).obj x ⟶ (QSlot F qs).obj y :=
  h.move.sat.app x y (add_sub_cancel ..).le

@[reassoc]
theorem π_hom (h : Step F x ps y qs) :
    (π F ps).app x ≫ h.hom =
      (π F qs).app x ≫ (QSlot F qs).map (homOfLE h.le) :=
  h.move.π_sat ..

theorem hom_eq_res (h : Step F x ps x qs) :
    h.hom = (res F ps qs (self.mp h)).app x := by
  rw [← cancel_epi ((π F ps).app x), π_hom, π_res_app]
  simp

theorem hom_eq_map (h : Step F x ps y ps) :
    h.hom = (QSlot F ps).map (homOfLE h.le) := Move.sat_refl ..

@[simp]
theorem hom_id (h : Step F x ps x ps) : h.hom = 𝟙 _ := by simp [hom_eq_map]

@[reassoc (attr := simp)]
theorem hom_trans (h : Step F x ps y qs) (k : Step F y qs z rs) :
    h.hom ≫ k.hom = (h.trans k).hom := by
  rw [← cancel_epi ((π F ps).app x)]
  unfold hom
  rw [Move.π_sat_assoc, Sat.pre, Move.π_sat, Move.π_sat]


theorem hom_eq_zero (h : Step F x ps y qs)
    (hk : Killed (QSlot F qs) p) (hxy : x + p ≤ y) :
    h.hom = 0 := by
  rw [← cancel_epi ((π F ps).app x), π_hom, hk.eq_zero _ hxy, comp_zero, comp_zero]

theorem isIso (h : Step F x ps y qs) (k : Step F y qs x ps) :
    IsIso h.hom := ⟨k.hom, by simp, by simp⟩

@[reassoc]
theorem hom_descend {w : T} (h : Step F x ps y qs) (k : Step G z ps w qs)
    (f : Sat (QSlot F rs) (QSlot G rs) e)
    (hf : Restr F rs ps) (hg : Restr G rs ps)
    (hf' : Restr F rs qs) (hg' : Restr G rs qs)
    (hyw hxz) :
    h.hom ≫ (f.descend hf' hg').app y w hyw =
      (f.descend hf hg).app x z hxz ≫ k.hom :=
  h.move.sat_descend k.move ..

@[reassoc]
theorem hom_qslot {w : T} (h : Step F x ps y qs) (k : Step G z ps w qs)
    (f : Sat F G e) (hyw hxz) :
    h.hom ≫ (f.qslot qs).app y w hyw =
      (f.qslot ps).app x z hxz ≫ k.hom :=
  h.move.sat_qslot k.move ..

end Step
end BSD.SharedCat.QSlot

end OAI.NumberTheory.BirchSwinnertonDyer
