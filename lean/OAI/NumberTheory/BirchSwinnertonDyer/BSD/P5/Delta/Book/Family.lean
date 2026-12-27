module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Book.Gauge
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# The augmented family cube, translation kernel

Before imposing the simultaneous translation law, all families form
a cube K with empty face the reference box. Form the endomorphism δ
imposing that law, split epic at every nonempty face by finite-coordinate
recursion. Recover the formal-face cube as the kernel in positive
degrees.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section
open CategoryTheory Limits

variable {ι : Type} [DecidableEq ι] {k : Schedule ι}
variable {C : Type*} [Category* C] [Preadditive C]

namespace Book
variable [HasLimitsOfSize.{0,0} C]
variable {L : Ledger k C} {t : Track k} {F : Finset ℕ ⥤ C}
    (b : Book L t F) {I J : Finset ℕ} {S T : Venue k} {m m' : ι → ℤ}

variable {X : C}

def Families (I : Finset ℕ) : C := ∏ᶜ fun _ : t.face I → ℤ => b.B I

def coord (I) (m : ι → ℤ) : b.Families I ⟶ b.B I :=
  Pi.π (fun _ : t.face I → ℤ => b.B I) (fun i => m i)

lemma coord_eq (h : ∀ i ∈ t.face I, m i = m' i) :
    b.coord I m = b.coord I m' :=
  congrArg (Pi.π _) (funext fun i => h _ i.property)

def full (z : t.face I → ℤ) (i : ι) : ℤ :=
  if h : i ∈ t.face I then z ⟨i,h⟩ else 0

lemma coord_ext {f g : X ⟶ b.Families I}
    (h : ∀ m, f ≫ b.coord I m = g ≫ b.coord I m) : f = g := by
  refine Pi.hom_ext f g fun z => ?_
  have e : (fun i : t.face I => full z i) = z := funext fun i => _root_.dite_eq_left i.property
  simpa only [coord,e] using! h (full z)

def pack (x : (ι → ℤ) → (X ⟶ b.B I)) : X ⟶ b.Families I :=
  Pi.lift (f := fun _ : t.face I → ℤ => b.B I) (fun z => x (full z))

@[reassoc]
lemma pack_coord (x : (ι → ℤ) → (X ⟶ b.B I)) (m)
    (h : ∀ m' : ι → ℤ, (∀ i ∈ t.face I, m' i = m i) → x m' = x m) :
    b.pack x ≫ b.coord I m = x m :=
  (Pi.lift_comp_π (f := fun _ : t.face I → ℤ => b.B I) _ _).trans (h _ (fun _ hi => _root_.dite_eq_left hi))

def up (s : I ⊆ J) : b.Families I ⟶ b.Families J :=
  b.pack (fun m => b.coord I m ≫ b.send s)

@[reassoc]
lemma up_coord (s : I ⊆ J) (m) :
    b.up s ≫ b.coord J m = b.coord I m ≫ b.send s :=
  b.pack_coord _ _ (fun _ h => by rw [b.coord_eq (fun i hi => h i (t.sub s hi))])

/-- The cube without the translation law, augmented. -/
abbrev K : Finset ℕ ⥤ C where
  obj := b.Families
  map f := b.up (leOfHom f)
  map_id _ := b.coord_ext fun _ => by rw [up_coord,b.send_refl,Category.comp_id,Category.id_comp]
  map_comp _ _ := b.coord_ext fun _ => by
    rw [up_coord,Category.assoc,up_coord,up_coord_assoc,send_trans]

@[reassoc]
lemma K_map_coord (f : I ⟶ J) (m) :
    b.K.map f ≫ b.coord J m = b.coord I m ≫ b.send (leOfHom f) :=
  b.up_coord _ m

abbrev pad (t : Track k) (I : Finset ℕ) (m : ι → ℤ) : ι → ℤ :=
  full (fun i : t.face I => m i)

def down (s : I ⊆ J) : b.Families J ⟶ b.Families I :=
  b.pack (fun m => b.coord J (pad t I m) ≫ b.pull s)

@[reassoc]
lemma down_coord (s : I ⊆ J) (m) :
    b.down s ≫ b.coord I m = b.coord J (pad t I m) ≫ b.pull s :=
  b.pack_coord _ _ (fun _ h => by unfold pad; rw [funext (fun i : t.face I => h i i.property)])

@[reassoc]
lemma up_down (s : I ⊆ J) : b.up s ≫ b.down s = 𝟙 _ :=
  b.coord_ext fun _ => by
    rw [Category.assoc,down_coord,up_coord_assoc,send_pull,Category.comp_id,Category.id_comp]
    exact b.coord_eq (fun _ h => _root_.dite_eq_left h)

@[reassoc]
lemma down_up {I' J' : Finset ℕ} (s : I ⊆ J) (s' : I' ⊆ J')
    (u : I ⊆ I') (w : J ⊆ J') (e : J ∩ I' ⊆ I) :
    b.down s ≫ b.up u = b.up w ≫ b.down s' :=
  b.coord_ext fun m => by
    rw [Category.assoc,Category.assoc,down_coord,up_coord,down_coord_assoc,up_coord_assoc,
      b.mixed s s' u w e]
    congr 1
    refine b.coord_eq fun i hi => ?_
    by_cases h : i ∈ t.face I'
    · have g : i ∈ t.face I := t.sub e (by
        rw [Track.face,Finset.map_inter]; exact Finset.mem_inter.mpr ⟨hi,h⟩)
      simp [pad,full,h,g]
    · have g : i ∉ t.face I := fun hi => h (t.sub u hi)
      simp [pad,full,h,g]

/-! ### Translation -/

def roll (I) (w : ℤ) : b.Families I ⟶ b.Families I :=
  b.pack (fun m => b.coord I (fun i => m i - w) ≫ b.rot I w)

@[reassoc]
lemma roll_coord (I w m) :
    b.roll I w ≫ b.coord I m = b.coord I (fun i => m i - w) ≫ b.rot I w := by
  refine b.pack_coord _ _ (fun m' h => ?_)
  congr 1
  refine b.coord_eq (fun i hi => ?_)
  rw [h i hi]

def rolls (I) : Rotation (b.Families I) where
  rot := b.roll I
  rot_zero := b.coord_ext (fun _ => by simp [roll_coord])
  rot_add u v := b.coord_ext fun m => by
    rw [roll_coord,Category.assoc,roll_coord,roll_coord_assoc,rot_rot]
    rw [show (fun i => m i - v - u) = (fun i => m i - (u+v)) from funext fun i => by omega]

instance (I w) : IsIso (b.roll I w) :=
  inferInstanceAs (IsIso ((b.rolls I).rot w))

def shift (w : ℤ) : b.K ⟶ b.K where
  app I := b.roll I w
  naturality _ _ f := by
    change b.up (leOfHom f) ≫ _ = _ ≫ b.up (leOfHom f)
    refine b.coord_ext fun _ => ?_
    rw [Category.assoc,Category.assoc,roll_coord,up_coord,up_coord_assoc,roll_coord_assoc,rot_send]

def delta : b.K ⟶ b.K := 𝟙 b.K - b.shift 1

def diff (I) : b.Families I ⟶ b.Families I := 𝟙 _ - b.roll I 1

lemma delta_app (I) : b.delta.app I = b.diff I := rfl

lemma comp_diff (g : X ⟶ b.Families I) :
    g ≫ b.diff I = 0 ↔ g = g ≫ b.roll I 1 := by
  rw [diff, Preadditive.comp_sub, Category.comp_id, sub_eq_zero]

lemma translates (g : X ⟶ b.Families I) (h : g ≫ b.diff I = 0) :
    b.Translates (fun m => g ≫ b.coord I m) := by
  intro m m' w e
  have inv : g = g ≫ b.roll I w :=
    let R : Rotation X := ⟨fun _ => 𝟙 X,rfl,by simp⟩
    (Category.id_comp g).symm.trans (R.commute (b.rolls I) g
      ((Category.id_comp g).trans ((b.comp_diff g).mp h)) w)
  conv_rhs => rw [inv]
  dsimp only
  rw [Category.assoc,Category.assoc,roll_coord,
    b.coord_eq (m:=m) (m':=fun i => m' i - w) (fun i hi => by rw [e i hi]; omega)]

/-! ### The formal-face cube in positive degrees is the kernel -/

def inject (I) : F.obj I ⟶ b.Families I :=
  b.pack (b.read I)

@[reassoc]
lemma inject_coord (I m) : b.inject I ≫ b.coord I m = b.read I m := by
  refine b.pack_coord _ _ (fun m' h => ?_)
  have e : t.Shift I m' m 0 := fun i hi => by rw [h i hi,add_zero]
  simpa using b.read_shift e

instance (I) : Mono (b.inject I) where
  right_cancellation := by
    intro X f g e
    refine b.read_ext (fun m => ?_)
    rw [← b.inject_coord, ← Category.assoc,e, Category.assoc]

def inclusion : F ⟶ b.K where
  app := b.inject
  naturality I J f := by
    change _ ≫ b.inject J = b.inject I ≫ b.up (leOfHom f)
    refine b.coord_ext fun m => ?_
    rw [Category.assoc,Category.assoc,up_coord,inject_coord,inject_coord_assoc]
    exact (b.read_send (leOfHom f) m).symm

instance (I) : Mono (b.inclusion.app I) :=
  inferInstanceAs (Mono (b.inject I))

lemma inj_delta : b.inclusion ≫ b.delta = 0 := by
  ext I
  change b.inject I ≫ b.diff I = 0
  rw [comp_diff]
  refine b.coord_ext fun m => ?_
  rw [Category.assoc,inject_coord,roll_coord,inject_coord_assoc,
    b.read_shift (show t.Shift I (fun i => m i - 1) m 1 from fun _ _ => (sub_add_cancel _ _).symm)]

lemma lift_diff (hI : I.Nonempty) (g : X ⟶ b.Families I) (h : g ≫ b.diff I = 0) :
    ∃ f, f ≫ b.inject I = g := by
  obtain ⟨f,hf⟩ := b.write_family hI (b.translates g h)
  exact ⟨f, b.coord_ext fun _ => by rw [Category.assoc,inject_coord,hf]⟩

/-! ### Translation recursion on a nonempty face -/

omit [HasLimitsOfSize.{0,0} C] in
private lemma primitive (u : X ⟶ X) [IsIso u] :
    ∃ p : ℤ → (X ⟶ X), p 0 = 0 ∧ ∀ z, p z = 𝟙 X + p (z-1) ≫ u := by
  let p (z : ℤ) : X ⟶ X :=
    Int.inductionOn' z 0 0 (fun _ _ f => 𝟙 X + f ≫ u) (fun _ _ f => (f - 𝟙 X) ≫ inv u)
  refine ⟨p, Int.inductionOn'_self, fun z => ?_⟩
  rcases le_or_gt z 0 with h|h
  · have : p (z-1) = (p z - 𝟙 X) ≫ inv u := by
      unfold p
      rw [Int.inductionOn'_sub_one h]
    rw [this,Category.assoc,IsIso.inv_hom_id,Category.comp_id,add_sub_cancel]
  · obtain ⟨w,rfl⟩ : ∃ w, z=w+1 := ⟨z-1, by omega⟩
    rw [add_sub_cancel_right]
    unfold p
    rw [Int.inductionOn'_add_one (show 0 ≤ w by omega)]

lemma section_at (i : ι) (hi : i ∈ t.face I) :
    ∃ s, s ≫ b.delta.app I = 𝟙 _ ∧ ∀ m : ι → ℤ, m i = 0 → s ≫ b.coord I m = 0 := by
  obtain ⟨p,h0,hp⟩ := primitive (b.roll I 1)
  let s := b.pack (fun m => p (m i) ≫ b.coord I m)
  have hs (m) : s ≫ b.coord I m = p (m i) ≫ b.coord I m :=
    b.pack_coord _ _ (fun _ h => by rw [h i hi,b.coord_eq h])
  refine ⟨s, ?_, fun m hm => by rw [hs,hm,h0,zero_comp]⟩
  change s ≫ b.diff I = _
  rw [diff, Preadditive.comp_sub, Category.comp_id, sub_eq_iff_eq_add]
  refine b.coord_ext fun m => ?_
  rw [Preadditive.add_comp,hs,hp (m i),Preadditive.add_comp]
  rw [Category.assoc,Category.assoc,roll_coord,← Category.assoc s,hs,Category.assoc]

/-! ### The empty face -/

lemma coord_empty (m) : b.coord ∅ m = b.coord ∅ 0 :=
  b.coord_eq (by simp [Track.face])

instance : IsIso (b.coord ∅ 0) :=
  let f := b.pack (fun _ => 𝟙 (b.B ∅))
  have e (m) : f ≫ b.coord ∅ m = 𝟙 _ := b.pack_coord _ _ (fun _ _ => rfl)
  ⟨f, b.coord_ext fun _ => by
    rw [Category.assoc,e,Category.comp_id,Category.id_comp]
    exact (b.coord_empty _).symm,
   e 0⟩

def base : b.K.obj ∅ ⟶ L.seat (Desk.reference k) :=
  b.coord ∅ 0 ≫ b.ref

instance : IsIso b.base :=
  inferInstanceAs (IsIso (b.coord ∅ 0 ≫ b.ref))

@[reassoc]
lemma delta_base : b.delta.app ∅ ≫ b.base =
    b.base ≫ (𝟙 _ - b.P.rot (Desk.reference k) 1) := by
  change b.diff ∅ ≫ _ = _
  rw [base,diff,Preadditive.sub_comp, Preadditive.comp_sub,Category.id_comp,
    Category.comp_id,roll_coord_assoc,rot_ref,Category.assoc,
    b.coord_empty (fun i => (0 : ι → ℤ) i - 1)]

/-! ### Equivariance -/

namespace Op

variable {b} (o : b.Op)

def stage (I) : b.Families I ⟶ b.Families I :=
  b.pack (fun m => b.coord I m ≫ o.act I)

@[reassoc]
lemma stage_coord (I m) :
    o.stage I ≫ b.coord I m = b.coord I m ≫ o.act I :=
  b.pack_coord _ _ (fun _ h => by rw [b.coord_eq h])

def onK : b.K ⟶ b.K where
  app := o.stage
  naturality I J f := by
    refine b.coord_ext fun m => ?_
    rw [Category.assoc,Category.assoc,b.K_map_coord f,stage_coord,b.K_map_coord_assoc f,
      stage_coord_assoc,o.act_send (leOfHom f)]

@[reassoc]
lemma inclusion_comm : b.inclusion ≫ o.onK = o.β ≫ b.inclusion := by
  ext I
  change b.inject I ≫ o.stage I = o.β.app I ≫ b.inject I
  refine b.coord_ext fun m => ?_
  rw [Category.assoc,Category.assoc,stage_coord,inject_coord,inject_coord_assoc,o.read_act]

@[reassoc]
lemma delta_comm : b.delta ≫ o.onK = o.onK ≫ b.delta := by
  ext I
  change b.diff I ≫ o.stage I = o.stage I ≫ b.diff I
  rw [diff,Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id]
  congr 1
  refine b.coord_ext fun m => ?_
  rw [Category.assoc,Category.assoc,stage_coord,roll_coord,roll_coord_assoc,
    stage_coord_assoc,o.act_rot]

@[reassoc]
lemma onK_base : o.onK.app ∅ ≫ b.base = b.base ≫ o.α.seat (Desk.reference k) := by
  change o.stage ∅ ≫ _ = _
  rw [base,stage_coord_assoc,o.act_ref,Category.assoc]

end Op

lemma delta_section (hI : I.Nonempty) :
    ∃ s, s ≫ b.delta.app I = 𝟙 _ ∧ s ≫ b.coord I 0 = 0 ∧
      ∀ o : b.Op, s ≫ o.onK.app I = o.onK.app I ≫ s := by
  obtain ⟨i,hi⟩ : (t.face I).Nonempty := hI.map
  obtain ⟨s,fac,h0⟩ := b.section_at i hi
  refine ⟨s, fac, h0 0 rfl, fun o => ?_⟩
  rw [← sub_eq_zero]
  have e : o.onK.app I ≫ b.delta.app I = b.delta.app I ≫ o.onK.app I :=
    congrArg (fun η => η.app I) o.delta_comm.symm
  let g := s ≫ o.onK.app I - o.onK.app I ≫ s
  have d : g ≫ b.delta.app I = 0 := by
    unfold g
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, fac, Category.comp_id,
      e, ← Category.assoc, fac, Category.id_comp, sub_self]
  have z (m : ι → ℤ) (hm : m i = 0) : g ≫ b.coord I m = 0 := by
    change (s ≫ o.stage I - o.stage I ≫ s) ≫ _ = _
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, h0 m hm, comp_zero,
      o.stage_coord, ← Category.assoc, h0 m hm, zero_comp, sub_self]
  refine b.coord_ext fun m => ?_
  have shift : t.Shift I (fun j => m j - m i) m (m i) :=
    fun _ _ => (sub_add_cancel _ _).symm
  refine (b.translates g d shift).symm.trans ?_
  dsimp only
  rw [z (fun j => m j - m i) (sub_self _), zero_comp, zero_comp]

end Book

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
