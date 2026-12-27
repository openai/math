module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotDefs

/-! # Basic quotient-slot calculus

We rely throughout on the pointwise universal property of `π F ps`. To prove that
maps out of a QSlot agree, one may use either
`rw [← cancel_epi (π F ps)]` for transformations, or
`rw [← cancel_epi ((π F ps).app _)]` for maps at a particular grade.
Here `desc` means descending when a map kills the increases; `down`,
descending automatically when the target is killed by those increases.
We provide functoriality, comparison between nested quotients and quotients
for different lists, etc., with simp lemmas on precomposition with `π`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.SharedCat

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G H K : T ⥤ C} {d e : T}
variable {x y z : T} {ps qs : List (Cut T)} {p q : Cut T} {A B : C}

namespace QSlot
open scoped Cut

/-- A regular cut implies monicity of any smaller increase. -/
lemma Reg.mono_map (hp : Reg F p) (f : x ⟶ y) (h : y ≤ x + p) :
    Mono (F.map f) := by
  have hm (z : T) (hz : x + p = z) (g : y ⟶ z) :
      Mono (F.map (f ≫ g)) := by
    have hx : x = z - p := (eq_sub_iff_add_eq.mpr hz)
    subst x
    exact hp z
  have := hm _ rfl (homOfLE h)
  rw [F.map_comp] at this
  exact mono_of_mono (F.map f) (F.map (homOfLE h))

lemma Reg.of_le (hp : Reg F p) (hq : q ≤ p) : Reg F q := by
  intro x
  apply hp.mono_map
  rw [← sub_le_iff_le_add']
  simpa using (show q.val ≤ p.val from hq)

lemma reg_zero (F : T ⥤ C) : Reg F 0 := by
  intro x
  unfold inc
  have h : (x : T) - ((0 : Cut T) : T) = x := sub_zero x
  have := isIso_homOfLE h
  infer_instance

lemma Reg.add (hp : Reg F p) (hq : Reg F q) : Reg F (p + q) := by
  intro x
  have h : x - ((p + q : Cut T) : T) ≤ x - q :=
    sub_le_sub_left (le_add_of_nonneg_left p.2) _
  have := hp.mono_map (homOfLE h) (by
    change _ ≤ x - ((p : T) + q) + p
    rw [add_comm (p : T), ← sub_sub, sub_add_cancel])
  have := hq x
  convert (inferInstance : Mono (F.map (homOfLE h) ≫ inc F q x)) using 1
  rw [← F.map_comp]
  rfl

lemma reg_add_iff : Reg F (p + q) ↔ Reg F p ∧ Reg F q :=
  ⟨fun h => ⟨h.of_le le_self_add, h.of_le le_add_self⟩,
    fun h => h.1.add h.2⟩

lemma Reg.of_mono (hp : Reg G p) (f : F ⟶ G) [∀ x, Mono (f.app x)] :
    Reg F p := by
  intro x
  have := hp x
  have hm : Mono (inc F p x ≫ f.app x) := by
    rw [f.naturality]
    change Mono (_ ≫ inc G p x)
    infer_instance
  exact mono_of_mono _ (f.app x)

lemma Reg.of_iso (hp : Reg F p) (e : F ≅ G) : Reg G p :=
  hp.of_mono e.inv

variable [HasZeroMorphisms C]

@[reassoc]
lemma Killed.eq_zero (hp : Killed F p) (f : x ⟶ y) (h : x + p ≤ y) : F.map f = 0 := by
  have hx : x ≤ y - p := le_sub_iff_add_le.mpr h
  have e : F.map f = F.map (homOfLE hx) ≫ inc F p y := F.map_comp _ _
  rw [e, hp, comp_zero]

lemma Killed.mono (hp : Killed F p) (hq : p ≤ q) : Killed F q := by
  intro x
  apply hp.eq_zero
  rw [← le_sub_iff_add_le]
  exact sub_le_sub_left (show (p : T) ≤ q from hq) _

lemma Killed.of_epi (hp : Killed F p) (f : F ⟶ G) [∀ x, Epi (f.app x)] :
    Killed G p := by
  intro x
  rw [← cancel_epi (f.app _), ← f.naturality]
  change inc F p x ≫ _ = _
  rw [hp x, zero_comp, comp_zero]

lemma Killed.of_mono (hp : Killed G p) (f : F ⟶ G) [∀ x, Mono (f.app x)] :
    Killed F p := by
  intro x
  rw [← cancel_mono (f.app _), f.naturality]
  change _ ≫ inc G p x = _
  rw [hp x, zero_comp, comp_zero]

lemma Killed.of_iso (hp : Killed F p) (e : F ≅ G) : Killed G p :=
  hp.of_epi e.hom

@[reassoc]
lemma Killed.comp_zero (hp : Killed G p) (f : Sat F G d) (x y : T) (h) :
    inc F p x ≫ f.app x y h = 0 := by
  have h' : x - p + d ≤ y - p := by
    rw [sub_add_eq_add_sub]
    exact sub_le_sub_right h _
  rw [f.pre, ← f.post h' (homOfLE <| sub_le_self _ p.2)]
  change _ ≫ inc G p y = _
  rw [hp y, CategoryTheory.Limits.comp_zero]

@[reassoc]
lemma Kills.comp_zero {f : F.obj y ⟶ B} (hf : Kills F ps f)
    (g : x ⟶ y) (hp : p ∈ ps) (h : x + p ≤ y) :
    F.map g ≫ f = 0 := by
  have hx : x ≤ y - p := le_sub_iff_add_le.mpr h
  have e : F.map g = F.map (homOfLE hx) ≫ inc F p y := F.map_comp _ _
  rw [e, Category.assoc, hf p hp, CategoryTheory.Limits.comp_zero]

def IsProjection.desc {a : F.obj x ⟶ A} (ha : IsProjection F ps a)
    (f : F.obj x ⟶ B) (hf : Kills F ps f) : A ⟶ B :=
  (ha.factors f hf).choose

@[reassoc (attr := simp)]
lemma IsProjection.fac {a : F.obj x ⟶ A} (ha : IsProjection F ps a)
    (f : F.obj x ⟶ B) (hf : Kills F ps f) : a ≫ ha.desc f hf = f :=
  (ha.factors f hf).choose_spec

namespace IsQuotient

variable {a : F ⟶ G}

def descSat (ha : IsQuotient F ps a) (f : Sat F H d)
    (hf : ∀ x y h, Kills F ps (f.app x y h)) : Sat G H d where
  app x y h := (ha x).desc _ (hf x y h)
  pre {x _ _} _ _ := by
    have := (ha x).epi
    rw [← cancel_epi (a.app x), ← a.naturality_assoc, IsProjection.fac,
      IsProjection.fac, f.pre]
  post {x _ _} _ _ := by
    have := (ha x).epi
    rw [← cancel_epi (a.app x), IsProjection.fac_assoc, IsProjection.fac, f.post]

@[reassoc (attr := simp)]
lemma fac_descSat (ha : IsQuotient F ps a) (f : Sat F H d) (hf)
    (x y : T) (h) : a.app x ≫ (ha.descSat f hf).app x y h = f.app x y h :=
  (ha x).fac _ (hf _ _ _)

def descNat (ha : IsQuotient F ps a) (f : F ⟶ H)
    (hf : ∀ x, Kills F ps (f.app x)) : G ⟶ H where
  app x := (ha x).desc _ (hf x)
  naturality x _ _ := by
    have := (ha x).epi
    rw [← cancel_epi (a.app x), ← a.naturality_assoc, IsProjection.fac,
      IsProjection.fac_assoc, f.naturality]

@[reassoc (attr := simp)]
lemma fac_descNat_app (ha : IsQuotient F ps a) (f : F ⟶ H) (hf) (x : T) :
    a.app x ≫ (ha.descNat f hf).app x = f.app x :=
  (ha x).fac _ (hf x)

@[reassoc (attr := simp)]
lemma fac_descNat (ha : IsQuotient F ps a) (f : F ⟶ H) (hf) :
    a ≫ ha.descNat f hf = f := by
  ext
  simp

def iso {b : F ⟶ H} (ha : IsQuotient F ps a) (hb : IsQuotient F ps b) : G ≅ H where
  hom := ha.descNat b hb.kills
  inv := hb.descNat a ha.kills
  hom_inv_id := by
    have := ha.epi
    rw [← cancel_epi a, fac_descNat_assoc, fac_descNat, Category.comp_id]
  inv_hom_id := by
    have := hb.epi
    rw [← cancel_epi b, fac_descNat_assoc, fac_descNat, Category.comp_id]

section

variable {b : F ⟶ H} (ha : IsQuotient F ps a) (hb : IsQuotient F ps b)


@[reassoc (attr := simp)]
lemma fac_iso_hom_app (x : T) :
    a.app x ≫ (ha.iso hb).hom.app x = b.app x :=
  ha.fac_descNat_app _ hb.kills x

@[reassoc (attr := simp)]
lemma fac_iso_hom :
    a ≫ (ha.iso hb).hom = b := by
  ext
  simp

@[reassoc (attr := simp)]
lemma fac_iso_inv_app (x : T) :
    b.app x ≫ (ha.iso hb).inv.app x = a.app x :=
  hb.fac_descNat_app _ ha.kills x

@[reassoc (attr := simp)]
lemma fac_iso_inv :
    b ≫ (ha.iso hb).inv = a := by
  ext
  simp

end

end IsQuotient

variable [HasCokernels C]

/-- Descend a morphism via the quotient. -/
def desc (F : T ⥤ C) (ps : List (Cut T)) {x : T} (f : F.obj x ⟶ B) (hf : Kills F ps f) :
    (QSlot F ps).obj x ⟶ B :=
  (π_isProjection ..).desc _ hf

@[reassoc (attr := simp)]
lemma π_desc (F : T ⥤ C) (ps : List (Cut T)) {x : T} (f : F.obj x ⟶ B) (hf) :
    (π F ps).app x ≫ desc F ps f hf = f :=
  (π_isProjection ..).fac _ hf

/-- Descend a natural transformation via the quotient. -/
def descNat (ps : List (Cut T)) (f : F ⟶ G) (hf : ∀ x, Kills F ps (f.app x)) :
    QSlot F ps ⟶ G :=
  (π_isQuotient _ _).descNat _ hf

@[reassoc (attr := simp)]
lemma π_descNat_app (ps : List (Cut T)) (f : F ⟶ G) (hf) (x : T) :
    (π F ps).app x ≫ (descNat ps f hf).app x = f.app x :=
  (π_isQuotient _ _).fac_descNat_app _ hf x

@[reassoc (attr := simp)]
lemma π_descNat (ps : List (Cut T)) (f : F ⟶ G) (hf) :
    (π F ps) ≫ (descNat ps f hf) = f := by
  ext
  simp

/-- Descend a Sat via the quotient. -/
def descSat (ps : List (Cut T)) (f : Sat F G d)
    (hf : ∀ x y h, Kills F ps (f.app x y h)) : Sat (QSlot F ps) G d :=
  (π_isQuotient _ _).descSat _ hf

@[reassoc (attr := simp)]
lemma π_descSat (ps : List (Cut T)) (f : Sat F G d) (hf)
    (x y : T) (h) :
    (π F ps).app x ≫ (descSat ps f hf).app x y h = f.app x y h :=
  (π_isQuotient _ _).fac_descSat _ hf _ _ _

/-- Descent since the target is killed. -/
def down (ps : List (Cut T)) (f : F ⟶ G) (h : ∀ p ∈ ps, Killed G p) :
    QSlot F ps ⟶ G :=
  descNat ps f fun x p hp => by
    rw [f.naturality]
    change _ ≫ inc G p x = _
    rw [h p hp x, comp_zero]

@[reassoc (attr := simp)]
lemma π_down_app (ps : List (Cut T)) (f : F ⟶ G) (h) (x : T) :
    (π F ps).app x ≫ (down ps f h).app x = f.app x :=
  by simp [down]

@[reassoc (attr := simp)]
lemma π_down (ps : List (Cut T)) (f : F ⟶ G) (h) :
    (π F ps) ≫ (down ps f h) = f := by
  ext
  simp

/-- Descent since the target is killed. -/
def downSat (ps : List (Cut T)) (f : Sat F G d) (h : ∀ p ∈ ps, Killed G p) :
    Sat (QSlot F ps) G d :=
  descSat ps f fun _ _ _ p hp => (h p hp).comp_zero f ..

@[reassoc (attr := simp)]
lemma π_downSat (ps : List (Cut T)) (f : Sat F G d) (h)
    (x y : T) (hle) :
    (π F ps).app x ≫ (downSat ps f h).app x y hle = f.app x y hle := by
  simp [downSat]

lemma killed_of_subset (F : T ⥤ C) (h : ps ⊆ qs) :
    ∀ p ∈ ps, Killed (QSlot F qs) p :=
  fun _ hp => killed _ (h hp)

/-- Restriction from one quotient slot to another. -/
def res (F : T ⥤ C) (ps qs : List (Cut T)) (h : ∀ p ∈ ps, Killed (QSlot F qs) p) :
    QSlot F ps ⟶ QSlot F qs :=
  down ps (π F qs) h

@[reassoc (attr := simp)]
lemma π_res_app (F : T ⥤ C) (ps qs : List (Cut T)) (h) (x : T) :
    (π F ps).app x ≫ (res F ps qs h).app x = (π F qs).app x :=
  π_down_app _ _ h x

@[reassoc (attr := simp)]
lemma π_res (F : T ⥤ C) (ps qs : List (Cut T)) (h) :
    (π F ps) ≫ (res F ps qs h) = (π F qs) := by
  ext
  simp

instance epi_res_app (F : T ⥤ C) (ps qs : List (Cut T)) (h) (x : T) :
    Epi ((res F ps qs h).app x) :=
  epi_of_epi_fac (π_res_app F ps qs h x)

instance epi_res (F : T ⥤ C) (ps qs : List (Cut T)) (h) : Epi (res F ps qs h) :=
  NatTrans.epi_of_epi_app _

lemma Killed.res (hp : Killed (QSlot F ps) p)
    (h : ∀ p ∈ ps, Killed (QSlot F qs) p) : Killed (QSlot F qs) p :=
  hp.of_epi (QSlot.res _ _ _ h)

@[simp]
lemma res_self (F : T ⥤ C) (ps : List (Cut T)) (h) : res F ps ps h = 𝟙 _ := by
  rw [← cancel_epi (π F ps)]
  simp

@[reassoc (attr := simp)]
lemma res_comp (F : T ⥤ C) (ps qs rs : List (Cut T))
    (h : ∀ p ∈ ps, Killed (QSlot F qs) p)
    (g : ∀ q ∈ qs, Killed (QSlot F rs) q) :
    res F ps qs h ≫ res F qs rs g = res F ps rs (fun _ hp => (h _ hp).res g) := by
  rw [← cancel_epi (π F ps)]
  simp

/-- Mutual restriction. -/
@[simps]
def resIso (F : T ⥤ C) (ps qs : List (Cut T))
    (h : ∀ p ∈ ps, Killed (QSlot F qs) p)
    (g : ∀ q ∈ qs, Killed (QSlot F ps) q) :
    QSlot F ps ≅ QSlot F qs where
  hom := res _ _ _ h
  inv := res _ _ _ g

/-- Reorder cuts. -/
@[simps!]
def perm (F : T ⥤ C) (h : ps.Perm qs) : QSlot F ps ≅ QSlot F qs :=
  resIso _ _ _ (killed_of_subset _ h.subset) (killed_of_subset _ h.symm.subset)

/-- Repeated quotient. -/
def appendIso (F : T ⥤ C) (ps qs : List (Cut T)) :
    QSlot F (ps ++ qs) ≅ QSlot (QSlot F qs) ps :=
  (π_isQuotient _ _).iso ((π_isQuotient _ _).comp (π_isQuotient _ _))

@[reassoc (attr := simp)]
lemma π_appendIso_hom_app (F : T ⥤ C) (ps qs : List (Cut T)) (x : T) :
    (π F (ps ++ qs)).app x ≫ (appendIso F ps qs).hom.app x =
      (π F qs).app x ≫ (π (QSlot F qs) ps).app x :=
  by simp [appendIso]

@[reassoc (attr := simp)]
lemma π_appendIso_hom (F : T ⥤ C) (ps qs : List (Cut T)) :
    (π F (ps ++ qs)) ≫ (appendIso F ps qs).hom = (π F qs) ≫ (π (QSlot F qs) ps) := by
  ext
  simp

@[reassoc (attr := simp)]
lemma π_appendIso_inv (F : T ⥤ C) (ps qs : List (Cut T)) :
    π (QSlot F qs) ps ≫ (appendIso F ps qs).inv =
      res F qs (ps ++ qs) (killed_of_subset _ (List.subset_append_right ..)) := by
  rw [← cancel_epi (π F qs)]
  rw [← π_appendIso_hom_assoc, π_res]
  simp

@[reassoc (attr := simp)]
lemma π_appendIso_inv_app (F : T ⥤ C) (ps qs : List (Cut T)) (x : T) :
    (π (QSlot F qs) ps).app x ≫ (appendIso F ps qs).inv.app x =
      (res F qs (ps ++ qs) (killed_of_subset _ (List.subset_append_right ..))).app x :=
  congrArg (fun f => f.app x) (π_appendIso_inv F ps qs)

/-- Action on diagram maps. -/
def map (ps : List (Cut T)) (f : F ⟶ G) : QSlot F ps ⟶ QSlot G ps :=
  down ps (f ≫ π G ps) fun _ hp => killed _ hp

@[reassoc (attr := simp)]
lemma π_map_app (ps : List (Cut T)) (f : F ⟶ G) (x : T) :
    (π F ps).app x ≫ (map ps f).app x = f.app x ≫ (π G ps).app x :=
  by simp [map]

@[reassoc (attr := simp)]
lemma π_map (ps : List (Cut T)) (f : F ⟶ G) :
    (π F ps) ≫ (map ps f) = f ≫ (π G ps) := by
  ext
  simp

@[simp]
lemma map_id (ps : List (Cut T)) (F : T ⥤ C) : map ps (𝟙 F) = 𝟙 _ := by
  rw [← cancel_epi (π F ps)]
  simp

@[reassoc (attr := simp)]
lemma map_comp (ps : List (Cut T)) (f : F ⟶ G) (g : G ⟶ H) :
    map ps (f ≫ g) = map ps f ≫ map ps g := by
  rw [← cancel_epi (π F ps)]
  simp

@[simp]
lemma map_zero (ps : List (Cut T)) : map ps (0 : F ⟶ G) = 0 := by
  rw [← cancel_epi (π F ps)]
  simp

/-- Functorial ordinary quotient. -/
@[simps]
def functor (ps : List (Cut T)) : (T ⥤ C) ⥤ (T ⥤ C) where
  obj F := QSlot F ps
  map f := map ps f
  map_id _ := map_id _ _
  map_comp _ _ := map_comp ..

@[simps]
def mapIso (ps : List (Cut T)) (e : F ≅ G) : QSlot F ps ≅ QSlot G ps where
  hom := map ps e.hom
  inv := map ps e.inv
  hom_inv_id := by rw [← map_comp]; simp
  inv_hom_id := by rw [← map_comp]; simp

end QSlot

variable [HasZeroMorphisms C] [HasCokernels C]

namespace Sat

open QSlot

/-- Pass a saturated arrow to quotient slots. -/
def qslot (f : Sat F G d) (ps : List (Cut T)) :
    Sat (QSlot F ps) (QSlot G ps) d :=
  downSat ps (f.append (π G ps)) fun _ hp => killed _ hp

@[reassoc (attr := simp)]
lemma π_qslot (f : Sat F G d) (ps : List (Cut T))
    (x y : T) (h) :
    (π F ps).app x ≫ (f.qslot ps).app x y h = f.app x y h ≫ (π G ps).app y := by
  simp [qslot]

@[simp]
lemma id_qslot (F : T ⥤ C) (ps : List (Cut T)) :
    (id F).qslot ps = id _ := by
  ext x y h
  rw [← cancel_epi ((π F ps).app x), π_qslot]
  exact (π F ps).naturality _

@[simp]
lemma comp_qslot (f : Sat F G d) (g : Sat G H e) (ps : List (Cut T)) :
    (f.comp g).qslot ps = (f.qslot ps).comp (g.qslot ps) := by
  ext x y h
  rw [← cancel_epi ((π F ps).app x)]
  simp

@[simp]
lemma relax_qslot (f : Sat F G d) (h : d ≤ e) (ps : List (Cut T)) :
    (f.relax h).qslot ps = (f.qslot ps).relax h := by
  ext x y h
  rw [← cancel_epi ((π F ps).app x)]
  simp

@[simp]
lemma nat_qslot (f : Sat F G 0) (ps : List (Cut T)) :
    (f.qslot ps).nat = QSlot.map ps f.nat := by
  ext x
  rw [← cancel_epi ((π F ps).app x)]
  simp

@[simp]
lemma ofNat_qslot (f : F ⟶ G) (ps : List (Cut T)) :
    (ofNat f).qslot ps = ofNat (QSlot.map ps f) := by
  conv_lhs => rw [← ofNat_nat ((ofNat f).qslot ps), nat_qslot, nat_ofNat]

@[reassoc]
lemma res_qslot (f : Sat F G d) (ps qs : List (Cut T)) (hf hg)
    (x y : T) (h) :
    (res F ps qs hf).app x ≫ (f.qslot qs).app x y h =
      (f.qslot ps).app x y h ≫ (res G ps qs hg).app y := by
  rw [← cancel_epi ((π F ps).app x)]
  simp

@[simp]
lemma zero_qslot (ps : List (Cut T)) : (0 : Sat F G d).qslot ps = 0 := by
  ext x y h
  rw [← cancel_epi ((π F ps).app x)]
  simp

end Sat

namespace QSlot

open List

lemma Regular.subperm (hp : Regular F ps) (h : qs <+~ ps) : Regular F qs :=
  fun _ _ ha => hp _ _ (ha.trans h)

lemma Regular.reg (hp : Regular F ps) (hq : q ∈ ps) : Reg F q :=
  hp q [] (by simpa using hq)

lemma Regular.of_iso (hp : Regular F ps) (e : F ≅ G) : Regular G ps :=
  fun _ qs ha => (hp _ _ ha).of_iso (mapIso qs e)

lemma Regular.qslot {ls : List (Cut T)} (hp : Regular F ls)
    (h : ps ++ qs <+~ ls) : Regular (QSlot F qs) ps := by
  intro p rs ha
  apply Reg.of_iso _ (appendIso F rs qs)
  exact hp _ _ ((ha.append (.refl _)).trans h)

lemma Regular.tail (hp : Regular F (p :: ps)) : Regular F ps :=
  hp.subperm subperm_cons_self

lemma Regular.head (hp : Regular F (p :: ps)) : Reg (QSlot F ps) p :=
  hp _ _ (.refl _)

@[simp]
lemma regular_nil (F : T ⥤ C) : Regular F [] := by
  intro p qs h
  simp at h

@[simp]
lemma regular_singleton : Regular F [p] ↔ Reg F p := by
  refine ⟨Regular.head, fun hp q qs h => ?_⟩
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact hp

end QSlot

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
