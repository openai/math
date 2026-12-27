module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Augment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Fixture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Sketch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.Paint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD.Cut

/-!
# From zigzags to comparison isomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category _root_.HomologicalComplex HomologicalComplex

namespace BSD.P4.Wake

/-!
## Decorating the zigzag
-/

section

open Graph Canvas

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- A `Marked` complex with marks individually named, with common source `L`. -/
structure Emblem (M : Type) [Fintype M] (L : C) extends Marked C where
  labels : Fixture M L W

variable {M : Type} [Fintype M] {L : C}

namespace Emblem

variable (X Y : Emblem M L)

def tap (i : M) : L ⟶ X.K.homology 1 :=
  X.labels.col i ≫ X.paint

@[reassoc]
lemma tap_lower (i : M) :
    X.tap i ≫ X.K.lowerι 1 = X.labels.col i ≫ X.col := by
  rw [tap, assoc, Marked.paint_lower]

def carries (f : X.K ⟶ Y.K) : Prop :=
  ∀ i, X.tap i ≫ homologyMap f 1 = Y.tap i

lemma carries_iff (f : X.K ⟶ Y.K) :
    X.carries Y f ↔ ∀ i, X.labels.col i ≫ X.col ≫ f.f 1 = Y.labels.col i ≫ Y.col := by
  refine forall_congr' fun i => ?_
  rw [← cancel_mono (Y.K.lowerι 1), assoc, CochainComplex.map_lowerι,
    ← assoc, tap_lower, tap_lower, assoc]

variable {X Y}

lemma carries.square {f : X.K ⟶ Y.K} (h : X.carries Y f) :
    X.col ≫ f.f 1 = X.labels.map Y.labels (𝟙 _) ≫ Y.col := by
  apply X.labels.col_ext
  intro i
  rw [Fixture.col_map_assoc, id_comp]
  exact (X.carries_iff Y f).mp h i

/-- Extend to an arrow with marks adjoined. -/
def carries.withMarks {f : X.K ⟶ Y.K} (h : X.carries Y f) :
    X.plus ⟶ Y.plus :=
  Marked.over (𝟭 C) (X := X.toMarked) (Y := Y.toMarked) f
    (X.labels.map Y.labels (𝟙 _)) h.square

instance {f : X.K ⟶ Y.K} (h : X.carries Y f) [QuasiIso f] : QuasiIso h.withMarks where
  quasiIsoAt n :=
    Marked.quasi (X := X.toMarked) (Y := Y.toMarked) f h.withMarks
      (Marked.incl_over (𝟭 C) (X := X.toMarked) (Y := Y.toMarked) f _ h.square)
      (inferInstanceAs (IsIso (X.labels.map Y.labels (𝟙 _)))) n inferInstance

variable (X)

local notation "send(" F ")" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

@[instance_reducible]
def push (F : C ⥤ D) [F.Additive] : Emblem M (F.obj L) where
  K := send(F).obj X.K
  positive := (CochainComplex.isStrictlyGE_iff ..).mpr fun n hn =>
    F.map_isZero (X.below n (by omega))
  W := F.obj X.W
  col := F.map X.col
  cycle := (F.map_comp ..).symm.trans ((congrArg F.map X.cycle).trans (F.map_zero ..))
  labels := X.labels.image F

def pushIso (F : C ⥤ D) [F.Additive] : send(F).obj X.plus ≅ (X.push F).plus :=
  @asIso _ _ _ _ _ (Marked.isIso_over (X := X.toMarked) (Y := (X.push F).toMarked)
    F (𝟙 _) (𝟙 _) ((comp_id _).trans (id_comp _).symm))

/-- Relabel via common-source identification. -/
@[instance_reducible]
def via {L' : C} (e : L' ≅ L) : Emblem M L' :=
  ⟨X.toMarked, X.labels.pre e⟩

@[reassoc]
lemma via_tap {L' : C} (e : L' ≅ L) (i : M) :
    (X.via e).tap i = e.hom ≫ X.tap i :=
  assoc ..

end Emblem

end

/-!
## Raising a zigzag to positive complexes
-/

section

open Graph Canvas

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {M : Type} [Fintype M] {L : C}

section

variable (K : CochainComplex C ℤ) (c : M → (L ⟶ K.homology 1))

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Throw away degrees <1 by good truncation; the `H¹`-valued
marks now have honest cycle representatives. -/
@[instance_reducible]
def raised : Emblem M L where
  K := K.truncGE 1
  positive := by infer_instance
  W := ⨁ fun _ : M => L
  col := biproduct.desc c ≫ homologyMap (K.πTruncGE 1) 1 ≫ (K.truncGE 1).lowerι 1
  cycle := by rw [assoc, assoc, CochainComplex.lowerι_d, comp_zero, comp_zero]
  labels := Fixture.standard _ _

lemma raised_tap (i : M) :
    (raised K c).tap i = c i ≫ homologyMap (K.πTruncGE 1) 1 := by
  rw [← cancel_mono ((raised K c).K.lowerι 1), Emblem.tap_lower, assoc]
  exact biproduct.ι_desc_assoc ..

end

section

variable {K Y : CochainComplex C ℤ} [Y.IsStrictlyGE 1] (f : K ⟶ Y)

def strip : K.truncGE 1 ⟶ Y :=
  CochainComplex.truncGEMap f 1 ≫ inv (Y.πTruncGE 1)

lemma π_strip :
    K.πTruncGE 1 ≫ strip f = f := by
  rw [strip, ← assoc, CochainComplex.πTruncGE_naturality, assoc, IsIso.hom_inv_id, comp_id]

lemma qi_strip (h : ∀ n : ℤ, 0 < n → QuasiIsoAt f n) :
    QuasiIso (strip f) where
  quasiIsoAt n := by
    rcases lt_or_ge n 1 with l | l
    · rw [quasiIsoAt_iff_exactAt _ _ ((K.truncGE 1).exactAt_of_isGE 1 n l)]
      exact Y.exactAt_of_isGE 1 n l
    have := K.quasiIsoAt_πTruncGE 1 n l
    rw [← quasiIsoAt_iff_comp_left (K.πTruncGE 1), π_strip]
    exact h _ (by omega)

end

lemma carries_strip {K : CochainComplex C ℤ} (c : M → (L ⟶ K.homology 1))
    (Y : Emblem M L) (f : K ⟶ Y.K)
    (e : ∀ i, c i ≫ homologyMap f 1 = Y.tap i) :
    (raised K c).carries Y (strip f) := by
  intro i
  rw [raised_tap, assoc, ← homologyMap_comp, π_strip, e]

section

variable {K : CochainComplex C ℤ} {U : C} (z : Fixture M L U)
  {m : U ⟶ K.X 1} (cycle : m ≫ K.d 1 2 = 0)

local notation "send(" F ")" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

/-- Truncation of an actual marked complex with padding
(in the application `d⁰ = 0`, so truncation is just discarding
the padding). -/
@[instance_reducible]
def score : Emblem M L where
  K := K.truncGE 1
  positive := by infer_instance
  W := U
  col := m ≫ (K.πTruncGE 1).f 1
  cycle := by rw [assoc, (K.πTruncGE 1).comm, ← assoc, cycle, zero_comp]
  labels := z

variable (F : C ⥤ D) [F.Additive]

lemma projected (i : M) :
    F.map (z.col i ≫ m) ≫ (send(F).map (K.πTruncGE 1)).f 1 =
      ((score z cycle).push F).labels.col i ≫ ((score z cycle).push F).col := by
  change _ ≫ F.map _ = F.map (z.col i) ≫ F.map (m ≫ _)
  rw [← F.map_comp, ← F.map_comp, assoc]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma score_acyclic (hk : K.d 0 1 = 0) :
    GoodMarks (send(F).obj K) (F.map m) ↔ (send(F).obj (score z cycle).plus).Acyclic := by
  let Y := (score z cycle).push F
  have eq : (send(F).obj (score z cycle).plus).Acyclic ↔ Y.plus.Acyclic :=
    forall_congr' fun i => exactAt_iff_of_quasiIsoAt ((score z cycle).pushIso F).hom i
  rw [eq, Y.toMarked.acyclic]
  have c : F.map m ≫ (send(F).obj K).d 1 2 = 0 :=
    (F.map_comp ..).symm.trans ((congrArg F.map cycle).trans (F.map_zero ..))
  refine goodMarks_transfer c Y.cycle ((congrArg F.map hk).trans (F.map_zero ..))
    ((Y.below 0 le_rfl).eq_of_src ..) (send(F).map (K.πTruncGE 1)) (𝟙 _) ?_ ?_
  · exact (id_comp _).trans (F.map_comp ..)
  · intro i hi
    have := K.quasiIsoAt_πTruncGE 1 i (by omega)
    infer_instance

end

lemma push_carries {X Y : Emblem M L} {f : X.K ⟶ Y.K} (h : X.carries Y f)
    (F : C ⥤ D) [F.Additive] :
    (X.push F).carries (Y.push F) ((F.mapHomologicalComplex _).map f) := by
  rw [Emblem.carries_iff]
  intro i
  change F.map _ ≫ F.map _ ≫ F.map _ = F.map _ ≫ F.map _
  rw [← F.map_comp, ← F.map_comp, ← F.map_comp, (X.carries_iff Y f).mp h]

namespace Emblem

/-- Map carrying marks, a quasi-isomorphism. -/
structure Stroke (A B : Emblem M L) where
  f : A.K ⟶ B.K
  qi : QuasiIso f
  carries : A.carries B f

attribute [instance] Stroke.qi

end Emblem

variable {N : C}

/-- The upstream half of the bundle comparison.
Given paint marks on V as actual cycles, K maps to V,
carrying signed classes to the paint marks. -/
structure Launch (K : CochainComplex C ℤ) (pred : M → (N ⟶ K.homology 1) → Prop)
    (V : CochainComplex C ℤ) (w : M → (N ⟶ V.X 1)) where
  f : K ⟶ V
  qi : ∀ n : ℤ, 0 < n → QuasiIsoAt f n
  painted (i : M) : ∃ x, pred i x ∧ ∃ c, V.classOf 1 (w i) c = x ≫ homologyMap f 1

namespace Launch

variable {K V : CochainComplex C ℤ} {p : M → (N ⟶ K.homology 1) → Prop}
  {w : M → (N ⟶ V.X 1)}
variable (t : Launch K p V w) (a : L ≅ N)

/-- The bundle truncated to positive degrees, marked by the signed classes. -/
def raised : Emblem M L :=
  Wake.raised K (fun i => a.hom ≫ (t.painted i).choose)

/-- To arithmetic comparison respecting signed classes. -/
def direct {P : C} (B : Emblem M P) (b : N ⟶ P) [IsIso b]
    (g : K ⟶ B.K) (q : ∀ n : ℤ, 0 < n → QuasiIsoAt g n)
    (h : ∀ i x, p i x → x ≫ homologyMap g 1 = b ≫ B.tap i) :
    (t.raised a).Stroke (B.via (a ≪≫ asIso b)) := by
  refine ⟨strip g, qi_strip g q, carries_strip _ (B.via (a ≪≫ asIso b)) g fun i => ?_⟩
  rw [assoc, h i _ (t.painted i).choose_spec.1, Emblem.via_tap, Iso.trans_hom, asIso_hom, assoc]

/-- To reduction via the comparison to V. -/
def via (A : Emblem M L)
    (g : V ⟶ A.K) (q : ∀ n : ℤ, 0 < n → QuasiIsoAt g n)
    (h : ∀ i c, a.hom ≫ V.classOf 1 (w i) c ≫ homologyMap g 1 = A.tap i) :
    (t.raised a).Stroke A := by
  refine ⟨strip (t.f ≫ g), qi_strip _ ?_, carries_strip _ _ _ ?_⟩
  · intro n hn
    have := q n hn
    have := t.qi n hn
    infer_instance
  · intro i
    obtain ⟨c,e⟩ := (t.painted i).choose_spec.2
    rw [assoc, homologyMap_comp, ← assoc (t.painted i).choose, ← e, h]

end Launch

end

/-!
## Decorate a sketch and carry along over-maps
-/

section

open Graph Canvas SharedCat

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [HasProducts.{0} C] [HasProducts.{0} D]
  {I : Type} [LinearOrder I] {M : Type} [Fintype M]

attribute [local instance] Abelian.hasFiniteBiproducts

@[instance_reducible]
def banner (X : Sketch I M C) (s : Set I) : Emblem M X.base :=
  ⟨X.marked s, Fixture.standard M X.base⟩

variable {s t : Set I} {X : Sketch I M C}

lemma banner_shrink (h : t ⊆ s) :
    (banner X s).carries (banner X t) (FaceBig.res X.V h) := by
  intro i
  rw [Emblem.tap, assoc, Emblem.tap]
  erw [Marked.paint_nat _ _ (X.shrink_incl h)]
  change _ ≫ (X.shrink h).f 0 ≫ _ = _
  erw [X.shrink_zero, id_comp]
  rfl

variable {F : C ⥤ D} [F.Additive] {Y : Sketch I M D}

lemma banner_over (f : X.Over Y F) (h : t ⊆ s)
    {L : D} (a : L ≅ F.obj X.base) (b : L ≅ Y.base) (e : a.hom ≫ f.b = b.hom) :
    (((banner X s).push F).via a).carries ((banner Y t).via b) (FaceBig.over F h f.v) := by
  rw [Emblem.carries_iff]
  intro i
  change (a.hom ≫ F.map (X.slot i)) ≫ F.map (X.marked s).col ≫ _ =
    (b.hom ≫ Y.slot i) ≫ (Y.marked t).col
  erw [f.column, assoc, f.pad_slot_assoc, assoc, ← assoc, e]

end

/-!
## Tunnel compatibility on unmarked positive complexes
-/

section

open Graph Canvas SharedCat Rect

universe v
variable {p : Cfg} {M : Type} [Fintype M] {s t : Set ℝ}
  {C D : Type*} [Category.{v} C] [Category.{v} D] [Abelian C] [Abelian D]
  (X : Paint p M s C) (Y : Paint p M s D)

variable [fl : Flooring p]

def goes_over (T : Tunnel C D) (f : X.ink.post T.base ⟶ Y.ink) (hf : Clear s f)
    (e : PIP.const.obj (T.base.obj X.ink.paper) ≅ Y.sketch.base)
    (h : PIP.const.map (f.app .base) = e.hom) :
    (((banner X.sketch s).push T.pip).via (T.basePIP.app _).symm).Stroke
      ((banner Y.sketch s).via e) := by
  refine ⟨_, ?_, banner_over (X.traceOver Y T f) (Set.Subset.refl _) _ _ ?_⟩
  · have : IsIso (FaceBig.over (I := ℝ) T.pip (Set.Subset.refl s) (X.traceOver Y T f).v) := by
      refine FaceBig.isIso_over _ _ fun i =>
        (X.valid .main).vmap_iso (Y.valid .main) T (f.pigment .main) i.val ?_
      intro j hj
      exact hf (.hue .main j) ((Finset.coe_subset.mpr hj).trans i.property.1)
    exact inferInstanceAs
      (QuasiIso (FaceBig.over (I := ℝ) T.pip (Set.Subset.refl s) (X.traceOver Y T f).v))
  · exact ((T.basePIP.app _).inv_hom_id_assoc (PIP.const.map _)).trans h

end

/-!
## Decorated comparison iso with and without marks
-/

section

open Graph Canvas SharedCat StdD

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
variable {M : Type} [Fintype M] {L : C}

structure Overlay (X Y : Emblem M L) where
  plain : locD.obj X.K ≅ locD.obj Y.K
  marked : locD.obj X.plus ≅ locD.obj Y.plus
  carries (i : M) : X.tap i ≫ coh plain.hom 1 = Y.tap i
  joint : plain.hom ≫ locD.map Y.incl = locD.map X.incl ≫ marked.hom

namespace Overlay
variable {X Y Z : Emblem M L}

def ofStroke (a : X.Stroke Y) : Overlay X Y where
  plain := asIso (locD.map a.f)
  marked := asIso (locD.map a.carries.withMarks)
  carries i := by rw [asIso_hom, coh_map]; exact a.carries i
  joint := by
    rw [asIso_hom, asIso_hom, ← locD.map_comp, ← locD.map_comp]
    exact congrArg locD.map
      (Marked.incl_over (𝟭 C) (X := X.toMarked) (Y := Y.toMarked) a.f _ a.carries.square).symm

def trans (r : Overlay X Y) (s : Overlay Y Z) : Overlay X Z where
  plain := r.plain ≪≫ s.plain
  marked := r.marked ≪≫ s.marked
  carries i := by rw [Iso.trans_hom, coh_comp, ← assoc, r.carries, s.carries]
  joint := by rw [Iso.trans_hom, Iso.trans_hom, assoc, s.joint, ← assoc, r.joint, assoc]

def symm (r : Overlay X Y) : Overlay Y X where
  plain := r.plain.symm
  marked := r.marked.symm
  carries i := by
    rw [← r.carries, assoc, Iso.symm_hom, ← coh_comp, Iso.hom_inv_id, coh_id, comp_id]
  joint := by rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq,
    ← assoc, r.joint, assoc, Iso.hom_inv_id, comp_id]

end Overlay

end

end BSD.P4.Wake

end OAI.NumberTheory.BirchSwinnertonDyer
