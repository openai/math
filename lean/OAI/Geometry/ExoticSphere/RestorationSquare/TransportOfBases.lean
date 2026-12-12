import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass

/-!
Two-sided Beck–Chevalley squares transport pointed classes and extension bases.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace RestorationSquare
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {A B C D : Morita.DGAlgebra}

open OAI.CategoryTheory.DG.DerivedBimodule
open scoped OAI.CategoryTheory

def forwardClass (f : Morita.AlgebraMorphismClass A B) :=
  f.representative.pointedBimodule.toPointedAlgebraHom

def adjointClass (f : Morita.AlgebraMorphismClass A B) :=
  f.representative.rightAdjointData.pointedBimodule.toPointedAlgebraHom

lemma forwardClass_algebraClass (F : Morita.AlgebraMorphism A B) :
    forwardClass F.algebraClass = F.pointedBimodule.toPointedAlgebraHom :=
  MarkedClass.eq_of ((ofMorphism_eq.mp (ofMorphism_representative
          F.algebraClass)).some.pointedBimodule ())

lemma forwardClass_seq (f : Morita.AlgebraMorphismClass A B) (g : Morita.AlgebraMorphismClass B C) :
    forwardClass (f ≫ₜ g) = forwardClass f ⋈ₘ forwardClass g := by
  induction f using ind
  induction g using ind
  rw [←ofMorphism_comp, forwardClass_algebraClass, forwardClass_algebraClass, forwardClass_algebraClass]
  rfl

lemma forwardClass_stay (A : Morita.DGAlgebra) : forwardClass (id A) = MarkedClass.unit A :=
  forwardClass_algebraClass _

lemma forwardClass_inj : Function.Injective (forwardClass (A := A) (B := B)) := by
  intro f g
  induction f using ind
  induction g using ind
  rw [forwardClass_algebraClass, forwardClass_algebraClass, MarkedClass.eq_iff, ofMorphism_eq]
  rintro ⟨e⟩
  exact ⟨e.map, fun | () => e.map_point⟩

lemma adjointClass_corepresentable (f : Morita.AlgebraMorphismClass A B) :
    (RestorationSquare.adjointClass f).Corepresentable :=
  ⟨_, rfl, f.representative.rightAdjointData.generator_corepresentable ()⟩

lemma unit_adjointClass (f : Morita.AlgebraMorphismClass A B) :
    MarkedClass.unit A ≤ forwardClass f ⋈ₘ RestorationSquare.adjointClass f :=
  (adjunction_inequalities f.representative.rightAdjointData).1

lemma counit_adjointClass (f : Morita.AlgebraMorphismClass A B) :
    RestorationSquare.adjointClass f ⋈ₘ forwardClass f ≤ MarkedClass.unit B :=
  (adjunction_inequalities f.representative.rightAdjointData).2

lemma adjointClass_eq (f : Morita.AlgebraMorphismClass A B) (x : MarkedClass B A)
    (t : x.Corepresentable)
    (h : x ⋈ₘ forwardClass f ≤ MarkedClass.unit B) :
    RestorationSquare.adjointClass f = x := by
  symm
  apply t.eq_of_le (adjointClass_corepresentable f)
  calc
    x = x ⋈ₘ MarkedClass.unit A := (MarkedClass.compose_unit _).symm
    _ ≤ x ⋈ₘ forwardClass f ⋈ₘ RestorationSquare.adjointClass f := MarkedClass.mono le_rfl (unit_adjointClass f)
    _ ≤ MarkedClass.unit B ⋈ₘ RestorationSquare.adjointClass f := by rw [←MarkedClass.assoc]; exact MarkedClass.mono h le_rfl
    _ = _ := MarkedClass.unit_compose _

lemma adjointClass_algebraClass {F : Morita.AlgebraMorphism A B} (r : Morita.RightAdjoint F) :
    RestorationSquare.adjointClass F.algebraClass = r.pointedBimodule.toPointedAlgebraHom :=
  RestorationSquare.adjointClass_eq _ _ ⟨_, rfl, r.generator_corepresentable ()⟩ (by rw [forwardClass_algebraClass]; exact (adjunction_inequalities r).2)

lemma adjointClass_stay (A) : RestorationSquare.adjointClass (Morita.AlgebraMorphismClass.id A) = MarkedClass.unit A :=
  RestorationSquare.adjointClass_eq _ _ (.unit _)
    (by rw [forwardClass_stay, MarkedClass.unit_compose])

lemma adjointClass_seq (f : Morita.AlgebraMorphismClass A B) (g : Morita.AlgebraMorphismClass B C) :
    RestorationSquare.adjointClass (f ≫ₜ g) = RestorationSquare.adjointClass g ⋈ₘ
      RestorationSquare.adjointClass f := by
  apply RestorationSquare.adjointClass_eq _ _ ((adjointClass_corepresentable _).compose
      (adjointClass_corepresentable _))
  rw [forwardClass_seq, MarkedClass.assoc, ←MarkedClass.assoc (RestorationSquare.adjointClass f)]
  calc
    _ ≤ RestorationSquare.adjointClass g ⋈ₘ MarkedClass.unit B ⋈ₘ forwardClass g :=
      MarkedClass.mono le_rfl (MarkedClass.mono (counit_adjointClass f) le_rfl)
    _ ≤ MarkedClass.unit C := by rw [MarkedClass.unit_compose]; exact counit_adjointClass g

lemma forwardClass_corepresentable_of_isIso {f : Morita.AlgebraMorphismClass A B} (h : f.IsIso) :
    (forwardClass f).Corepresentable := by
  have ff : f.representative.FullyFaithful := (ofMorphism_isIso _).mp (by rw [ofMorphism_representative]; exact h)
  exact ⟨_, rfl, ff.corep ()⟩

lemma adjointClass_iso {f : Morita.AlgebraMorphismClass A B} (h : f.IsIso) :
    RestorationSquare.adjointClass f = forwardClass h.inv :=
  RestorationSquare.adjointClass_eq _ _ (forwardClass_corepresentable_of_isIso h.inv_isIso)
    (by rw [←forwardClass_seq, h.right, forwardClass_stay])

lemma adjointClass_iso_l {f : Morita.AlgebraMorphismClass A B} (h : f.IsIso) :
    forwardClass f ⋈ₘ RestorationSquare.adjointClass f = MarkedClass.unit A := by
  rw [adjointClass_iso h, ←forwardClass_seq, h.left, forwardClass_stay]

lemma adjointClass_iso_r {f : Morita.AlgebraMorphismClass A B} (h : f.IsIso) :
    RestorationSquare.adjointClass f ⋈ₘ forwardClass f = MarkedClass.unit B := by
  rw [adjointClass_iso h, ←forwardClass_seq, h.right, forwardClass_stay]

/-- A square. -/
structure BeckChevalley (s : Morita.AlgebraMorphismClass A B) (u : Morita.AlgebraMorphismClass A C)
    (v : Morita.AlgebraMorphismClass B D)
    (t : Morita.AlgebraMorphismClass C D) : Prop where
  comm : s ≫ₜ v = u ≫ₜ t
  leftBC : RestorationSquare.adjointClass u ⋈ₘ forwardClass s = forwardClass t ⋈ₘ RestorationSquare.adjointClass v
  rightBC : RestorationSquare.adjointClass s ⋈ₘ forwardClass u = forwardClass v ⋈ₘ RestorationSquare.adjointClass t

private lemma bare {U : Morita.AlgebraMorphism A B} (r : Morita.RightAdjoint U) :
    Morita.UniversalPairingIso r.pointedBimodule :=
  fun M => r.enter_bij M () ()

attribute [local irreducible] Morita.QuasiFunctor.rightAdjointData Morita.Bimodule.comp
  MarkedClass.compose

lemma pairing_iff (S : Morita.AlgebraMorphism A B) (U : Morita.AlgebraMorphism A C)
    (V : Morita.AlgebraMorphism B D) (T : Morita.AlgebraMorphism C D) :
    Morita.OneSidedBaseChange S U V T ↔ RestorationSquare.adjointClass U.algebraClass ⋈ₘ
      forwardClass S.algebraClass = forwardClass T.algebraClass ⋈ₘ RestorationSquare.adjointClass
      V.algebraClass := by
  rw [forwardClass_algebraClass, forwardClass_algebraClass]
  constructor
  · rintro ⟨r, q, -, -, e⟩
    rw [adjointClass_algebraClass r, adjointClass_algebraClass q, ←MarkedClass.comp_eq, ←MarkedClass.comp_eq]
    exact MarkedClass.eq_iff.mpr e
  · rw [adjointClass_algebraClass U.rightAdjointData, adjointClass_algebraClass V.rightAdjointData,
      ←MarkedClass.comp_eq, ←MarkedClass.comp_eq, MarkedClass.eq_iff]
    intro e
    exact ⟨U.rightAdjointData, V.rightAdjointData, bare _, bare _, e⟩

lemma beckChevalley_iff {S : Morita.AlgebraMorphism A B} {U : Morita.AlgebraMorphism A C}
    {V : Morita.AlgebraMorphism B D} {T : Morita.AlgebraMorphism C D} :
    BeckChevalley S.algebraClass U.algebraClass V.algebraClass T.algebraClass ↔
      Morita.BaseChangeSquare S U V T where
  mp p := ⟨ofMorphism_eq.mp p.comm, (pairing_iff _ _ _ _).mpr p.leftBC, (pairing_iff _ _ _ _).mpr p.rightBC⟩
  mpr e := ⟨ofMorphism_eq.mpr e.commutes, (pairing_iff _ _ _ _).mp e.horizontal, (pairing_iff _ _ _ _).mp e.vertical⟩

namespace BeckChevalley
variable {s : Morita.AlgebraMorphismClass A B} {u : Morita.AlgebraMorphismClass A C}
  {v : Morita.AlgebraMorphismClass B D} {t : Morita.AlgebraMorphismClass C D}

lemma flip (p : BeckChevalley s u v t) : BeckChevalley u s t v :=
  ⟨p.comm.symm, p.rightBC, p.leftBC⟩

lemma paste (p : BeckChevalley s u v t)
    {E F : Morita.DGAlgebra} {u' : Morita.AlgebraMorphismClass C E}
      {v' : Morita.AlgebraMorphismClass D F} {t' : Morita.AlgebraMorphismClass E F}
    (q : BeckChevalley t u' v' t') : BeckChevalley s (u ≫ₜ u') (v ≫ₜ v') t' where
  comm := by rw [←assoc, p.comm, assoc, q.comm, assoc]
  leftBC := by
    rw [adjointClass_seq, MarkedClass.assoc, p.leftBC, ←MarkedClass.assoc, q.leftBC,
        adjointClass_seq, MarkedClass.assoc]
  rightBC := by
    rw [forwardClass_seq, ←MarkedClass.assoc, p.rightBC, MarkedClass.assoc, q.rightBC,
        forwardClass_seq, MarkedClass.assoc]

lemma sideways (p : BeckChevalley s u v t)
    {E F : Morita.DGAlgebra} {s' : Morita.AlgebraMorphismClass B E}
      {v' : Morita.AlgebraMorphismClass E F} {t' : Morita.AlgebraMorphismClass D F}
    (q : BeckChevalley s' v v' t') : BeckChevalley (s ≫ₜ s') u v' (t ≫ₜ t') :=
  (p.flip.paste q.flip).flip

lemma iso (hu : u.IsIso) (hv : v.IsIso) (w : s ≫ₜ v = u ≫ₜ t) :
    BeckChevalley s u v t where
  comm := w
  leftBC := by
    rw [adjointClass_iso hu, adjointClass_iso hv, ←forwardClass_seq, ←forwardClass_seq]
    congr 1
    apply hu.cancel_left
    rw [←assoc, hu.left, id_comp, ←assoc, ←w, assoc, hv.left, comp_id]
  rightBC := by
    calc
      _ = forwardClass v ⋈ₘ RestorationSquare.adjointClass (s ≫ₜ v) ⋈ₘ forwardClass u := by
        rw [adjointClass_seq, ←MarkedClass.assoc, ←MarkedClass.assoc, adjointClass_iso_l hv,
            MarkedClass.unit_compose]
      _ = forwardClass v ⋈ₘ RestorationSquare.adjointClass t := by
        rw [w, adjointClass_seq, MarkedClass.assoc (RestorationSquare.adjointClass t),
            adjointClass_iso_r hu, MarkedClass.compose_unit]

end BeckChevalley

def AdjointRetraction (f : Morita.AlgebraMorphismClass A B) : Prop :=
  RestorationSquare.adjointClass f ⋈ₘ forwardClass f = MarkedClass.unit B

lemma AdjointRetraction.epi {f : Morita.AlgebraMorphismClass A B} (t : AdjointRetraction f)
    {g h : Morita.AlgebraMorphismClass B C} (w : f ≫ₜ g = f ≫ₜ h) : g = h := by
  apply forwardClass_inj
  have e := congrArg (fun k => RestorationSquare.adjointClass f ⋈ₘ forwardClass k) w
  rw [forwardClass_seq, forwardClass_seq, ←MarkedClass.assoc, ←MarkedClass.assoc, t,
    MarkedClass.unit_compose, MarkedClass.unit_compose] at e
  exact e

lemma BeckChevalley.trim {E : Morita.DGAlgebra} {f : Morita.AlgebraMorphismClass E A}
    {s : Morita.AlgebraMorphismClass A B} {u : Morita.AlgebraMorphismClass A C}
      {v : Morita.AlgebraMorphismClass B D} {t : Morita.AlgebraMorphismClass C D}
    (p : BeckChevalley (f ≫ₜ s) (f ≫ₜ u) v t) (e : AdjointRetraction f) :
    BeckChevalley s u v t where
  comm := e.epi (by rw [←assoc, ←assoc, p.comm])
  leftBC := by
    rw [←p.leftBC, adjointClass_seq, forwardClass_seq, MarkedClass.assoc,
        ←MarkedClass.assoc (RestorationSquare.adjointClass f),
      e, MarkedClass.unit_compose]
  rightBC := by
    rw [←p.rightBC, adjointClass_seq, forwardClass_seq, MarkedClass.assoc,
        ←MarkedClass.assoc (RestorationSquare.adjointClass f),
      e, MarkedClass.unit_compose]

def HasBC (s : Morita.AlgebraMorphismClass A B) (t : Morita.AlgebraMorphismClass C D) : Prop :=
  ∃ u v, BeckChevalley s u v t

lemma BeckChevalley.hasBC {s : Morita.AlgebraMorphismClass A B}
    {u : Morita.AlgebraMorphismClass A C} {v : Morita.AlgebraMorphismClass B D}
    {t : Morita.AlgebraMorphismClass C D}
    (p : BeckChevalley s u v t) : HasBC s t :=
  ⟨_, _, p⟩

lemma HasBC.trans {s : Morita.AlgebraMorphismClass A B} {t : Morita.AlgebraMorphismClass C D}
    {E F : Morita.DGAlgebra} {v : Morita.AlgebraMorphismClass E F}
    (p : HasBC s t) (q : HasBC t v) : HasBC s v :=
  let ⟨_, _, a⟩ := p
  let ⟨_, _, b⟩ := q
  (a.paste b).hasBC

lemma HasBC.iso {s : Morita.AlgebraMorphismClass A B} {u : Morita.AlgebraMorphismClass A C}
    {v : Morita.AlgebraMorphismClass B D} {t : Morita.AlgebraMorphismClass C D}
    (hu : u.IsIso) (hv : v.IsIso) (w : s ≫ₜ v = u ≫ₜ t) : HasBC s t :=
  (BeckChevalley.iso hu hv w).hasBC

lemma iso_hasBC {s : Morita.AlgebraMorphismClass A B} {u : Morita.AlgebraMorphismClass A C}
    {v : Morita.AlgebraMorphismClass B D} {t : Morita.AlgebraMorphismClass C D}
    (hu : u.IsIso) (hv : v.IsIso) (w : s ≫ₜ v = u ≫ₜ t) : HasBC t s :=
  HasBC.iso hu.inv_isIso hv.inv_isIso (hu.cancel_left
    (by rw [←assoc, ←w, assoc, hv.left, comp_id, ←assoc, hu.left, id_comp]))

end RestorationSquare

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace RestorationSquare
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {A B C D : Morita.DGAlgebra}
attribute [local irreducible] Morita.QuasiFunctor.compose
open Function

namespace Transport

variable {S : Morita.AlgebraMorphism A B} {U : Morita.AlgebraMorphism A C}
  {V : Morita.AlgebraMorphism B D} {T : Morita.AlgebraMorphism C D}

abbrev PointedIso (S : Morita.AlgebraMorphism A B) (r : Morita.RightAdjoint U)
    (q : Morita.RightAdjoint V) (T : Morita.AlgebraMorphism C D) :=
  Morita.PointedEquivalence (r.pointedBimodule.comp S.pointedBimodule)
    (T.pointedBimodule.comp q.pointedBimodule)

variable {r : Morita.RightAdjoint U} {q : Morita.RightAdjoint V}

abbrev barComplex (S : Morita.AlgebraMorphism A B) (r : Morita.RightAdjoint U) :=
  (r.bimodule ⊚ S.bimodule).c () ()

def push (T : Morita.AlgebraMorphism C D) (q : Morita.RightAdjoint V) :
    D.cohomHom () () →ₗ[ℂ] (T.bimodule ⊚ q.bimodule).cohomology () () :=
  (Morita.barPairing (T.mark ())).comp (q.bimodule.leftAction.flip (q.generator ()))

lemma push_bij (T : Morita.AlgebraMorphism C D) (q : Morita.RightAdjoint V) :
    Bijective (push T q) := by
  unfold push
  rw [LinearMap.coe_comp]
  exact (T.barPairing_bij q.bimodule () ()).comp ((q.generator_corepresentable ()).bij ())

variable (e : PointedIso S r q T)

def transportClass : D.cohomHom () () →ₗ[ℂ] Morita.Cohomology (barComplex S r) :=
  e.symm.map.cohomMap.toLinearMap.comp (push T q)

lemma transportClass_eq (d) :
    transportClass e d = e.symm.map.cohomMap (T.mark () ⋈ d ▷ q.generator ()) :=
  rfl

lemma bij : Bijective (transportClass e) :=
  (e.symm.map.bijective () ()).comp (push_bij _ _)

lemma transportClass_one :
    transportClass e (D.one ()) = r.generator () ⋈ S.mark () := by
  rw [transportClass_eq, Morita.one_leftAction]
  exact e.symm.map_point

lemma transportClass_left (c : C.cohomHom () ()) (d : D.cohomHom () ()) :
    transportClass e (T.mapCohomology c ⋄ d) = c ▷ transportClass e d := by
  rw [transportClass_eq, Morita.leftAction_assoc, ← Morita.barPairing_balance, T.lift_mark,
      ← Morita.barPairing_leftAction, Morita.Zigzag.leftAction]
  rfl

lemma transportClass_right (d : D.cohomHom () ()) (b : B.cohomHom () ()) :
    transportClass e (d ⋄ V.mapCohomology b) = transportClass e d ◁ b := by
  rw [transportClass_eq, Morita.leftAction_assoc, q.generator_turn, ← Morita.actions_commute,
      ← Morita.barPairing_rightAction, Morita.Zigzag.rightAction]
  rfl

lemma transportClass_cross (c : C.cohomHom () ()) (b : B.cohomHom () ()) :
    transportClass e (T.mapCohomology c ⋄ V.mapCohomology b) = (c ▷ r.generator ()) ⋈ S.mark
      () ◁ b := by
  rw [← Morita.cohomComp_id (T.mapCohomology c), transportClass_right, transportClass_left,
      transportClass_one, Morita.barPairing_leftAction, Morita.barPairing_rightAction]

end Transport

variable {ι : Type}
open OAI.CategoryTheory.HorizontalBar Transport

private lemma directSumBasis_spans
    {X : Type} [AddCommGroup X] [Module ℂ X] {Y : Cochain}
    (f : ι → X →ₗ[ℂ] Morita.Cohomology Y)
    (h : ∀ g y, Morita.Homogeneous g y → ∃ (x : ι → X) (s : Finset ι), ∑ i ∈ s, f i (x i) = y)
    (y : Morita.Cohomology Y) :
    ∃ (x : ι → X) (s : Finset ι), ∑ i ∈ s, f i (x i) = y := by
  classical
  have pad (x : ι → X) (s u : Finset ι) (hu : s ⊆ u) :
      ∃ x' : ι → X, ∑ i ∈ s, f i (x i) = ∑ i ∈ u, f i (x' i) := by
    refine ⟨fun i => if i ∈ s then x i else 0, ?_⟩
    dsimp only
    symm
    refine (Finset.sum_subset hu ?_).symm.trans ?_
    · intro i _ hi
      rw [ite_eq_right hi, map_zero]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [ite_eq_left hi]
  induction y using Y.coh.cx.toGrading.induction with
  | H j y hy => exact h j y hy
  | A _ _ a b =>
    obtain ⟨x, s, rfl⟩ := a
    obtain ⟨z, t, rfl⟩ := b
    obtain ⟨x', hx⟩ := pad x s (s ∪ t) Finset.subset_union_left
    obtain ⟨z', hz⟩ := pad z t (s ∪ t) Finset.subset_union_right

    exact ⟨fun i => x' i + z' i, s ∪ t, by simp only [hx, hz, map_add, Finset.sum_add_distrib]⟩

lemma directSumBasis_barPairing {P : Morita.Bimodule A B} {g : ι → Degree}
    {e : ι → P.cohomology () ()}
    (h : Morita.DerivedBasis P g e) (M : Morita.RightModule A) :
    DirectSumBasis (fun i (x : M.cohomology () ()) => x ⋈ e i) where
  independent := h.independent M
  spans := directSumBasis_spans (fun i => Morita.barPairing.flip (e i)) (by
    intro v y hy
    obtain ⟨s, x, -, w⟩ := h.spans M v y hy
    exact ⟨x, s, w⟩)

private lemma plays_iff {P : Morita.Bimodule A B} (e : ι → P.cohomology () ())
    (X : Morita.Bimodule C A) :
    DirectSumBasis (fun i (x : X.cohomology () ()) => x ⋈ e i) ↔
    ShiftedRegular.PairingBasis (X.insertPair P () () ()) e :=
  Iff.rfl

private lemma via_loom {P : Morita.Bimodule A B} (e : ι → P.cohomology () ())
    (X : Morita.Bimodule C A) :
    DirectSumBasis (fun i (x : X.cohomology () ()) => x ⋈ e i) ↔
    ShiftedRegular.PairingBasis (((X.underlying.right ()).barData (P.underlying.left ())).at0 ())
      e :=
  plays_iff e X

lemma directSumBasis_barPairing' {P : Morita.Bimodule A B} {g : ι → Degree}
    {e : ι → P.cohomology () ()}
    (h : Morita.DerivedBasis P g e) (X : Morita.Bimodule C A) :
    DirectSumBasis (fun i (x : X.cohomology () ()) => x ⋈ e i) := by
  let M := X.resL (C.scalar ())
  have w : X.underlying.right () = M.underlying.right () := rfl
  rw [via_loom, w]
  exact (via_loom e M).mp (directSumBasis_barPairing h M)

variable {S : Morita.AlgebraMorphism A B} {U : Morita.AlgebraMorphism A C}
  {V : Morita.AlgebraMorphism B D} {T : Morita.AlgebraMorphism C D}
variable {g : ι → Degree} {e : ι → Morita.AlgebraCohomology B}

attribute [local irreducible] Morita.Bimodule.comp

private lemma cross_directSumBasis
    {X X' Y Y' : Type}
    [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y] [AddCommGroup Y']
    [Module ℂ X] [Module ℂ X'] [Module ℂ Y] [Module ℂ Y']
    {p : ι → X → Y} {p' : ι → X' → Y'}
    (f : X →ₗ[ℂ] X') (g : Y →ₗ[ℂ] Y') (h : Bijective f) (k : Bijective g)
    (b : DirectSumBasis p') (w : ∀ i x, g (p i x) = p' i (f x)) :
    DirectSumBasis p :=
  (DirectSumBasis.via f g h k w).mpr b

private lemma via_cross {r : Morita.RightAdjoint U} {q : Morita.RightAdjoint V}
    (a : PointedIso S r q T)
    (b : ι → B.cohomHom () ())
    (l : DirectSumBasis (fun i (x : r.bimodule.cohomology () ()) => x ⋈ (S.mark () ◁ b i))) :
    DirectSumBasis (fun i (x : C.cohomHom () ()) => T.mapCohomology x ⋄ V.mapCohomology (b i)) :=
  cross_directSumBasis (r.bimodule.leftAction.flip (r.generator ())) (transportClass a)
    ((r.generator_corepresentable ()).bij ()) (bij a) l (fun i x => transportClass_cross a x (b i))

lemma directSumBasis_across (p : Morita.BaseChangeSquare S U V T)
    (h : Morita.ExtensionBasis S g e) :
    DirectSumBasis (fun i x => T.ring x * V.ring (e i)) := by
  obtain ⟨r, q, -, -, ⟨a⟩⟩ := p.horizontal
  change DirectSumBasis (fun i (x : C.cohomHom () ()) => T.mapCohomology x ⋄ V.mapCohomology
      (e i).val)
  exact via_cross a _ (directSumBasis_barPairing' h.basis r.bimodule)

lemma extensionBasis_across (p : Morita.BaseChangeSquare S U V T)
    (h : Morita.ExtensionBasis S g e) :
    Morita.ExtensionBasis T g (fun i => V.ring (e i)) :=
  Morita.ExtensionBasis.build (fun i => V.mapCohomology.map_degree (h.degree i))
    (directSumBasis_across p h).independent (directSumBasis_across p h).spans

end RestorationSquare

end

end OAI.Geometry.ExoticSphere
