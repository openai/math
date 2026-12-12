module

public import OAI.NumberTheory.EffectiveVojta.ContactCode.Exclusions
public import OAI.NumberTheory.EffectiveVojta.ChartTransitions
public import OAI.NumberTheory.EffectiveVojta.PatchGraphEquations
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens
import OAI.NumberTheory.Vojta.Geometry.Counting.ContactIndicator

/-!
# Encoding contact data from a model

The model input uses the same field element codes throughout, including
for coefficients in the ring of S-integers. It consists of

* A list of generators for the excluded primes, flattened to one list of field elements.
* An affine cover of the model with coordinates generating each patch ring over the S-integers.
* Graph equations for the identification of generic fibres. Coordinates on the source patch
  come first, followed by those on the model patch. Include patch equations where needed.
* Equations on each model patch for the support of the closed subscheme.

The conversion from `ModelInput` to `ContactCode` is primitive recursive.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.EffectiveVojta

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}

namespace ModelContact

/-- Use a model with a specified closed subscheme. -/
noncomputable def ofIdeal (M : ReductionModel π) (I : M.Y.IdealSheafData)
    (h : ((I.comap M.j).support : Set X) = D) : ModelContact π D where
  toReductionModel := M
  target := I.support
  closed := I.support.isClosed
  preimage := by
    rw [I.support_comap] at h
    exact h

variable (m : ModelContact π D)

/-- Any ideal-generating equations on an affine chart work. -/
theorem equations_of_generators (I : m.Y.IdealSheafData)
    (he : m.target = I.support) (q : Patch m.model)
    (B : List (MvPolynomial (Fin q.n) (countingBase m.S)))
    (h : Ideal.span {b | b ∈ B.map q.substitution} = I.ideal ⟨q.U, q.aff⟩) :
    m.Equations q B := by
  intro y hy
  rw [he]
  change y ∈ I.support ↔ _
  rw [I.mem_support_iff_of_mem (U := ⟨q.U, q.aff⟩) hy, ← h, Scheme.zeroLocus_span,
    Scheme.mem_zeroLocus_iff]
  change (∀ b ∈ B.map q.substitution, _) ↔ _
  rw [List.forall_mem_map]
  refine forall_congr' fun b => forall_congr' fun _ => not_congr ?_
  rw [← q.corr_substitution b y hy]
  exact m.Y.mem_basicOpen _ _ hy

/-- Equations in the encoding (as used by `ChartAt`). -/
def EncodesTarget (q : Patch m.model) (α : k) (ps : List Poly) : Prop :=
  ∃ B, m.Equations q B ∧ ps.map (Poly.val · α q.n) =
    B.map (MvPolynomial.map (countingBase m.S).val.toRingHom)

theorem exists_encodesTarget (q : Patch m.model) {α : k} {k₀ : Coeff}
    (hα : k₀.Represents α) : ∃ ps, m.EncodesTarget q α ps := by
  have := countingBase_finiteType m.S
  have : IsNoetherianRing (countingBase m.S) :=
    Algebra.FiniteType.isNoetherianRing ℤ _
  have := QuasiCompact.compactSpace_of_compactSpace m.model
  have := LocallyOfFiniteType.isLocallyNoetherian m.model
  have : AlgebraicGeometry.IsNoetherian m.Y := {}
  obtain ⟨B, hB⟩ := q.exists_equations m.target m.closed
  obtain ⟨ps, e⟩ := (Poly.val_surjective hα q.n).list_map
    (B.map (MvPolynomial.map (countingBase m.S).val.toRingHom))
  exact ⟨ps, B, hB, e⟩

/-- The model graph is simply a chart transition **in X** from the
source patch to the generic fibre of a model patch.  For instance, if using
`ContactCode` directly with local data in place of graph equations,
`Routes.Valid.transition` applies: route into some intermediate patch
and then follow the transition to this one. -/
theorem graph_iff_transition (a : Patch π) (q : Patch m.model) (α : k) (r : Recipe) :
    m.Graph α a q r ↔ a.Transition (q.pullback m.pb) α r := by
  simp only [Graph, Scheme.pt.support_pt, Patch.Transition, q.pullback_coord]
  rfl

end ModelContact

/-- Model data: exclusion guards; list (for each chart): ((arity,
graph equations), target equations). -/
abbrev ModelInput := List Coeff × List ((ℕ × List Poly) × List Poly)

namespace ModelInput

abbrev Piece := (ℕ × List Poly) × List Poly

def Piece.Valid (m : ModelContact π D) (a : Patch π) (α : k)
    (q : Patch m.model) (p : Piece) : Prop :=
  p.1.1 = q.n ∧ GraphEqs a (q.pullback m.pb) (𝟙 X) α p.1.2 ∧
    m.EncodesTarget q α p.2

/-- Each piece corresponds to a chart; corresponding charts cover the model. -/
def Valid (m : ModelContact π D) (a : Patch π) (α : k) (i : ModelInput) : Prop :=
  ContactCode.Covers α m.S i.1 ∧
  (∀ p ∈ i.2, ∃ q, Piece.Valid m a α q p) ∧
  (∀ y : m.Y, ∃ p ∈ i.2, ∃ q, Piece.Valid m a α q p ∧ y ∈ q.U)

def Piece.compile (n : ℕ) (p : Piece) : Recipe × List Poly :=
  (Recipe.graph n p.1.1 p.1.2, p.2)

def compile (n : ℕ) (i : ModelInput) : ContactCode :=
  (i.1, false, i.2.map (Piece.compile n))

section

open Primrec
attribute [local irreducible] Primrec

theorem Piece.primrec_compile : Primrec₂ Piece.compile :=
  .mk (pair (Recipe.primrec_graph.comp (pair fst (fst.comp snd))) (snd.comp snd))

theorem primrec_compile : Primrec₂ compile :=
  .mk (pair (fst.comp snd) (pair (const _)
    ((snd.comp snd).list_map (.mk (Piece.primrec_compile.comp (fst.comp fst) snd)))))

end

theorem Piece.Valid.sound {m : ModelContact π D} {a : Patch π} {α : k}
    {q : Patch m.model} {p : Piece} (h : Piece.Valid m a α q p) :
    m.ChartAt α a q (p.compile a.n) := by
  rw [Piece.compile, h.1]
  exact ⟨(m.graph_iff_transition a q α _).mpr (GraphEqs.transition h.2.1), h.2.2⟩

theorem Valid.sound {m : ModelContact π D} {a : Patch π} {α : k}
    {i : ModelInput} (h : Valid m a α i) : m.Presented α a (i.compile a.n) where
  flag := rfl
  omits := h.1
  chart := by
    intro p hp
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨q, hq⟩ := h.2.1 p hp'
    exact ⟨q, hq.sound⟩
  cover y := by
    obtain ⟨p, hp, q, hq, hx⟩ := h.2.2 y
    exact ⟨_, List.mem_map_of_mem hp, q, hq.sound, hx⟩

theorem exists_valid [IsSeparated π] (m : ModelContact π D) (a : Patch π)
    {α : k} {k₀ : Coeff} (hα : k₀.Represents α) : ∃ i, Valid m a α i := by
  obtain ⟨gs, hg⟩ := ContactCode.exists_covers α m.S
  obtain ⟨qs, hqs⟩ := Patch.exists_cover m.model
  have each (q : Patch m.model) : ∃ p, Piece.Valid m a α q p := by
    obtain ⟨E, he⟩ := exists_graphEqs a (q.pullback m.pb) (𝟙 X) (Category.id_comp π) hα
    obtain ⟨ps, hp⟩ := m.exists_encodesTarget q hα
    exact ⟨((q.n, E), ps), rfl, he, hp⟩
  choose p hp using each
  refine ⟨(gs, qs.map p), hg, ?_, ?_⟩
  · intro _ h
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
    exact ⟨q, hp q⟩
  · intro y
    obtain ⟨q, hq, hy⟩ := hqs y
    exact ⟨_, List.mem_map_of_mem hq, q, hp q, hy⟩

end ModelInput

end OAI.NumberTheory.EffectiveVojta

namespace OAI.NumberTheory.EffectiveVojta.Patch

/-- For e.g. a local-law rather than graph presentation of the identification,
here is a lemma for using the model patch equations themselves on the
generic-fibre patch. Just read each equation using coefficient inclusion.
Adapted from `encodes_of_span` to a change of base. -/
theorem encodes_pullback {R k : Type} [CommRing R] [Field k] {X Y : Scheme.{0}}
    {π : X ⟶ Sp k} {ρ : Y ⟶ Sp R} (q : Patch ρ)
    (f : R →+* k) {j : X ⟶ Y} (pb : IsPullback j π ρ (Sp.map f))
    (B : Set (MvPolynomial (Fin q.n) R)) (h : Ideal.span B = q.ideal)
    (α : k) (ps : List Poly)
    (he : {b | b ∈ ps.map (Poly.val · α q.n)} = MvPolynomial.map f '' B) :
    EqPatch.Encodes (q.n, ps) α (q.pullback pb) := by
  refine ⟨rfl, fun {F} _ _ ys => ?_⟩
  let := ((algebraMap k F).comp f).toAlgebra
  have hp : (Sp.map f).pt (Sp.pt (algebraMap k F)) = Sp.pt (algebraMap R F) := by
    rw [Sp.map_pt, Sp.toRingHom_pt]; rfl
  suffices EqPatch.Holds (q.n, ps) (algebraMap k F α) ys ↔
      ∃ y : Y.pt F, ρ.pt y = Sp.pt (algebraMap R F) ∧ y.support ∈ q.U ∧ q.coord y = ys by
    simp_rw [this, q.pullback_coord]
    constructor
    · rintro ⟨y, hy, hq, e⟩
      let x := pb.ptLift y _ (hy.trans hp.symm)
      have hx : j.pt x = y := pb.ptLift_fst ..
      refine ⟨x, pb.ptLift_snd .., ?_, hx ▸ e⟩
      change j x.support ∈ q.U
      rw [← Scheme.pt.support_pt, hx]
      exact hq
    · rintro ⟨x, hx, hq, e⟩
      exact ⟨_, by rw [pb.pt_comm, hx, hp], by rw [Scheme.pt.support_pt]; exact hq, e⟩
  by_cases hl : ys.length = q.n
  swap
  · refine iff_of_false (fun h => hl h.1) ?_
    rintro ⟨y, _, _, rfl⟩
    exact hl (q.length_coord y)
  obtain ⟨v, rfl⟩ : ∃ v : Fin q.n → F, List.ofFn v = ys := by
    rw [← hl]
    exact ⟨_, List.ofFn_get ys⟩
  simp only [coord, List.ofFn_inj, ← ideal_le_ker_iff]
  rw [← h, Ideal.span_le]
  have H (p : Poly) (b : MvPolynomial (Fin q.n) R)
      (hb : p.val α q.n = b.map f) :
      p.eval (algebraMap k F α) (List.ofFn v) = MvPolynomial.aeval v b := by
    rw [Poly.eval_ofFn', hb, MvPolynomial.eval₂_map]
    rfl
  constructor
  · intro hv b hb
    obtain ⟨p, hp, e⟩ := List.mem_map.mp (he.symm.subset ⟨b, hb, rfl⟩)
    exact RingHom.mem_ker.mpr ((H p b e).symm.trans (hv.2 _ hp))
  · intro hs
    refine ⟨hl, fun p hp => ?_⟩
    obtain ⟨b, hb, e⟩ := he.subset (List.mem_map_of_mem hp)
    exact (H p b e.symm).trans (RingHom.mem_ker.mp (hs hb))

end OAI.NumberTheory.EffectiveVojta.Patch
