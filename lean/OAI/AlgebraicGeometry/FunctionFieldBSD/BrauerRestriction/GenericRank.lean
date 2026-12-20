module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BrauerRestriction.TwistedRank
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.GenericLine
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sections
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Integral
import OAI.NumberTheory.Transcendence.Geo.Log.Pole
import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap

/-!
# Generic rank one

A nonzero section with vanishing two-by-two minors gives a GenericLine.
-/

public section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Slab

private lemma unit_of_isBC {K R M ι : Type*}
    [CommRing K] [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module K M] [Finite ι]
    (hK : IsField K) {σ : K →+* R} {f : M → ι → R} (h : IsBC σ f) {m : M} (hm : m ≠ 0) :
    ∃ a, IsUnit (f m a) := by
  let := hK.toField
  by_contra! r
  have hu := (IsBC.pi (fun _ => IsBC.ringHom (IsLocalRing.residue R))).comp h
  apply hm
  apply hu.field_injective
  refine Eq.trans ?_ hu.map_zero.symm
  exact funext (fun a => (IsLocalRing.residue_eq_zero_iff _).mpr (r a))

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
  {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]

lemma unit_generic_vec {P : X.TB i} (h : P.Neutral) {s : P.sheaf.Sections}
    (hs : s ≠ 0) (p : X.GeomPt) (hp : p.center = genericPoint X) :
    ∃ a, IsUnit (p.r0 (P.vec s a)) := by
  have hK : IsField (X.Os p.center) := by
    rw [hp]
    let := X.fieldGeneric
    exact Field.toIsField _
  have hne : s p.center () ≠ 0 :=
    fun e => hs (h.vb.sections_stalk_injective p.center e)
  obtain ⟨a, ha⟩ := unit_of_isBC hK (h.bc p) hne
  refine ⟨a, ?_⟩
  change IsUnit (p.r0 (P.coords.raw (fun x => s x ()) a))
  rwa [P.coords.eval_raw_apply]

lemma genericLine_of_minors {A : X.TB i} {B : X.TB j} {g : X.Gerb}
    (hA : A.Charge g) (h : (A.tensor B).Neutral)
    {s : (A.tensor B).sheaf.Sections} (hs : s ≠ 0)
    (hm : minors ((A.tensor B).vec s) = 0) :
    g.GenericLine := by
  let η := X.fromSpecStalk (genericPoint X)
  have r := (h.reg_vec s).pull η
  rw [Scheme.TB.pull_tensor] at r
  refine exists_clearer (hA.pull η) r ?_ ?_
  · rw [← comp_minors, hm, Matrix.vmap_zero]
  · intro p
    have c : (p.push η).center = genericPoint X := by
      have e : p.center = IsLocalRing.closedPoint _ :=
        @Subsingleton.elim (PrimeSpectrum X.functionField) inferInstance ..
      change η p.center = _
      rw [e]
      exact X.fromSpecStalk_closedPoint
    obtain ⟨a, ha⟩ := unit_generic_vec h hs (p.push η) c
    refine ⟨a, ?_⟩
    rw [Function.comp_apply, Scheme.eval_r0]
    exact ha.map _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Slab
