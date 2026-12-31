module

public import OAI.Analysis.AsymptoticField.Flow.Linear
public import OAI.Analysis.AsymptoticField.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Two-way fundamental matrices from linear stability
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace Flow

open Set
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

set_option autoImplicit false

variable [Scale] {n : ℕ}

/-- A fundamental matrix and its inverse transpose. -/
structure Fundamental (H : 𝓡 → AsymptoticMatrix n n) (I : Set 𝓡) (a : 𝓡) (G : ℝ)
    (F R : 𝓡 → AsymptoticMatrix n n) : Prop where
  start : F a = 1
  bound : ∀ t ∈ I, ‖F t‖ ≤ G
  rev_bound : ∀ t ∈ I, ‖R t‖ ≤ G
  path : CTraj (fun t X => H t * X) F I
  rev : CTraj (fun t X => -(H t)ᵀ * X) R I
  inv : ∀ t ∈ I, R t * (F t)ᵀ = 1

private lemma CTraj.of_segments
    {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {I : Set 𝓡} {a} {y : 𝓡 → X} {v : 𝓡 → X → X}
    (ho : I.OrdConnected) (ha : a ∈ I) (hy : NearlyInternalOn y I)
      (hv : NearlyInternalOn (fun t => v t (y t)) I)
    (hd : ∀ b ∈ I, ∀ t ∈ uIcc a b, HasDerivWithinAt y (v t (y t)) (uIcc a b) t) :
    CTraj v y I :=
  let eqn t ht := sub_eq_iff_eq_add.mp
    (intervalIntegral_eq_sub (hy.mono (ho.uIcc_subset ha ht)) (hd t ht)).symm
  ⟨hy, fun t ht => ((hasDerivWithinAt_intervalIntegral ho hv ha ht).add_const _).congr eqn (eqn t ht)⟩

/-- If linear propagation on every subinterval satisfies bound G, in
both directions, so do the fundamental matrix based at a and its inverse transpose.

For stability from matrix bounds, see Quantitative.lean. -/
lemma fundamental {H : 𝓡 → AsymptoticMatrix n n} {I : Set 𝓡} {a G}
    (h : NearlyInternalOn H I) (ho : I.OrdConnected) (ha : a ∈ I)
    (hs : ∀ s ∈ I, ∀ t ∈ I, LinStable (fun t x => H t *ᵥ x) s t G) :
    ∃ F R, Fundamental H I a G F R := by
  let P := cflow (fun t x => H t *ᵥ x)
  let U s t := Matrix.of fun i j => P s t (Pi.single j 1) i
  have val s (cs : s ∈ I) t (ct : t ∈ I) x : U s t *ᵥ x = P s t x := by
    let L := (hs s cs t ct).prop.toLinearMap
    have e : U s t = LinearMap.toMatrix' L :=
      Matrix.ext fun i j => (LinearMap.toMatrix'_apply L i j).symm
    rw [e, LinearMap.toMatrix'_mulVec]
    rfl
  have inv s (cs : s ∈ I) t (ct : t ∈ I) : U s t * U t s = 1 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have d := (hs t ct s cs).traj (Pi.single i 1)
    rw [uIcc_comm] at d
    rw [← Matrix.mulVec_mulVec, val _ cs _ ct, val _ ct _ cs, Matrix.one_mulVec]
    exact ((hs s cs t ct).cflow_eq d).trans cflow_self
  have bound s (cs : s ∈ I) t (ct : t ∈ I) : ‖U s t‖ ≤ G := by
    have k := hs s cs t ct
    refine (Matrix.norm_le_iff k.nonneg).mpr fun i j =>
      (norm_le_pi_norm _ i).trans ((k.cflow_bound (Pi.single j 1)).trans ?_)
    rw [Pi.norm_single, norm_one, mul_one]
  have ni (l r) (hl : NearlyInternalOn l I) (hr : NearlyInternalOn r I)
      (ml : MapsTo l I I) (mr : MapsTo r I I) :
      NearlyInternalOn (fun t => U (l t) (r t)) I :=
    .matrix_of (.pi fun _ => .pi fun _ =>
      (NearlyInternalOn.cflow ((h.comp NearlyInternalOn.id.snd.fst fun _ hz =>
        ho.uIcc_subset (ml hz.1) (mr hz.1) hz.2).mulVec NearlyInternalOn.id.snd.snd) hl hr (.const _)
        (fun _ ht => (hs _ (ml ht) _ (mr ht)).good _)).apply _)
  -- Take transfers from and to a.
  have nf := ni _ _ (.const a) .id (fun _ _ => ha) (fun _ h => h)
  have nr := (ni _ _ .id (.const a) (fun _ h => h) (fun _ _ => ha)).transpose
  refine ⟨U a, fun t => (U t a)ᵀ, ?_, bound _ ha,
    fun _ ht => (Matrix.norm_transpose _).trans_le (bound _ ht _ ha),
    .of_segments ho ha nf (h.matMul nf) ?_,
    .of_segments ho ha nr (h.transpose.neg.matMul nr) ?_,
    fun t ht => by rw [← Matrix.transpose_mul, inv _ ha _ ht, Matrix.transpose_one]⟩
  · exact Matrix.ext_of_mulVec_single fun i =>
      (val _ ha _ ha _).trans (cflow_self.trans (Matrix.one_mulVec _).symm)
  · intro b hb t ht
    refine hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr fun j => ?_
    exact hasDerivWithinAt_pi.mp ((hs _ ha _ hb).cflow_deriv ht (Pi.single j 1)) i
  · intro b hb t ht
    have ct := ho.uIcc_subset ha hb ht
    rw [uIcc_comm] at ht ⊢
    rw [neg_mul, ← Matrix.transpose_mul]
    refine hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr fun j => ?_
    have k := (hs _ hb _ ha).cflow_start_deriv ht (Pi.single i 1)
    change HasDerivWithinAt _ (-P t a (H t *ᵥ _)) _ _ at k
    rw [← val _ ct _ ha, Matrix.mulVec_single_one] at k
    exact hasDerivWithinAt_pi.mp k j

end Flow

end

end OAI.Analysis.AsymptoticField
