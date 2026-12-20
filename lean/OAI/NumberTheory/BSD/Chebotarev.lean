module
public import OAI.NumberTheory.BSD.C03.Lit.Defs
public import OAI.NumberTheory.BSD.LogPrime
public import OAI.NumberTheory.RankCircuits.Place.Frobenius
import OAI.NumberTheory.RankCircuits.Place.Inertia

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open Filter Module RankCircuits Real ShaFiniteness
open scoped Classical Topology

namespace Spot
variable {K F : Amb} [NumberField K] [NumberField F] {p : Nat.Primes}

/-- An arithmetic Frobenius at the place (when Galois). -/
def frob (v : Spot K (some p)) : Gal(K/ℚ) := frobeniusAt v.rep

omit [NumberField K] in
lemma abs_eq_rep (v : Spot K (some p)) (x : K) : v.abs x = ‖v.rep x‖ :=
  congrArg (fun w => w.abs x) (mk_rep v).symm

@[simp] lemma frob_finite (e : FinEmb K p) : (finite e).frob = frobeniusAt e := by
  unfold frob frobeniusAt
  congr 1
  ext σ
  unfold IsFrobenius
  simp only [← map_pow, ← map_sub]
  apply forall_congr'; intro x
  rw [← (finite e).abs_eq_rep x, ← (finite e).abs_eq_rep]
  rfl

variable [IsGalois ℚ K] [IsGalois ℚ F]

lemma frob_spec (v : Spot K (some p)) (x : K) (h : v.abs x ≤ 1) :
    v.abs (v.frob x - x ^ p.val) < 1 := by
  rw [abs_eq_rep] at h
  rw [abs_eq_rep, map_sub, map_pow]
  exact pad_frob_spec v.rep x h

lemma eq_frob (hu : Unram K p) {v : Spot K (some p)} {g : Gal(K/ℚ)}
    (h : ∀ x, v.abs x ≤ 1 → v.abs (g x - x ^ p.val) < 1) : g = v.frob := by
  simp only [abs_eq_rep, map_sub, map_pow] at h
  exact pad_frob_unique hu h

lemma abs_frob (v : Spot K (some p)) (x : K) :
    v.abs (v.frob x) = v.abs x := by
  rw [abs_eq_rep, abs_eq_rep]
  exact DFunLike.congr_fun (pad_frob_spec v.rep).av x

lemma frob_restrict (v : Spot K (some p)) (h : F ≤ K) (hu : Unram F p) (x : F) :
    IntermediateField.inclusion h ((v.restrict h).frob x) =
      v.frob (IntermediateField.inclusion h x) := by
  let := (IntermediateField.inclusion h).toAlgebra
  let g := v.frob.restrictNormal F
  have hc (y : F) :
      IntermediateField.inclusion h (g y) = v.frob (IntermediateField.inclusion h y) :=
    v.frob.restrictNormal_commutes F y
  rw [← hc]
  have hg : g = (v.restrict h).frob := by
    refine eq_frob hu (fun y => ?_)
    rw [restrict_abs, restrict_abs, map_sub, map_pow, hc]
    exact v.frob_spec _
  rw [hg]

end Spot

class Chebotarev : Prop where
  window (K : Amb) [NumberField K] [IsGalois ℚ K] (g : Gal(K/ℚ)) (a b : ℝ) :
    Tendsto (fun x => ∑ p ∈ primesOC (x+a) (x+b),
      ∑ v : Spot K (some p) with v.frob = g,
        v.weight * primeMass p)
      atTop (𝓝 (max (b - a) 0 / finrank ℚ K))
  theta (K : Amb) [NumberField K] [IsGalois ℚ K] (g : Gal(K/ℚ)) (a b : ℝ) :
    Tendsto (fun x => ∑ p ∈ primesOC (x+a) (x+b),
      ∑ v : Spot K (some p) with v.frob = g,
        v.weight * (logp p / exp x))
      atTop (𝓝 (max (exp b - exp a) 0 / finrank ℚ K))
  window_emb (K : Amb) [NumberField K] [IsGalois ℚ K] (g : Gal(K/ℚ)) (a b : ℝ) :
    Tendsto (fun x => ∑ p ∈ primesOC (x+a) (x+b),
      ∑ v : FinEmb K p with frobeniusAt v = g,
        (finrank ℚ K : ℝ)⁻¹ * primeMass p)
      atTop (𝓝 (max (b - a) 0 / finrank ℚ K))
  theta_emb (K : Amb) [NumberField K] [IsGalois ℚ K] (g : Gal(K/ℚ)) (a b : ℝ) :
    Tendsto (fun x => ∑ p ∈ primesOC (x+a) (x+b),
      ∑ v : FinEmb K p with frobeniusAt v = g,
        (finrank ℚ K : ℝ)⁻¹ * (logp p / exp x))
      atTop (𝓝 (max (exp b - exp a) 0 / finrank ℚ K))

end OAI.NumberTheory.BSD
