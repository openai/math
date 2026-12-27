module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Choir
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Keel

/-! From weighted Kummer invariants to the local pairing. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song

open Common Filter Function Topology
open scoped Nat LocalNorm

variable [Palette] {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}

local notation "Ka" => AlgebraicClosure K
local notation "G" => GalAbs K
local notation "rest" => GalAbs.ratRest e
local notation "β" g:max => Units.val (beta p (rest g))
local notation "O" => Gauss ℤ_[p]
local notation "pr" => PadicInt.toZModPow
local notation "drop" => gRed p
local notation "T" => P4.MatRep.toCRep (refE.cof.over p e)
local notation "gal" g:max => AlgEquiv.restrictScalars ℚ (g : G)
local notation "extPts" => refE.extend K Ka
local notation "alp" => alpha ℤ_[p]

open CRep

variable {B : Rod p e} {t m n : ℕ} {M I : Type}
    {y : M → refE.pts (AlgebraicClosure K)} {wt : M → ℤ_[p]}
    {b : (Gauss ℤ_[p])ˣ}

namespace Choir

variable (C : Choir p e t m n y wt b I)

/-- Finite-level dual basis weighted sum, with CM factor. -/
def moment [Fintype I] (w : Gauss ℤ) (k : I → ℤ_[p]) : refE.cofShape → ℤ_[p] :=
  cross _ (gDelta * (gCast _ w *
    (∑ i, (wt (C.tail i) * k i) • (C.v i)⁻¹.val)))

def Plays [Fintype I] (w : Gauss ℤ) (h : ℕ)
    (z : (T).Z1) (k : G → I → ℤ_[p]) : Prop :=
  ∀ g j, pr h (z g j) = pr h (C.moment w (k g) j)

/-- The finite-level cup giving the pairing, with a factor t on both sides. -/
lemma entry [Fintype I] (a : Beat B) {w : Gauss ℤ} {h : ℕ} (hn : h ≤ n)
    {z : (T).Z1} {k : G → I → ℤ_[p]} (hz : C.Plays w h z k)
    (c : (T).Z1) (hc : ∀ g, a.val g = alp (c g)) (g f : G) :
    (t : ZMod (p.val ^ h)) * pr h (refE.brace (z g) ((T).ρ g (c f))) =
      ∑ i, pr h (k g i) * C.key (a.byCM w) h f (C.τ g i) := by
  have he : pr h ∘ z g = pr h ∘ C.moment w (k g) := funext (hz g)
  rw [refE.map_brace, he, ← refE.map_brace, Choir.moment, brace_cross_delta,
      alp_act p e (B.fixes g), ← hc]

  rw [Finset.mul_sum, Finset.sum_mul, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, map_mul, map_mul,
      key, C.tail_τ, mul_comm (pr h (wt (C.tail i))) (pr h _), mul_left_comm, mul_assoc]
  congr 2
  rw [← map_natCast (pr h) t, ← map_mul, ← smul_eq_mul (t : ℤ_[p]), ← map_smul,
      Algebra.smul_def, map_natCast, Beat.key, pr_trace, pr_trace]
  change _ = gTrace (drop h (_ * ((t : O) * (gCast _ w * a.val f))))
  have rel :
      drop h (C.v i)⁻¹.val * drop h (β g) = drop h (C.v (C.τ g i))⁻¹.val := by
    apply ((C.v (C.τ g i)).isUnit.map (drop h)).mul_left_inj.mp
    rw [mul_assoc, ← map_mul, drop_lower hn (C.relabel B g i),
      ← map_mul, ← map_mul]
    simp
  congr 1
  simp only [map_mul]
  rw [← rel]
  ring

end Choir

/-- The cocycle can be approximated uniformly by the finite moments. -/
def Forecast (U : Score B) (t m : ℕ) (y : M → refE.pts Ka)
    (wt : M → ℤ_[p]) (b : Oˣ) (w : Gauss ℤ) (z : (T).Z1) : Prop :=
  ∀ h : ℕ, ∀ᶠ n in atTop,
    ∃ (I : Type) (_ : Fintype I) (C : Choir p e t m n y wt b I)
      (k : G → I → ℤ_[p]),
      HasRoot e C.τ (C.gated U) (fun g i => pr h (k g i)) ∧
      C.Plays w h z k

omit [Palette] in
private lemma tight (x y : ℚ_[p])
    (h : ∀ n : ℕ, QModZ.ofPadic (x / (p.val : ℚ_[p])^n) =
      QModZ.ofPadic (y / (p.val : ℚ_[p])^n)) :
    x = y := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg _) (@Padic.norm_p_lt_one p.val _)) ?_
  intro n
  specialize h n
  rwa [QModZ.ofPadic_eq_iff, ← sub_div, norm_div, norm_pow,
      div_le_one (pow_pos (norm_pos_iff.mpr (NeZero.ne _)) _)] at h

/-- The limit calculation as an equality of local periods. -/
theorem Forecast.cadence [Finite M] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {U : Score B} {w : Gauss ℤ} {z : (T).Z1}
    (hz : Forecast U t m y wt b w z)
    (hb : gN b = 1)
    (hy : ∀ i, U.modulus • y i ∉ B.H) (hf : ∀ g : G, ∀ i, gal g • y i = y i)
    {d : ℕ} (hd : 0 < d) (hy' : ∀ i, d • y i = 0)
    (P : refE.pts K) (hx : extPts P ∈ B.H)
    {D : M → K}
    (hD : ∀ a : Beat B, a.x = cmEt e.toRatAlgHom w (extPts P) →
      U.Quiet a ∧ ∀ i, U.HasRate (y i) a (D i)) :
    (t : ℚ_[p]) * (refE.keelZ p e (H1.mk z) P : ℚ_[p]) =
      -(chord b : ℚ_[p]) *
        (∑ᶠ i, (wt i : ℚ_[p]) * Algebra.trace ℚ_[p] K (D i)) /
          (p.val : ℚ_[p])^m := by
  obtain ⟨c,a,eq,x,ac⟩ := Beat.of_point P hx
  obtain ⟨hq,hD⟩ := hD (a.byCM w) (by rw [← x]; rfl)
  apply tight
  intro h
  obtain ⟨n,hn,ans,I,_,C,k,root,play⟩ :=
    ((eventually_ge_atTop h).and
      ((choir U _ hq hy hf hd hy' hD t h m wt hb).and (hz h))).exists

  rw [← echoes_iff.mp (ans C) _ root,
      mul_div_assoc, ← nsmul_eq_mul, map_nsmul, QModZ.ofPadic_step,
      refE.keelZ_apply_swap, eq, tateZ.padicStep_inv_cup, ← map_nsmul]
  congr 1
  funext g f
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul]
  exact C.entry a hn play c ac g f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
