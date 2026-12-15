module

public import OAI.NumberTheory.Beal.Gauss.Arch
public import OAI.NumberTheory.Beal.Gauss.Coefficients

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped BigOperators

structure Params (K ν : Type) [Field K] [NumberField K] where
  V : Finset (FinPlace K)
  t : ℝ
  ht : 0 < t
  w : ν → ℝ
  w₁ : (K →+* ℂ) → ν → ℝ
  w₂ : (K →+* ℂ) → ν → ℝ
  q : ℝ
  hq : 0 ≤ q

variable {K A ν : Type} [Field K] [NumberField K] [Field A]
  {i : K →+* A}

def Params.radius (d : Params K ν) (σ : K →+* ℂ) (j : ν) :=
  (d.w₁ σ j - d.w j + d.q * (d.w₂ σ j - d.w j)) / d.t

abbrev Profile (S : System i) (ν : Type) :=
  PriceAt S.B → (ν → ℝ) → ℝ

/-- product formula inequality anchored at `c` (typically the distinguished cold price).
The profile `f` specifies prices at different weights. -/
def PolynomialFormula (S : System i) (d : Params K ν)
    (M : (K →+* ℂ) → ℝ) (f : Profile S ν) (c : ℝ) : Prop :=
  ∑ v ∈ d.V, v.place.weight * S.mean v d.t (fun s => c - f (S.lab s) d.w) ≤
    𝔼 σ, (d.t * M σ + (f S.cold (d.w₁ σ) - c) + d.q * (f S.cold (d.w₂ σ) - c))

variable {S : System i} {d : Params K ν} {M : (K →+* ℂ) → ℝ}
variable {f g : Profile S ν} {c b : ℝ}

def Bounded (S : System i) (f : Profile S ν) :=
  ∀ v t w, Mean.Bdd (fun s : S.Ω v t => f (S.lab s) w)

theorem PolynomialFormula.transfer (hs : Core S) {n : ℝ} (hn : 0 < n)
    (h : PolynomialFormula S d (fun σ => n * M σ) g b) (hg : Bounded S g) (hf : Bounded S f)
    (hfg : ∀ (p : PriceAt S.B), Good S.arena p → ∀ w,
      g p w - b ≤ n * (f p w - c)) : PolynomialFormula S d M f c := by
  unfold PolynomialFormula at *
  apply le_of_mul_le_mul_left _ hn
  refine le_trans ?_ (h.trans ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_left_comm n, ← Mean.mul]
    apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
    apply Mean.mono _ (((Mean.Bdd.const _).sub (hf _ _ _)).smul n)
      ((Mean.Bdd.const _).sub (hg _ _ _))
    intro s
    change n * (c - _) ≤ b - _
    rw [← neg_sub, mul_neg, ← neg_sub (g _ _), neg_le_neg_iff]
    exact hfg _ (hs.good s) _
  · rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun σ _ => ?_
    rw [mul_add, mul_add, mul_left_comm n d.t, mul_left_comm n d.q]
    exact add_le_add (add_le_add le_rfl (hfg _ hs.cold_good _))
      (mul_le_mul_of_nonneg_left (hfg _ hs.cold_good _) d.hq)

theorem pf_limit {I : Type} (l : Filter I) [l.NeBot]
    (R : I → (K →+* ℂ) → ℝ) (F : I → Profile S ν) (C : I → ℝ)
    (hR : ∀ σ, Tendsto (fun j => R j σ) l (𝓝 (M σ)))
    (hF : ∀ w, Tendsto (fun j => F j S.cold w) l (𝓝 (f S.cold w)))
    (hv : ∀ v, Tendsto (fun j => S.mean v d.t (fun s => F j (S.lab s) d.w)) l
      (𝓝 (S.mean v d.t (fun s => f (S.lab s) d.w))))
    (hC : Tendsto C l (𝓝 c))
    (h : ∀ᶠ j in l, PolynomialFormula S d (R j) (F j) (C j)) : PolynomialFormula S d M f c := by
  simp only [PolynomialFormula, Mean.sub, Mean.const, Finset.expect] at *
  refine le_of_tendsto_of_tendsto ?_ ?_ h
  · exact tendsto_finsetSum _ fun v _ => (hC.sub (hv v)).const_mul _
  · exact (tendsto_finsetSum _ fun σ _ =>
      (((hR σ).const_mul _).add ((hF _).sub hC)).add (((hF _).sub hC).const_mul _)
      ).const_smul _

theorem pf_eps (R : ℝ → (K →+* ℂ) → ℝ)
    (hR : ∀ σ, Tendsto (fun ε => R ε σ) (𝓝[>] 0) (𝓝 (M σ)))
    (h : ∀ ε, 0 < ε → PolynomialFormula S d (R ε) f (c - ε)) : PolynomialFormula S d M f c := by
  refine pf_limit (𝓝[>] 0) R (fun _ => f) (fun ε => c - ε) hR
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) ?_ ?_
  · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h0.const_sub c
  · exact eventually_nhdsWithin_of_forall h

namespace System

variable {X : Type} [Finite X]

def monProf (S : System i) (L : Layout Plane X)
    (T : X → A) (m : ν →₀ ℕ) : Profile S ν :=
  fun p w => p.price.real L (S.arena.emb ∘ T) - wt m w

def polyProf (S : System i) [Finite ν] (L : Layout Plane X)
    (P : X → MvPolynomial ν A) : Profile S ν :=
  fun p => poly S.arena p L P

end System

namespace Core
variable (hs : Core S)
include hs

variable {X : Type} {T : X → A} (L : Layout Plane X) (m : ν →₀ ℕ)
    {P : X → MvPolynomial ν A}

theorem bdd_real [Finite X] (T : X → S.B) (v t) :
    Mean.Bdd (fun s : S.Ω v t => (S.lab s).price.real L T) := by
  obtain ⟨_,_,_,hc⟩ := hs.regular v t
  exact Mean.bdd_of_continuous (hc L T)

theorem bounded_mon [Finite X] : Bounded S (S.monProf L T m) :=
  fun v t _ => (hs.bdd_real L _ v t).sub (.const _)

theorem bounded_poly [Finite X] [Finite ν] : Bounded S (S.polyProf L P) :=
  fun v t _ => hs.bdd_real L _ v t

variable [Fintype X]

theorem pf_mon (hne : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (ha : Arch i T (fun σ => M σ - wt m (d.radius σ))) :
    PolynomialFormula S d M (S.monProf L T m) (S.monProf L T m S.cold d.w) := by
  simp only [PolynomialFormula, System.monProf, sub_sub_sub_cancel_right]
  apply (hs.pf L hne hi ha _ d.ht).trans_eq
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun σ _ => ?_
  have hr : d.t • d.radius σ = d.w₁ σ - d.w + d.q • (d.w₂ σ - d.w) := by
    funext j; simp [Params.radius, mul_div_cancel₀ _ d.ht.ne']
  rw [mul_sub, ← smul_eq_mul d.t (wt m _), ← map_smul, hr,
    map_add, map_sub, map_smul, map_sub, smul_eq_mul]
  ring

theorem pf_poly [Finite ν] (hne : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A)
    (ha : PolyArch i P d.radius M) :
    PolynomialFormula S d M (S.polyProf L P) (S.polyProf L P S.cold d.w) := by
  apply pf_eps (fun _ => M) (fun _ => tendsto_const_nhds)
  intro ε hε
  obtain ⟨n,m,e,h⟩ := hs.cold_good.extract L hne d.w (half_pos hε)
  refine PolynomialFormula.transfer hs (Nat.cast_pos.mpr e.pos)
    (hs.pf_mon (L.pow n) m e.ne (int_coeff_pow hi n m) ((ha.pow n).cauchy m))
    (hs.bounded_mon _ _) (hs.bounded_poly _) ?_
  intro p hp w
  dsimp only [System.monProf, System.polyProf]
  linarith only [h, e.le hp w]

end Core
end OAI.NumberTheory.Beal.Gauss
