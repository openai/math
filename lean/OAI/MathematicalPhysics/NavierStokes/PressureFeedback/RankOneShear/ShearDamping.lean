module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.AdditionalToolsForEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.AlgebraForRankOneShears
import OAI.Analysis.AsymptoticField.Comparison


open OAI.Analysis.AsymptoticField.Tropical OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function

/-!
## Scalar erasure on full-duration subintervals

No sign assumption on the solution; measuring forcing in sharp
norm relative to a positive real reaction rate.
-/

section

open scoped FastCol

variable [Scale]
variable {a b : 𝓡}

/-- A nondegenerate time leg. -/
structure Leg where
  left : 𝓡
  right : 𝓡
  lt : left < right

namespace Leg
variable (l : Leg)

def I : Set 𝓡 := Icc l.left l.right
def span : ℝ := ‖l.right - l.left‖
def inner : Set 𝓡 := {t | t ∈ l.I ∧ ‖t - l.left‖ = l.span}

lemma inner_sub : l.inner ⊆ l.I := fun _ ht => ht.1
lemma end_mem : l.right ∈ l.I := right_mem_Icc.mpr l.lt.le
lemma end_inner : l.right ∈ l.inner := ⟨l.end_mem, rfl⟩

lemma length_le (ha : a ∈ l.I) (hb : b ∈ l.I) : ‖b - a‖ ≤ l.span :=
  col_span (uIcc_subset_uIcc (Icc_subset_uIcc ha) (Icc_subset_uIcc hb))

private lemma halve (hab : a ≤ b) :
    ∃ r : 𝓡, 0 ≤ r ∧ a + r + r = b ∧ ‖r‖ = ‖b - a‖ :=
  ⟨(b - a) / 2, by positivity, by ring, by trop⟩

private lemma subleg (hb : b ∈ l.inner) :
    ∃ a ≤ b, ‖b - a‖ = l.span ∧ Icc a b ⊆ l.inner := by
  obtain ⟨r, hr, he, hlen⟩ := halve hb.1.1
  have h := hlen.trans hb.2
  have ha : l.left ≤ l.left + r := le_add_of_nonneg_right hr
  refine ⟨l.left + r, he ▸ le_add_of_nonneg_right hr,
    by rwa [← he, add_sub_cancel_left], fun x hx => ?_⟩
  have hx' : x ∈ l.I := ⟨ha.trans hx.1, hx.2.trans hb.1.2⟩
  exact ⟨hx', le_antisymm (l.length_le (left_mem_Icc.mpr l.lt.le) hx')
    (h.ge.trans (norm_mono hr (le_sub_iff_add_le'.mpr hx.1)))⟩

structure Hot (q : 𝓡 → 𝓡) : Prop where
  rate : NearlyInternalOn q l.I
  pos : ∀ t ∈ l.I, 0 < q t
  /-- Non-concentration on full-duration time intervals. -/
  gap : ∀ x ∈ l.I, ∀ y ∈ l.I, ‖y - x‖ = l.span →
    1 < l.span * max ‖q x‖ ‖q y‖

variable {l} {q : 𝓡 → 𝓡}

/-- Large action on any full-duration interval. Apply MVT to
the sum of a primitive with its half-duration translate; at the MVT pair
the gap ensures the sum of rates is large enough. -/
private lemma Hot.action (h : l.Hot q) (ab : a ≤ b) (len : ‖b - a‖ = l.span)
    (sub : Icc a b ⊆ l.I) {f : 𝓡 → 𝓡} (hf : NearlyInternalOn f l.I)
    (hd : ∀ t ∈ l.I, HasDerivWithinAt f (q t) l.I t) :
    1 < ‖f b - f a‖ := by
  obtain ⟨r, hr, hm, hlen⟩ := halve ab
  have s : Icc a (a + r) ⊆ l.I :=
    (Icc_subset_Icc_right (hm ▸ le_add_of_nonneg_right hr)).trans sub
  have t : MapsTo (· + r) (Icc a (a + r)) l.I := fun _ hx =>
    sub ⟨hx.1.trans (le_add_of_nonneg_right hr), (add_le_add hx.2 le_rfl).trans_eq hm⟩
  have ns := (hf.mono s).add (hf.comp (NearlyInternalOn.id.add (.const r)) t)
  obtain ⟨x, hx, he⟩ := ns.mvtWithin_Icc (f' := fun x => q x + q (x + r))
    (le_add_of_nonneg_right hr) (fun y hy => by
      have d := (hd _ (t hy)).comp_of_eq y ((hasDerivWithinAt_id y _).add_const r) t rfl
      rw [mul_one] at d
      exact ((hd _ (s hy)).mono s).add d)
  change f _ + f (_ + r) - (f a + f (a + r)) = _ at he
  rw [hm, add_comm (_ : 𝓡) (f b), add_sub_add_right_eq_sub, add_sub_cancel_left] at he
  rw [he, norm_mul, hlen, len,
    norm_add_of_nonneg (h.pos _ (s hx)).le (h.pos _ (t hx)).le, mul_comm]
  exact h.gap _ (s hx) _ (t hx) (by rw [add_sub_cancel_left, hlen, len])

private lemma Hot.primitive (h : l.Hot q) : ∃ g : 𝓡 → 𝓡,
    NearlyInternalOn g l.I ∧
    (∀ t ∈ l.I, HasDerivWithinAt g (q t) l.I t) ∧
    MonotoneOn g l.I := by
  let g (x) := intervalIntegral l.right x q
  have hd : ∀ t ∈ l.I, HasDerivWithinAt g (q t) l.I t :=
    fun _ ht => hasDerivWithinAt_intervalIntegral ordConnected_Icc h.rate l.end_mem ht
  have hn : NearlyInternalOn g l.I := h.rate.intervalIntegral_right ordConnected_Icc l.end_mem
  refine ⟨g, hn, hd, hn.monotoneOn_of_deriv_nonneg ordConnected_Icc ?_⟩
  intro t ht
  exact ⟨_, (hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht),
    (h.pos t (interior_subset ht)).le⟩

/-- Bound across inner times by a bound on forcing / heat. Compare
`2 * X / X b - 1` on a full-duration inner subinterval ending at b:
the left boundary term is gone since the exponential underflows. -/
lemma Hot.erase (h : l.Hot q) {X F : 𝓡 → 𝓡} {B : ℝ}
    (hB : 0 ≤ B) (xn : NearlyInternalOn X l.I)
    (dx : ∀ t ∈ l.I, HasDerivWithinAt X (F t - q t * X t) l.I t)
    (hf : ∀ t ∈ l.inner, ‖F t‖ ≤ ‖q t‖ * B) {b} (hb : b ∈ l.inner) :
    ‖X b‖ ≤ B := by
  by_contra! hh
  obtain ⟨g, hn, hd, hm⟩ := h.primitive
  obtain ⟨a, ab, len, sub⟩ := l.subleg hb
  have sub' := sub.trans l.inner_sub
  have hg := h.action ab len sub' hn hd
  let c : 𝓡 := 2 / X b
  have y : c * X b - 1 ≤ cexp (-g b - -g a) * (c * X a - 1) := by
    refine NearlyInternalOn.exp_compare (f := fun t => c * X t - 1) (g := fun t => -g t)
      ab (((NearlyInternalOn.const c).mul (xn.mono sub')).sub (.const 1))
      ((hn.mono sub').neg)
      (fun _ ht => .of_nonpos (sub_nonpos.mpr (neg_le_neg (hm (sub' ht) hb.1 ht.2)))) ?_
    intro t ht
    have hx := Ioo_subset_Icc_self ht
    have nu := Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) sub'
    refine ⟨_, _, (((dx _ (sub' hx)).hasDerivAt nu).const_mul c).sub_const 1,
      ((hd _ (sub' hx)).hasDerivAt nu).neg, ?_⟩
    have p := h.pos _ (sub' hx)
    have k : ‖c * F t‖ < ‖q t‖ := by trop [hB, hh, hf t (sub hx), norm_pos_iff.mpr p.ne']
    have k' := (col_lt p.le k).le
    change c * _ ≤ -(q t) * (c * X t - 1)
    linarith only [k']
  have eqn : cexp (-g b - -g a) = 0 := by
    have hm' : g a < g b := lt_of_le_of_ne (hm (sub' (left_mem_Icc.mpr ab)) hb.1 ab)
      (sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans hg))).symm
    rw [neg_sub_neg]
    exact cexp_eq_zero (sub_neg.mpr hm') (hg.trans_eq (norm_sub_rev ..))
  rw [eqn, zero_mul] at y
  unfold c at y
  rw [div_mul_cancel₀ _ (norm_pos_iff.mp (lt_of_le_of_lt hB hh))] at y
  norm_num at y

end Leg

end


section

open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

open scoped MatRules VectorCost

/-!
With $X$ vorticity mode and $V$ velocity mode (phase adjusted), and
$F$ the heat operator on $X$, the linearization is
`F = MX + (K · axial M) V`, with constraint `X = K × V`, `K · V = 0`.
When $M$ is a shear and $K$ a sheared frequency along the transpose,
there is a triangular calculation. We use two projections, first
$M(k \times X)$ and then $M X$, in that order.
-/

namespace Shear
variable {M : AsymptoticMatrix3}

lemma cross_kill (h : Shear M) (k x : AsymptoticVector3) :
    M *ᵥ ((Mᵀ *ᵥ k) ⨯₃ x) = 0 := by
  obtain ⟨a, b, rfl, -⟩ := h
  rw [Matrix.transpose_vecMulVec, outer_mulVec, outer_mulVec, Bi.cross.smul_left,
    dotProduct_smul, dot_self_cross, smul_zero, zero_smul]

private lemma d_outer (a b k : AsymptoticVector3) :
    k ⬝ᵥ axial (Matrix.vecMulVec a b) = a ⬝ᵥ (k ⨯₃ b) := by
  rw [axial_vecMulVec, ← triple_product_permutation]

lemma cross_squared (h : Shear M) (k x : AsymptoticVector3) :
    M *ᵥ (k ⨯₃ (M *ᵥ x)) = -((k ⬝ᵥ axial M) • (M *ᵥ x)) := by
  obtain ⟨a, b, rfl, -⟩ := h
  rw [outer_mulVec, outer_mulVec, Bi.cross.smul_right, dotProduct_smul, d_outer, triple_skew k a b]
  rw [smul_eq_mul, mul_neg, mul_comm, neg_smul, mul_smul]

lemma couple_bound (h : Shear M) (k v : AsymptoticVector3) :
    ‖k ⬝ᵥ axial M‖ * ‖v‖ ≤
      max (max (‖k‖ * ‖M *ᵥ v‖) ‖k ⬝ᵥ v‖) ‖M *ᵥ (k ⨯₃ v)‖ := by
  have small := h.norm
  obtain ⟨a, b, rfl, -⟩ := h
  have he := dc_cost (k ⨯₃ b) v
  rw [dotProduct_comm, triple_skew, cross_cross_eq_smul_sub_smul] at he
  rw [d_outer, outer_mulVec, outer_mulVec]
  trop [he, small, outer_lower a b]

end Shear

private lemma Shear.cancel {M : AsymptoticMatrix3} (hm : Shear M) (k x v f : AsymptoticVector3) :
    M *ᵥ (k ⨯₃ f) = M *ᵥ (k ⨯₃ (f - (M *ᵥ x + (k ⬝ᵥ axial M) • v))) +
      (k ⬝ᵥ axial M) • (M *ᵥ (k ⨯₃ v - x)) := by
  rw [map_sub, map_add, map_smul, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
    hm.cross_squared, Matrix.mulVec_sub, smul_sub]
  abel

private lemma recover (M : AsymptoticMatrix3) (k x v : AsymptoticVector3) :
    (k ⬝ᵥ k) • (M *ᵥ v) = (k ⬝ᵥ v) • (M *ᵥ k) -
      (M *ᵥ (k ⨯₃ x) + M *ᵥ (k ⨯₃ (k ⨯₃ v - x))) := by
  rw [← Matrix.mulVec_add, ← map_add, add_sub_cancel,
    cross_cross_eq_smul_sub_smul', Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    sub_sub_cancel]

/-- Errors in a model packet system at a single time. -/
structure Triangle (M : AsymptoticMatrix3) (Q E : ℝ) (K X V F : AsymptoticVector3) : Prop where
  curl : ‖K ⨯₃ V - X‖ ≤ E
  div : ‖K ⬝ᵥ V‖ ≤ E
  system : ‖F - (M *ᵥ X + (K ⬝ᵥ axial M) • V)‖ ≤ Q * E

/-- Packet damping: one fixed-frequency test, controlled by equation errors
on the inner times. `heat` is scalar erasure applied after any fixed projection. -/
lemma Triangle.bound {I : Set 𝓡} {K : 𝓡 → AsymptoticVector3}
    {k : AsymptoticVector3} {M : AsymptoticMatrix3}
    {D Q E : ℝ} {X V F : 𝓡 → AsymptoticVector3} (shear : Shear M)
    (pos : 1 ≤ D ∧ D⁻¹ ≤ Q ∧ 0 < ‖k‖ ∧ 0 ≤ E)
    (freq : ∀ t ∈ I, ‖K t‖ ≤ D * ‖k‖ ∧ ‖k‖ ≤ D * ‖K t‖)
    (cross : ∀ t x, M *ᵥ (k ⨯₃ x) = M *ᵥ (K t ⨯₃ x))
    (err : ∀ t ∈ I, Triangle M Q E (K t) (X t) (V t) (F t))
    (heat : ∀ (P : AsymptoticVector3 →L[𝓡] AsymptoticVector3)
      {B : ℝ}, 0 ≤ B → (∀ t ∈ I, ‖P (F t)‖ ≤ Q * B) →
      ∀ t ∈ I, ‖P (X t)‖ ≤ D ^ 2 * B) :
    ∀ t ∈ I, ‖X t‖ ≤ D ^ 13 * E := by
  have cancel_bound (t) (ht : t ∈ I) : ‖M *ᵥ (k ⨯₃ F t)‖ ≤ Q * (D ^ 2 * ‖k‖ * E) := by
    rw [cross t, shear.cancel _ (X t) (V t)]
    trop [pos, freq t ht, shear.norm, (err t ht).system, (err t ht).curl]
  have mv (t) (ht : t ∈ I) : ‖M *ᵥ V t‖ ≤ D ^ 6 * E / ‖k‖ := by
    have first : ‖M *ᵥ (k ⨯₃ X t)‖ ≤ _ :=
      heat ((Bi.mulVec.clm M).comp (Bi.cross.clm k)) (by trop [pos]) cancel_bound t ht
    rw [cross t] at first
    trop [congrArg norm (recover M (K t) (X t) (V t)), pos, first, shear.norm,
      freq t ht, (err t ht).div, (err t ht).curl]
  have mf (t) (ht : t ∈ I) : ‖M *ᵥ F t‖ ≤ Q * (D ^ 8 * E) := by
    have he := Bi.mulVec.bound M (F t - (M *ᵥ X t + (K t ⬝ᵥ axial M) • V t))
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, shear.square,
      Matrix.zero_mulVec, zero_add, Matrix.mulVec_smul] at he
    trop [he, pos, (err t ht).system, mv t ht, freq t ht, shear.norm]
  have hf (t) (ht : t ∈ I) : ‖F t‖ ≤ Q * (D ^ 11 * E) := by
    have second : ‖M *ᵥ X t‖ ≤ _ := heat (Bi.mulVec.clm M) (by trop [pos]) mf t ht
    have he := Bi.mulVec.bound M (K t ⨯₃ V t - X t)
    rw [Matrix.mulVec_sub] at he
    trop [shear.couple_bound (K t) (V t), he, pos, second, shear.norm,
      freq t ht, (err t ht).div, (err t ht).curl, mv t ht, (err t ht).system]
  rw [show D ^ 13 * E = D ^ 2 * (D ^ 11 * E) by ring]
  exact heat (ContinuousLinearMap.id _ _) (by trop [pos]) hf

/-! ## Geometry and scalar damping in a shearing tray -/

structure TrayCoordinates extends Leg where
  R : ℝ
  one_lt_R : 1 < R
  length : toLeg.span = R ^ 4
  M : AsymptoticMatrix3
  shear : Shear M
  σ : 𝓡
  pos : 0 < σ
  norm_σ : ‖σ‖ = (R ^ 2000)⁻¹

namespace TrayCoordinates

variable (g : TrayCoordinates)

abbrev D : ℝ := g.R ^ 4
abbrev N : ℝ := g.R ^ 998
abbrev A : ℝ := g.R ^ 500
abbrev δ : ℝ := (g.R ^ 100000)⁻¹
abbrev Q (k : AsymptoticVector3) : ℝ := ‖g.σ‖ * ‖k‖ ^ 2

def S (t : 𝓡) := slant g.M (t - g.right)
def T (t : 𝓡) := slant g.M (g.right - t)
def K (k : AsymptoticVector3) (t) := (g.T t)ᵀ *ᵥ k
def q (k : AsymptoticVector3) (t) := g.σ * (g.K k t ⬝ᵥ g.K k t)

lemma cost_R : Trop.Trigger g.R (1 < g.R) := g.one_lt_R
lemma norm_M : ‖g.M‖ ≤ 1 := g.shear.norm
lemma norm_q (k t) : ‖g.q k t‖ = ‖g.σ‖ * ‖g.K k t‖ ^ 2 := by
  rw [q, norm_mul, norm_dotProduct_self]

attribute [scoped trop_rule] cost_R norm_M norm_σ norm_q

lemma ST (t) : g.S t * g.T t = 1 := by
  rw [S, T, ← neg_sub t, g.shear.slant_neg]
lemma TS (t) : g.T t * g.S t = 1 := by
  rw [S, T, ← neg_sub _ t, g.shear.slant_neg]

lemma len {s t} (hs : s ∈ g.I) (ht : t ∈ g.I) : ‖t - s‖ ≤ g.D :=
  (g.length_le hs ht).trans_eq g.length

lemma norm_S {t} (ht : t ∈ g.I) : ‖g.S t‖ ≤ g.D :=
  (g.shear.norm_slant _).trans (max_le (by trop) (g.len g.end_mem ht))
lemma norm_T {t} (ht : t ∈ g.I) : ‖g.T t‖ ≤ g.D :=
  (g.shear.norm_slant _).trans (max_le (by trop) (g.len ht g.end_mem))

lemma K_linear (k t) :
    g.K k t = k + (g.right - t) • (g.Mᵀ *ᵥ k) := by
  rw [K, T, transpose_slant, slant, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma K_size (k) {t} (ht : t ∈ g.I) :
    ‖g.K k t‖ ≤ g.D * ‖k‖ ∧ ‖k‖ ≤ g.D * ‖g.K k t‖ := by
  unfold K
  have inv : (g.S t)ᵀ *ᵥ (g.T t)ᵀ *ᵥ k = k := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, g.TS, Matrix.transpose_one,
      Matrix.one_mulVec]
  constructor
  · trop [g.norm_T ht]
  · trop [g.norm_S ht, congrArg norm inv]

lemma hot {k} (hk : g.N < ‖k‖) : g.Hot (g.q k) where
  rate := by
    have ni : NearlyInternalOn (g.K k) g.I := by
      simp only [funext (g.K_linear k)]
      exact (.const _ : NearlyInternalOn (fun _ => k) g.I).add
        (((NearlyInternalOn.const _).sub .id).smul (.const _))
    exact (NearlyInternalOn.const _).mul (ni.dot ni)
  pos := by
    intro t ht
    exact mul_pos g.pos (asymptoticVector_dot_self_pos
      (norm_pos_iff.mp (by trop [hk, g.K_size k ht])))
  gap := by
    intro x hx y _ len
    have sub : g.K k x - g.K k y = (y - x) • (g.Mᵀ *ᵥ k) := by
      rw [K_linear, K_linear, add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_left]
    rw [g.length] at len ⊢
    have bound : ‖k‖ ≤ max ‖g.K k x‖ ‖g.K k y‖ := by
      trop [len, congrArg norm sub, congrArg norm (g.K_linear k x), g.len hx g.end_mem]
    trop [hk, bound]

/-- Conclusion of the packet ODE, before addressing spatial tests. -/
lemma suppress {k} (hk : g.N < ‖k‖) {X V F : 𝓡 → AsymptoticVector3} {E : ℝ}
    (he : 0 ≤ E) (xn : NearlyInternalOn X g.I)
    (xd : ∀ t ∈ g.I, HasDerivWithinAt X (F t - g.q k t • X t) g.I t)
    (err : ∀ t ∈ g.inner, Triangle g.M (g.Q k) E (g.K k t) (X t) (V t) (F t)) :
    ∀ t ∈ g.inner, ‖X t‖ ≤ g.D ^ 13 * E := by
  have cross (t x) : g.M *ᵥ (k ⨯₃ x) = g.M *ᵥ (g.K k t ⨯₃ x) := by
    rw [K_linear, Bi.cross.add_left, Bi.cross.smul_left, Matrix.mulVec_add,
      Matrix.mulVec_smul, g.shear.cross_kill, smul_zero, add_zero]
  refine Triangle.bound g.shear ⟨by trop, by trop [hk], by trop [hk], he⟩
    (fun _ ht => g.K_size k ht.1) cross err ?_
  intro P B hB h t ht
  obtain ⟨L, -, bound, eqn⟩ := ModelVectorSpace.dc_norming (P (X t))
  rw [← eqn]
  let p := L.comp P
  refine (g.hot hk).erase (X := p ∘ X) (F := p ∘ F) (by trop [hB]) (xn.clm p) ?_ ?_ ht
  · intro s hs
    simpa only [map_sub, map_smul, smul_eq_mul, comp_apply] using
      p.hasFDerivAt.comp_hasDerivWithinAt _ (xd s hs)
  · intro s hs
    change ‖L (P (F s))‖ ≤ _
    trop [bound, L.le_opNorm (P (F s)), hB, h s hs, g.K_size k hs.1]

end TrayCoordinates

end

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
