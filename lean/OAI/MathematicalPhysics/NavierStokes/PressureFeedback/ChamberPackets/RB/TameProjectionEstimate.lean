module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RB.ExactProjection
import OAI.Analysis.PotentialTheory.BiotSavart.Ball

/-!
# Tame projection estimate

We need an estimate much better than just the raw section cost of
the velocity projection. On the active zone we have div-curl.
For packets the two horizontal derivatives are cheap, which we
combine with values and div-curl to control the remaining derivative,
up to the pointwise orthogonal projector.

This gives a way of controlling high derivatives from low (to use
the packet coercivity law), as well as a way of getting an efficient
Bielecki price (for the initial, crude packet solution).

-/

open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set Function
open scoped ContDiff Topology
open scoped Analysis.NormEstimates.FastNormed FastVector PressureFeedback.ChamberPackets.FastPacket

namespace PressureFeedback.ChamberPackets.RB

open Cargo

variable {p : CostBounds}

/-!
## Normal projector in the active zones

On a flat angle section, the highly oscillatory part of a packet in
the projection equation can be recovered by using a normal, given by
the muted geometry. Here we construct the local orthogonal tangent
projector and estimates needed in this argument.
-/

namespace Desk

/-! ## Partial derivatives to full jet cost -/

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : R3 → F}
    {n : ℕ} {b q : ℝ}

theorem diff (h : ContDiff ℝ ∞ f) (x) : DifferentiableAt ℝ f x :=
  h.differentiable (by simp) x

theorem to_pd (h : Sharp p n (fderiv ℝ f) b) (j) : Sharp p n (partialDeriv j f) b := by
  have := map_E _ (norm_apply_unitVec_le ℝ F j) h
  exact this

theorem lift_pd [p.Ready] (hd : ∀ i, Sharp p n (partialDeriv i f) q)
    (hv : ∀ x, ‖f x‖ ≤ b) (hs : ContDiff ℝ ∞ f) :
    Sharp p (n + 1) f (2 * b + 3 * p.V⁻¹ * (3 * q)) :=
  lift_E (HolderJetOn.d_of_partialDeriv hd) hv hs

end

section Slow

variable (d : Desk p) {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Cost without charging V for the first partial. -/
structure Slow (f : R3 → F) (b : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  full : d.E f b
  part (i) : Sharp p d.n (partialDeriv i f) b

namespace Slow

variable {d} {f g : R3 → F} {b q : ℝ}

theorem weaken (h : d.Slow f b) (hq : b ≤ q) : d.Slow f q :=
  ⟨h.smooth, h.full.weaken hq, fun i => (h.part i).weaken hq⟩

theorem short (h : d.Slow f b) : Sharp p d.n f b :=
  h.full.order (Nat.le_succ _)

theorem const (u : F) : d.Slow (fun _ => u) ‖u‖ :=
  ⟨contDiff_const, .const _, fun i => via .zero (norm_nonneg _) (partialDeriv_const i u)⟩

theorem add (h : d.Slow f b) (j : d.Slow g q) : d.Slow (fun x => f x + g x) (b + q) :=
  ⟨h.smooth.add j.smooth, h.full.add j.full, fun i => via ((h.part i).add (j.part i))
    le_rfl (fun x => partialDeriv_add i (diff h.smooth x) (diff j.smooth x))⟩

theorem sub (h : d.Slow f b) (j : d.Slow g q) : d.Slow (fun x => f x - g x) (b + q) :=
  ⟨h.smooth.sub j.smooth, h.full.sub j.full, fun i => via ((h.part i).sub (j.part i))
    le_rfl (fun x => partialDeriv_sub i (diff h.smooth x) (diff j.smooth x))⟩

theorem map (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) (h : d.Slow f b) :
    d.Slow (fun x => L (f x)) b :=
  ⟨L.contDiff.comp h.smooth, map_E _ hL h.full, fun i =>
    via (map_E _ hL (h.part i)) le_rfl fun x => partialDeriv_clm i L (diff h.smooth x)⟩

theorem bilin (B : F →L[ℝ] G →L[ℝ] H) (hb : ‖B‖ ≤ 1) {g : R3 → G}
    (h : d.Slow f b) (j : d.Slow g q) :
    d.Slow (fun x => B (f x) (g x)) (4 * (b * q)) :=
  ⟨(B.contDiff.comp h.smooth).clm_apply j.smooth,
    (h.full.bilin_one _ hb j.full).weaken (by pay [nn h.full, nn j.full]),
    fun i => via (((h.part i).bilin_one _ hb j.short).add (h.short.bilin_one _ hb (j.part i)))
      (by pay [nn h.full, nn j.full]) fun x => partialDeriv_bil i B (diff h.smooth x) (diff j.smooth x)⟩

variable [p.Ready]

theorem sharpen (h : d.Slow f b) (hv : ∀ x, ‖f x‖ ≤ q) :
    d.E f (2 * q + 3 * p.V⁻¹ * (3 * b)) :=
  lift_pd h.part hv h.smooth

theorem reciprocal {f : R3 → ℝ} (h : d.Slow f (p.a 887))
    (hv : ∀ x, (p.a 887)⁻¹ ≤ f x) : d.Slow (fun x => (f x)⁻¹) (p.a 888) := by
  have hp (x) : f x ≠ 0 := (show 0 < f x by spend [hv x]).ne'
  have hw (x) : (p.a 887)⁻¹ ≤ ‖f x‖ := (hv x).trans (le_abs_self _)
  have hb (x) : ‖(f x)⁻¹‖ ≤ p.a 887 := by rw [norm_inv]; spend [hw x]
  have hs := h.smooth.inv hp
  have part (n) (hn : n ≤ d.n) (g : Sharp p n (fun x => (f x)⁻¹) (p.a 887.5)) (i) :
      Sharp p n (partialDeriv i fun x => (f x)⁻¹) (p.a 888) := by
    refine via ((((h.part i).order hn).mul (g.mul g)).neg) (by spend []) ?_
    intro x
    rw [partialDeriv_comp i (differentiableAt_inv (hp x)) (diff h.smooth x), fderiv_inv]
    simp [sq]
  have bound (n) (hn : n ≤ d.k) : Sharp p n (fun x => (f x)⁻¹) (p.a 887.5) := by
    induction n with
    | zero =>
        refine .orderZero (fun x _ => hs.contDiffAt.of_le (by decide))
          (fun x _ => (hb x).trans (by spend [])) ?_
        intro x _ y _
        rw [dist_inv_inv₀ (hp x) (hp y)]
        spend [hw x, hw y, h.full.dist_le (by spend []) (mem_univ x) (mem_univ y)]
    | succ n ih =>
        exact (lift_pd (part n (Nat.le_of_succ_le_succ hn)
          (ih ((Nat.le_succ _).trans hn))) hb hs).weaken (by spend [])
  have full := bound _ le_rfl
  exact ⟨hs, full.weaken (by spend []), part _ le_rfl (full.order (Nat.le_succ _))⟩

omit [p.Ready] in
open ContinuousLinearMap in
theorem smul {f : R3 → ℝ} (h : d.Slow f b) (j : d.Slow g q) :
    d.Slow (fun x => f x • g x) (4 * (b * q)) :=
  h.bilin (lsmul ℝ ℝ) opNorm_lsmul_le j

end Slow

end Slow

variable (d : Desk p)

/-! ## Cutoff -/

section

variable {i : ℝ}

theorem cabinCut_slow [p.Ready] (hi : i ∈ Icc (0 : ℝ) 999) :
    d.Slow (d.c.cabinCut i) (p.a 816) := by
  replace hi : i ∈ levels := ⟨hi.1, hi.2.trans (by norm_num)⟩
  have hk := d.bound.trans (by decide : 390 ≤ 400)
  have cut {n} (hn : Nest.Ok d.c n) : d.Slow (n.cut i) (2 * p.a 815) :=
    ⟨smooth_slice (hn.ultra hi).smooth 0, ((hn.ultra hi).sharp p.V_pos 0).order hk,
      to_pd (((hn.grad hi).sharp p.V_pos 0).order ((Nat.le_succ _).trans hk))⟩
  exact ((cut d.ok.A).add (cut d.ok.B)).weaken (by spend [])

def β : R3 → ℝ := d.c.cabinCut 115

private theorem inner_level : 115 ∈ Icc (0 : ℝ) 999 := by constructor <;> norm_num
private theorem outer_level : 140 ∈ Icc (0 : ℝ) 999 := by constructor <;> norm_num

variable [p.Ready]

theorem β_one {x} (hx : x ∈ cabins d.c 0) : d.β x = 1 :=
  d.ok.cabinCut_one inner_level (d.ok.cabins_mono (by norm_num) hx)

theorem β_norm (x) : ‖d.β x‖ ≤ 1 := d.ok.cabinCut_norm inner_level x

theorem β_supp : support d.β ⊆ cabins d.c 140 :=
  d.ok.cabinCut_supp inner_level (p.tick_room (by norm_num))

theorem β_slow : d.Slow d.β (p.a 816) := d.cabinCut_slow inner_level

theorem β_E : d.E d.β 8 :=
  (d.β_slow.sharpen d.β_norm).weaken (by spend [])

end

/-! ## Projection -/

variable (t : ℝ) (i : Ang)

/-- Covectors for changing physical derivatives to flat. -/
def row (j : Fin 3) (x) := transp (d.r.O t (x, i)) (unitVec j)

abbrev normal := d.row t i 2

def denom (x) := dot (d.normal t i x) (d.normal t i x) + (1 - d.c.cabinCut 140 x)

/-- Orthogonal projection on the active zone, smoothly extended. -/
def tangent (x : R3) : Mat 3 3 :=
  1 - (d.denom t i x)⁻¹ • Analysis.VectorCalculus.outer (d.normal t i x) (d.normal t i x)

theorem tangent_apply (x v) :
    d.tangent t i x v =
      v - (d.denom t i x)⁻¹ • dot (d.normal t i x) v • d.normal t i x := by
  simp [tangent]

theorem row_dot (j x v) : dot (d.row t i j x) v = d.r.O t (x, i) v j := by
  rw [row, dot_transp, dot_unitVec_left]

variable [p.Ready]

theorem normal_sq (x) : ‖d.normal t i x‖ ^ 2 ≤ d.denom t i x := by
  rw [denom, dot_self]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (d.ok.cabinCut_mem outer_level x).2)

theorem denom_lower (x) : (p.a 887)⁻¹ ≤ d.denom t i x := by
  by_cases hx : x ∈ cabins d.c 200
  · have hb : ‖d.f.o.F t (x, i)‖ ≤ p.a 879 :=
      (d.h.woven.muted.trim.active t i x (d.ok.cabins_mono (by norm_num) hx)).norm_le
    have ha := (norm_column_le (d.f.o.F t (x, i)) 2).trans hb
    have hc := norm_dot_le (d.normal t i x) (d.f.o.F t (x, i) (unitVec 2))
    have hd : dot (d.normal t i x) (d.f.o.F t (x, i) (unitVec 2)) = 1 := by
      rw [normal, row, dot_transp, ← mul_apply_eq_comp, d.hr.inverse _ _ hx,
          one_apply_eq_self, dot_self, norm_unitVec, one_pow]
    rw [hd, norm_one] at hc
    spend [hc, ha, d.normal_sq t i x]
  · have hz : d.c.cabinCut 140 x = 0 :=
      not_not.mp fun h => hx (d.ok.cabinCut_supp outer_level (p.tick_room (by norm_num)) h)
    rw [denom, dot_self, hz, sub_zero]
    exact le_trans (by spend []) (le_add_of_nonneg_left (sq_nonneg _))

theorem denom_pos (x) : 0 < d.denom t i x :=
  lt_of_lt_of_le (by spend []) (d.denom_lower t i x)

theorem tangent_norm (x) : ‖d.tangent t i x‖ ≤ 4 := by
  rw [tangent]
  apply le_trans (norm_sub_le ..)
  rw [norm_one, norm_smul, norm_inv, Real.norm_of_nonneg (d.denom_pos t i x).le]
  spend [norm_outer_le (d.normal t i x) (d.normal t i x), d.normal_sq t i x, d.denom_pos t i x]

theorem normal_cancel {x} (hx : d.β x ≠ 0) :
    (d.denom t i x)⁻¹ * dot (d.normal t i x) (d.normal t i x) = 1 := by
  have he : dot (d.normal t i x) (d.normal t i x) = d.denom t i x := by
    rw [denom, d.ok.cabinCut_one outer_level (d.β_supp hx), sub_self, add_zero]
  rw [he, inv_mul_cancel₀ (d.denom_pos t i x).ne']

theorem tangent_normal {x} (hx : d.β x ≠ 0) :
    d.tangent t i x (d.normal t i x) = 0 := by
  rw [tangent_apply, smul_smul, d.normal_cancel t i hx, one_smul, sub_self]

theorem tangent_hor {x} (hx : d.β x ≠ 0) (v) :
    d.r.O t (x, i) (d.tangent t i x v) 2 = 0 := by
  have hs : transp (d.tangent t i x) = d.tangent t i x := by
    change transpCLM ℝ _ = _
    rw [tangent, map_sub, map_smul]
    simp
  rw [← row_dot, ← dot_transp, hs, d.tangent_normal t i hx, dot_zero_left]

theorem row_slow (j) : d.Slow (d.row t i j) (p.a 886) := by
  have h : d.Slow (slice (d.r.O t) i) (p.a 886) :=
    ⟨(d.O_pack.good.slice i).smooth t, d.O_E t i,
      to_pd (((d.hr.grad t i).order
        ((Nat.le_succ _).trans (d.hk.2.trans (by decide)))).weaken (by spend []))⟩
  have := (h.map _ norm_transpCLM_le).map _ (norm_apply_unitVec_le ℝ R3 j)
  exact this

theorem ratio_slow : d.Slow (fun x => (d.denom t i x)⁻¹) (p.a 888) := by
  have h := d.row_slow t i 2
  refine Slow.reciprocal ?_ (d.denom_lower t i)
  exact ((h.bilin _ norm_dotCLM_le h).add
    ((Slow.const _).sub (d.cabinCut_slow outer_level))).weaken (by rw [norm_one]; spend [])

theorem tangent_slow : d.Slow (d.tangent t i) (p.a 889) := by
  have h := d.row_slow t i 2
  exact ((Slow.const _).sub ((d.ratio_slow t i).smul
    (h.bilin _ norm_outerCLM_le h))).weaken (by rw [norm_one]; spend [])

theorem tangent_E : d.E (d.tangent t i) 32 :=
  ((d.tangent_slow t i).sharpen (d.tangent_norm t i)).weaken (by spend [])

end Desk

namespace Desk

/-! ## Div-curl -/

variable {d : Desk p} {t : ℝ} {i : Ang}
variable {m v : R3 → R3}

/-- A differential operator on the moved field seen on flat labels. -/
private theorem physical {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {D} {A : Fin 3 → R3 →L[ℝ] H} (hop : IsDiffOp D A)
    {w : R3 → R3} (hw : ContDiff ℝ ∞ w) {x} (hx : x ∈ cabins d.c 200)
    (he : v =ᶠ[𝓝 x] w ∘ d.c.e) :
    D (w ∘ invFun (slice (d.f.o.Y t) i)) (slice (d.f.o.Y t) i (d.c.e x)) =
      ∑ j, diffSym A (d.row t i j x) (partialDeriv j v x) := by
  let Y := slice (d.f.o.Y t) i
  let u := w ∘ invFun Y
  let X := Y ∘ d.c.e
  let F := d.f.o.F t (x, i)
  have hm := d.h.woven.muted.moves i
  have he' : v =ᶠ[𝓝 x] u ∘ X := by
    refine he.trans (Eventually.of_forall ?_)
    intro y
    exact (congrArg w (hm.inv_apply t _)).symm
  have hc := d.ok.cabins_inside (j := 1000) (by norm_num) (by norm_num) hx
  have hF : HasFDerivAt X F x := by
    rw [show F = _ from d.h.woven.muted.F_eq d.ok.toChartOk t i hc]
    exact (hm.good.diff t _).hasFDerivAt.comp x (diff d.ok.e x).hasFDerivAt
  have hv : fderiv ℝ v x = fderiv ℝ u (X x) * F :=
    he'.fderiv_eq.trans (((diff (hm.smooth_physical t hw) _).hasFDerivAt.comp x hF).fderiv)
  have hu : fderiv ℝ v x * d.r.O t (x, i) = fderiv ℝ u (X x) := by
    rw [hv, mul_assoc, d.O_eq t hx, mat_mul_inverse (d.h.woven.muted.det_ne _ _ hc), mul_one]
  have chain (k) : partialDeriv k u (X x) = ∑ j, (d.row t i j x k) • partialDeriv j v x := by
    have hr (j) : d.row t i j x k = d.r.O t (x, i) (unitVec k) j :=
      (dot_unitVec_right _ _).symm.trans (d.row_dot ..)
    rw [partialDeriv, ← hu, mul_apply_eq_comp]
    simp only [hr, partialDeriv, ← map_smul, ← map_sum, sum_unitVec]
  change D u (X x) = _
  rw [hop.eq, diffOp]
  simp only [chain, map_sum, map_smul, diffSym, sum_apply, smul_apply]
  exact Finset.sum_comm

variable [p.Ready]

private theorem div_curl [KernelTheory] (h : d.Seed m) (he : v = d.P t i m)
    {x} (hx : x ∈ cabins d.c 200) :
    (∑ j, dot (d.row t i j x) (partialDeriv j v x)) = 0 ∧
      (∑ j, cross (d.row t i j x) (partialDeriv j v x - partialDeriv j m x)) = 0 := by
  let w := project (slice (d.f.o.Y t) i) (d.c.push m)
  have hv : v =ᶠ[𝓝 x] w ∘ d.c.e := by
    filter_upwards [d.ok.C.one (i := 800) (by constructor <;> norm_num)
      (d.ok.cabins_inside (by norm_num) (by norm_num) hx)] with y hy
    rw [he, P, Camera.vent, hy, one_smul]
    rfl
  have hm : m =ᶠ[𝓝 x] d.c.push m ∘ d.c.e := by
    filter_upwards [d.ok.C.margin_mem (i := 0) (by constructor <;> norm_num)
      (d.ok.cabins_inside (by norm_num) (by norm_num) hx)] with y hy
    exact (d.ok.push_e m (d.ok.C.mono (p.tick_room (by norm_num)) hy)).symm
  have hY := d.h.woven.muted.moves i
  have hw := hY.smooth_project t h.push h.compact
  constructor
  · simp only [← divgSym, ← physical coordDivergence_op hw hx hv,
      hY.div_project t h.push h.compact, Pi.zero_apply]
  · simp only [map_sub, Finset.sum_sub_distrib, ← curlSym,
      ← physical curl_op hw hx hv, ← physical curl_op h.push hx hm,
      hY.curl_project t h.push h.compact, sub_self]

private theorem recover {x} (hx : d.β x ≠ 0) {a b : R3} {s w}
    (hs : s + dot (d.normal t i x) a = 0)
    (hw : w + cross (d.normal t i x) (a - b) = 0) :
    a - d.tangent t i x b =
      (d.denom t i x)⁻¹ • (cross (d.normal t i x) w - s • d.normal t i x) := by
  rw [tangent_apply, eq_neg_of_add_eq_zero_left hs, eq_neg_of_add_eq_zero_left hw,
      cross_neg_right, cross_cross_right, dot_sub_right, sub_smul, neg_sub,
      smul_sub, smul_sub, smul_smul _ _ (a - b), d.normal_cancel t i hx,
      one_smul, smul_sub, neg_smul, smul_neg]
  abel

/-! ## The key estimate on one section -/

variable [KernelTheory]

/-- Horizontal derivative budget, through one order lower. -/
def Side (d : Desk p) (v : R3 → R3) (B : ℝ) : Prop :=
  ∀ j : Fin 3, j ≠ 2 → Sharp p d.n (partialDeriv j v) B

private theorem recover_pd (h : d.Seed m) (he : v = d.P t i m)
    {B} (hv : d.Side v B) (hm : d.Side m B) (j) :
    Sharp p d.n (fun x => d.β x • (partialDeriv j v x - d.tangent t i x (partialDeriv j m x)))
      (p.a 889 * B) := by
  have hb := nn (hv 0 (by decide))
  by_cases hj : j ≠ 2
  · exact (d.β_slow.short.smul ((hv j hj).sub
      (((d.tangent_E t i).order (Nat.le_succ _)).clm_apply (hm j hj)))).weaken
      (by spend [hb])
  obtain rfl : j = 2 := not_not.mp hj
  have s k hk := dot_E (d.row_slow t i k).short (hv k hk)
  have w k hk := cross_E (d.row_slow t i k).short ((hv k hk).sub (hm k hk))
  have hs := (s 0 (by decide)).add (s 1 (by decide))
  have hw := (w 0 (by decide)).add (w 1 (by decide))
  have hn := (d.row_slow t i 2).short
  have hg := (d.ratio_slow t i).short.smul ((cross_E hn hw).sub (hs.smul hn))
  refine via (d.β_slow.short.smul hg) (by spend [hb]) ?_
  intro x
  by_cases hx : d.β x = 0
  · rw [hx, zero_smul, zero_smul]
  obtain ⟨hd, hc⟩ := div_curl h he (d.ok.cabins_mono (by norm_num) (d.β_supp hx))
  rw [Fin.sum_univ_three] at hd hc
  exact congrArg (d.β x • ·) (recover hx hd hc)

/-- Through full order. Here velocity is the exact projection. -/
private theorem tame_exact (h : d.Seed m) (he : v = d.P t i m)
    (hs : ContDiff ℝ ∞ v) {B R}
    (hv : d.E v B) (hm : d.E m B) (sv : d.Side v B) (sm : d.Side m B)
    (rv : ∀ x, ‖v x‖ ≤ R) (rm : ∀ x, ‖m x‖ ≤ R) :
    d.E (fun x => d.β x • (v x - d.tangent t i x (m x)))
      (2 * (16 * R) + 3 * p.V⁻¹ * (3 * (p.a 890 * B))) := by
  have ht := d.tangent_slow t i
  have hb := d.β_slow
  have hp := hm.order (Nat.le_succ _)
  have hg := (hv.order (Nat.le_succ _)).sub (ht.short.clm_apply hp)
  have sa := ht.smooth.clm_apply h.smooth
  refine lift_pd ?_ ?_ (hb.smooth.smul (hs.sub sa))
  · intro j
    have h1 := hb.short.smul ((ht.part j).clm_apply hp)
    refine via (((hb.part j).smul hg).add ((recover_pd h he sv sm j).sub h1))
      (by spend [nn hv]) ?_
    intro x
    rw [partialDeriv_smul j (diff hb.smooth x) (diff (hs.sub sa) x),
        partialDeriv_sub j (diff hs x) (diff sa x),
        partialDeriv_clm_eval j (diff ht.smooth x) (diff h.smooth x)]
    rw [add_comm ((partialDeriv j (d.tangent t i) x) (m x)), ← sub_sub, smul_sub (d.β x)]
  · intro x
    rw [norm_smul]
    spend [rv x, rm x, d.β_norm x, norm_sub_le (v x) (d.tangent t i x (m x)),
      (d.tangent t i x).le_of_opNorm_le (d.tangent_norm t i x) (m x)]

/-! ## Application to an approximate projection -/

omit [KernelTheory] in
private theorem ultra_side {A B} {M : World → R3}
    (h : Ultra d.c d.k M A) (ha : A ≤ p.x 300 * B)
    (hb : ∀ i, d.E (slice M i) B) (i) :
    d.Side (slice M i) (p.a 861 * B) := by
  intro j hj
  have hu : (unitVec j : R3) 2 = 0 := by simp [unitVec, hj.symm]
  have := h.horizontal d.ok.toFlatOk (d.bound.trans (by decide)) ha hb hu i
  rw [norm_unitVec, mul_one] at this
  exact this.order (Nat.le_succ _)

variable [KernelLaw p]

omit [p.Ready] [KernelTheory] in
theorem raw (h : d.Seed m) {A ε} (hm : d.E m A) (he : d.E (v - d.P t i m) ε) :
    d.E v (ε + p.a 882 * A) := by
  refine via (he.add (d.P_sharp h.smooth h.supp hm t i).2) le_rfl ?_
  intro x
  exact (sub_add_cancel _ _).symm

variable {M Y : World → R3} {R : ℝ}

/-- On active zones, the velocity through full order can be compared
to momentum projected orthogonally, with a budget close to *values*. -/
theorem tame (h : ∀ i, d.Seed (slice M i))
    (u : Ultra d.c d.k M (p.x 50 * R)) (v : Ultra d.c d.k Y (p.x 50 * R))
    (hm : ∀ i, d.E (slice M i) (p.V * R / p.a 895))
    (he : ∀ i, d.E (slice Y i - d.P t i (slice M i)) (R / p.a 895))
    (i) (hr : ∀ x, ‖M (x, i)‖ ≤ R) :
    d.E (fun x => d.β x • (Y (x, i) - d.tangent t i x (M (x, i)))) (p.L ^ 3 * R) := by
  have hR := (norm_nonneg _).trans (hr 0)
  have hy j := raw (h j) (hm j) (he j)
  have sy := ultra_side v (by spend [hR]) hy i
  let B := p.V * R / p.a 894
  have sm : d.Side (slice M i) B :=
    fun j hj => (ultra_side u (by spend [hR]) hm i j hj).weaken (by unfold B; spend [hR])

  let Z := d.P t i (slice M i)
  obtain ⟨hs, hz⟩ := d.P_sharp (h i).smooth (h i).supp (hm i) t i
  have hv (x) : ‖Z x‖ ≤ p.L ^ 2 * R :=
    d.P_sup (h i).smooth (h i).supp (hm i) hr (by spend [hR]) t i x
  have sz : d.Side Z B := by
    intro j hj
    have nk : (d.n : ℝ) + 1 ≤ 390 := by exact_mod_cast d.bound
    have e := (he i).dir (by spend []) (unitVec j)
    rw [norm_unitVec] at e
    refine via ((sy j hj).sub e) (by unfold B; spend [hR, nk]) ?_
    intro x
    change _ = _ - partialDeriv j (slice Y i - Z) x
    rw [partialDeriv_sub_pi j (diff (smooth_slice v.smooth i) x) (diff hs x), sub_sub_cancel]

  have exact_cost := tame_exact (h i) rfl hs (hz.weaken (by unfold B; spend [hR]))
    ((hm i).weaken (by unfold B; spend [hR])) sz sm hv
    (fun x => (hr x).trans (by spend [hR]))
  refine via ((d.β_E.smul (he i)).add exact_cost) (by unfold B; spend [hR]) ?_
  intro x
  rw [Pi.sub_apply, ← smul_add, sub_add_sub_cancel]
  rfl

/-- Consequence with an ordinary budget, so the principal term
in the estimate can be paid for as well. -/
theorem tame_velocity (h : ∀ i, d.Seed (slice M i))
    (u : Ultra d.c d.k M (p.x 50 * R)) (v : Ultra d.c d.k Y (p.x 50 * R))
    (hm : ∀ i, d.E (slice M i) R)
    (he : ∀ i, d.E (slice Y i - d.P t i (slice M i)) (R / p.a 895)) (i) :
    d.E (slice Y i) (p.a 883 * R) ∧
    d.E (d.β • slice Y i) (p.L ^ 4 * R) := by
  have hR := nn (hm i)
  constructor
  · exact (raw (h i) (hm i) (he i)).weaken (by spend [hR])
  · have g := tame h u v (fun j => (hm j).weaken (by spend [hR])) he i (value (hm i))
    refine via (g.add (d.β_E.smul ((d.tangent_E t i).clm_apply (hm i)))) (by spend [hR]) ?_
    intro x
    rw [← smul_add, slice, sub_add_cancel]
    rfl

end Desk
end PressureFeedback.ChamberPackets.RB

end

end OAI.MathematicalPhysics.NavierStokes
