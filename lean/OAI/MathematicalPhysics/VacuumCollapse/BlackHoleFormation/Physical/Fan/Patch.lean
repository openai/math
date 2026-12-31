module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan.Model
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A compact patch gives physical area growth
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
section
namespace Physical.Fan
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology

open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open Aux

/-!
## Coercivity for a fan

We prove an infinitesimal estimate `lower` for the angular separation of the
backward rays from scri. Only label tangencies compatible with the
semiconcave supports are considered. Even if the cut is irregular these are
closed conditions sensitive to the *sign* of slope variation (see
`Tangent`). At depth x we estimate conformal length from below in terms of
angle variation and x times slope variation. Variation in depth drops out:
the radial direction is null and orthogonal by the contact relation.

Put label derivative = (x a, b), with a endpoint variation / x and b
slope variation. Normalize (a, b) and let x tend to zero. Now a is tangent
to the support, and a.Ang · b ≤ 0. We need strict conformal positivity
of

    face' a + vel' b

where vel is the initial velocity per depth, differentiated here in the
slope direction. Both terms are orthogonal to vel, hence have squared
length nonnegative. Their pairing is a positive factor times − a.Ang · b;
indeed for arbitrary b this follows by differentiating

    g(vel, face' (p · u, u)) = 0

in slope p. These relations force strict positivity (`bend`, `boundary`).
Then extend by compactness, using that rendering the ray in the parameter
y=x^(1/M) provides a C¹ coefficient vel for its deviation / x.
-/

section
open SmoothBranching.Extensions

/-- Euclidean norm squared of readout differential, with the slope component scaled by x. -/
def weighted (v w : Ang) (x : ℝ) (d : Label) :=
  (x * (d.2 ⬝ᵥ v)) ^ 2 + (w ⬝ᵥ d.1.2) ^ 2

def Lower (m : Model) (C : ℝ) (v w : Ang) (δ : ℝ) (P : Strip) : Prop :=
  ∀ d : Strip, Tangent C P.2 d.2 → d.2 ≠ 0 →
    δ ^ 2 * weighted v w (m.x (m.F P)) d.2 <
    bil (m.g.mat (m.F P)) (fderiv ℝ m.F P d) (fderiv ℝ m.F P d)

variable {m : Model} {v w : Ang}
  {C δ : ℝ} {l d : Label}

lemma bend {g : Mat 4 4} (hg : Lorentz g)
    {n} (hn : bil g n n = 0) (hn' : n ≠ 0)
    (A B : Ang → V 4)
    (hA : ∀ a, bil g n (A a) = 0) (hB : ∀ b, bil g n (B b) = 0)
    {k : ℝ} (hk : 0 < k)
    (cross : ∀ b a, bil g (B b) (A a) = -(k * (b ⬝ᵥ a)))
    {a b} (nontriv : a = 0 → b = 0 → False) (mono : b ⬝ᵥ a ≤ 0) :
    0 < bil g (A a + B b) (A a + B b) := by
  rw [bil_add_self hg.isSymm, bil_comm hg.isSymm (A a) (B b), cross]
  have h := mul_nonneg zero_le_two
    (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le mono))
  by_cases ha : a = 0
  · have hb : b ≠ 0 := nontriv ha
    refine add_pos_of_nonneg_of_pos (add_nonneg (hg.perp_nonneg' hn.le hn' (hA a)) h) ?_
    by_contra! hh
    obtain ⟨r, hr⟩ := hg.collinear hn.le hn' hh (hB b)
    have e := cross b b
    rw [hr, bil_smul_left, hA, mul_zero] at e
    exact (neg_neg_of_pos (mul_pos hk (dot_pos hb))).ne e.symm
  · refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ?_ h)
      (hg.perp_nonneg' hn.le hn' (hB b))
    by_contra! hh
    obtain ⟨r, hr⟩ := hg.collinear hn.le hn' hh (hA a)
    have e := cross a a
    rw [bil_comm hg.isSymm, hr, bil_smul_left, hB, mul_zero] at e
    exact (neg_neg_of_pos (mul_pos hk (dot_pos ha))).ne e.symm

lemma diff_perp {g : Mat 4 4} {n a : ℝ → V 4} {n' a' : V 4}
    (dn : HasDerivAt n n' 0) (da : HasDerivAt a a' 0)
    (h : ∀ t, bil g (n t) (a t) = 0) :
    bil g n' (a 0) = -bil g (n 0) a' := by
  have r := (hasDerivAt_const (0 : ℝ) g).bil dn da
  rw [zero_bil, zero_add, show (fun t => bil g (n t) (a t)) = (fun _ => 0) from funext h] at r
  exact eq_neg_of_add_eq_zero_left (r.unique (hasDerivAt_const ..))

def scale (x : ℝ) (d : Label) : Label := (x • d.1, d.2)

def W (m : Model) (P : Strip) (x : ℝ) (d : Label) : V 4 :=
  fderiv ℝ m.face P.2.1 d.1 + fderiv ℝ m.vel P (0, scale x d)

lemma boundary (hl : ∀ b, m.Tip (l.1, b))
    (dv : DifferentiableAt ℝ m.vel (0, l))
    (hg : Lorentz (m.g.mat (m.face l.1)))
    (ht : Tangent 0 l d) (hd : d ≠ 0) :
    let w := W m (0, l) 0 d
    0 < bil (m.g.mat (m.face l.1)) w w := by
  let g := m.g.mat (m.face l.1)
  let D := fderiv ℝ m.face l.1
  let n (p : Ang) := m.vel (0, l.1, p)
  have N (p : Ang) : bil g (n p) (n p) = 0 := (hl p).1
  let A (p a : Ang) := D (p ⬝ᵥ a, a)
  let B (b : Ang) := fderiv ℝ m.vel (0, l) (0, 0, b)
  have perp (p a) : bil g (n p) (A p a) = 0 := by
    obtain ⟨k, _, pair⟩ := (hl p).2
    exact (pair _).trans (by rw [sub_self, mul_zero])
  obtain ⟨k, hk, pair⟩ := (hl l.2).2
  let line (b : Ang) (t : ℝ) := l.2 + t • b
  have zero (b) : line b 0 = l.2 := by simp only [line, zero_smul, add_zero]
  have dn (b) : HasDerivAt (fun t => n (line b t)) (B b) 0 :=
    HasFDerivAt.comp_hasDerivAt 0
      (show HasFDerivAt m.vel _ (0, l.1, line b 0) by rw [zero]; exact dv.hasFDerivAt)
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk ((hasDerivAt_const 0 l.1).prodMk (line_deriv _ b)))
  have hB (b) : bil g (n l.2) (B b) = 0 := by
    have h := diff_perp (dn b) (dn b) (fun _ => N _)
    rw [zero, bil_comm hg.isSymm] at h
    exact neg_eq_self.mp h.symm
  have cross (b a) : bil g (B b) (A l.2 a) = -(k * (b ⬝ᵥ a)) := by
    have da : HasDerivAt (fun t => A (line b t) a) (D (b ⬝ᵥ a, 0)) 0 := by
      have h := (line_deriv l.2 b).dotProduct (hasDerivAt_const 0 a)
      rw [dotProduct_zero, add_zero] at h
      exact D.hasFDerivAt.comp_hasDerivAt 0 (h.prodMk (hasDerivAt_const 0 a))
    have h := diff_perp (dn b) da (fun _ => perp _ _)
    rw [zero] at h
    exact h.trans (congrArg Neg.neg ((pair _).trans (by rw [dotProduct_zero, sub_zero])))
  have hA : D d.1 = A l.2 d.1.2 := congrArg D (Prod.ext ht.1 rfl)
  dsimp only [W, scale]
  rw [zero_smul, hA]
  refine bend hg (N l.2) ?_ (A l.2) B (perp l.2) hB hk cross ?_ ?_
  · intro he
    have h : bil g (n l.2) (D (1, 0)) = k := by
      simpa only [dotProduct_zero, sub_zero, mul_one] using pair (1, 0)
    rw [he, bil_zero_left] at h
    exact hk.ne h
  · intro h₁ h₂
    exact hd (Prod.ext (Prod.ext (ht.1.trans (by rw [h₁, dotProduct_zero]; rfl)) h₁) h₂)
  · exact ht.2.trans_eq (by rw [rem, zero_mul, mul_zero])

lemma Tangent.smul (h : Tangent C l d) (r : ℝ) : Tangent C l (r • d) :=
  ⟨(congrArg (r • ·) h.1).trans (dotProduct_smul ..).symm, mono_smul h.2 r⟩

lemma Tangent.unscale {x : ℝ} (h : Tangent C l (scale x d)) (hx : 0 < x) :
    Tangent (C * x) l d := by
  constructor
  · apply mul_left_cancel₀ hx.ne'
    exact h.1.trans (dotProduct_smul ..)
  · have u := h.2
    dsimp only [scale, Prod.smul_snd] at u
    rw [dotProduct_smul, smul_eq_mul] at u
    refine le_of_mul_le_mul_left (u.trans_eq ?_) hx
    rw [rem, rem, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ac_rfl

def Strong (m : Model) (v w : Ang)
    (g : Mat 4 4) (P : Strip) (x δ : ℝ) (d : Label) : Prop :=
  δ ^ 2 * weighted v w 1 d < bil g (W m P x d) (W m P x d)

lemma strong_homog {g : Mat 4 4} {P : Strip} {x : ℝ}
    (h : ∀ d, ‖d‖ = 1 → Tangent C l d → Strong m v w g P x δ d)
    (hd : d ≠ 0) (ht : Tangent C l d) : Strong m v w g P x δ d := by
  have hp := norm_pos_iff.mpr hd
  let r := ‖d‖⁻¹
  have hr : 0 < r := inv_pos.mpr hp
  have hu : ‖r • d‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact inv_mul_cancel₀ hp.ne'
  have hh := h _ hu (ht.smul r)
  have wt : weighted v w 1 (r • d) = r ^ 2 * weighted v w 1 d := by
    simp only [weighted, one_mul, Prod.smul_fst, Prod.smul_snd,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_pow, mul_add]
  have ew : W m P x (r • d) = r • W m P x d := by
    have e : ((0 : ℝ), scale x (r • d)) = r • ((0 : ℝ), scale x d) := by
      rw [scale, scale, Prod.smul_fst, smul_comm x, Prod.smul_mk r (0 : ℝ), smul_zero]
      rfl
    rw [W, W, e, Prod.smul_fst, map_smul, map_smul, ← smul_add]
  rw [Strong, wt, mul_left_comm, ew, bil_smul_left, bil_smul_right, ← mul_assoc r, ← sq,
    mul_lt_mul_iff_right₀ (pow_pos hr _)] at hh
  exact hh

variable {P : Strip}

lemma leg_null (h : m.Leg P) :
    let n := fderiv ℝ m.F P (1, 0)
    bil (m.g.mat (m.F P)) n n = 0 :=
  h.contact _ (dotProduct_zero _).symm

lemma drop_time (h : m.Leg P)
    (hg : (m.g.mat (m.F P)).IsSymm)
    (ht : Tangent C P.2 d) (t : ℝ) :
    let g := m.g.mat (m.F P)
    let D := fderiv ℝ m.F P
    bil g (D (t, d)) (D (t, d)) = bil g (D (0, d)) (D (0, d)) := by
  dsimp only
  have e : (t, d) = t • ((1 : ℝ), (0 : Label)) + (0, d) := by
    rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero, zero_add]
  rw [e, map_add, map_smul, bil_add_self hg, bil_smul_left, bil_smul_right,
    leg_null h, mul_zero, mul_zero, bil_smul_left, h.contact (0, d) ht.1,
    mul_zero, mul_zero, zero_add, zero_add]

lemma lower_of_strong
    (df : DifferentiableAt ℝ m.face P.2.1)
    (dv : DifferentiableAt ℝ m.vel P)
    (dr : DifferentiableAt ℝ m.F P)
    (hy : 0 < P.1)
    (h : m.Leg P)
    (hg : (m.g.mat (m.F P)).IsSymm)
    (hs : ∀ d, ‖d‖ = 1 → Tangent (C * P.1 ^ m.M) P.2 d →
      Strong m v w (m.g.mat (m.F P)) P (P.1 ^ m.M) δ d) :
    Lower m C v w δ P := by
  let x := P.1 ^ m.M
  have hx : 0 < x := pow_pos hy _
  rintro ⟨t, d⟩ (ht : Tangent C P.2 d) (hd : d ≠ 0)
  obtain ⟨d, rfl⟩ : ∃ e, scale x e = d :=
    ⟨(x⁻¹ • d.1, d.2), Prod.ext (smul_inv_smul₀ hx.ne' d.1) rfl⟩
  have hn : d ≠ 0 := by
    rintro rfl
    exact hd (Prod.ext (smul_zero _) rfl)
  have he := strong_homog hs hn (ht.unscale hx)
  have wt : weighted v w x (scale x d) = x ^ 2 * weighted v w 1 d := by
    simp only [weighted, scale, one_mul, Prod.smul_snd,
      dotProduct_smul, smul_eq_mul, mul_pow, mul_add]
  have dd : fderiv ℝ m.F P (0, scale x d) = x • W m P x d := by
    rw [fan_deriv df dv dr, W, smul_add, ← map_smul _ x d.1]
    rfl
  dsimp only
  rw [drop_time h hg ht, dd, h.1, wt, mul_left_comm, bil_smul_left, bil_smul_right,
    ← mul_assoc x, ← sq, mul_lt_mul_iff_right₀ (pow_pos hx _)]
  exact he

lemma Tangent.closed {ι : Type*} {F : Filter ι} [F.NeBot]
    {Cin : ι → ℝ} {lin din : ι → Label}
    (h : ∀ᶠ i in F, Tangent (Cin i) (lin i) (din i))
    (hC : Tendsto Cin F (𝓝 C)) (hl : Tendsto lin F (𝓝 l)) (hd : Tendsto din F (𝓝 d)) :
    Tangent C l d :=
  ⟨tendsto_nhds_unique_of_eventuallyEq hd.fst_nhds.fst_nhds
      (tendsto_dot hl.snd_nhds hd.fst_nhds.snd_nhds)
      (h.mono fun _ hi => hi.1),
   le_of_tendsto_of_tendsto (tendsto_dot hd.snd_nhds hd.fst_nhds.snd_nhds)
      (tendsto_const_nhds.mul (hC.mul (tendsto_dot hd.fst_nhds.snd_nhds hd.fst_nhds.snd_nhds)))
      (h.mono fun _ hi => hi.2)⟩

lemma wt_cont (v w : Ang) {ι : Type*} {F : Filter ι}
    {din : ι → Label} (hd : Tendsto din F (𝓝 d)) :
    Tendsto (fun i => weighted v w 1 (din i)) F (𝓝 (weighted v w 1 d)) :=
  ((tendsto_const_nhds.mul (tendsto_dot hd.snd_nhds tendsto_const_nhds)).pow 2).add
    ((tendsto_dot tendsto_const_nhds hd.fst_nhds.snd_nhds).pow 2)

lemma tendsto_eval {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Filter ι} {A : ι → E →L[ℝ] F} {u : ι → E} {A₀ u₀}
    (hA : Tendsto A L (𝓝 A₀)) (hu : Tendsto u L (𝓝 u₀)) :
    Tendsto (fun i => A i (u i)) L (𝓝 (A₀ u₀)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto _).comp (hA.prodMk_nhds hu)

lemma strong_extension
    (hl : ∀ b, m.Tip (l.1, b))
    (dv : ContDiffAt ℝ 1 m.vel (0, l))
    (df : ContDiffAt ℝ 1 m.face l.1)
    (hg : Lorentz (m.g.mat (m.face l.1)))
    (C : ℝ) (v w : Ang)
    {ι : Type*} {F : Filter ι} {gi : ι → Mat 4 4} {p : ι → Strip} {x δ : ι → ℝ}
    (tg : Tendsto gi F (𝓝 (m.g.mat (m.face l.1))))
    (tp : Tendsto p F (𝓝 (0, l))) (tx : Tendsto x F (𝓝 0)) (tδ : Tendsto δ F (𝓝 0)) :
    ∀ᶠ i in F, ∀ d, ‖d‖ = 1 → Tangent (C * x i) (p i).2 d →
      Strong m v w (gi i) (p i) (x i) (δ i) d := by
  refine ev_all_ultra fun u hu di => Ultrafilter.eventually_imp.mpr fun h1 =>
    Ultrafilter.eventually_imp.mpr fun ht => ?_
  have hp := tp.mono_left hu
  have hx := tx.mono_left hu
  obtain ⟨d, hd1, td⟩ := unit_lim h1
  have hd : d ≠ 0 := norm_ne_zero_iff.mp (hd1.symm ▸ one_ne_zero)
  have ta : Tangent 0 l d := (mul_zero C) ▸ Tangent.closed ht
    (tendsto_const_nhds.mul hx) hp.snd_nhds td
  have tw : Tendsto (fun i => W m (p i) (x i) (di i)) u
      (𝓝 (W m (0, l) 0 d)) :=
    (tendsto_eval ((df.continuousAt_fderiv one_ne_zero).tendsto.comp hp.snd_nhds.fst_nhds)
      td.fst_nhds).add
      (tendsto_eval ((dv.continuousAt_fderiv one_ne_zero).tendsto.comp hp)
        (tendsto_const_nhds.prodMk_nhds ((hx.smul td.fst_nhds).prodMk_nhds td.snd_nhds)))
  refine (((tδ.mono_left hu).pow 2).mul (wt_cont v w td)).eventually_lt
    ((tg.mono_left hu).bil tw tw) ?_
  rw [sq, zero_mul, zero_mul]
  exact boundary hl (dv.differentiableAt one_ne_zero) hg ta hd

lemma Model.Optical.cd_F (h : m.Optical l.1) : ContDiffAt ℝ 1 m.F (0, l) :=
  (h.cd.comp ((0 : ℝ), l) contDiffAt_id.snd.fst).add ((contDiffAt_id.fst.pow _).smul (h.cd_vel l.2))

lemma Model.Optical.F_lim (h : m.Optical l.1) :
    Tendsto m.F (𝓝 (0, l)) (𝓝 (m.face l.1)) := by
  rw [← fan_zero _ l h.order]
  exact h.cd_F.continuousAt

theorem lower (h : m.Optical l.1)
    (C : ℝ) (v w : Ang) :
    ∃ δ > 0, ∀ᶠ P in 𝓝 ((0 : ℝ), l), 0 < P.1 →
      Lower m C v w δ P := by
  have tp : Tendsto Prod.snd (𝓝[>] (0 : ℝ) ×ˢ 𝓝 ((0 : ℝ), l)) _ := tendsto_snd
  have tx := tp.fst_nhds.pow m.M
  dsimp only at tx
  rw [zero_pow h.order.ne'] at tx
  have hs := strong_extension (l := l) h.tip (h.cd_vel l.2) h.cd
    h.good.self_of_nhds C v w
    (h.cont.tendsto.comp (h.F_lim.comp tp)) tp tx
    (tendsto_fst.mono_right nhdsWithin_le_nhds)
  obtain ⟨δ, hδ, hs⟩ := (eventually_mem_nhdsWithin.and hs.curry).exists
  refine ⟨δ, hδ, ?_⟩
  have tf : Tendsto (fun p : Strip => p.2.1) (𝓝 (0, l)) (𝓝 l.1) :=
    tendsto_id.snd_nhds.fst_nhds
  filter_upwards [hs, h.leg l.2, near_one (h.cd_F (l := l)), near_one (h.cd_vel l.2),
    tf.eventually (near_one h.cd), (h.F_lim (l := l)).eventually h.good]
    with P hs h dr dv df hg hy
  exact lower_of_strong (df.differentiableAt one_ne_zero)
    (dv.differentiableAt one_ne_zero) (dr.differentiableAt one_ne_zero)
    hy (h hy) hg.isSymm hs

end

/-!
## Comparison projection for slice area
-/

section

open MeasureTheory

variable {v w : Ang} {a L : ℝ}

def out (v w : Ang) (a L : ℝ) (l : Label) : Ang :=
  ![a * (l.2 ⬝ᵥ v), a * (L * (w ⬝ᵥ l.1.2))]

def outCL (v w : Ang) (a L : ℝ) : Strip →L[ℝ] Ang :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => out v w a L p.2
    map_add' := by
      intro p q
      funext i
      fin_cases i <;> simp [out, add_dotProduct, dotProduct_add, mul_add]
    map_smul' := by
      intro r p
      funext i
      fin_cases i <;> simp [out, smul_dotProduct, dotProduct_smul, mul_left_comm _ r]
  }

lemma volume_out (ha : 0 < a) {K : Set Label}
    (h : (interior (readout v w '' K)).Nonempty) (n : ℝ) :
    ∃ L > 0, ENNReal.ofReal n ≤ volume (out v w a L '' K) := by
  obtain ⟨⟨r, s⟩, hrs⟩ := h
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp (mem_interior_iff_mem_nhds.mp hrs)
  obtain ⟨r₁, r₂, _, hr, subr⟩ := exists_Icc_mem_subset_of_mem_nhds hU
  obtain ⟨s₁, s₂, _, hs, subs⟩ := exists_Icc_mem_subset_of_mem_nhds hV
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at hr hs
  have ar : 0 < a * (r₂ - r₁) := mul_pos ha (sub_pos.mpr (hr.1.trans hr.2))
  have big : Tendsto (fun L => a * (r₂ - r₁) * (a * L * (s₂ - s₁))) atTop atTop :=
    ((tendsto_id.const_mul_atTop ha).atTop_mul_const
      (sub_pos.mpr (hs.1.trans hs.2))).const_mul_atTop ar
  obtain ⟨L, hL, hn⟩ :=
    ((eventually_gt_atTop 0).and (big.eventually (eventually_ge_atTop n))).exists
  have al := mul_pos ha hL
  let J : Set Ang := Icc ![a * r₁, a * L * s₁] ![a * r₂, a * L * s₂]
  have vol : ENNReal.ofReal n ≤ volume J := by
    refine (ENNReal.ofReal_le_ofReal hn).trans_eq ?_
    rw [ENNReal.ofReal_mul ar.le, Real.volume_Icc_pi, Fin.prod_univ_two, mul_sub, mul_sub]
    rfl
  refine ⟨L, hL, vol.trans (measure_mono ?_)⟩
  rintro z ⟨z₁, z₂⟩
  have inv {r q b c : ℝ} (hb : 0 < b) (hc : b * r ≤ c) (hc' : c ≤ b * q) :
      b⁻¹ * c ∈ Icc r q :=
    ⟨(le_inv_mul_iff₀ hb).mpr hc, (inv_mul_le_iff₀ hb).mpr hc'⟩
  obtain ⟨l, hl, e⟩ := h (show (a⁻¹ * z 0, (a * L)⁻¹ * z 1) ∈ U ×ˢ V from
    ⟨subr (inv ha (z₁ 0) (z₂ 0)), subs (inv al (z₁ 1) (z₂ 1))⟩)
  rw [readout, Prod.mk.injEq] at e
  refine ⟨l, hl, ?_⟩
  rw [out, e.1, e.2, mul_inv_cancel_left₀ ha.ne', ← mul_assoc, mul_inv_cancel_left₀ al.ne']
  funext i; fin_cases i <;> rfl

lemma output_ineq {x R δ b u v : ℝ} (hx : 0 < x) (hR : 0 < R)
    (hL : 0 < L) (small : x * L ≤ 1)
    (h : δ ^ 2 * ((x * u) ^ 2 + v ^ 2) < b) :
    (R * δ * u) ^ 2 + (R * δ * (L * v)) ^ 2 < R ^ 2 * (x⁻¹ ^ 2 * b) := by
  rw [mul_pow (R * δ), mul_pow (R * δ), ← mul_add, mul_pow, mul_assoc,
    mul_lt_mul_iff_right₀ (pow_pos hR _), inv_pow, lt_inv_mul_iff₀ (pow_pos hx _),
    mul_left_comm, mul_add (x ^ 2), ← mul_pow, ← mul_pow, ← mul_assoc x L, mul_pow (x * L)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (mul_pos hx hL).le small))) (sq_nonneg _)) h

lemma out_lt {x R δ b : ℝ} {d : Strip} (hx : 0 < x) (hR : 0 < R)
    (hL : 0 < L) (small : x * L ≤ 1)
    (h : δ ^ 2 * weighted v w x d.2 < b) :
    outCL v w (R * δ) L d ⬝ᵥ outCL v w (R * δ) L d < R ^ 2 * (x⁻¹ ^ 2 * b) := by
  rw [dotProduct, Fin.sum_univ_two, ← sq, ← sq]
  exact output_ineq hx hR hL small h

end

/-! ## Patch realization -/

variable {N : Mfd 4} {g : Lor N} {U EH : Set N} {e : V 4 → N}
  {m : Model} {φ : Ang → ℝ} {D : Ang → Set Ang} {v w : Ang}
  {r R a L C δ : ℝ} {l : Label} {rim : Set (V 4)} {W : Set Ang}

lemma compatible {K : Set Label} (hk : K ⊆ labels φ D C W) : Compatible C K := by
  intro l hl m hm
  change m.1.1 - l.1.1 ≤ cost C l.2 (m.1.2 - l.1.2)
  rw [(hk hm).2.2.1]
  exact (hk hl).2.2.2 _ (interior_subset (hk hm).1)

lemma event (hl : l ∈ labels φ D C W) :
    (φ l.1.2, l.1.2) = l.1 :=
  Prod.ext hl.2.2.1.symm rfl

lemma steep {p : Strip}
    (hlow : Lower m C v w δ p)
    (leg : m.Leg p) (hf : ContDiffAt ℝ 1 m.F p)
    (hg : Lorentz (m.g.mat (m.F p)))
    (he : CdAt (flat 4) N 1 e (m.F p))
    (ha : R ≤ m.x (m.F p) * a)
    (h : (g.cone (e (m.F p))).pull (jac (flat 4) N e (m.F p)) = (m.g.cone (m.F p)).scale (a ^ 2))
    (hx : 0 < m.x (m.F p)) (hr : 0 < r) (hR : 0 < R) (hL : 0 < L)
    (small : m.x (m.F p) * L ≤ 1) :
    Steep (g.scale (r ^ 2)) (e ∘ m.F) C (outCL v w (r * R * δ) L) p := by
  have ha' : 0 < a := pos_of_mul_pos_right (hR.trans_le ha) hx.le
  have det : (jac (flat 4) N e (m.F p)).det ≠ 0 := by
    have l : Lorentz ((g.cone (e (m.F p))).pull (jac (flat 4) N e (m.F p))).g := by
      rw [h]
      exact hg.smul (pow_pos ha' _)
    exact (lorentz_pull_iff.mp l).2
  refine Steep.map (g := m.g.scale ((r * a) ^ 2)) ?_ he ?_ det
  · refine ⟨hf.continuousAt, _, hf.hasStrictFDerivAt one_ne_zero,
      (Cone.scale_causal _ (pow_pos (mul_pos hr ha') 2)).mpr leg.causal, leg.nonzero, ?_⟩
    intro d ht hd
    specialize hlow _ ht hd
    refine (out_lt hx (mul_pos hr hR) hL small hlow).trans_le ?_
    have hn := (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hlow.le
    change _ ≤ bil ((r * a) ^ 2 • _) _ _
    rw [smul_bil, ← mul_assoc, ← mul_pow, mul_assoc r R]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg hr.le (mul_nonneg hR.le (inv_pos.mpr hx).le))
      (mul_le_mul_of_nonneg_left ((mul_inv_le_iff₀ hx).mpr ?_) hr.le) _) hn
    exact ha.trans_eq (mul_comm ..)
  · exact (Cone.pull_scale _ _ _).trans (by rw [h, Cone.scale_scale]; rw [mul_pow]; rfl)

lemma near (opt : m.Optical l.1) (real : m.Realizes l.1 rim g U EH e)
    (hr : 0 < r) (C : ℝ) (v w : Ang) :
    ∃ a > 0, ∀ᶠ p in 𝓝 ((0 : ℝ), l), 0 < p.1 → m.F p ∈ rim →
      ∀ L > 0, p.1 ^ m.M * L ≤ 1 →
        Steep (g.scale (r ^ 2)) (e ∘ m.F) C (outCL v w a L) p := by
  obtain ⟨δ, hδ, low⟩ := lower opt C v w
  obtain ⟨R, hR, real⟩ := real.conformal
  refine ⟨r * R * δ, mul_pos (mul_pos hr hR) hδ, ?_⟩
  filter_upwards [low, opt.F_lim.eventually (opt.good.and real),
    near_one opt.cd_F, opt.leg l.2] with p low hrim hf hleg hp hmem L hL small
  have hx := (hleg hp).depth
  have xpos := hx.symm ▸ pow_pos hp m.M
  obtain ⟨he, a, ha, h⟩ := hrim.2 hmem xpos
  exact steep (low hp) (hleg hp) hf hrim.1 he ha h xpos hr hR hL (hx.symm ▸ small)

lemma escapes (ready : m.Ready φ D rim)
    (real : ∀ z, m.Realizes (φ z, z) rim g U EH e)
    {K : Set Label} (compact : IsCompact K) (family : K ⊆ labels φ D C W)
    {b : ℝ} (hb : 0 < b) (maps : MapsTo m.F (Ioc 0 b ×ˢ K) rim)
    (Z : Set N) (sub : Z ⊆ U) (cmp : IsCompact Z) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ l ∈ K, e (m.F (y, l)) ∉ Z := by
  refine ev_all_ultra fun u hu l => Ultrafilter.eventually_imp.mpr fun hl => ?_
  obtain ⟨l₀, h₀, tl⟩ := compact_lim compact hl
  have eq := event (family h₀)
  have opt : m.Optical l₀.1 := eq ▸ ready.optical _
  have esc := (real l₀.1.2).escape Z sub cmp
  rw [eq] at esc
  have ty := tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)
  filter_upwards [(opt.F_lim.comp (ty.prodMk_nhds tl)).eventually esc,
    hu (Ioc_mem_nhdsGT hb), hl] with y hy hy' hl
  exact hy (maps ⟨hy', hl⟩)

theorem Model.Ready.nonempty (ready : m.Ready φ D rim) : rim.Nonempty := by
  obtain ⟨_, _, _, hg⟩ := ready.gap
  obtain ⟨_, _, _, l, hl, -⟩ := ready.data.fan hg
  obtain ⟨_, ht, -, maps⟩ := ready.into _ _ _ hl
  obtain ⟨b, hb, W, hw, s⟩ := box (eventually_mem_set.mpr ht)
  exact ⟨_, maps ⟨s l (mem_of_mem_nhds hw) b ⟨hb.le, le_rfl⟩, hb, hl⟩⟩

theorem Model.Ready.expands (ready : m.Ready φ D rim)
    (real : ∀ z, m.Realizes (φ z, z) rim g U EH e) :
    Expands g U EH := by
  intro r hr n
  obtain ⟨_, v, _, hg⟩ := ready.gap
  obtain ⟨C, W, w, l, hl, get⟩ := ready.data.fan hg
  have opt : m.Optical l.1 := event hl ▸ ready.optical _
  have real₀ : m.Realizes l.1 rim g U EH e := event hl ▸ real _
  obtain ⟨T, ht, inj, maps⟩ := ready.into _ _ _ hl
  obtain ⟨a, ha, h⟩ := near opt real₀ hr C v w
  obtain ⟨b₀, hb₀, V, hv, s⟩ := box (h.and (eventually_mem_set.mpr ht))
  obtain ⟨K, hK, hsub, hsize⟩ := get _ hv
  have family : K ⊆ labels φ D C W := fun _ hk => (hsub hk).2
  obtain ⟨L, hL, vol⟩ := volume_out ha hsize n
  have small : ∀ᶠ b in 𝓝[>] (0 : ℝ), b ^ m.M * L < 1 :=
    (((tendsto_id.mono_left nhdsWithin_le_nhds).pow m.M).mul_const L).eventually
      (gt_mem_nhds (by rw [zero_pow opt.order.ne', zero_mul]; exact zero_lt_one))
  obtain ⟨b, hb, hs⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hb₀)).and small).exists
  have sl (p) (hp : p ∈ Ioc 0 b ×ˢ K) :=
    s _ (hsub hp.2).1 _ ⟨hp.1.1.le, hp.1.2.trans hb.2⟩
  have sub : Ioc 0 b ×ˢ K ⊆ T ∩ (Ioi 0 ×ˢ labels φ D C W) :=
    fun _ hp => ⟨(sl _ hp).2, hp.1.1, family hp.2⟩
  have maps' := maps.mono_left sub
  refine ⟨b, hb.1, K, hK, C, compatible family, outCL v w a L, out v w a L, fun _ => rfl, vol,
    e ∘ m.F, ?_, real₀.inj.comp (inj.mono sub) maps', real₀.maps.comp maps',
    escapes ready real hK family hb.1 maps'⟩
  intro p hp
  exact (sl p hp).1 hp.1.1 (maps' hp) _ hL
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.1.1.le hp.1.2 _) hL.le).trans hs.le)

public theorem model_provider : ModelAPI where
  nonempty := Model.Ready.nonempty
  expands := Model.Ready.expands

end Physical.Fan
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.Fan.model_provider
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
