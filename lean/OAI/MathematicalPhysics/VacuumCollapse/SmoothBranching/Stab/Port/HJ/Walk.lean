module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Along
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Sheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Short Hamilton passages versus null rays

The scaled lifts of the slice-parameterized rays admit a Hamilton clock:
the spacetime quadratic symbol's flow traverses the same arc with a
reparametrization. In particular:

* inverse propagation along the lifted ray follows from inverse
  propagation on sufficiently short Hamilton passages. Here the starts
  and ends of passages can even be restricted to a dense set.
* a sufficiently short Hamilton trajectory arriving at the endpoint
  (right orientation) must start in the open arc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Topology Bichar
open Laser.Cross (Passage)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Walk

lemma invert_clock {f : ℝ → ℝ} {d t} (hc : Continuous f) (mono : StrictMono f)
    (hd : HasDerivAt f d t) (ne : d ≠ 0) :
    HasDerivAt (Function.invFun f) d⁻¹ (f t) := by
  have left := Function.leftInverse_invFun mono.injective
  have r : ∀ᶠ y in 𝓝 (f t), f (Function.invFun f y) = y := by
    obtain ⟨a, ha⟩ := exists_lt t
    obtain ⟨b, hb⟩ := exists_gt t
    filter_upwards [Icc_mem_nhds (mono ha) (mono hb)] with y hy
    obtain ⟨_, _, rfl⟩ := intermediate_value_Icc (ha.trans hb).le hc.continuousOn hy
    rw [left _]
  refine HasDerivAt.of_local_left_inverse ?_ (by rwa [left t]) ne r
  unfold ContinuousAt
  rw [left t, tendsto_order]
  constructor
  · intro a ha
    filter_upwards [lt_mem_nhds (mono ha), r] with y hy he
    exact mono.lt_iff_lt.mp (by rwa [he])
  · intro b hb
    filter_upwards [gt_mem_nhds (mono hb), r] with y hy he
    exact mono.lt_iff_lt.mp (by rwa [he])

lemma reclock {d : ℝ → ℝ} {a b} (le : a ≤ b) (pos : ∀ t ∈ Icc a b, 0 < d t)
    (cont : ContinuousOn d (Icc a b)) :
    ∃ f g : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ Function.LeftInverse g f ∧
      ∀ t ∈ Icc a b, HasDerivAt g (d t) (f t) := by
  let e (t) := (d (projIcc a b le t))⁻¹
  let f t := ∫ s in a..t, e s
  have pe t := pos _ (projIcc a b le t).property
  have ce : Continuous e :=
    (cont.domRestrict.comp continuous_projIcc).inv₀ (fun t => (pe t).ne')
  have hd t : HasDerivAt f (e t) t :=
    intervalIntegral.integral_hasDerivAt_right (ce.intervalIntegrable ..)
      (ce.stronglyMeasurableAtFilter ..) ce.continuousAt
  have mono : StrictMono f :=
    strictMono_of_deriv_pos fun t => by rw [(hd t).deriv]; exact inv_pos.mpr (pe t)
  have c : Continuous f := continuous_iff_continuousAt.mpr fun _ => (hd _).continuousAt
  refine ⟨_, _, c, mono, Function.leftInverse_invFun mono.injective, fun t ht => ?_⟩
  simpa only [e, projIcc_of_mem _ ht, inv_inv] using
    invert_clock c mono (hd t) (inv_pos.mpr (pe t)).ne'

section Algebra
open SmoothBranching.Extensions

variable {A : Principal} {g : Met} {x : V 4} {p : V 3} {r σ : ℝ}

def factor (A : Principal) (g : Met) (x : V 4) := A x 0 0 / (g x)⁻¹ 0 0

def speed (A : Principal) (g : Met) (x : V 4) (p : V 3) :=
  -(2 * aff (g x) p) * factor A g x

lemma near (h : Same A g x) : ∀ᶠ y in 𝓝 x, Same A g y := by
  filter_upwards [h.cd.eventually (by simp), h.pos.eventually_nhds] with y hy hy'
  exact ⟨hy, hy'⟩

variable (h : Same A g x) (hg : Regular g x)
include hg

lemma cd_inv : ContDiffAt ℝ 2 (fun y => (g y)⁻¹) x :=
  hg.cd.matrix_inv hg.sliced.det_ne

include h

lemma cd_factor : ContDiffAt ℝ 2 (factor A g) x :=
  (contDiffAt_matrix.mp h.cd _ _).div (contDiffAt_matrix.mp (cd_inv hg) _ _) hg.sliced.inv_neg.ne

lemma factor_spec : 0 < factor A g x ∧ A x = factor A g x • (g x)⁻¹ := by
  obtain ⟨c, hc, he⟩ := h.pos.self_of_nhds
  have : factor A g x = c := (div_eq_iff hg.sliced.inv_neg.ne).mpr (by rw [he]; rfl)
  rw [this]
  exact ⟨hc, he⟩

lemma good : Good A x := by
  refine ⟨h.cd, ?_⟩
  filter_upwards [h.pos, hg.sliced_near] with y ha hb
  obtain ⟨c, _, he⟩ := ha
  rw [he]
  exact hb.isSymm.inv.smul _

variable (hp : p ≠ 0)
include hp

lemma speed_pos : 0 < speed A g x p :=
  mul_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num)
    (aff_neg hg.sliced hp))) (factor_spec h hg).1

lemma speed_cont : ContinuousAt (speed A g).uncurry (x, p) :=
  (continuousAt_const.mul ((cd_aff (n := 0) hg.sliced hp).continuousAt.comp
    (f := fun z : V 4 × V 3 => (g z.1, z.2)) (x := (x, p))
    ((hg.cd.continuousAt.comp (x := (x, p)) (f := Prod.fst) continuousAt_fst).prodMk continuousAt_snd))).neg.mul
    ((cd_factor h hg).continuousAt.comp (x := (x,p)) (f := Prod.fst) continuousAt_fst)

lemma speed_x :
    (2 * σ) • (A x *ᵥ (r • wav (g x) p)) =
      (-(r * σ) * speed A g x p) • tang (g x) p := by
  rw [(factor_spec h hg).2, Matrix.smul_mulVec, Matrix.mulVec_smul,
    raise_wav hg.sliced hp, smul_smul, smul_smul, smul_smul, speed]
  refine congrArg (· • tang _ _) ?_
  ring

lemma speed_p :
    (-σ) • SmoothBranching.grad (fun y => bil (A y) (r • wav (g x) p) (r • wav (g x) p)) x =
      (-(r * σ) * speed A g x p) • r • pushCov g x p := by
  let f y := bil (g y)⁻¹ (wav (g x) p) (wav (g x) p)
  let b y := factor A g y * r * r
  have eq : (fun y => bil (A y) (r • wav (g x) p) (r • wav (g x) p)) =ᶠ[𝓝 x] b * f := by
    filter_upwards [near h, hg.eventually] with y ha hb
    rw [(factor_spec ha hb).2, smul_bil, bil_smul_left, bil_smul_right,
      ← mul_assoc, ← mul_assoc]
    rfl
  have hb : DifferentiableAt ℝ b x :=
    (((cd_factor h hg).differentiableAt (by decide)).mul_const _).mul_const _
  have hf : DifferentiableAt ℝ f x :=
    ((cd_inv hg).bil contDiffAt_const contDiffAt_const).differentiableAt (by decide)
  have zero : f x = 0 := (wav_spec hg.sliced hp).null
  have mul : SmoothBranching.grad (b * f) x = b x • SmoothBranching.grad f x := by
    funext i
    rw [SmoothBranching.grad, pd_mul hb hf, zero, mul_zero, zero_add]
    rfl
  have hi : SmoothBranching.grad f x = -(2 * aff (g x) p) • pushCov g x p := by
    rw [neg_smul, pushCov_grad hg hp, neg_neg]
  rw [grad_congr eq, mul, hi, smul_smul, smul_smul, smul_smul, speed]
  refine congrArg (· • pushCov _ _ _) ?_
  unfold b
  ring

end Algebra

def X (g : Met) (s : ℝ) (e : Phase) (t : ℝ) := tx t (ray g s e t).1

@[simp] lemma X_time (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : X g s e t 0 = t := rfl

def P (g : Met) (s : ℝ) (e : Phase) (r t : ℝ) := r • cov g t (ray g s e t)

variable {A : Principal} {g : Met} {s t : ℝ} {e : Phase} {r σ a b : ℝ}

structure Clock (A : Principal) (g : Met) (s : ℝ) (e : Phase) (r σ a b : ℝ)
    (f k : ℝ → ℝ) : Prop where
  cont : Continuous f
  left : Function.LeftInverse k f
  mono : r * σ < 0 → StrictMono f
  anti : 0 < r * σ → StrictAnti f
  traj : Trajectory A σ (X g s e ∘ k) (P g s e r ∘ k) (uIcc (f a) (f b))

lemma clock (hl : ∀ u ∈ uIcc a b, Lives g s e u)
    (hA : ∀ u ∈ uIcc a b, Same A g (X g s e u)) (hr : r * σ ≠ 0) :
    ∃ f k, Clock A g s e r σ a b f k := by
  let z u := (X g s e u, (ray g s e u).2)
  let d := (speed A g).uncurry ∘ z
  have pos u (hu : u ∈ uIcc a b) : 0 < d u :=
    speed_pos (hA u hu) (hl u hu).finish.1 (hl u hu).finish.2
  have cd : ContinuousOn d (uIcc a b) := by
    intro u hu
    have l := hl u hu
    have cz : ContinuousAt z u :=
      l.base_deriv.continuousAt.prodMk l.deriv.continuousAt.snd
    exact ((speed_cont (hA u hu) l.finish.1 l.finish.2).comp (f := z) cz).continuousWithinAt
  obtain ⟨F, K, hc, hm, left, der⟩ :=
    reclock (min_le_max (a := a) (b := b)) pos cd
  let v := -(r * σ)
  let f u := F u / v
  let k := K ∘ (· * v)
  have cf : Continuous f := hc.div_const _
  have inv u : f u * v = F u := div_mul_cancel₀ _ (neg_ne_zero.mpr hr)
  have lk : Function.LeftInverse k f := fun u => by simp only [k, Function.comp_apply, inv, left _]
  refine ⟨f, k, cf, lk, fun h _ _ h' => div_lt_div_of_pos_right (hm h') (neg_pos.mpr h), ?_, ?_⟩
  · intro h x y h'
    simp only [f, v, div_neg]
    exact neg_lt_neg (div_lt_div_of_pos_right (hm h') h)
  intro w hw
  obtain ⟨u, hu, rfl⟩ := intermediate_value_uIcc cf.continuousOn hw
  have dk : HasDerivAt k (v * d u) (f u) := by
    have dg : HasDerivAt (· * v) v (f u) := by simpa using (hasDerivAt_id' (f u)).mul_const v
    exact HasDerivAt.scomp _ (by rw [inv]; exact der u hu) dg
  simp only [Function.comp_apply, lk u]
  have l := hl u hu
  have ha := hA u hu
  constructor
  · exact (HasDerivAt.scomp _ (by rw [lk u]; exact l.base_deriv) dk).congr_deriv
      (speed_x ha l.finish.1 l.finish.2).symm
  · exact (HasDerivAt.scomp _ (by rw [lk u]; exact l.deriv_cov.const_smul r) dk).congr_deriv
      (speed_p ha l.finish.1 l.finish.2).symm

variable {f k : ℝ → ℝ}

lemma Clock.towards (c : Clock A g s e r σ a b f k) (h : (t - s) * r * σ < 0) :
    f s < f t := by
  rw [mul_assoc, mul_neg_iff, sub_neg, sub_pos] at h
  rcases h with h|h
  · exact c.mono h.2 h.1
  · exact c.anti h.2 h.1

lemma Clock.maps (c : Clock A g s e r σ a b f k) :
    MapsTo k (uIcc (f a) (f b)) (uIcc a b) := by
  intro w hw
  obtain ⟨u, hu, rfl⟩ := intermediate_value_uIcc c.cont.continuousOn hw
  rwa [c.left u]

lemma lies (u) : Lies g s e r (X g s e u) (P g s e r u) := ⟨rfl, rfl⟩

lemma slide {x p : ℝ → V 4} {I : Set ℝ} (h : Trajectory A σ x p I)
    {d H : ℝ} (hm : MapsTo (· + d) (Icc 0 H) I) :
    Trajectory A σ (x ∘ (· + d)) (p ∘ (· + d)) (Icc 0 H) :=
  fun _ hu => ⟨(h _ (hm hu)).1.comp_add_const, (h _ (hm hu)).2.comp_add_const⟩

lemma enter (hl : Lives g s e t) (hA : Same A g (X g s e t))
    (hr : (t - s) * r * σ < 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x p : ℝ → V 4,
      Trajectory A σ x p (Icc 0 h) →
      x h = X g s e t → p h = P g s e r t →
      x 0 0 ∈ uIoo s t ∧ Lies g s e r (x 0) (p 0) := by
  have hne : r * σ ≠ 0 := right_ne_zero_of_mul (show (t - s) * (r * σ) < 0 by rwa [← mul_assoc]).ne
  obtain ⟨a, b, hat, htb, loc⟩ : ∃ a b, a < t ∧ t < b ∧
      ∀ u ∈ uIcc a b, Lives g s e u ∧ Same A g (X g s e u) := by
    have l : ∀ᶠ u in 𝓝 t, Lives g s e u :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
        hl.eventually
    obtain ⟨δ, hδ, hd⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
      (l.and (hl.base_deriv.continuousAt.eventually (near hA)))
    rw [Real.closedBall_eq_Icc, ← uIcc_of_le (by linarith)] at hd
    exact ⟨_, _, by linarith, by linarith, hd⟩
  obtain ⟨f, k, c⟩ := clock (fun u hu => (loc u hu).1) (fun u hu => (loc u hu).2) hne
  have hft : f t ∈ uIoo (f a) (f b) := by
    rcases hne.lt_or_gt with h|h
    · rw [uIoo_of_lt (c.mono h (hat.trans htb))]
      exact ⟨c.mono h hat, c.mono h htb⟩
    · rw [uIoo_comm, uIoo_of_lt (c.anti h (hat.trans htb))]
      exact ⟨c.anti h htb, c.anti h hat⟩
  have hst := c.towards hr
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hst), Ioo_mem_nhdsGT (sub_pos.mpr hft.1)] with h hh hh'
  intro x p tr hx hp
  let d := f t - h
  have d₀ : min (f a) (f b) < d := lt_sub_comm.mp hh'.2
  have hm : MapsTo (· + d) (Icc 0 h) (uIcc (f a) (f b)) := by
    intro u hu
    constructor
    · exact d₀.le.trans (le_add_of_nonneg_left hu.1)
    · exact (show u + d ≤ f t by unfold d; linarith [hu.2]).trans hft.2.le
  have eq := (slide c.traj hm).unique tr isPreconnected_Icc
    (fun _ hu => good (loc _ (c.maps (hm hu))).2 (loc _ (c.maps (hm hu))).1.finish.1)
    (right_mem_Icc.mpr hh.1.le) (by
      simp only [Function.comp_apply, show h + d = f t by unfold d; ring, c.left t, hx, hp])
    0 (left_mem_Icc.mpr hh.1.le)
  simp only [Function.comp_apply, zero_add, Prod.mk.injEq] at eq
  rw [← eq.1, ← eq.2, X_time]
  refine ⟨?_, lies _⟩
  have hd : d ∈ Ioo (f s) (f t) := ⟨lt_sub_comm.mp hh.2, sub_lt_self _ hh.1⟩
  obtain ⟨u, _, hu⟩ := intermediate_value_uIcc c.cont.continuousOn
    (show d ∈ uIcc (f s) (f t) by rw [uIcc_of_le hst.le]; exact Ioo_subset_Icc_self hd)
  rw [← hu, c.left u]
  rw [← hu] at hd
  rcases hne.lt_or_gt with h|h
  · rw [uIoo_of_lt ((c.mono h).lt_iff_lt.mp hst)]
    exact ⟨(c.mono h).lt_iff_lt.mp hd.1, (c.mono h).lt_iff_lt.mp hd.2⟩
  · rw [uIoo_comm, uIoo_of_lt ((c.anti h).lt_iff_gt.mp hst)]
    exact ⟨(c.anti h).lt_iff_gt.mp hd.2, (c.anti h).lt_iff_gt.mp hd.1⟩

lemma relay {Q : ℝ → Prop} {C : Set ℝ} (hab : a ≤ b) (ha : a ∈ C) (hb : b ∈ C)
    (hd : Icc a b ⊆ closure C) (hend : Q b)
    (step : ∀ u ∈ Icc a b, ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, u - δ < x → x < y → y < u + δ →
      x ∈ C → y ∈ C → Q y → Q x) : Q a := by
  by_contra h
  let S := {x | x ∈ Icc a b ∧ x ∈ C ∧ ¬ Q x}
  have ne : S.Nonempty := ⟨a, left_mem_Icc.mpr hab, ha, h⟩
  have bd : BddAbove S := ⟨b, fun _ hx => hx.1.2⟩
  let u := sSup S
  have hu : u ∈ closure S := csSup_mem_closure ne bd
  have hi : u ∈ Icc a b := closure_minimal (fun _ hx => hx.1) isClosed_Icc hu
  obtain ⟨δ, hδ, st⟩ := step u hi
  obtain ⟨y, hy, hc, h₁, h₂, hQ⟩ :
      ∃ y ∈ Icc a b, y ∈ C ∧ u ≤ y ∧ y < u + δ ∧ Q y := by
    rcases hi.2.eq_or_lt with he|hlt
    · rw [he]; exact ⟨b, right_mem_Icc.mpr hab, hb, le_rfl, by linarith, hend⟩
    obtain ⟨v, hv, hv'⟩ := exists_between (lt_min hlt (show u < u + δ by linarith))
    obtain ⟨y, hy, hc⟩ := mem_closure_iff_nhds.mp
      (hd (show v ∈ _ from ⟨hi.1.trans hv.le, hv'.le.trans (min_le_left ..)⟩))
      _ (Ioo_mem_nhds hv hv')
    have hb' := lt_min_iff.mp hy.2
    have hy' : y ∈ Icc a b := ⟨hi.1.trans hy.1.le, hb'.1.le⟩
    refine ⟨y, hy', hc, hy.1.le, hb'.2, ?_⟩
    by_contra hn
    exact hy.1.not_ge (le_csSup bd ⟨hy', hc, hn⟩)
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.mp hu _ (lt_mem_nhds (sub_lt_self _ hδ))
  apply hx'.2.2
  rcases ((le_csSup bd hx').trans h₁).eq_or_lt with rfl|hlt
  · exact hQ
  exact st x hx'.1 y hy hx hlt h₂ hx'.2.1 hc hQ

lemma propagate (hl : Lives g s e t) (hr : r ≠ 0)
    (hA : ∀ u ∈ uIcc s t, Same A g (X g s e u))
    {M : V 4 → V 4 → Prop} (hend : M (X g s e t) (P g s e r t))
    {Clean : V 4 → Prop}
    (hcs : Clean (tx s e.1)) (hct : Clean (X g s e t))
    (hd : uIcc s t ⊆ closure {u | Clean (X g s e u)})
    (hstep : ∀ u ∈ uIcc s t, ∃ δ : ℝ, 0 < δ ∧ ∀ R : Passage,
      Step A g s e t r (X g s e u) (P g s e r u) δ R →
      Clean (R.x 0) → Clean (R.x R.H) →
      M (R.x R.H) (R.p R.H) → M (R.x 0) (R.p 0)) :
    M (tx s e.1) (r • cov g s e) := by
  suffices hs : M (X g s e s) (P g s e r s) by simpa [X, P] using hs
  have hcs' : Clean (X g s e s) := by simpa [X]
  by_cases h : t = s
  · exact h ▸ hend
  obtain ⟨σ, hs, hσ⟩ : ∃ σ, (σ = 1 ∨ σ = -1) ∧ (t - s) * r * σ < 0 := by
    rcases (mul_ne_zero (sub_ne_zero.mpr h) hr).lt_or_gt with h|h
    · exact ⟨1, .inl rfl, by rw [mul_one]; exact h⟩
    · exact ⟨-1, .inr rfl, by rw [mul_neg_one]; exact neg_lt_zero.mpr h⟩
  obtain ⟨f, k, c⟩ := clock (σ := σ) (fun _ hu => hl.sub hu) hA
    (mul_ne_zero hr (by rcases hs with rfl|rfl <;> simp))
  have hst := (c.towards hσ).le
  let x := X g s e ∘ k
  let p := P g s e r ∘ k
  let C := {u | Clean (x u)}
  have hc : MapsTo f {u | Clean (X g s e u)} C := by
    intro u hu
    simpa only [C, x, mem_ofPred, Function.comp_apply, c.left u]
  suffices M (x (f s)) (p (f s)) by simpa only [x, p, Function.comp_apply, c.left s]
  refine relay (Q := fun u => M (x u) (p u)) hst (hc hcs') (hc hct) ?_ ?_ ?_
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := intermediate_value_uIcc c.cont.continuousOn
      (show u ∈ uIcc (f s) (f t) by rwa [uIcc_of_le hst])
    exact hc.closure c.cont (hd hv)
  · simpa only [x, p, Function.comp_apply, c.left t]
  intro u hu
  rw [← uIcc_of_le hst] at hu
  obtain ⟨δ, hδ, step⟩ := hstep _ (c.maps hu)
  obtain ⟨ε, hε, close⟩ := Metric.nhds_basis_ball.eventually_iff.mp
    (show ∀ᶠ v in 𝓝 u, dist (x v) (x u) < δ ∧ dist (p v) (p u) < δ from
      ((c.traj _ hu).1.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)).and
        ((c.traj _ hu).2.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)))
  refine ⟨min ε (δ/2), lt_min hε (half_pos hδ), ?_⟩
  intro a ha b hb h₁ hab h₂
  let R : Passage := ⟨b - a, σ, x ∘ (· + a), p ∘ (· + a)⟩
  have seg : MapsTo (· + a) (Icc 0 R.H) (Icc a b) := fun v hv =>
    ⟨le_add_of_nonneg_left hv.1, add_le_of_le_sub_right hv.2⟩
  have seg' : MapsTo (· + a) (Icc 0 R.H) (uIcc (f s) (f t)) :=
    seg.mono_right (by rw [uIcc_of_le hst]; exact Icc_subset_Icc ha.1 hb.2)
  have tr := slide c.traj seg'
  have hR : Step A g s e t r (x u) (p u) δ R := by
    have lo := min_le_left ε (δ/2)
    refine ⟨⟨sub_pos.mpr hab, hs, fun v hv => (tr v hv).1.continuousAt⟩,
      tr, show b - a ≤ δ by linarith [min_le_right ε (δ/2)], ?_,
      fun _ hv => ⟨c.maps (seg' hv), lies _⟩, hσ⟩
    intro v hv
    apply close
    rw [Real.ball_eq_Ioo]
    exact Icc_subset_Ioo (by linarith) (by linarith) (seg hv)
  simpa only [R, C, mem_ofPred, Function.comp_apply, zero_add, sub_add_cancel] using step R hR

end Walk

theorem walkAPI : AlongAPI where
  propagate hl hr hA _ hend step :=
    Walk.propagate hl hr hA hend (Clean := fun _ => True) trivial trivial
      (fun _ _ => subset_closure trivial) (fun u hu => by
        obtain ⟨δ, hδ, hs⟩ := step u hu
        exact ⟨δ, hδ, fun R hR _ _ => hs R hR⟩)
  propagateDense hl hr hA _ hend _ hcs hct hd step := Walk.propagate hl hr hA hend hcs hct hd step
  enter hl hA hr := Walk.enter hl hA hr

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Port.HJ.walkAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ
