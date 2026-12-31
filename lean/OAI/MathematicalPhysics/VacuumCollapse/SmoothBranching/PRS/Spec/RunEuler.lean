module

public import Mathlib.Topology.MetricSpace.Contracting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Tempo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Volterra
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Euler ODE tools at a similarity horizon

* `Damping`: uniform backward estimates and continuous scalar Euler solver.
* `Mixed`: local Banach-valued mixed IVP for coupled regular/singular system,
  with estimates.
* `Cross`: through regularity for the scalar Euler equation, with joint
  parameter dependence.
* `Boot`, `Mixed.Sol.cross`: corresponding regularity bootstrap for the
  coupled system.

## Scalar backwards estimates

Auxiliary for both high frequencies and the strong horizon solver (PRS I.C,
SB Rb). Banach norm control on an interval, also for Euler equations of the form

`x y' = α y + f`,

with `Re α` bounded from below. Estimates uniform regardless of `Im α`.
For constant `α`, positive real part, this yields a bounded solution operator
from continuous forcing and outer boundary value to continuous solution.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false

public section

noncomputable section
open SmoothBranching.Extensions

open scoped FastInstances FastInstances.Normed Tempo
open scoped Topology
open _root_.Filter Set

section
namespace Damping

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    {y : ℝ → E}

private theorem d_max {x : ℝ} (hx : x ∈ Ico a b)
    {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivWithinAt f d (Icc a b) x)
    (h : ∀ t ∈ Icc a b, f t ≤ f x) : d ≤ 0 := by
  have hs : Icc a b \ {x} ∈ 𝓝[>] x := by
    filter_upwards [Ioc_mem_nhdsGT hx.2] with t ht
    exact ⟨⟨hx.1.trans ht.1.le,ht.2⟩,ne_of_gt ht.1⟩
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left
    (nhdsWithin_le_of_mem hs))
  filter_upwards [hs,self_mem_nhdsWithin] with t ht (hx' : x < t)
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h t ht.1)) (sub_nonneg.mpr hx'.le)

/-- Backward barrier comparison, using a dual norming functional
to differentiate at a maximum. The positive scalar `r` is usually `x`
or `1`. -/
theorem compare {B : ℝ → ℝ} (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) (hb : ContinuousOn B (Icc a b)) (hend : ‖y b‖ ≤ B b)
    (hd : ∀ x ∈ Ico a b, B x < ‖y x‖ → ∃ (d : E) (d' r : ℝ) (z : ℂ), 0 < r ∧
      HasDerivWithinAt y d (Icc a b) x ∧ HasDerivWithinAt B d' (Icc a b) x ∧
      r * d' + ‖z • y x - r • d‖ < z.re * ‖y x‖) :
    ‖y a‖ ≤ B a := by
  by_contra! h
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab) (hy.norm.sub hb)
  have pos := sub_pos.mp ((sub_pos.mpr h).trans_le (hmax (left_mem_Icc.mpr hab)))
  have hx' : x ∈ Ico a b := ⟨hx.1,hx.2.lt_of_ne (by rintro rfl; exact hend.not_gt pos)⟩
  obtain ⟨d,d',r,z,hr,dy,db,hd⟩ := hd x hx' pos
  obtain ⟨φ,hφ,hxφ⟩ := exists_dual_vector'' ℂ (y x)
  have gx : φ (y x) = (‖y x‖:ℂ) := hxφ
  let L := Complex.reCLM.comp (φ.restrictScalars ℝ)
  have hL (v) : L v ≤ ‖v‖ :=
    (Complex.re_le_norm (φ v)).trans ((φ.le_opNorm v).trans (mul_le_of_le_one_left
      (norm_nonneg _) hφ))
  have hxL : L (y x) = ‖y x‖ := by
    change (φ _).re = _
    rw [gx,Complex.ofReal_re]
  have hzL : L (z • y x) = z.re * ‖y x‖ := by
    change (φ _).re = _
    rw [map_smul,gx,smul_eq_mul,Complex.mul_re]
    simp
  have dL := L.hasFDerivAt.comp_hasDerivWithinAt x dy
  have k : L d ≤ d' := sub_nonpos.mp (d_max hx' (dL.sub db) (fun t ht => by
    change L (y t) - B t ≤ L (y x) - B x
    rw [hxL]
    exact (sub_le_sub_right (hL _) _).trans (hmax ht)))
  have u := hL (z • y x - r • d)
  rw [map_sub,hzL,map_smul,smul_eq_mul] at u
  linarith only [u,hd,mul_le_mul_of_nonneg_left k hr.le]

theorem euler (ha : 0 < a) (hab : a ≤ b) {m D : ℝ} (hm : 0 < m) (hD : 0 ≤ D)
    (hy : ContinuousOn y (Icc a b))
    (h : ∀ x ∈ Ico a b, ∃ (z : ℂ) (d : E), HasDerivWithinAt y d (Icc a b) x ∧
      ‖x • d - z • y x‖ ≤ (z.re - m) * ‖y x‖ + D) :
    ‖y a‖ ≤ D/m + (‖y b‖ / b^m) * a^m := by
  have hb := ha.trans_le hab
  let K := ‖y b‖ / b^m
  let B (x : ℝ) := D/m + K * x^m
  have db (x) (hx : x ∈ Icc a b) :
      HasDerivWithinAt B (K * (m * x^(m-1))) (Icc a b) x :=
    (((Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hx.1).ne')).const_mul K).const_add
      (D/m)).hasDerivWithinAt
  apply compare (B:=B) hab hy (fun x hx => (db x hx).continuousWithinAt)
  · dsimp [B,K]
    rw [div_mul_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  · intro x hx hlt
    obtain ⟨z,d,dy,g⟩ := h x hx
    have hx0 := ha.trans_le hx.1
    refine ⟨_,_,x,z,hx0,dy,db x (Ico_subset_Icc_self hx),?_⟩
    have eqn : x * (K * (m * x^(m-1))) = m * B x - D := by
      rw [Real.rpow_sub_one hx0.ne']
      dsimp [B]
      field_simp
      ring
    rw [eqn,norm_sub_rev]
    linarith only [g,mul_lt_mul_of_pos_left hlt hm]

theorem ordinary (hab : a ≤ b) {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hy : ContinuousOn y (Icc a b))
    (h : ∀ x ∈ Ico a b, ∃ (z : ℂ) (d : E), HasDerivWithinAt y d (Icc a b) x ∧
      ‖d - z • y x‖ ≤ (z.re + K) * ‖y x‖ + D) :
    ‖y a‖ ≤ Real.exp ((K+1)*(b-a)) * max ‖y b‖ D := by
  let w (x : ℝ) := Real.exp ((K+1)*(x-b))
  have hw (x) : 0 < w x := Real.exp_pos _
  have dw (x) : HasDerivAt w (w x * (K+1)) x := by
    simpa [w] using (((hasDerivAt_id' x).sub_const b).const_mul (K+1)).exp
  let f (x : ℝ) := w x • y x
  have nf (x) : ‖f x‖ = w x * ‖y x‖ := norm_smul_of_nonneg (hw x).le _
  suffices ‖f a‖ ≤ max ‖y b‖ D by
    rw [nf] at this
    rw [show (K+1)*(b-a) = -((K+1)*(a-b)) by ring, Real.exp_neg]
    exact (le_inv_mul_iff₀ (hw a)).mpr this
  apply compare (y := f) (B := fun _ => max ‖y b‖ D) hab
    ((show Continuous w from by unfold w; fun_prop).continuousOn.smul hy) continuousOn_const
  · simp [nf,w]
  intro x hx hf
  obtain ⟨z,d,dy,g⟩ := h x hx
  refine ⟨_,_,1,z + ↑(K+1),one_pos,
    (dw x).hasDerivWithinAt.smul dy,hasDerivWithinAt_const _ _ _,?_⟩
  rw [mul_zero,zero_add,one_smul,norm_sub_rev,nf]
  dsimp [f]
  rw [add_smul,smul_comm z, show ∀ (r:ℝ) (v:E), (r:ℂ) • v = r • v from
      IsScalarTower.algebraMap_smul ℂ, smul_comm (K+1), mul_smul,
      add_sub_add_right_eq_sub, ← smul_sub, norm_smul_of_nonneg (hw x).le]
  have hw1 : w x ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx.2.le))
  rw [nf] at hf
  have hd := (mul_le_of_le_one_left hD hw1).trans_lt ((le_max_right _ _).trans_lt hf)
  apply (mul_le_mul_of_nonneg_left g (hw x).le).trans_lt
  linarith only [hd]

/-! ## Continuous Euler solutions -/

variable {c : ℝ} {α : ℂ} {f : ℝ → E}

/-- Euler equation on a set, including the stationary constraint at
the center (if present). -/
@[expose] def Euler (s : Set ℝ) (c : ℝ) (α : ℂ) (y f : ℝ → E) : Prop :=
  ∀ x ∈ s, ∃ d, (x ≠ c → HasDerivWithinAt y d s x) ∧
    (x-c) • d = α • y x + f x

namespace Euler

variable {s t : Set ℝ}

theorem center (h : Euler s c α y f) (hc : c ∈ s) :
    α • y c + f c = 0 := by
  obtain ⟨_,_,hd⟩ := h c hc
  rw [← hd, sub_self, zero_smul]

theorem sub {w g : ℝ → E} (h : Euler s c α y f) (k : Euler s c α w g) :
    Euler s c α (y - w) (f - g) := by
  intro x hx
  obtain ⟨_,hd,hd'⟩ := h x hx
  obtain ⟨_,kd,kd'⟩ := k x hx
  refine ⟨_,fun h => (hd h).sub (kd h),?_⟩
  rw [smul_sub, hd', kd', Pi.sub_apply, Pi.sub_apply, smul_sub, add_sub_add_comm]

theorem const (e : E) :
    Euler s c α (fun _ => e) (fun _ => -(α • e)) :=
  fun _ _ => ⟨_,fun _ => hasDerivWithinAt_const _ _ _, by simp⟩

theorem mono (h : Euler s c α y f) (ht : t ⊆ s) :
    Euler t c α y f := by
  intro x hx
  obtain ⟨_,hd,he⟩ := h x (ht hx)
  exact ⟨_,fun h => (hd h).mono ht,he⟩

theorem congr {w g : ℝ → E} (h : Euler s c α y f) (hy : EqOn y w s) (hf : EqOn f g s) :
    Euler s c α w g := by
  intro x hx
  obtain ⟨_,hd,he⟩ := h x hx
  refine ⟨_,fun h => (hd h).congr_of_mem (fun _ hu => (hy hu).symm) hx,?_⟩
  rw [← hy hx, ← hf hx, he]

theorem affine (h : Euler s c α y f) (k : ℝ)
    (ht : MapsTo (fun x => c + k*x) t s) (hk : k ≠ 0) :
    Euler t 0 α (fun x => y (c + k*x)) (fun x => f (c + k*x)) := by
  intro x hx
  obtain ⟨d,hd,he⟩ := h _ (ht hx)
  refine ⟨k • d, fun hx => ?_,?_⟩
  · apply (hd (by simpa using mul_ne_zero hk hx)).scomp x _ ht
    simpa using (((hasDerivWithinAt_id x t).const_mul k).const_add c)
  · rw [sub_zero,← he,add_sub_cancel_left, ← mul_smul, mul_comm x]

theorem continuousWithinAt_ne (h : Euler s c α y f) {x} (hx : x ∈ s) (hne : x ≠ c) :
    ContinuousWithinAt y s x :=
  let ⟨_,hd,_⟩ := h x hx
  (hd hne).continuousWithinAt

private theorem bound_right (h : Euler (Icc 0 b) 0 α y f) (hp : 0 < α.re)
    {D : ℝ} (hd : ∀ x ∈ Icc 0 b, ‖f x‖ ≤ D) (ha : a ∈ Icc 0 b) :
    ‖y a‖ ≤ D / α.re + (‖y b‖ / b^α.re) * a^α.re := by
  rcases ha.1.eq_or_lt with he|ha'
  · subst a
    rw [Real.zero_rpow hp.ne', mul_zero, add_zero, le_div_iff₀ hp, mul_comm]
    calc
      _ ≤ ‖α‖ * ‖y 0‖ := by gcongr; exact Complex.re_le_norm _
      _ ≤ D := by
        rw [← norm_smul, eq_neg_of_add_eq_zero_left (h.center ha), norm_neg]
        exact hd 0 ha
  have sub := Icc_subset_Icc ha.1 (show b ≤ b from le_rfl)
  apply euler ha' ha.2 hp ((norm_nonneg _).trans (hd a ha))
  · exact fun x hx => (h.continuousWithinAt_ne (sub hx) (ha'.trans_le hx.1).ne').mono sub
  intro x hx
  have hx' := sub (Ico_subset_Icc_self hx)
  obtain ⟨d,dy,g⟩ := h x hx'
  refine ⟨α,d,(dy (ha'.trans_le hx.1).ne').mono sub,?_⟩
  rw [sub_zero] at g
  rw [g,add_sub_cancel_left,sub_self,zero_mul,zero_add]
  exact hd x hx'

private theorem cont_right (h : Euler (Icc 0 b) 0 α y f) (hp : 0 < α.re) (hb : 0 < b)
    (hf : ContinuousWithinAt f (Icc 0 b) 0) :
    ContinuousWithinAt y (Icc 0 b) 0 := by
  rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hb, Metric.tendsto_nhds] at hf ⊢
  intro ε hε
  obtain ⟨u,hu,hm⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (inter_mem (Icc_mem_nhdsGE hb) (hf (ε/2*α.re) (by positivity)))
  have low := h.sub (const (y 0))
  rw [← eq_neg_of_add_eq_zero_right (h.center (left_mem_Icc.mpr hb.le))] at low
  have hu' := low.mono (t:=Icc 0 u) (fun _ hx => (hm hx).1)
  let K := ‖y u - y 0‖ / u^α.re
  have tend : Tendsto (fun x : ℝ => K * x ^ α.re) (𝓝[≥] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      (show ContinuousAt (fun x : ℝ => K * x ^ α.re) 0 from continuousAt_const.mul
        (continuousAt_id.rpow_const (Or.inr hp.le))).continuousWithinAt (s:=Ici 0) |>.tendsto
  filter_upwards [Icc_mem_nhdsGE hu,tend.eventually (gt_mem_nhds (half_pos hε))] with x hx hx'
  rw [dist_eq_norm]
  apply (hu'.bound_right hp (D:=ε/2*α.re) (fun _ hx => by
    rw [Pi.sub_apply, ← dist_eq_norm]; exact le_of_lt (hm hx).2) hx).trans_lt
  rw [mul_div_cancel_right₀ _ hp.ne']
  exact (add_lt_add_right hx' _).trans_eq (add_halves ε)

private theorem seg : (fun x => c+(b-c)*x) '' Icc 0 1 = uIcc c b := by
  rw [← segment_eq_uIcc,segment_eq_image']
  simp only [smul_eq_mul,mul_comm (b-c)]

private theorem maps : MapsTo (fun x => c+(b-c)*x) (Icc 0 1) (uIcc c b) :=
  mapsTo_iff_image_subset.mpr seg.subset

theorem continuousOn (h : Euler (uIcc c b) c α y f) (hp : 0 < α.re) (hb : b ≠ c)
    (hf : ContinuousWithinAt f (uIcc c b) c) :
    ContinuousOn y (uIcc c b) := by
  intro x hx
  by_cases he : x = c
  · subst x
    have hn := sub_ne_zero.mpr hb
    have ht := (h.affine _ maps hn).cont_right hp zero_lt_one
      (hf.comp_of_eq (by fun_prop) maps (by simp))
    let g (x) := (x-c)/(b-c)
    have hg : MapsTo g (uIcc c b) (Icc 0 1) := by
      rw [← seg]
      rintro _ ⟨u,hu,rfl⟩
      simpa [g,mul_div_cancel_left₀ _ hn] using hu
    simpa [Function.comp_def,g,mul_div_cancel₀ _ hn] using ht.comp_of_eq
      (by unfold g; fun_prop) hg (by simp [g])
  exact h.continuousWithinAt_ne hx he

theorem norm_le (h : Euler (uIcc c b) c α y f) (hp : 0 < α.re) (hb : b ≠ c)
    {D : ℝ} (hd : ∀ x ∈ uIcc c b, ‖f x‖ ≤ D) {x} (hx : x ∈ uIcc c b) :
    ‖y x‖ ≤ D / α.re + ‖y b‖ := by
  rw [← seg] at hx
  obtain ⟨u,hu,rfl⟩ := hx
  apply ((h.affine _ maps (sub_ne_zero.mpr hb)).bound_right hp
    (fun _ hv => hd _ (maps hv)) hu).trans
  rw [Real.one_rpow,div_one,mul_one, add_sub_cancel]
  exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _)
    (Real.rpow_le_one hu.1 hu.2 hp.le))

end Euler

/-- Punctured segment from `c` to `b`. -/
abbrev arm (c b : ℝ) := uIcc c b \ {c}

theorem arm_mem {x} (hx : x ∈ arm c b) : arm c b ∈ 𝓝[uIcc c b] x :=
  inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hx.2))

theorem arm_end (hb : b ≠ c) : b ∈ arm c b := ⟨right_mem_uIcc,hb⟩

theorem arm_connected : OrdConnected (arm c b) := by
  rw [arm]
  rcases le_total c b with h|h
  · rw [uIcc_of_le h,Icc_sdiff_left]
    exact ordConnected_Ioc
  · rw [uIcc_of_ge h,Icc_sdiff_right]
    exact ordConnected_Ico

theorem exists_euler [CompleteSpace E] (hb : b ≠ c) (hp : 0 < α.re)
    (e : E) (hf : ContinuousOn f (uIcc c b)) :
    ∃ y, y b = e ∧ Euler (uIcc c b) c α y f := by
  let r (x) := (x-c)⁻¹
  let A (x) := r x • (α • ContinuousLinearMap.id ℂ E)
  let g (x) := r x • f x
  have hr : ContinuousOn r (arm c b) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun _ hx => sub_ne_zero.mpr hx.2)
  have ha : ContinuousOn A (arm c b) := hr.smul continuousOn_const
  have hg : ContinuousOn g (arm c b) := hr.smul (hf.mono sdiff_subset)
  let z := Volterra.ivpOn b A e g
  let y (x) := if x = c then α⁻¹ • (-f c) else z x
  refine ⟨y,by simp [y,hb,z],?_⟩
  intro x hx
  by_cases he : x = c
  · subst x
    have hu : α ≠ 0 := by rintro rfl; simp at hp
    exact ⟨0,fun h => (h rfl).elim,by simp [y,smul_smul,hu]⟩
  have hx' : x ∈ arm c b := ⟨hx,he⟩
  have hd := Volterra.ivpOn_deriv arm_connected (arm_end hb) ha hg e hx'
  refine ⟨_,fun _ => (hd.congr_of_mem (fun _ hu => ite_eq_right hu.2) hx').mono_of_mem_nhdsWithin
    (arm_mem hx'),?_⟩
  change (x-c) • (r x • (α • z x) + r x • f x) = _
  rw [← smul_add,smul_inv_smul₀ (sub_ne_zero.mpr he)]
  simp [y,he]

end Damping
end

section

open Damping

/-! ## Mixed solver

On a sufficiently short segment `c` to `b`:

* continuous solution with singular datum at the outer endpoint
  and regular datum at either endpoint (`Mixed.Short.solve`);
* sup bound (`Mixed.Short.estimate`);
* every punctured solution therefore extends (`Mixed.Short.extend`).

The contraction is Gauss-Seidel, regular update first. -/

structure Mixed (R S : Type*) [NormedAddCommGroup R] [NormedAddCommGroup S]
    [NormedSpace ℂ R] [NormedSpace ℂ S] where
  c : ℝ
  α : ℂ
  A : ℝ → R × S →L[ℂ] R
  B : ℝ → R × S →L[ℂ] S

namespace Mixed

variable {R S : Type*} [NormedAddCommGroup R] [NormedAddCommGroup S]
  [NormedSpace ℂ R] [NormedSpace ℂ S] [NormedSpace ℝ R] [NormedSpace ℝ S]
  (P : Mixed R S)

structure Step (s : Set ℝ) (f old y : ℝ → R × S) : Prop where
  reg (x) : x ∈ s → HasDerivWithinAt (fun t => (y t).1) (P.A x (old x) + (f x).1) s x
  sing : Euler s P.c P.α (fun x => (y x).2)
    (fun x => P.B x ((y x).1, (old x).2) + (f x).2)

/-- Coupled system at a fixed point. -/
abbrev Sol (s : Set ℝ) (f y : ℝ → R × S) := P.Step s f y y

variable {P} {s s' : Set ℝ} {f g u v y z : ℝ → R × S}

theorem Step.mono (h : P.Step s f u y) (hs : s' ⊆ s) : P.Step s' f u y :=
  ⟨fun x hx => (h.reg x (hs hx)).mono hs,h.sing.mono hs⟩

theorem Step.congr (h : P.Step s f u y) (hf : EqOn f g s) (hu : EqOn u v s)
    (hy : EqOn y z s) : P.Step s g v z := by
  constructor
  · intro x hx
    rw [← hf hx,← hu hx]
    exact (h.reg x hx).congr_of_mem (fun t ht => by rw [hy ht]) hx
  · exact h.sing.congr (fun _ hx => by simp only [hy hx]) (fun _ hx => by simp only [hy hx,hu hx,hf hx])

theorem Step.sub (h : P.Step s f u y) (k : P.Step s g v z) :
    P.Step s (f-g) (u-v) (y-z) := by
  constructor
  · intro x hx
    rw [Pi.sub_apply,Pi.sub_apply,Prod.fst_sub,map_sub,sub_add_sub_comm]
    exact (h.reg x hx).sub (k.reg x hx)
  · refine (h.sing.sub k.sing).congr (fun _ _ => rfl) ?_
    intro x _
    rw [Pi.sub_apply,add_sub_add_comm, ← map_sub]
    rfl

variable (P)

/-- Coefficient of singular self-coupling (outside the scalar damping). -/
@[expose] def selfCoeff (x : ℝ) : S →L[ℂ] S :=
  (P.B x).comp (ContinuousLinearMap.inr ..)

structure Ready : Prop where
  strong : 1 ≤ P.α.re
  ca : ∀ᶠ x in 𝓝 P.c, ContinuousAt P.A x
  cb : ∀ᶠ x in 𝓝 P.c, ContinuousAt P.B x
  gap : ‖P.selfCoeff P.c‖ < P.α.re / 4

structure Short (b M : ℝ) : Prop where
  strong : 1 ≤ P.α.re
  ne : b ≠ P.c
  ca : ContinuousOn P.A (uIcc P.c b)
  cb : ContinuousOn P.B (uIcc P.c b)
  M_one : 1 ≤ M
  ba : ∀ x ∈ uIcc P.c b, ‖P.A x‖ ≤ M
  bb : ∀ x ∈ uIcc P.c b, ‖P.B x‖ ≤ M
  gap : ∀ x ∈ uIcc P.c b, ‖P.selfCoeff x‖ ≤ P.α.re / 4
  small : |b - P.c| * (M*M) ≤ 1/8

variable {P}

omit [NormedSpace ℝ R] [NormedSpace ℝ S] in
theorem Ready.short (h : P.Ready) : ∃ M, ∀ᶠ b in 𝓝[≠] P.c, P.Short b M := by
  obtain ⟨M,hM⟩ := exists_gt (max 1 (max ‖P.A P.c‖ ‖P.B P.c‖))
  rw [max_lt_iff,max_lt_iff] at hM
  have gap : ContinuousAt P.selfCoeff P.c :=
    h.cb.self_of_nhds.clm_comp continuousAt_const
  have hev := h.ca.and (h.cb.and ((h.ca.self_of_nhds.norm.eventually
    (gt_mem_nhds hM.2.1)).and ((h.cb.self_of_nhds.norm.eventually
    (gt_mem_nhds hM.2.2)).and (gap.norm.eventually (gt_mem_nhds h.gap)))))
  obtain ⟨l,r,hc,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
  have cs : ContinuousAt (fun b => |b-P.c| * (M*M)) P.c := by fun_prop
  have ev := cs.eventually (gt_mem_nhds (a := (1:ℝ)/8) (by simp))
  refine ⟨M,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hc.1 hc.2),
    mem_nhdsWithin_of_mem_nhds ev] with b hb hb' hsm
  have hh := (ordConnected_Ioo.uIcc_subset hc hb').trans hsub
  exact ⟨h.strong,hb,
    fun _ hx => (hh hx).1.continuousWithinAt,
    fun _ hx => (hh hx).2.1.continuousWithinAt,hM.1.le,
    fun _ hx => (hh hx).2.2.1.le,
    fun _ hx => (hh hx).2.2.2.1.le,
    fun _ hx => (hh hx).2.2.2.2.le,hsm.le⟩

variable {b M t : ℝ}

local notation "I" => uIcc P.c b

omit [NormedSpace ℝ R] [NormedSpace ℝ S] in
theorem Short.pos (h : P.Short b M) : 0 < P.α.re := zero_lt_one.trans_le h.strong

private theorem step_bound (h : P.Short b M) (ht : t ∈ I) (hy : P.Step I f u y)
    {D H : ℝ} (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hr : ‖(y t).1‖ ≤ D) (hs : ‖(y b).2‖ ≤ D) (hf : ∀ x ∈ I, ‖f x‖ ≤ D)
    (hu : ∀ x ∈ I, ‖u x‖ ≤ H) :
    ∀ x ∈ I, ‖y x‖ ≤ 4*M*D + H/2 := by
  have m0 : 0 ≤ M := zero_le_one.trans h.M_one
  have r (x) (hx : x ∈ I) : M * ‖(y x).1‖ ≤ 2*M*D + H/8 := by
    have diff := (convex_uIcc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => (y x).1) (f' := fun x => P.A x (u x) + (f x).1)
      (C := M*(H+D)) hy.reg (fun x hx => by
        rw [mul_add]
        exact (norm_add_le ..).trans (add_le_add
          (((P.A x).le_of_opNorm_le (h.ba x hx) _).trans
            (mul_le_mul_of_nonneg_left (hu x hx) m0))
          (((norm_fst_le _).trans (hf x hx)).trans (le_mul_of_one_le_left hd h.M_one)))) ht hx
    have dx : ‖x-t‖ ≤ |b-P.c| := abs_sub_le_of_uIcc_subset_uIcc
      (ordConnected_uIcc.uIcc_subset ht hx)
    calc
      _ ≤ M * (M*(H+D) * |b-P.c| + D) := mul_le_mul_of_nonneg_left
        ((norm_le_norm_sub_add ..).trans (add_le_add
          (diff.trans (mul_le_mul_of_nonneg_left dx (by positivity))) hr)) m0
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h.small (add_nonneg hh hd),
        le_mul_of_one_le_left hd h.M_one,hd]
  have e (x) (hx : x ∈ I) :
      ‖P.B x ((y x).1,(u x).2) + (f x).2‖ ≤ 2*M*D+H/8 + P.α.re/4*H + D := by
    have eq : ((y x).1,(u x).2) = ((y x).1,(0:S)) + ((0:R),(u x).2) := by simp
    rw [eq,map_add]
    apply (norm_add_le ..).trans
    apply add_le_add _ ((norm_snd_le _).trans (hf x hx))
    apply (norm_add_le ..).trans
    apply add_le_add
    · apply ((P.B x).le_of_opNorm_le (h.bb x hx) _).trans
      simpa using (r x hx)
    · apply ((P.selfCoeff x).le_of_opNorm_le (h.gap x hx) (u x).2).trans
      exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans (hu x hx)) (by have := h.pos; positivity)
  intro x hx
  have ds := hy.sing.norm_le h.pos h.ne e hx
  apply max_le
  · apply (le_mul_of_one_le_left (norm_nonneg _) h.M_one).trans
    linarith only [r x hx, mul_nonneg m0 hd, hh]
  · apply ds.trans
    have dd : (2*M*D+H/8 + P.α.re/4*H + D)/P.α.re ≤ 3*M*D+H/2 := by
      rw [div_le_iff₀ h.pos]
      linarith only [le_mul_of_one_le_left hd h.M_one,
        le_mul_of_one_le_left (mul_nonneg m0 hd) h.strong,le_mul_of_one_le_left hh h.strong,hh]
    linarith only [dd,hs,le_mul_of_one_le_left hd h.M_one]

theorem Short.estimate (h : P.Short b M) (ht : t ∈ I) (hy : P.Sol I f y)
    (cy : ContinuousOn y I)
    {D : ℝ} (hr : ‖(y t).1‖ ≤ D) (hs : ‖(y b).2‖ ≤ D) (hf : ∀ x ∈ I, ‖f x‖ ≤ D) :
    ∀ x ∈ I, ‖y x‖ ≤ 8*M*D := by
  obtain ⟨x,hx,max⟩ := isCompact_uIcc.exists_isMaxOn ⟨t,ht⟩ cy.norm
  have e := step_bound h ht hy ((norm_nonneg _).trans hr) (norm_nonneg (y x)) hr hs hf
    (fun _ hx => max hx) x hx
  intro _ hz
  exact (max hz).trans (by change ‖y x‖ ≤ _; linarith only [e])

section Solve

variable [CompleteSpace R] [CompleteSpace S]

open Volterra

private theorem exists_step (h : P.Short b M) (ht : t ∈ I) (hf : ContinuousOn f I)
    (hu : ContinuousOn u I) (r : R) (s₀ : S) :
    ∃ y : C(I,R × S), (atTime y t).1 = r ∧ (atTime y b).2 = s₀ ∧
      P.Step I f u (atTime y) := by
  let g (x) := P.A x (u x) + (f x).1
  have cg : ContinuousOn g I := (h.ca.clm_apply hu).add hf.fst
  let z := ContinuousMap.const _ r + (prim ht) ⟨_,cg.domRestrict⟩
  obtain ⟨hz,dz⟩ := (eq_const_prim_iff ht r ⟨_,cg.domRestrict⟩ z).mp rfl
  let q (x) := P.B x (atTime z x,(u x).2) + (f x).2
  have cz := (continuous_atTime z).continuousOn (s:=I)
  have cq : ContinuousOn q I := (h.cb.clm_apply (cz.prodMk hu.snd)).add hf.snd
  obtain ⟨w,hw,dw⟩ := exists_euler h.ne h.pos s₀ cq
  have cw := dw.continuousOn h.pos h.ne (cq _ left_mem_uIcc)
  let y : C(I,R × S) := ⟨_,(cz.prodMk cw).domRestrict⟩
  have hy (x) (hx : x ∈ I) : atTime y x = (atTime z x,w x) := atTime_mem y hx
  have step : P.Step I f u (fun x => (atTime z x,w x)) :=
    ⟨fun x hx => by simpa only [atTime_mem _ hx] using! dz x hx,dw⟩
  refine ⟨y,?_,?_,step.congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ hx => (hy _ hx).symm)⟩
  · rw [hy t ht]; exact hz
  · rw [hy b right_mem_uIcc]; exact hw

theorem Short.solve (h : P.Short b M) (ht : t ∈ I) (hf : ContinuousOn f I)
    (r : R) (s₀ : S) :
    ∃ y, ContinuousOn y I ∧ P.Sol I f y ∧ (y t).1 = r ∧ (y b).2 = s₀ := by
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_uIcc
  choose F hr hs step using fun u : C(I,R × S) =>
    exists_step h ht hf (continuous_atTime u).continuousOn r s₀
  have hc : ContractingWith (1/2) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    have e := step_bound h ht ((step u).sub (step v)) le_rfl
      (dist_nonneg (x:=u) (y:=v))
      (by simp [hr]) (by simp [hs]) (by simp) (fun x hx => by
        erw [Pi.sub_apply, atTime_mem _ hx, atTime_mem _ hx, ← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist (f:=u) (g:=v) ⟨x,hx⟩)
    apply (ContinuousMap.dist_le (by positivity)).mpr
    rintro ⟨x,hx⟩
    rw [dist_eq_norm]
    specialize e x hx
    erw [Pi.sub_apply, atTime_mem _ hx, atTime_mem _ hx] at e
    exact e.trans_eq (by push_cast; ring)
  obtain ⟨u,hu,_⟩ := hc.exists_fixedPoint 0 (edist_ne_top _ _)
  exact ⟨atTime (F u),(continuous_atTime _).continuousOn,
    by unfold Sol; nth_rw 1 [hu.eq]; exact step u,hr u,hs u⟩

end Solve

variable (P)

/-- Full ordinary coefficient off the center. -/
def coeff (x : ℝ) : R × S →L[ℂ] R × S :=
  (P.A x).prod ((x-P.c)⁻¹ • (P.α • ContinuousLinearMap.snd ℂ R S + P.B x))

variable {P}

omit [NormedSpace ℝ R] in
theorem continuousOn_coeff (ha : ContinuousOn P.A s) (hb : ContinuousOn P.B s)
    (hne : P.c ∉ s) : ContinuousOn P.coeff s := by
  have hr : ContinuousOn (fun x => (x-P.c)⁻¹) s :=
    (continuousOn_id.sub continuousOn_const).inv₀
      (fun x hx => sub_ne_zero.mpr (show x ≠ P.c by rintro rfl; exact hne hx))
  have k : ContinuousOn (fun x => (P.A x,(x-P.c)⁻¹ •
      (P.α • ContinuousLinearMap.snd ℂ R S + P.B x))) s :=
    ha.prodMk (hr.smul (continuousOn_const.add hb))
  exact (ContinuousLinearMap.prodL ℂ).continuous.comp_continuousOn k

theorem Sol.full (h : P.Sol s f y) {x} (hx : x ∈ s) (hne : x ≠ P.c) :
    HasDerivWithinAt y
      (P.coeff x (y x) + ((f x).1,(x-P.c)⁻¹ • (f x).2)) s x := by
  obtain ⟨d,hd,g⟩ := h.sing x hx
  have hde : d = (x-P.c)⁻¹ • (P.α • (y x).2 + P.B x (y x)) + (x-P.c)⁻¹ • (f x).2 := by
    rw [← smul_add, add_assoc, ← g, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
  rw [hde] at hd
  exact (h.reg x hx).prodMk (hd hne)

theorem Sol.unique (hy : P.Sol s f y) (hz : P.Sol s f z)
    (ha : ContinuousOn P.A s) (hb : ContinuousOn P.B s)
    (hne : P.c ∉ s) (hs : s.OrdConnected) (ht : t ∈ s) (heq : y t = z t) : EqOn y z s := by
  have ne (x) (hx : x ∈ s) : x ≠ P.c := by rintro rfl; exact hne hx
  exact Volterra.unique (f := fun x => ((f x).1,(x-P.c)⁻¹ • (f x).2))
    hs ht (continuousOn_coeff ha hb hne)
    (fun _ hx => hy.full hx (ne _ hx)) (fun _ hx => hz.full hx (ne _ hx)) heq

theorem Short.extend [CompleteSpace R] [CompleteSpace S]
    (h : P.Short b M) (hf : ContinuousOn f I) (hy : P.Sol (arm P.c b) f y) :
    ∃ z, EqOn y z (arm P.c b) ∧ ContinuousOn z I ∧ P.Sol I f z := by
  obtain ⟨z,cz,hz,hr,hs⟩ := h.solve right_mem_uIcc hf (y b).1 (y b).2
  exact ⟨z,hy.unique (hz.mono sdiff_subset)
    (h.ca.mono sdiff_subset) (h.cb.mono sdiff_subset)
    (fun h => h.2 rfl) arm_connected (arm_end h.ne) (Prod.ext hr hs).symm,cz,hz⟩

/-- Horizon value determined by the regular components. -/
theorem Ready.center_unique (h : P.Ready) (hs : P.c ∈ s) (hs' : P.c ∈ s')
    (hy : P.Sol s f y) (hz : P.Sol s' f z)
    (he : (y P.c).1 = (z P.c).1) : y P.c = z P.c := by
  have ey : P.α • (y P.c).2 + (P.B P.c (y P.c) + (f P.c).2) = 0 := hy.sing.center hs
  have ez : P.α • (z P.c).2 + (P.B P.c (z P.c) + (f P.c).2) = 0 := hz.sing.center hs'
  let d := (y P.c).2 - (z P.c).2
  have e : y P.c - z P.c = (0,d) := Prod.ext (sub_eq_zero.mpr he) rfl
  have eq : P.α • d + P.selfCoeff P.c d = 0 := by
    have ee := congrArg₂ (· - ·) ey ez
    rw [add_sub_add_comm,add_sub_add_right_eq_sub, ← smul_sub, ← map_sub,e,sub_self] at ee
    exact ee
  refine Prod.ext he (sub_eq_zero.mp ?_)
  change d = 0
  by_contra ne
  have gap : ‖P.selfCoeff P.c‖ < ‖P.α‖ :=
    (h.gap.trans (by linarith only [h.strong] : P.α.re / 4 < P.α.re)).trans_le
      (Complex.re_le_norm _)
  have nd := congrArg norm (eq_neg_of_add_eq_zero_left eq)
  rw [norm_neg,norm_smul] at nd
  exact (mul_lt_mul_of_pos_right gap (norm_pos_iff.mpr ne)).not_ge
    (nd.trans_le ((P.selfCoeff P.c).le_opNorm _))

end Mixed
end

/-!
## Regularity through the Euler singularity

Used for full horizon regularity of both metric and gas (PRS I.C, SB Rb).
A form of the standard Euler ODE lemma with Banach values and joint
regularity also in an auxiliary variable (particle energy).

If `x y' = α y + f`, with smooth forcing and `Re α` big, then smoothness off
zero and the stationary constraint at zero imply smoothness through zero.
Proof here via exponential-step dilation. With `θ = exp(-α)`, the
difference `y(x) - θ y(exp(1) x)` is already smooth by finite-time propagation
(which is nonsingular in the log-flow time, including on the fixed point).
After cutting off, the difference remains smooth. Then write the solution as
a geometrically converging sum of dilates.

-/

section
namespace Cross

open scoped ContDiff

abbrev Plane := ℝ × ℝ

private def L (r : ℝ) : Plane →L[ℝ] Plane :=
  ((Real.exp r) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem L_apply (r : ℝ) (p : Plane) : L r p = (Real.exp r * p.1,p.2) := by rfl

private theorem L_norm {r : ℝ} (hr : 0 ≤ r) : ‖L r‖ ≤ Real.exp r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [L_apply]
  apply max_le
  · rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_fst_le p) (Real.exp_pos _).le
  · exact (norm_snd_le p).trans (le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp_iff.mpr hr))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    {n : ℕ} {α : ℂ} {F : Plane → E}

private theorem term_bound {k : ℕ} {M : ℝ} (j : ℕ) (p : Plane)
    (hf : ContDiff ℝ k F) (hm : ∀ x, ‖iteratedFDeriv ℝ k F x‖ ≤ M) (θ : ℂ) :
    ‖iteratedFDeriv ℝ k (θ^j • (F ∘ L j)) p‖ ≤ M * (‖θ‖ * Real.exp k)^j := by
  rw [iteratedFDeriv_const_smul_apply
      ((hf.comp (L j).contDiff).contDiffAt),
    norm_smul, norm_pow,(L j).iteratedFDeriv_comp_right hf _ le_rfl]
  rw [mul_pow, mul_left_comm M]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
  apply mul_le_mul (hm _) _ (by positivity) ((norm_nonneg _).trans (hm p))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_nat_mul,mul_comm (j:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (L_norm (by positivity)) _

private theorem smooth_series [CompleteSpace E]
    (hf : ContDiff ℝ n F) (hc : HasCompactSupport F) (ha : n < α.re) :
    ContDiff ℝ n (fun p => ∑' j : ℕ, Complex.exp (-α)^j • F (L j p)) := by
  have hb (k : ℕ) : ∃ M, k ≤ n → ∀ p, ‖iteratedFDeriv ℝ k F p‖ ≤ M := by
    by_cases hk : k ≤ n
    · obtain ⟨M,h⟩ := (hc.iteratedFDeriv (𝕜:=ℝ) k).exists_bound_of_continuous
        (hf.continuous_iteratedFDeriv (by exact_mod_cast hk))
      exact ⟨M,fun _ => h⟩
    · exact ⟨0,fun h => False.elim (hk h)⟩
  choose M hM using hb
  let θ := Complex.exp (-α)
  apply contDiff_tsum (N:=(n:ℕ∞)) (f:=fun j : ℕ => θ^j • (F ∘ L j))
    (v:=fun k j => M k * (‖θ‖ * Real.exp k)^j)
  · exact fun j => (hf.comp (L j).contDiff).const_smul (θ^j)
  · intro k hk
    have hlt : ‖θ‖ * Real.exp k < 1 := by
      rw [Complex.norm_exp,Complex.neg_re,← Real.exp_add,Real.exp_lt_one_iff]
      linarith only [ha,show (k:ℝ) ≤ n by exact_mod_cast hk]
    exact (summable_geometric_of_lt_one (by positivity) hlt).mul_left _
  · exact fun k j p hk => term_bound j p (hf.of_le (by exact_mod_cast hk))
      (hM k (by exact_mod_cast hk)) _

omit [NormedSpace ℝ E] in
private theorem telescope (p : Plane) (θ : ℂ) (ht : ‖θ‖ < 1)
    {R : ℝ} (hs : ∀ p : Plane, R < |p.1| → F p = 0) :
    (∑' j : ℕ, θ^j • (F (L j p) - θ • F (L 1 (L j p)))) = F p := by
  let a (j : ℕ) := θ^j • F (L j p)
  have ha : Summable a := by
    by_cases h : p.1 = 0
    · have le (r) : L r p = p := Prod.ext (by simp [L_apply,h]) rfl
      simpa only [a,le] using (summable_geometric_of_norm_lt_one ht).smul_const (F p)
    · have grow : Tendsto (fun j : ℕ => Real.exp j * |p.1|) atTop atTop :=
        (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
          (abs_pos.mpr h)
      obtain ⟨j,hj⟩ := eventually_atTop.mp (grow.eventually (eventually_gt_atTop R))
      refine summable_of_ne_finset_zero (s := Finset.range j) (fun k hk => ?_)
      have hL : R < |(L k p).1| := by
        simpa [L_apply,abs_mul] using hj k (by simpa using hk)
      simp [a,hs _ hL]
  have eq (j : ℕ) : L 1 (L j p) = L (j+1) p := by
    simp [L_apply,add_comm (j:ℝ),Real.exp_add,mul_assoc]
  calc
    _ = ∑' j : ℕ, (a j - a (j+1)) := tsum_congr fun j => by
      simp only [smul_sub, eq,a,Nat.cast_add,Nat.cast_one,pow_succ,mul_smul]
    _ = _ := by
      rw [ha.tsum_sub ((summable_nat_add_iff 1).mpr ha),ha.tsum_eq_zero_add,
        add_sub_cancel_right]
      simp [a,L_apply]

private def error (α : ℂ) (F : Plane → E) (p : Plane) : E :=
  F p - Complex.exp (-α) • F (L 1 p)

open Metric

private theorem of_error [CompleteSpace E] {e : ℝ} (ha : n < α.re)
    (herr : ContDiffAt ℝ n (error α F) (0,e))
    (h : ∀ᶠ p in 𝓝 (0,e), p.1 ≠ 0 → ContDiffAt ℝ n F p) :
    ContDiffAt ℝ n F (0,e) := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (h.and (herr.eventually (by simp)))
  let χ : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let η : ContDiffBump e := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have cχ : ContDiff ℝ n χ := χ.contDiff (n:=n)
  have cη : ContDiff ℝ n η := η.contDiff (n:=n)
  let f (p : Plane) := η p.2 • χ p.1 • F p
  have far (p : Plane) (hp : p ∉ closedBall ((0,e):Plane) r) : f p = 0 := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff] at hp
    rcases not_and_or.mp hp with h|h
    · simp [f,χ.zero_of_le_dist (le_of_not_ge h)]
    · simp [f,η.zero_of_le_dist (le_of_not_ge h)]
  have farerr (p : Plane) (hp : p ∉ closedBall ((0,e):Plane) r) :
      error α f p = 0 := by
    have hL : L 1 p ∉ closedBall ((0,e):Plane) r := by
      rw [mem_closedBall,Prod.dist_eq,max_le_iff] at hp ⊢
      rw [L_apply]
      simp only [dist_zero_right, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at hp ⊢
      intro hn
      exact hp ⟨(le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp_iff.mpr (by norm_num))).trans hn.1,hn.2⟩
    rw [error,far _ hp,far _ hL,smul_zero,sub_self]
  have off (p : Plane) (hne : p.1 ≠ 0) : ContDiffAt ℝ n f p := by
    by_cases hp : p ∈ closedBall ((0,e):Plane) r
    · exact (cη.comp contDiff_snd).contDiffAt.smul
        ((cχ.comp contDiff_fst).contDiffAt.smul ((hb hp).1 hne))
    · apply contDiffAt_const (c:=(0:E)) |>.congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hp] using far
  have good : ContDiff ℝ n (error α f) := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨x,t⟩
    by_cases hx : x = 0
    · subst x
      by_cases hp : ((0,t):Plane) ∈ closedBall ((0,e):Plane) r
      · apply ((cη.comp contDiff_snd).contDiffAt.smul (hb hp).2).congr_of_eventuallyEq
        have hc : Tendsto Prod.fst (𝓝 ((0,t):Plane)) (𝓝 (0:ℝ)) := continuousAt_fst
        have hcL : Tendsto (fun p => (L 1 p).1) (𝓝 ((0,t):Plane)) (𝓝 (0:ℝ)) := by
          simpa [L_apply] using ((L 1).continuous.continuousAt (x:=(0,t))).fst.tendsto
        filter_upwards [hc.eventually χ.eventuallyEq_one,hcL.eventually χ.eventuallyEq_one]
          with p h1 h2
        dsimp [error,f]
        rw [h1,h2,Pi.one_apply,Pi.one_apply,one_smul,one_smul,smul_sub,
          smul_comm (Complex.exp _),L_apply]
      · apply contDiffAt_const (c:=(0:E)) |>.congr_of_eventuallyEq
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hp] using farerr
    · have hL : (L 1 (x,t)).1 ≠ 0 := by simp [L_apply,hx]
      exact (off _ hx).sub (((off _ hL).comp _ (L 1).contDiff.contDiffAt).const_smul
        (Complex.exp (-α)))
  have series := smooth_series good (HasCompactSupport.intro (isCompact_closedBall ..) farerr) ha
  apply series.contDiffAt.congr_of_eventuallyEq
  have h1 : Tendsto Prod.fst (𝓝 ((0,e):Plane)) (𝓝 (0:ℝ)) := continuousAt_fst
  have h2 : Tendsto Prod.snd (𝓝 ((0,e):Plane)) (𝓝 e) := continuousAt_snd
  filter_upwards [h1.eventually χ.eventuallyEq_one,h2.eventually η.eventuallyEq_one]
    with p hp hp'
  have ht : ‖Complex.exp (-α)‖ < 1 := by
    rw [Complex.norm_exp,Real.exp_lt_one_iff,Complex.neg_re]
    exact neg_neg_of_pos ((Nat.cast_nonneg n).trans_lt ha)
  have small (p : Plane) (hx : r < |p.1|) : f p = 0 := far _ (by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact fun h => hx.not_ge (by simpa using h.1))
  symm
  exact (telescope p _ ht small).trans (by simp [f,hp,hp'])

theorem tube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {s : Set Y} (hs : IsCompact s) {P : X × Y → Prop}
    (h : ∀ y ∈ s, ∀ᶠ p in 𝓝 (x,y), P p) :
    ∀ᶠ a in 𝓝 x, ∀ y ∈ s, P (a,y) := by
  have sub : {x} ×ˢ s ⊆ interior {p | P p} := by
    rintro ⟨a,y⟩ ⟨(rfl : a = x),hy⟩
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨_,_,hu,_,hx,hy,m⟩ := generalized_tube_lemma
    isCompact_singleton hs isOpen_interior sub
  filter_upwards [hu.mem_nhds (hx rfl)] with a ha
  exact fun y hs => interior_subset (m ⟨ha,hy hs⟩)

private theorem joint_zero [CompleteSpace E] {g : Plane → E} {e : ℝ} (ha : n < α.re)
    (hg : ContDiffAt ℝ n g (0,e))
    (h : ∀ᶠ p in 𝓝 (0,e), ∃ d,
      (p.1 ≠ 0 → HasDerivAt (fun x => F (x,p.2)) d p.1) ∧
      p.1 • d = α • F p + g p)
    (off : ∀ᶠ p in 𝓝 (0,e), p.1 ≠ 0 → ContDiffAt ℝ n F p) :
    ContDiffAt ℝ n F (0,e) := by
  apply of_error ha _ off
  let v (t : ℝ) := Complex.exp (-α * t)
  let G (q : Plane × ℝ) := v q.2 • g (L q.2 q.1)
  have cd : ContDiff ℝ n (fun q : Plane × ℝ => L q.2 q.1) := by
    simp only [L_apply]
    fun_prop
  have cg (t : ℝ) : ContDiffAt ℝ n G ((0,e),t) := by
    apply ContDiffAt.smul
    · change ContDiffAt ℝ n (fun q : Plane × ℝ => Complex.exp (-α * Complex.ofRealCLM q.2)) _
      fun_prop
    apply ContDiffAt.comp _ _ cd.contDiffAt
    simpa [L_apply]
  have local_d (t : ℝ) : ∀ᶠ q : Plane × ℝ in 𝓝 ((0,e),t),
      ContinuousAt G q ∧ HasDerivAt (fun s => v s • F (L s q.1)) (G q) q.2 := by
    have ht : Tendsto (fun q : Plane × ℝ => L q.2 q.1) (𝓝 ((0,e),t)) (𝓝 (0,e)) := by
      simpa [L_apply] using (cd.continuous.continuousAt (x:=((0,e),t))).tendsto
    filter_upwards [(cg t).eventually (by simp), ht.eventually h] with q cq hq
    refine ⟨cq.continuousAt,?_⟩
    rcases q with ⟨⟨x,y⟩,s⟩
    obtain ⟨d,hd,he⟩ := hq
    have dv : HasDerivAt v (v s * (-α)) s := by
      simpa [v] using ((hasDerivAt_id' s).ofReal_comp.const_mul (-α)).cexp
    have df : HasDerivAt (fun t => F (L t (x,y))) ((L s (x,y)).1 • d) s := by
      by_cases hx : x = 0
      · subst x
        simp [L_apply,hasDerivAt_const]
      · exact (hd (by simp [L_apply,hx])).scomp s ((Real.hasDerivAt_exp s).mul_const x)
    have dprod := dv.smul df
    dsimp only at he
    rw [he,mul_smul, ← smul_add,neg_smul,add_comm (_+_), ← add_assoc, neg_add_cancel,
      zero_add] at dprod
    exact dprod
  have ci : ContDiffAt ℝ n (fun p => ∫ s in (1:ℝ)..0, G (p,s)) (0,e) :=
    ContDiffAt.integral contDiffAt_const contDiffAt_const (fun t _ => cg t) (by simp)
  apply ci.congr_of_eventuallyEq
  filter_upwards [tube (s:=uIcc 1 0) isCompact_uIcc (fun t _ => local_d t)] with p hp
  have cp : ContinuousOn (fun s => G (p,s)) (uIcc 1 0) :=
    fun s hs => ((hp s hs).1.comp (f:=fun s => (p,s)) (by fun_prop)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => (hp s hs).2)
    cp.intervalIntegrable]
  simp [error,v,L_apply]

/-- Euler regularity with smooth parameter dependence. No continuity
required across the axis a priori; value there prescribed by stationarity.
-/
theorem joint [CompleteSpace E] {g : Plane → E} {c e : ℝ} (ha : n < α.re)
    (hg : ContDiffAt ℝ n g (c,e))
    (h : ∀ᶠ p in 𝓝 (c,e), ∃ d,
      (p.1 ≠ c → HasDerivAt (fun x => F (x,p.2)) d p.1) ∧
      (p.1-c) • d = α • F p + g p)
    (off : ∀ᶠ p in 𝓝 (c,e), p.1 ≠ c → ContDiffAt ℝ n F p) :
    ContDiffAt ℝ n F (c,e) := by
  let T (p : Plane) := (p.1+c,p.2)
  have ct : ContDiff ℝ n T := by unfold T; fun_prop
  have eq : T (0,e) = (c,e) := by simp [T]
  have ht : Tendsto T (𝓝 (0,e)) (𝓝 (c,e)) := eq ▸ ct.continuous.continuousAt
  have c0 : ContDiffAt ℝ n (F ∘ T) (0,e) := by
    have cg : ContDiffAt ℝ n g (T (0,e)) := eq.symm ▸ hg
    apply joint_zero ha (cg.comp _ ct.contDiffAt)
    · filter_upwards [ht.eventually h] with p hp
      obtain ⟨d,hd,he⟩ := hp
      refine ⟨d,fun hx => ?_,by simpa [T] using he⟩
      simpa [T,Function.comp_def] using
        (hd (by simpa [T])).scomp p.1 ((hasDerivAt_id' p.1).add_const c)
    · filter_upwards [ht.eventually off] with p hp hx
      exact (hp (by simpa [T])).comp _ ct.contDiffAt
  let U (p : Plane) := (p.1-c,p.2)
  have cu : ContDiffAt ℝ n U (c,e) := by unfold U; fun_prop
  have c' : ContDiffAt ℝ n (F ∘ T) (U (c,e)) := by simpa [U]
  simpa [Function.comp_def,T,U] using c'.comp _ cu

theorem scalar [CompleteSpace E] {c : ℝ} {f g : ℝ → E} (ha : n < α.re)
    (hg : ContDiffAt ℝ n g c)
    (h : ∀ᶠ x in 𝓝 c, ∃ d,
      (x ≠ c → HasDerivAt f d x) ∧
      (x-c) • d = α • f x + g x)
    (off : ∀ᶠ x in 𝓝 c, x ≠ c → ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n f c := by
  have ht : Tendsto Prod.fst (𝓝 (c,(0:ℝ))) (𝓝 c) := continuousAt_fst
  have hj : ContDiffAt ℝ n (f ∘ Prod.fst) (c,(0:ℝ)) :=
    joint ha (hg.comp (c,0) contDiffAt_fst) (ht.eventually h) (by
      filter_upwards [ht.eventually off] with p hp hx
      exact (hp hx).comp _ contDiffAt_fst)
  change ContDiffAt ℝ n ((f ∘ Prod.fst) ∘ fun x => (x,(0:ℝ))) c
  exact hj.comp c (contDiffAt_id.prodMk contDiffAt_const)

end Cross
end

open scoped ContDiff

/-! ## Regularity of trajectories -/

namespace Boot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {c : ℝ} {f g : ℝ → E}

/-- Smoothness of applying a varying complex-linear map, for real parameters. -/
theorem act {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H] [NormedSpace ℂ E]
    {x : X} {L : X → E →L[ℂ] H} {u : X → E} {k : ℕ∞ω}
    (h : ContDiffAt ℝ k L x) (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun x => L x (u x)) x :=
  ((ContinuousLinearMap.restrictScalarsL ℂ E H ℝ ℝ).contDiff.comp_contDiffAt _ h).clm_apply hu

theorem zero (h : ∀ᶠ x in 𝓝 c, ContinuousAt f x) :
    ContDiffAt ℝ 0 f c :=
  contDiffAt_zero.mpr ⟨_,h,fun _ hx => ContinuousAt.continuousWithinAt hx⟩

theorem succ (hg : ContDiffAt ℝ n g c) (h : ∀ᶠ x in 𝓝 c, HasDerivAt f (g x) x) :
    ContDiffAt ℝ (n+1) f c := by
  refine contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨_,⟨_,h,fun _ hx => HasDerivAt.hasFDerivAt hx⟩,?_⟩
  exact (contDiffAt_const (c:=ContinuousLinearMap.id ℝ ℝ)).smulRight hg

theorem ordinary [NormedSpace ℂ E] {A : ℝ → E →L[ℂ] E} (ha : ContDiffAt ℝ n A c)
    (hg : ContDiffAt ℝ n g c) (h : ∀ᶠ x in 𝓝 c, HasDerivAt f (A x (f x) + g x) x) :
    ContDiffAt ℝ (n+1) f c := by
  have h0 : ContDiffAt ℝ 0 f c := zero (h.mono fun _ hx => hx.continuousAt)
  induction n with
  | zero => exact succ ((act ha h0).add hg) h
  | succ n ih =>
    have le : (n:ℕ∞ω) ≤ (n.succ:ℕ∞ω) := by exact_mod_cast n.le_succ
    exact succ ((act ha (ih (ha.of_le le) (hg.of_le le))).add hg) h

theorem gain
    (hf : ContDiffAt ℝ n f c) (hg : ContDiffAt ℝ n g c)
    (h : ∀ᶠ x in 𝓝 c, ∃ d,
      (x ≠ c → HasDerivAt f d x) ∧ (x-c) • d = g x) :
    ContDiffAt ℝ (n+1) (fun x => (x-c) • f x) c := by
  apply succ (hg.add hf)
  filter_upwards [h] with x hx
  obtain ⟨d,hd,he⟩ := hx
  by_cases heq : x = c
  · subst x
    rw [← he,sub_self,zero_smul,zero_add,hasDerivAt_iff_tendsto_slope]
    apply (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ c)
    simp [slope,inv_smul_smul₀ (sub_ne_zero.mpr hx)]
  simpa [he] using! ((hasDerivAt_id' x).sub_const c).smul (hd heq)

/-- Smooth quotient across a simple zero. -/
@[expose] def ratio (f : ℝ → E) (c x : ℝ) : E :=
  if x = c then deriv f c else (x-c)⁻¹ • (f x - f c)

theorem mul_ratio (f : ℝ → E) (c x : ℝ) : (x-c) • ratio f c x = f x - f c := by
  by_cases hx : x = c
  · subst x; simp
  rw [ratio, ite_eq_right hx, smul_inv_smul₀ (sub_ne_zero.mpr hx)]

@[simp] theorem ratio_self : ratio f c c = deriv f c := ite_eq_left rfl

theorem cd_ratio [CompleteSpace E] (hf : ContDiffAt ℝ (n+1) f c) :
    ContDiffAt ℝ n (ratio f c) c := by
  have cdf : ContDiffAt ℝ n (segDeriv f c) c := by
    unfold segDeriv
    refine ContDiffAt.integral (r₀:= fun p => fderiv ℝ f (AffineMap.lineMap c p.1 p.2))
      contDiffAt_const contDiffAt_const (fun t _ => ?_) (by simp)
    apply ContDiffAt.comp
    · simpa using hf.fderiv_right_succ
    · simp [AffineMap.lineMap_apply]
      fun_prop
  apply (cdf.clm_apply (contDiffAt_const (c:=(1:ℝ)))).congr_of_eventuallyEq
  have ev := (hf.of_le (show 1 ≤ (n:ℕ∞ω)+1 from le_add_of_nonneg_left (by simp))).eventually
    (by simp)
  obtain ⟨l,r,hc,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  filter_upwards [Ioo_mem_nhds hc.1 hc.2] with x hx
  by_cases h : x = c
  · subst x
    rw [ratio_self,segDeriv_self,fderiv_apply_one_eq_deriv]
  · have hs : segment ℝ c x ⊆ Ioo l r := (convex_Ioo l r).segment_subset hc hx
    rw [ratio, ite_eq_right h, ← segDeriv_apply_sub (fun z hz => hsub (hs hz)), ← map_smul,
      smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.mpr h)]

theorem reg_sub [NormedSpace ℂ E] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedSpace ℂ H] [CompleteSpace H]
    {B : ℝ → E →L[ℂ] H} (hb : ContDiffAt ℝ (n+1) B c)
    (hf : ContDiffAt ℝ n (fun x => (x-c) • f x) c) :
    ContDiffAt ℝ n (fun x => B x (f x) - B c (f x)) c := by
  apply (act (cd_ratio hb) hf).congr_of_eventuallyEq
  refine Eventually.of_forall fun x => ?_
  have e := DFunLike.congr_fun (mul_ratio B c x) (f x)
  exact e.symm.trans (map_smul ((ratio B c x).restrictScalars ℝ) _ _).symm

end Boot

namespace Boot

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S]

/-- Euler bootstrap property at a constant indicial operator, through order `n`. -/
@[expose] def Crosses (n : ℕ) (J : S →L[ℂ] S) : Prop :=
  ∀ m ≤ n, ∀ (c : ℝ) (f g : ℝ → S),
    ContDiffAt ℝ m g c →
    (∀ᶠ x in 𝓝 c, ∃ d, (x ≠ c → HasDerivAt f d x) ∧ (x-c) • d = J (f x) + g x) →
    (∀ᶠ x in 𝓝 c, x ≠ c → ContDiffAt ℝ m f x) →
    ContDiffAt ℝ m f c

theorem crosses_scalar [CompleteSpace S] {n : ℕ} {α : ℂ} (ha : n < α.re) :
    Crosses n (α • ContinuousLinearMap.id ℂ S) :=
  fun _ hn _ _ _ => Cross.scalar ((Nat.cast_le.mpr hn).trans_lt ha)

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T]

theorem Crosses.prod {n : ℕ} {J : S →L[ℂ] S} {K : T →L[ℂ] T}
    (hj : Crosses n J) (hk : Crosses n K) : Crosses n (J.prodMap K) := by
  intro m hm c f g hg h off
  refine (hj m hm c (fun x => (f x).1) _ hg.fst ?_ ?_).prodMk
    (hk m hm c (fun x => (f x).2) _ hg.snd ?_ ?_)
  · filter_upwards [h] with x hx
    obtain ⟨d,hd,e⟩ := hx
    exact ⟨d.1,fun h => (hd h).fst,congrArg Prod.fst e⟩
  · exact off.mono (fun _ hx h => (hx h).fst)
  · filter_upwards [h] with x hx
    obtain ⟨d,hd,e⟩ := hx
    exact ⟨d.2,fun h => (hd h).snd,congrArg Prod.snd e⟩
  · exact off.mono (fun _ hx h => (hx h).snd)

end Boot

namespace Mixed

open Boot

variable {R S : Type*} [NormedAddCommGroup R] [NormedAddCommGroup S]
  [NormedSpace ℂ R] [NormedSpace ℂ S] [NormedSpace ℝ R] [NormedSpace ℝ S]
  (P : Mixed R S)

/-- Indicial operator on singular variables. -/
@[expose] def indicial : S →L[ℂ] S :=
  P.α • ContinuousLinearMap.id ℂ S + P.selfCoeff P.c

variable {P} {n : ℕ} {s : Set ℝ} {f y : ℝ → R × S}

private theorem Sol.off (hy : P.Sol s f y) (cy : ContinuousOn y s)
    {x : ℝ} (hx : s ∈ 𝓝 x) (hne : x ≠ P.c)
    (ha : ContDiffAt ℝ n P.A x) (hb : ContDiffAt ℝ n P.B x)
    (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n y x := by
  induction n with
  | zero => exact contDiffAt_zero.mpr ⟨_,hx,cy⟩
  | succ n ih =>
    have le : (n:ℕ∞ω) ≤ (n.succ:ℕ∞ω) := by exact_mod_cast n.le_succ
    have k := ih (ha.of_le le) (hb.of_le le) (hf.of_le le)
    refine succ (((act (ha.of_le le) k).add (hf.of_le le).fst).prodMk
      (((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr hne)).smul
      ((k.snd.const_smul P.α).add ((act (hb.of_le le) k).add (hf.of_le le).snd)))) ?_
    filter_upwards [eventually_eventually_nhds.mpr hx, eventually_ne_nhds hne] with t ht ht'
    have hm := mem_of_mem_nhds ht
    obtain ⟨d,hd,e⟩ := hy.sing t hm
    have e' : (t-P.c)⁻¹ • (P.α • (y t).2 + (P.B t (y t) + (f t).2)) = d := by
      rw [← e,inv_smul_smul₀ (sub_ne_zero.mpr ht')]
    subst d
    exact ((hy.reg t hm).prodMk (hd ht')).hasDerivAt ht

/-- Smoothness bootstrap across the horizon. One step: the regular
unknown and `(x-c)` times the singular unknown both gain a derivative
immediately. Thus the RHS forcing against the *constant* indicial
operator gains a derivative too. Then the Euler lemma applies. -/
theorem Sol.cross [CompleteSpace S]
    (hy : P.Sol s f y) (cy : ContinuousOn y s) (hc : s ∈ 𝓝 P.c)
    (ha : ContDiffAt ℝ n P.A P.c) (hb : ContDiffAt ℝ (n+1) P.B P.c)
    (hf : ContDiffAt ℝ n f P.c)
    (hi : Crosses n P.indicial) :
    ContDiffAt ℝ n y P.c := by
  have reg : ∀ᶠ t in 𝓝 P.c,
      HasDerivAt (fun x => (y x).1) (P.A t (y t) + (f t).1) t := by
    filter_upwards [eventually_eventually_nhds.mpr hc] with t ht
    exact (hy.reg t (mem_of_mem_nhds ht)).hasDerivAt ht
  have sing : ∀ᶠ t in 𝓝 P.c, ∃ d, (t ≠ P.c → HasDerivAt (fun x => (y x).2) d t) ∧
      (t-P.c) • d = P.α • (y t).2 + (P.B t (y t) + (f t).2) := by
    filter_upwards [eventually_eventually_nhds.mpr hc] with t ht
    obtain ⟨d,hd,e⟩ := hy.sing t (mem_of_mem_nhds ht)
    exact ⟨d,fun h => (hd h).hasDerivAt ht,e⟩
  induction n with
  | zero => exact contDiffAt_zero.mpr ⟨_,hc,cy⟩
  | succ n ih =>
    have le : (n:ℕ∞ω) ≤ (n.succ:ℕ∞ω) := by exact_mod_cast n.le_succ
    have hb' : ContDiffAt ℝ n.succ P.B P.c := hb.of_le (le_add_of_nonneg_right (by simp))
    have k := ih (ha.of_le le) hb' (hf.of_le le)
      (fun m hm => hi m (hm.trans n.le_succ))
    have kr : ContDiffAt ℝ n.succ (fun x => (y x).1) P.c :=
      succ ((act (ha.of_le le) k).add (hf.of_le le).fst) reg
    have ks := gain k.snd ((k.snd.const_smul P.α).add
      ((act (hb'.of_le le) k).add (hf.of_le le).snd)) sing
    have kp : ContDiffAt ℝ n.succ (fun x => (x-P.c) • y x) P.c :=
      ((contDiffAt_id.sub contDiffAt_const).smul kr).prodMk ks
    have kf := (reg_sub hb kp).add ((act (contDiffAt_const (c:=P.B P.c))
      (kr.prodMk (contDiffAt_const (c:=(0:S))))).add hf.snd)
    refine kr.prodMk (hi _ le_rfl _ (fun x => (y x).2) _ kf ?_ ?_)
    · filter_upwards [sing] with t ht
      obtain ⟨d,hd,e⟩ := ht
      refine ⟨d,hd,?_⟩
      have eq : P.B P.c (y t) = P.B P.c ((y t).1,0) + P.B P.c (0,(y t).2) := by
        rw [← map_add]
        simp
      have ei : P.indicial (y t).2 = P.α • (y t).2 + P.B P.c (0,(y t).2) := rfl
      rw [e,ei,eq]
      abel
    · filter_upwards [eventually_eventually_nhds.mpr hc, ha.eventually (by simp),
        hb'.eventually (by simp),hf.eventually (by simp)] with t ht hat hbt hft hne
      exact (hy.off cy ht hne hat hbt hft).snd

private theorem left {t : Set ℝ} (ht : IsClosed t) {x : ℝ} (hx : x ∉ t) :
    s ∈ 𝓝[s ∪ t] x := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ht.isOpen_compl.mem_nhds hx)]
    with z hz hzt using hz.resolve_right hzt

theorem Sol.glue {t : Set ℝ} (hs : IsClosed s) (ht : IsClosed t)
    (hst : s ∩ t ⊆ {P.c}) (h : P.Sol s f y) (k : P.Sol t f y) :
    P.Sol (s ∪ t) f y := by
  constructor
  · intro x hx
    by_cases hxs : x ∈ s
    · by_cases hxt : x ∈ t
      · exact (h.reg x hxs).union (k.reg x hxt)
      · exact (h.reg x hxs).mono_of_mem_nhdsWithin (left ht hxt)
    · rw [union_comm]
      exact (k.reg x (hx.resolve_left hxs)).mono_of_mem_nhdsWithin (left hs hxs)
  · intro x hx
    by_cases hxs : x ∈ s
    · obtain ⟨d,hd,e⟩ := h.sing x hxs
      exact ⟨d,fun hn => (hd hn).mono_of_mem_nhdsWithin (left ht
        (fun hxt => hn (hst ⟨hxs,hxt⟩))),e⟩
    · rw [union_comm]
      obtain ⟨d,hd,e⟩ := k.sing x (hx.resolve_left hxs)
      exact ⟨d,fun hn => (hd hn).mono_of_mem_nhdsWithin (left hs hxs),e⟩

end Mixed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
