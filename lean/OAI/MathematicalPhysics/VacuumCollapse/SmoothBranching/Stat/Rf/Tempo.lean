module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Regularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Tempo.TempoMotion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Tempo.TempoWrap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Stability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Temporal regularity

The quantitative proof doubles for genuine smoothness:

* Assume "order σ" data throughout the slab (0 ≤ σ ≤ 1); for σ = 1
  this is precisely the active-wave `Profile`.
* By finite Picard iteration, get regular extensions (to each fixed
  order separately). Measure the potential of order σ on time and
  space scales 1/N: its jets then cost N^{-σ} times subpower.
  This controls operators down to order -σ.
* Replace these extensions by the canonical Seeley extension, at
  the same scales. This preserves the joint jet bound, so yields the
  full path estimates for one single extension.
* For an ordinary fixed system and solution with full spatial regularity,
  genuine smoothness of its Seeley extension (at any scale) now follows:
  run the iteration with arbitrarily large N and σ = 0; just transfer
  qualitative joint smoothness through Seeley.

The same estimates give a Taylor bound for projected solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix

open Ultra Micro Set
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate FastInstances FastInstances.Elementwise
sb_fix_matrix

open Freq (N)
variable {I J : Type}
variable {paint : Paint} [paint.Law]

namespace Tempo

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b m σ : ℝ} [Freq] [Fintype I] [Fintype J] {k : ℕ}
  {u : Hy (FSeq 3 I)} {y : Hy (ℝ → FSeq 3 I)}

local notation "X" => V 3
local notation "Z" => ℝ × X

open ContinuousLinearMap

/-! ## Potential path class and action of the equation -/

/-- Potential of order σ tracked on blown-up time. -/
def Strong (σ : ℝ) (k : ℕ) (y : Hy (ℝ → FSeq 3 I)) : Prop :=
  Tracks (-σ) k (fun t => potential σ (y t))

variable {K : Type} [Fintype K]

lemma Fields.box {g : Hy (ℝ → X → Arr I)} {g' : Hy (ℝ → X → Arr J)}
    (h : Fields a k g) (h' : Fields b k g') :
    Fields (a+b) k (fun t => fieldBox (g t) (g' t)) := by
  have f := h.bilinear h' outerB
  simp only [outerB_apply] at f
  exact f

variable [Later]

lemma fields_macro {c : Hy (ℝ → X → E)} (h : Macro c) : Fields 0 k (fun t => c (slow N t)) :=
  (Fields.const (0 : Hy ℝ) (by simp only [norm_zero]; exact .zero)).param h.param

variable [QTAPI] {A : Hy (ℝ → FOp 3 I J)}

lemma deliver (b : ℝ) {S : Hy (Slot J K)} (hs : SmoothSlot paint m S)
    {c : Hy (ℝ → X → Matrix J I ℂ)} (hc : Fields 0 k c)
    {f : Hy (ℝ → X → Arr I)} (hf : Fields a k f)
    (hm : 0 ≤ m := by norm_num) (hb : m+(0+a) ≤ b := by linarith) :
    Tracks b k (fun t => S.deliver (slow N t) (c t) (f t)) := by
  simp only [Slot.deliver]
  have h := hc.bilinear hf mvB
  simp only [mvB_apply] at h
  exact (h.analyze.op (op_slow (hs.smooth _)) hm).mono hb

lemma Tracks.potential (h : Tracks a k y) (p : 0 ≤ σ) (e : a ≤ 1-σ) :
    Tracks (1-σ) k (fun t => potential σ (y t)) :=
  (h.op (.const ((StdOp.weight (-σ)).mono_order (neg_nonpos.mpr p))) le_rfl).mono
    (by simpa)

namespace Strong

lemma base (p : 0 ≤ σ) (h : ∀ t : Hy ℝ, Order σ (y t)) : Strong σ 0 y :=
  DChain.base fun t => (order_iff p).mp (h t)

lemma order (p : 0 ≤ σ) (h : Strong σ k y) (t : Hy ℝ) : Order σ (y t) :=
  (order_iff p).mpr (DChain.head h t)

lemma op (h : Strong σ k y) (g : OpSmooth m k A paint) (hm : -σ ≤ m) :
    Tracks m k (fun t => A (slow N t) (y t)) := by
  have k := Tracks.op h ((op_slow g).comp (.steady (InkOp.weight σ)))
    (by linarith only [hm])
  simp only [LinearMap.comp_apply, Tempo.potential, vsob_neg, weightOp_cancel_inv_left] at k
  exact k.mono (by linarith only)

lemma read (h : Strong σ k y) {S : Hy (Slot I J)} (hs : SmoothSlot paint m S)
    (hm : -σ ≤ m := by linarith) :
    Fields m k (fun t => S.read (slow N t) (y t)) :=
  (h.op (hs.smooth _) hm).synth

variable {D : Indices} {s : Hy (Sys I D)}
variable (p : 0 ≤ σ ∧ σ ≤ 1)
include p

lemma low (h : Strong σ k y) (hs : Coat paint s) :
    Fields (-σ) k (fun t => s.L.read (slow N t) (y t)) :=
  (h.op ((hs.L.smooth _).mono_order (neg_le_neg p.2)) le_rfl).synth

lemma coeff (h : Strong σ k y) (hs : Coat paint s) {c : Hy (Coeff D J K)} (hc : CoeffGood c) :
    Fields 0 k (fun t => s.coeff (slow N t) (y t) c) :=
  let R : Arr D.L →L[ℝ] D.Low := ContinuousLinearMap.pi fun i => Complex.reCLM.comp (proj i)
  (((h.low p hs).map R).mono (neg_nonpos.mpr p.1)).param hc.toMacroParam

lemma quad (h : Strong σ k y) (hs : Coat paint s) :
    Tracks (1-σ) k (fun t => s.Q (slow N t) (y t) (y t)) := by
  simp only [Sys.Q, sym₂_diag, Sys.rawQ_deliver]
  have l := h.low p hs
  have u := h.read hs.U₀
  have a := deliver (1-σ) hs.V₁ (fields_macro hs.q₀) (l.box u)
  have b := deliver (1-σ) hs.V₀ (fields_macro hs.q₁) (l.box (h.read hs.U₁))
  have c := deliver (1-σ) hs.V₀ (fields_macro hs.q₂) (u.box u)
  exact (a.add b).add c

lemma cubic (h : Strong σ k y) (hs : Coat paint s) :
    Tracks (1-2*σ) k (fun t => s.T (slow N t) (y t) (y t) (y t)) := by
  simp only [Sys.T, sym₃_diag, Sys.rawT_deliver]
  have l := h.low p hs
  have u := h.read hs.U₀
  have a := deliver (1-2*σ) hs.V₁ (fields_macro hs.t₀) (l.box (l.box u))
  have b := deliver (1-2*σ) hs.V₀ (fields_macro hs.t₁) (l.box (l.box (h.read hs.U₁)))
  have c := deliver (1-2*σ) hs.V₀ (fields_macro hs.t₂) (l.box (u.box u))
  exact (a.add b).add c

lemma rem (h : Strong σ k y) (hs : Coat paint s) :
    Tracks (1-3*σ) k (fun t => s.rem (slow N t) (y t)) := by
  have l := h.low p hs
  have u := h.read hs.U₀
  have a := deliver (1-3*σ) hs.V₁ (h.coeff p hs hs.rem₀) (l.box (l.box (l.box u)))
  have b := deliver (1-3*σ) hs.V₀ (h.coeff p hs hs.rem₁) (l.box (l.box (l.box (h.read hs.U₁))))
  have c := deliver (1-3*σ) hs.V₀ (h.coeff p hs hs.rem₂) (l.box (l.box (u.box u)))
  simp only [Sys.rem]
  exact (a.add b).add c

-- Taylor splitting is important here: in the principal-linear
-- contribution we compose operators to actually gain order −σ;
-- the other interactions save at least this much in amplitude
-- already (using the smallness in L where necessary).

lemma rhs (h : Strong σ k y) (hs : Coat paint s) (hr : Ev (∀ t, vflipConj (y t) = y t)) :
    Tracks (1-σ) k (fun t => potential σ (s.F (slow N t) (y t))) := by
  have d := (tracks_slow (hs.d.smooth k)).potential p.1 (sub_nonneg.mpr p.2)
  have g : Tracks (1-σ) k (fun t => potential σ (s.H (slow N t) (y t))) :=
    (h.op ((OpSmooth.steady (InkOp.weight (-σ))).comp (hs.smooth_H k)) (by linarith only)).mono
      (by linarith only)
  have a := (h.quad p hs).potential p.1 le_rfl
  have b := (h.cubic p hs).potential p.1 (by linarith only [p.1])
  have c := (h.rem p hs).potential p.1 (by linarith only [p.1])
  refine ((((d.add g).add a).add b).add c).congr (Tempo.ext fun t => ?_)
  refine (hs.taylor_nice (h.order p.1 t).1.fits (hr.mono fun r => r t) (slow N t)).mono fun e => ?_
  simp only [e, map_add, Pi.add_apply]

end Strong

lemma rem_at {D : Indices} {s : Hy (Sys I D)} (hs : Coat paint s) (h : Profile u) (t : Hy ℝ) :
    Y (-2) (s.rem t u) := by
  have j : Strong 1 0 (fun _ => u) := Strong.base zero_le_one fun _ => profile_iff.mp h
  have y := ((j.rem ⟨zero_le_one, le_rfl⟩ hs).head (N*t)).mono (show _ ≤ -2 by norm_num)
  exact y.congr (Freq.huge.pos.mono fun n => by
    rw [slow, inv_mul_cancel_left₀ n.ne'])

lemma strong_jet (h : ∀ k, Strong 1 k (fun t => y (slow N t))) (g : ∀ k, OpSmooth m k A paint)
    (hm : -1 ≤ m) (z : Hy Z) :
    AllJetAt subpow (N ^ m)
      (fun w : Z => let x := z + N⁻¹ • w; vsynth (A x.1 (y x.1)) x.2) 0 := by
  intro k
  refine (((h (k+1)).op (g _) hm).joint ((N • z) + 0)).comp_add_left (N • z) |>.congr ?_
  exact Freq.huge.pos.mono fun n => .of_forall fun w => by
    change vsynth _ _ = vsynth (A (slow N _) (y (slow N _))) _
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, slow, mul_add,
      smul_add, inv_mul_cancel_left₀ n.ne', inv_smul_smul₀ n.ne']

end Tempo

namespace Tempo

variable {X : Indices} {s : Hy (Sys I X)}

/-! ## Taylor at the working cutoff -/

lemma shave {p q : ℝ} (hp : 0 < p) (hq : 2*p ≤ q) (u : FSeq 3 I) :
    lpLow p (lpLow q u) = lpLow p u := by
  funext k
  simp only [lpLow_apply]
  by_cases c : lpLowSym p (freq k.1) = 0
  · rw [c, Complex.ofReal_zero, zero_mul, zero_mul]
  rw [lpLowSym_eq_one (by linarith only [hp, hq])
    ((lpLowSym_support hp c).le.trans hq), Complex.ofReal_one, one_mul]

lemma cut_tick [Freq] {K : Hy ℝ} (hK : Ev (N^3 ≤ K)) {u : Hy (FSeq 3 I)} (h : Active u) :
    Tick poly 4 (lpLow K u) (lpLow (N^2) (lpLow (N^2) u)) := by
  refine ⟨?_, ?_⟩
  · simpa using (((h.lpLow K) 4).mono subpow_le_poly).trans (Freq.tame.pow 4).1
  · have pk : Ev (0 < K) := (hK.and Freq.huge.pos).mono fun ⟨h, g⟩ => (pow_pos g _).trans_le h
    exact (((h.cap_cut 4).add ((h.lpLow _).cap_cut 4)).sub
      (h.high_cut pk (by fgrow [hK, Freq.huge.pos, Freq.large]) 4)).congr
        (.of_forall (by intro; abel))

variable [Fintype I]

lemma taylor [Freq] [Later] [QTAPI] {u : Hy (FSeq 3 I)}
    (hs : Coat paint s) (hu : Profile u) (hr : Ev (vflipConj u = u))
    {K : Hy ℝ} (hK : Ev (N^3 ≤ K)) (t : Hy ℝ) :
    RBall subpow.Little (vsob 0.9)
      (let J := lpLow (N^2)
       let v := J u
       J (s.gal K t u) - (s.src N t + s.lin N t v + s.q N t v v + s.c N t v v v)) N⁻¹ := by
  let A : Hy (FOp 3 I I) := lpLow (N^2)
  let z : Hy (FSeq 3 I) := A (A u)
  have o : StdOp subpow 0 A := .lpLow (by fgrow [Freq.huge.one_lt])
  have hz : Profile z := profile_op (profile_op hu o) o
  have rz : Ev (vflipConj z = z) := hr.mono fun e => by simp only [z, A, vflipConj_lpLow, e]
  have punch := hs.tick_F (t := t) (t' := t)
    (.of_tiny (by simp only [sub_self]; exact Tiny.zero)) (cut_tick hK hu.active)
  have step := (Stability.post punch.little 0.9).tiny_little subpow_le_poly Freq.tame.inv
  have rem := ((rem_at hs hz t).timelinePrice).via_lpLow (N^2)
  have lil : RBall subpow.Little (vsob 0.9) (A (s.rem t z)) N⁻¹ :=
    let ⟨_, r, h⟩ := rem
    ⟨_, r, .inr (by fgrow [h, Freq.huge.pos, Freq.large])⟩
  refine (step.add lil).congr ?_
  filter_upwards [hK, Freq.huge.const_lt 2, hs.taylor_nice hz.active.fits rz t] with _ h n e
  have big : 2*N^2 ≤ K := (mul_le_mul_of_nonneg_right n.le (sq_nonneg N)).trans
    (by rw [← pow_succ']; exact h)
  dsimp only [z, A] at e ⊢
  rw [Sys.gal, Sys.src, Sys.lin_apply, Sys.q_apply, Sys.c_apply,
    shave (pow_pos (by linarith only [n]) _) big, e, map_sub]
  simp only [map_add]
  rw [← sub_sub, sub_add_cancel]

/-! ## Picard extension from the slab

Stay in blown-up time: the slab is [0, N]. We'll cut the rhs off
outside the unit enlargement.
-/

variable {k : ℕ}
open Real (smoothTransition)
open Real.smoothTransition (zero_of_nonpos one_of_one_le)

def θ (n t : ℝ) :=
  smoothTransition (1+t) - smoothTransition (-n+t)

lemma θ_inside {n t : ℝ} (h : t ∈ Icc 0 n) : θ n t = 1 := by
  rw [θ, one_of_one_le (by linarith only [h.1]), zero_of_nonpos (by linarith only [h.2]), sub_zero]

lemma θ_out {n t : ℝ} (hn : 0 ≤ n) (h : t ≤ -1 ∨ n+1 ≤ t) : θ n t = 0 := by
  rcases h with h|h
  · rw [θ, zero_of_nonpos (by linarith), zero_of_nonpos (by linarith), sub_self]
  · rw [θ, one_of_one_le (by linarith), one_of_one_le (by linarith), sub_self]

lemma scalar_fields [Freq] {g : Hy (ℝ → ℝ)} (h : ∀ t : Hy ℝ, AllJetAt subpow 1 g t) :
    Fields 0 k (fun t _ => g t) := by
  induction k generalizing g with
  | zero => exact DChain.base fun t => .const _ (by simpa only [Real.rpow_zero] using (h t).val)
  | succ k ih =>
    refine DChain.succ (fun t => .const _ (by simpa only [Real.rpow_zero] using (h t).val)) ?_
      (ih (fun t => (h t).fderiv.map (ContinuousLinearMap.apply ℝ ℝ (1:ℝ))))
    exact ev_forall.mpr fun t => ((h t) 1).cd.mono fun cd _ =>
      (cd.differentiableAt (by simp)).hasFDerivAt.hasDerivAt

lemma θ_fields [Freq] : Fields 0 k (fun t _ => θ N t) := by
  have h (t : Hy ℝ) : AllJetAt subpow 1 smoothTransition t := by
    by_cases a : Ev (t < 0)
    · exact (AllJetAt.const (.const ‖(0:ℝ)‖)).congr (a.mono fun p =>
        (gt_mem_nhds p).mono fun _ h => zero_of_nonpos h.le)
    by_cases b : Ev (1 < t)
    · exact (AllJetAt.const (.const ‖(1:ℝ)‖)).congr (b.mono fun p =>
        (lt_mem_nhds p).mono fun _ h => one_of_one_le h.le)
    exact .of_compact isCompact_Icc (fun _ _ => Real.smoothTransition.contDiff.contDiffAt)
      (((ev_not.mpr a).and (ev_not.mpr b)).mono fun ⟨p, q⟩ => ⟨le_of_not_gt p, le_of_not_gt q⟩)
  exact scalar_fields fun _ =>
    ((h _).comp_add_left 1).sub ((h _).comp_add_left (-N))

variable {u v w : Hy (ℝ → FSeq 3 I)}

def base (n : ℝ) (u : ℝ → FSeq 3 I) (t : ℝ) := u (slow n t)

def rhs (n : ℝ) (s : Sys I X) (v : ℝ → FSeq 3 I) (t : ℝ) :=
  θ n t • n⁻¹ • s.F (slow n t) (v t)

abbrev realPath (u : ℝ → FSeq 3 I) := ∀ t, vflipConj (u t) = u t

def Out (n : ℝ) (u v : ℝ → FSeq 3 I) :=
  EqOn v (base n u) (Icc 0 n) ∧ Continuous v ∧ realPath v

section
omit [Fintype I]

lemma primitive {x : ℝ → FSeq 3 I} {a : FSeq 3 I}
    (hx : Continuous x) (hr : realPath x) (ha : vflipConj a = a) :
    ∃ y, PathDerivOn univ y x ∧ realPath y ∧ y 0 = a := by
  let y (t : ℝ) (i) := a i + ∫ t in (0:ℝ)..t, x t i
  have y0 : y 0 = a := funext fun _ => by simp only [y, intervalIntegral.integral_same, add_zero]
  have d : PathDerivOn univ y x := fun i t _ =>
    ((((continuous_apply i).comp hx).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _)
      |>.hasDerivWithinAt
  refine ⟨y, d, fun t => ?_, y0⟩
  have d' : PathDerivOn univ (fun t => vflipConj (y t)) (fun t => vflipConj (x t)) :=
    fun i t ht => Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t (d _ t ht)
  have e := (d'.sub d).eq_of_zero convex_univ (mem_univ t) (mem_univ 0) fun t _ =>
    sub_eq_zero.mpr (hr t)
  simp only [Pi.sub_apply, y0, ha, sub_self, sub_eq_zero] at e
  exact e

lemma slow_maps {n : ℝ} (hn : 0 < n) : MapsTo (slow n) (Icc 0 n) (Icc 0 1) :=
  fun _ h => ⟨mul_nonneg (inv_nonneg.mpr hn.le) h.1, (inv_mul_le_iff₀ hn).mpr (by simpa using h.2)⟩

variable {n : ℝ} {u v : ℝ → FSeq 3 I} {s : Sys I X}

lemma slab_step (hn : 0 < n) (hs : GalData s)
    (hu : PathDerivOn (Icc 0 1) u (fun t => s.F t (u t)))
    (h : Out n u v) (fits : FitsOn univ (vsob 20) v) :
    ∃ w, Out n u w ∧ PathDerivOn univ w (rhs n s v) := by
  obtain ⟨r, hr⟩ := fits
  have f := (hs.F r).comp_continuous
    (((continuous_const.mul continuous_id) : Continuous (slow n)).prodMk h.2.1)
    (fun t => hr t trivial)
  have c : Continuous (θ n) :=
    (Real.smoothTransition.continuous.comp (continuous_const.add continuous_id)).sub
      (Real.smoothTransition.continuous.comp (continuous_const.add continuous_id))
  have c : Continuous (rhs n s v) := c.smul (f.const_smul n⁻¹)
  have r : realPath (rhs n s v) :=
    fun t => by rw [rhs, map_smul, map_smul, hs.flip_F, h.2.2 t]
  obtain ⟨w, d, r, e⟩ := primitive c r (h.2.2 0)
  refine ⟨w, ⟨?_, continuousOn_univ.mp d.continuousOn, r⟩, d⟩
  have db : PathDerivOn (Icc 0 n) (base n u) (fun t => n⁻¹ • s.F (slow n t) (base n u t)) :=
    fun i t ht => (hu i _ (slow_maps hn ht)).scomp t (slow_deriv n t).hasDerivWithinAt (slow_maps hn)
  have h0 := left_mem_Icc.mpr hn.le
  intro t ht
  refine sub_eq_zero.mp (((d.mono (subset_univ _)).sub db).eq_of_zero (convex_Icc ..) ht h0
    (fun t ht => sub_eq_zero.mpr (by rw [rhs, θ_inside ht, one_smul, h.1 ht]))
    |>.trans (sub_eq_zero.mpr (e.trans (h.1 h0))))

lemma nearby {w : ℝ → FSeq 3 I} (hn : 0 ≤ n) (d : PathDerivOn univ w (rhs n s v)) (t : ℝ) :
    ∃ a b, a ∈ Icc 0 n ∧ |b-a| ≤ 1 ∧ w t = w b := by
  have l := left_mem_Icc.mpr hn
  have r := right_mem_Icc.mpr hn
  by_cases h : t ≤ -1
  · refine ⟨0, -1, l, by simp, (d.mono (subset_univ _)).eq_of_zero (convex_Iic _)
      (mem_Iic.mpr h) (mem_Iic.mpr le_rfl) ?_⟩
    exact fun t ht => by rw [rhs, θ_out hn (.inl ht), zero_smul]
  by_cases j : n+1 ≤ t
  · refine ⟨n, n+1, r, by simp, (d.mono (subset_univ _)).eq_of_zero (convex_Ici _)
      (mem_Ici.mpr j) (mem_Ici.mpr le_rfl) ?_⟩
    exact fun t ht => by rw [rhs, θ_out hn (.inr ht), zero_smul]
  rcases le_total t 0 with h'|h'
  · exact ⟨0, t, l, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩
  rcases le_total n t with g|g
  · exact ⟨n, t, r, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩
  exact ⟨t, t, ⟨h', g⟩, by simp, rfl⟩

end

variable [Freq] {a b : Hy ℝ}

lemma mean {x x' : Hy (ℝ → ℂ)} {r : Hy ℝ} (d : Ev (∀ t, HasDerivAt x (x' t) t))
    (h : ∀ t : Hy ℝ, ‖x' t‖ ≲ₛ r) (hab : Ev (|b-a| ≤ 1)) : ‖x b-x a‖ ≲ₛ r := by
  obtain ⟨C, hc, p, h⟩ := GRel.uniform (R := subpow.Bound) (fun _ => True)
    (fun t => ‖x' t‖) (fun _ => r) (fun t _ => h t)
  have : C * |r| ≲ₛ r := by simpa only [one_mul] using hc.mul (Budget.Bound.refl r).abs
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) this
  filter_upwards [d, h, p, hab] with _ d h p l
  exact (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (d t).hasDerivWithinAt) (fun t _ => (le_abs_self _).trans (h t trivial))
    trivial trivial).trans (mul_le_of_le_one_right (by positivity) l)

section
variable [Later] [QTAPI] {σ : ℝ} (hσ : 0 ≤ σ ∧ σ ≤ 1)
include hσ

lemma order_mean (d : Ev (PathDerivOn univ w v)) (h : ∀ t : Hy ℝ, Order σ (v t))
    (hab : Ev (|b-a| ≤ 1)) : Order σ (w b-w a) := by
  have one : b-a ≲ₛ 1 := .of_abs_le (by simpa)
  refine ⟨fun j => (Timeline.ball_mean d (fun t => (h t).1 j) b a).trans ?_, fun p hp => ?_⟩
  · simpa only [mul_one] using (Budget.Bound.refl (N^j)).mul one
  refine ⟨hp.one_le.mono (fun p => (supported_lpBand p _).finSupp (finite_ann ..)), fun x i => ?_⟩
  have g := Strong.base hσ.1 h
  have band := g.op (.const (.lpBand (.of_le (.of_forall zero_le_one) hp.one_le))) (neg_nonpos.mpr hσ.1)
  have d' : Ev (PathDerivOn univ (fun t => lpBand p (w t)) (fun t => lpBand p (v t))) :=
    d.mono fun d i t ht => by
      simp only [lpBand_apply]
      exact (d i t ht).const_mul _
  simp only [map_sub, Pi.sub_apply]
  exact mean (x := fun t => vsynth (lpBand p (w t)) x i)
    (x' := fun t => vsynth (lpBand p (v t)) x i)
    ((Tracks.synthDeriv band.head d').mono fun d t => hasDerivAt_pi.mp (d t x) i)
    (fun t => ((h t).2 p hp).at_x x i) hab

lemma rhs_strong (hs : Coat paint s) (h : Strong σ k v) (hr : Ev (realPath v)) :
    Strong σ k (rhs N s v) := by
  have m := (h.rhs hσ hs hr).scale (b := -σ) (c := N⁻¹)
    (by rw [show -σ - (1-σ) = -1 by ring]; exact .of_ev_eq (.of_forall (Real.rpow_neg_one _).symm))
  refine ((m.times θ_fields).mono (by norm_num)).congr (.of_forall (funext fun t => ?_))
  simp only [rhs, LinearMap.map_smul_of_tower, Pi.smul_apply]

abbrev solves (s : Sys I X) (u : ℝ → FSeq 3 I) :=
  PathDerivOn (Icc 0 1) u (fun t => s.F t (u t))

lemma iterate (hs : Coat paint s) (hu : Ev (solves s u)) (o : Ev (Out N u v)) (h : Strong σ k v) :
    ∃ w : Hy (ℝ → FSeq 3 I), Ev (Out N u w) ∧ Strong σ (k+1) w := by
  have n := Freq.huge.pos
  have f : Ev (FitsOn univ (vsob 20) v) :=
    Timeline.fits (fun t => by exact_mod_cast (h.order hσ.1 t).1 20)
  have new : Ev (∃ w, Out N u w ∧ PathDerivOn univ w (rhs N s v)) := by
    filter_upwards [n, Stability.data hs, hu, o, f] with _ n hs d o f using slab_step n hs d o f
  simp only [ev_exists, ev_and] at new
  obtain ⟨w, ow, d⟩ := new
  have p := rhs_strong hσ hs h (o.mono fun o => o.2.2)
  refine ⟨w, ow, DChain.succ (fun t => ?_) (d.mono (fun d => d.weight _)) p⟩
  have near := (n.and d).mono fun ⟨n, d⟩ => nearby n.le d t
  simp only [ev_exists, ev_and] at near
  obtain ⟨a, b, ha, hab, e⟩ := near
  have span := (order_iff hσ.1).mp (order_mean hσ d (p.order hσ.1) hab)
  refine (span.add (DChain.head h a)).congr ?_
  filter_upwards [e, ow, o, ha] with _ e ow o ha
  rw [e, ow.1 ha, o.1 ha, ← map_add, sub_add_cancel]

lemma extend_each (hs : Coat paint s) (hu : Ev (solves s u))
    (hr : Ev (∀ t ∈ Icc (0 : ℝ) 1, vflipConj (u t) = u t))
    (ho : ∀ t : Hy ℝ, Ev (t ∈ Icc (0 : ℝ) 1) → Order σ (u t)) (k : ℕ) :
    ∃ v : Hy (ℝ → FSeq 3 I), Ev (Out N u v) ∧ Strong σ k v := by
  induction k with
  | zero =>
    let tap : Hy (ℝ → Icc (0:ℝ) 1) := fun t => projIcc _ _ zero_le_one (slow N t)
    refine ⟨fun t => u (tap t), ?_, Strong.base hσ.1 fun t =>
      ho (tap t) (.of_forall (tap t).2)⟩
    filter_upwards [Freq.huge.pos, hu, hr] with _ n d r
    have c : Continuous tap := continuous_projIcc.comp (continuous_const.mul continuous_id)
    refine ⟨fun t ht => ?_, (continuousOn_iff_continuous_domRestrict.mp d.continuousOn).comp c,
      fun t => r _ (tap t).2⟩
    simp only [base, tap, projIcc_of_mem _ (slow_maps n ht)]
  | succ k ih =>
    obtain ⟨_, o, h⟩ := ih
    exact iterate hσ hs hu o h

end

end Tempo

/-! ## The canonical extension -/

namespace Tempo
open scoped Ultra.Grow

open scoped ContDiff
local notation "Z" => ℝ × V 3

-- Wrapped extension, on blown-up time vs. original time.

def zipped (n : ℝ) (u : ℝ → FSeq 3 I) := wrap n (base n u)

def carry (n : ℝ) (u : ℝ → FSeq 3 I) (t : ℝ) := zipped n u (n*t)

lemma base_carry {n : ℝ} (hn : 0 < n) (u : ℝ → FSeq 3 I) :
    base n (carry n u) = zipped n u :=
  funext fun t => by rw [base, carry, slow, mul_inv_cancel_left₀ hn.ne']

lemma carry_inside {n : ℝ} (hn : 0 < n) (u : ℝ → FSeq 3 I) :
    EqOn (carry n u) u (Icc 0 1) := by
  intro t ht
  refine (wrap_inside _ ⟨mul_nonneg hn.le ht.1, mul_le_of_le_one_right hn.le ht.2⟩).trans ?_
  rw [base, slow, inv_mul_cancel_left₀ hn.ne']

def recover (y : ℝ → FSeq 3 I) : Prop :=
  ∀ t, vanalyze (vsynth (y t)) = y t

lemma recover_wrap {y : ℝ → FSeq 3 I} (h : recover y) (n : ℝ) : recover (wrap n y) :=
  fun t => (map_wrap ((vanalyze ∘ₗ vsynth).restrictScalars ℝ) y t).trans
    (congrArg (fun z => wrap n z t) (funext h))

lemma synth_wrap (n : ℝ) (y : ℝ → FSeq 3 I) (t : ℝ) (x : V 3) :
    vsynth (wrap n y t) x = wrap n (fun s => vsynth (y s) x) t :=
  map_wrap ((LinearMap.proj x ∘ₗ vsynth).restrictScalars ℝ) y t

variable [Fintype I] [Seeley.Theory] {X : Indices} {k : ℕ}

section
variable [Freq] [Later] [QTAPI] {s : Hy (Sys I X)}
  {u y : Hy (ℝ → FSeq 3 I)}

omit [Later] [QTAPI] [Seeley.Theory] in
lemma Tracks.recovers {a : ℝ} (h : Tracks a k y) : Ev (recover y) :=
  ev_forall.mpr fun t => (h.head t).nice.vanalyze_vsynth

-- For each k, the Picard output serves as input witness to
-- certify the Seeley output's joint bound. Convert back to
-- tracks to readily bound even time-dependent operators on it.

lemma carried (hs : Coat paint s) (hu : Solution s u) :
    Ev (EqOn (carry N u) u (Icc 0 1)) ∧ RegularSolution s (carry N u) := by
  have inside := Freq.huge.pos.mono fun n => carry_inside n u
  have wrap_eq (k : ℕ) : ∃ y : Hy (ℝ → FSeq 3 I), Strong 1 k y ∧
      Ev (realPath y ∧ zipped N u = wrap N y) := by
    obtain ⟨y, o, g⟩ := extend_each ⟨zero_le_one, le_rfl⟩ hs hu.deriv hu.real
      (fun t m => profile_iff.mp (hu.profile t m)) k
    exact ⟨y, g, (o.and Freq.huge.one_lt).mono fun ⟨o, n⟩ =>
      ⟨o.2.2, wrap_congr n.le o.1.symm⟩⟩
  have pot_eq (k : ℕ) : ∃ y : Hy (ℝ → FSeq 3 I), Tracks (-1) k y ∧
      Ev ((fun t => potential 1 (zipped N u t)) = wrap N y) := by
    obtain ⟨y, g, p⟩ := wrap_eq k
    exact ⟨_, g, p.mono fun ⟨_, e⟩ => by
      rw [e]
      exact funext (map_wrap ((potential 1).restrictScalars ℝ) y)⟩
  have all (k : ℕ) : Strong 1 k (zipped N u) := by
    apply track_of_joint
    · intro j z
      obtain ⟨y, g, e⟩ := pot_eq (j+1)
      refine (jet_wrap g.joint N z).congr (e.mono fun e => .of_forall fun v => ?_)
      rw [e, zoom, synth_wrap]
      rfl
    · obtain ⟨y, g, e⟩ := pot_eq 0
      exact (e.and g.recovers).mono fun ⟨e, r⟩ =>
        show recover _ by rw [e]; exact recover_wrap r N
  have same (k) : Strong 1 k (base N (carry N u)) :=
    Tracks.congr (all k) (Freq.huge.pos.mono fun n => by beta_reduce; rw [base_carry n])
  refine ⟨inside, hu.congrOn inside, fun hm g => strong_jet same g hm,
    fun t => profile_iff.mpr ((all 0).order zero_le_one (N*t)), ?_⟩
  obtain ⟨y, _, p⟩ := wrap_eq 0
  exact p.mono fun ⟨r, e⟩ t => by
    rw [carry, e, map_wrap, funext r]

end

/-! ## Genuine smoothness -/

structure Glides (k : ℕ) (u : ℝ → FSeq 3 I) : Prop where
  r : recover u
  cd : ContDiff ℝ k (fun z : Z => vsynth (u z.1) z.2)

section

variable {u : ℝ → FSeq 3 I}

omit [Seeley.Theory] in
lemma Glides.comp (h : Glides k u) {g : ℝ → ℝ} (c : ContDiff ℝ k g) :
    Glides k (fun t => u (g t)) :=
  ⟨fun _ => h.r _, h.cd.comp ((c.comp contDiff_fst).prodMk contDiff_snd)⟩

lemma Glides.wraps (h : Glides k u) (n : ℝ) : Glides k (wrap n u) :=
  ⟨recover_wrap h.r n, by
    simp only [synth_wrap]
    exact cd_wrap h.cd n⟩

omit [Seeley.Theory] in
lemma smooth (h : ∀ k, Glides k u) (v : ∃ R : ℝ, ∀ t, R < |t| → u t = 0) : PathSmooth u := by
  have cd := contDiff_infty.mpr (fun k => (h k).cd)
  refine ⟨fun t s => ?_, cd, v⟩
  rw [← (h 0).r t]
  exact fits_vanalyze_smooth (tper_vsynth _)
    (cd.comp (contDiff_const.prodMk contDiff_id)) s

end

variable [QTAPI]

section
variable [Freq] [Later]

omit [Seeley.Theory] in
lemma Tracks.glides {a : ℝ} {y : Hy (ℝ → FSeq 3 I)} (h : Tracks a (k+1) y) :
    Ev (Glides k y) := by
  have cd : Ev (∀ z, ContDiffAt ℝ k (zoom N y) z) :=
    ev_forall.mpr fun z => (h.joint z).cd
  filter_upwards [cd, h.recovers, Freq.huge.pos] with _ c r n
  refine ⟨r, ?_⟩
  simpa only [Function.comp_def, zoom, inv_smul_smul₀ n.ne'] using
    (contDiff_iff_contDiffAt.mpr c).comp
      (contDiff_fst.prodMk (contDiff_snd.const_smul N))

-- Qualitative result in the original (standard) variables. Here
-- select any auxiliary high frequency, and use σ = 0 to avoid
-- smallness requirements on the original solution. Picard then gives
-- extension to each order k. No bounds needed: through Seeley extension
-- at any standard scale get ordinary C^∞.

lemma honest {s : Sys I X} (hs : Coat paint s)
    {u : ℝ → FSeq 3 I} (hu : solves s u)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, vflipConj (u t) = u t)
    (hf : ∀ j : ℕ, FitsOn (Icc 0 1) (vsob j) u)
    {m : ℝ} (hm : 1 ≤ m) :
    PathSmooth (carry m u) := by
  have pos := zero_lt_one.trans_le hm
  refine smooth (fun k => ?_) ⟨2, fun t h => wrap_far hm _ ?_⟩
  · have o (t : Hy ℝ) (ht : Ev (t ∈ Icc (0 : ℝ) 1)) : Order 0 (u t) := by
      refine (of_source fun s => ?_).order
      obtain ⟨C, h⟩ := hf ⌈s⌉₊
      exact (show OBall sharp (vsob ⌈s⌉₊) (u t) 1 from
        ⟨C, ht.mono (fun h' => h _ h'), .const _⟩).vsob_weak (Nat.le_ceil _)
    obtain ⟨y, out, g⟩ := extend_each ⟨le_rfl, zero_le_one⟩ hs
      (u := u) (ev_const.mpr hu) (ev_const.mpr hr) o (k+1)
    have t : Tracks 0 (k+1) y := g.op (.const .id) (by simp)
    apply ev_const.mp
    filter_upwards [out, t.glides, Freq.huge.pos] with _ out gl n
    let v : ℝ → FSeq 3 I := fun t => y (N*(slow m t))
    have gv : Glides k v := gl.comp (contDiff_const.mul (contDiff_const.mul contDiff_id))
    have e : zipped m u = wrap m v :=
      wrap_congr hm fun t ht =>
        have a := slow_maps pos ht
        ((out.1 (show N*slow m t ∈ Icc 0 N from
          ⟨mul_nonneg n.le a.1, mul_le_of_le_one_right n.le a.2⟩)).trans
          (by rw [base, base, slow, inv_mul_cancel_left₀ n.ne'])).symm
    unfold carry
    rw [e]
    exact (gv.wraps m).comp (contDiff_const.mul contDiff_id)
  · rw [abs_mul, abs_of_pos pos]
    exact (by linarith only [hm] : m+1 ≤ m*2).trans_lt (mul_lt_mul_of_pos_left h pos)

end
omit [Seeley.Theory]
open Filter Topology

omit [QTAPI] in
lemma of_smooth [Freq] {u : ℝ → FSeq 3 I} (h : PathSmooth u) :
    Tracks 0 k u := by
  let f : Z → Arr I := fun z => vsynth (u z.1) z.2
  have jet (z : Hy Z) : AllJetAt subpow 1 f z := by
    obtain ⟨R, hR⟩ := h.vanish
    by_cases hz : Ev (R < |z.1|)
    · exact AllJetAt.zero.congr (hz.mono fun hz =>
        ((continuous_fst.abs.tendsto z).eventually (lt_mem_nhds hz)).mono fun x hx => by
          change vsynth (u x.1) x.2 = 0
          rw [hR _ hx, map_zero, Pi.zero_apply])
    obtain ⟨k, g⟩ := ev_exists.mp (.of_forall (exists_grid_Icc 0 z.2))
    let w : Hy Z := (0, grid k)
    have j : AllJetAt subpow 1 f (w + z) :=
      .of_compact (isCompact_Icc.prod isCompact_Icc) (fun _ _ => h.cd.contDiffAt)
        (((ev_not.mpr hz).and g).mono fun ⟨n, m⟩ => by
          simp only [w, mem_prod, Prod.fst_add, Prod.snd_add, zero_add]
          exact ⟨abs_le.mp (not_lt.mp n), add_comm _ z.2 ▸ m⟩)
    refine (j.comp_add_left w).congr (.of_forall (.of_forall fun x => ?_))
    simp only [f, w, Prod.fst_add, Prod.snd_add, zero_add, add_comm _ x.2,
      (tper_vsynth _).add_grid]
  refine track_of_joint (fun l z => ?_) (ev_forall.mpr fun t => ?_)
  · have sh : ShiftJet subpow (fun z : Z => (z.1, N⁻¹ • z.2)) z :=
      .prodMk (.fst .id) (.csmul (.snd .id) (by fgrow [Freq.huge.one_lt]))
    rw [show (fun [UIdx] => (N^(0:ℝ))) = (1 : Hy ℝ) by funext; exact Real.rpow_zero _]
    exact sh.post (jet _) l
  · exact NiceSeq.vanalyze_vsynth (fun s => .of_forall (h.rapid _ _))

lemma smooth_op [Fintype J] {m : ℝ} {u : ℝ → FSeq 3 I} {A : ℝ → FOp 3 I J}
    (hu : PathSmooth u) (hA : ∀ k, OpSmooth m k A paint) :
    PathSmooth (fun t => A t (u t)) := by
  obtain ⟨x, l, p⟩ := sharp.exists_eps
  have g : Huge 2 x⁻¹ :=
    (sharp_huge_iff (p.mono fun h => (inv_pos.mpr h).le)).mp (by ugrow [l, p])
  let : Freq := ⟨_, g.of_level (by decide)⟩
  let : Later := ⟨g⟩
  refine smooth (fun k => ?_) ?_
  · exact ev_const.mp ((of_smooth hu).op ((hA (k+1)).mono_order (le_max_left m 0))
      (le_max_right ..)).glides
  · obtain ⟨R, h⟩ := hu.vanish
    exact ⟨R, fun t ht => by rw [h t ht, map_zero]⟩

end Tempo

public theorem mkRegularity [QTAPI] [Seeley.Theory] : RegularityAPI where
  taylor := Tempo.taylor
  extend hs hu := ⟨_, Tempo.carried hs hu⟩
  extend_full hs hu hf := by
    have c := Tempo.carried hs hu
    refine ⟨_, c.1, c.2, ?_⟩
    filter_upwards [hu.deriv, hu.real, hf, Freq.huge.one_lt] with _ d r f n
    exact Tempo.honest hs d r f n.le
  op := Tempo.smooth_op

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.mkRegularity

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
