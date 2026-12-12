module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ChartDerivativeOps
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Analytic.Order

/-!
# Lowering operators detect Taylor coefficients

Scalar observations closed under extensionRankBound (possibly vanishing multiple of
derivative) and a lowering operator solving
`spoke * lower v = op^(r+1) v`. Given vanishing at a point, this propagates
along coordinate lines; indeed the lowering operator strictly decreases
finite order along the relevant line.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Set Filter Topology
open AG
variable {S : Type} {P : S → Prop}

private lemma order_step {x : ℂ} {f : S → ℂ → ℂ} (op low : S → S)
    (ho : ∀ v, P v → P (op v)) (hl : ∀ v, P v → P (low v))
    {a} (ha : AnalyticAt ℂ a x) (ha' : analyticOrderAt a x ≤ 1)
    (r : ℕ) (hf : ∀ v, P v → AnalyticAt ℂ (f v) x)
    (he : ∀ v, P v → f (op v) =ᶠ[𝓝 x] a * deriv (f v))
    (he' : ∀ v, P v → a * f (low v) =ᶠ[𝓝 x] f (op^[r+1] v))
    (hx : ∀ v, P v → f v x = 0) :
    ∀ v, P v → f v =ᶠ[𝓝 x] 0 := by
  have o v hv := (analyticOrderAt_congr (he v hv)).trans
    (analyticOrderAt_mul ha (hf v hv).deriv)
  have d v (hv : P v) : analyticOrderAt (deriv (f v)) x + 1 = analyticOrderAt (f v) x := by
    simpa only [hx v hv,sub_zero] using (hf v hv).analyticOrderAt_deriv_add_one
  have it v (hv : P v) (n) : P (op^[n] v) ∧
      analyticOrderAt (f (op^[n] v)) x ≤ analyticOrderAt (f v) x := by
    induction n with
    | zero => exact ⟨hv,le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ho _ ih.1, le_trans ?_ ih.2⟩
      rw [o _ ih.1, ← d _ ih.1, add_comm _ 1]
      exact add_le_add ha' le_rfl
  intro v hv
  apply analyticOrderAt_eq_top.mp
  apply ENat.eq_top_iff_forall_ge.mpr
  intro n
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    obtain ⟨hw,le⟩ := it v hv r
    apply le_trans _ le
    have e := analyticOrderAt_congr (he' v hv)
    rw [analyticOrderAt_mul ha (hf _ (hl v hv)),Function.iterate_succ_apply',o _ hw] at e
    have c := ENat.add_right_injective_of_ne_top
      (ha'.trans_lt (by simp)).ne e
    rw [Nat.cast_succ, ← d _ hw, ← c]
    exact add_le_add (ih _ (hl v hv)) le_rfl

variable {I : Type} [Fintype I] [DecidableEq I]
open Metric Function

private lemma move_axes {x : I → ℂ} {W : (I → ℂ) → Prop}
    {δ : ℝ} (d : 0 < δ) (hx : W x)
    (h : ∀ y ∈ ball x δ, W y → ∀ i, ∀ t ∈ ball (x i) δ, W (update y i t)) :
    ∀ᶠ y in 𝓝 x, W y := by
  rw [ball_pi x d] at h
  filter_upwards [(ball_pi x d) ▸ ball_mem_nhds x d] with y hy
  suffices ∀ J : Finset I, W (fun i => if i ∈ J then y i else x i) from
    by simpa using this Finset.univ
  intro J
  induction J using Finset.induction_on with
  | empty => simpa
  | @insert i J _ ih =>
    have m j : (if j ∈ J then y j else x j) ∈ ball (x j) δ := by
      split_ifs
      · exact hy _ (mem_univ _)
      · exact mem_ball_self d
    convert h _ (fun j _ => m j) ih i (y i) (hy _ (mem_univ _)) using 1
    ext j
    by_cases e : j = i <;> simp [e]

variable {X : Type} [TopologicalSpace X] [Plots X] {x : X}
  {z : X → I → ℂ} {f : S → X → ℂ}

lemma propagate (hz : HolIsoAt z x) (b : Finset I)
    (op low : I → S → S) (r : ℕ)
    (ho : ∀ i v, P v → P (op i v))
    (hl : ∀ i v, P v → P (low i v))
    (hf : ∀ᶠ y in 𝓝 x, ∀ v, P v → HolAt (f v) y ∧ ∀ i,
      f (op i v) y = wheel z b i (f v) y ∧
      spoke b i (z y) * f (low i v) y = f ((op i)^[r+1] v) y)
    (hx : ∀ v, P v → f v x = 0) :
    ∀ᶠ y in 𝓝 x, ∀ v, P v → f v y = 0 := by
  let l := localInv z x
  obtain ⟨δ,d,k⟩ := Metric.mem_nhds_iff.mp
    ((holIsoAt_localInv hz).holAt.eventually.and ((localInv_right hz).and
      ((tendsto_localInv hz).eventually (hz.eventually.and hf))))
  let W y := ∀ v, P v → f v (l y) = 0
  suffices ∀ᶠ y in 𝓝 (z x), W y by
    filter_upwards [hz.holAt.continuousAt.eventually this,localInv_left hz]
      with y hy ey v hv
    rw [← show l (z y) = y from ey]
    exact hy v hv
  refine move_axes d (by simpa [W,l,localInv_apply hz]) ?_
  intro y hy wy i t ht
  let c := l ∘ update y i
  let a (s : ℂ) := if i ∈ b then s else 1
  rw [ball_pi _ d] at hy
  have hi : y i ∈ ball (z x i) δ := hy _ (mem_univ _)
  have m {s} (hs : s ∈ ball (z x i) δ) : update y i s ∈ ball (z x) δ := by
    rw [ball_pi _ d]
    intro j _
    by_cases h : j = i
    · simpa [h]
    · simpa [h] using hy _ (mem_univ j)
  have hc {s} (hs : s ∈ ball (z x i) δ) : HolAt c s :=
    (k (m hs)).1.comp <| by
      apply RegAt.pi
      intro j
      by_cases h : j = i
      · simp only [h,update_self]; exact regAt_id
      · simp only [update_of_ne h]; exact regAt_const
  have za {s} (hs : s ∈ ball (z x i) δ) : z (c s) = update y i s :=
    (k (m hs)).2.1
  have ae {s} (hs : s ∈ ball (z x i) δ) : spoke b i (z (c s)) = a s := by
    simp only [spoke,za hs,update_self,a]
  have aa : AnalyticAt ℂ a (y i) := by
    unfold a
    split_ifs
    · exact analyticAt_id
    · exact analyticAt_const
  have ao : analyticOrderAt a (y i) ≤ 1 := by
    by_cases h : a (y i) = 0
    · unfold a at h ⊢
      split_ifs at h ⊢
      · rw [h]
        exact analyticOrderAt_id.le
      · simp at h
    · rw [analyticOrderAt_eq_zero.mpr (.inr h)]; exact zero_le
  have an v (hv : P v) : AnalyticOnNhd ℂ (f v ∘ c) (ball (z x i) δ) :=
    fun s hs => holAt_iff.mp ((show HolAt (f v) (c s) from ((k (m hs)).2.2.2 v hv).1).comp (hc hs))
  intro w hw
  refine (an w hw).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball ..).isPreconnected hi ?_ ht
  refine order_step _ _ (ho i) (hl i) aa ao r (fun v hv => an v hv _ hi) ?_ ?_ ?_ w hw
  · intro v hv
    filter_upwards [isOpen_ball.mem_nhds hi] with s hs
    obtain ⟨_,_,hz',hh⟩ := k (m hs)
    obtain ⟨h,e⟩ := hh v hv
    have D : HasDerivAt (fun t => z (c t)) (Pi.single i 1) s :=
      (hasDerivAt_update y i s).congr_of_eventuallyEq
        ((isOpen_ball.eventually_mem hs).mono fun _ hs => za hs)
    have E : deriv (f v ∘ c) s = ax z i (f v) (c s) :=
      (along' (c := c) hz' (hc hs) D h).deriv
    rw [Pi.mul_apply,E,← ae hs]
    exact (e i).1
  · intro v hv
    filter_upwards [isOpen_ball.mem_nhds hi] with s hs
    rw [Pi.mul_apply, ← ae hs]
    exact (((k (m hs)).2.2.2 v hv).2 i).2
  · intro v hv
    simpa [c] using wy v hv

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
