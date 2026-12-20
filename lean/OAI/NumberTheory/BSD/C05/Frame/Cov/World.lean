module
public import OAI.NumberTheory.BSD.C05.Gauss.Av

/-!
# Ultrafilter bookkeeping for the covariance computation

This file provides the scalar limit `Tail.lim` extended linearly,
and a small API for controlling random variables in L¹ along the limit.
Only values on sequences bounded along the ultrafilter are used for limit assertions.
-/

public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.GFrame.Cov
open Filter Topology MeasureTheory

structure Tail where
  u : Ultrafilter ℕ
  late : u.toFilter ≤ atTop

abbrev Tail.filter (t : Tail) := t.u.toFilter

theorem viaTail {f : ℕ → ℝ} {x : ℝ}
    (h : ∀ t : Tail, Tendsto f t.filter (𝓝 x)) : Tendsto f atTop (𝓝 x) :=
  (tendsto_iff_ultrafilter ..).mpr fun u hu => h ⟨u,hu⟩

namespace Tail
variable (t : Tail)

@[expose] def FiniteLim (f : ℕ → ℝ) : Prop := ∃ x, Tendsto f t.filter (𝓝 x)

private theorem exists_lim :
    ∃ L : (ℕ → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f t.filter (𝓝 x) → L f = x := by
  let S : Submodule ℝ (ℕ → ℝ) :=
    { carrier := {f | t.FiniteLim f}
      zero_mem' := ⟨0,tendsto_const_nhds⟩
      add_mem' := fun ⟨_,hf⟩ ⟨_,hg⟩ => ⟨_,hf.add hg⟩
      smul_mem' := fun c _ ⟨_,hf⟩ => ⟨_,hf.const_mul c⟩ }
  choose x hx using fun f : S => (show t.FiniteLim f.val from f.prop)
  let F : S →ₗ[ℝ] ℝ :=
    { toFun := x
      map_add' := fun a b => tendsto_nhds_unique (hx _) ((hx a).add (hx b))
      map_smul' := fun c a => tendsto_nhds_unique (hx _) ((hx a).const_mul c) }
  obtain ⟨L,hL⟩ := F.exists_extend
  exact ⟨L, fun f y hy =>
    (LinearMap.congr_fun hL ⟨f,y,hy⟩).trans (tendsto_nhds_unique (hx ⟨f,y,hy⟩) hy)⟩

def lim : (ℕ → ℝ) →ₗ[ℝ] ℝ := t.exists_lim.choose

variable {t} {f g : ℕ → ℝ}

theorem lim_eq {x} (h : Tendsto f t.filter (𝓝 x)) : t.lim f = x :=
  t.exists_lim.choose_spec _ _ h

theorem FiniteLim.tendsto (h : t.FiniteLim f) :
    Tendsto f t.filter (𝓝 (t.lim f)) :=
  let ⟨_,hx⟩ := h
  (lim_eq hx).symm ▸ hx

theorem finite_of_bounded {M} (h : ∀ᶠ n in t.filter, |f n| ≤ M) : t.FiniteLim f := by
  have hm : Set.Icc (-M) M ∈ t.u.map f := h.mono fun _ h => abs_le.mp h
  obtain ⟨x,-,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨x,hx⟩

theorem FiniteLim.of_abs_le (hg : t.FiniteLim g) (h : ∀ᶠ n in t.filter, |f n| ≤ g n) :
    t.FiniteLim f :=
  finite_of_bounded <| h.mp <| (hg.tendsto.eventually (ge_mem_nhds (lt_add_one _))).mono
    fun _ hk he => he.trans hk

end Tail

structure World (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] where
  t : Tail
  μ : ∀ n, Measure (Ω n)
  [prob : ∀ n, IsProbabilityMeasure (μ n)]

attribute [instance] World.prob

namespace World

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (W : World Ω)
abbrev RV (α : ℕ → Type*) := ∀ n, α n → ℝ

@[expose] def avg (X : RV Ω) (n : ℕ) := av (W.μ n) (X n)

@[expose] def lim (X : RV Ω) := W.t.lim (W.avg X)

@[expose] def IntVar (X : RV Ω) : Prop := ∀ n, Integrable (X n) (W.μ n)

theorem lim_add (X Y : RV Ω) :
    W.lim (fun n z => X n z + Y n z) = W.lim X + W.lim Y := by
  unfold lim; rw [← map_add]; congr; ext; simp [avg]

theorem lim_const_mul (c : ℝ) (X : RV Ω) :
    W.lim (fun n z => c * X n z) = c * W.lim X := by
  unfold lim; rw [← smul_eq_mul, ← map_smul]; congr; ext; simp [avg]

@[expose]
def limLinear : RV Ω →ₗ[ℝ] ℝ where
  toFun := W.lim
  map_add' := W.lim_add
  map_smul' := W.lim_const_mul

theorem lim_sub (X Y : RV Ω) :
    W.lim (fun n z => X n z - Y n z) = W.lim X - W.lim Y :=
  map_sub W.limLinear X Y

theorem lim_mul_const (X : RV Ω) (c : ℝ) :
    W.lim (fun n z => X n z * c) = W.lim X * c := by
  simp only [mul_comm _ c, lim_const_mul]

theorem lim_div_const (X : RV Ω) (c : ℝ) :
    W.lim (fun n z => X n z / c) = W.lim X / c := by
  simp only [div_eq_mul_inv, lim_mul_const]

theorem lim_const (c : ℝ) : W.lim (fun _ _ => c) = c := by
  refine Tail.lim_eq ?_
  unfold avg; simp_rw [av_const]
  exact tendsto_const_nhds

theorem avg_add (X Y : RV Ω) :
    W.avg (fun n z => X n z + Y n z) = fun n => W.avg X n + W.avg Y n := by
  ext; simp [avg]

theorem avg_const_mul (c : ℝ) (X : RV Ω) :
    W.avg (fun n z => c * X n z) = fun n => c * W.avg X n := by
  ext; simp [avg]

variable {W} {X Y : RV Ω}

theorem avg_mono (hx : W.IntVar X) (hy : W.IntVar Y) (h : ∀ n z, X n z ≤ Y n z)
    (n : ℕ) : W.avg X n ≤ W.avg Y n := by
  unfold avg; rw [av_eq (hx n), av_eq (hy n)]
  exact integral_mono (hx n) (hy n) (h n)

theorem lim_congr (h : ∀ n z, X n z = Y n z) : W.lim X = W.lim Y :=
  congrArg _ (funext fun _ => funext (h _))

variable (W)

/-- L¹-boundedness (with a flag for upgrading to convergence to zero),
via an integrable envelope. -/
@[expose] def Control (small : Prop) (X : RV Ω) : Prop :=
  ∃ M, W.IntVar M ∧ (∀ n z, |X n z| ≤ M n z) ∧
    ∃ r, Tendsto (W.avg M) W.t.filter (𝓝 r) ∧ (small → r = 0)

abbrev Tiny := W.Control True
abbrev Fair := W.Control False
abbrev Tiny2 (X : RV Ω) := W.Tiny (fun n z => X n z ^ 2)
abbrev Fair2 (X : RV Ω) := W.Fair (fun n z => X n z ^ 2)

variable {W} {p : Prop}

namespace Control

theorem fair (h : W.Control p X) : W.Fair X :=
  let ⟨M,hM,le,r,hr,_⟩ := h
  ⟨M,hM,le,r,hr,False.elim⟩

theorem mono (hy : W.Control p Y) (h : ∀ n z, |X n z| ≤ |Y n z|) :
    W.Control p X :=
  let ⟨M,hM,le,g⟩ := hy
  ⟨M,hM,fun n z => (h n z).trans (le n z),g⟩

theorem of_le (hy : W.Control p Y) (h : ∀ n z, |X n z| ≤ Y n z) :
    W.Control p X :=
  hy.mono fun n z => (h n z).trans (le_abs_self _)

theorem abs (hx : W.Control p X) : W.Control p (fun n z => |X n z|) :=
  hx.mono fun _ _ => (abs_abs _).le

theorem add (hx : W.Control p X) (hy : W.Control p Y) :
    W.Control p (fun n z => X n z + Y n z) := by
  obtain ⟨M,iM,hM,r,lr,zr⟩ := hx
  obtain ⟨N,iN,hN,s,ls,zs⟩ := hy
  refine ⟨fun n z => M n z + N n z, fun n => (iM n).add (iN n), fun n z =>
    (abs_add_le ..).trans (add_le_add (hM n z) (hN n z)), r + s, ?_, ?_⟩
  · rw [avg_add]; exact lr.add ls
  · intro hp; simp [zr hp, zs hp]

theorem sub (hx : W.Control p X) (hy : W.Control p Y) :
    W.Control p (fun n z => X n z - Y n z) :=
  (hx.abs.add hy.abs).of_le fun _ _ => abs_sub ..

theorem const_mul (hx : W.Control p X) (c : ℝ) :
    W.Control p (fun n z => c * X n z) := by
  obtain ⟨M,iM,hM,r,lr,zr⟩ := hx
  refine ⟨fun n z => |c| * M n z, fun n => (iM n).const_mul _, ?_, |c| * r, ?_, ?_⟩
  · intro n z; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM n z) (abs_nonneg _)
  · rw [avg_const_mul]; exact lr.const_mul _
  · intro hp; simp [zr hp]

end Control

private theorem avg_abs_le (hx : W.IntVar X) (hy : W.IntVar Y)
    (h : ∀ n z, |X n z| ≤ Y n z) (n) : |W.avg X n| ≤ W.avg Y n := by
  unfold avg; rw [av_eq (hx n), av_eq (hy n)]
  refine (abs_integral_le_integral_abs ..).trans ?_
  exact integral_mono (hx n).abs (hy n) (h n)

theorem Control.tendsto (h : W.Control p X) (hi : W.IntVar X) :
    Tendsto (W.avg X) W.t.filter (𝓝 (W.lim X)) :=
  let ⟨_,iM,hM,r,lr,_⟩ := h
  (Tail.FiniteLim.of_abs_le ⟨r,lr⟩ (.of_forall (avg_abs_le hi iM hM))).tendsto

theorem Control.tendsto_zero (h : W.Tiny X) (hi : W.IntVar X) :
    Tendsto (W.avg X) W.t.filter (𝓝 0) := by
  obtain ⟨M,iM,hM,r,lr,zr⟩ := h
  rw [zr trivial] at lr
  exact squeeze_zero_norm (fun n => by simpa using avg_abs_le hi iM hM n) lr

theorem Control.lim_zero (h : W.Tiny X) (hi : W.IntVar X) :
    W.lim X = 0 :=
  Tail.lim_eq (h.tendsto_zero hi)

theorem Control.lim_nonneg (hx : W.Fair X) (hy : W.Tiny Y) (hi : W.IntVar X)
    (h : ∀ n z, -Y n z ≤ X n z) : 0 ≤ W.lim X := by
  obtain ⟨M,iM,hM,r,lr,zr⟩ := hy
  rw [zr trivial] at lr
  rw [← neg_zero]
  refine le_of_tendsto_of_tendsto lr.neg (hx.tendsto hi) (.of_forall fun n => ?_)
  dsimp only
  unfold avg; rw [av_eq (hi n), av_eq (iM n), ← integral_neg]
  exact integral_mono (iM n).neg (hi n) fun z =>
    (neg_le_neg ((le_abs_self _).trans (hM n z))).trans (h n z)

theorem tiny_of_nonneg (hi : W.IntVar X) (hx : ∀ n z, 0 ≤ X n z)
    (h : Tendsto (W.avg X) W.t.filter (𝓝 0)) : W.Tiny X :=
  ⟨X, hi, fun _ _ => (abs_of_nonneg (hx ..)).le, 0, h, fun _ => rfl⟩

theorem fair_of_nonneg (hi : W.IntVar X) (hx : ∀ n z, 0 ≤ X n z)
    (h : W.t.FiniteLim (W.avg X)) : W.Fair X :=
  let ⟨r,lr⟩ := h
  ⟨X, hi, fun _ _ => (abs_of_nonneg (hx ..)).le, r, lr, False.elim⟩

theorem fair_of_bounded (hi : W.IntVar X) (hx : ∀ n z, 0 ≤ X n z) {C : ℝ}
    (h : ∀ᶠ n in W.t.filter, W.avg X n ≤ C) : W.Fair X := by
  refine fair_of_nonneg hi hx (Tail.finite_of_bounded (M := C) ?_)
  filter_upwards [h] with n hn
  rw [abs_of_nonneg]; exact hn
  unfold avg; rw [av_eq (hi n)]
  exact integral_nonneg (hx n)

theorem fair_const (W : World Ω) (c : ℝ) : W.Fair (fun _ _ => c) := by
  refine ⟨fun _ _ => |c|, fun _ => integrable_const _, fun _ _ => le_rfl, |c|, ?_, False.elim⟩
  unfold avg; simp_rw [av_const]; exact tendsto_const_nhds

abbrev Control2 (W : World Ω) (p : Prop) (X : RV Ω) :=
  W.Control p (fun n z => X n z ^ 2)

private theorem young {x y a b t : ℝ} (ht : 0 < t) (hx : |x ^ 2| ≤ a) (hy : |y ^ 2| ≤ b) :
    |x * y| ≤ a / t + t * b := by
  rw [← sub_le_iff_le_add, le_div_iff₀ ht, abs_mul]
  have h₁ : x ^ 2 ≤ a := (le_abs_self _).trans hx
  have h₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hy) (sq_nonneg t)
  nlinarith [sq_abs x, show (t * |y|)^2 = t^2 * y^2 by rw [mul_pow, sq_abs],
    sq_nonneg (|x| - t * |y|)]

theorem Control.tiny_mul (hx : W.Tiny2 X) (hy : W.Fair2 Y) :
    W.Tiny (fun n z => X n z * Y n z) := by
  obtain ⟨M,iM,hM,r,lr,zr⟩ := hx
  obtain ⟨N,iN,hN,s,ls,-⟩ := hy
  rw [zr trivial] at lr
  let t n := √(W.avg M n) + 1 / (n + 1 : ℝ)
  have tp (n) : 0 < t n := by unfold t; positivity
  have lt : Tendsto t W.t.filter (𝓝 0) := by
    simpa [t] using lr.sqrt.add (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left W.t.late)
  refine ⟨fun n z => M n z / t n + t n * N n z,
    fun n => ((iM n).div_const _).add ((iN n).const_mul _),
    fun n z => young (tp n) (hM n z) (hN n z), 0, ?_, fun _ => rfl⟩
  have l : Tendsto (fun n => W.avg M n / t n) W.t.filter (𝓝 0) := by
    have mp (n) : 0 ≤ W.avg M n := by
      unfold avg; rw [av_eq (iM n)]
      exact integral_nonneg fun z => (abs_nonneg _).trans (hM n z)
    refine squeeze_zero (fun n => div_nonneg (mp n) (tp n).le) (fun n => ?_) lt
    rw [div_le_iff₀ (tp n)]
    have : √(W.avg M n) ≤ t n := le_add_of_nonneg_right (by positivity)
    exact (Real.sqrt_mul_self (mp n)).symm.le.trans (by
      rw [Real.sqrt_mul (mp n)]; gcongr)
  unfold avg
  simpa [avg] using l.add (lt.mul ls)

namespace Control

theorem mul (hx : W.Control2 p X) (hy : W.Fair2 Y) :
    W.Control p (fun n z => X n z * Y n z) := by
  by_cases hp : p
  · rw [eq_true hp] at hx ⊢
    exact hx.tiny_mul hy
  rw [eq_false hp] at hx ⊢
  refine (hx.add hy).of_le fun n z => ?_
  simpa using
    (young (x := X n z) (y := Y n z) zero_lt_one le_rfl le_rfl)

theorem lower (hx : W.Control2 p X) : W.Control p X := by
  have : W.Fair2 (fun _ _ => 1) := W.fair_const _
  simpa using hx.mul this

theorem of_le2 (hy : W.Control2 p Y) (h : ∀ n z, |X n z| ≤ Y n z) :
    W.Control2 p X :=
  hy.of_le fun n z => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h n z) _

theorem add2 (hx : W.Control2 p X) (hy : W.Control2 p Y) :
    W.Control2 p (fun n z => X n z + Y n z) :=
  ((hx.add hy).const_mul 2).of_le fun n z => by
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [sq_nonneg (X n z - Y n z)]

theorem const_mul2 (hx : W.Control2 p X) (c : ℝ) :
    W.Control2 p (fun n z => c * X n z) := by
  simpa only [Control2,mul_pow] using hx.const_mul (c ^ 2)

end Control

@[expose] def plusMask (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

theorem measurable_plusMask : Measurable plusMask :=
  measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const

theorem Control.tiny_of_mask (hx : W.Fair X) (hi : W.IntVar X)
    (h : W.lim X = 0)
    (hp : W.lim (fun n z => plusMask (X n z) * X n z) = 0) : W.Tiny X := by
  have e : W.lim (fun n z => |X n z|) = 0 := by
    have step (x : ℝ) : |x| = 2 * (plusMask x * x) - x := by
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx, plusMask, ite_eq_left hx]; ring
      · rw [abs_of_neg (not_le.mp hx), plusMask, ite_eq_right hx]; ring
    simp_rw [step, lim_sub, lim_const_mul, hp, h]
    ring
  have ia : W.IntVar (fun n z => |X n z|) := fun n => (hi n).abs
  exact ⟨_,ia,fun _ _ => le_rfl,_,hx.abs.tendsto ia,fun _ => e⟩

structure IsMask (w : RV Ω) : Prop where
  nonneg (n z) : 0 ≤ w n z
  le (n z) : w n z ≤ 1
  meas (n) : Measurable (w n)

namespace IsMask

theorem one : IsMask (Ω := Ω) (fun _ _ => 1) :=
  ⟨fun _ _ => zero_le_one, fun _ _ => le_rfl, fun _ => measurable_const⟩

theorem plus (hx : ∀ n, Measurable (X n)) :
    IsMask (fun n z => plusMask (X n z)) where
  nonneg _ _ := by unfold plusMask; split <;> norm_num
  le _ _ := by unfold plusMask; split <;> norm_num
  meas n := measurable_plusMask.comp (hx n)

variable {w : RV Ω}

theorem compl (h : IsMask w) : IsMask (fun n z => 1 - w n z) :=
  ⟨fun _ _ => sub_nonneg.mpr (h.le ..), fun _ _ => sub_le_self _ (h.nonneg ..),
   fun _ => measurable_const.sub (h.meas _)⟩

theorem abs_mul_le (h : IsMask w) (n z) (x : ℝ) : |w n z * x| ≤ |x| := by
  rw [abs_mul, abs_of_nonneg (h.nonneg ..)]
  exact mul_le_of_le_one_left (abs_nonneg _) (h.le ..)

theorem int (h : IsMask w) (W : World Ω) : W.IntVar w := fun n =>
  .of_bound (h.meas n).aestronglyMeasurable 1 (.of_forall fun _ => by
    rw [Real.norm_of_nonneg (h.nonneg ..)]; exact h.le ..)

theorem int_mul (h : IsMask w) (hx : W.IntVar X) :
    W.IntVar (fun n z => w n z * X n z) := fun n =>
  (hx n).mono ((h.meas n).aestronglyMeasurable.mul (hx n).aestronglyMeasurable)
    (.of_forall fun z => by simpa using h.abs_mul_le n z (X n z))

theorem fair (h : IsMask w) (W : World Ω) : W.Fair w :=
  (W.fair_const 1).of_le fun _ _ => (abs_of_nonneg (h.nonneg ..)).le.trans (h.le ..)

theorem control_mul (h : IsMask w) (hx : W.Control p X) :
    W.Control p (fun n z => w n z * X n z) :=
  hx.mono fun _ _ => h.abs_mul_le ..

theorem lim_mul_of_indep (h : IsMask w) (hx : W.Fair X) (hi : W.IntVar X)
    (he : ∀ n, W.avg (fun n z => w n z * X n z) n = W.avg w n * W.avg X n) :
    W.lim (fun n z => w n z * X n z) = W.lim w * W.lim X := by
  apply Tail.lim_eq; rw [show _ = fun n => _ from funext he]
  exact ((h.fair W).tendsto (h.int W)).mul (hx.tendsto hi)

end IsMask

end World
end OAI.NumberTheory.BSD.GFrame.Cov
