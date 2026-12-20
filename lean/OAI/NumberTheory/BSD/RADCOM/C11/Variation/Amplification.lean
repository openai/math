module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Pipeline
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Motion
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Variance

/-!
# Cancelling the Euler residual

Take (n+1)^6 spectator copies of the word, δ=1/(n+1).
The embedding S into spectators repeats scaled by δ³.
Lift vertical probes by adding δ times this embedding; horizontal
probes w by adding the embedding applied to z/δ, with z=δ²w−x
and x a fixed probe. In the limit:

* vertical pressures barely change (energy comparison in Splay),
* horizontal pressures barely change (spectator ms controlled),
* all derivative terms pass through the affine pullback (Motion),
* additive Euler terms survive,
* residual cost depends on w+z, thus in limit vanishes at w=x.

So we recover dual inequalities at the additive Euler correction.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter C11
open scoped RealInnerProductSpace Topology

namespace Broadcast

abbrev K (n : ℕ) := Fin ((n+1)^6)

def δ (n : ℕ) := ((n : ℝ)+1)⁻¹

lemma pos (n) : 0 < δ n := by unfold δ; positivity

lemma small (n) : δ n ≤ 1 := inv_le_one_of_one_le₀ (by simp)

lemma lim : Tendsto δ atTop (𝓝 0) := by
  unfold δ
  simp_rw [← one_div]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

lemma card (n) : (Fintype.card (K n) : ℝ) * δ n ^ 6 = 1 := by
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one, δ, inv_pow]
  exact mul_inv_cancel₀ (by positivity)

lemma repeat_sum (n : ℕ) {I : Type} [Fintype I] (f : K n × I → ℝ) (g : I → ℝ)
    (h : ∀ k i, f (k,i) = δ n ^ 6 * g i) :
    ∑ p, f p = ∑ i, g i := by
  simp_rw [Fintype.sum_prod_type, h, ← Finset.mul_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_comm (δ n ^ 6), card, one_mul]

abbrev J (I : Type) (n : ℕ) := I ⊕ (K n × I)

variable (I σ : Type) [Fintype I] [Fintype σ] (n : ℕ)

local notation "D" => I × σ
local notation "E" => (K n × I) × σ
local notation "V" => J I n × σ

def A : QMat D V := QMat.select fun p => (.inl p.1, p.2)
def B : QMat E V := QMat.select fun p => (.inr p.1, p.2)
def R (k : K n) : QMat D V := QMat.select fun p => (.inr (k,p.1), p.2)

local notation "a" => A I σ n
local notation "b" => B I σ n
local notation "rr" => R I σ n

def S : QMat V D := δ n ^ 3 • ∑ k, (rr k).adj
local notation "s" => S I σ n

lemma aa : a * (a).adj = 1 := QMat.select_mul_adj (by rintro ⟨_,_⟩ ⟨_,_⟩; simp)

lemma ar (k) : a * (rr k).adj = 0 := by
  classical
  ext1
  simp [A, R, QMat.select_apply]

lemma row (k l) : rr k * (rr l).adj = if k = l then 1 else 0 := by
  classical
  split_ifs with h
  · subst l
    exact QMat.select_mul_adj (by rintro ⟨_,_⟩ ⟨_,_⟩; simp)
  · ext1
    simp [R, QMat.select_apply, h]

lemma orth : a * s = 0 := by simp [S, QMat.mul_sum, ar]

lemma rs (k) : rr k * s = δ n ^ 3 • 1 := by simp [S, QMat.mul_sum, row]

lemma ss : (s).adj * s = 1 := by
  conv_lhs => lhs; rw [S]
  simp only [QMat.adj_smul, QMat.adj_sum, QMat.adj_adj, QMat.smul_mul, QMat.sum_mul,
    rs, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [mul_left_comm, ← pow_add, card, one_smul]

variable {I σ}

lemma ra (k) : rr k * (a).adj = 0 := by
  simpa using congrArg QMat.adj (ar I σ n k)

def mix (u z : QCol D) := (a).adj * u + (δ n)⁻¹ • (s * z)
def lift (y : QCol D) := ((a).adj + δ n • s) * y

lemma a_mix (u z : QCol D) : a * mix n u z = u := by
  simp [mix, QMat.mul_add, ← QMat.mul_assoc, aa, orth]

lemma r_mix (k) (u z : QCol D) : rr k * mix n u z = δ n ^ 2 • z := by
  simp [mix, QMat.mul_add, ← QMat.mul_assoc, ra, rs, smul_smul, pow_succ',
    inv_mul_cancel_left₀ (pos n).ne']

lemma a_lift (y : QCol D) : a * lift n y = y := by
  simp [lift, ← QMat.mul_assoc, QMat.mul_add, aa, orth]

lemma r_lift (k) (y : QCol D) : rr k * lift n y = δ n ^ 4 • y := by
  simp [lift, ← QMat.mul_assoc, QMat.mul_add, ra, rs, smul_smul, pow_succ']

lemma slot_left (i : I) (x : QCol V) :
    QMat.slot σ (.inl i : J I n) * x = QMat.slot σ i * (a * x) := by
  simp [← QMat.mul_assoc, QMat.slot, A, Function.comp_def]

lemma slot_right (k : K n) (i : I) (x : QCol V) :
    QMat.slot σ (.inr (k,i) : J I n) * x = QMat.slot σ i * (rr k * x) := by
  simp [← QMat.mul_assoc, QMat.slot, R, Function.comp_def]

lemma slot_b (k : K n) (i : I) (x : QCol V) :
    QMat.slot σ (k,i) * (b * x) = QMat.slot σ i * (rr k * x) := by
  simp [← QMat.mul_assoc, QMat.slot, R, B, Function.comp_def]

def agg (f : QCol σ → QCol σ → ℝ) (u y : QCol D) :=
  ∑ i : I, f (QMat.slot σ i * u) (QMat.slot σ i * y)

lemma agg_mix (f : QCol σ → QCol σ → ℝ) (t : ℝ)
    (scale : ∀ z y, f (δ n ^ 2 • z) (δ n ^ 4 • y) = δ n ^ 6 * (t * f z y))
    (u z y : QCol D) :
    agg f (mix n u z) (lift n y) = agg f u y + t * agg f z y := by
  unfold agg
  rw [Fintype.sum_sum_type, Finset.mul_sum]
  simp_rw [slot_left, a_mix, a_lift]
  congr 1
  apply repeat_sum
  intro k i
  rw [slot_right, slot_right, r_mix, r_lift, QMat.mul_smul, QMat.mul_smul]
  exact scale _ _

variable (e : QEuler σ) (r : Residual σ)

lemma word (u z y : QCol D) :
    e.word (J I n) (mix n u z).cov (lift n y).cov =
      e.word I u.cov y.cov + δ n ^ 6 * e.word I z.cov y.cov := by
  rw [QEuler.word_cov, QEuler.word_cov, QEuler.word_cov]
  refine agg_mix n (fun x y => e x.cov y.cov) _ ?_ u z y
  intros
  simp [QMat.cov_smul]
  ring

lemma cost (u z y : QCol D) :
    r.cost (mix n u z) (lift n y) = r.cost (u + z) y := by
  unfold Residual.cost
  refine congrArg (r.coeff * ·) (Finset.sum_congr rfl fun l _ =>
    congrArg (· ^ 2) ?_)
  let f := fun x y => r.tensor l x y
  change agg f _ _ = agg f _ _
  rw [agg_mix n f 1]
  · simp [agg, f, QMat.mul_add, Finset.sum_add_distrib]
  · intros
    simp [f]
    ring

lemma ct_cost :
    Continuous fun p : QCol D × QCol D => r.cost p.1 p.2 := by
  unfold Residual.cost
  refine continuous_const.mul (continuous_finsetSum _ fun l _ =>
    (continuous_finsetSum _ fun i _ => ?_).pow 2)
  let g := (LinearMap.toContinuousLinearMap.toLinearMap.comp (r.tensor l)).toContinuousLinearMap
  change Continuous fun p : QCol D × QCol D =>
    g (QMat.slot σ i * p.1) (QMat.slot σ i * p.2)
  fun_prop

variable (β : Beta)

/-- Envelopes for residual cancellation. -/
def env (m : ℝ) : Envelope (m • e.word I) where
  ms t z := ∑ i : I, t ^ 2 * β.val⁻¹ ^ 2 * ‖QMat.slot σ i * z‖ ^ 4
  low t u z y := m * (e.word I u.cov y.cov + t ^ 6 * e.word I z.cov y.cov - r.cost (u+z) y)
  ct_ms := by fun_prop
  ct_low := by
    apply continuous_const.mul
    apply Continuous.sub
    · fun_prop
    · have h : Continuous fun p : ℝ × QCol D × QCol D × QCol D =>
          (p.2.1 + p.2.2.1, p.2.2.2) := by fun_prop
      have hh := (ct_cost r (I := I)).comp h
      simpa only [Function.comp_def] using hh
  ms_zero := by simp
  low_zero := by simp [Residual.cost]

variable {e r β}

lemma lower {m : ℝ} (hm : 0 ≤ m) {f : QEuler V} (hf : r.Covers e f)
    (u z y : QCol D) :
    (env e r β m).low (δ n) u z y ≤ (m • f : QEuler V) (mix n u z).cov (lift n y).cov := by
  have h := hf (mix n u z) (lift n y)
  rw [word, cost] at h
  exact mul_le_mul_of_nonneg_left h hm

variable {C : Sheet} [C.Tensor] [C.Length] [C.Complete]
variable {W : C.Ob} {w : Quat W σ} {d : w.Display}
variable [DecidableEq I] [Nonempty I]

lemma upper (hb : d.Base) (hf : d.Fit β) (m : ℝ) (u z : QCol D) :
    (d.law (b * mix n u z)).ms ≤ (env e r β m).ms (δ n) z := by
  rw [hb.ms_sum hf]
  simp_rw [← Quat.Display.slot_mul]
  refine (Finset.sum_le_sum fun _ _ => hb.letter_ms_le hf _).trans (le_of_eq ?_)
  unfold env
  apply repeat_sum
  intro k i
  rw [slot_b, r_mix, QMat.mul_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  ring

abbrev mult (U : (W.word I).Col) : ℝ := Nat.card U.I

structure Ready (d : w.Display) (β : Beta) (e : QEuler σ) (r : Residual σ) : Prop where
  base : d.Base
  fit : d.Fit β
  raw {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (U : (W.word I).Col) :
    ∃ f, r.Covers e f ∧ (d.cell U).Strong β (mult U • f) ∧ (d.cell U).Dual β (mult U • f)

lemma deck (h : Ready d β e r) (U : (W.word I).Col) :
    ∃ t : Deck (d.cell U) β, t.Fits (env e r β (mult U)) ∧ t.δ = δ n := by
  obtain ⟨Z, ⟨j, hc⟩, eq⟩ := (h.base.cyl h.fit (Equiv.refl (J I n))).2 U
  obtain ⟨f, hf, hs, hd⟩ := h.raw Z
  have eqm : mult Z = mult U := congrArg Nat.cast eq
  rw [eqm] at hs hd
  let t : Deck (d.cell U) β :=
    { M := (W.word (K n × I)).Lat
      W := Z.total.Lat
      «E» := E
      J := V
      r := d.one (K n × I)
      v := d.cell Z
      A := a
      B := b
      f := j
      cyl := hc
      square := Quat.Display.Base.law_square h.fit
      unit := h.base.law_mass h.fit
      g := mult U • f
      strong := hs
      dual := hd
      S := s
      AA := aa I σ n
      AS := orth I σ n
      SS := ss I σ n
      δ := δ n
      pos := pos n
      small := small n }
  refine ⟨t, ⟨?_, ?_⟩, rfl⟩
  · intro u z
    have hh := upper (e := e) (r := r) n h.base h.fit (mult U) u z
    exact hh
  · intro u z y
    have hh := lower (β := β) n (show 0 ≤ mult U from Nat.cast_nonneg _) hf u z y
    exact hh

lemma dual (h : Ready d β e r) (U : (W.word I).Col) :
    (d.cell U).Dual β (mult U • e.word I) := by
  choose seq fits eq using fun n => deck n h U
  obtain ⟨f, _, hs, _⟩ := h.raw U
  exact Splay.dual
    { e₀ := mult U • f
      strong := hs
      η := env e r β (mult U)
      d := seq
      fits := fits
      lim := by simp_rw [eq]; exact lim }

end Broadcast

public theorem amplification (variation : Variational.{1}) : Amplification := by
  intro C _ _ _ β σ _ _ W w d e r base fit symm raw
  have h : Broadcast.Ready d β e r := by
    refine ⟨base,fit,?_⟩
    intro I _ _ _ U
    obtain ⟨f, hf, hs, hd⟩ := raw U
    have hv := variation (base.base U) (fit.fit U) (hs.smul _) hd
    exact ⟨f, hf, hv.strong (base.base U) (fit.fit U) (hs.smul _), hd⟩
  refine ⟨symm, ?_⟩
  intro I _ _ _ U
  exact variation (base.base U) (fit.fit U) (symm.word.smul _) (Broadcast.dual h U)

end OAI.NumberTheory.BSD.RADCOM.Variation
