module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.Statement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.MomentsForOscillatoryStrain
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.Specialize

/-!
# Assembly of the harmonic program

Tune each weight at the chosen excursion, then invoke the two-time reduction.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Meridian.Avg
open NavierStokes Analysis.AsymptoticField Set Filter
open scoped FastNormed FastCol FastAv

section

variable [Scale]

/-! ## Mean algebra -/

def Moment (f : 𝓡 → 𝓡) (m : 𝓡) := NearlyInternal f ∧ intervalIntegral 0 1 f = m

namespace Moment

theorem const_mul {f m} (hf : Moment f m) (a : 𝓡) :
    Moment (fun s => a * f s) (a * m) :=
  ⟨.mul (.const _) hf.1, by rw [← hf.2]; exact intervalIntegral_smul (hf.1.mono (subset_univ _)) _⟩

theorem mul_const {f m} (hf : Moment f m) (a : 𝓡) :
    Moment (fun s => f s * a) (m * a) := by
  simpa only [mul_comm a] using hf.const_mul a

theorem sum {ι : Type} [Fintype ι] {f : ι → 𝓡 → 𝓡} {m : ι → 𝓡}
    (h : ∀ i, Moment (f i) (m i)) :
    Moment (fun s => ∑ i, f i s) (∑ i, m i) := by
  refine ⟨.sum (fun i _ => (h i).1), ?_⟩
  rw [intervalIntegral_sum (fun i _ => (h i).1.mono (subset_univ _))]
  exact Finset.sum_congr rfl (fun i _ => (h i).2)

end Moment

variable {b : ℕ} {p : Params} {h σ β : 𝓡}
  {M : 𝓡 → PolyB b 𝓡} {g : Set (Fin (b + 1))}

theorem Order.pow {f} (hf : Order p 0 f) (n : ℕ) : Order p 0 (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using Order.const (p := p) limited_one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Order.sum {ι : Type} {s : Finset ι} {f : ι → Symb} (hf : ∀ i, Order p 0 (f i)) :
    Order p 0 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Order.zero (p := p) (k := 0)
  | insert _ _ ha ih => simp only [Finset.sum_insert ha]; exact (hf _).add ih

/-! ## Response tuning -/

/-- Input specification, with weights in `g` to have prescribed command. -/
structure Spec (p : Params) (M : 𝓡 → PolyB b 𝓡) (σ h β : 𝓡)
    (g : Set (Fin (b + 1))) : Prop extends Target M σ where
  size : Limited h
  stat : p.stationary ↔ ∀ t, M t = M 0
  fee : Limited β
  high : ∀ k ∈ g, 1 < k.val
  forced : ∀ k ∈ g, ∀ t i, M t k i = β * intervalIntegral 0 1 (shape h k.val i)

/-- A control in slow and fast times. -/
abbrev Tone := 𝓡 → 𝓡 → 𝓡

namespace Spec

variable (S : Spec p M σ h β g)

/-- One weight's tuning (before adding oscillatory strain rate). -/
structure Tunes (_S : Spec p M σ h β g) (k : Fin (b + 1)) (f : Tone) : Prop where
  order : Order p 0 (fun x => f x.1.1 x.1.2)
  even : ∀ t, Function.Even (f t)
  moment : ∀ t i, Moment (fun s => f t s * shape h k.val i s) (M t k i)
  origin : k.val = 0 → ∀ t s, f t s = 0
  linear : k.val = 1 → ∀ t s, f t s = σ * pulse s
  forced : k ∈ g → ∀ t s, f t s = β
  free : k ∉ g → ∀ t, f t 0 = 0

include S

theorem coeff (k i) : Order p 0 (fun x => M x.1.1 k i) := by
  refine ⟨(((S.reg.comp (f := fun x : X => x.1.1) (by fun_prop)
    (fun _ _ => trivial)).apply k).apply i), ?_, fun x _ => ?_⟩
  · intro u hu x _
    have e : M (x.1.1 + u.1) = M x.1.1 := by
      rcases hu.1 with hi | hs
      · exact period_int S.reg.ni S.period hi _
      · exact (S.stat.mp hs _).trans (S.stat.mp hs _).symm
    exact congrArg (fun m => m k i) e
  · have ht := AvMapAt.id (x := x)
    simpa using ((ht.fst.fst.thenAv (all_av S.reg S.avr S.period _)).apply k).apply i

def linearIndex : Fin (b + 1) := ⟨1, Nat.succ_lt_succ S.pos⟩

theorem slope : Limited σ := by
  rw [← S.linear 0]
  exact ((S.avr limited_zero).limited.apply _).apply _

theorem tune_forced (k) (hk : k ∈ g) : S.Tunes k (fun _ _ => β) where
  order := Order.const S.fee
  even _ _ := rfl
  moment t i := by
    rw [S.forced _ hk t]
    exact Moment.const_mul ⟨(shape_profile S.size k.val i).reg.ni, rfl⟩ β
  origin e := by have := S.high k hk; omega
  linear e := by have := S.high k hk; omega
  forced _ _ _ := rfl
  free hf := (hf hk).elim

set_option backward.isDefEq.respectTransparency false in
theorem tune_linear : S.Tunes S.linearIndex (fun _ s => σ * pulse s) where
  order := (Order.const S.slope).mul (pulse_profile.toWave.order p)
  even _ s := by simp only [pulse_profile.even s]
  moment t i := by
    have e : M t S.linearIndex i = σ := by
      have el : S.linearIndex.val = 1 := rfl
      have hi : i = 0 := Fin.ext (by simp; omega)
      rw [hi]
      exact S.linear t
    rw [e]
    change Moment (fun s => σ * pulse s * shape h 1 i s) σ
    simpa only [shape_one, mul_one] using
      Moment.const_mul ⟨pulse_profile.reg.ni, pulse_integral⟩ σ
  origin he := ((by decide : 1 ≠ (0 : ℕ)) he).elim
  linear _ _ _ := rfl
  forced hk := ((lt_irrefl _ : ¬1 < (1 : ℕ)) (S.high _ hk)).elim
  free _ _ := by simp

theorem tune {K} (hK : DualBudget h b K) (k) :
    ∃ f, S.Tunes k f ∧ (k.val ≠ 1 → ∀ t s, |f t s| ≤ K * (cmag (M t) + |β|)) := by
  by_cases hk : k ∈ g
  · refine ⟨_, S.tune_forced k hk, fun _ t s => ?_⟩
    exact (le_add_of_nonneg_left (cmag_nonneg _)).trans
      (le_mul_of_one_le_left (add_nonneg (cmag_nonneg _) (abs_nonneg _)) hK.one)
  by_cases hk' : k.val = 1
  · rw [show k = S.linearIndex from Fin.ext hk']
    exact ⟨_, S.tune_linear, fun h => (h rfl).elim⟩
  -- Free, not strain: drive the combination of dual profiles.
  obtain ⟨ψ, hp, hz, hd, hb⟩ := hK.at_k k
  refine ⟨fun t s => ∑ j, M t k j * ψ j s, {
    order := Order.sum (fun j => (S.coeff k j).mul ((hp j).toWave.order p))
    even := fun t s => Finset.sum_congr rfl (fun j _ => by rw [(hp j).even s])
    moment := fun t i => ?_
    origin := fun e t s => ?_
    linear := fun e => (hk' e).elim
    forced := fun h => (hk h).elim
    free := fun _ t => by simp [hz] }, ?_⟩
  · have hx j : Moment (fun s => M t k j * (ψ j s * shape h k.val i s))
        (M t k j * (if j = i then 1 else 0)) :=
      Moment.const_mul ⟨(hp j).reg.ni.mul (shape_profile S.size _ i).reg.ni, hd j i⟩ _
    simpa [Finset.sum_mul, mul_assoc] using Moment.sum hx
  · have ek : k = 0 := Fin.ext e
    subst k
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have ej : j = 0 := Fin.ext (by simp; omega)
    rw [ej, S.constant, zero_mul]
  · intro _ t s
    apply (Finset.abs_sum_le_sum_abs ..).trans
    rw [mul_comm K]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb s)
      (add_nonneg (cmag_nonneg _) (abs_nonneg β)))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul, ← cmag_real (M t k j)]
    exact mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg ((cmag_apply_le ..).trans (cmag_apply_le ..)) (abs_nonneg _))
      (abs_nonneg _)

end Spec

/-! ## Weight combination -/

/-- Effect of a single harmonic command after strain pullback. -/
def layer (h : 𝓡) (x : X) (k : ℕ) (c : 𝓡) :=
  ∑ i, c * shape h k i x.1.2 * x.2.1 ^ i.val * x.2.2 ^ (k - 2 * i.val)

theorem layer_one (h x c) : layer h x 1 c = c * x.2.2 := by
  simp [layer, shape_one, Rows]

theorem layer_transform (h : 𝓡) (x : X) (k : ℕ) (c : 𝓡) :
    (sway h x.1.2)⁻¹ *
      Bin.eval (fun i => c * zon 𝓡 k i) ((sway h x.1.2)⁻¹ * x.2.1, sway h x.1.2 * x.2.2)
      = layer h x k c := by
  rw [Bin.eval, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [shape, response, mul_pow, pow_succ, inv_pow, div_eq_mul_inv, mul_inv_rev]
  ring

def drive (p : Params) (h : 𝓡) := rate (rapid p (sway h))

structure Score (p : Params) (M : 𝓡 → PolyB b 𝓡) (σ h β : 𝓡)
    (g : Set (Fin (b + 1))) extends Spec p M σ h β g where
  tone : Fin (b + 1) → Tone
  tuned : ∀ k, toSpec.Tunes k (tone k)

namespace Score

variable (S : Score p M σ h β g)

def P (x : X) :=
  ∑ k, layer h x k.val (S.tone k x.1.1 x.1.2)

theorem smooth : Order p 0 S.P :=
  Order.sum (fun k => Order.sum (fun i =>
    (((S.tuned k).order.mul ((shape_profile S.size _ i).toWave.order p)).mul
      (Order.area.pow i.val)).mul (Order.axial.pow _)))

theorem even : EvenS S.P := by
  intro x _
  simp only [P, layer, mirror, atS, (S.tuned _).even _ _, (shape_profile S.size _ _).even _]

theorem prescribed (x : X) : mean S.P x = (M x.1.1).eval x.2 :=
  (Moment.sum (fun k => Moment.sum (fun i =>
    (((S.tuned k).moment x.1.1 i).mul_const (x.2.1 ^ i.val)).mul_const
      (x.2.2 ^ (k.val - 2 * i.val))))).2

theorem origin : Origin S.P := by
  intro t
  unfold P layer
  refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun i _ => ?_))
  by_cases e : k.val = 0
  · rw [(S.tuned k).origin e]; simp
  by_cases hi : i.val = 0
  · simp [hi, e]
  · simp [hi]

def extra (p : Params) (h : 𝓡) (k : ℕ) (t : 𝓡) :=
  if k = 1 then drive p h t else 0

def play : Command b :=
  fun t k => S.tone k t (p.N * t) + extra p h k.val t

def frameSum (t) (x) := ∑ k, layer h x k.val (S.play t k)

theorem frame_diff (t a z) :
    S.frameSum t (embed p (t, (a, z))) = diag p S.P (t, (a, z)) + drive p h t * z := by
  refine sub_eq_iff_eq_add'.mp ?_
  rw [frameSum, diag, P, ← Finset.sum_sub_distrib, Finset.sum_eq_single S.toSpec.linearIndex]
  · change layer _ _ 1 (_ + extra _ _ 1 _) - layer _ _ 1 _ = _
    simp [layer_one, extra, embed, add_mul]
  · intro k _ hk
    have e : k.val ≠ 1 := fun he => hk (Fin.ext he)
    simp [play, extra, e, embed]
  · simp

theorem stream (t a z) :
    physical S.play (t, ((rapid p (sway h) t)⁻¹ * a, rapid p (sway h) t * z)) =
      a * (diag p S.P (t, (a, z)) + drive p h t * z) := by
  rw [← S.frame_diff, physical, PolyB.stream, PolyB.eval]
  dsimp only
  rw [mul_assoc, mul_left_comm _ a, Finset.mul_sum (a := (rapid p (sway h) t)⁻¹)]
  exact congrArg (a * ·) (Finset.sum_congr rfl (fun k _ =>
    layer_transform h (embed p (t, (a, z))) k.val (S.play t k)))

end Score

/-! ## Fit the reported strain -/

theorem Order.exp_sub_one {f} (hf : Order p 1 f) :
    Order p 1 (fun x => cexp (f x) - 1) := by
  refine ⟨(hf.reg.cexp (fun _ hx => (hf.limited hx).exp_ok)).sub (.const _),
    fun hu _ hx => by rw [hf.inv hu hx], fun x hx => ?_⟩
  simpa using av_smul_sub_comp (p := fun _ => 0) (c := fun _ => p.N)
    (by fun_prop) (hf.av hx).map (av_cexp limited_zero).map
    (hf.near_zero hx) (by simpa using hf.bound hx)

def tilt (p : Params) (σ : 𝓡) (s : 𝓡) := p.δ * (σ * undulate s)

/-- Axial stretch after tilt correction, reported to user of program.
Includes the effect of commanding by the pulse at the linear weight
instead of a constant, on top of the imposed strain. Thus the total linear
strain rate minus its mean integrates exactly to the log of this. -/
def report (p : Params) (h σ : 𝓡) (s : 𝓡) := sway h s * cexp (tilt p σ s)

@[simp] theorem report_zero (p : Params) (h σ) : report p h σ 0 = 1 := by
  simp [report, tilt]

theorem tilt_order (p : Params) (hs : Limited σ) :
    Order p 1 (osc (tilt p σ)) :=
  ((Order.const hs).mul (undulate_wave.order p)).step

theorem report_fits (p : Params) (hh : Limited h) (hs : Limited σ) :
    Fits p (sway h) (report p h σ) := by
  have hb : Order p 0 (osc (sway h)) := (sway_profile hh).toWave.order p
  have hi := (sway_inv hh).order p
  have ht := tilt_order p hs
  refine ⟨sway_start h, sway_ne h, hb, hi, ?_, ?_⟩
  · refine (hb.mul ht.exp_sub_one.neg).congr (fun x _ => ?_)
    unfold osc report
    ring
  · refine (hi.mul ht.neg.exp_sub_one.neg).congr (fun x hx => ?_)
    rw [cexp_neg (ht.limited hx).exp_ok (ht.neg.limited hx).exp_ok]
    simp only [osc, report, mul_inv_rev]
    ring

theorem rapid_diff (p : Params) {f f'} {t} (hf : HasDerivAt f f' (p.N * t)) :
    HasDerivAt (rapid p f) (f' * p.N) t :=
  hf.comp (h := fun t => p.N * t) t (by simpa using (hasDerivAt_id' t).const_mul p.N)

theorem sway_diff (p : Params) (hh : Limited h) (t) :
    HasDerivAt (rapid p (sway h)) (deriv (sway h) (p.N * t) * p.N) t :=
  rapid_diff p (((sway_profile hh).reg.regAt univ_mem).diff.hasDerivAt)

theorem rate_prod {D E : 𝓡 → 𝓡} {t c : 𝓡} (hd : DifferentiableAt 𝓡 D t)
    (he : HasDerivAt E (E t * (σ * (c - 1))) t) (hn : D t ≠ 0) (hn' : E t ≠ 0) :
    σ * c + rate D t = σ + rate (fun x => D x * E x) t := by
  unfold rate
  rw [(hd.hasDerivAt.fun_mul he).deriv]
  field_simp
  ring

theorem report_rate (p : Params) (hh : Limited h) (hs : Limited σ) (t) :
    σ * pulse (p.N * t) + drive p h t = σ + rate (rapid p (report p h σ)) t := by
  let D := rapid p (sway h)
  let G := rapid p (tilt p σ)
  let E x := cexp (G x)
  have hf := rapid_diff p (f := tilt p σ) (t := t)
    (((undulate_diff (p.N * t)).const_mul σ).const_mul p.δ)
  have hg : HasDerivAt G (σ * (pulse (p.N * t) - 1)) t := by
    rwa [mul_right_comm, Params.δ, inv_mul_cancel₀ p.ne, one_mul] at hf
  have hl : Limited (G t) := (tilt_order p hs).limited (x := ((0, p.N * t), 0)) (origin_mem _)
  have he : HasDerivAt E (E t * (σ * (pulse (p.N * t) - 1))) t :=
    (hasDerivAt_cexp hl.exp_ok).comp (h := G) t hg
  have e : rapid p (report p h σ) = fun x => D x * E x := rfl
  rw [e]
  unfold drive
  exact rate_prod (D := D) (E := E) (sway_diff p hh t).differentiableAt he (sway_ne h (p.N * t))
    (cexp_pos hl.exp_ok hl.neg.exp_ok).ne'

theorem report_small (p : Params) (hh : Limited h) (hs : Limited σ)
    {ε} (hm : Margin h ε) (s) :
    |report p h σ s - 1| < fixed ε ∧ report p h σ s ∈ Icc (1 / 2) 2 := by
  let r := min ε (1 / 2) / 2
  have hn : (sway h s - report p h σ s) ≈ₛ 0 :=
    (report_fits p hh hs).gap.near_zero (x := ((0, s), 0)) (origin_mem _)
  have hb : |report p h σ s - sway h s| < fixed r := by
    rw [abs_sub_comm]
    simpa [r] using hn.mem ((aNhd_basis _).mem_of_mem (half_pos hm.1))
  have hc : |sway h s - 1| < fixed r := by
    rw [abs_of_nonneg (sub_nonneg.mpr (sway_ge h s))]
    exact (sub_le_iff_le_add'.mpr (sway_le h s)).trans_lt hm.2
  have hd : |report p h σ s - 1| < fixed (min ε (1 / 2)) :=
    (abs_sub_le _ (sway h s) _).trans_lt
      ((add_lt_add hb hc).trans_eq (by rw [← fixed_add]; simp [r]))
  refine ⟨hd.trans_le (fixed_le.mpr (min_le_left ..)), ?_⟩
  have he := abs_le.mp ((hd.trans_le (fixed_le.mpr (min_le_right ..))).le)
  rw [fixed_div, two_fixed, fixed_one] at he
  exact ⟨le_trans (by norm_num) (le_sub_iff_add_le.mp he.1),
    (sub_le_iff_le_add.mp he.2).trans (by norm_num)⟩

/-! ## Program bounds -/

namespace Score

theorem drive_zero (p : Params) (hh : Limited h) : drive p h 0 = 0 := by
  simp [drive, rate, (sway_diff p hh _).deriv, (sway_profile hh).derivative_zero]

theorem extra_ok (p : Params) (hh : Limited h) (k) :
    Regular (extra p h k) ∧ Function.Periodic (extra p h k) 1 ∧
      ∀ t, VJet .arch (steps p.N) (extra p h k) t p.N := by
  by_cases e : k = 1
  · let f (s) := deriv (sway h) s * (sway h s)⁻¹
    have ho : Order p 0 (osc f) :=
      ((sway_profile hh).toWave.derivative.mul (sway_inv hh)).order p
    have eq : extra p h k = fun t => dial p (osc f) t * p.N := by
      funext t
      rw [extra, ite_eq_left e, drive, rate, (sway_diff p hh t).deriv]
      change (_ * p.N) / sway h (p.N * t) = f (p.N * t) * p.N
      exact mul_right_comm _ _ _
    rw [eq]
    refine ⟨ho.dial_regular.mul (.const _), fun t => ?_, fun t => ?_⟩
    · simp only [ho.dial_period t]
    · simpa using (ho.dial_bound t).mul (VJet.const (VScale.scalar.mpr (VScale.arch.refl p.N)))
  · rw [show extra p h k = fun _ => 0 from funext fun _ => ite_eq_right e]
    exact ⟨.const _, fun _ => rfl, fun _ => .zero⟩

variable (S : Score p M σ h β g)

theorem forced_play (k) (hk : k ∈ g) (t) : S.play t k = β := by
  simp [play, (S.tuned k).forced hk, extra, (S.high k hk).ne']

theorem seam_play (k) (hk : k ∉ g) : S.play 0 k = 0 := by
  simp [play, (S.tuned k).free hk, extra, drive_zero p S.size]

theorem prep {ε} (hm : Margin h ε) :
    Prep p (sway h) (report p h σ) S.play S.P σ M where
  regular := .pi (fun k => (S.tuned k).order.dial_regular.add (extra_ok p S.size k.val).1)
  period t := funext fun k => congrArg₂ (· + ·) ((S.tuned k).order.dial_period t)
    ((extra_ok p S.size k.val).2.1 t)
  constant t := by simp [play, (S.tuned 0).origin rfl, extra]
  linear t k hk := by
    rw [play, (S.tuned k).linear hk, extra, ite_eq_left hk]
    exact report_rate p S.size S.toSpec.slope t
  bound t := by
    have hn := (VScale.arch.total 1 p.N).resolve_right p.big
    exact .pi (fun k => (((S.tuned k).order.dial_bound t).mono hn).add
      ((extra_ok p S.size k.val).2.2 t))
  lower t k hk := by
    simp only [play, extra, hk, ite_false, add_zero]
    exact (S.tuned k).order.dial_bound t
  fits := report_fits p S.size S.toSpec.slope
  zero := report_zero ..
  range s := (report_small p S.size S.toSpec.slope hm s).2
  smooth := S.smooth
  even := S.even
  origin := S.origin
  stationary := S.stat.mpr
  prescribed := S.prescribed
  stream := S.stream

end Score

/-! ## Realization -/

theorem realize {r ε : ℝ} {K} (hK : DualBudget (fixed r) b K)
    (hm : Margin (fixed r) ε)
    (ht : Target M σ) (hb : Limited β) (high : ∀ k ∈ g, 1 < k.val)
    (hf : ∀ k ∈ g, ∀ t, M t k = β • (fun i => fixed (crest r k.val i)))
    {N} (hn : N ∈ cInt) (hp : 0 < N) (hl : clogN ≼ₐ N ^ 2) :
    ∃ q : Program b, Works q N σ M ∧ (∀ t, |q.d t - 1| < fixed ε) ∧
      (∀ k ∈ g, ∀ t, q.cmd t k = β) ∧ (∀ k ∉ g, q.cmd 0 k = 0) ∧
      ∀ t k, k.val ≠ 1 → |q.cmd t k| ≤ K * (cmag (M t) + |β|) := by
  let p : Params := ⟨N, hp, hn, hl, ∀ t, M t = M 0⟩
  have hs : Spec p M σ (fixed r) β g :=
    ⟨ht, limited_fixed _, Iff.rfl, hb, high, fun k hk t i => by rw [hf k hk t, shape_integral]; rfl⟩
  choose tone htune hcost using hs.tune hK
  let S : Score p M σ (fixed r) β g := ⟨hs, tone, htune⟩
  obtain ⟨q, hq, hc, hd⟩ := (S.prep hm).realize
  refine ⟨q, hq, ?_⟩
  rw [hd, hc]
  refine ⟨fun t => (report_small p hs.size hs.slope hm _).1, S.forced_play, S.seam_play,
    fun t k hk => ?_⟩
  rw [Score.play, Score.extra, ite_eq_right hk, add_zero]
  exact hcost k hk t _

end

public theorem uniform : UniformCost where
  guarded {b} hb _ hε := by
    obtain ⟨r, hr, hm⟩ := choose_margin b hε
    obtain ⟨K, hK, hd⟩ := dual hr b
    refine ⟨crest r b, K, hK, fun [_] => ⟨hm.2, fun ht hβ hf _ hn hp hl => ?_⟩⟩
    obtain ⟨q, hq, hs, hf', he, hc⟩ := realize (g := {Fin.last b}) hd hm.1 ht hβ
      (by simpa) (by simpa) hn hp hl
    exact ⟨q, hq, hs, hf' _ rfl, he, hc⟩

end HarmonicTransfer.Meridian.Avg

end

end OAI.MathematicalPhysics.NavierStokes
