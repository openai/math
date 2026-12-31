module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control.Dates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Gram.Gram
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Calibration space (Cg)

At source stack i, calibrate the write on a group of single-stack
tokens. The span consists of all word inputs in a box on each stack,
except that we omit the pure subspace on stack i itself. The behaviour
on this subspace will follow from a Ward identity (there's a compensating
term to include on the other tokens). We also include a nominal message.

Tokens are charged to edges. These charges will be seen in overlapping
programs with the help of a shift. We size each token by its stronger
charge after discounting past charges; the discount keeps the servo stable
to very old errors on the tape, without losing the rank property.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow Ultra.ShowStd Ultra.UPar

open Ultra Ultra.Budget Param Cal Weyl
open scoped Matrix.Norms.Elementwise

/-! ## Discount -/

section

variable [Device] [Playback]

/-- Writing plate. -/
def plate : Hy (ℤ → Plate) := fun i => cal.labelStack i

/-- Past discount at time t (normalized to 1 at edge i). -/
def discount : Hy (ℤ → ℝ → ℝ) :=
  fun i t => Real.exp (tailRate * (rates (plate i)).κ * (t - edge i))

/-- The net growth exponent in longitudinal units. -/
def net : Hy (ℤ → Mono → ℝ) :=
  fun i u => tailRate - u.gain (rates (plate i)).weight

/-- Exponential growth to remove from a charge to keep its far
edge under control. -/
def rise : Hy (ℤ → ℤ → Mono → ℝ) :=
  fun i k u => if k = i then 0 else
    max 0 (net i u * (rates (plate i)).κ * (edge (k+1) - edge k))

/-- Scale a monomial on a stack k. After discounting, its charge
has magnitude 1 at the stronger edge. On the last stack i count
only its left edge. -/
def amp : Hy (ℤ → ℤ → Mono → ℝ) :=
  fun i k u => Real.exp (-rise i k u) / discount i (edge k)

variable [UIdx]

lemma discount_pos (i : ℤ) (t : ℝ) : 0 < discount i t := Real.exp_pos _

@[simp] lemma discount_self (i : ℤ) : discount i (edge i) = 1 := by simp [discount]

lemma amp_pos (i k : ℤ) (u : Mono) : 0 < amp i k u :=
  div_pos (Real.exp_pos _) (discount_pos ..)

@[simp] lemma amp_self (i : ℤ) (u : Mono) : amp i i u = 1 := by
  simp [amp, rise]

end

/-! ## Basis and coordinates -/

/-- A tape cue: per destination stack, a word to apply on all
pages assigned to the stack. -/
abbrev Cue := ℤ → EndW

/-- The nominal message and tape cues. A score in the calibration
space will have support, box and purity conditions. -/
abbrev Score := ℝ × Cue

/-- Optional token, or a nominal message. Token specifies stack
offset, Weyl monomial and matrix color. -/
abbrev Tag := Option (ℤ × Mono × Fin 4)

def scope : Hy (ℤ → Finset ℤ) := fun i => Finset.Icc (i - laneN) i

open Classical in
def deck : Hy (Finset Tag) :=
  Finset.insertNone <|
    ((Finset.Icc 0 (laneN : ℤ)) ×ˢ Mono.box rowDepth ×ˢ Finset.univ).filter
      (fun r => ¬ (r.1 = 0 ∧ Hue.Clear invHalf r.2.1 r.2.2))

section

variable [Device] [Playback]

def solo : Hy (ℤ → Tag → Score) :=
  fun i r => Option.elim r (1, 0) fun (c,u,d) =>
    (0, Pi.single (i-c) (WOp.single u (amp i (i-c) u • Hue.color d)))

def mix : Hy (ℤ → (Tag → ℝ) → Score) :=
  fun i x => ∑ t ∈ deck, x t • solo i t

def channel : Hy (ℤ → ℤ → Mono → Score →ₗ[ℝ] Mat 2 2) :=
  fun i k u => (amp i k u)⁻¹ •
    { toFun := fun x => (x.2 k).coeff u
      map_add' := fun x y => by simp
      map_smul' := fun r x => by simp }

def coord : Hy (ℤ → Tag → Score →ₗ[ℝ] ℝ) :=
  fun i r => Option.elim r (LinearMap.fst ..) fun (c,u,d) =>
    (Hue.tint d).comp (channel i (i-c) u)

def InRange : Hy (ℤ → Score → Prop) :=
  fun i x => ∀ t, t ∉ deck → coord i t x = 0

end

lemma std_deck : Std ReaderLvl deck := by
  unfold deck
  show_std []

lemma std_deck' : Std YY deck := std_deck.mono (by decide)

section

variable [UIdx] (i : ℤ)

lemma mem_scope {k : ℤ} : k ∈ scope i ↔ i - laneN ≤ k ∧ k ≤ i :=
  Finset.mem_Icc

lemma nominal_mem : none ∈ deck := by simp [deck]

lemma token_mem {c : ℤ} {u : Mono} {d : Fin 4} :
    some (c,u,d) ∈ deck ↔
      i-c ∈ scope i ∧ u.depth ≤ rowDepth ∧ ¬ (c = 0 ∧ Hue.Clear invHalf u d) := by
  have e : (0 ≤ c ∧ c ≤ laneN) ↔ i-c ∈ scope i := by rw [mem_scope]; omega
  simp [deck, ← e, Mono.mem_box, and_assoc]

variable [Device] [Playback]

lemma coord_none (x : Score) : coord i none x = x.1 := rfl

lemma coord_token (x : Score) (c : ℤ) (u : Mono) (d : Fin 4) :
    coord i (some (c,u,d)) x = Hue.tint d (channel i (i-c) u x) := rfl

lemma channel_apply (k : ℤ) (u : Mono) (x : Score) :
    channel i k u x = (amp i k u)⁻¹ • (x.2 k).coeff u := rfl

lemma amp_channel (k : ℤ) (u : Mono) (x : Score) :
    amp i k u • channel i k u x = (x.2 k).coeff u :=
  smul_inv_smul₀ (amp_pos ..).ne' _

lemma tint_channel (x : Score) (k : ℤ) (u : Mono) (d : Fin 4) :
    Hue.tint d (channel i k u x) = coord i (some (i-k,u,d)) x := by
  rw [coord_token, sub_sub_cancel]

lemma coord_ext (x y : Score) (h : ∀ t, coord i t x = coord i t y) : x = y := by
  refine Prod.ext (h none) (funext fun k => WOp.ext fun u => ?_)
  have hc : channel i k u x = channel i k u y := by
    refine Hue.ext fun d => ?_
    rw [tint_channel, tint_channel, h]
  rw [← amp_channel i, ← amp_channel i k u y, hc]

lemma coord_solo (s t : Tag) : coord i t (solo i s) = if t = s then 1 else 0 := by
  rcases t with _ | ⟨c,u,d⟩
  · rcases s with _ | ⟨_,_,_⟩ <;> simp [solo, coord_none]
  rw [coord_token, channel_apply]
  rcases s with _ | ⟨c',u',d'⟩
  · simp [solo]
  by_cases hc : c = c'
  · subst c'
    by_cases hu : u' = u
    · subst u'
      simp [solo, WOp.coeff_single, inv_smul_smul₀ (amp_pos ..).ne', Hue.tint_color]
    · simp [solo, WOp.coeff_single, hu, Ne.symm hu]
  · simp [solo, hc]

lemma coord_mix (x : Tag → ℝ) (t : Tag) :
    coord i t (mix i x) = if t ∈ deck then x t else 0 := by
  simp [mix, coord_solo]

lemma solo_range {t : Tag} (h : t ∈ deck) : InRange i (solo i t) := by
  intro s g
  rw [coord_solo, ite_eq_right]
  rintro rfl
  exact g h

lemma mix_range (x : Tag → ℝ) : InRange i (mix i x) :=
  fun _ h => (coord_mix ..).trans (ite_eq_right h)

namespace InRange

variable {i} {x : Score} (h : InRange i x)
include h

lemma resume : mix i (fun t => coord i t x) = x := by
  refine coord_ext i _ _ fun t => ?_
  rw [coord_mix]
  split
  · rfl
  · exact (h t ‹_›).symm

lemma coeff (k : ℤ) (u : Mono) (g : (x.2 k).coeff u ≠ 0) :
    k ∈ scope i ∧ u.depth ≤ rowDepth := by
  by_contra e
  have z : channel i k u x = 0 := by
    refine Hue.ext fun d => ?_
    rw [tint_channel, map_zero]
    apply h
    rw [token_mem i, sub_sub_cancel]
    exact fun m => e ⟨m.1, m.2.1⟩
  apply g
  rw [← amp_channel i, z, smul_zero]

lemma outside (k : ℤ) (hk : k ∉ scope i) : x.2 k = 0 := by
  refine WOp.ext fun u => ?_
  simp only [WOp.coeff_zero]
  exact not_ne_iff.mp fun g => hk (h.coeff k u g).1

lemma depth (k : ℤ) : (x.2 k).depth ≤ rowDepth :=
  WOp.depth_le.mpr (WOp.on_iff.mpr fun u g =>
    not_ne_iff.mp fun n => g (h.coeff k u n).2)

lemma impure : WOp.glint invHalf (x.2 i) = 0 := by
  classical
  refine WOp.ext fun u => Hue.ext fun d => ?_
  rw [WOp.coeff_zero, map_zero, WOp.coeff_glint, Hue.tint_gleam]
  split
  next hc =>
    rw [← amp_channel i, amp_self, one_smul, tint_channel, sub_self]
    exact h _ fun m => ((token_mem i).mp m).2.2 ⟨rfl, hc⟩
  · rfl

end InRange

lemma inRange {x : Score} (o : ∀ k, k ∉ scope i → x.2 k = 0)
    (b : ∀ k, (x.2 k).depth ≤ rowDepth)
    (g : WOp.glint invHalf (x.2 i) = 0) :
    InRange i x := by
  classical
  rintro (_ | ⟨c,u,d⟩) h
  · cases h nominal_mem
  rw [coord_token, channel_apply]
  by_cases s : i-c ∈ scope i
  · by_cases bu : u.depth ≤ rowDepth
    · obtain ⟨rfl,hc⟩ : c = 0 ∧ Hue.Clear invHalf u d := by
        by_contra e
        exact h ((token_mem i).mpr ⟨s, bu, e⟩)
      rw [sub_zero, amp_self, inv_one, one_smul]
      have z := congrArg (fun X => Hue.tint d (WOp.coeff X u)) g
      simpa only [WOp.coeff_glint, Hue.tint_gleam, ite_eq_left hc,
        WOp.coeff_zero, map_zero] using z
    · rw [WOp.on_iff.mp (WOp.depth_le.mp (b _)) u bu, smul_zero, map_zero]
  · rw [o _ s, WOp.coeff_zero, smul_zero, map_zero]

end

/-! ## The unit ball for testing -/

section
open scoped FilterAll RealArith

variable [Device] [Playback] {i k : Hy ℤ} {x : Hy Score}

structure Balanced (i : Hy ℤ) (x : Hy Score) : Prop where
  shape : Ev (InRange i x)
  bound (t : Hy Tag) : Lim (coord i t x)

lemma balanced_solo (i : Hy ℤ) {t : Hy Tag} (h : Ev (t ∈ deck)) :
    Balanced i (solo i t) where
  shape := h.mono (solo_range i)
  bound s := by
    refine .of_abs_le (.of_forall ?_)
    intro
    rw [coord_solo]
    split <;> simp

lemma balanced_mix (i : Hy ℤ) (c : Hy (Tag → ℝ))
    (h : ∀ t : Hy Tag, Ev (t ∈ deck) → Lim (c t)) :
    Balanced i (mix i c) where
  shape := .of_forall (mix_range i c)
  bound t := by
    by_cases e : Ev (t ∈ deck)
    · exact Budget.Bound.trans
        (.of_ev_eq (e.mono fun m => (coord_mix ..).trans (ite_eq_left m))) (h t e)
    refine .of_abs_le ?_
    filter_upwards [ev_not.mpr e] with _ e
    rw [coord_mix, ite_eq_right e]
    simp

namespace Balanced

variable (h : Balanced i x)
include h

lemma nominal : Lim x.1 := h.bound none

lemma depth (k : Hy ℤ) : Ev ((x.2 k).depth ≤ rowDepth) :=
  h.shape.mono fun h => h.depth k

lemma impure : Ev (WOp.glint invHalf (x.2 i) = 0) :=
  h.shape.mono (·.impure)

lemma outside (e : Ev (k ∉ scope i)) : Ev (x.2 k = 0) :=
  filter_all _ => (¡h.shape).outside k ¡e

lemma channel_lim (k : Hy ℤ) (u : Hy Mono) :
    Lim ‖channel i k u x‖ := by
  have hs : Lim (∑ d : Fin 4, |coord i (some (i-k,u,d)) x|) :=
    bound_sum (Std.const _).level_bound fun d _ => (h.bound _).abs
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) hs
  intro
  rw [← Hue.resume (channel i k u x)]
  refine (norm_sum_le ..).trans_eq ?_
  simp only [tint_channel, norm_smul, Hue.norm_color, Real.norm_eq_abs, mul_one]

end Balanced

/-! ## Charges -/

/-- The word from stack k of the score, as seen at time t and
discounted there. -/
def charge : Hy (ℤ → Score → ℤ → ℝ → EndW) :=
  fun i x k t =>
    discount i t • (rates (plate i)).move (t - edge k) (x.2 k)

variable [Scale]

/-- Cost of the discount itself. -/
def bill : Hy (ℤ → ℝ → ℝ) :=
  fun i t => tailRate * (stamp (plate i) (edge i) - stamp (plate i) t)

/-- Rise in stamp units. -/
def debit : Hy (ℤ → ℤ → Mono → ℝ) := fun i k u => rise i k u / L

/-- Charge amplitude relative to the channel amplitude: excess in
stamp units (cost has the opposite sign). -/
def excess : Hy (ℤ → ℤ → ℝ → Mono → ℝ) :=
  fun i k t u =>
    net i u * (stamp (plate i) t - stamp (plate i) (edge k)) - debit i k u

lemma discount_eq (ok : Scale.Ok) (i : Hy ℤ) (t : Hy ℝ) :
    Ev (discount i t = hh ^ bill i t) := by
  filter_upwards [stamp_scale ok (plate i) tailRate (t - edge i)] with _ e
  rw [discount, e, stamp_sub, bill, ← mul_neg, neg_sub]

lemma amp_eq (ok : Scale.Ok) (i k : Hy ℤ) (u : Hy Mono) :
    Ev (amp i k u = hh ^ (debit i k u - bill i (edge k))) := by
  filter_upwards [discount_eq ok i (edge k), ok.L_pos, ok.pos] with _ e p hp
  rw [Real.rpow_sub hp, ← e, amp, debit, Real.rpow_def_of_pos hp, ← neg_neg (Real.log hh),
    ← Real.log_inv, neg_mul, show Real.log hh⁻¹ = L from rfl, mul_div_cancel₀ _ p.ne']

variable [RatesOk]

omit [Playback] [RatesOk] in
lemma plate_alive (h : AliveStack i) : AlivePlate (plate i) := h.plate

lemma moveFactor_stamp {z : Hy Plate} (hz : AlivePlate z) (d : Hy ℝ) (u : Hy Mono) :
    Ev ((rates z).moveFactor d u = hh ^ (u.gain (rates z).weight * stamp z d)) := by
  filter_upwards [stamp_scale hz.ok z (-u.gain (rates z).weight) d, RatesOk.valid hz]
    with _ e v
  rw [neg_mul, neg_mul, neg_mul, neg_neg] at e
  rw [v.moveFactor_eq, ← e, neg_mul, mul_comm (_ * _), mul_comm d, mul_assoc]

section

variable (hi : AliveStack i)
include hi

lemma charge_factor (k : Hy ℤ) (u : Hy Mono) (t : Hy ℝ) :
    Ev (discount i t * (rates (plate i)).moveFactor (t - edge k) u * amp i k u =
      hh ^ (-excess i k t u)) := by
  filter_upwards [discount_eq hi.ok i t, moveFactor_stamp (plate_alive hi) (t - edge k) u,
      amp_eq hi.ok i k u, hi.ok.pos] with _ a b c p
  rw [a,b,c, ← Real.rpow_add p, ← Real.rpow_add p, stamp_sub]
  congr 1
  unfold excess net bill
  rarith

omit [Device] [Playback] [Scale] [RatesOk] hi in
private lemma spin_norm (r : Frame.Rates) (t : ℝ) (A : Mat 2 2) :
    ‖A‖ ≤ 4 * ‖r.rot t * A * r.rot (-t)‖ := by
  apply le_trans _ (r.norm_spin (-t) _)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← r.rot_add,
    Matrix.mul_assoc (_ * _), ← r.rot_add]
  simp

lemma charge_coeff (x : Hy Score) (k : Hy ℤ) (t : Hy ℝ) (u : Hy Mono) :
    ‖(charge i x k t).coeff u‖ ≐[level YY]
      hh ^ (-excess i k t u) * ‖channel i k u x‖ := by
  let n : Hy ℝ :=
    ‖(rates (plate i)).rot (t - edge k) * channel i k u x *
      (rates (plate i)).rot (-(t - edge k))‖
  have e : Ev (‖(charge i x k t).coeff u‖ = hh ^ (-excess i k t u) * n) := by
    filter_upwards [charge_factor hi k u t, hi.ok.rpow_pos (-excess i k t u)] with _ f p
    rw [charge, WOp.coeff_smul, (rates (plate i)).coeff_move,
      ← amp_channel i, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul _ (amp ..), smul_smul, ← mul_assoc, f,
      norm_smul, Real.norm_of_nonneg p.le]
  have lo : Ev (‖channel i k u x‖ ≤ 4 * n) := .of_forall (spin_norm ..)
  have up : Ev (n ≤ 4 * ‖channel i k u x‖) := .of_forall ((rates (plate i)).norm_spin ..)
  ugrow [e,lo,up]

lemma Balanced.coeff (h : Balanced i x) (k : Hy ℤ) (t : Hy ℝ) (u : Hy Mono) :
    ‖(charge i x k t).coeff u‖ ≲[level YY] hh ^ (-excess i k t u) :=
  (charge_coeff hi x k t u).1.trans (Budget.Bound.mul_right .rfl (h.channel_lim k u))

omit [Scale] [RatesOk] hi in
lemma Balanced.depth_charge (h : Balanced i x) (k : Hy ℤ) (t : Hy ℝ) :
    Ev ((charge i x k t).depth ≤ rowDepth) := by
  filter_upwards [h.depth k] with _ d
  exact (WOp.depth_smul ..).trans (by simpa using d)

omit [Device] [Playback] [RatesOk] hi in
lemma rpow_bound (ok : Scale.Ok) {a b : Hy ℝ} (B : Budget) (e : Ev (b ≤ a)) :
    hh ^ a ≲[B] hh ^ b := by
  refine .of_le ((ok.rpow_pos a).mono le_of_lt) ?_
  exact filter_all _ => Real.rpow_le_rpow_of_exponent_ge ¡ok.pos (¡ok.lt_one).le ¡e

lemma Balanced.charge_bound (h : Balanced i x) {t a : Hy ℝ}
    (e : ∀ u : Hy Mono, Ev (u.depth ≤ rowDepth) → Ev (a ≤ -excess i k t u)) :
    ‖charge i x k t‖ ≲[level YY] hh ^ a := by
  obtain ⟨u,du,g⟩ := word_coeff_max (charge i x k t)
  exact (Budget.Bound.of_ev_eq g).trans ((h.coeff hi k t u).trans
    (rpow_bound hi.ok _ (e u (filter_all _ => (¡du).trans ¡(h.depth_charge k t)))))

lemma net_bound {u : Hy Mono} (h : Ev (u.depth ≤ rowDepth)) :
    Ev (-(shiftOrder : ℝ) ≤ net i u ∧ net i u ≤ shiftOrder) := by
  have e : Ev (|u.gain (rates (plate i)).weight| ≤ (u.depth : ℝ)) :=
    (RatesOk.valid (plate_alive hi)).mono (fun g => g.abs_gain_le _)
  simp only [abs_le] at e
  unfold net
  upar [h,e]

end

section

variable (ok : Scale.Ok) {u : Hy Mono}
include ok
omit [RatesOk]

lemma debit_eq (e : Ev (k ≠ i)) (u : Hy Mono) :
    Ev (debit i k u =
      max 0 (net i u * (stamp (plate i) (edge (k+1)) - stamp (plate i) (edge k)))) := by
  filter_upwards [ok.L_pos,e] with _ p e
  rw [debit, rise, ite_eq_right e, ← stamp_sub, stamp, mul_div_assoc', mul_div_assoc',
    mul_comm ((edge _) - _), ← mul_assoc]
  nth_rw 2 [← zero_div L]
  exact (monotone_div_right_of_nonneg p.le).map_max

lemma debit_nonneg (i k : Hy ℤ) (u : Hy Mono) : Ev (0 ≤ debit i k u) := by
  filter_upwards [ok.L_pos] with _ p
  refine div_nonneg ?_ p.le
  unfold rise
  split
  · exact le_rfl
  · exact le_max_left _ _

lemma excess_start (i k : Hy ℤ) (t : Hy ℝ) (u : Hy Mono) :
    Ev (excess i k t u ≤ net i u * (stamp (plate i) t - stamp (plate i) (edge k))) :=
  (debit_nonneg ok i k u).mono (sub_le_self _)

lemma excess_end (e : Ev (k ≠ i)) (t : Hy ℝ) (u : Hy Mono) :
    Ev (excess i k t u ≤ net i u * (stamp (plate i) t - stamp (plate i) (edge (k+1)))) := by
  filter_upwards [debit_eq ok e u] with _ d
  rw [excess,d]
  refine sub_le_iff_le_add'.mpr (le_trans ?_ (add_le_add_left (le_max_right ..) _))
  rarith

lemma either_edge (i k : Hy ℤ) (u : Hy Mono) :
    Ev (excess i k (edge k) u = 0) ∨
      (Ev (k ≠ i) ∧ Ev (excess i k (edge (k+1)) u = 0)) := by
  by_cases e : Ev (k = i)
  · left
    filter_upwards [e] with _ e
    simp [e, excess, debit, rise]
  have e := ev_not.mpr e
  rw [← ev_and, ← ev_or]
  filter_upwards [debit_eq ok e u,e] with _ d e
  simp only [excess, sub_self, mul_zero, d]
  exact (le_total _ _).imp (fun h => by rw [max_eq_left h, sub_self])
    (fun h => ⟨e, by rw [max_eq_right h, sub_self]⟩)

end

section

variable (hi : AliveStack i)
include hi

lemma Balanced.front (h : Balanced i x) (k : Hy ℤ) :
    Lim ‖charge i x k (edge k)‖ := by
  simpa only [Lim, Real.rpow_zero] using
    (h.charge_bound hi (k := k) (t := edge k) (a := 0) fun u _ => by
      upar [excess_start hi.ok i k (edge k) u])

lemma Balanced.back (h : Balanced i x) (e : Ev (k ≠ i)) :
    Lim ‖charge i x k (edge (k+1))‖ := by
  simpa only [Lim, Real.rpow_zero] using
    (h.charge_bound hi (k := k) (t := edge (k+1)) (a := 0) fun u _ => by
      upar [excess_end hi.ok e (edge (k+1)) u])

/-- Vanishing of edge charges detects all token coordinates. -/
lemma coord_detect {c : Hy ℤ} {u : Hy Mono} {d : Hy (Fin 4)}
    (hf : ‖charge i x (i-c) (edge (i-c))‖ ≺[level YY] 1)
    (hb : Ev (i-c ≠ i) → ‖charge i x (i-c) (edge (i-c+1))‖ ≺[level YY] 1) :
    coord i (some (c,u,d)) x ≺[level YY] 1 := by
  let k : Hy ℤ := i-c
  have vanish {t : Hy ℝ} (ht : Ev (excess i k t u = 0))
      (g : ‖charge i x k t‖ ≺[level YY] 1) :
      ‖channel i k u x‖ ≺[level YY] 1 := by
    have e : Ev (hh ^ (-excess i k t u) = 1) :=
      filter_all _ => by rw [¡ht, neg_zero, Real.rpow_zero]
    have hc : Ev (‖(charge i x k t).coeff u‖ ≤ ‖charge i x k t‖) :=
      .of_forall (WOp.norm_coeff_le ..)
    ugrow [e,hc,g,(charge_coeff hi x k t u).2]
  have hx : ‖channel i k u x‖ ≺[level YY] 1 :=
    (either_edge hi.ok i k u).elim (fun h => vanish h hf) (fun h => vanish h.2 (hb h.1))
  have hl : Ev (|coord i (some (c,u,d)) x| ≤ ‖channel i k u x‖) :=
    .of_forall (Hue.tint_le ..)
  ugrow [hl,hx]

end

omit [Device] [Playback] [Scale] [RatesOk] in
lemma cross {a b c d : Hy ℝ} (e : Ev (a ≤ b)) (f : Ev (c ≤ d)) :
    Ev (0 ≤ (b-a)*(d-c)) :=
  filter_all _ => mul_nonneg (sub_nonneg.mpr ¡e) (sub_nonneg.mpr ¡f)

omit [Device] [Playback] [RatesOk] in
lemma tiny_cost (ok : Scale.Ok) {y : Hy ℝ} {a : Hy ℝ}
    (h : y ≲[sub] hh ^ a) (s : Std YY a := by upar) (p : Ev (0 < a) := by upar) :
    y ≺[level YY] 1 :=
  fun g => ok.strict_rpow s p ((g.mono level_le_sub).trans h)

/-- Keep nearly stationary or growing monomials. -/
def bright : Hy (ℤ → Mono → Prop) :=
  fun i u => u.gain (rates (plate i)).weight ≤ q0

variable [DeviceOK]

section
variable (hi : AliveStack i) (hk : AliveStack k)
include hi hk

lemma Balanced.front_glint (h : Balanced i x) :
    ‖WOp.glint invHalf (charge i x k (edge k))‖ ≺[level YY] 1 := by
  by_cases e : Ev (k = i)
  · have z : Ev (‖WOp.glint invHalf (charge i x k (edge k))‖ = 0) := by
      filter_upwards [h.impure, e] with _ g e
      simpa [charge, e]
    ugrow [z]
  obtain ⟨u,-,hm⟩ := word_coeff_max (WOp.glint invHalf (charge i x k (edge k)))
  by_cases d : Ev (u = 0 ∨ u.Drift invHalf)
  · have n : Ev (tailRate ≤ net i u) := by
      filter_upwards [RatesOk.valid (plate_alive hi),d] with _ v d
      rw [net, le_sub_self_iff]
      rcases d with g|g
      · simp [g]
      · exact (g.gain v).2
    have fade : ‖(charge i x k (edge k)).coeff u‖ ≺[level YY] 1 := by
      refine tiny_cost hi.ok (a := smudge)
        (((h.coeff hi k (edge k) u).mono level_le_sub).trans (hi.ok.rpow_le ?_))
      have g := (stamp_succ (plate_alive hi) hk).mono And.left
      upar [excess_end hi.ok (ev_not.mpr e) (edge k) u, n, g, cross n g]
    have b : Ev (‖(WOp.glint invHalf (charge i x k (edge k))).coeff u‖ ≤
        2*‖(charge i x k (edge k)).coeff u‖) :=
      .of_forall (by intro; rw [WOp.coeff_glint]; exact Hue.norm_gleam ..)
    ugrow [b,fade,hm]
  · have z : Ev (‖(WOp.glint invHalf (charge i x k (edge k))).coeff u‖ = 0) :=
      (ev_not.mpr d).mono fun d => by
        rw [WOp.coeff_glint, Hue.gleam_other _ d, norm_zero]
    ugrow [z,hm]

lemma Balanced.back_dark (h : Balanced i x) {u : Hy Mono} (d : Ev (¬bright i u)) :
    ‖(charge i x k (edge (k+1))).coeff u‖ ≺[level YY] 1 := by
  have n : Ev (net i u ≤ tailRate - q0) :=
    d.mono fun d => sub_le_sub_left (le_of_not_ge d) _
  refine tiny_cost hi.ok (a := smudge)
    (((h.coeff hi k (edge (k+1)) u).mono level_le_sub).trans (hi.ok.rpow_le ?_))
  have g := (stamp_succ (plate_alive hi) hk).mono And.left
  upar [excess_start hi.ok i k (edge (k+1)) u, n, g, cross n g]

end

end

/-! ## Working range and clipping -/

def first : Hy (ℤ → ℤ) := fun i => i - laneN

def point : Hy (ℤ → Lane → ℤ) := fun i l => i - l.offset

/-- A head stack is the first stack in a group. -/
def Head : Hy (ℤ → Prop) := fun k => k % m = 0

/-- Head stack of i. -/
def parent : Hy (ℤ → ℤ) := fun i => i - i % m

/-- Membership in the stack range. -/
def Slot (i k : Hy ℤ) := Ev (k ∈ scope i)

variable {i k : Hy ℤ} {l : Hy Lane}

lemma slot_iff : Slot i k ↔ Ev (first i ≤ k) ∧ Ev (k ≤ i) := by
  simp only [Slot, mem_scope, ev_and, first]

lemma Slot.lo (h : Slot i k) : Ev (first i ≤ k) := (slot_iff.mp h).1

lemma Slot.hi (h : Slot i k) : Ev (k ≤ i) := (slot_iff.mp h).2

lemma self_slot (i : Hy ℤ) : Slot i i :=
  slot_iff.mpr ⟨.of_forall (sub_le_self _ (Int.natCast_nonneg _)), .of_forall le_rfl⟩

lemma first_slot (i : Hy ℤ) : Slot i (first i) :=
  slot_iff.mpr ⟨.of_forall le_rfl, (self_slot i).lo⟩

lemma Slot.succ (h : Slot i k) (e : Ev (k ≠ i)) : Slot i (k+1) := by
  filter_upwards [show Ev (k ∈ scope i) from h, e] with _ h e
  rw [mem_scope] at h ⊢
  omega

lemma point_slot (i : Hy ℤ) (h : Ev (l ∈ active)) : Slot i (point i l) := by
  filter_upwards [h] with _ h
  rw [mem_scope, point]
  generalize l = a at *
  rcases a with ⟨a,_|⟨c,n⟩⟩
  · change _ ≤ i - (0:ℕ) ∧ i - (0:ℕ) ≤ _
    omega
  · have := (mem_lanes_dark.mp h).1
    change _ ≤ i - c ∧ i - c ≤ _
    omega

lemma slot_offset (i : Hy ℤ) {c : Hy ℕ} (h : Ev (c ≤ laneN)) :
    Slot i (i-c) := by
  filter_upwards [h] with _ h
  rw [mem_scope]
  omega

lemma Slot.offset (h : Slot i k) :
    ∃ c : Hy ℕ, Ev (c ≤ laneN) ∧ Ev (i-c = k) := by
  refine ⟨(i-k).toNat, ev_and.mp ?_⟩
  filter_upwards [h.lo,h.hi] with _ a b
  unfold first at a
  omega

lemma Slot.lim (h : Slot i k) : Lim ((k : ℝ) - i) := by
  refine sandwich ((show Std YY (-(laneN:ℝ)) by upar).level_bound)
    (Std.const 0).level_bound ?_
  filter_upwards [h.lo,h.hi] with _ a b
  unfold first at a
  exact_mod_cast (show -(laneN:ℤ) ≤ k-i ∧ k-i ≤ 0 by omega)

section
variable [UIdx]

lemma m_int_pos : 0 < (m : ℤ) := Int.natCast_pos.mpr (giant_pos _)

lemma parent_le (i : ℤ) : parent i ≤ i :=
  sub_le_self _ (Int.emod_nonneg _ m_int_pos.ne')

lemma lt_parent (i : ℤ) : src i < parent i :=
  sub_lt_sub_left (Int.emod_lt_of_pos _ m_int_pos) _

lemma parent_head (i : ℤ) : Head (parent i) := by
  rw [Head,parent, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]

lemma Head.sep {j k : ℤ} (h : Head j) (g : Head k) (e : j < k) :
    dest j ≤ k :=
  le_sub_iff_add_le'.mp <| Int.le_of_dvd (sub_pos.mpr e)
    (dvd_sub (Int.dvd_of_emod_eq_zero g) (Int.dvd_of_emod_eq_zero h))

lemma Head.before {k : ℤ} (h : Head k) (i : ℤ) :
    src (parent i) < k ↔ k = parent i ∨ i < k := by
  have l := parent_le i
  have u := lt_parent i
  have p := m_int_pos
  rcases lt_trichotomy k (parent i) with e | rfl | e
  · have := h.sep (parent_head i) e
    unfold src; unfold dest at this; omega
  · unfold src; omega
  · have := (parent_head i).sep h e
    unfold dest at this; unfold src at *; omega

end

lemma parent_slot (i : Hy ℤ) : Slot i (parent i) := by
  have e : Ev (m ≤ laneN) := by upar
  filter_upwards [e] with _ e
  exact (mem_scope _).mpr ⟨(sub_le_sub_left (Int.ofNat_le.mpr e) _).trans (lt_parent _).le,
    parent_le _⟩

variable [Device] [DeviceOK] [Scale]

lemma Slot.alive (s : Slot i k) (h : AliveStack i) : AliveStack k :=
  shift_alive h s.lim

lemma Slot.near (s : Slot i k) (h : AliveStack i) : NearTime (edge i) (edge k) :=
  shift_near h s.lim

variable [Playback] [RatesOk]

lemma first_stamp {z : Hy Plate} (hz : AlivePlate z) (h : AliveStack i) :
    Ev (0.9 * laneN * stackUnit ≤ stamp z (edge i) - stamp z (edge (first i))) := by
  have e : Lim (edge (first i) - edge i - -(laneN : ℝ) * stackSpan) := by
    simpa only [first, Int.cast_sub, Int.cast_natCast, sub_sub_cancel_left] using
      shift_gap h (first_slot i).lim
  have g := stamp_small hz e
  simp only [stamp_sub, stamp_mul] at g
  upar [g, stamp_span hz]

lemma parent_stamp {z : Hy Plate} (hz : AlivePlate z) (h : AliveStack i) :
    Ev (stamp z (origin i) - stamp z (edge (parent i)) ≤ 2.1 ∧
        stamp z (edge i) - stamp z (edge (parent i)) ≤ 1.1 ∧
        stamp z (edge (parent i)) ≤ stamp z (edge i)) := by
  have hs := src_alive h
  have g := stamp_flight hz hs
  simp only [origin,dest_src] at g
  upar [g, stamp_write hz hs, stamp_write hz h, stamp_flight hz h,
    stamp_edge_le hz (i := src i) (.of_forall (lt_parent i).le),
    stamp_edge_le hz (parent_slot i).hi]

omit [DeviceOK] in
lemma Slot.bill_nonneg (s : Slot i k) (hi : AliveStack i) :
    Ev (0 ≤ bill i (edge k)) := by
  unfold bill
  upar [stamp_edge_le (plate_alive hi) s.hi]

lemma debit_small (hi : AliveStack i) (s : Slot i k) {u : Hy Mono}
    (d : Ev (u.depth ≤ rowDepth)) :
    Ev (debit i k u ≤ q0 / 100) := by
  by_cases e : Ev (k = i)
  · have e' : Ev (debit i k u = 0) := by
      filter_upwards [e] with _ e
      simp [debit, rise,e]
    upar [e']
  have hz := plate_alive hi
  have pos : Ev (0 ≤ stamp (plate i) (edge (k+1)) - stamp (plate i) (edge k)) := by
    upar [stamp_succ hz (s.alive hi)]
  have up := (net_bound hi d).mono And.right
  have g : Ev (net i u * (stamp (plate i) (edge (k+1)) - stamp (plate i) (edge k)) ≤
      q0 / 100) := by
    upar [cross up pos, stamp_succ hz (s.alive hi)]
  have p : Ev (0 ≤ q0 / 100) := by upar
  filter_upwards [g,p,debit_eq hi.ok (ev_not.mpr e) u] with _ g p e
  exact e.le.trans (max_le p g)

lemma inv_amp_bound (hi : AliveStack i) (s : Slot i k) {u : Hy Mono}
    (d : Ev (u.depth ≤ rowDepth)) :
    (amp i k u)⁻¹ ≲[sub] hh ^ (-(q0/100)) := by
  refine Budget.Bound.trans (.of_ev_eq (y := hh ^ (-(debit i k u - bill i (edge k)))) ?_)
    (hi.ok.rpow_le ?_)
  · filter_upwards [amp_eq hi.ok i k u,hi.ok.pos] with _ e p
    rw [Real.rpow_neg p.le, e]
  · upar [debit_small hi s d, s.bill_nonneg hi]

lemma coord_crude (hi : AliveStack i) (x : Hy Score) {a : Hy ℝ} {c : Hy ℤ} {u : Hy Mono}
    {d : Hy (Fin 4)} (r : Ev (some (c,u,d) ∈ deck))
    (h : ‖x.2 (i-c)‖ ≲[sub] hh ^ a) :
    coord i (some (c,u,d)) x ≲[sub] hh ^ (a - q0/100) := by
  have e : Ev (|coord i (some (c,u,d)) x| ≤ (amp i (i-c) u)⁻¹ * ‖x.2 (i-c)‖) :=
    .of_forall (by
      intro
      rw [coord_token]
      refine (Hue.tint_le ..).trans ?_
      rw [channel_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (amp_pos ..)).le]
      exact mul_le_mul_of_nonneg_left (WOp.norm_coeff_le ..)
        (inv_pos.mpr (amp_pos ..)).le)
  have s := r.mono fun r => (token_mem i).mp r
  have b := inv_amp_bound hi (s.mono And.left) (s.mono (·.2.1))
  ugrow [e,h,b,hi.ok.pos]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control
