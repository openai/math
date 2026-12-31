module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Engine implementation: accounting tools

We work in a fixed `Scene`, i.e. under one engine hypothesis.
Most arguments use a short list of elementary estimate patterns, gathered here:

* quote an exponent cost (subpower losses); compare terms of a sum;
* moderate, negligible, nonnegligible;
* selection of a test point from an integral.

We introduce tests (`Probe`) and steps (`Take`), and use the engine hypothesis
to get their basic properties: regularity, spectrum, crude size and Lipschitz bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix DecArith FilterAll Ultra.Grow

open Ultra Param Filter Bichar
open scoped FastInstances

variable [Scale]

abbrev Sound := Fact Scale.Ok

theorem ok [Sound] : Scale.Ok := Fact.out

class Scene where
  room : Hy Studio
  air : Hy Met
  film : Hy Sym
  motor : Engine room air film

export Scene (room air film motor)

scoped instance [Scene] : Sound := ⟨motor.ok⟩

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y z : Hy E} {v : Hy F} {a b : Hy ℝ}

def Quote (a : Hy ℝ) (x : Hy E) : Prop := ‖x‖ ≲[sub] hh ^ a

def Rate (a : Hy ℝ) (x : Hy E) : Prop := ‖x‖ ≐[sub] hh ^ a

def Gap (a : Hy ℝ) (x y : Hy E) : Prop := Quote a (x-y)

namespace Quote

theorem out (h : Quote a x) : ‖x‖ ≲[sub] hh ^ a := h

theorem real {u : Hy ℝ} (h : Quote a u) : u ≲[sub] hh ^ a :=
  Budget.Bound.trans (.of_abs_le (.of_forall (abs_abs _).ge)) h

theorem of_real {u : Hy ℝ} (h : u ≲[sub] hh ^ a) : Quote a u := h.abs

theorem norm (h : Quote a x) : Quote a ‖x‖ := of_real h

theorem of_norm (h : Quote a ‖x‖) : Quote a x := h.real

theorem of_le {u : Hy ℝ} (h : Quote a u) (hle : Ev (‖x‖ ≤ u)) : Quote a x :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) hle) h.real

theorem down (h : Quote a x) (hle : ‖v‖ ≲[sub] ‖x‖) : Quote a v := hle.trans h

theorem le (h : Quote a x) (hle : Ev (‖v‖ ≤ ‖x‖)) : Quote a v := h.norm.of_le hle

theorem congr (h : Quote a x) (e : Ev (x = y)) : Quote a y :=
  h.le (e.mono fun e => le_of_eq (congrArg _ e.symm))

theorem zero : Quote (E := E) a 0 := by
  simp only [Quote, norm_zero]
  exact .zero

theorem of_zero (h : Ev (x = 0)) : Quote a x :=
  zero.congr (h.mono Eq.symm)

theorem of_one (h : ‖x‖ ≲[sub] 1) : Quote 0 x := by
  simpa only [Quote, Real.rpow_zero] using h

theorem of_lim (h : Lim ‖x‖) : Quote 0 x := of_one (h.mono level_le_sub)

theorem const (w : E) : Quote 0 w := of_one (.const _)

theorem add (h : Quote a x) (g : Quote a y) : Quote a (x+y) :=
  (of_real (h.out.add g)).of_le (.of_forall (norm_add_le ..))

theorem neg (h : Quote a x) : Quote a (-x) :=
  h.le (.of_forall (norm_neg _).le)

theorem sub (h : Quote a x) (g : Quote a y) : Quote a (x-y) :=
  (h.add g.neg).congr (.of_forall (sub_eq_add_neg ..).symm)

theorem pair (h : Quote a x) (g : Quote a v) : Quote a (x,v) := h.out.max g

theorem fst {w : Hy (E × F)} (h : Quote a w) : Quote a w.1 :=
  h.le (.of_forall (le_max_left ..))

theorem snd {w : Hy (E × F)} (h : Quote a w) : Quote a w.2 :=
  h.le (.of_forall (le_max_right ..))

variable [Sound]

theorem weak (h : Quote a x) (e : Ev (b ≤ a)) : Quote b x := h.out.trans (ok.rpow_le e)

theorem mul {A : Type} [NonUnitalNormedRing A] {w z : Hy A}
    (h : Quote a w) (g : Quote b z) : Quote (a+b) (w*z) :=
  (of_real ((h.out.mul g).trans (.of_ev_eq (ok.pos.mono fun p =>
    (Real.rpow_add p ..).symm)))).of_le (.of_forall (norm_mul_le ..))

theorem smul {A : Type} [NormedRing A] [Module A E] [IsBoundedSMul A E]
    {w : Hy A} (h : Quote a w) (g : Quote b x) : Quote (a+b) (w • x) :=
  (h.norm.mul g.norm).of_le (.of_forall (norm_smul_le ..))

theorem apply [NormedSpace ℝ E] [NormedSpace ℝ F] {T : Hy (E →L[ℝ] F)}
    (h : Quote a T) (g : Quote b x) : Quote (a+b) (T x) :=
  (h.norm.mul g.norm).of_le (.of_forall (T.le_opNorm _))

theorem strict (h : Quote a x) (ha : Std YY a) (hb : Std YY b) (e : Ev (b < a)) :
    ‖x‖ ≺[CPU.sub] hh ^ b :=
  fun g => (ok.rpow_lt_rpow ha hb).mpr e (g.trans h)

theorem small (h : Quote a x) (ha : Std YY a) (e : Ev (0 < a)) : ‖x‖ ≺[CPU.sub] 1 :=
  fun g => ok.strict_rpow ha e (g.trans h)

end Quote

namespace Rate

theorem out (h : Rate a x) : ‖x‖ ≐[sub] hh ^ a := h

theorem weak (h : Rate a x) : Quote a x := h.1

theorem real {u : Hy ℝ} (h : Rate a u) : u ≐[sub] hh ^ a :=
  ⟨h.weak.real, h.2.trans (.abs .rfl)⟩

theorem of_real {u : Hy ℝ} (h : u ≐[sub] hh ^ a) : Rate a u :=
  ⟨h.1.abs, h.2.trans (.of_abs_le (.of_forall (abs_abs _).ge))⟩

theorem norm (h : Rate a x) : Rate a ‖x‖ := of_real h
theorem of_norm (h : Rate a ‖x‖) : Rate a x := h.real
theorem pow_h : Rate a (hh ^ a) := of_real ⟨.rfl,.rfl⟩

theorem transfer (h : Rate a x) (e : ‖v‖ ≐[sub] ‖x‖) : Rate a v :=
  ⟨e.1.trans h.1,h.2.trans e.2⟩

theorem same (h : Rate a x) (g : Rate a v) : ‖x‖ ≐[sub] ‖v‖ :=
  ⟨h.1.trans g.2,g.1.trans h.2⟩

variable [Sound]

theorem nz (h : Rate a x) : Ev (x ≠ 0) :=
  (h.2.nz ((ok.rpow_pos a).mono ne_of_gt)).mono norm_ne_zero_iff.mp

theorem pos (h : Rate a x) : Ev (0 < ‖x‖) := h.nz.mono norm_pos_iff.mpr

theorem compare (h : Rate a x) (g : Quote b x) (ha : Std YY a) (hb : Std YY b) :
    Ev (b ≤ a) :=
  (ok.rpow_le_rpow ha hb).mp (h.2.trans g)

theorem unique (h : Rate a x) (g : Rate b x) (ha : Std YY a) (hb : Std YY b) :
    Ev (a = b) :=
  filter_all _ => LE.le.antisymm (¡(g.compare h.weak hb ha)) (¡(h.compare g.weak ha hb))

theorem sep (h : Rate a x) (g : Quote b v) (ha : Std YY a) (hb : Std YY b)
    (e : Ev (a < b)) : ‖v‖ ≺[sub] ‖x‖ :=
  fun j => g.strict hb ha e (h.2.trans j)

theorem rpow {u : Hy ℝ} (h : Rate a u) (hp : Ev (0 < u)) (hb : Std YY b) :
    Rate (a*b) (u ^ b) := by
  have hs := h.real.rpow sub_powers hb hp (ok.rpow_pos _)
  have he := ok.pos.mono fun p => Real.rpow_mul p.le a b
  exact of_real ⟨hs.1.trans (.of_ev_eq (he.mono Eq.symm)),
    Budget.Bound.trans (.of_ev_eq he) hs.2⟩

end Rate

namespace Gap

theorem diff (h : Gap a x y) : Quote a (x-y) := h
theorem out (h : Gap a x y) : ‖x-y‖ ≲[sub] hh ^ a := h

theorem of_eq (h : Ev (x = y)) : Gap a x y :=
  Quote.of_zero (h.mono sub_eq_zero.mpr)

theorem self : Gap a x x := of_eq (.of_forall rfl)

theorem symm (h : Gap a x y) : Gap a y x :=
  h.diff.neg.congr (.of_forall (neg_sub ..))

theorem trans (h : Gap a x y) (g : Gap a y z) : Gap a x z :=
  (h.diff.add g).congr (.of_forall (sub_add_sub_cancel ..))

theorem congr (h : Gap a x y) {w : Hy E} (ex : Ev (x = z)) (ey : Ev (y = w)) :
    Gap a z w := (of_eq ex).symm.trans (h.trans (of_eq ey))

theorem norm (h : Gap a x y) : Gap a ‖x‖ ‖y‖ :=
  h.diff.le (.of_forall (abs_norm_sub_norm_le ..))

theorem pair (h : Gap a x y) {w : Hy F} (g : Gap a v w) :
    Gap a (x,v) (y,w) := h.diff.pair g

theorem fst {x y : Hy (E × F)} (h : Gap a x y) : Gap a x.1 y.1 := h.diff.fst
theorem snd {x y : Hy (E × F)} (h : Gap a x y) : Gap a x.2 y.2 := h.diff.snd

theorem weak [Sound] (h : Gap a x y) (e : Ev (b ≤ a)) : Gap b x y := h.diff.weak e

end Gap

section

omit [Scale] in
theorem norm_cmp {u : Budget} (h : ‖x-y‖ ≺[u] ‖x‖) :
    ‖y‖ ≐[Budget.base] ‖x‖ := by
  have hx : Ev (|‖x‖ - ‖y‖| ≤ ‖x-y‖) := .of_forall (abs_norm_sub_norm_le ..)
  ugrow [h,hx]

theorem Rate.perturb [Sound] (h : Rate a x) (g : Gap b x y)
    (ha : Std YY a) (hb : Std YY b) (e : Ev (a < b)) :
    Rate a y := by
  have s := norm_cmp (h.sep g.diff ha hb e)
  exact h.transfer ⟨s.1.mono sub.base_le,s.2.mono sub.base_le⟩

end

/-! ## Moderate, flat, live -/

def Modest (x : Hy E) : Prop := ‖x‖ ≲[powb] 1
def Flat (x : Hy E) : Prop := ‖x‖ ≺[powb] 1
def Live (x : Hy E) : Prop := 1 ≲[powb] ‖x‖

theorem Modest.out (h : Modest x) : ‖x‖ ≲[powb] 1 := h
theorem Flat.out (h : Flat x) : ‖x‖ ≺[powb] 1 := h
theorem Live.out (h : Live x) : 1 ≲[powb] ‖x‖ := h

theorem Quote.modest [Sound] (h : Quote a x) (ha : Std YY a) : Modest x :=
  (h.out.mono sub_le_powb).trans (ok.powb_rpow ha).1

theorem Rate.live [Sound] (h : Rate a x) (ha : Std YY a) : Live x :=
  (ok.powb_rpow ha).2.trans (h.2.mono sub_le_powb)

namespace Modest

theorem const (w : E) : Modest w := Budget.Bound.const _

theorem of_lim (h : Lim ‖x‖) : Modest x := h.mono level_le_powb

theorem down (h : Modest x) (hle : ‖v‖ ≲[powb] ‖x‖) : Modest v := hle.trans h

theorem le (h : Modest x) (hle : Ev (‖v‖ ≤ ‖x‖)) : Modest v :=
  h.down (.of_le (.of_forall (norm_nonneg _)) hle)

theorem congr (h : Modest x) (e : Ev (x = y)) : Modest y :=
  h.le (e.mono fun e => le_of_eq (congrArg _ e.symm))

theorem of_zero (e : Ev (x = 0)) : Modest x := (const 0).congr (e.mono Eq.symm)

theorem add (h : Modest x) (g : Modest y) : Modest (x+y) :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_add_le ..))) (h.out.add g)

end Modest

namespace Live

theorem not_flat (h : Live x) (g : Flat x) : False := g h

theorem nz (h : Live x) : Ev (x ≠ 0) :=
  (h.out.nz (.of_forall one_ne_zero)).mono norm_ne_zero_iff.mp

theorem up (h : Live x) (hle : ‖x‖ ≲[powb] ‖v‖) : Live v := h.out.trans hle

theorem le (h : Live x) (hle : Ev (‖x‖ ≤ ‖v‖)) : Live v :=
  h.up (.of_le (.of_forall (norm_nonneg _)) hle)

theorem congr (h : Live x) (e : Ev (x = y)) : Live y :=
  h.le (e.mono fun e => le_of_eq (congrArg _ e))

theorem add (h : Live (x+y)) : Live x ∨ Live y := by
  have hb : 1 ≲[powb] ‖x‖ + ‖y‖ := h.out.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_add_le ..)))
  rcases powb.total ‖x‖ ‖y‖ with e|e
  · exact .inr (hb.trans (e.add .rfl))
  · exact .inl (hb.trans (.add .rfl e))

theorem perturb (h : Live x) (g : Flat (x-y)) : Live y :=
  ((h.congr (.of_forall (sub_add_cancel ..).symm)).add.resolve_left g)

end Live

namespace Flat

theorem not_live (h : Flat x) (g : Live x) : False := h g

theorem down (h : Flat x) (hle : ‖v‖ ≲[powb] ‖x‖) : Flat v :=
  fun g => h (g.trans hle)

theorem congr (h : Flat x) (e : Ev (x = y)) : Flat y :=
  fun g => h (Live.congr g (e.mono Eq.symm))

theorem of_zero (e : Ev (x = 0)) : Flat x :=
  fun g => (ev_not.mp (Live.nz g)) e

theorem add (h : Flat x) (g : Flat y) : Flat (x+y) :=
  fun f => (Live.add f).elim h g

theorem quote [Sound] (h : Flat x) (ha : Std YY a) : Quote a x :=
  ok.negl_iff.mp h a ha

end Flat

theorem flat_or_live (x : Hy E) : Flat x ∨ Live x := (em _).symm

theorem live_of_not_flat (h : ¬Flat x) : Live x := by_contra h

/-! ## Integrals, selecting tests -/

open MeasureTheory

variable {ι : Type}

omit [Scale] in
theorem pick [MeasureSpace ι] [NormedSpace ℝ E] (f : ι → E) (s : Set ι)
    (hs : volume s < ⊤) (hn : (∫ i in s, f i) ≠ 0) :
    ∃ i ∈ s, ‖∫ i in s, f i‖ ≤ 2 * volume.real s * ‖f i‖ := by
  have hp : 0 < volume.real s := by
    refine ENNReal.toReal_pos ?_ hs.ne
    intro he
    exact hn (by rw [Measure.restrict_eq_zero.mpr he, integral_zero_measure])
  let r := ‖∫ i in s, f i‖
  have hr : 0 < r := norm_pos_iff.mpr hn
  by_contra h
  have he (i) (hi : i ∈ s) : ‖f i‖ ≤ r / 2 / volume.real s := by
    rw [div_div, le_div_iff₀' (by positivity)]
    exact le_of_not_ge (fun he => h ⟨i,hi,he⟩)
  have hle : r ≤ r/2 := (norm_setIntegral_le_of_norm_le_const hs he).trans_eq
    (div_mul_cancel₀ _ hp.ne')
  exact (half_lt_self hr).not_ge hle

section

variable [MeasureSpace ι] [NormedSpace ℝ E] {f : Hy (ι → E)} {s : Hy (Set ι)}
  (hs : Ev (volume s < ⊤))
include hs

omit [Scale] in
theorem pick_bound {u : Budget} {d : Hy ℝ} (hv : volume.real s ≲[u] d)
    (hn : Ev ((∫ i in s, f i) ≠ 0)) :
    ∃ i : Hy ι, Ev (i ∈ s) ∧ ‖∫ i in s, f i‖ ≲[u] d * ‖f i‖ := by
  obtain ⟨i,h⟩ := ev_exists.mp (filter_all _ => pick f s ¡hs ¡hn)
  exact ⟨i,h.mono (·.1), Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (h.mono (·.2)))
    (((Budget.Bound.const 2).mul_left hv).mul .rfl)⟩

omit [Scale] in
theorem pay {u : Budget} {d P : Hy ℝ} (hv : volume.real s ≲[u] d)
    (hb : ∀ i : Hy ι, Ev (i ∈ s) → d * ‖f i‖ ≲[u] P) :
    ‖∫ i in s, f i‖ ≲[u] P := by
  by_cases he : Ev ((∫ i in s, f i) = 0)
  · exact Budget.Bound.trans (.of_ev_eq (he.mono fun h => (norm_eq_zero.mpr h))) .zero
  · obtain ⟨i,hi,hle⟩ := pick_bound hs hv (ev_not.mpr he)
    exact hle.trans (hb i hi)

theorem Quote.integral [Sound] (hv : Quote a (volume.real s))
    (hb : ∀ i : Hy ι, Ev (i ∈ s) → Quote b (f i)) :
    Quote (a+b) (∫ i in s, f i) :=
  pay hs hv.real fun i hi => (Rate.pow_h.weak.mul (hb i hi).norm).real

variable (hv : volume.real s ≲[powb] 1)
include hv

theorem Modest.integral (hb : ∀ i : Hy ι, Ev (i ∈ s) → Modest (f i)) :
    Modest (∫ i in s, f i) := by
  refine pay hs hv fun i hi => ?_
  simp only [one_mul]
  exact hb i hi

theorem Live.integral (h : Live (∫ i in s, f i)) :
    ∃ i : Hy ι, Ev (i ∈ s) ∧ Live (f i) := by
  obtain ⟨i,hi,hle⟩ := pick_bound hs hv h.nz
  simp only [one_mul] at hle
  exact ⟨i,hi,h.up hle⟩

end

section

variable {f : Hy (ι → E)} {t : Hy (Finset ι)}

theorem Live.sum (ht : ↑t.card ≲[powb] 1) (h : Live (∑ i ∈ t, f i)) :
    ∃ i : Hy ι, Ev (i ∈ t) ∧ Live (f i) := by
  have hpick : Ev (∃ i ∈ t, ‖∑ j ∈ t, f j‖ ≤ t.card * ‖f i‖) := by
    filter_upwards [h.nz] with _ hn
    obtain ⟨i,hi,hb⟩ := t.exists_max_image (fun i => ‖f i‖)
      (Finset.nonempty_iff_ne_empty.mpr fun he => hn (by rw [he, Finset.sum_empty]))
    refine ⟨i,hi,(norm_sum_le_of_le _ hb).trans_eq ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨i,hi⟩ := ev_exists.mp hpick
  exact ⟨i,hi.mono (·.1), h.up (Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (hi.mono (·.2))) (ht.mul_left .rfl))⟩

theorem Flat.sum (ht : ↑t.card ≲[powb] 1) (h : ∀ i : Hy ι, Ev (i ∈ t) → Flat (f i)) :
    Flat (∑ i ∈ t, f i) := by
  intro g
  obtain ⟨i,hi,hl⟩ := Live.sum ht g
  exact h i hi hl

end

/-! ## Limited iteration -/

section

omit [Scale]

theorem std_of_lim {n : Hy ℕ} (h : Lim ↑n) : Std YY n :=
  by_contra fun g => (huge_natCast_iff.mpr g).one_strict_level h

private theorem ride_det {m n : ℕ} (hlen : m ≤ n) (x : ℕ → ℝ)
    {C D : ℝ} (hc : 0 < C) (hd : 0 < D)
    (h : ∀ i, m ≤ i ∧ i < n → |x (i+1)| ≤ C * |x i|)
    (g : ∀ i, m ≤ i ∧ i < n → |x i| ≤ D * |x (i+1)|) :
    |x n| ≤ C^(n-m) * |x m| ∧ |x m| ≤ D^(n-m) * |x n| := by
  induction n, hlen using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    obtain ⟨ih₁,ih₂⟩ := ih (fun j hj => h j ⟨hj.1,Nat.lt_succ_of_lt hj.2⟩)
      (fun j hj => g j ⟨hj.1,Nat.lt_succ_of_lt hj.2⟩)
    rw [Nat.succ_sub hi, pow_succ' C, pow_succ D, mul_assoc C, mul_assoc _ D]
    exact ⟨(h _ ⟨hi,Nat.lt_succ_self _⟩).trans (mul_le_mul_of_nonneg_left ih₁ hc.le),
      ih₂.trans (mul_le_mul_of_nonneg_left (g _ ⟨hi,Nat.lt_succ_self _⟩)
        (pow_nonneg hd.le _))⟩

theorem ride {m n : Hy ℕ} (hlen : Ev (m ≤ n)) (hs : Std YY (n-m))
    {u : Budget} (hu : u.StdPowers YY) (x : Hy (ℕ → ℝ))
    (h : ∀ i : Hy ℕ, Ev (m ≤ i ∧ i < n) → x i ≐[u] x (i+1)) :
    x m ≐[u] x n := by
  obtain ⟨C,hC,hc,h₁⟩ := u.uniform (fun i => m ≤ i ∧ i < n) (fun i => x (i+1)) x
    (fun i hi => (h i hi).2)
  obtain ⟨D,hD,hd,h₂⟩ := u.uniform (fun i => m ≤ i ∧ i < n) x (fun i => x (i+1))
    (fun i hi => (h i hi).1)
  have e := show Ev _ from filter_all _ => ride_det ¡hlen x ¡hc ¡hd ¡h₁ ¡h₂
  exact ⟨u.of_at (u.bound_one.mp (hu hs (u.bound_one.mpr hD))) (e.mono (·.2)),
    u.of_at (u.bound_one.mp (hu hs (u.bound_one.mpr hC))) (e.mono (·.1))⟩

end

end

open SpK
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

/-! ## Masks -/

section

variable [Sound] {p : Hy ℝ} {C : Hy Studio} {m n : Hy Band}
  (hm : Band.MaskAt p C m) (hn : Band.MaskAt p C n)
include hm hn

theorem mask_add (hb : Band.Bounded C (m+n)) : Band.MaskAt p C (m+n) :=
  ⟨hb, fun h => (hm.typed h).add (hn.typed h)⟩

theorem mask_sub (hb : Band.Bounded C (m-n)) : Band.MaskAt p C (m-n) :=
  ⟨hb, fun h => (hm.typed h).sub (hn.typed h)⟩

theorem mask_mul : Band.MaskAt p C (m*n) := by
  constructor
  · intro K e s t x u h
    filter_upwards [hm.bounded h, hn.bounded h] with _ hm hn
    simpa only [Pi.mul_apply, abs_mul] using (mul_le_of_le_one_left (abs_nonneg _) hm).trans hn
  · exact fun h => ((hm.typed h).mul (hn.typed h)).congr_cost (.of_forall (add_zero _))

end

variable [Scene]

/-! ## The frequency band -/

/-- A vector of exponent `e` in the engine band. -/
def Pitch {E : Type} [NormedAddCommGroup E] (e : Hy ℝ) (k : Hy E) : Prop :=
  Studio.Range room ‖k‖ e

variable {e : Hy ℝ}

namespace Pitch

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {k : Hy E} {v : Hy F} (h : Pitch e k)
include h

theorem range : Studio.Range room ‖k‖ e := h
theorem pos : Ev (0 < ‖k‖) := h.range.pos
theorem epos : Ev (0 < e) := h.range.epos
theorem std : Std YY e := h.range.std
theorem neg_std : Std YY (-e) := h.std.map _
theorem top : Ev (e ≤ room.top) := h.range.hi
theorem huge : 1 ≺[sub] ‖k‖ := h.range.huge ok
theorem rate : Rate (-e) k := h.range.scale ok
theorem nz : Ev (k ≠ 0) := h.rate.nz
theorem modest : Modest k := (h.range.moderate ok).1

theorem pow (r : ℝ) : Rate (r*e) (‖k‖ ^ (-r)) := by
  have g := h.rate.norm.rpow h.pos (.const (-r))
  simpa only [neg_mul_neg, mul_comm _ r] using g

theorem transfer (g : Rate (-e) v) : Pitch e v :=
  h.range.of_same ok g.pos (g.same h.rate)

theorem of_same (g : ‖v‖ ≐[sub] ‖k‖) : Pitch e v :=
  h.transfer (h.rate.transfer g)

theorem of_level (g : ‖v‖ ≐[Budget.level YY] ‖k‖) : Pitch e v :=
  h.of_same ⟨g.1.mono level_le_sub,g.2.mono level_le_sub⟩

theorem norm : Pitch e ‖k‖ := h.transfer h.rate.norm

theorem perturb {a : Hy ℝ} {v : Hy E} (g : Gap a k v)
    (ha : Std YY a) (hle : Ev (-e < a)) :
    Pitch e v := h.transfer (h.rate.perturb g h.neg_std ha hle)

theorem unique {e' : Hy ℝ} (g : Pitch e' k) : Ev (e = e') :=
  (h.rate.unique g.rate h.neg_std g.neg_std).mono fun h => neg_injective h

theorem shift {e' : Hy ℝ} (he : Ev (e = e')) : Pitch e' k := by
  refine ⟨⟨h.std.congr he, ?_⟩, h.pos, ?_, ?_⟩
  · have eq : Ev (hh ^ (-e) = hh ^ (-e')) := he.mono fun h => by rw [h]
    exact ⟨h.range.freq.2.1.trans (.of_ev_eq eq),
      Budget.Bound.trans (.of_ev_eq (eq.mono Eq.symm)) h.range.freq.2.2⟩
  · filter_upwards [he, h.range.lo] with _ he h using he ▸ h
  · filter_upwards [he, h.top] with _ he h using he ▸ h

theorem congr {v : Hy E} (g : Ev (k = v)) : Pitch e v :=
  h.of_same ⟨.of_ev_eq (g.mono fun e => congrArg _ e.symm),
    .of_ev_eq (g.mono fun e => congrArg _ e)⟩

end Pitch

theorem pitch_spectrum {k : Hy (V 3)} (h : Ev (k ∈ film.spectrum)) :
    ∃ e : Hy ℝ, Pitch e k := by
  have he : Ev (∃ j imp s t x, film.a imp s t x j ≠ 0 ∧ dist j k < 1) := by
    filter_upwards [h] with _ h
    obtain ⟨j,⟨imp,s,t,x,hj⟩,hlt⟩ := Metric.mem_closure_iff.mp h 1 one_pos
    exact ⟨j,imp,s,t,x,hj,dist_comm k j ▸ hlt⟩
  obtain ⟨j,hj⟩ := ev_exists.mp he
  obtain ⟨imp,hj⟩ := ev_exists.mp hj
  obtain ⟨s,hj⟩ := ev_exists.mp hj
  obtain ⟨t,hj⟩ := ev_exists.mp hj
  obtain ⟨x,hj⟩ := ev_exists.mp hj
  obtain ⟨e,r⟩ := motor.band (imp := imp) (s := s) (t := t) (x := x) (k := j) (hj.mono (·.1))
  have p : Pitch e j := r
  refine ⟨e,p.perturb ?_ (.const 0) (p.epos.mono neg_neg_of_pos)⟩
  exact Quote.of_one (.of_le (.of_forall (norm_nonneg _))
    (hj.mono fun h => (dist_eq_norm j k ▸ h.2.le)))

open MeasureTheory

omit [Scale] [Scene] in
theorem ceiling {ι : Type} [Nonempty ι] {u : Budget} {r : Hy ℝ}
    (P : Hy (ι → Prop)) (f : Hy (ι → ℝ))
    (h : ∀ i : Hy ι, Ev (P i) → f i ≲[u] r) :
    ∃ R : Hy ℝ, R ≲[u] r ∧ Ev (0 ≤ R) ∧ Ev (∀ i, P i → f i ≤ R) := by
  obtain ⟨C,hC,hp,he⟩ := u.uniform P f (fun _ => r) h
  exact ⟨C * |r|, (u.bound_one.mpr hC).mul_left (.abs .rfl),
    hp.mono (fun p => mul_nonneg p.le (abs_nonneg _)),
    he.mono fun h i hi => (le_abs_self _).trans (h i hi)⟩

theorem spectrum_ball :
    ∃ R : Hy ℝ, Quote (-room.top) R ∧ Ev (0 ≤ R) ∧
      Ev (film.spectrum ⊆ Metric.closedBall 0 R) := by
  obtain ⟨R,hR,hp,he⟩ := ceiling (u := sub) (r := hh ^ (-room.top))
    (fun k => k ∈ film.spectrum) (fun k => ‖k‖) fun k hk =>
      let ⟨_,p⟩ := pitch_spectrum hk
      p.range.upper ok
  exact ⟨R,.of_real hR,hp,he.mono fun h k hk => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact h k hk⟩

theorem ball_fee {a R : Hy ℝ} (h : Quote a R) (hp : Ev (0 ≤ R)) (k : Hy (V 3)) :
    Quote (3*a) (volume.real (Metric.closedBall k R)) := by
  have he : Ev (volume.real (Metric.closedBall k R) = (2*R)^3) := by
    filter_upwards [hp] with _ hp
    rw [Measure.real, Real.volume_pi_closedBall _ hp, Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
  apply Quote.of_real
  ugrow [he, h.real, ok.pos]

theorem spectrum_fee : Quote (-3 * room.top) (volume.real film.spectrum) := by
  obtain ⟨R,hR,hp,he⟩ := spectrum_ball
  simp only [neg_mul, ← mul_neg]
  refine (ball_fee hR hp 0).of_le ?_
  filter_upwards [he] with _ he
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono he (isCompact_closedBall ..).measure_lt_top.ne

theorem spectrum_compact : Ev (IsCompact film.spectrum) :=
  let ⟨_,_,_,he⟩ := spectrum_ball
  he.mono fun h => (isCompact_closedBall ..).of_isClosed_subset isClosed_closure h

theorem envelope {n : Hy ℕ} (hn : Std YY n) : Ev (film.Envelope n) := by
  have hc : Ev (∀ x, ContDiffAt ℝ n film.χ x) :=
    ev_forall.mpr fun x => (motor.χ_typed x n hn).1
  filter_upwards [hc, motor.χ_supp, spectrum_compact] with _ hc hs hk
  exact ⟨fun hx => by_contra fun g => hx (mem_disk.mpr (hs _ g)),
    contDiff_iff_contDiffAt.mpr hc,hk⟩

/-! ## Testing in ordinary coordinates -/

abbrev Slot (s t : Hy ℝ) : Prop := Ev (room.Slot s t)
abbrev Mask (p : Hy ℝ) (m : Hy Band) : Prop := Band.MaskAt p room m

/-- A test point in unscaled coordinates; `q` stores the mixed point, i.e.
output position and input momentum. -/
structure Probe (e s t : Hy ℝ) (q : Hy Phase) : Prop where
  slot : Slot s t
  pitch : Pitch e q.2
  space : Ev (‖q.1‖ ≤ 1)

/-- Normalization by `K` is allowed (frequency `k` comparable over YY). -/
structure Lens (K : Hy ℝ) (k : Hy (V 3)) : Prop where
  pos : Ev (0 < K)
  same : ‖k‖ ≐[Budget.level YY] K

/-- Uncurried symbol in raw arguments. -/
def raw {E : Type} (f : ℝ → ℝ → V 3 → V 3 → E) (z : Args) : E :=
  f z.1 z.2.1 z.2.2.1 z.2.2.2

variable {s t : Hy ℝ} {q : Hy Phase} {K : Hy ℝ}

namespace Probe

variable (h : Probe e s t q)
include h

theorem lens : Lens ‖q.2‖ q.2 := ⟨h.pitch.pos,.rfl,.rfl⟩

theorem test (hl : Lens K q.2) :
    Studio.Test room K e s t q.1 (K⁻¹ • q.2) := by
  refine ⟨h.pitch.range.of_same ok hl.pos
    ⟨hl.same.2.mono level_le_sub,hl.same.1.mono level_le_sub⟩, h.slot, h.space, ?_⟩
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow [hl.same,hl.pos]

theorem tested (hl : Lens K q.2) :
    Tested air film K e s t q.1 (K⁻¹ • q.2) := motor.test (h.test hl)

theorem generates :
    Ev (film.S.Generates air s t q.1 q.2) := by
  filter_upwards [(h.tested h.lens).generates, h.pitch.pos] with _ hg hp
  rwa [smul_inv_smul₀ hp.ne'] at hg

theorem jac : film.S.J s t q.1 q.2 ≐[Budget.level YY] 1 := by
  have he : Ev (film.S.J s t q.1 (‖q.2‖ • ‖q.2‖⁻¹ • q.2) = film.S.J s t q.1 q.2) :=
    h.pitch.pos.mono fun hp => congrArg _ (smul_inv_smul₀ hp.ne' _)
  have hj := (h.tested h.lens).jac
  exact ⟨Budget.Bound.trans (.of_ev_eq (he.mono Eq.symm)) hj.1,
    hj.2.trans (.of_ev_eq he)⟩

theorem bounded (imp : Hy Bool) : Lim ‖film.a imp s t q.1 q.2‖ := by
  refine Budget.Bound.trans (.of_ev_eq ?_) ((h.tested h.lens).bounded imp)
  filter_upwards [h.pitch.pos] with _ hp
  rw [smul_inv_smul₀ hp.ne']

theorem mask {p : Hy ℝ} {m : Hy Band} (hm : Mask p m) : Ev (|m s t q.1 q.2| ≤ 1) := by
  filter_upwards [hm.bounded (h.test h.lens), h.pitch.pos] with _ hb hp
  rwa [smul_inv_smul₀ hp.ne'] at hb

end Probe

/-! ## Deterministic regularity from the engine -/

open scoped ContDiff

omit [Scale] [Scene] in
theorem raw_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {K s t : ℝ} (hp : 0 < K) {x k : V 3} {f : ℝ → ℝ → V 3 → V 3 → E}
    (h : ContDiffAt ℝ n (onScale K f) (s,t,x,K⁻¹ • k)) :
    ContDiffAt ℝ n (raw f) (s,t,x,k) := by
  have e : raw f = (onScale K f) ∘
      (fun z : Args => (z.1,z.2.1,z.2.2.1,K⁻¹ • z.2.2.2)) := by
    funext z; rw [Function.comp_apply, onScale, smul_inv_smul₀ hp.ne']; rfl
  rw [e]
  refine ContDiffAt.comp _ ?_ ?_
  · exact h
  exact (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (contDiffAt_snd.snd.fst.prodMk ((contDiffAt_const (c := K⁻¹)).smul contDiffAt_snd.snd.snd))))

variable {n : Hy ℕ} {m : Hy Band} {p : Hy ℝ}

namespace Probe

variable (h : Probe e s t q) (hn : Std YY n)
include h hn

theorem mask_cd (hm : Mask p m) :
    Ev (ContDiffAt ℝ n (raw m) (s,t,q)) :=
  filter_all _ => raw_cd ¡(h.pitch.pos) ¡((hm.typed (h.test h.lens) n hn).1)

theorem amp_cd (imp : Hy Bool) :
    Ev (ContDiffAt ℝ n (raw (film.a imp)) (s,t,q)) :=
  filter_all _ => raw_cd ¡(h.pitch.pos) ¡(((h.tested h.lens).amp imp n hn).1)

theorem phase_cd : Ev (ContDiffAt ℝ n (raw film.S) (s,t,q)) := by
  filter_upwards [h.pitch.pos, ((h.tested h.lens).phase n hn).1] with _ hp hc
  apply raw_cd hp
  have e : onScale ‖q.2‖ film.S = fun z => phScale ‖q.2‖ film.S z * ‖q.2‖ :=
    funext fun z => (div_mul_cancel₀ _ hp.ne').symm
  rw [e]
  exact hc.mul contDiffAt_const

end Probe

def inputs (p : Stage) : Args := (p.1.1,p.1.2.1,p.1.2.2.1,p.2)

omit [Scale] [Scene] in
theorem inputs_cd (p : Stage) (n : ℕ) : ContDiffAt ℝ n inputs p :=
  contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk
    (contDiffAt_fst.snd.snd.fst.prodMk contDiffAt_snd))

omit [Scale] [Scene] in
private theorem wave_cd {F : Sym} {m : Band} {imp : Bool} {n : ℕ} {p : Stage}
    (hs : ContDiffAt ℝ n (raw F.S) (inputs p))
    (ha : ContDiffAt ℝ n (raw (F.a imp)) (inputs p))
    (hm : ContDiffAt ℝ n (raw m) (inputs p)) :
    ContDiffAt ℝ n (onStage (F.wave m imp)) p := by
  have hc : ContDiff ℝ n Micro.cis := Micro.contDiff_cis
  have hd : ContDiff ℝ n (fun z : Stage => z.1.2.2.2 ⬝ᵥ z.2) := by
    unfold dotProduct
    fun_prop
  have h := inputs_cd p n
  exact (hc.contDiffAt.comp p ((hs.comp p h).sub hd.contDiffAt)).smul
    ((hm.comp p h).smul (ha.comp p h))

theorem wave_cd_ev (hn : Std YY n) (hm : Mask p m) (hw : Slot s t)
    (imp : Hy Bool) (x y k : Hy (V 3)) (hx : Ev (‖x‖ ≤ 1)) :
    Ev (ContDiffAt ℝ n (onStage (film.wave m imp)) ((s,t,x,y),k)) := by
  by_cases hk : Ev (k ∈ film.spectrum)
  · obtain ⟨e,hp⟩ := pitch_spectrum hk
    have h : Probe e s t (x,k) := ⟨hw,hp,hx⟩
    exact filter_all _ => wave_cd ¡(h.phase_cd hn) ¡(h.amp_cd hn imp) ¡(h.mask_cd hn hm)
  · filter_upwards [ev_not.mpr hk] with _ hk
    have he : ∀ᶠ z : Stage in nhds ((s,t,x,y),k), z.2 ∉ film.spectrum :=
      (continuous_snd.continuousAt (x := ((s,t,x,y),k)))
        ((show IsClosed film.spectrum from isClosed_closure).isOpen_compl.mem_nhds hk)
    exact contDiffAt_const (c := (0 : Mtx)) |>.congr_of_eventuallyEq
      (he.mono fun z hz => film.wave_zero _ _ _ _ _ _ hz)

theorem regular (hn : Std YY n) (hm : Mask p m) (hw : Slot s t) :
    Ev (film.Regular n m s t) := by
  have he : Ev (∀ imp x y k, ‖x‖ ≤ 1 →
      ContDiffAt ℝ n (onStage (film.wave m imp)) ((s,t,x,y),k)) :=
    ev_forall.mpr fun imp => ev_forall.mpr fun x => ev_forall.mpr fun y => ev_forall.mpr fun k =>
      ev_imp.mpr (wave_cd_ev hn hm hw imp x y k)
  exact filter_all _ => ⟨¡(envelope hn),¡he⟩

theorem regular_all (hn : Std YY n) (hm : Mask p m) :
    Ev (∀ s t, room.Slot s t → film.Regular n m s t) :=
  ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr (regular hn hm)

theorem well (hn : Std YY n) {G : Hy Grid} {M : Hy Masks}
    (hm : AllowsAt p room M G) : Ev (film.Well n room M G) := by
  have he : Ev (∀ i ∈ G.steps, ∀ s t, room.Slot s t → film.Regular n (M i) s t) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => regular_all hn (hm i hi)
  exact filter_all _ => ⟨¡(envelope hn), fun i hi s t => (¡he) i hi s t⟩

/-! ## Short steps -/

/-- One step with its data. -/
structure Take where
  s : ℝ
  t : ℝ
  imp : Bool
  m : Band

namespace Take

def tap (T : Take) (F : Sym) : SpK :=
  F.kernel T.m T.imp T.s T.t

def pic (T : Take) (F : Sym) (x y k : V 3) : Mtx :=
  F.pic T.m T.imp T.s T.t x y k

def gate (T : Take) (F : Sym) (q : Phase) : Prop :=
  F.Gate T.m T.imp T.s T.t q.1 q.2

def trim (T : Take) (b : Band) : Take :=
  { T with m := T.m * b }

section

omit [Scale] [Scene]
variable (T : Take) (F : Sym) (b : Band) (q : Phase)

theorem gate_trim :
    (T.trim b).gate F q ↔ T.gate F q ∧ b T.s T.t q.1 q.2 ≠ 0 := by
  constructor
  · intro h
    have he : T.m T.s T.t q.1 q.2 * b T.s T.t q.1 q.2 ≠ 0 := h.mask
    exact ⟨⟨h.amp,left_ne_zero_of_mul he,h.aperture⟩,right_ne_zero_of_mul he⟩
  · rintro ⟨hg,hb⟩
    exact ⟨hg.amp,mul_ne_zero hg.mask hb,hg.aperture⟩

end

end Take

structure Ready (p : Hy ℝ) (T : Hy Take) : Prop where
  slot : Slot T.s T.t
  mask : Mask p T.m

abbrev Passes (T : Hy Take) (q : Hy Phase) := Ev (T.gate film q)

variable {T : Hy Take}

theorem passes_probe (hg : Passes T q) (hw : Slot T.s T.t) :
    ∃ e : Hy ℝ, Probe e T.s T.t q := by
  obtain ⟨e,p⟩ := motor.band (k := q.2) (x := q.1) (s := T.s) (t := T.t) (imp := T.imp)
    (hg.mono (·.amp))
  refine ⟨e,hw,p,?_⟩
  exact filter_all _ => ((¡motor.χ_supp) q.1 (¡hg).aperture).trans (by darith)

namespace Ready

variable (h : Ready p T)
include h

theorem regular (hn : Std YY n) : Ev (film.Regular n T.m T.s T.t) :=
  Rig.regular hn h.mask h.slot

theorem nice : Ev ((T.tap film).Nice) :=
  (h.regular (.const 0)).mono fun h => h.nice _

theorem probe (hg : Passes T q) : ∃ e : Hy ℝ, Probe e T.s T.t q :=
  passes_probe hg h.slot

theorem mono {r : Hy ℝ} (he : Ev (p ≤ r)) : Ready r T :=
  ⟨h.slot,h.mask.mono ok he⟩

theorem trim (hm : Mask p m) : Ready p (T.trim m) :=
  ⟨h.slot,mask_mul h.mask hm⟩

end Ready

namespace Take

/-- Amplitude factors independent of the input position. -/
def head (T : Take) (F : Sym) (x k : V 3) : Mtx :=
  F.χ x • T.m T.s T.t x k • F.a T.imp T.s T.t x k

omit [Scale] [Scene] in
theorem gate_of_head {T : Take} {F : Sym} {x k : V 3}
    (h : T.head F x k ≠ 0) : T.gate F (x,k) := by
  change F.Gate T.m T.imp T.s T.t x k
  constructor <;> intro he <;> apply h <;> simp [head, he]

open Real Micro

omit [Scale] [Scene] in
theorem pic_head (T : Take) (F : Sym) (x y k : V 3) :
    T.pic F x y k =
      cis (F.phase T.s T.t x y k) • ((2*π)^3)⁻¹ • F.χ y • T.head F x k := by
  rw [pic, Sym.pic, Sym.paint, head, div_eq_inv_mul, mul_comm (F.χ x), mul_smul, mul_smul]

end Take

theorem Ready.head_bound (h : Ready p T) (x k : Hy (V 3)) :
    Lim ‖T.head film x k‖ := by
  by_cases he : Ev (T.head film x k = 0)
  · exact Budget.Bound.trans (.of_ev_eq (he.mono fun h => norm_eq_zero.mpr h)) .zero
  obtain ⟨e,g⟩ := h.probe (q := (x,k)) ((ev_not.mpr he).mono Take.gate_of_head)
  simp only [Take.head,norm_smul]
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (motor.χ_bound.all x)).mul_left
    ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) (g.mask h.mask)).mul_left
      (g.bounded T.imp))

open Micro

theorem Ready.pic_bound (h : Ready p T) (x y k : Hy (V 3)) :
    Lim ‖T.pic film x y k‖ := by
  simp only [Take.pic_head, norm_smul, norm_cis, one_mul]
  exact (Budget.Bound.const _).mul_left
    ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) (motor.χ_bound.all y)).mul_left
      (h.head_bound x k))

theorem Ready.tap_eq (h : Ready p T) :
    Ev (∀ x y, T.tap film x y = ∫ k in film.spectrum, T.pic film x y k) := by
  filter_upwards [h.regular (.const 0)] with _ g
  intro x y
  rw [Take.tap, g.kernel_eq_pic, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  exact fun _ hk => film.pic_zero _ _ _ _ _ _ hk

theorem Ready.tap_bound (h : Ready p T) (x y : Hy (V 3)) :
    Quote (-3 * room.top) (T.tap film x y) := by
  have he := Quote.integral (f := T.pic film x y)
    (spectrum_compact.mono fun h => h.measure_lt_top) spectrum_fee fun k _ =>
      Quote.of_lim (h.pic_bound x y k)
  simp only [add_zero] at he
  exact he.congr (h.tap_eq.mono fun g => (g x y).symm)

theorem spectrum_small : volume.real film.spectrum ≲[powb] 1 :=
  (spectrum_fee.real.mono sub_le_powb).trans
    (ok.powb_rpow (motor.valid.std_top.map (-3 * ·))).1

theorem Ready.tap_modest (h : Ready p T) (x y : Hy (V 3)) : Modest (T.tap film x y) :=
  (h.tap_bound x y).modest (motor.valid.std_top.map (-3 * ·))

/-! ## Input Lipschitz bound -/

omit [Scale] [Scene] in
theorem mvt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Budget} {D : Hy ℝ} {x y : Hy E} {f : Hy (E → F)}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z‖ ≲[u] D) :
    ‖f y - f x‖ ≲[u] D * ‖y-x‖ := by
  obtain ⟨R,hR,_,he⟩ := ceiling (fun z => z ∈ segment ℝ x y)
    (fun z => ‖fderiv ℝ f z‖) fun z hz => (h z hz).2
  have hd : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).1
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hR.mul .rfl)
  exact filter_all _ =>
    (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le ¡hd ¡he
      (left_mem_segment ..) (right_mem_segment ..)

theorem aperture_lip (z y : Hy (V 3)) :
    ‖film.χ z - film.χ y‖ ≲[sub] ‖z-y‖ := by
  refine Budget.Bound.trans (y := 1 * ‖z-y‖) ?_ (.of_ev_eq (.of_forall (one_mul _)))
  refine mvt fun w _ => ⟨?_,?_⟩
  · exact ((motor.χ_typed w).jet (.const 1)).1.mono fun h => h.differentiableAt (by simp)
  · simpa only [sub_self, Real.rpow_zero] using (motor.χ_typed w).fderiv.val

omit [Scale] [Scene] in
theorem dot_bound {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ Fintype.card ι * (‖x‖ * ‖y‖) := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (abs_mul _ _).le.trans (mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i)
      (abs_nonneg _) (norm_nonneg _)))

open scoped Real

omit [Scale] [Scene] in
private theorem pic_diff (F : Sym) (T : Take) (x z y k : V 3) (hy : |F.χ y| ≤ 1) :
    ‖T.pic F x z k - T.pic F x y k‖ ≤
      (‖F.χ z - F.χ y‖ + Fintype.card (Fin 3) * (‖z-y‖ * ‖k‖)) *
        (‖((2*π)^3)⁻¹‖ * ‖T.head F x k‖) := by
  let c (w : V 3) := cis (F.phase T.s T.t x w k)
  let A := ((2*π)^3)⁻¹ • T.head F x k
  have e (w) : T.pic F x w k = c w • F.χ w • A := by
    rw [Take.pic_head, smul_comm _ (F.χ w) (T.head F x k)]
  rw [e, e, add_mul, ← norm_smul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c z • F.χ y • A) _).trans ?_
  rw [← smul_sub, ← sub_smul, norm_smul, show ‖c z‖ = 1 from norm_cis _, one_mul,
    norm_smul, ← sub_smul, norm_smul (c z - c y)]
  refine add_le_add le_rfl (mul_le_mul ((norm_cis_sub_le ..).trans ?_) ?_ (norm_nonneg _)
    (by positivity))
  · rw [Sym.phase, Sym.phase, sub_sub_sub_cancel_left, abs_sub_comm, ← sub_dotProduct]
    exact dot_bound _ _
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg A) hy

theorem Ready.tap_lip (h : Ready p T) (x z y : Hy (V 3)) :
    ‖T.tap film x z - T.tap film x y‖ ≲[powb] ‖z-y‖ := by
  let f : Hy (V 3 → Mtx) := fun k => T.pic film x z k - T.pic film x y k
  have e : Ev (T.tap film x z - T.tap film x y = ∫ k in film.spectrum, f k) := by
    filter_upwards [h.tap_eq, h.regular (.const 0)] with _ he hr
    rw [he, he]
    exact (integral_sub (hr.integrable_pic T.imp x z).integrableOn
      (hr.integrable_pic T.imp x y).integrableOn).symm
  refine Budget.Bound.trans (.of_ev_eq (e.mono fun e => congrArg _ e))
    (pay (spectrum_compact.mono fun s => s.measure_lt_top) spectrum_small fun k hk => ?_)
  simp only [one_mul]
  obtain ⟨_,pk⟩ := pitch_spectrum hk
  have g := motor.χ_bound.all y
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (g.mono (fun g => pic_diff film T x z y k g))) ?_
  exact (((aperture_lip z y).mono sub_le_powb).add
    ((Budget.Bound.const _).mul_left (.mul_right .rfl pk.modest))).mul_right
    ((Budget.Bound.const _).mul_left ((h.head_bound x k).mono level_le_powb))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig
