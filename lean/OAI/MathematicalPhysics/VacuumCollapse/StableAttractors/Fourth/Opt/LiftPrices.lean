module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Panel prices and ink tools

Collect budget estimates for a poised panel satisfying the price rules.
Also provide a carrier cutoff, and tools such as `ink_line` for gaining a
width by Taylor while controlling all the symbol costs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

namespace Lift
open scoped Dominance

open Ep (K)
open Warp Sheaf Set Filter Topology
open scoped Accelerate

open Opt.Frame (b)

public lemma pd_phase (ν) {ξ : X 4 → X 4} {x} (hf : DifferentiableAt ℝ ξ x) (j) :
    pd j (phase ν ξ) x = pd j ξ x 0 - ν * axis (X 4) j 0 := by
  let π : X 4 →L[ℝ] ℝ := ν • Axes.coord 0
  change pd j (fun z => ξ z 0 - π z) x = _
  rw [pd_sub _ (by fun_prop) π.differentiableAt, pd_apply _ hf, pd_of _ π.hasFDerivAt]
  rfl

section
open Ledger
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
variable {B : Ledger} {n i : ℕ} {f : ℋ (X 4 → ℝ)} {x : ℋ E}
  {o v : ℋ (E → X 4)} {c : ℋ (ι → ℝ)} {s : ℋ ℝ}

omit [Fintype ι] in
public lemma vanishes {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℋ (E → F)} (e : Ev (g =ᶠ[𝓝 x] fun _ => 0)) :
    B.Ink n i g x c s :=
  Ink.congr (.const' .zero) e

/-- Taylor in ink: the output inherits any size gained by the derivative
along the chord and the initial restriction, at exactly the input tick. -/
public lemma ink_line
    (ho : UCAt ⊤ o x) (hv : UCAt ⊤ v x)
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) → UCAt ⊤ f (o x + t • v x))
    (init : B.Ink n i (fun z => f (o z)) x c s)
    (terms : ∀ (t : ℋ ℝ), Ev (t ∈ Icc 0 1) → ∀ j, B.Ink n i
      (fun z => v z j * pd j f (o z + t • v z)) x c s) :
    B.Ink n i (fun z => f (o z + v z)) x c s := by
  intro tier
  have h : B.g.Sym (B.order tier n) (fun z => f (o z + v z) - f (o z)) x
      (fun j => B.loss tier i * c j) (B.loss tier i * s) := by
    refine Gauge.sym_difference (f := fun _ => f) ?_ (ho.lower le_top) ?_ ?_
    · intro t ht
      simp only [add_sub_cancel_left]
      exact ((hf t ht).comp (f := Prod.snd) (x := (x, o x + t • v x))
        (.of_ev (.all contDiffAt_snd))).lower le_top
    · simp only [add_sub_cancel_left]
      exact hv.lower le_top
    · simp only [add_sub_cancel_left]
      exact fun t ht j => terms t ht j tier
  simpa only [sub_add_cancel] using h.add (init tier)

omit [Fintype ι] in
public lemma stroke_scale {f : ℋ (E → ℝ)}
    (h : B.Stroke n i f x c s) (a : ℋ ℝ) :
    B.Stroke n i (fun z => a * f z) x c (a * s) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := .lsmul ℝ ℝ
  have ha : B.g.Dom (L a) a := Gauge.Dom.refl.clm L
  intro t
  exact ((h t).map ha).mono (by dominance only)

end

open Ledger Ribbon
variable [Epoch] {q : Bill} {R : Region} {p : ℋ Panel} {x : ℋ (X 4)}

section
variable (B : Ledger) (R : Region) (p : ℋ Panel)

/-- Basic inputs on a panel (all types of crossings). -/
public structure SetUp : Prop extends Poised B p, Fees B R where
  same_rate : Ev (p.R = B.loss .sharp 980)
  margin : K.g.Dom (loss R ^ (10^50 : ℝ) * p.ℓ) 1
  waist : K.Modt p.ℓ⁻¹

end

namespace SetUp
variable (h : SetUp q.book R p)
include h

public lemma residue : K.g.Dom ((loss R)^20 * p.ℓ) 1 := by
  dominance only [h.margin, h.loss_ge]

public lemma fees : K.g.Dom ((rate q.book) ^ (10^9)) (loss R) := by
  have gr := q.book.growth Tier.sharp (show 990 ≤ 1200 by decide)
  unfold rate
  dominance only [h.budget, gr, (h.large .sharp 1200).1]

public lemma rates : K.g.Dom (rate q.book) (loss R) := by
  dominance only [h.fees, h.loss_ge]

public lemma rp : K.g.Dom p.R (loss R) := by
  have : K.g.Dom p.R (rate q.book) := by
    unfold rate
    dominance only [h.same_rate, q.book.growth .sharp (show 980 ≤ 990 by decide)]
  exact this.trans h.rates

public lemma phase_soft : K.g.Dom (p.Ω * p.ℓ^2) (loss R) := by
  exact h.phase.trans ((q.book.growth .sharp (show 600 ≤ 990 by decide)).trans h.rates)

omit h [Epoch] in
public lemma service_line {p : Panel} (v : Valid p) {x y : X 4} (hx : x ∈ p.target)
    (tail : X.tail y = X.tail x) (near : dist (y 0) (x 0) ≤ p.R⁻¹) :
    y ∈ p.dom := by
  refine v.fits x hx ⟨?_, near, ?_⟩
  · rw [show y 1 = x 1 from congrFun tail 0]
    exact ⟨(v.start x hx).le, le_rfl⟩
  · rw [tail, dist_self]
    exact dist_nonneg.trans near

public lemma target_ok (hx : Ev (x ∈ p.target)) : Ev (x ∈ p.dom) := by
  evt [h.valid, hx] with v hx
  refine service_line v hx rfl ?_
  rw [dist_self]
  exact inv_nonneg.mpr (zero_le_one.trans v.pos.2.2.1)

public lemma cheap (i) : K.g.Dom (loss R) (Opt.cap (loss R) p.ℓ i) := by
  by_cases e : i.val < 2
  · simp only [Opt.cap, ite_eq_left e]
    exact .refl
  · simp only [Opt.cap, ite_eq_right e]
    dominance only [h.ell, h.ell_small]

end SetUp

/-! ## Widths, then the middle axis -/

@[expose] public def middle (p : Panel) (x : X 4) : X 4 :=
  X.cons (x 0) (X.cons (x 1) p.mid)

namespace SetUp

variable (h : SetUp q.book R p) (hx : Ev (x ∈ p.dom))
include h hx

public lemma chT (i) :
    K.g.Dom (p.d x) (p.χ i * p.T (x 1) i) ∧
    K.g.Dom (p.χ i) 1 ∧ K.g.Dom (p.T (x 1) i) 1 :=
  (h.gain x hx).2 i

public lemma note_lo (j) : K.g.Dom (1 : ℋ ℝ) (note p x j) :=
  (h.fee_lo x j).trans (h.key_le_clef hx (.inl j))

omit h hx [Epoch] in
public lemma note_screen (p : Panel) (x : X 4) (i) :
    note p x (screen i) = (b p x * p.T (x 1) i)⁻¹ := by
  unfold note
  rw [div_eq_mul_inv, mul_inv]
  fin_cases i <;> rfl

omit h hx [Epoch] in
public lemma note_lot (p : Panel) (x : X 4) {j : Fin 4} (hj : j.val < 2) :
    note p x j = 1 := by
  unfold note fee
  rw [ite_eq_left hj]
  fin_cases j <;> first | exact div_one _ | contradiction

public lemma dpay : K.Modt (p.d x)⁻¹ := by
  dominance only [h.rough x hx, h.moderate .coarse 920]

omit hx in
public lemma bpay (x : ℋ (X 4)) : K.Modt (b p x)⁻¹ := by
  dominance only [h.waist, h.ell, h.b_floor x]

section
omit h hx [Epoch]

@[expose] public def delta (p : Panel) (x : X 4) : X 4 := x - middle p x

public lemma delta_u (p : Panel) (x : X 4) (j : Fin 4) (hj : j.val < 2) : delta p x j = 0 := by
  fin_cases j <;> first | exact sub_self _ | contradiction

public lemma middle_scr (p : Panel) (x : X 4) (i) : middle p x (screen i) = p.mid i := by
  fin_cases i <;> rfl

public lemma delta_scr (p : Panel) (x : X 4) (i) :
    delta p x (screen i) = x (screen i) - p.mid i := by
  fin_cases i <;> rfl

public lemma trans_scr (p : Panel) (x : X 4) (i) :
    transverse p x i = p.χ i * delta p x (screen i) := by
  fin_cases i <;> rfl

public lemma unscreen (j : Fin 4) (h : ¬j.val < 2) : ∃ i, j = screen i := by
  fin_cases j <;> first | contradiction | decide

end

variable {n : ℕ}

lemma delta_stroke (i) : q.book.Stroke n 0
    (fun z => delta p z (screen i)) x (note p x) (b p x * p.T (x 1) i) := by
  simp only [delta_scr, sub_eq_add_neg]
  refine .add (.coord_self (screen i) ?_) (fun _ => .const _)
  conv => arg 3; intro; rw [note_screen]
  dominance only [q.book.paid .sharp 0, h.chT hx i, h.dpos hx, h.b_pos x]

public lemma transverse_stroke (i) : q.book.Stroke n 0
    (fun z => transverse p z i) x (note p x)
    (p.χ i * (b p x * p.T (x 1) i)) := by
  simp only [trans_scr]
  exact stroke_scale (h.delta_stroke hx i) _

omit [Epoch] h hx in
lemma width_small {p : Panel} {x : X 4} (hp : 0 < p.ℓ) (hx : b p x < 1) :
    ‖transverse p x‖ ≤ b p x :=
  (le_add_of_nonneg_left hp.le).trans
    ((min_le_iff.mp (le_refl (b p x))).resolve_left hx.not_ge)

omit hx in
public lemma trans_lt (hl : Ev (b p x < 1)) : K.g.Dom (transverse p x) (b p x) :=
  Gauge.Dom.of_le ((h.ell.and hl).mono fun hp => (width_small hp.1 hp.2).trans (le_abs_self _))

public lemma trans_ink (hl : Ev (b p x < 1)) : q.book.Ink n 0
    (transverse p) x (note p x) (b p x) := by
  apply Ink.pi
  intro i
  refine ((h.transverse_stroke hx i).mono ?_).ink ?_
  · dominance only [h.chT hx i]
  · exact ((h.trans_lt hl).clm (.proj i)).trans (by dominance only [q.book.paid .sharp 0])

public lemma delta_ink (hl : Ev (b p x < 1)) (i) : q.book.Ink n 0
    (fun z => delta p z (screen i)) x (note p x) (b p x / p.χ i) := by
  refine ((h.delta_stroke hx i).mono ?_).ink ?_
  · dominance only [h.chT hx i, h.dpos hx]
  · have : K.g.Dom (p.χ i * delta p x (screen i)) (b p x) := by
      simp only [← trans_scr]
      exact (h.trans_lt hl).clm (.proj i)
    dominance only [this, h.chT hx i, h.dpos hx, q.book.paid .sharp 0]

end SetUp

/-! ## Selecting the carrier core

Cut off at transverse distance tick 500 times the waist. -/

def bulb : ContDiffBump (0 : X 2) := ⟨1, 2, by norm_num, by norm_num⟩

@[expose] public def reach [Cur] (q : Bill) (p : Panel) : ℝ :=
  q.book.loss .sharp 500 * p.ℓ

public def clip [Cur] (q : Bill) (p : Panel) (x : X 4) : ℝ :=
  bulb ((reach q p)⁻¹ • transverse p x)

public lemma clip_bound [Cur] (q : Bill) (p : Panel) (x : X 4) :
    clip q p x ∈ Icc (0 : ℝ) 1 :=
  ⟨bulb.nonneg, bulb.le_one⟩

omit [Epoch] in
public lemma b_cont (p : Panel) : Continuous (b p) := by
  unfold b X.tail; fun_prop

namespace SetUp

variable (h : SetUp q.book R p)
include h

public lemma reach_ok :
    Ev (0 < p.ℓ ∧ p.ℓ ≤ reach q p ∧ 3 * reach q p ≤ p.R * p.ℓ ∧ p.R * p.ℓ < 1) := by
  unfold reach
  refine h.ell.and (.and ?_ (.and ?_ ?_))
  · evt [h.ell, (h.large .sharp 500).1] with e h
    exact le_mul_of_one_le_left e.le h
  · dominance only [h.ell, h.large .sharp 500, q.book.wide .sharp 500,
      q.book.growth .sharp (show 500+1 ≤ 980 by decide), h.same_rate, (h.large .sharp 980).1]
  · dominance only [h.ell, h.r, h.same_rate,
      q.book.growth .sharp (show 980 ≤ 1200 by decide), h.large .sharp 1200,
      h.budget, h.loss_ge, h.margin]

public lemma clip_outer : Ev (∀ x, 3 * reach q p < b p x → clip q p x = 0) := by
  evt [h.reach_ok] with hr
  intro x hx
  have : 3 * reach q p < p.ℓ + ‖transverse p x‖ := hx.trans_le (min_le_right ..)
  have pos := hr.1.trans_le hr.2.1
  apply bulb.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ pos]
  change reach q p * 2 ≤ _
  linarith only [this, hr.2.1]

omit [Epoch] h in
lemma bulb_fits {p : Panel} {x : X 4} {r s : ℝ} (hp : 0 < p.ℓ) (hr : 0 < r)
    (hs : s*r < 1) (hw : b p x ≤ s*r) :
    r⁻¹ • transverse p x ∈ Metric.closedBall 0 s := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hr, mul_comm r]
  exact (width_small hp (hw.trans_lt hs)).trans hw

public lemma clip_inner : Ev (∀ x, b p x < reach q p → clip q p x = 1) := by
  evt [h.reach_ok] with hr
  intro x hx
  have r1 := hr.2.2.1.trans_lt hr.2.2.2
  have pos := hr.1.trans_le hr.2.1
  have fits : 1 * reach q p < 1 := by linarith only [r1]
  apply bulb.one_of_mem_closedBall
  exact bulb_fits (s := 1) hr.1 pos fits (by rw [one_mul]; exact hx.le)

public lemma clip_ink (hx : Ev (x ∈ p.dom)) :
    q.book.Ink 34 2 (clip q p) x (note p x) 1 := by
  by_cases hc : Ev (3 * reach q p < b p x)
  · apply vanishes
    evt [h.clip_outer, hc] with h hc
    filter_upwards [(b_cont p).continuousAt.eventually (lt_mem_nhds hc)] with z hz
    exact h z hz
  have hb : Ev (b p x ≤ 3 * reach q p) := (Ev.not_iff.mpr hc).mono (fun h => not_lt.mp h)
  have hl : Ev (b p x < 1) := by
    evt [h.reach_ok, hb] with hr e
    exact (e.trans hr.2.2.1).trans_lt hr.2.2.2
  have hu := (Ink.hyper (reach q p)⁻¹).smul (h.trans_ink (n := 34) hx hl)
  apply Ink.smooth (g := bulb) (hu.mono (by dominance only [hb, h.b_pos x]))
    (S := Metric.closedBall 0 3) (fun _ _ => bulb.contDiff.contDiffAt)
  apply Gauge.Safe.of_compact (isCompact_closedBall ..)
  evt [h.reach_ok, hb] with hr e
  exact bulb_fits hr.1 (hr.1.trans_le hr.2.1) (hr.2.2.1.trans_lt hr.2.2.2) e

end SetUp

/-! ## Ink composition helpers -/

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [Epoch]

/-- Absorb all moderate costs into powers of a rapid decay profile. -/
public lemma sym_rapid {f : ℋ (E → F)} {x : ℋ E} {c d : ℋ (ι → ℝ)} {a r : ℋ ℝ}
    (hf : ∀ j : ℕ, K.g.Sym ⊤ f x c (a * r ^ j))
    (hr : ¬ K.g.Dom (1 : ℋ ℝ) r)
    (hc : ∀ i, ∃ e : ℝ, K.g.Dom (c i) (K.val ^ e * d i))
    (e : ℝ) :
    K.g.Sym ⊤ f x d (a * K.val ^ e) := by
  refine ⟨(hf 0).uc, ?_⟩
  intro w hw h
  obtain ⟨b, hb⟩ : ∃ b : ℝ, K.g.Dom (w.map c).prod (K.val ^ b * (w.map d).prod) := by
    clear hw h
    induction w with
    | nil =>
      refine ⟨0, ?_⟩
      simp only [List.map_nil, List.prod_nil, Real.rpow_zero, mul_one]
      exact .refl
    | cons i w ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨z, hz⟩ := hc i
      refine ⟨z+b, ?_⟩
      simp only [List.map_cons, List.prod_cons]
      dominance only [hb, hz]
  have hz : ¬ K.Lo 0 r := by dominance only [hr]
  obtain ⟨m, hm, hb'⟩ := Scale.not_lo_iff.mp hz
  obtain ⟨j, hj⟩ := exists_nat_gt ((e-b)/m)
  have lt : ↑j * m < e-b := (div_lt_iff_of_neg hm).mp hj
  refine ((hf j).bound w hw).trans ?_
  dominance only [hb, hb', lt]

variable {B : Ledger} {n i : ℕ} {x : ℋ E} {f : ℋ (E → F)}
  {c c' : ℋ (ι → ℝ)} {s s' : ℋ ℝ}

/-- Read a feed with costs and size that already include a tick. -/
public lemma feed (h : B.g.Sym ⊤ f x c s)
    (hc : ∀ j, B.g.Dom (c j) (B.loss .sharp i * c' j))
    (hs : B.g.Dom s (B.loss .sharp i * s')) :
    B.Ink n i f x c' s' :=
  fun t => ((h.lower le_top).cost fun j => (hc j).trans ((B.rich t i).mul_right (c' j))).mono
    (hs.trans ((B.rich t i).mul_right s'))

end

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : Ledger} {n i : ℕ} {f : ℋ (X 4 → F)} {s : ℋ ℝ}
omit [Epoch]

public lemma lift_stroke (θ : ℋ ℝ) (h : B.Stroke n i f x (note p x) s) :
    B.Stroke n i (fun z : Y => f z.1) (x, θ) (clef p x) s := by
  intro t
  apply ((h t).liftLeft (d := fun _ => B.loss t i * 1)).cost
  rintro (j|j) <;> exact .refl

public lemma lift_note (θ : ℋ ℝ) (h : B.Ink n i f x (note p x) s) :
    B.Ink n i (fun z : Y => f z.1) (x, θ) (clef p x) s :=
  (lift_stroke θ h.stroke).ink h.val

lemma spread (B : Ledger) (i n : ℕ) :
    B.g.Dom (B.loss .sharp i ^ (100^n)) (B.loss .sharp (i+n)) := by
  induction n with
  | zero => simp only [pow_zero, pow_one, add_zero]; exact .refl
  | succ n ih =>
    conv => arg 2; intro; rw [pow_succ 100 n, pow_mul]
    exact (ih.pow 100).trans (B.wide .sharp _)

end

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Bill.jump (q : Bill) (i j : ℕ)
    (h : i + 20 ≤ j := by decide) :
    K.g.Dom (q.book.loss .sharp i ^ (10^40)) (q.book.loss .sharp j) :=
  (spread q.book i 20).trans (q.book.growth .sharp h)

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Bill.step (q : Bill) (i j : ℕ)
    (h : i < j := by decide) :
    K.g.Dom (q.book.loss .sharp i ^ 100) (q.book.loss .sharp j) :=
  (q.book.wide .sharp i).trans (q.book.growth .sharp h)

end Lift

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt
