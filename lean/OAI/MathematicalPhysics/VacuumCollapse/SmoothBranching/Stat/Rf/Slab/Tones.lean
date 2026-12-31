module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Fields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Vertices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Dyadic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab.Allowance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.MGrow

/-!
# Frequency regions and power counting in the Rf field estimates

The estimates to be proved are for arrays as in `Blocks`, evolving with
the statistical field equations (`IsFields`). These will control many
orientations of the slots, even with some parameters open, to handle
nonlinear interactions as well as high probability evaluation. We
organize the estimates around a few arithmetic checks. See Rf5–8.

* Here: dyadic vocabulary, two modes of estimates and prices for interactions.
* In particular: the tight (sharp-budget) cubic bounds, used when
  considering pairs with the linear part of V in a stress computation
  (cf. Rf7).
* Later: the estimates themselves, in particular how to pay for a Q or C
  interaction (including contractions) given such prices.

See `QDeal`, `CDeal`. They describe the cost of an interaction given the
locations, fees and orientations of its inputs. For Q there's a choice
between a direct estimate and taking advantage of the normal form.
For instance `Loose.h_good` says that, in Q(A,Z⁻), when we can pay the
volume on the Z port, we attain the good fee for H. Failing that, if the
Z input itself can meet the mixed fee, we can use `Loose.h_costly` and
get a weaker H estimate. And `Tight.deal_v` describes Q(A,Z⁺) in an
estimate going after the sharper price on V¹.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped MGrow

open Micro Ultra
open Freq (N)

variable [Freq]

/-- A choice of LP dyad. -/
structure Tone where
  p : Hy ℝ
  dyad : Dyad p

namespace Tone

variable (u : Tone)

theorem pos : Ev (0 < u.p) := u.dyad.pos
theorem one : Ev (1 ≤ u.p) := u.dyad.one_le
theorem tame : Tame u.p := u.dyad.tame

def High : Prop := 1 ≺ₛ u.p
def Upper : Prop := u.p ≲ₛ N
def Hard : Prop := N ≲ₛ u.p ∧ u.p ≲ₛ N
def Warm : Prop := N ^ (0.46 : ℝ) ≲ₛ u.p ∧ u.p ≲ₛ N

/-- Active frequency range of a grade. -/
abbrev Active (b : Grade) : Prop := b.ActiveDyad u.p

/-- Can interact via propagation without a Tiny coefficient. -/
def Near (v : Tone) : Prop := ¬BandFar u.p v.p

theorem near_refl : u.Near u := fun h => h.1 ⟨.rfl, .rfl⟩

variable {u v : Tone}

theorem Warm.upper (h : u.Warm) : u.Upper := h.2

theorem Warm.high (h : u.Warm) : u.High := by
  unfold High
  fgrow [h.1, Freq.huge.pos, Freq.large]

theorem Hard.upper (h : u.Hard) : u.Upper := h.2

theorem Hard.warm (h : u.Hard) : u.Warm := by
  mgrow [h, Freq.huge.pos, Freq.large] unfolding [Warm, Hard]

theorem Hard.high (h : u.Hard) : u.High := h.warm.high

theorem Active.upper {b : Grade} (h : u.Active b) : u.Upper := h.2

theorem Active.warm {b : Grade} (h : u.Active b) : u.Warm := by
  cases b <;> first | exact h | exact Hard.warm h

theorem hard_active : u.Hard ↔ u.Active .a := Iff.rfl

theorem Hard.active (h : u.Hard) (b : Grade) : u.Active b := by
  cases b <;> first | exact h.warm | exact h

theorem warm_active : u.Warm ↔ u.Active .z := Iff.rfl

theorem Near.of (h : u.p ≐[sharp] v.p) : u.Near v := fun k => k.1 h

theorem Near.symm (h : u.Near v) : v.Near u := fun k => h k.symm

theorem Near.sharp (h : u.Near v) (hu : u.High) : u.p ≐[sharp] v.p :=
  by_contra fun k => h ⟨k, .inl hu⟩

variable [Later]

theorem Near.soft (h : u.Near v) : u.p ≐ₛ v.p := by
  have h' {u v : Tone} (h : u.Near v) : u.p ≲ₛ v.p := by
    by_cases hu : u.High
    · exact (h.sharp hu).1.mono sharp_le
    mgrow [hu, v.one] unfolding [High]
  exact ⟨h' h, h' h.symm⟩

theorem Upper.mono (hu : u.Upper) (h : u.Near v) : v.Upper := h.soft.2.trans hu

theorem High.mono (hu : u.High) (h : u.Near v) : v.High :=
  fun k => hu (h.soft.1.trans k)

theorem Hard.mono (hu : u.Hard) (h : u.Near v) : v.Hard :=
  ⟨hu.1.trans h.soft.1, hu.upper.mono h⟩

theorem Warm.mono (hu : u.Warm) (h : u.Near v) : v.Warm :=
  ⟨hu.1.trans h.soft.1, hu.upper.mono h⟩

theorem Active.mono {b : Grade} (hu : u.Active b) (h : u.Near v) : v.Active b :=
  ⟨hu.1.trans h.soft.1, hu.upper.mono h⟩

end Tone

/-! ## Preliminary geometry -/

namespace Tone

/-- A possible encounter at the Q vertex. -/
abbrev Tri (p q o : Tone) := Triangle p.p q.p o.p

/-- Likewise the C vertex. -/
abbrev Join (p q r o : Tone) := Quad p.p q.p r.p o.p

variable {p q r o : Tone}

theorem Upper.of_low (h : ¬p.High) : p.Upper := by
  mgrow [h, Freq.large] unfolding [High, Upper]

variable [Later]

theorem Tri.upper (h : Tri p q o) (hp : p.Upper) (hq : q.Upper) : o.Upper := by
  by_cases ho : o.High
  · exact ((h.out ho).mono sharp_le).trans (.max hp hq)
  exact .of_low ho

theorem Join.upper (h : Join p q r o) (hp : p.Upper) (hq : q.Upper) (hr : r.Upper) :
    o.Upper := by
  by_cases ho : o.High
  · exact ((h.out ho).mono sharp_le).trans (.max (.max hp hq) hr)
  exact .of_low ho

theorem Tri.hard_left (h : Tri p q o) (hp : p.Hard) (hq : q.p ≺ₛ N) : o.Hard := by
  have k := (h.fst hp.high).mono sharp_le
  refine ⟨?_, h.upper hp.upper hq.bound⟩
  mgrow [k, hp.1, hq]

theorem Tri.hard_right (h : Tri p q o) (hp : p.p ≺ₛ N) (hq : q.Hard) : o.Hard := by
  have k := (h.snd hq.high).mono sharp_le
  refine ⟨?_, h.upper hp.bound hq.upper⟩
  mgrow [k, hp, hq.1]

theorem Tri.low_output (h : Tri p q o) (hp : p.Hard) (hq : q.Upper)
    (ho : o.p ≺ₛ N) : q.Hard := by
  have k := (h.fst hp.high).mono sharp_le
  refine ⟨?_, hq⟩
  mgrow [k, hp.1, ho]

end Tone

variable {I : Type}

namespace Cut

/-- Restriction from the frequency pass. -/
def Live : Cut → Tone → Prop
  | .full, _ => True
  | .low e _, u => u.p ≲ₛ N ^ e
  | .high e _, u => N ^ e ≲ₛ u.p

variable (c : Cut)

section
omit [Freq]

/-- Dyadic fragment. -/
def part (N p : ℝ) : FOp 3 I I := c.op N ∘ₗ lpBand p

theorem part_apply (N p : ℝ) (x : FSeq 3 I) :
    c.part N p x = c.op N (lpBand p x) := rfl

theorem sum {N : ℝ} (hN : 1 ≤ N) {x : FSeq 3 I} (hx : Capped N x) :
    ∑ p ∈ dyads N, c.part N p x = c.op N x := by
  simp only [part_apply, ← map_sum, sum_dyads_lpBand hN hx]

theorem cont_part (N p : ℝ) : Continuous (c.part (I := I) N p) := by
  show Continuous fun x => c.op N (lpBand p x)
  exact (c.continuous N).comp
    (continuous_pi fun k => continuous_const.mul (continuous_apply k))

theorem supp_part (N : ℝ) {p : ℝ} (hp : 1 ≤ p) (x : FSeq 3 I) :
    Supported (ann 3 p) (c.part N p x) :=
  c.supported N (supported_lpBand hp x)

end

private theorem lower {e : ℝ} (he : 0 ≤ e) : Ev (1 ≤ N ^ e) :=
  Freq.huge.one_lt.mono fun h => Real.one_le_rpow h.le he

theorem pass : Pass (c.op (I := I) N) := by
  cases c with
  | full => exact .id
  | low _ h => exact .low (lower h)
  | high _ h => exact .sub .id (.low (lower h))

theorem band (u : Tone) : Band 16 u.p (c.part (I := I) N u.p) :=
  (Band.lp16 u.one).post c.pass

theorem dead {u : Tone} (hu : ¬ c.Live u) : Ev (c.part (I := I) N u.p = 0) := by
  cases c with
  | full => exact (hu trivial).elim
  | low e he =>
    have sep : Ev (3 * N ^ e < u.p / 3) := by
      change ¬ u.p ≲ₛ N ^ e at hu
      fgrow [hu, lower he, u.pos]
    filter_upwards [sep, lower he, u.one] with _ sep hn hp
    refine LinearMap.ext fun x => ?_
    change lpLow _ (lpBand _ x) = 0
    refine ((inSupp_lpLow hn).read (y := 0) fun k hk => ?_).trans (map_zero _)
    exact supported_lpBand hp x k fun ha =>
      sep.not_ge ((mem_ann.mp ha).1.trans (mem_fball.mp hk))
  | high e he =>
    have sep : Ev (3 * u.p ≤ N ^ e) := by
      change ¬ N ^ e ≲ₛ u.p at hu
      fgrow [hu, lower he, u.pos]
    filter_upwards [sep, lower he, u.one] with _ sep hn hp
    exact LinearMap.ext fun x => sub_eq_zero.mpr
      (lpLow_eq (zero_lt_one.trans_le hn)
        ((supported_lpBand hp x).mono ((ann_subset_fball ..).trans (fball_mono sep)))).symm

end Cut

/-! ## Safety margin for observation at a dyad -/

abbrev zone (p : ℝ) : Set (Port I) := ann 2048 p

/-- Wide annulus on which we inspect the fields at a dyad, leaving
room for the cutoffs in the normal form. -/
abbrev spy (p : ℝ) : FOp 3 I I := projOp (zone p)

section
omit [Freq]
variable {p : ℝ} (hp : 1 ≤ p)
include hp

theorem ann3_zone : ann (I := I) 3 p ⊆ zone p :=
  ann_mono (by norm_num) (by norm_num) (zero_le_one.trans hp)

theorem ann16_zone : ann (I := I) 16 p ⊆ zone p :=
  ann_mono (by norm_num) (by norm_num) (zero_le_one.trans hp)

theorem ann256_zone : ann (I := I) 256 p ⊆ zone p :=
  ann_mono (by norm_num) (by norm_num) (zero_le_one.trans hp)

theorem lpBand_spy (x : FSeq 3 I) : lpBand p (spy p x) = lpBand p x :=
  ((inSupp_lpBand hp).mono (ann3_zone hp)).proj x

theorem Cut.part_spy (c : Cut) (N : ℝ) (x : FSeq 3 I) :
    c.part N p (spy p x) = c.part N p x :=
  congrArg (c.op N) (lpBand_spy hp x)

theorem Cut.part_zone (c : Cut) (N : ℝ) (x : FSeq 3 I) :
    Supported (zone p) (c.part N p x) :=
  (c.supp_part N hp x).mono (ann3_zone hp)

end

theorem Tone.apart [Later] {p q : Tone} (h : ¬ p.Near q) :
    BandsApart (I := I) (J := I) (zone p.p) (zone q.p) :=
  (show BandFar p.p q.p from by_contra h).ann (.of_forall (by norm_num)) (.const _)

/-! ## Two modes of estimates -/

/--
* In loose mode we use subpower budgets, dyadic summation is free,
  and we estimate responses directly.
* In tight mode we use sharp budgets. When adding up dyadic estimates
  we need a discount on each term to pay for the sum. We estimate
  normalized responses with interest, for the V¹ bound.
-/
inductive Mode | loose | tight

namespace Mode

def budget : Mode → Budget | loose => subpow | tight => sharp

variable (m : Mode)

theorem le_subpow [Later] : m.budget ≤ subpow := by
  cases m
  · exact le_refl _
  · exact sharp_le

theorem le_poly [Later] : m.budget ≤ poly :=
  m.le_subpow.trans subpow_le_poly

theorem ge_sharp [Later] : sharp ≤ m.budget := by
  cases m
  · exact sharp_le
  · exact le_refl _

/-- Interest rate. -/
def rate : Mode → ℝ → ℝ
  | loose, _ => 0
  | tight, N => N ^ (0.70 : ℝ)

/-- Multiplier to normalize the response. -/
def factor : Mode → ℝ → ℝ
  | loose, _ => 1
  | tight, N => N ^ (0.70 : ℝ)

omit [Freq] in
theorem clock {N : ℝ} (hN : 0 < N) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    ClockOn 0 t (tick (m.rate N) (m.factor N) t) := by
  apply clockOn_tick t ht
  cases m
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, Real.rpow_pos_of_pos hN _⟩

theorem one_le : Ev (1 ≤ m.factor N) := by
  cases m
  · exact .of_forall le_rfl
  · exact Freq.huge.one_lt.mono fun h => Real.one_le_rpow h.le (by norm_num)

theorem tame : Tame (m.factor N) := by
  cases m
  · exact .one
  · exact Freq.tame.rpow_posBase Freq.huge.pos _

theorem rate_nn : Ev (0 ≤ m.rate N) := by
  cases m
  · exact .of_forall le_rfl
  · exact tight.one_le.mono fun h => zero_le_one.trans h

theorem rate_bd : m.rate N ≲[m.budget] m.factor N := by
  cases m
  · exact .zero
  · exact .rfl

/-- Dyadic discount. -/
def discount : Mode → ℝ → ℝ → ℝ
  | loose, _, _ => 1
  | tight, N, p => wt N p ^ (-0.02 : ℝ)

theorem tame_discount (p : Tone) : Tame (m.discount N p.p) := by
  cases m
  · exact .one
  · exact p.dyad.wpow _

theorem sum_discount : (∑ p ∈ dyads N, |m.discount N p|) ≲[m.budget] 1 := by
  cases m
  · simpa only [budget, discount, abs_one, Finset.sum_const, nsmul_eq_mul, mul_one] using dyads_card
  · refine (Budget.Bound.of_ev_eq ?_).trans
      (wt_sum _ (8 * N^2) Freq.huge.pos (show (-0.02 : ℝ) < 0 by norm_num))
    exact Freq.huge.pos.mono fun hn => Finset.sum_congr rfl fun _ hp =>
      abs_of_pos (Real.rpow_pos_of_pos (wt_pos hn
        (zero_lt_one.trans_le (one_le_of_mem_powers hp))) _)

/-- Fee f reduced by one discount factor. -/
def reduce (p : Tone) (f : Hy ℝ) : Hy ℝ :=
  match m with
  | loose => f
  | tight => m.discount N p.p * f

theorem reduce_eq (p : Tone) (f : Hy ℝ) : Ev (m.reduce p f = m.discount N p.p * f) := by
  cases m
  · exact .of_forall (one_mul f).symm
  · exact .of_forall rfl

theorem reduce_mono (p : Tone) {f g : Hy ℝ} (h : f ≲[m.budget] g) :
    m.reduce p f ≲[m.budget] m.reduce p g := by
  cases m
  · exact h
  · exact Budget.Bound.mul (.refl _) h

end Mode

theorem Allow.sum_dyads [Later] {E : Hy (Type*)}
    [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E] {p : Family (Gauge E)}
    {m : Mode} {L : Prop} {f : Hy ℝ} {v : Family (ℝ → E)} (hp : EvValid p)
    (h : ∀ u : Tone, GA m.budget p (v u.p) L (m.reduce u f)) :
    GA m.budget p (∑ u ∈ dyads N, v u) L f :=
  sum m.le_poly hp (m.discount N) (fun u hu => m.tame_discount ⟨u, hu⟩)
    m.sum_discount (fun u hu => (h ⟨u, hu⟩).pay (.of_ev_eq (m.reduce_eq ..)))

/-! ## Sharp cubic arithmetic

We collect the power counting for a tight estimate on V¹ — the linear
part of V which interacts with A in the sharp mean stress.

V¹ propagates with the soft potential. Its source terms, contracted in two
slots, are of types

* C(A,A,A);
* Q(A,Z⁺).

The goal is a dyadic fee `settle` for the linear operator norm of the
**normalized response**. This gives HS cost sharply 1/N (on paying
`bern` to convert operator norm to HS and summing dyads).

* `wave` is a fee for A, with ample decay away from frequency N.
* For Z we only need the orientation with opposite signs on its noise
  ports. The fee `fuel` is for DZ with D denoting differentiation minus
  the unperturbed generator. We will allow a factor m of increase from an
  input to its D-derivative (m = response multiplier, here N^0.7).
  This means Z itself has to be paid by `fuel/m`.

Main arithmetic checks:

* C(A,A,A): get `settle` from three copies of `wave` and the price of the
  cubic vertex.
* Q(A,Z⁺): get `settle` from `wave`, `fuel/m` and the price including the
  normal-form multiplier m/minFreq.
* Q(A,A): get `fuel` from two copies of `wave`.

These include additional discounts to sum over dyads. All of them are sharp.
Some simpler checks allow loose input terms to participate.
-/

/-- Price from a binary vertex. The Bernstein loss is paid on a chosen port,
at scale s. -/
def vertexPay (cost s a b : ℝ) := cost * bern s * a * b

namespace Tight

open Mode

def wave (N p : ℝ) := baseFee N / wt N p ^ 16

/-- Relative to baseFee, scales as (p/N)^0.55 below N and rapidly
enough decaying above N. -/
def fuel (N p : ℝ) := baseFee N * (p/N) ^ (-3.45 : ℝ) / wt N p ^ 4

def settle (N o : ℝ) := tight.discount N o / (N * bern o)

/-! To speed some growth-rate comparisons, use intermediate inequalities on
the ratios p/N and weights wt(N,p); the final checks have very little
branching left. Here are some hints. -/

private theorem data (u : Tone) :
    Ev (0 < u.p ∧ 0 < wt N u.p ∧ u.p/N ≤ wt N u.p ∧ N/u.p ≤ wt N u.p) := by
  unfold wt
  filter_upwards [u.pos, Freq.huge.pos] with _ hp hn
  exact ⟨hp, by positivity, le_add_of_nonneg_right (by positivity),
    le_add_of_nonneg_left (by positivity)⟩

private theorem quadratic (p q : Tone) :
    qCost p.p q.p ≲[sharp] wt N p.p * wt N q.p := by
  mgrow [data p, data q, Freq.huge.pos] unfolding [qCost]

private theorem cubic (p q r : Tone) :
    cCost p.p q.p r.p ≲[sharp] wt N p.p * wt N q.p * wt N r.p / N := by
  mgrow [data p, data q, data r, Freq.huge.pos] unfolding [cCost]

private abbrev hi (N p : ℝ) := p/N * wt N p

variable {p q r j o : Tone}

private theorem spread {x : Hy ℝ}
    (h₀ : 1 ≲[sharp] x)
    (h : (j.p/N)^2 ≲[sharp] x) :
    hi N j.p ≲[sharp] x := by
  mgrow [Freq.huge.pos, h₀, j.pos, h] unfolding [hi, wt]

private theorem spread₂ (h : j.p ≲[sharp] max p.p q.p) :
    hi N j.p ≲[sharp] hi N p.p * hi N q.p := by
  apply spread
  · mgrow [data p, data q, Freq.huge.pos] unfolding [hi]
  · mgrow [data p, data q, j.pos, Freq.huge.pos, h] unfolding [hi]

private theorem spread₃ (h : j.p ≲[sharp] max (max p.p q.p) r.p) :
    hi N j.p ≲[sharp] hi N p.p * hi N q.p * hi N r.p := by
  apply spread
  · mgrow [data p, data q, data r, Freq.huge.pos] unfolding [hi]
  · mgrow [data p, data q, data r, j.pos, Freq.huge.pos, h] unfolding [hi]

private theorem division (h : j.p ≲[sharp] max p.p q.p) :
    j.p / min (min p.p q.p) j.p ≲[sharp] wt N p.p * wt N q.p := by
  mgrow [Freq.huge.pos, data p, data q, j.pos, h]

/-- Sharp price for Q(A,A) in the mixed orientation, paying volume on j. -/
theorem zz (h : Tone.Tri p q j) (hj : j.High) (hn : j.Near o) :
    vertexPay (qCost p.p q.p) j.p (wave N p.p) (wave N q.p) ≲[sharp]
      tight.reduce j (tight.reduce q (tight.reduce p (fuel N o.p))) := by
  simp only [reduce, discount]
  have ho := hn.sharp hj
  have hw := wt_same j.pos o.pos Freq.huge.pos ho
  mgrow [Freq.huge.pos, data p, data q, data j, quadratic p q,
    spread₂ (h.out hj), o.pos, o.dyad.wpos, ho, hw]
    unfolding [vertexPay, wave, bern, baseFee, fuel, hi]

/-- Sharp price for C(A,A,A), paying volume on q and r. -/
theorem settle_c (h : Tone.Join p q r j) (hj : j.High) (hn : j.Near o) :
    vertexPay (cCost p.p q.p r.p) r.p
      (vertexPay 1 q.p (wave N p.p) (wave N q.p)) (wave N r.p) ≲[sharp]
        tight.reduce j (tight.reduce r (tight.reduce q (tight.reduce p (settle N o.p)))) := by
  simp only [reduce, settle, discount]
  have ho := hn.sharp hj
  have hw := wt_same j.pos o.pos Freq.huge.pos ho
  mgrow [Freq.huge.pos, data p, data q, data r, data j, cubic p q r,
    spread₃ (h.out hj), o.pos, o.dyad.wpos, ho, hw]
    unfolding [vertexPay, wave, bern, baseFee, hi]

/-- Sharp price for Q(A,Z⁺), paying volume on q, using the normal form. -/
theorem settle_q (h : Tone.Tri p q j) (hj : j.High) (hn : j.Near o) :
    vertexPay (tight.factor N * divCost p.p q.p j.p) q.p
      (wave N p.p) (fuel N q.p / tight.factor N) ≲[sharp]
        tight.reduce j (tight.reduce q (tight.reduce p (settle N o.p))) := by
  simp only [reduce, settle, discount]
  have ho := hn.sharp hj
  have hw := wt_same j.pos o.pos Freq.huge.pos ho
  mgrow [Freq.huge.pos, data p, data q, data j, quadratic p q,
    spread₂ (h.out hj), division (h.out hj), o.pos, o.dyad.wpos, ho, hw, tight.one_le]
    unfolding [vertexPay, wave, fuel, bern, baseFee, divCost, hi]

theorem wave_boost (hp : p.Hard) : baseFee N ≺ₛ tight.factor N * wave N p.p := by
  simp only [factor]
  mgrow [p.pos, hp, Freq.huge.pos, Freq.large] unfolding [wave, baseFee, wt, Tone.Hard]

theorem fuel_boost (hp : p.Warm) : baseFee N / N ≺ₛ fuel N p.p / tight.factor N := by
  simp only [factor]
  mgrow [p.pos, hp, Freq.huge.pos, Freq.large] unfolding [fuel, baseFee, wt, Tone.Warm]

theorem fuel_boost' (hp : p.Warm) : baseFee N / N ≺ₛ fuel N p.p := by
  fgrow [fuel_boost hp, tight.one_le]

end Tight

/-! ## Deals for pricing vertex operations

The definitions `QDeal`, `CDeal` package arithmetic checks for operations
of the form

* apply the specified cuts to inputs;
* apply a Q or C vertex to the inputs;
* apply an output cut.

In applications this is tensorial, with some wiring and orientation of the
noise and spatial ports. Each binary vertex (counting C as two) charges a
Bernstein factor. `Seat` specifies where to pay it. `RateCard` specifies dyadic
prices, i.e., a frequency range in which the term need not be Tiny, and a fee.

A deal has to provide, at each possible dyadic interaction, the estimates
that pay for the result (including discounts in tight mode). For Q there
are two options — the raw estimate, and an improved one using the normal
form. A deal with the latter enabled (`gain` is true) will be used only if
estimating a response, not the source itself; furthermore, this needs
estimates on relative derivatives of the inputs.
-/

inductive Seat
  | left | right | out | either

namespace Seat

def scale : Seat → ℝ → ℝ → ℝ → ℝ
  | left, p, _, _ => p
  | right, _, q, _ => q
  | out, _, _, o => o
  | either, p, q, _ => max p q

/-- Can pay the vertex by charging a Bernstein factor on this port
(or up to the maximum of the inputs' factors in case of `either`).
Booleans specify orientations at the vertex, so on slots one and two
they are opposite to the spatial orientations at the input tensors. -/
def Valid : Seat → Bool → Bool → Bool → Prop
  | left, _, y, z => y ≠ z
  | right, x, _, z => x ≠ z
  | out, x, y, _ => x ≠ y
  | either, x, y, z => x ≠ z ∨ y ≠ z

end Seat

structure RateCard where
  onBand : Tone → Prop
  upper {u : Tone} : onBand u → u.Upper
  rate : ℝ → ℝ → ℝ

namespace RateCard

abbrev fee (a : RateCard) (p : Tone) : Hy ℝ := a.rate N p.p

/-- Hard band. -/
def hard (r : ℝ → ℝ → ℝ) : RateCard := ⟨Tone.Hard, fun h => h.upper, r⟩

/-- The output range associated to a cut. -/
def window (c : Cut) (r : ℝ → ℝ → ℝ) : RateCard := ⟨fun u => c.Live u ∧ u.Upper, And.right, r⟩

/-- Soft band. -/
abbrev warm := window .hi

/-- Transfer of a bound from one rate card to another. -/
def Gives (A : RateCard) (b : Budget) (B : RateCard) : Prop :=
  ∀ u : Tone, A.onBand u → B.onBand u ∧ A.fee u ≲[b] B.fee u

end RateCard

theorem Allow.gives {b : Budget} {P : Hy ℝ → Prop} {A B : RateCard}
    {u : Tone} (h : Allow b P (A.onBand u) (A.fee u)) (g : A.Gives b B) :
    Allow b P (B.onBand u) (B.fee u) :=
  h.trans (g u)

def fork (p q r o : ℝ) : ℝ :=
  max (max p q) (max r o)

/-- Payout after three discounts. -/
def pay3 (m : Mode) (p q j : Tone) (f : Hy ℝ) : Hy ℝ :=
  m.reduce j (m.reduce q (m.reduce p f))

def pay4 (m : Mode) (p q r j : Tone) (f : Hy ℝ) : Hy ℝ :=
  m.reduce j (m.reduce r (m.reduce q (m.reduce p f)))

/-- Fee calculation for a binary interaction. -/
abbrev qPay (s : Seat) (A B : RateCard) (p q j : Tone) (cost : Hy ℝ) : Hy ℝ :=
  vertexPay cost (s.scale p.p q.p j.p) (A.fee p) (B.fee q)

abbrev cPay (s t : Seat) (A B C : RateCard) (p q r j : Tone) : Hy ℝ :=
  let h := fork p.p q.p r.p j.p
  vertexPay (cCost p.p q.p r.p) (t.scale h r.p j.p)
    (vertexPay 1 (s.scale p.p q.p h) (A.fee p) (B.fee q)) (C.fee r)

def QDeal (m : Mode) (gain : Bool) (left right out : Cut) (s : Seat)
    (A B X : RateCard) : Prop :=
  ∀ ⦃p q j o : Tone⦄, p.Tri q j → j.Near o → A.onBand p → B.onBand q →
    left.Live p → right.Live q → out.Live j →
    X.onBand o ∧ (
      qPay s A B p q j (qCost p.p q.p) ≲[m.budget] pay3 m p q j (X.fee o)
      ∨ gain = true ∧ p.High ∧ q.High ∧ j.High ∧
      qPay s A B p q j (m.factor N * divCost p.p q.p j.p) ≲[m.budget]
        pay3 m p q j (X.fee o))

/-- Here we won't need cuts on the inputs. -/
def CDeal (m : Mode) (out : Cut) (s t : Seat) (A B C X : RateCard) : Prop :=
  ∀ ⦃p q r j o : Tone⦄, p.Join q r j → j.Near o → A.onBand p → B.onBand q →
    C.onBand r → out.Live j →
    X.onBand o ∧
    cPay s t A B C p q r j ≲[m.budget] pay4 m p q r j (X.fee o)

theorem Cut.Live.mono [Later] {c : Cut} {p q : Tone} (h : c.Live p) (hn : p.Near q) :
    c.Live q := by
  cases c
  · trivial
  · exact hn.soft.2.trans h
  · exact Budget.Bound.trans h hn.soft.1

namespace Tight

open Mode
variable [Later]

def waveQ : RateCard := .hard wave
def fuelQ : RateCard := .warm fuel
def settleQ : RateCard := .warm settle
def diluted : RateCard := .warm fun N p => fuel N p / tight.factor N

theorem deal_zz :
    QDeal tight false .full .full .hi .out waveQ waveQ fuelQ := by
  intro p q j o tri hn hp hq _ _ hj
  have w : j.Warm := ⟨hj, tri.upper (waveQ.upper hp) (waveQ.upper hq)⟩
  exact ⟨w.mono hn, .inl (zz tri w.high hn)⟩

theorem deal_v :
    QDeal tight true .full .plusZ .hi .right waveQ diluted settleQ := by
  intro p q j o tri hn hp hq _ _ hj
  change p.Hard at hp
  change q.Warm at hq
  have w : j.Warm := ⟨hj, tri.upper hp.upper hq.upper⟩
  exact ⟨w.mono hn, .inr ⟨rfl, hp.high, hq.high, w.high, settle_q tri w.high hn⟩⟩

theorem deal_c : CDeal tight .hi .right .right waveQ waveQ waveQ settleQ := by
  intro p q r j o join hn hp hq hr hj
  have w : j.Warm :=
    ⟨hj, join.upper (waveQ.upper hp) (waveQ.upper hq) (waveQ.upper hr)⟩
  exact ⟨w.mono hn, settle_c join w.high hn⟩

end Tight

/-! ## Loose deals -/

namespace Loose

open Mode

def aFee (N _ : ℝ) := baseFee N

/-- Frequency-independent improvement on the A fee. -/
def improve (e : ℝ) (N _ : ℝ) := baseFee N * N ^ e

/-- Frequencies and fee for the hard low cut of the history. -/
def low : RateCard :=
  ⟨Tone.Upper, fun h => h, fun N p => (N * p ^ (0.505 : ℝ))⁻¹⟩

def wave : RateCard := .hard aFee

def h : RateCard := .hard (improve (-0.73))
def costly : RateCard := .hard (improve (-0.46))

/-- Source of H¹. -/
def unitary : RateCard := .hard (improve (-1.015))

def vOut (c : Cut) : RateCard := .window c (improve (-0.94))
abbrev v : RateCard := vOut .hi

def w : RateCard := .warm (improve (-1.19))

/-- For H,V partners of A in the residual. -/
def partner : RateCard := .warm (improve (-0.73))

def cross : RateCard := .window .residual (improve (-0.73))

def zFee (N p : ℝ) := baseFee N / p
def mixedFee (N _ : ℝ) := baseFee N / N

def z : RateCard := .warm zFee
def mixed : RateCard := .warm mixedFee

/-- We can use the mixed fee on any orientation for the cubic part of the Z source. -/
def discounted (c : Cut) : RateCard := .window c mixedFee

/-- In raw bounds on the Z source we pay an extra factor p. -/
def zRate (r : ℝ → ℝ → ℝ) (gain : Bool) (N p : ℝ) :=
  if gain then r N p else p * r N p

def zOut (c : Cut) (gain : Bool) : RateCard := .window c (zRate zFee gain)
def mixedOut (c : Cut) (gain : Bool) : RateCard := .window c (zRate mixedFee gain)

private theorem separated {q : Tone} (hl : Cut.minusZ.Live q) : q.p ≺ₛ N := by
  change q.p ≲ₛ N ^ (0.97 : ℝ) at hl
  fgrow [hl, Freq.large, Freq.huge.pos]

-- Growth calculations in the loose deals, with a few defaults.

local macro "bill" "[" hs:term,* "]" : tactic =>
  `(tactic| mgrow [Freq.huge.pos, Freq.large, $hs,*]
      unfolding [Tone.Hard, Tone.Warm, Tone.High, Tone.Upper, vertexPay,
        qCost, divCost, cCost, baseFee, bern, zFee, mixedFee, improve, fork])

section Deals

variable [Later]

theorem h_good :
    QDeal loose false .full .minusZ .full .right wave z h := by
  intro p q j o tri hn hp hq _ hl _
  change p.Hard at hp
  change q.Warm at hq
  refine ⟨(tri.hard_left hp (separated hl)).mono hn, .inl ?_⟩
  change vertexPay _ q.p (baseFee N) (zFee N q.p) ≲ₛ improve (-0.73) N o.p
  bill [hp, hq, p.pos, q.pos]

theorem h_costly :
    QDeal loose false .full .minusZ .full .either wave mixed costly := by
  intro p q j o tri hn hp hq _ hl _
  change p.Hard at hp
  change q.Warm at hq
  refine ⟨(tri.hard_left hp (separated hl)).mono hn, .inl ?_⟩
  change vertexPay _ (max p.p q.p) (baseFee N) (mixedFee N q.p) ≲ₛ improve (-0.46) N o.p
  bill [hp, hq, p.pos, q.pos]

theorem h_unitary :
    QDeal loose false .full .minusZ .full .right wave mixed unitary := by
  intro p q j o tri hn hp hq _ hl _
  change p.Hard at hp
  change q.Warm at hq
  refine ⟨(tri.hard_left hp (separated hl)).mono hn, .inl ?_⟩
  change vertexPay _ q.p (baseFee N) (mixedFee N q.p) ≲ₛ improve (-1.015) N o.p
  change q.p ≲ₛ N ^ (0.97 : ℝ) at hl
  bill [hp, hq.2, hl, p.pos, q.pos]

theorem v_pair (c : Cut) :
    QDeal loose false .full .plusZ c .either wave z (vOut c) := by
  intro p q j o tri hn hp hq _ hl hc
  change p.Hard at hp
  change q.Warm at hq
  refine ⟨⟨hc.mono hn, (tri.upper hp.upper hq.upper).mono hn⟩, .inl ?_⟩
  change vertexPay _ (max p.p q.p) (baseFee N) (zFee N q.p) ≲ₛ improve (-0.94) N o.p
  change N ^ (0.97 : ℝ) ≲ₛ q.p at hl
  bill [hp, hq.2, hl, p.pos, q.pos]

theorem w_left :
    QDeal loose false .minusZ .full .full .left z costly w := by
  intro p q j o tri hn hp hq hl _ _
  change p.Warm at hp
  change q.Hard at hq
  refine ⟨((tri.hard_right (separated hl) hq).mono hn).warm, .inl ?_⟩
  change vertexPay _ p.p (zFee N p.p) (improve (-0.46) N q.p) ≲ₛ improve (-1.19) N o.p
  bill [hp, hq, p.pos, q.pos]

theorem w_right :
    QDeal loose false .full .minusZ .full .right costly z w := by
  intro p q j o tri hn hp hq _ hl _
  change p.Hard at hp
  change q.Warm at hq
  refine ⟨((tri.hard_left hp (separated hl)).mono hn).warm, .inl ?_⟩
  change vertexPay _ q.p (improve (-0.46) N p.p) (zFee N q.p) ≲ₛ improve (-1.19) N o.p
  bill [hp, hq, p.pos, q.pos]

theorem residual :
    QDeal loose false .full .full .residual .either wave partner cross := by
  intro p q j o tri hn hp hq _ _ hc
  change p.Hard at hp
  change q.Warm at hq
  refine ⟨⟨hc.mono hn, (tri.upper hp.upper hq.upper).mono hn⟩, .inl ?_⟩
  have sep : j.p ≺ₛ N := by
    change j.p ≲ₛ N ^ (0.60 : ℝ) at hc
    bill [hc]
  change vertexPay _ (max p.p q.p) (baseFee N) (improve (-0.73) N q.p) ≲ₛ improve (-0.73) N o.p
  bill [hp, tri.low_output hp hq.upper sep, p.pos, q.pos]

theorem v_cubic (c : Cut) :
    CDeal loose c .either .either wave wave wave (vOut c) := by
  intro p q r j o join hn hp hq hr hc
  change p.Hard at hp
  change q.Hard at hq
  change r.Hard at hr
  have hj := join.upper hp.upper hq.upper hr.upper
  refine ⟨⟨hc.mono hn, hj.mono hn⟩, ?_⟩
  change vertexPay _ (max (fork p.p q.p r.p j.p) r.p)
    (vertexPay 1 (max p.p q.p) (baseFee N) (baseFee N)) (baseFee N) ≲ₛ improve (-0.94) N o.p
  bill [hp, hq, hr, hj, p.pos, q.pos, r.pos, j.pos]

theorem z_cubic (c : Cut) :
    CDeal loose c .left .either low wave wave (discounted c) := by
  intro p q r j o join hn hp hq hr hc
  change p.Upper at hp
  change q.Hard at hq
  change r.Hard at hr
  have hj := join.upper hp hq.upper hr.upper
  refine ⟨⟨hc.mono hn, hj.mono hn⟩, ?_⟩
  change vertexPay _ (max (fork p.p q.p r.p j.p) r.p)
    (vertexPay 1 p.p (N * p.p ^ (0.505 : ℝ))⁻¹ (baseFee N)) (baseFee N) ≲ₛ mixedFee N o.p
  bill [hp, hq, hr, hj, p.one, q.pos, r.pos, j.pos]

theorem z_pair (c : Cut) (g : Bool) :
    QDeal loose g .full .full c .either wave wave (zOut c g) := by
  intro p q j o tri hn hp hq _ _ hc
  change p.Hard at hp
  change q.Hard at hq
  have hj := tri.upper hp.upper hq.upper
  refine ⟨⟨hc.mono hn, hj.mono hn⟩, ?_⟩
  cases g
  · left
    change vertexPay _ (max p.p q.p) (baseFee N) (baseFee N) ≲ₛ o.p * zFee N o.p
    bill [hp, hq, p.pos, q.pos, o.pos]
  by_cases high : j.High
  · refine .inr ⟨rfl, hp.high, hq.high, high, ?_⟩
    change vertexPay (1 * divCost _ _ _) (max p.p q.p) (baseFee N) (baseFee N) ≲ₛ zFee N o.p
    bill [hp, hq, hj, hn.soft, p.pos, q.pos, j.pos, o.pos]
  · left
    change vertexPay _ (max p.p q.p) (baseFee N) (baseFee N) ≲ₛ zFee N o.p
    bill [hp, hq, high, hn.soft, p.pos, q.pos, o.pos]

theorem z_mixed (c : Cut) (g : Bool) :
    QDeal loose g .full .full c .out wave wave (mixedOut c g) := by
  intro p q j o tri hn hp hq _ _ hc
  change p.Hard at hp
  change q.Hard at hq
  have hj := tri.upper hp.upper hq.upper
  refine ⟨⟨hc.mono hn, hj.mono hn⟩, ?_⟩
  cases g
  · left
    change vertexPay _ j.p (baseFee N) (baseFee N) ≲ₛ o.p * mixedFee N o.p
    bill [hp, hq, hj, hn.soft, p.pos, q.pos, j.pos]
  by_cases high : j.High
  · refine .inr ⟨rfl, hp.high, hq.high, high, ?_⟩
    change vertexPay (1 * divCost _ _ _) j.p (baseFee N) (baseFee N) ≲ₛ mixedFee N o.p
    bill [hp, hq, hj, p.pos, q.pos, j.pos]
  · left
    change vertexPay _ j.p (baseFee N) (baseFee N) ≲ₛ mixedFee N o.p
    bill [hp, hq, high, p.pos, q.pos, j.pos]

end Deals

/-! ### Comparing loose rate cards -/

private theorem weaken (p : Hy ℝ) {x y : ℝ} (h : x ≤ y) :
    improve x N p ≲ₛ improve y N p :=
  .mul .rfl (.of_le (Freq.huge.pos.mono fun hp => Real.rpow_nonneg hp.le x)
    (Freq.huge.one_lt.mono fun hn => Real.rpow_le_rpow_of_exponent_le hn.le h))

theorem unitary_h : unitary.Gives subpow h :=
  fun u hu => ⟨hu, weaken u.p (by norm_num)⟩

theorem h_cost : h.Gives subpow costly :=
  fun u hu => ⟨hu, weaken u.p (by norm_num)⟩

theorem h_partner : h.Gives subpow partner :=
  fun _ hu => ⟨Tone.Hard.warm hu, .rfl⟩

theorem v_partner : v.Gives subpow partner :=
  fun u hu => ⟨hu, weaken u.p (by norm_num)⟩

theorem mixed_z : mixed.Gives subpow z := by
  intro u hu
  refine ⟨hu, ?_⟩
  change mixedFee N u.p ≲ₛ zFee N u.p
  bill [mixed.upper hu, u.pos]

theorem discounted_z (c : Cut) (g : Bool) :
    (discounted c).Gives subpow (zOut c g) := by
  intro u hu
  refine ⟨hu, ?_⟩
  change mixedFee N u.p ≲ₛ zRate zFee g N u.p
  cases g <;> simp [zRate] <;> bill [(discounted c).upper hu, u.one]

theorem discounted_mixed (c : Cut) (g : Bool) :
    (discounted c).Gives subpow (mixedOut c g) := by
  intro u hu
  refine ⟨hu, ?_⟩
  cases g
  · change mixedFee N u.p ≲ₛ u.p * mixedFee N u.p
    fgrow [u.one]
  · exact .rfl

/-! ### The residual stochastic sources -/

/-- Rate for side nodes. `g` is true for a response, false for the raw source.
This rate will make the residual cheap even after converting to HS
or paying for pointwise tests. -/
def sideFee (g : Bool) (N p : ℝ) :=
  N ^ (-1.01 : ℝ) * p ^ (if g then (-2.005 : ℝ) else -1.035)

def side (g : Bool) : RateCard := ⟨Tone.Upper, fun hu => hu, sideFee g⟩

theorem z_side (g : Bool) : (zOut .lo g).Gives subpow (side g) := by
  intro u hu
  refine ⟨hu.2, ?_⟩
  have hl : u.p ≲ₛ N ^ (0.46 : ℝ) := hu.1
  change zRate zFee g N u.p ≲ₛ sideFee g N u.p
  cases g <;> simp [zRate, sideFee] <;> bill [u.one, hl]

theorem v_side (g : Bool) : (vOut .lo).Gives subpow (side g) := by
  intro u hu
  refine ⟨hu.2, ?_⟩
  have hl : u.p ≲ₛ N ^ (0.46 : ℝ) := hu.1
  change improve (-0.94) N u.p ≲ₛ sideFee g N u.p
  cases g <;> simp [sideFee] <;> bill [u.one, hl]

theorem cross_side (g : Bool) : cross.Gives subpow (side g) := by
  intro u hu
  refine ⟨hu.2, ?_⟩
  have hl : u.p ≲ₛ N ^ (0.60 : ℝ) := hu.1
  change improve (-0.73) N u.p ≲ₛ sideFee g N u.p
  cases g <;> simp [sideFee] <;> bill [u.one, hl]

end Loose

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab
