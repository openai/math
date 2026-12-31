module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Stability and homotopy for optical passages

Proof of `O.Average.Raw`. A “passage” is a single step of the
averaging algorithm on actual functions (not series), with a
certificate checking the two averaging equations up to errors.

* Stability is again via a linear estimate against bracket with
  unperturbed momentum square. Here we bootstrap up to a target
  price, taking advantage of quadratically small remainder.
* Homotopy: the drift polynomial has coefficients controlled by
  the two equations.
* Light: apply stability to metrics plus mean-free perturbations.
  The gain over bare momentum squares carries through a passage,
  comparing two calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg

open Set

set_option autoImplicit false

noncomputable section

section
namespace Proof
open scoped RealArith

open ZoomCalc
open Raw (PriceOn Above)
open Passage (Room Claim)

attribute [local irreducible] difZ

variable [Zoom] {i : Type} [Finite i] {d : Device i} {B : Guard i} {P P' : Passage i}
  {H H' : OP i} {J J' Q : OH} {Ω : Port} {w r e p ε : ℝ}

/-! ## Quiet: if the oscillation is small -/

omit [Finite i] in
theorem final_addend (P : Passage i) :
    P.addend 1 = ∑ ℓ ∈ Finset.range P.cap, P.V ℓ := by
  simp only [Passage.addend, one_pow, one_smul]

section

variable (h : P.Claim Ω w r e d B H J)
include h

theorem well_addend : Well w Ω (P.addend 1) := by
  rw [final_addend]
  exact Well.sum fun _ _ => h.wellV _

theorem price_addend : PriceOn Ω r (P.addend 1) := by
  rw [final_addend]
  exact pay_sum fun _ _ => h.smallV _

theorem diffG (ℓ) :
    Well w (over Ω) (diff P.G ℓ) ∧ Above Ω r (diff P.G ℓ) := by
  cases ℓ with
  | zero => exact ⟨h.wellG _, h.smallG _⟩
  | succ ℓ => exact ⟨(h.wellG _).sub (h.wellG _), (h.smallG _).sub (h.smallG _)⟩

theorem gain_price : PriceOn Ω e
    (J - Clock.mean H - (P.addend 1 - P.tax d * (Clock.mean H + P.addend 1))) := by
  have a := h.result
  rw [sub_mul, one_mul, add_sub_assoc, ← sub_sub] at a
  exact a

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem tax_price (m : Room Ω w r) : PriceOn Ω (r - 10 * w) (P.tax d) :=
  ((well_addend h).price_trace m.wide h.priceM (price_addend h)).mono (by rarith [m.pos])

variable [IntegrationTheory] [GenericTheory]

theorem soft (m : Room Ω w r) (hp : Above Ω p (Clock.osc H)) :
    (∀ ℓ, PriceOn Ω (min e p + r - 2 * w) (P.V ℓ)) ∧
    PriceOn Ω (min e p + r - 2 * w) (P.addend 1) ∧
    PriceOn Ω (min e p + r - 5 * w) (P.tax d) := by
  have wo := h.well.osc m.wide
  have hv ℓ : PriceOn Ω (min e p + r - 2 * w) (P.V ℓ) := by
    obtain ⟨wd, pd⟩ := diffG h ℓ
    rw [← sub_add_cancel (P.V ℓ) (P.flux H ℓ)]
    refine .add ((h.flux _).mono (by rarith [m.pos, min_le_left e p])) ?_
    exact pay_smul ((pay_mean (wo.br wd m.wide).lifts
      (wo.deep.price_br wd.deep m.wide m.wide hp pd)).mono
      (by rarith [min_le_right e p])) (time_price _)
  have hv' : PriceOn Ω (min e p + r - 2 * w) (P.addend 1) := by
    rw [final_addend]; exact pay_sum fun _ _ => hv _
  exact ⟨hv, hv', ((well_addend h).price_trace m.wide h.priceM hv').mono (by rarith)⟩

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem rough (m : Room Ω w r) :
    PriceOn Ω (-w) (Clock.mean H + P.addend 1) :=
  (pay_mean h.well.lifts h.price).add ((price_addend h).mono (by rarith [m.pos, m.le]))

theorem quiet (m : Room Ω w r) (hp : Above Ω p (Clock.osc H)) :
    PriceOn Ω (min e (p + r - 50 * w)) (J - Clock.mean H) := by
  obtain ⟨-, a, b⟩ := soft h m hp
  have l : min e (p + r - 50 * w) ≤ min e p + r - 6 * w := by
    cases le_total e p with
    | inl he => rw [min_eq_left he]; exact min_le_of_left_le (by rarith [m.pos, m.le])
    | inr he => rw [min_eq_right he]; exact min_le_of_right_le (by rarith [m.pos])
  have c := a.mono (l.trans (by rarith [m.pos]))
  simpa only [sub_add_cancel] using ((gain_price h).mono (min_le_left ..)).add
    (c.sub ((pay_mul b (rough h m)).mono (by rarith [l])))

end

/-! ## A bootstrap for stability

Suppose that `H` matches `H'` at price `p`, and the generator
difference has already been priced at `t`, below `p` and `e`.
Then:

* The flux difference price jumps by nearly a full reserve.
* In the second averaging equation we can isolate the bracket of
  `Q` with the generator difference. All other terms have good
  prices (better than `t`).
* Guard inversion gains a step.
-/

structure Boot (Ω : Port) (w r e t : ℝ) (P P' : Passage i)
    (d : Device i) (B : Guard i) (H H' : OP i) (J J' : OH) : Prop where
  h : P.Claim Ω w r e d B H J
  h' : P'.Claim Ω w r e d B H' J'
  m : Room Ω w r
  size : t + 20 * w ≤ e
  input : Above Ω (t + 20 * w) (H - H')
  start : ∀ ℓ, Above Ω t (P.G ℓ - P'.G ℓ)

variable {t : ℝ}

namespace Boot

variable (s : Boot Ω w r e t P P' d B H H' J J')
include s

theorem pairG (ℓ) :
    Pair w (over Ω) (t - r) r (P.G ℓ) (P'.G ℓ) :=
  ⟨s.h.wellG _, s.h'.wellG _, s.h.smallG _, s.h'.smallG _, (s.start ℓ).mono (by rarith)⟩

variable [IntegrationTheory] [GenericTheory]

theorem mean : PriceOn Ω (t + 20 * w) (Clock.mean H - Clock.mean H') := by
  rw [← Clock.mean_sub]
  exact pay_mean (s.h.well.sub s.h'.well).lifts s.input

theorem osc : Above Ω (t + 20 * w) (Clock.osc H - Clock.osc H') := by
  rw [Clock.osc, Clock.osc, sub_sub_sub_comm]
  exact s.input.sub s.mean.inert

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem spin (ℓ) :
    Pair w (over Ω) (t - r) ((r - w) + (r - w)) (br (Clock.osc H) (diff P.G ℓ))
      (br (Clock.osc H') (diff P'.G ℓ)) := by
  refine Pair.br ?_ ?_ s.m.wide
  · exact ⟨s.h.well.osc s.m.wide, s.h'.well.osc s.m.wide, s.h.osc, s.h'.osc,
      s.osc.mono (by rarith [s.m.pos])⟩
  cases ℓ with
  | zero => exact s.pairG _
  | succ _ => exact (s.pairG _).sub (s.pairG _)

theorem compareV (ℓ) : PriceOn Ω (t + r - 2 * w) (P.V ℓ - P'.V ℓ) := by
  have a : PriceOn Ω (t + r - 2 * w) (P.flux H ℓ - P'.flux H' ℓ) :=
    (((s.spin ℓ).mean s.m.wide).smul (time_price _)).sub_price.mono (by rarith)
  have b := (s.h.flux ℓ).sub (s.h'.flux ℓ)
  rw [sub_sub_sub_comm] at b
  simpa only [sub_add_cancel] using (b.mono (by rarith [s.size, s.m.pos])).add a

theorem diagonal (χ : PriceOn Ω (-w) d.χ) (ℓ) :
    Above Ω (t + 3 * w)
      (br (inert (Clock.mean H)) (P.G ℓ) - br (inert (Clock.mean H')) (P'.G ℓ)) := by
  have pv j : Pair w Ω (t - r) r (P.V j) (P'.V j) :=
    ⟨s.h.wellV _, s.h'.wellV _, s.h.smallV _, s.h'.smallV _,
      (s.compareV _).mono (by rarith [s.m.pos, s.m.le])⟩
  have a := ((s.h.fault ℓ).sub (s.h'.fault ℓ)).mono
    (show t + 3 * w ≤ e by rarith [s.size, s.m.pos])
  rw [Passage.fault, Passage.fault, add_sub_add_comm, add_sub_add_comm] at a
  have pop {F G : OP i} (b : Above Ω (t + 3 * w) (F + G)) (c : Above Ω (t + 3 * w) G) :
      Above Ω (t + 3 * w) F := by simpa only [add_sub_cancel_right] using b.sub c
  refine pop (pop a ?_) ?_
  · rw [← mul_sub, add_sub_add_comm]
    refine (pay_mul (q := t + 20 * w) χ.inert (.add ?_ ?_)).mono (by rarith [s.m.pos])
    · split
      · exact s.osc
      · rw [sub_self]; exact .zero
    · exact ((s.spin ℓ).osc s.m.wide).sub_price.mono (by rarith [s.m.le, s.m.pos])
  · rw [← Finset.sum_sub_distrib]
    exact pay_sum fun j _ =>
      ((pv j).inert.br (s.pairG _) s.m.wide).sub_price.mono (by rarith [s.m.le, s.m.pos])

theorem upgrade (q : Deep (10 * w) Ω Q) (c : PriceOn Ω r (Clock.mean H - Q))
    (g : B.Secures Ω w ε d Q) (he : 0 < ε) (ℓ) :
    Above Ω (t + w) (P.G ℓ - P'.G ℓ) := by
  have a : Deep w (over Ω) (inert (Clock.mean H) : OP i) :=
    (s.h.well.mean s.m.wide).deep.inert
  have b : Deep w (over Ω) (inert (Clock.mean H') : OP i) :=
    (s.h'.well.mean s.m.wide).deep.inert
  have v := (s.h.wellG ℓ).deep
  have u := (s.h'.wellG ℓ).deep
  -- First move the second bracket to also use `mean H`.
  have h := (a.sub b).price_br u s.m.wide s.m.wide s.mean.inert (s.h'.smallG ℓ)
  have h' := (s.diagonal g.χ_price ℓ).sub
    ((h.mono (by rarith [s.m.pos, s.m.le])).congr (a.sub_br b _))
  rw [sub_sub_sub_cancel_right] at h'
  have ha := h'.congr (v.br_sub u _).symm
  -- Now replace `mean H` by `Q` in the bracket against the difference.
  have l : w ≤ 10 * w := by rarith [s.m.pos]
  have a' : Deep (10 * w) (over Ω) (inert (Clock.mean H) : OP i) :=
    ((s.h.well.mean s.m.wide).weaken l).deep.inert
  have hq := (a'.sub q.inert).price_br (v.sub u) (s.m.wide.weaken l) s.m.wide c.inert (s.start ℓ)
  have hQ := ha.sub ((hq.mono (by rarith [s.m.le, s.m.pos])).congr (a.sub_br q.inert _))
  rw [sub_sub_cancel] at hQ
  exact (g.inverse he (g.admit_sub (s.h.admitG ℓ) (s.h'.admitG ℓ)) ⟨_, s.start ℓ⟩ hQ).mono
    (by rarith)

end Boot

omit [Zoom] in
theorem pad {A : Type} [AddCommMonoid A] {f : ℕ → A} {m n : ℕ}
    (l : m ≤ n) (h : ∀ j, m ≤ j → f j = 0) :
    ∑ j ∈ Finset.range m, f j = ∑ j ∈ Finset.range n, f j :=
  Finset.sum_subset (Finset.range_mono l) fun j _ hj => h j (by simpa using hj)

section

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem Boot.gain (s : Boot Ω w r e t P P' d B H H' J J') (he : p ≤ e)
    (hp : p ≤ t + r - 20 * w) :
    PriceOn Ω p ((J - Clock.mean H) - (J' - Clock.mean H')) := by
  have av : PriceOn Ω (t + r - 2 * w) (P.addend 1 - P'.addend 1) := by
    rw [final_addend, final_addend, pad (le_max_left P.cap P'.cap)
      (fun j hj => (s.h.short j hj).2), pad (le_max_right P.cap P'.cap)
      (fun j hj => (s.h'.short j hj).2), ← Finset.sum_sub_distrib]
    exact pay_sum fun _ _ => s.compareV _
  have a : PriceOn Ω t ((Clock.mean H + P.addend 1) - (Clock.mean H' + P'.addend 1)) := by
    rw [add_sub_add_comm]
    exact (s.mean.mono (by rarith [s.m.pos])).add (av.mono (by rarith [s.m.pos, s.m.le]))
  have b : PriceOn Ω (t + r - 5 * w) (P.tax d - P'.tax d) :=
    ((((well_addend s.h).sub (well_addend s.h')).price_trace
      s.m.wide s.h.priceM av).mono (by rarith)).congr
      ((well_addend s.h).trace_sub (well_addend s.h') s.m.wide)
  have c := ((pay_mul b (rough s.h s.m)).mono (show p ≤ _ by rarith [hp, s.m.pos])).add
    ((pay_mul (tax_price s.h' s.m) a).mono (by rarith [hp, s.m.pos]))
  rw [sub_mul, mul_sub, sub_add_sub_cancel] at c
  have f := ((gain_price s.h).sub (gain_price s.h')).mono he
  rw [sub_sub_sub_comm, sub_sub_sub_comm (P.addend 1)] at f
  simpa only [sub_add_cancel] using f.add ((av.mono (by rarith [hp, s.m.pos])).sub c)

section

variable (h : P.Claim Ω w r e d B H J) (h' : P'.Claim Ω w r e d B H' J')
  (m : Room Ω w r)
  (q : Deep (10 * w) Ω Q) (c : PriceOn Ω r (Clock.mean H - Q))
  (g : B.Secures Ω w ε d Q) (he : 0 < ε)
  (hp : Above Ω p (H - H'))
include h h' m q c g he hp

theorem finish :
    Boot Ω w r e (min e p - 20 * w) P P' d B H H' J J' := by
  have pack {t : ℝ} (l : t ≤ min e p - 20 * w)
      (a : ∀ ℓ, Above Ω t (P.G ℓ - P'.G ℓ)) :
      Boot Ω w r e t P P' d B H H' J J' :=
    ⟨h, h', m, by rarith [l, min_le_left e p],
      hp.mono (by rarith [l, min_le_right e p]), a⟩
  refine pack le_rfl (Raw.bootstrap (fun t => ∀ ℓ, Above Ω t (P.G ℓ - P'.G ℓ)) m.pos
    ⟨r, fun ℓ => (h.smallG ℓ).sub (h'.smallG ℓ)⟩ ?_)
  intro t ht ℓ
  cases le_total t (min e p - 20 * w) with
  | inl l => exact ((pack l ht).upgrade q c g he ℓ).mono (min_le_right ..)
  | inr l => exact (ht ℓ).mono (min_le_of_left_le l)

theorem stability :
    (∀ ℓ, Above Ω (min e p - 20 * w) (P.G ℓ - P'.G ℓ)) ∧
    PriceOn Ω (min e (p + r - 50 * w)) ((J - Clock.mean H) - (J' - Clock.mean H')) := by
  have s := finish h h' m q c g he hp
  refine ⟨s.start, s.gain (min_le_left ..) ?_⟩
  cases le_total e p with
  | inl l => rw [min_eq_left l]; exact min_le_of_left_le (by rarith [m.le, m.pos])
  | inr l => rw [min_eq_right l]; exact min_le_of_right_le (by rarith [m.pos])

public theorem stabilityV (ℓ) :
    PriceOn Ω (min e (p + r - 40 * w)) (P.V ℓ - P'.V ℓ) := by
  refine ((finish h h' m q c g he hp).compareV ℓ).mono ?_
  cases le_total e p with
  | inl l => rw [min_eq_left l]; exact min_le_of_left_le (by rarith [m.le, m.pos])
  | inr l => rw [min_eq_right l]; exact min_le_of_right_le (by rarith [m.pos])

end

theorem small (h : P.Claim Ω w r e d B H J) (m : Room Ω w r)
    (q : Deep (10 * w) Ω Q) (c : PriceOn Ω r (Clock.mean H - Q))
    (g : B.Secures Ω w ε d Q) (he : 0 < ε) (hp : Above Ω p (Clock.osc H)) :
    (∀ ℓ, Above Ω (min e p - 20 * w) (P.G ℓ)) ∧
    (∀ ℓ, PriceOn Ω (min e p + r - 10 * w) (P.V ℓ)) ∧
    PriceOn Ω (min e p + r - 20 * w) (P.tax d) := by
  obtain ⟨a, -, b⟩ := soft h m hp
  refine ⟨?_, fun ℓ => (a ℓ).mono (by rarith [m.pos]), b.mono (by rarith [m.pos])⟩
  -- Compare to a trivial passage.
  let E : Passage i := ⟨0, fun _ => 0, fun _ => 0⟩
  have k : E.Claim Ω w r e d B (inert (Clock.mean H)) (Clock.mean H) := {
    short := fun _ _ => ⟨rfl, rfl⟩
    admitG _ := g.admit_zero
    well := (h.well.mean m.wide).inert
    wellG _ := .zero
    wellV _ := .zero
    price := (pay_mean h.well.lifts h.price).inert
    priceM := h.priceM
    osc := by rw [Clock.osc_inert]; exact .zero
    smallG _ := .zero
    smallV _ := .zero
    flux ℓ := by
      simp only [E, Passage.flux, Clock.osc_inert, br_zero_left, Clock.mean_zero, smul_zero,
        sub_self]
      exact .zero
    fault ℓ := by
      simp only [E, Passage.fault, br_zero_right, Clock.osc_inert, br_zero_left, Clock.osc_zero,
        Finset.sum_const_zero, add_zero, ite_self, mul_zero]
      exact .zero
    result := by
      simp only [E, Passage.tax, final_addend, Finset.sum_const_zero, trace_zero, sub_zero,
        Clock.mean_inert, add_zero, one_mul, sub_self]
      exact .zero }
  simpa only [E, sub_zero] using (finish h k m q c g he hp).start

end

/-! ## Homotopy drift

We expand a finite polynomial against a finite polynomial, really
using all coefficients (including faults above the cap). To align
the resulting drift against the two equations we:

* rewrite the cross-term double sum as a diagonal sum;
* absorb multiplication by `1-t` as a difference on coefficients.

Then at each power the flux term cancels a mean; what's left in
the drift is just the two certificate errors plus a multiple
of `χ - 1`. See `homotopy`.
-/

theorem triangle (c : ℕ) (a : KC) (f : ℕ → ℕ → KC)
    (h : ∀ j k, c ≤ j ∨ c ≤ k → f j k = 0) :
    ∑ j ∈ Finset.range c, a ^ (j + 1) * ∑ k ∈ Finset.range c, a ^ k * f j k =
      ∑ ℓ ∈ Finset.range (2 * c + 1), a ^ ℓ *
        ∑ j ∈ Finset.range ℓ, f j (ℓ - 1 - j) := by
  let g j k := a ^ (j + 1) * (a ^ k * f j k)
  have hg j k (l : c ≤ j ∨ c ≤ k) : g j k = 0 := by simp [g, h j k l]
  simp only [Finset.mul_sum]
  rw [Finset.sum_range_succ' _ (2 * c), Finset.range_zero, Finset.sum_empty, add_zero]
  refine Eq.trans ?_ ((Finset.sum_range_diag_flip (2 * c) g).symm.trans ?_)
  · rw [← pad (show c ≤ 2 * c by omega)
      (fun j hj => Finset.sum_eq_zero fun k _ => hg j k (.inl hj))]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact pad (by omega) (fun k hk => hg j k (.inr hk))
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    dsimp only [g]
    rw [← mul_assoc, ← pow_add, show k + 1 + (m - k) = m + 1 by omega,
      Nat.add_sub_cancel]

theorem shift (a : KC) (f : ℕ → KC) (n : ℕ) (h : f n = 0) :
    (1 - a) * ∑ ℓ ∈ Finset.range (n + 1), a ^ ℓ * f ℓ =
      ∑ ℓ ∈ Finset.range (n + 1), a ^ ℓ * diff f ℓ := by
  have e : a * ∑ ℓ ∈ Finset.range (n + 1), a ^ ℓ * f ℓ =
      ∑ ℓ ∈ Finset.range n, a ^ (ℓ + 1) * f ℓ := by
    rw [Finset.sum_range_succ, h, mul_zero, add_zero, Finset.mul_sum]
    simp only [pow_succ', mul_assoc]
  rw [sub_mul, one_mul, e, Finset.sum_range_succ', Finset.sum_range_succ' _ n]
  simp only [diff, mul_sub, Finset.sum_sub_distrib, add_sub_right_comm]

section

variable {x : Clock i × OpticK.Phase 4} [ArcTheory]

omit [Finite i] [ArcTheory] in
theorem skew (f g : OP i) : br f g x = -br g f x := by
  rw [br_eq_sum, br_eq_sum, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply, Pi.mul_apply, neg_sub]
  rw [mul_comm, mul_comm (dx j f x)]

section

variable {f f' : OP i}

theorem add_left (hx : x ∈ over Ω) (h : Well w (over Ω) f)
    (k : Well w (over Ω) f') (g) :
    br (f + f') g x = br f g x + br f' g x := by
  have a := (h.add k).deep.sub_br k.deep g hx
  rw [add_sub_cancel_right, Pi.sub_apply] at a
  exact (eq_sub_iff_add_eq.mp a).symm

theorem mul_left (hx : x ∈ over Ω) (h : Well w (over Ω) f) (a : KC) (g) :
    br (a • f) g x = a * br f g x := by
  rw [br_dir, br_dir, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply, Pi.mul_apply, h.deep.dir_smul a _ hx, Pi.smul_apply, smul_eq_mul,
    mul_sub, mul_assoc]

theorem sum_left (hx : x ∈ over Ω) (n : ℕ) (a : ℕ → KC) {f : ℕ → OP i}
    (h : ∀ j, Well w (over Ω) (f j)) (g) :
    br (∑ j ∈ Finset.range n, a j • f j) g x = ∑ j ∈ Finset.range n, a j * br (f j) g x := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty, br_zero_left]; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      add_left hx (Well.sum fun j _ => (h j).smul _) ((h n).smul _),
      ih, mul_left hx (h n)]

end

omit [Finite i] [ArcTheory] in
theorem cast_power (t : K) (j : ℕ) (f : OP i) :
    t ^ j • f = (t : KC) ^ j • f := by
  funext y; rw [Pi.smul_apply, KC.smul_def, KC.ofK_pow]; rfl

variable (h : P.Claim Ω w r e d B H J) (hx : x ∈ over Ω) (t : K)
include h hx

theorem right_gen (f : OP i) {n} (hn : P.cap ≤ n) :
    br f (P.gen t) x = ∑ ℓ ∈ Finset.range n, (t : KC) ^ ℓ * br f (P.G ℓ) x := by
  simp only [Passage.gen, cast_power]
  rw [skew, sum_left hx _ _ h.wellG, ← Finset.sum_neg_distrib]
  rw [← pad (f := fun ℓ => (t : KC) ^ ℓ * br f (P.G ℓ) x) hn]
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [skew, mul_neg, neg_neg]
  · intro ℓ hl
    rw [(h.short ℓ hl).1, br_zero_right, Pi.zero_apply, mul_zero]

theorem osc_gen (f : OP i) {n} (hn : P.cap ≤ n) :
    (1 - (t : KC)) * br f (P.gen t) x =
      ∑ ℓ ∈ Finset.range (n + 1), (t : KC) ^ ℓ * br f (diff P.G ℓ) x := by
  rw [right_gen h hx t _ (hn.trans n.le_succ), shift]
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    cases ℓ with
    | zero => rfl
    | succ ℓ =>
      rw [diff, diff, (h.wellG _).deep.br_sub (h.wellG _).deep f hx, Pi.sub_apply]
  · rw [(h.short n hn).1, br_zero_right]; rfl

theorem cross_gen :
    br (inert (P.addend t)) (P.gen t) x =
      ∑ ℓ ∈ Finset.range (2 * P.cap + 1), (t : KC) ^ ℓ *
        ∑ j ∈ Finset.range ℓ, br (inert (P.V j)) (P.G (ℓ - 1 - j)) x := by
  have a : (inert (P.addend t) : OP i) =
      ∑ j ∈ Finset.range P.cap, (t : KC) ^ (j + 1) • inert (P.V j) := by
    funext y
    simp only [inert, Passage.addend, Finset.sum_apply, Pi.smul_apply, KC.smul_def,
      KC.ofK_pow, smul_eq_mul]
  rw [a, sum_left hx _ _ (fun j => (h.wellV j).inert)]
  simp only [right_gen h hx t _ le_rfl]
  refine triangle _ _ (fun j k => br (inert (P.V j)) (P.G k) x) (fun j k l => ?_)
  rcases l with l | l
  · rw [(h.short j l).2, inert_zero, br_zero_left]; rfl
  · rw [(h.short k l).1, br_zero_right]; rfl

omit h hx [ArcTheory] in
def term (P : Passage i) (H : OP i) (ℓ : ℕ) : OP i :=
  br (inert (Clock.mean H)) (P.G ℓ) +
    (∑ j ∈ Finset.range ℓ, br (inert (P.V j)) (P.G (ℓ - 1 - j))) +
    br (Clock.osc H) (diff P.G ℓ)

theorem expansion [IntegrationTheory] [GenericTheory] (hw : Wide w Ω) :
    br (P.ham H t) (P.gen t) x =
      ∑ ℓ ∈ Finset.range (2 * P.cap + 1), (t : KC) ^ ℓ * term P H ℓ x := by
  have a := h.well.osc hw
  have b : Well w (over Ω) (inert (Clock.mean H) : OP i) := (h.well.mean hw).inert
  have c : Well w Ω (P.addend t) := by
    refine Well.sum fun j _ => ?_
    rw [show t ^ (j + 1) • P.V j = (↑(t ^ (j + 1)) : KC) • P.V j from
      funext fun y => KC.smul_def ..]
    exact (h.wellV j).smul _
  have v : (1 - t) • Clock.osc H = (1 - (t : KC)) • Clock.osc H := by
    funext y; rw [Pi.smul_apply, KC.smul_def, KC.ofK_sub, KC.ofK_one]; rfl
  have hn : P.cap ≤ 2 * P.cap := by omega
  rw [Passage.ham, v, add_left hx (b.add (a.smul _)) c.inert, add_left hx b (a.smul _),
    mul_left hx a, cross_gen h hx t, osc_gen h hx t _ hn,
    right_gen h hx t _ (hn.trans (Nat.le_succ _)), add_right_comm]
  simp only [term, Pi.add_apply, Finset.sum_apply, mul_add, Finset.sum_add_distrib]

end

section

variable [ArcTheory]

theorem time_diff (t : K) (A F : KC) (v : ℕ → KC) (c : ℕ) :
    difZ (fun s => A + (1 - s) • F + ∑ j ∈ Finset.range c, s ^ (j + 1) • v j) t 1 =
      -F + ∑ j ∈ Finset.range c, (t : KC) ^ j * ((j : KC) + 1) * v j := by
  have a := (HolAt.const 1).sub (HolAt.id (x := t))
  have b := a.smul (HolAt.const F)
  have d j := (HolAt.id.pow (x := t) (j + 1)).smul (HolAt.const (v j))
  rw [((HolAt.const A).add b).difZ_add (HolAt.sum (fun j _ => d j)),
    HolAt.difZ_sum (fun j _ => d j), (HolAt.const A).difZ_add b,
    a.difZ_smul (HolAt.const F), (HolAt.const 1).difZ_sub HolAt.id, difZ_id,
    difZ_const, difZ_const, difZ_const, zero_sub, neg_smul, one_smul, smul_zero, add_zero,
    zero_add]
  refine congrArg (-F + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [(HolAt.id.pow _).difZ_smul (HolAt.const _), difZ_const, smul_zero, add_zero,
    HolAt.id.difZ_pow, difZ_id, mul_one, Nat.add_sub_cancel, KC.smul_def, KC.ofK_mul,
    KC.ofK_pow, KC.ofK_natCast, Nat.cast_add, Nat.cast_one, mul_comm (_ + 1)]

def speed (P : Passage i) (H : OP i) (ℓ : ℕ) : OP i :=
  ((ℓ : KC) + 1) • inert (P.V ℓ) - if ℓ = 0 then Clock.osc H else 0

theorem time_ham (h : P.Claim Ω w r e d B H J) (t : K) (x) :
    difZ (fun s => P.ham H s x) t 1 =
      ∑ ℓ ∈ Finset.range (2 * P.cap + 1), (t : KC) ^ ℓ * speed P H ℓ x := by
  simp only [Passage.ham, Pi.add_apply, inert, Passage.addend, Pi.smul_apply, Finset.sum_apply]
  rw [time_diff t _ _ (fun ℓ => P.V ℓ x.2)]
  simp only [speed, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  simp only [inert, mul_assoc, ite_apply, Pi.zero_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range, Nat.zero_lt_succ, ite_true, pow_zero, one_mul]
  rw [add_comm, ← sub_eq_add_neg, pad (show P.cap ≤ 2 * P.cap + 1 by omega)]
  intro j hj
  rw [(h.short j hj).2, Pi.zero_apply, mul_zero, mul_zero]

omit [ArcTheory] in
theorem coefficient (x : Clock i × OpticK.Phase 4)
    (ok : d.χ x.2 = 1 ∨ EqOn (Clock.osc H) 0 (over (disc w x.2))) (ℓ) :
    speed P H ℓ x - term P H ℓ x =
      ((ℓ : KC) + 1) * (P.V ℓ - P.flux H ℓ) x.2 - P.fault d H ℓ x := by
  have off :
      d.χ x.2 * ((if ℓ = 0 then Clock.osc H else 0) x +
        Clock.osc (br (Clock.osc H) (diff P.G ℓ)) x) =
      (if ℓ = 0 then Clock.osc H else 0) x +
        Clock.osc (br (Clock.osc H) (diff P.G ℓ)) x := by
    rcases ok with a | a
    · rw [a, one_mul]
    have hx : x ∈ over (disc w x.2) := mem_disc_self
    have hw : Wide w (disc w x.2) := fun _ hy => disc_subset hy
    have b := br_eq_zero_left (b := diff P.G ℓ) hw a
    have c : (if ℓ = 0 then Clock.osc H else 0) x = 0 := by
      split
      · exact a hx
      · rfl
    rw [c, zero_add, eq_osc b hx, Clock.osc_zero, Pi.zero_apply, mul_zero]
  have nz : (ℓ : KC) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero ℓ
  simp only [speed, term, Passage.flux, Passage.fault, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, inert, Pi.add_apply, Pi.mul_apply]
  rw [off, mul_sub, mul_inv_cancel_left₀ nz]
  simp only [Clock.osc, Pi.sub_apply, inert]
  abel

theorem homotopy [IntegrationTheory] [GenericTheory]
    (h : P.Claim Ω w r e d B H J) (m : Room Ω w r)
    {t : K} (ht : Price 0 t) (θ z) (hz : z ∈ Ω)
    (ok : d.χ z = 1 ∨ EqOn (Clock.osc H) 0 (over (disc w z))) :
    Price e (difZ (fun s => P.ham H s (θ, z)) t 1 +
      br (P.gen t) (P.ham H t) (θ, z)) := by
  have hx : (θ, z) ∈ over Ω := hz
  rw [time_ham h, skew, expansion h hx t m.wide, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]
  refine Price.sum fun ℓ _ => ?_
  rw [← mul_sub, coefficient _ ok ℓ]
  refine ((ht.ofK.pow ℓ).mul (q := e) ?_).mono (by rw [mul_zero, zero_add])
  exact ((((Price.natCast ℓ).add .one).mul (h.flux ℓ z hz)).mono
    (by rarith [m.pos, m.le])).sub (h.fault ℓ _ hx)

end

/-! ## Light comparisons

We want to take a difference of Hamiltonians **after subtracting
bare momentum squares**, and see that the mean gives the same
quantity with momentum squares of the averaged metrics. It's not
exact, but we exploit smallness of the perturbations and that
they have mean zero.
-/

section Inverse

structure Sound (w : ℝ) (G : KM) : Prop where
  price : Price (-w) G
  low : Low w G.det

theorem patch_sound {g : MF} {x} (h : Raw.Patch w g x) : Sound w (g x) :=
  ⟨h.price _ mem_disc_self, fun a => h.low a.neg.re⟩

variable {G G' Y Y' : KM}

theorem Sound.unit (h : Sound w G) : IsUnit G.det :=
  isUnit_iff_ne_zero.mpr h.low.ne_zero

theorem Sound.inv (h : Sound w G) : Price (-(4 * w)) G⁻¹ :=
  (h.price.matrix_invZ h.low).mono (by rw [Fintype.card_fin, Nat.cast_ofNat]; rarith)

theorem Sound.add [ArcTheory] (h : Sound w G) (m : Room Ω w r) (y : Price r Y) :
    Sound w (G + Y) where
  price := h.price.add (y.mono (by rarith [m.le, m.pos]))
  low := (FairZ.id m.pos.le h.price).det.low h.low <| by
    rw [mem_disc, add_sub_cancel_left]
    exact y.high (by rw [Fintype.card_fin, Nat.cast_ofNat]; rarith [m.le, m.pos])

theorem Sound.identity (h : Sound w G) (k : Sound w G') :
    G⁻¹ - G'⁻¹ = -(G⁻¹ * (G - G') * G'⁻¹) := by
  rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ h.unit]
  rw [one_mul, mul_assoc, Matrix.mul_nonsing_inv _ k.unit, mul_one, neg_sub]

theorem Sound.lip (h : Sound w G) (k : Sound w G') (a : Price p (G - G')) :
    Price (p - 8 * w) (G⁻¹ - G'⁻¹) := by
  rw [h.identity k]
  exact (((h.inv.mul a).mul k.inv).neg).mono (by rarith)

/-- Mixed remainder estimate for matrix inversion. Start with
`B - A = - B Y A` (`A`, `B` the inverses before, after).
Then the residual after taking a difference Δ and handling the main
ΔY term is

`-(B - A) ΔY A - ΔB Y' A - B' Y' ΔA`. -/
theorem residual [ArcTheory] (m : Room Ω w r) (h : Sound w G) (k : Sound w G')
    (y : Price r Y) (y' : Price r Y') (g : Price p (G - G')) (z : Price p (Y - Y')) :
    Price (p + r - 12 * w) (((G + Y)⁻¹ - G⁻¹) - ((G' + Y')⁻¹ - G'⁻¹)
      + G⁻¹ * (Y - Y') * G⁻¹) := by
  have b := h.add m y
  have c := k.add m y'
  have a : Price (r - 8 * w) ((G + Y)⁻¹ - G⁻¹) :=
    b.lip h (by rw [add_sub_cancel_left]; exact y)
  have d : Price (p - 8 * w) ((G + Y)⁻¹ - (G' + Y')⁻¹) :=
    b.lip c (by rw [add_sub_add_comm]; exact g.add z)
  have a₁ := ((a.mul z).mul h.inv).mono (show p + r - 12 * w ≤ _ by rarith)
  have a₂ := a₁.add (((d.mul y').mul h.inv).mono (by rarith))
  have v := (a₂.add (((c.inv.mul y').mul (h.lip k g)).mono (by rarith))).neg
  rw [b.identity h, c.identity k, add_sub_cancel_left, add_sub_cancel_left]
  refine Eq.mp (congrArg (Price _) ?_) v
  simp only [mul_sub, sub_mul]
  abel

end Inverse

open OpticK (Phase)

section

def quad (z : Phase 4) : KM →ₗ[K] KC where
  toFun A := ∑ j, ∑ k, A j k * (z.2 j : KC) * (z.2 k : KC)
  map_add' _ _ := by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Matrix.smul_apply, smul_mul_assoc, ← Finset.smul_sum]; rfl

theorem price_quad {z : Phase 4} (hz : Price (-w) z.2)
    {A : KM} (a : Price p A) : Price (p - 2 * w) (quad z A) := by
  change Price _ (∑ j, ∑ k, A j k * (z.2 j : KC) * (z.2 k : KC))
  exact Price.sum fun j _ => Price.sum fun k _ =>
    (((a j k).mul (hz j).ofK).mul (hz k).ofK).mono (by rarith)

def response (z : Phase 4) (G : KM) : KM →ₗ[K] KC :=
  (quad z).comp ((LinearMap.mulRight K G⁻¹).comp (LinearMap.mulLeft K G⁻¹))

end

section

variable [ArcTheory] {gain : ℝ}

theorem linearize (m : Room Ω w r) {G G' Y Y' : KM}
    (h : Sound w G) (k : Sound w G')
    (y : Price r Y) (y' : Price r Y') (g : Price p (G - G')) (a : Price p (Y - Y'))
    (lo : 0 ≤ gain) (hi : gain ≤ r - 100 * w)
    {z : Phase 4} (hz : Price (-w) z.2) {X : KC}
    (u : Price (p + gain) (X - (quad z (G + Y)⁻¹ - quad z (G' + Y')⁻¹))) :
    Price (p - 10 * w) X ∧
      Price (p + gain) (X - (quad z G⁻¹ - quad z G'⁻¹) + response z G (Y - Y')) := by
  rw [← map_sub] at u
  constructor
  · have b := (h.add m y).lip (p := p) (k.add m y') (by rw [add_sub_add_comm]; exact g.add a)
    simpa only [sub_add_cancel] using (u.mono (by rarith [lo, m.pos])).add
      ((price_quad hz b).mono (show p - 10 * w ≤ _ by rarith))
  · have b := u.add ((price_quad hz (residual m h k y y' g a)).mono (by rarith [hi, m.pos]))
    rw [sub_sub_sub_comm, map_add, map_sub _ (_ - _), ← add_assoc, sub_add_sub_cancel, map_sub] at b
    exact b

open Passage (Fit)

variable {U : Set K4} {F : MF → OH} {g g' : MF} {Y Y' : MP i}

theorem metric_deep (u : MapsTo Prod.fst Ω U) (q : MetricForm F)
    (a : Fit U w r g Y) :
    Deep (10 * w) Ω (F g) := by
  intro z hz
  have h := a.patch z.1 (u hz)
  have fair : FairZ w z.1 g := ⟨h.nonneg, h.hol, h.price⟩
  have inv := (fair.matrix_inv (patch_sound h).low).mono (show _ ≤ 10 * w by
    rw [Fintype.card_fin, Nat.cast_ofNat]; rarith [h.nonneg])
  have fst : MapsTo Prod.fst (disc (10 * w) z) (disc (10 * w) z.1) :=
    fun y hy => by rw [disc_prod] at hy; exact hy.1
  have vel (j : Fin 4) : Hol (fun y : Phase 4 => (y.2 j : KC)) (disc (10 * w) z) :=
    fun _ b c => ((Hol.id.snd.apply j) b c).ofK
  rw [funext (q g)]
  exact Hol.sum fun j _ => Hol.sum fun k _ =>
    (((inv.hol.comp Hol.id.fst fst).entryZ j k).mul (vel j)).mul (vel k)

omit [ArcTheory] in
theorem mean_response (a : Fit U w r g Y) (b : Fit U w r g' Y') :
    Clock.mean (fun x : Clock i × Phase 4 =>
      response x.2 (g x.2.1) ((Y - Y') (x.1, x.2.1))) = 0 := by
  let T (x : Clock i × Phase 4) := (Y - Y') (x.1, x.2.1)
  funext z
  have h : Clock.mean T z = 0 := by
    change Clock.mean (Y - Y') z.1 = 0
    rw [Clock.mean_sub, a.mean_zero, b.mean_zero, sub_self]; rfl
  exact (Clock.mean_map (fun y => response y (g y.1)) T z).trans (by rw [h, map_zero]; rfl)

variable [IntegrationTheory] [GenericTheory]

/-- Given that the shift-dependent `X` tracks a difference of
momentum squares, estimate `X` and show its mean tracks the difference
of momentum squares for averaged metrics. The mixed remainder
estimate lets us work to first order in the perturbations, so the
response being mean-zero handles the main issue. -/
theorem before (m : Room Ω w r)
    (u : MapsTo Prod.fst Ω U) (v : PriceOn Ω (-w) Prod.snd)
    (q : MetricForm F) (a : Fit U w r g Y) (b : Fit U w r g' Y')
    (lo : 0 ≤ gain) (hi : gain ≤ r - 100 * w)
    (gg : PriceOn U p (g - g')) (yy : Above U p (Y - Y'))
    {X : OP i} (lift : ∀ z ∈ Ω, Lifts (fun θ => X (θ, z)))
    (err : ∀ θ, PriceOn Ω (p + gain)
      (freeze X θ - (F (g + freeze Y θ) - F (g' + freeze Y' θ)))) :
    Above Ω (p - 10 * w) X ∧ PriceOn Ω (p + gain) (Clock.mean X - (F g - F g')) := by
  let L : OP i := fun x => response x.2 (g x.2.1) ((Y - Y') (x.1, x.2.1))
  let E := X - inert (F g - F g') + L
  have est (z : Phase 4) (hz : z ∈ Ω) (θ) :
      Price (p - 10 * w) (X (θ, z)) ∧ Price (p + gain) (E (θ, z)) := by
    have h := err θ z hz
    rw [Pi.sub_apply, Pi.sub_apply, q, q] at h
    have hz' := u hz
    simp only [E, Pi.add_apply, Pi.sub_apply, inert]
    rw [q, q]
    exact linearize m (patch_sound (a.patch _ hz')) (patch_sound (b.patch _ hz'))
      (a.small (θ, z.1) hz') (b.small _ hz') (gg _ hz') (yy _ hz') lo hi (v _ hz) h
  have em : Clock.mean E = Clock.mean X - (F g - F g') := by
    have l : Clock.mean L = 0 := mean_response a b
    dsimp only [E]
    rw [Clock.mean_add, l, add_zero, Clock.mean_sub, Clock.mean_inert]
  refine ⟨fun x hx => (est _ hx x.1).1, ?_⟩
  rw [← em]
  intro z hz
  have ll : Lifts (fun θ => L (θ, z)) :=
    ((a.lifts.sub b.lifts).comp (LiftsOn.id.pair (.const z.1)) (fun _ _ => trivial)).linear
      (response z (g z.1))
  have le : Lifts (fun θ => E (θ, z)) :=
    ((lift z hz).sub (.const ((F g - F g') z))).add ll
  rw [← zero_add (p + gain)]
  exact price_integralZ_finite (by rw [unitZ_mass]; exact .one) (le.mono (subset_univ _))
    (fun θ _ => (est z hz θ).2)

variable [TransferTheory] [FilterTheory]

theorem light
    (h : P.Claim Ω w r e d B H J) (h' : P'.Claim Ω w r e d B H' J')
    (m : Room Ω w r) (u : MapsTo Prod.fst Ω U) (v : PriceOn Ω (-w) Prod.snd)
    (q : MetricForm F) (a : Fit U w r g Y) (b : Fit U w r g' Y')
    (c : PriceOn Ω r (Clock.mean H - F g))
    (s : B.Secures Ω w ε d (F g)) (he : 0 < ε)
    (lo : 0 ≤ gain) (hi : gain ≤ r - 100 * w) (l : p + gain ≤ e)
    (gg : PriceOn U p (g - g')) (yy : Above U p (Y - Y'))
    (err : ∀ θ, PriceOn Ω (p + gain)
      ((freeze H θ - F (g + freeze Y θ)) - (freeze H' θ - F (g' + freeze Y' θ)))) :
    PriceOn Ω (p + gain) ((J - F g) - (J' - F g')) := by
  obtain ⟨one, two⟩ := before m u v q a b lo hi gg yy (X := H - H')
    (fun z hz => (h.well.sub h'.well).lifts.comp (LiftsOn.id.pair (.const z)) (fun _ _ => hz))
    (fun θ => by have k := err θ; rw [sub_sub_sub_comm] at k; exact k)
  have three := (stability h h' m (metric_deep u q a) c s he one).2.mono
    (le_min l (by rarith [hi, m.pos]))
  rw [sub_sub_sub_comm, ← Clock.mean_sub] at three
  rw [sub_sub_sub_comm]
  simpa only [sub_add_sub_cancel] using three.add two

theorem light_skip {Z : OH}
    (h : P.Claim Ω w r e d B H J)
    (m : Room Ω w r) (u : MapsTo Prod.fst Ω U) (v : PriceOn Ω (-w) Prod.snd)
    (q : MetricForm F) (a : Fit U w r g Y)
    (lo : 0 ≤ gain) (hi : gain ≤ r - 100 * w) (l : p + gain ≤ e)
    (yy : Above U p Y)
    (err : ∀ θ, PriceOn Ω (p + gain) (freeze H θ - F (g + freeze Y θ) - Z)) :
    PriceOn Ω (p + gain) (J - F g - Z) := by
  have b : Fit U w r g (0 : MP i) :=
    ⟨a.patch, Clock.mean_zero, LiftsOn.const 0, .zero⟩
  have lf (z) (hz : z ∈ Ω) : Lifts (fun θ => (H - inert (F g + Z) : OP i) (θ, z)) :=
    (h.well.lifts.comp (LiftsOn.id.pair (.const z)) (fun _ _ => hz)).sub (.const ((F g + Z) z))
  obtain ⟨one, two⟩ := before m u v q a b lo hi (p := p) (by rw [sub_self]; exact .zero)
    (by rw [sub_zero]; exact yy) lf (fun θ => by
      rw [show freeze (0 : MP i) θ = 0 from rfl, add_zero]
      change PriceOn _ _ ((freeze H θ - (F g + Z)) - _)
      rw [sub_sub_sub_comm, add_sub_cancel_left]
      exact err θ)
  rw [sub_self, sub_zero, Clock.mean_sub, Clock.mean_inert] at two
  have osc : Above Ω (p - 10 * w) (Clock.osc H) := by
    have k := one.sub (two.mono (by rarith [lo, m.pos])).inert
    change Above _ _ (H - _ - (inert (Clock.mean H) - inert (F g + Z))) at k
    rw [sub_sub_sub_cancel_right] at k
    exact k
  have three := (quiet h m osc).mono (le_min l (by rarith [hi, m.pos]))
  simpa only [sub_add_sub_cancel, sub_sub] using three.add two

end

end Proof
end

public section

section

open ZoomCalc

theorem providePassage [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [GenericTheory] :
    PassageTheory where
  homotopy := Proof.homotopy
  quiet := fun h => Proof.quiet h
  tax_price := fun h => Proof.tax_price h
  stability := Proof.stability
  small := Proof.small
  light_skip := Proof.light_skip
  light := Proof.light

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Avg.providePassage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg
