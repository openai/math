module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Program
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Field
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Macro
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Here
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePacket
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.PacketTrace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FirstStatAuxBridge

/-!
# Dyadic estimates for the state ball

[V] D10 X-norm facts and D0 input bounds.

* `Here.upgrade`: the spacetime estimates for the field and linearized equation
  imply also the dyadic trace component of the norm, via energy on packets.
* `Here.feed_ok`: inputs made from a state in the ball meet the prices needed
  for the statistical construction; in particular each dyadic piece of the metric
  has the right error bound for the linearized equation.
* `HX.jet`, `jet_one`, `low_jet`, `low_sub_jet`: pointwise scaled derivative estimates
  on the field and frequency truncations. Slice Bernstein on packets, spacetime
  Sobolev for the high tail, geometric summation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

noncomputable section

open scoped Dominance StableAttractors.Price

attribute [local instance] Run.curr

open DSS (dy low level)
variable [Run] {v : ℋ Met} {j e : ℝ}

namespace Dyad

/-! ## The linearized equation on dyadic pieces -/

abbrev Smooth (v : ℋ Met) := Ev (Gear.Has per 20 v)
abbrev Clear (v : ℋ Met) := Ev (Gear.Has per 10 v)

lemma clear (h : Smooth v) : Clear v := h.mono fun h => h.lower priced

section Comm

open Solve
open scoped Matrix.Norms.Elementwise

def atom (i : ℕ) (w : Loc) : Staff := DSS.dySym i w • (1 : Staff)

lemma atom_order (i : ℋ ℕ) (a : ℝ) :
    (DSS.standard N.g).S a (level i ^ (-a)) (atom i) := by
  simpa only [add_zero, mul_one] using! ((DSS.standard N.g).dy (d := 4) i a).smul
    (.const (.const (1 : Staff)))

lemma atom_real (i : ℋ ℕ) : Ev (Reality per (atom i)) := by
  evt []
  refine Reality.weight (a := fun _ => 1) ?_ ⟨DSS.dy_real _, DSS.dy_echo _ _⟩
  exact fun a b => ⟨fun _ _ _ => by simp [PDO.entry, Matrix.one_apply], fun _ _ => rfl⟩

lemma atom_eq (i : ℋ ℕ) (hr : Clear v) : Ev (op (atom i) v = dy i v) :=
  hr.mono fun h => op_scalar (DSS.dy_temp _) Reg.ready h

variable [Cut] {u : ℋ (X 4)} {r : ℋ ℝ} {s : ℝ}

lemma unc_clear (hu : Here u) (hr : Smooth v) : Clear (op (unc u) v) :=
  (op_bound hu.principal_symbol.1 hu.principal_symbol.2
    ok2_20 hr hr).1.mono fun h => h.lower priced

/-- Only the order-two part needs a commutator gain. The dyadic intertwiner is scalar,
so the top symbols cancel, leaving order one. We additionally shift order by any real
`-(t-s)` at cost the opposite power of the frequency. -/
lemma commutator (hu : Here u) (hr : Smooth v) (hv : H (s + 1) v r)
    (i : ℋ ℕ) (t : ℝ) :
    H t (op (unc u) (dy i v) - dy i (op (unc u) v)) (r * level i ^ (t-s)) := by
  obtain ⟨P, Rp⟩ := hu.principal_symbol
  have A := atom_order i (-(t-s))
  rw [neg_neg] at A
  have A0 := atom_order i 0
  have Ra := atom_real i
  have left := comp_bound P A Rp Ra P A0
    (by unfold DSS.Ready; norm_num) (by unfold DSS.Ready; norm_num) hr hv.has
  have right := comp_bound A P Ra Rp A0 P
    ok2_20 (by unfold DSS.Ready; norm_num) hr hv.has
  simp only [DSS.standard, show s+1 - (2 + -(t-s) - (1-0)) = t by ring,
    show s+1 - (-(t-s) + 2 - (1-0)) = t by ring, one_mul, mul_one] at left right
  have rem := H.sub ⟨left.1, left.2⟩ ⟨right.1, right.2⟩
  refine (rem.mono ((Gauge.Dom.refl.mul hv.norm).congr_right (.all (mul_comm ..)))).congr ?_
  evt [atom_eq i (clear hr), atom_eq i (unc_clear hu hr)] with h₁ h₂
  have comm : unc u * atom i = atom i * unc u := by
    funext z
    simp [atom]
  rw [comm, h₁, h₂, sub_sub_sub_cancel_right]

lemma dy_L (hu : Here u) (hr : Smooth v) (hv : H (s + 1) v r) (hl : H s (L u v) r)
    (i : ℋ ℕ) (t : ℝ) :
    H t (L u (dy i v)) (r * level i ^ (t-s)) := by
  have P : H s (op (unc u) v) r :=
    (hl.sub (hu.L_sub hr hv)).congr (.all (sub_sub_cancel _ _))
  have head := (commutator hu hr hv i t).add (P.dy (unc_clear hu hr) i t)
  have hd := hv.dy (clear hr) i
  have tail := hu.L_sub (hd 20).has (hd (t + 1))
  simp only [add_sub_add_right_eq_sub] at tail
  simpa only [sub_add_cancel] using tail.add head

end Comm

/-! ## The slab and slice estimates in packet form -/

variable {i : ℋ ℕ} {a b : ℝ}

/-- Dyadic Sobolev bound to packet cost (including spacetime L²). -/
lemma slab (h : ∀ t : ℝ, H t v (powN (b + t*a))) : Cost a a .slab b v := by
  have h0 : H 0 v (powN b) := by simpa using h 0
  refine Cost.slab_iff.mpr ⟨Packet.of_sob
    (h0.has.mono fun h => h.1) (fun t => (h t).has.mono fun h => h.2) b ?_ le_rfl, ?_⟩
  · intro t
    rw [max_self]
    exact Scale.Bd.of_dom (h t).norm
  · intro s
    refine Scale.Bd.of_dom ((h0.norm.const_mul (Module.finrank ℝ (Mat 4))).mono_left ?_)
    evt [h0.has] with hv
    rw [Real.norm_of_nonneg (Torus.mass_nonneg _)]
    exact (hv.2.bd.ub (NeZero.pos _) s).mass_le.trans (le_abs_self _)

def fee (j e a : ℝ) : ℝ := e - 1.505*a - max 0 ((a-1) * (j-2))

omit [Run] in
lemma ge (i : ℋ ℕ) : Ev (1 ≤ level i) := .all (DSS.level_one _)

lemma has_mag (hi : Ev (level i ≤ freq ^ 2)) : ∃ a, N.Mag a (level i) := by
  have h : N.Bd 2 (level i) := by dominance only [N_facts, ge i, hi]
  exact h.modt.mag (fun hn => by dominance only [ge i, hn (-1)])

lemma nonneg (hi : N.Mag a (level i)) : 0 ≤ a := by dominance only [ge i, hi]

/-- `fee`: slice exponent in the ball definition, for `level i` of magnitude `a`. -/
lemma rate (hi : N.Mag a (level i)) :
    N.Mag (fee j e a) (tariff j i |powN e|) := by
  unfold fee tariff
  apply Scale.Mag.div
  · dominance only [N_facts, ge i, hi]
  · suffices ∀ {x : ℋ ℝ} {s : ℝ}, N.Mag s x → Ev (0 < x) →
        N.Mag (max 0 s) (max 1 x) by
      apply this
      · dominance only [N_facts, ge i, hi]
      · dominance only [N_facts, ge i]
    intro x s h hx
    dominance only [h, hx]

omit [Run] in
/-- Match this fee with spacetime L², choosing an affordable Sobolev order. -/
lemma pick (hj : 100 ≤ j) (e a : ℝ) :
    ∃ s, 0.505 ≤ s ∧ s ≤ j - 1 ∧
      fee j e a = e + (s - 0.505) - (s+1)*a := by
  rcases le_total 1 a with h | h
  · exact ⟨0.505 + (j-2), by price, by price, by unfold fee; price⟩
  · exact ⟨0.505, le_rfl, by price, by unfold fee; price⟩

lemma smooth (hj : 100 ≤ j) (hv : F j 1 v (powN e)) : Smooth v :=
  (hv.hi.lower (by price : (20:ℝ) ≤ _)).has

lemma shifted (hv : F j 1 v (powN e)) {s : ℝ} (h : 0.505 ≤ s) (hs : s ≤ j-1) :
    H (s+1) v (powN e * powN (s - 0.505)) := by
  simpa only [add_sub_add_right_eq_sub] using hv.middle (u := s+1) (by price) (by price)

lemma dy_fee {t b x c : ℝ} (hi : N.Mag a (level i)) (hc : b = e + c - x*a) :
    N.g.Dom (powN e * powN c * level i ^ (t-x)) (powN (b + t*a)) := by
  rw [show b + t*a = e + c + (t-x)*a by rw [hc]; ring]
  exact (((N.pow_mag e).mul (N.pow_mag c)).mul
    (by dominance only [ge i, hi])).bd.dom

lemma voice (hj : 100 ≤ j) (hv : F j 1 v (powN e)) (hi : N.Mag a (level i)) :
    Cost a a .slab (fee j e a) (dy i v) := by
  obtain ⟨s, h, hs, eq⟩ := pick hj e a
  exact slab fun t => ((shifted hv h hs).dy (clear (smooth hj hv)) i t).mono
    (dy_fee hi eq)

lemma trace_iff (hj : 100 ≤ j) (hv : F j 1 v (powN e)) (hi : N.Mag a (level i)) :
    (∀ (k : ℋ ℤ) (t : ℋ ℝ), N.g.Dom (norm2 (Torus.μ 3) (slice v i k t))
      (tariff j i |powN e|)) ↔
    Cost a a .slice (fee j e a) (dy i v) := by
  rw [Cost.slice_iff]
  refine ⟨fun h => ⟨(voice hj hv hi).packet, fun k t => ?_⟩, fun h k t => ?_⟩
  · exact .of_dom ((h k t).trans (rate hi).bd.dom)
  · exact (h.2 k t).dom.trans ((rate hi).lo.dom.mono (.all (by simp)))

lemma voice_slice {g : ℋ Met} (hj : 100 ≤ j) (hv : HX g j v (powN e))
    (hi : N.Mag a (level i)) (h : Ev (level i ≤ freq ^ 2)) :
    Cost a a .slice (fee j e a) (dy i v) :=
  (trace_iff hj hv.metric hi).mp (hv.trace (by price) i h)

end Dyad

open Dyad

variable {u : ℋ (X 4)}

/-- The spacetime norms for field and equation suffice to give the full ball;
this is used for outputs of the low-regularity inverse. -/
public theorem Here.upgrade [Cut] (hu : Here u) (hj : 100 ≤ j)
    (hv : F j 1 v (powN e)) (hl : F (j-1) 0 (L u v) (powN e)) :
    HX (bg u) j v (powN e) := by
  refine HX.make hv (hl.lo.lower priced) fun i h => ?_
  obtain ⟨a, hi⟩ := has_mag h
  apply (trace_iff hj hv hi).mpr
  apply trace_packet hu (nonneg hi) (voice hj hv hi)
  apply slab
  intro t
  obtain ⟨s, h₀, hs, eq⟩ := pick hj e a
  have r := shifted hv h₀ hs
  have l := hl.middle (u := s) (by price only [h₀]) (by price only [hs])
  rw [add_zero] at l
  exact (dy_L hu (smooth hj hv) r l i t).mono (dy_fee hi (by rw [eq]; ring))

/-! ## Feeding the statistical construction -/

public theorem Here.feed_ok [Cut] (hu : Here u) {x : ℋ State} (hx : Ev (x ∈ broad u)) :
    Feeds (bg u) (feed u x) := by
  change Ev (Ball u (m-1) x (10*R)) at hx
  have budget : N.g.Dom (10*R) R := .const_mul .refl _
  have hv : HX (bg u) (m-1) x.2 R := ⟨_, budget, hx.mono Ball.h⟩
  have hj : 100 ≤ m-1 := by price only [m_big]
  have hr := smooth hj hv.metric
  constructor
  · intro s
    have hf := F.of_bd (hx.mono Ball.f) budget
    have has := (hf.hi.lower (by price : (30:ℝ) ≤ _)).has
    have launch := (hu.M_cmd ((hx.mono Ball.f_sym).and has) (hf.lo.lower priced) s).fst
    exact ⟨launch.has, Scale.Bd.of_dom launch.norm⟩
  · evt [hx, clear hr] with hx hv
    intro i _
    exact Solve.scalar_symm (DSS.dy_temp i) Reg.ready ⟨hx.h_sym, hv⟩
  · intro i a hi ha
    have h : Ev (U ≤ freq ^ 2) := by dominance only [N_facts, U_facts, beta_info]
    have q : Ev (level i ≤ freq ^ 2) := by
      evt [hi, h]
      exact (DSS.level_mono.monotone hi).trans h
    exact (voice_slice hj hv ha q).up (by unfold fee; price)
  · intro i a _ ha
    apply slab
    intro t
    refine (dy_L hu hr (hv.metric.lo.lower ?_) hv.eqn i t).mono ?_
    · price
    · simpa only [powN, Real.rpow_zero, mul_one] using
        (dy_fee (e := radExp) (c := 0) (x := -0.465) (b := radExp + 0.465*a)
          (t := t) ha (by ring))

/-! ## Piecewise jets -/

namespace Dyad

variable {i : ℋ ℕ} {g : ℋ Met}

/-- Slice fee times the slice Bernstein factor. -/
def width [Trial] (j : ℝ) (i : ℕ) := tariff j i |R| * level i ^ (1.5 : ℝ)

lemma from_mag {p : ℋ ℝ} {a : ℝ} (hp : N.Mag a p) : N.g.Dom (powN a) p :=
  hp.lo.dom.mono (.all (by simp))

lemma near (hj : 100 ≤ j) (hv : HX g j v R) (hi : Ev (level i ≤ freq ^ 2)) :
    Jet ⊤ (level i) (dy i v) (width j i) := by
  obtain ⟨a, ha⟩ := has_mag hi
  have cost := (voice_slice hj hv ha hi).bern (nonneg ha)
  have h : Jet ⊤ (powN a) (dy i v) (powN (fee j radExp a + 1.5*a)) :=
    fun _ hx => cost.packet.sym cost.bd hx
  exact (h.scale (from_mag ha)).mono
    (from_mag ((rate ha).mul (by dominance only [ge i, ha])))

/-- Beyond the trace cutoff the very high Sobolev order alone gives the desired
pointwise bounds. Also works on an entire high tail to some finite order. -/
lemma deep {z : ℋ Met} {k : ℕ∞} (hj : 100 ≤ j) (hi : Ev (freq ^ 2 ≤ level i))
    (h : ∀ n : ℕ, n ≤ k →
      H (2.1 + n) z (R * powN (j-0.505) * level i ^ (2.1 + n - (j+1)))) :
    Jet k (level i) z (width j i) := by
  refine jet_of_h (by norm_num : (2:ℝ) < 2.1) fun n hn =>
    (h n hn).mono (.of_le ?_)
  evt [hi]
  unfold width tariff
  rw [max_eq_right (by price +logs only [one_lt_freq, hi, hj])]
  price +logs only [one_lt_freq, hi]

/-- Per-piece sup norm and all derivatives at that scale. -/
lemma piece (hj : 100 ≤ j) (hv : HX g j v R) (i : ℋ ℕ) :
    Jet ⊤ (level i) (dy i v) (width j i) := by
  by_cases hi : Ev (level i ≤ freq ^ 2)
  · exact near hj hv hi
  rw [← Ev.not_iff] at hi
  push Not at hi
  exact deep hj (hi.mono le_of_lt) fun _ _ =>
    hv.metric.hi.dy (clear (smooth hj hv.metric)) i _

/-! ## Summing -/

/-- Geometric summability weight, chosen to work also for telescope errors. -/
@[price_unfold, expose] public def kernel (i : ℕ) := level i ^ (-1e-13 : ℝ)

public lemma kernel_sum (s : ℋ (Finset ℕ)) (r : ℋ ℝ) :
    N.g.Dom (∑ i ∈ s, |kernel i * r|) r := by
  simp only [abs_mul, ← Finset.sum_mul]
  have h : Summable kernel := by
    convert summable_geometric_of_lt_one
      (r := (2:ℝ)^(-1e-13 : ℝ)) (by positivity) (by price +logs) using 2 with i
    unfold kernel DSS.level
    rw [← Real.rpow_natCast_mul, mul_comm, Real.rpow_mul_natCast] <;> positivity
  refine Gauge.Dom.of_const (C := ∑' i, |kernel i|) ?_
  evt []
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (h.abs.sum_le_tsum _ (fun _ _ => abs_nonneg _)) (abs_nonneg _)

variable {p r : ℋ ℝ} {s : ℋ (Finset ℕ)} {k : ℕ}

/-- Derivative prices on one piece allow paying for it at
scale `p` and cost `kernel i * r`. -/
def Paid (j : ℝ) (p r : ℋ ℝ) (k : ℕ) (i : ℋ ℕ) : Prop :=
  ∀ n : ℕ, n ≤ k → N.g.Dom (width j i) (kernel i * r * (p / level i)^n)

lemma pile {z : ℋ (ℕ → Met)}
    (hp : ∀ i : ℋ ℕ, Ev (i ∈ s) → Paid j p r k i)
    (hz : ∀ i : ℋ ℕ, Ev (i ∈ s) → Jet k (level i) (z i) (width j i)) :
    Jet k p (∑ i ∈ s, z i) r := by
  have part (i : ℋ ℕ) (hi : Ev (i ∈ s)) : Jet k p (z i) (kernel i * r) :=
    .retune fun n hn => ((hz i hi).lower hn).mono (hp i hi n (Nat.cast_le.mp hn))
  conv => arg 3; ext; rw [Finset.sum_fn]
  exact fun x hx => (Gauge.Sym.hsum fun i hi => part i hi x hx).mono (kernel_sum _ _)

lemma union_range (hj : 100 ≤ j) (hv : HX g j v R)
    (hp : ∀ n : ℋ ℕ, Ev (n ≤ i) → Paid j p r k n) :
    Jet k p (low (level i) v) r := by
  have reg := clear (smooth hj hv.metric)
  refine (pile (s := Finset.range (i+1)) ?_ (fun n _ => (piece hj hv n).lower le_top)).congr
    (reg.mono fun h => DSS.sum_dy Reg.ready h.2 _)
  exact fun n hn => hp n (hn.mono fun h => Nat.lt_succ_iff.mp (Finset.mem_range.mp h))

lemma whole (hj : 100 ≤ j) (hv : HX g j v R)
    (hk : k ≤ j-10) (hp : ∀ i, Paid j p r k i) :
    Jet k p v r := by
  have reg := clear (smooth hj hv.metric)
  let n : ℋ ℕ := DSS.index (freq ^ 2) + 1
  have hi : Ev (freq ^ 2 ≤ level n) := .all (by
    intro; unfold n; rw [DSS.level_succ]; exact (DSS.index_large _).le)
  have hard := pile (s := {n}) (z := fun i => v - low (level i) v)
    (fun i _ => hp i) (fun i hm => deep hj
      (by evt [hi, hm]; simpa only [Finset.mem_singleton.mp hm] using hi)
      (fun q hq => hv.metric.hi.high reg (ge i) (by
        norm_cast at hq; price only [hk, hq])))
  simpa only [Finset.sum_singleton, sub_add_cancel] using hard.add
    (union_range hj hv (i := n) fun i _ => hp i)

/-- Width (after extracting kernel) ≤ R times a small negative power
and a cutoff factor. To absorb the change of derivative cost. -/
lemma pay (hj : 100 ≤ j)
    (h : ∀ q : ℕ, q ≤ k →
      Ev (R * level i ^ (-0.004 : ℝ) * max 1 (level i / freq) ^ (2-j) ≤
        r * (p / level i)^q)) :
    Paid j p r k i := by
  intro q hq
  apply Gauge.Dom.of_le
  evt [h q hq] with hh
  rw [mul_assoc]
  have e := DSS.level_one i
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh
    (show 0 ≤ kernel i by price only [e])).trans (le_abs_self _))
  have w : max 1 ((level i / freq) ^ (j - 2)) = max 1 (level i / freq) ^ (j - 2) := by
    price +logs only [hj, one_lt_freq, e]
  unfold width tariff
  rw [w]
  price +logs only [one_lt_freq, e]

lemma pay_freq (hj : 100 ≤ j)
    (h : Ev (R * max 1 (level i / freq) ^ (k-(j-2)) ≤ r)) :
    Paid j freq r k i := by
  refine pay hj fun q hq => ?_
  evt [h]
  apply le_trans _ (mul_le_mul_of_nonneg_right h
    (by price only [one_lt_freq, DSS.level_one i]))
  price +logs only [one_lt_freq, DSS.level_one i, hq]

lemma pass (hj : 100 ≤ j) {a b : ℋ ℝ}
    (h : Ev (1 ≤ a ∧ a ≤ max 1 (level i / freq) ∧ max 1 (level i / freq) ≤ b)) (n : ℕ) :
    Paid j freq (R * a ^ (-20:ℝ) * b ^ n) (n+5) i := by
  apply pay_freq hj
  evt [h]
  generalize max 1 (level i / freq) = c at h ⊢
  price +logs only [hj, h, one_lt_freq]

end Dyad

variable {g : ℋ Met}

public theorem HX.jet (hj : 100 ≤ j) (hv : HX g j v R)
    (n : ℕ) (hn : n ≤ j-10) :
    Jet n freq v R := by
  refine whole hj hv hn fun i => pay_freq hj ?_
  evt []
  price +logs only [hn, one_lt_freq, DSS.level_one i]

/-- Extra gain on the first derivative. -/
public theorem HX.jet_one (hj : 100 ≤ j) (hv : HX g j v R) :
    Jet 1 (powN 0.996) v R := by
  refine whole hj hv (k := 1) (by price only [hj]) fun i => pay hj fun q hq => ?_
  evt []
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (powN_pos _).le
  interval_cases q <;> price +logs only [hj, one_lt_freq, DSS.level_one i]

/-- Through five derivatives at the slow scale; further ones each cost the cutoff. -/
public theorem HX.low_jet (hj : 100 ≤ j) (hv : HX g j v R)
    {i : ℋ ℕ} (hi : Ev (freq ≤ level i)) (n : ℕ) :
    Jet (↑n+5) freq (low (level i) v) (R * (level i / freq)^n) := by
  rw [← show (↑(n+5 : ℕ) : ℕ∞) = ↑n+5 by simp]
  refine union_range hj hv fun l hl => ?_
  have h : Ev (1 ≤ (1:ℝ) ∧ 1 ≤ max 1 (level l / freq) ∧ max 1 (level l / freq) ≤ level i / freq) := by
    evt [hi, hl]
    price +logs only [one_lt_freq, hi, DSS.level_one l, DSS.level_mono.monotone hl]
  simpa using pass hj h n

/-- Same, with power decay from a lower cutoff. -/
public theorem HX.low_sub_jet (hj : 100 ≤ j) (hv : HX g j v R)
    {i k : ℋ ℕ} (hi : Ev (freq ≤ level i)) (hik : Ev (i ≤ k)) (n : ℕ) :
    Jet (↑n+5) freq (low (level k) v - low (level i) v)
      (R * (level i / freq) ^ (-20 : ℝ) * (level k / freq)^n) := by
  rw [← show (↑(n+5 : ℕ) : ℕ∞) = ↑n+5 by simp]
  refine (pile (z := fun l => dy l v) (j := j) (s := Finset.Ico (i+1) (k+1)) ?_
    (fun l _ => (piece hj hv l).lower le_top)).congr ?_
  · intro l hl
    refine pass hj ?_ n
    evt [hi, hl]
    obtain ⟨hl₀, hl₁⟩ := Finset.mem_Ico.mp hl
    have hi' := DSS.level_mono.monotone (show i ≤ l by omega)
    have hk' := DSS.level_mono.monotone (show l ≤ k by omega)
    price +logs only [one_lt_freq, hi, hi', hk']
  · evt [hik, clear (smooth hj hv.metric)] with hik reg
    rw [Finset.sum_Ico_eq_sub _ (by omega)]
    simp only [DSS.sum_dy Reg.ready reg.2]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
