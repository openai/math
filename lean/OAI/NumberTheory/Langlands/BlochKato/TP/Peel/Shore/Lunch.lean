module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore.Pass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore.Caliper

/-!
# AV Peel: accounting rules; packing a batch

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Real

section

lemma exp_two_large : 4 ≤ exp 2 := by
  have v := mul_self_le_mul_self (by norm_num) (add_one_le_exp 1)
  rw [← exp_add] at v
  norm_num at v
  exact v

lemma act_mem {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
    {N : Submodule E.R X} {x : X} (m : E.M) (h : x ∈ N) : m • x ∈ N :=
  E.stable_submodule N m h

variable {s : Shore K} {p : Stage K} {C : ℝ} (g : s.Rig C) {h r c : ℝ}
  {t v : ℕ →₀ Pole K} {x y : s.A}

include g

lemma Rig.nn : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 2).trans g.two

lemma Safe.loss (a : s.Safe p C h) : 0 ≤ C*p.tick := mul_nonneg g.nn a.tick_nn

lemma Safe.out (a : s.Safe p C h) : 0 ≤ p.out C := by
  unfold Toll.out
  linarith only [a.loss g, a.r]

lemma Cheap.in_W {f} (k : s.Cheap f r x) (hr : 1 ≤ r) : x ∈ s.W f 0 := by
  obtain ⟨_, pl, hi, u⟩ := k
  exact pl.leW g.lit (g.swatch.mem hi hr u)

lemma Cheap.act {f} (k : s.Cheap f r x) (hr : 1 ≤ r) (m : s.D.E.M) :
    s.Cheap f r (m • x) := by
  obtain ⟨_, pl, hi, u⟩ := k
  exact ⟨_, pl, hi, (g.swatch.ball hi).stable hr m u⟩

lemma Cheap.mono {f r'} (k : s.Cheap f r x) (hr : 1 ≤ r) (p : r ≤ r') : s.Cheap f r' x := by
  obtain ⟨_, pl, hi, u⟩ := k
  exact ⟨_, pl, hi, (g.swatch.ball hi).mono hr p u⟩

lemma Cheap.grow {f i} (k : s.Cheap f r x) (hr : 1 ≤ r) (p : f ≤ i) : s.Cheap i r x := by
  obtain ⟨t, pl, hi, u⟩ := k
  have b := pl.add_x (Stamp.ink (i-f))
  rw [add_sub_cancel] at b
  have h : t ≤ t + Finsupp.single s.x (ink K (i-f)) :=
    le_add_of_nonneg_right (Finsupp.single_nonneg.mpr ((ink_nonneg _).mpr (sub_nonneg.mpr p)))
  exact ⟨_, b, high_mono hi h, g.swatch.larger hi h hr u⟩

namespace Holds

lemma of (hi : s.High t) (nn : 0 ≤ r) (u : x ∈ s.low t (exp r)) : s.Holds t r 0 x :=
  ⟨nn, .zero (fun m => (g.swatch.ball hi).stable (one_le_exp nn) m u)⟩

lemma mono (hi : s.High t) (w : s.Holds t r c x) {q d : ℝ}
    (p : r ≤ q) (e : c ≤ d) : s.Holds t q d x :=
  ⟨w.radius.trans p, (w.force.mono e).imp (fun _ hx =>
    (g.swatch.ball hi).mono (one_le_exp w.radius) (exp_le_exp.mpr p) hx)⟩

lemma larger (hi : s.High t) (w : s.Holds t r c x) (h : t ≤ v) : s.Holds v r c x :=
  ⟨w.radius, w.force.imp (fun _ hx => g.swatch.larger hi h (one_le_exp w.radius) hx)⟩

lemma add (hi : s.High t) (w : s.Holds t r c x) {d : ℝ} (u : s.Holds t r d y) :
    s.Holds t (r+2) (c+d) (x+y) := by
  refine ⟨add_nonneg w.radius (by norm_num), (w.force.and u.force).imp ?_⟩
  rintro m ⟨a, b⟩
  rw [smul_add, add_comm r, exp_add]
  have hr := one_le_exp w.radius
  have hx := (g.swatch.ball hi).add hr hr a b
  rw [max_self] at hx
  exact (g.swatch.ball hi).mono
    (one_le_mul_of_one_le_of_one_le (by norm_num) hr)
    (mul_le_mul_of_nonneg_right exp_two_large (exp_pos _).le) hx

end Holds

namespace Safe

lemma pay_hold (a : s.Safe p C h) (hi : s.High t) (le : t ≤ p.t)
    {B : ℝ} (b : 0 ≤ B) (e : B ≤ C) (nr : 0 ≤ r)
    (f : s.D.E.Force (B*s.vol t / exp p.tick)
      (fun m => m • x ∈ s.low t ((exp p.tick)^B * exp r))) :
    s.Holds t (r + C*p.tick) p.pay x := by
  have v : s.Holds t (r + p.tick*B) (B*s.vol t / exp p.tick) x := by
    refine ⟨add_nonneg nr (mul_nonneg a.tick_nn b), ?_⟩
    simpa only [add_comm r, exp_add, exp_mul] using f

  apply v.mono g hi
  · rw [mul_comm C]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e a.tick_nn)
  · exact (div_le_div_of_nonneg_right
      (mul_le_mul e (s.vol_mono le) (s.vol_nonneg _) g.nn)
      (exp_pos _).le).trans a.covers

lemma read (a : s.Safe p C h) (hi : s.High t) (le : t ≤ p.t)
    {i} {d b : Pole K} (e : t + Finsupp.single i d = v)
    (off : d ⊓ b = 0) (width : Pole.width b = s.width t i)
    (hx : x ∈ s.X t) (w : s.Holds v r c y)
    (agr : x - y ∈ s.X (v - Finsupp.single i b)) :
    s.Holds t (r + C*p.tick) (c+p.pay) x := by
  subst v
  refine ⟨add_nonneg w.radius (a.loss g), w.force.bind fun m hm => ?_⟩
  have z := reclaim_read g.swatch hi (one_le_exp w.radius) a.ok off width
    (act_mem m hx) hm (by rw [← smul_sub]; exact act_mem m agr)
  have f := (a.pay_hold g hi le (zero_le_one.trans g.swatch.one_le)
    g.lowFee w.radius z).force
  simpa only [mul_smul] using f

lemma take (a : s.Safe p C h) (hi : s.High t) (le : t ≤ p.t)
    {i} {d : Pole K} (nd : 0 ≤ d) (e : t + Finsupp.single i d = v)
    (hx : x ∈ s.X t) (w : s.Holds v r c x) :
    s.Holds t (r + C*p.tick) (c+p.pay) x := by
  obtain ⟨_, off, width⟩ := Film.fresh_coin nd (hi i)
  exact a.read g hi le e off width hx w (by simp)

lemma pack (a : s.Safe p C h) {P} (ps : s.Service p.toPort g.pack P)
    (nr : 0 ≤ r) (k : s.Cheap p.f (exp r) x) :
    ∃ v, P x v ∧ s.Holds p.t (r+C*p.tick) p.pay v := by
  obtain ⟨_, pv, f⟩ := ps.plain (one_le_exp nr) a.ok k
  exact ⟨_, pv, a.pay_hold g a.high le_rfl g.positive g.lowPack nr f⟩

end Safe

end

/-! ### Packing a batch -/

variable {s : Shore K} {p : Stage K} {C : ℝ} {g : s.Rig C} {h r c : ℝ}
  {x y : s.A}

namespace Ready

lemma mono (a : s.Safe p C h) (w : Ready p g r c x) {q d} (u : r ≤ q) (e : c ≤ d) :
    Ready p g q d x := by
  refine ⟨w.loc, fun _ ps m => ?_⟩
  obtain ⟨_, pv, f⟩ := w.deliver ps m
  exact ⟨_, pv, f.mono g a.high u e⟩

lemma add (a : s.Safe p C h) (w : Ready p g r c x) {d} (u : Ready p g r d y) :
    Ready p g (r+2) (c+d) (x+y) := by
  refine ⟨add_mem w.loc u.loc, fun _ ps m => ?_⟩
  obtain ⟨_, pv, f⟩ := w.deliver ps m
  obtain ⟨_, pz, k⟩ := u.deliver ps m
  rw [smul_add]
  exact ⟨_, ps.add pv pz, f.add g a.high k⟩

lemma zero (a : s.Safe p C h) (nr : 0 ≤ r) : Ready p g r 0 0 := by
  refine ⟨zero_mem _, fun _ ps m => ?_⟩
  rw [smul_zero]
  exact ⟨_, ps.zero, Holds.of g a.high nr ((g.swatch.ball a.high).zero (one_le_exp nr))⟩

lemma sum (a : s.Safe p C h) (nr : 0 ≤ r) {ι : Type} (I : Finset ι) (x : ι → s.A)
    (w : ∀ i ∈ I, Ready p g r c (x i)) :
    Ready p g (r+2*I.card) (I.card*c) (∑ i ∈ I, x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero (g := g) a nr
  | @insert i I hi ih =>
    rw [Finset.forall_mem_insert] at w
    have k := w.1.mono a (le_add_of_nonneg_right
      (by positivity : (0:ℝ) ≤ 2*I.card)) le_rfl
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, Nat.cast_add, Nat.cast_one]
    exact (k.add a (ih w.2)).mono a (by linarith) (by linarith)

end Ready

namespace Safe

lemma batch (a : s.Safe p C h) {ι : Type} (I : Finset ι) (x : ι → s.A)
    (n : (I.card : ℝ) ≤ p.many)
    (w : ∀ i ∈ I, Single p g (x i)) :
    Batch p g (∑ i ∈ I, x i) := by
  have z := Ready.sum a (add_nonneg a.room (a.loss g)) I x w
  refine z.mono a ?_ (mul_le_mul_of_nonneg_right n a.pay)
  unfold Toll.room
  linarith only [n]

variable (g) in
lemma batch_cheap (a : s.Safe p C h) (k : s.Cheap p.f (exp p.r) x) :
    Batch p g x := by
  have hr := one_le_exp a.r
  have z : Ready p g _ _ x :=
    ⟨k.in_W g hr, fun _ ps m => a.pack g ps a.r (k.act g hr m)⟩
  exact z.mono a le_rfl (le_mul_of_one_le_left a.pay a.many)

variable (g) in
lemma bit (a : s.Safe p C h) (k : s.Cheap 0 (exp p.room) y) {A B}
    (he : p.F = A+B) (ticket : Coupon A B p.f)
    (left : x ∈ s.Z p.f 0 A) (right : x - y ∈ s.Z p.f 0 B) :
    Single p g x := by
  have hr := one_le_exp a.room
  refine ⟨Z_le g.lit ticket.left left, fun _ ps m => ?_⟩
  obtain ⟨_, pv, f⟩ := ps.bit hr a.ok (k.act g hr m) he ticket (act_mem m left)
    (by rw [← smul_sub]; exact act_mem m right)
  exact ⟨_, pv, a.pay_hold g a.high le_rfl g.positive g.lowPack a.room f⟩

variable (g) in
include g in
lemma carry (a : s.Safe p C h) (k : s.Cheap p.f (exp p.r) x)
    (ag : x-y ∈ s.J p.f h p.F) : s.Carry p h y := by
  refine (Point.Force.zero ?_).mono a.c
  exact fun m => ⟨_, k.act g (one_le_exp a.r) m, by rw [← smul_sub]; exact act_mem m ag⟩

/-- With carry and batch for this step, we can pack their sum
to the current joint accuracy. Carry only promises an approximate
cheap version *after* some expenditure. So spend that, and then
use the packing service. -/
lemma lunch (a : s.Safe p C h) (b : Batch p g x) (k : s.Carry p h (y-x))
    {P} (ps : s.Service p.toPort g.pack P) :
    s.D.E.Force p.c (fun m => ∃ z v,
      z - m • y ∈ s.J p.f h p.F ∧ P z v ∧
      s.Holds p.t (p.r+C*p.tick+2) (p.pay+p.many*p.pay) v) := by
  apply Point.Force.imp k
  rintro m ⟨u, cheap, e⟩
  obtain ⟨_, pu, f⟩ := a.pack g ps a.r cheap
  obtain ⟨_, px, f'⟩ := b.deliver ps m
  refine ⟨_, _, ?_, ps.add pu px, f.add g a.high f'⟩
  rwa [smul_sub, show u - (m • y - m • x) = u + m • x - m • y by abel] at e

end Safe

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore
