module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Live.Echo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.BoothWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Live return analysis: a single transaction

First part: frequency descriptor algebra and tree analysis.
Second part: seat geometry, mode reading, density echo, and
assembling the approximation at departure (`song_return`).

Uses `Live.Echo`. Later, `Live.Matinee` applies this using
the actual solution quote, while `Live.Letterpress` handles
the other side of the control, launch synthesis and the price ladder.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Live

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped XPay

open ZoomCalc
open scoped Matrix

/-! ## Full-chord model at one transaction

The descriptor `Reed.cl` of a nonempty subset is the (unique) clause
on this ray for the sum of all plus signs. The proper descriptors are
new; no assertion about actual occupation is needed here.

Calculate for a family of readings on this transaction, each with:

* TT polarization lanes for the singleton legs
* adjusted cosmological parameter, echo jets
* virtual or near-pole solution estimates, uniform across readings.

`Concert.full` produces the stress approximation, at tight precision.
`approximate` evaluates it on the old screen and at coarser precision
relative to pure first-polarization inputs, using the soft column.
The factor is the product of leg coefficients and the stage action.
This is the opposite-pair stress mechanism of the high-frequency
emission step (Geons F1; ADS `demit`).

Thus `cl` is important both for extracting the mode in the echo and
for matching the solutions with the three regimes Direct (singletons),
Off (middle), Almost (coatoms).

Names like `rent_q` denote price/boundedness estimates in the model.
-/

section

open T.Glide E.Place Finset
open Fan.Stage (Letter)
variable [Zoom] [Request] [Design] [Forecast]

/-- Work with one transaction at a time. -/
structure Reed (p : SetUp) where
  ok : p.OK
  t : p.S.Tx

namespace Reed

omit [Zoom] [Forecast] in
section

theorem many : 3 ≤ Fintype.card Leg := by rw [Fintype.card_fin, arity]; eprice []

theorem all : (univ : Finset Leg).Nonempty := ⟨mark, mem_univ _⟩

theorem less (i : Leg) : ({i} : Finset Leg) ≠ univ := by
  intro e
  have := congrArg card e
  rw [card_singleton, card_univ] at this
  exact (by decide : ¬ 3 ≤ (1:ℕ)) (this.symm ▸ many)

abbrev coat (i : Leg) := ({i} : Finset Leg)ᶜ

theorem sizable (i : Leg) : 2 ≤ (coat i).card := by
  rw [card_compl, card_singleton]
  have := many; omega

theorem pos (i : Leg) : (coat i).Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) (sizable i))

theorem short (i : Leg) : coat i ≠ univ := by simp [coat]

variable {I J : Finset Leg}

def Plus (I : Finset Leg) : Charge := fun i => if i ∈ I then 1 else 0

def Sign (I : Finset Leg) (n : Charge) : Prop := ∀ i, |n i| = Plus I i

theorem plus (I) : Sign I (Plus I) := by intro i; simp [Plus]; split <;> simp

theorem Sign.small {n} (h : Sign I n) : Small n 1 := by
  intro i
  have := h i
  rw [Plus, ← Int.natCast_natAbs] at this
  split at this <;> omega

theorem Sign.zero {n} (h : Sign I n) {i} (hi : i ∉ I) : n i = 0 :=
  abs_eq_zero.mp <| (h i).trans (ite_eq_right hi)

theorem Sign.add {m n} (h : Sign I m) (g : Sign J n) (d : Disjoint I J) : Sign (I ∪ J) (m+n) := by
  intro i
  rw [Pi.add_apply]
  by_cases hi : i ∈ I
  · rw [g.zero (disjoint_left.mp d hi), add_zero, h]
    simp [Plus, hi]
  rw [h.zero hi, zero_add, g]
  simp [Plus, hi]

theorem active (h : I.Nonempty) (g : I ≠ univ) : trim (Plus I) ≠ 0 := by
  intro e
  obtain ⟨j, hj⟩ := not_forall.mp (mt eq_univ_of_forall g)
  have z := trim_inj ((plus I).zero hj : Plus I j = (0 : Charge) j) (e.trans trim_zero.symm)
  obtain ⟨i, hi⟩ := h
  simpa [Plus, hi] using congrFun z i

def Middle (I : Finset Leg) : Prop := 2 ≤ I.card ∧ I.card + 2 ≤ Fintype.card Leg

theorem Middle.short (h : Middle I) : I ≠ univ := by
  rintro rfl
  simpa using h.2

theorem Middle.pos (h : Middle I) : I.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) h.1)

private theorem out (h : 2 ≤ I.card) (i : Leg) : ∃ j ∈ I, j ≠ i := by
  by_contra! g
  have sub : I ⊆ {i} := fun _ hj => mem_singleton.mpr (g _ hj)
  simpa using h.trans (card_le_card sub)

theorem Middle.separated (h : Middle I) (i) (n : ℤ) : trim (Plus I) ≠ n • note i := by
  intro e
  obtain ⟨j, hj, ne⟩ := out (I := Iᶜ) (by rw [card_compl]; have := h.2; omega) i
  have z := trim_inj (i := j) (by simp [Plus, mem_compl.mp hj, ne])
    (e.trans (trim_single _ _).symm)
  obtain ⟨k, hk, g⟩ := out h.1 i
  simpa [Plus, hk, g] using congrFun z k

end

variable {p : SetUp} (s : Reed p) {I J : Finset Leg}

abbrev r := p.S.onRay s.t

def pitch (I : Finset Leg) : K := ∑ i ∈ I, p.S.pitch s.t i

def theme (I : Finset Leg) : Phase := ∑ i ∈ I, p.S.wave s.t i

theorem bill (I) : p.S.bill s.t (Plus I) = s.pitch I := by simp [Stage.bill, Plus, pitch]

theorem song (I) : p.S.song s.t (Plus I) = s.theme I := by simp [Stage.song, Plus, theme]

def Recipient (c : p.S.Clause) : Prop := p.S.atTx c = none ∧ p.S.part c = p.S.pay s.t

theorem exists_paid : ∃ c, s.Recipient c :=
  s.ok.book.roster.old_cover _ (s.ok.book.pos _).ne'
    ((s.ok.book.len _).trans (by exact_mod_cast (show 2 * shoot p.t.y ≤ long p.t.y by eprice [])))

structure ClauseSpec (I : Finset Leg) (c : p.S.Clause) : Prop where
  ax : p.S.ax c = s.pitch I
  ray : p.S.ray c = s.r
  phase : p.S.phase c = s.theme I
  old : I = univ → s.Recipient c
  new : I ≠ univ → p.S.atTx c = some s.t ∧ p.S.key c = trim (Plus I)

theorem exists_cl (I) : ∃ c, I.Nonempty → s.ClauseSpec I c := by
  obtain ⟨o, a, b⟩ := s.exists_paid
  by_cases g : I = univ
  · subst I
    obtain ⟨u, v⟩ := s.ok.book.roster.old a
    exact ⟨o, fun _ => ⟨by rw [pitch, u, b, s.ok.book.pay_ax],
      by rw [Stage.ray, b]; rfl, by rw [theme, v, b, s.ok.book.pay], fun _ => ⟨a, b⟩, by simp⟩⟩
  by_cases h : I.Nonempty
  · obtain ⟨c, t, k, x, y, -⟩ := s.ok.book.find s.t _ (plus I).small (active h g)
    exact ⟨c, fun _ => ⟨x.trans (s.bill I), (s.ok.book.roster.new t).1,
      y.trans (s.song I), by simp [g], fun _ => ⟨t, k⟩⟩⟩
  exact ⟨o, by simp [h]⟩

/-- Descriptor at each nonempty subset. -/
def cl (I) := (s.exists_cl I).choose

theorem which (h : I.Nonempty) : s.ClauseSpec I (s.cl I) := (s.exists_cl I).choose_spec h

theorem paid : s.Recipient (s.cl univ) := (s.which all).old rfl

theorem paid_pos : 0 < p.S.ax (s.cl univ) := by
  rw [(s.ok.book.roster.old s.paid.1).1, s.paid.2]
  exact s.ok.book.pos _

theorem mixed (h : Middle I) : p.S.Mixed (s.cl I) := by
  obtain ⟨tx, k⟩ := (s.which h.pos).new h.short
  exact ⟨by simp [tx], fun _ i n e => h.separated i n (k.symm.trans e.2)⟩

theorem pure (i) : p.S.Pure (s.cl {i}) s.t i 1 := by
  have h := s.which (singleton_nonempty i)
  obtain ⟨tx, k⟩ := h.new (less i)
  exact ⟨⟨tx, by
    rw [k, ← trim_single]
    congr 1
    ext j; simp [Plus, Pi.single_apply]⟩, by rw [h.ax]; simp [pitch]⟩

omit [Zoom] [Forecast] in
theorem plus_coat (i) : trim (Plus (coat i)) = (-1:ℤ) • note i := by
  rw [← trim_single]
  ext j
  simp [trim, Plus, coat, Pi.single_apply]
  split_ifs <;> norm_num

omit [Zoom] [Forecast] in
theorem restore {A : Type*} [AddCommMonoid A] (f : Leg → A) (i) :
    ∑ j ∈ coat i, f j + f i = ∑ j, f j := by
  simpa [add_comm] using sum_add_sum_compl ({i} : Finset Leg) f

theorem along (i) : p.S.Along (s.cl (coat i)) s.t i (-1) := by
  rw [Stage.Along, ← plus_coat]
  exact (s.which (pos i)).new (short i)

theorem not_pure (i) : ¬ p.S.Pure (s.cl (coat i)) s.t i (-1) := by
  rintro ⟨-, w⟩
  apply (s.ok.book.pos s.t).ne'
  rw [← s.ok.book.pay_ax, ← restore _ i, ← pitch, ← (s.which (pos i)).ax, w]; simp

theorem phase_coat (i) : p.S.phase (s.cl (coat i)) + p.S.wave s.t i = p.S.phase (s.cl univ) := by
  rw [(s.which (pos i)).phase, (s.which all).phase, theme, restore]
  rfl

/-! ### Filtering score -/

def wage (k : p.Step) (I : Finset Leg) : ℝ := ∑ i ∈ I, p.award k i
def coin (q : ℝ) : KC := mon q
abbrev clip (k : p.Step) (I) := coin (-wage k I)

def chant (u : K) (I : Finset Leg) (z : KV 4) : KC := KC.wave ((s.theme I).base z + (s.theme I).k * u)

def score (k : p.Step) (u : K) (z : KV 4) (busy : Prop) : Score Leg where
  pitch := s.pitch
  fee I := clip k I * (s.chant u I z)⁻¹
  allow I j := (I.Nonempty → busy) ∧ ∃ n, Sign I n ∧ j = p.S.bill s.t n

theorem sound (k u z busy) : (s.score k u z busy).Sound where
  pitch := by simp [score, pitch]
  fee := by
    have e : (0 : Phase).k = 0 := rfl
    simp [score, chant, clip, coin, wage, theme, e]
  allow := ⟨by simp, _, plus ∅, by simp [s.bill, pitch]⟩
  int I := by
    change CartInt (s.pitch I)
    rcases I.eq_empty_or_nonempty with rfl | h
    · simp [pitch]
    rw [← (s.which h).ax]
    exact cartInt_k.mpr (s.ok.ready.sound.carrier _).index
  pitch_add d := sum_union d
  fee_mul d := by
    have e (a b : Phase) : (a+b).k = a.k + b.k := rfl
    simp only [score, chant, theme, clip, wage, sum_union d, coin, neg_add_rev, mon_add, KC.ofK_mul,
      Phase.base_add, e, add_mul, KC.wave_add, mul_inv_rev]
    ac_rfl
  add := by
    rintro I J _ _ d ⟨a, m, h, rfl⟩ ⟨b, n, g, rfl⟩
    exact ⟨fun ne => (union_nonempty.mp ne).elim a b, _, h.add g d, (Stage.bill_add ..).symm⟩
  unique := by
    rintro I J _ _ d ⟨-, m, h, rfl⟩ ⟨-, n, g, rfl⟩ e
    have eq := s.ok.book.bill_inj s.t (h.add g d).small (plus (I ∪ J)).small
      ((Stage.bill_add ..).trans (e.trans (s.bill _).symm))
    have l : m = Plus I := by
      ext i
      by_cases b : i ∈ I
      · simpa [g.zero (disjoint_left.mp d b), Plus, b] using congrFun eq i
      rw [h.zero b, (plus I).zero b]
    rw [l, s.bill]
    rfl

theorem resolve {c k u z busy} (ray : p.S.ray c = s.r) (old : p.S.atTx c = none)
    (pos : 0 < p.S.ax c)
    (h : (s.score k u z busy).allow univ (p.S.ax c)) :
    busy ∧ c = s.cl univ := by
  obtain ⟨b, n, sgn, e⟩ := h
  obtain ⟨a, here, key, ax, -⟩ := s.ok.book.list s.t n sgn.small
  have o : (Letter.ink c).In s.r none := ⟨ray, by simp [old]⟩
  have same := s.ok.book.unique here o (ax.trans e.symm)
  have g : trim n = 0 := by
    rw [← key, same]
    exact (s.ok.book.roster.bare c).mp old
  rw [s.ok.book.bill_trim s.t n, g, Stage.bill_zero, zero_add] at e
  refine ⟨b all, s.ok.book.roster.unique (ray.trans (s.which all).ray.symm) ?_⟩
  have m : (0:K) < n mark := (mul_pos_iff_of_pos_right (s.ok.book.pos _)).mp (e ▸ pos)
  have z : n mark = 1 := by
    rw [← abs_of_pos (show 0 < n mark by exact_mod_cast m), sgn]; simp [Plus]
  rw [e, z, Int.cast_one, one_mul, (s.which all).ax, pitch, s.ok.book.pay_ax]

open Pane (cm cv)
open SW SW.Rosen

/-! ### Momentum model -/

def G : Tree.M KC := cm Stage.flat
def P (i : Leg) : Tree.V KC := cv (p.S.mom s.t i)
def H (i : Leg) (j : Fin 2) : Tree.M KC := cm (Gen.pol 1 1 (p.S.trans s.t i) j)
def screen (j : Fin 2) : Tree.M KC := cm (Stage.screen p.C s.r j)
abbrev Q (I) := Tree.mom s.P I

omit [Request] [Design] [Forecast] in
section

private theorem cv_vec (a : K) (b : KV 2) (c : K) :
    cv (vec a b c) = vec (a : KC) (fun i => (b i : KC)) (c : KC) := by
  funext i; fin_cases i <;> rfl

theorem plane : G = metric 1 := by
  have e (i) : (fun j => (↑((1 : Mat2 K) i j) : KC)) = (1 : Mat2 KC) i := by
    funext j; simp [Matrix.one_apply, apply_ite KC.ofK]
  ext i j : 1
  suffices cv (metric 1 i) = metric 1 i from congrFun this j
  fin_cases i
  · change cv (vec 0 0 (-1)) = vec 0 0 (-1)
    simp [cv_vec]; rfl
  · change cv (vec 0 ((1 : Mat2 K) 0) 0) = _
    rw [cv_vec, e, KC.ofK_zero]; rfl
  · change cv (vec 0 ((1 : Mat2 K) 1) 0) = _
    rw [cv_vec, e, KC.ofK_zero]; rfl
  · change cv (vec (-1) 0 0) = vec (-1) 0 0
    simp [cv_vec]; rfl

theorem rent_g : Price 0 G := by
  rw [plane, metric]
  unfold vec
  zprice []

section
variable [SW.Theory]

private theorem dual : G.IsSymm ∧ G * G = 1 := by
  rw [plane]
  have h := Theory.setup_rosen Matrix.isSymm_one (one_mul 1) (one_mul (1:KC)) 0
  exact ⟨h.g_symm, h.inv⟩

theorem inv_g : G⁻¹ = G := Matrix.inv_eq_right_inv dual.2

theorem rent_det : Low 0 G.det := by
  have h : G.det ^ 2 = 1 := by rw [pow_two, ← Matrix.det_mul, dual.2, Matrix.det_one]
  zprice [h]

theorem good_g : EE.IsMetric G := ⟨dual.1, isUnit_iff_ne_zero.mpr rent_det.ne_zero⟩
end

theorem cv_mom (a : KV 2) (x : K) :
    cv (mom 1 a x) = mom 1 (fun i => (a i : KC)) x := by
  have h : (↑(EE.half : K) : KC) = EE.half := EE.map_half (algebraMap K KC)
  funext i
  fin_cases i <;> simp [mom, omega, cv, vec, dotProduct, h]

omit [Zoom] in
private theorem co_eq {R : Type} [CommRing R] (a : Vec2 R) (i) :
    co 1 1 a i = vec 0 ((1 : Mat2 R) i) (a i) := by
  simp [co, dotProduct, Matrix.one_apply]

private theorem cv_co (a : KV 2) (i j) :
    (↑(co 1 1 a i j) : KC) = co 1 1 (fun i => (a i : KC)) i j := by
  fin_cases j <;> simp [co_eq, vec, Matrix.one_apply, apply_ite KC.ofK]

theorem cm_pol (a : KV 2) (j) :
    cm (Gen.pol 1 1 a j) = Gen.pol 1 1 (fun i => (a i : KC)) j := by
  ext l m : 1
  simp only [cm, Gen.pol, pols, Matrix.of_apply]
  split <;> simp [EE.sym, Matrix.vecMulVec_apply, cv_co]

private theorem rent_tensor {a b : Tree.V KC}
    (h : Price 0 a) (g : Price 0 b) : Price 0 (Matrix.vecMulVec a b) := by
  intro i j; rw [Matrix.vecMulVec_apply]; zprice [h, g]

private theorem rent_pol {a : KV 2} (ha : Price 0 a) (j) :
    Price 0 (cm (Gen.pol 1 1 a j)) := by
  have h (i) : Price 0 (co 1 1 (fun i => (a i : KC)) i) := by
    rw [co_eq, vec]; zprice [ha]
  rw [cm_pol, Gen.pol, pols]
  split
  · exact (rent_tensor (h 0) (h 0)).sub (rent_tensor (h 1) (h 1))
  · exact (rent_tensor (h 0) (h 1)).add (rent_tensor (h 1) (h 0))

end

private theorem rent_old : Price 0 (p.C.vz s.r) :=
  (s.ok.ready.cast.vz _).mono (by xpay p.t.y.pos [])

private theorem rent_trans (i) : Price 0 (p.S.trans s.t i) := by
  have h : Price 0 (p.S.yaw s.r) := (s.ok.ready.sound.yaw _).price.mono (by xpay p.t.y.pos [])
  have g := h.add s.rent_old
  rw [Stage.yaw, sub_add_cancel] at g
  rw [Stage.trans]
  have k : Price 0 (p.S.vx s.t i) := s.ok.ready.ruling.travel ..
  zprice [g, k]

theorem rent_screen (j) : Price 0 (s.screen j) := by
  rw [screen, Stage.screen]
  apply rent_pol
  have h : Price 0 (p.C.vx s.r) := s.ok.ready.cast.vx _
  zprice [h, s.rent_old]

theorem rent_h (i j) : Price 0 (s.H i j) := rent_pol (s.rent_trans i) _

def eyes (i : Leg) : Fin 2 → KC := fun j => p.S.trans s.t i j

theorem shape (i) : s.P i = mom 1 (s.eyes i) (p.S.weight i) := cv_mom ..

include s in
theorem weight (i) : ExactPrice 0 (↑(p.S.weight i) : KC) := (s.ok.ready.stage.bank.weight i).ofK

theorem rent_p (i) : Price 0 (s.P i) := by
  have h : Price 0 (s.eyes i) := fun j => (s.rent_trans i j).ofK
  rw [shape, mom, vec, omega]
  zprice [h, s.weight i, Logic.price_half]

theorem rent_q (I) : Price 0 (s.Q I) := Price.sum fun i _ => s.rent_p i

/-- Gauge used in virtual channels (value on singletons doesn't matter). -/
def V (I : Finset Leg) := Rosen.gauge (s.Q I 0)⁻¹

theorem ray (i) : s.V {i} = Rosen.gauge (↑(p.S.weight i) : KC)⁻¹ := by
  simp [V, Q, Tree.mom, shape, mom, vec]

section
variable [SW.Theory]

theorem set (i) : Setup G G (s.P i) (s.V {i}) := by
  rw [plane, ray, shape]
  exact Theory.setup_rosen Matrix.isSymm_one (one_mul _) (inv_mul_cancel₀ (s.weight i).low.ne_zero) _

theorem null (i) : SW.sq G (s.P i) = 0 := by
  rw [plane, shape]
  exact Theory.sq_rosen ..

theorem frame (i) : SW.Frame G (s.P i) (s.V {i}) (s.H i) := by
  rw [show s.H i = Gen.pol 1 1 (s.eyes i) from funext (fun j => cm_pol ..)]
  apply Theory.frame_pols (s.set i) (s.null i)
  rw [plane, ray, shape]
  exact Theory.coframe_rosen Matrix.isSymm_one (one_mul _) (by simp)
    (inv_mul_cancel₀ (s.weight i).low.ne_zero) _

end

theorem map : Tree.Map (algebraMap K KC) univ Stage.flat G (p.S.mom s.t) s.P :=
  ⟨rfl, fun _ _ => rfl⟩

theorem cv_q (I) : cv (Tree.mom (p.S.mom s.t) I) = s.Q I := s.map.mom (subset_univ I)

theorem conserve : s.Q univ = 0 := by
  have e : Tree.mom (p.S.mom s.t) univ = 0 := s.ok.ready.stage.gaps.pay _
  rw [← cv_q, e]; funext i; exact KC.ofK_zero

theorem opposite (i) : s.Q (coat i) = -s.P i :=
  eq_neg_of_add_eq_zero_left ((restore s.P i).trans s.conserve)

theorem chord_plus (I) : p.S.chord s.t (Plus I) = Tree.mom (p.S.mom s.t) I := by
  simp [Stage.chord, Plus, Tree.mom]

theorem chord (h : I.Nonempty) (g : I ≠ univ) :
    cv (p.S.chord s.t (p.S.key (s.cl I))) = s.Q I := by
  rw [((s.which h).new g).2, ← cv_q, ← chord_plus]
  have e : ∑ i, p.S.mom s.t i = 0 := s.ok.ready.stage.gaps.pay _
  simp only [Stage.chord, trim, sub_smul, sum_sub_distrib, ← smul_sum, e, smul_zero, sub_zero]

private theorem test (I) : Small (Plus I) (2 * tests p.t.y) :=
  (plus I).small.mono (by eprice [])

omit [Request] [Design] [Forecast] in
theorem sq (x) : (↑(Tree.sq Stage.flat x) : KC) = Tree.sq G (cv x) :=
  Tree.map_sq (algebraMap K KC) ..

theorem gap (h : Middle I) : Low 0 (Tree.sq G (s.Q I)) := by
  rw [← cv_q, ← chord_plus, ← sq]
  exact (s.ok.ready.stage.gaps.transverse _ _ (test I) h.separated).low.ofK

theorem rent_v (h : Middle I) : Price 0 (s.V I) := by
  have e : (↑(p.S.lineEnergy (Plus I)) : KC) = s.Q I 0 := by
    simp [Q, Tree.mom, Stage.lineEnergy, Plus, shape, mom, vec, KC.ofK_sum]
  have l : Low 0 (s.Q I 0) :=
    e ▸ (s.ok.ready.stage.gaps.energy _ (test I) (active h.pos h.short)).low.ofK
  rw [V, Rosen.gauge, vec]
  zprice [l]

/-! ### The three answers -/

def direct (i : Leg) : SW.Lane KC → Tree.M KC := writeTT (s.H i)

def off (I : Finset Leg) (f : Tree.M KC) : Tree.M KC :=
  -virtual G (s.Q I) (s.V I) (Tree.sq G (s.Q I))⁻¹ f

def reply (i : Leg) (f : Tree.M KC) : SW.Lane KC :=
  fun j => EE.pair (s.H i j) f / (4 * (p.S.delta s.t i : KC))

def almost (i : Leg) (f : Tree.M KC) : Tree.M KC := s.direct i (s.reply i f)

omit [Request] [Design] [Forecast] in
theorem rent_pair {p q} {a b : Tree.M KC} (ha : Price p a) (hb : Price q b) :
    Price (p+q) (EE.pair a b) := Price.sum fun i _ => Price.sum fun j _ => (ha i j).mul (hb i j)

theorem delta (i) : ExactPrice 0 (↑(p.S.delta s.t i) : KC) := (s.ok.ready.stage.gaps.delta ..).ofK

theorem direct_smul (i) (c : KC) (v) : s.direct i (c • v) = c • s.direct i v :=
  (lin_writeTT _).map_smul ..

theorem off_smul (I) (c : KC) (f) : s.off I (c • f) = c • s.off I f := by
  rw [off, off, (lin_virtual ..).map_smul, smul_neg]

theorem almost_smul (i) (c : KC) (f) : s.almost i (c • f) = c • s.almost i f := by
  rw [almost, almost, ← direct_smul]
  apply congrArg
  funext j
  simp [reply, EE.pair_smul, mul_div_assoc]

variable {z : ℝ}

theorem rent_direct (i) {v} (h : Price z v) : Price z (s.direct i v) := by
  rw [direct, writeTT]
  exact Price.sum fun j _ => by simpa only [add_zero] using (h j).smul (s.rent_h i j)

theorem rent_almost (i) {f} (h : Price z f) : Price z (s.almost i f) := by
  refine s.rent_direct i (fun j => ?_)
  rw [reply]
  zprice [rent_pair (s.rent_h i j) h, s.delta i]

omit [Request] [Design] [Forecast] in
private theorem rent_symm {f : Tree.M KC} (h : Price z f) : Price z (SW.symm f) := by
  rw [SW.symm]
  zprice [h, Logic.price_half]

theorem rent_off (m : Middle I) {f} (h : Price z f) : Price z (s.off I f) := by
  have w : Price 0 (SW.proj (s.Q I) (s.V I)) := Price.one.sub (rent_tensor (s.rent_v m) (s.rent_q I))
  have l : Price z (SW.test (s.Q I) (s.V I) f) := by
    rw [SW.test]
    zprice [rent_symm h, w]
  have k : Price z (Tree.revLower G (SW.test (s.Q I) (s.V I) f)) := by
    rw [Tree.revLower]
    zprice [l, rent_g, rent_pair rent_g l, Logic.price_half]

  change Price z (-((Tree.sq G (s.Q I))⁻¹ •
    cut (s.Q I) (s.V I) (Tree.revLower G (SW.test (s.Q I) (s.V I) f))))
  rw [cut]
  zprice [w, rent_symm k, s.gap m]

theorem direct_beat (i) {v v'} (h : Beat z v v') : Beat z (s.direct i v) (s.direct i v') :=
  ⟨s.rent_direct i h.left, s.rent_direct i h.right, by
    rw [direct, ← (lin_writeTT ..).map_sub]
    exact s.rent_direct i h.3⟩

theorem almost_beat (i) {f f'} (h : Beat z f f') : Beat z (s.almost i f) (s.almost i f') := by
  have e : s.almost i (f-f') = s.almost i f - s.almost i f' := by
    unfold almost direct
    rw [← (lin_writeTT ..).map_sub]
    apply congrArg; funext j; simp [reply, EE.pair_sub, sub_div]
  exact ⟨s.rent_almost i h.left, s.rent_almost i h.right, e ▸ s.rent_almost i h.3⟩

theorem off_beat (m : Middle I) {f f'} (h : Beat z f f') : Beat z (s.off I f) (s.off I f') := by
  have e : s.off I (f-f') = s.off I f - s.off I f' := by
    rw [off, off, off, (lin_virtual G _ _ _).map_sub]
    abel
  exact ⟨s.rent_off m h.left, s.rent_off m h.right, e ▸ s.rent_off m h.3⟩

/-! ### Tree model -/

variable (v : Leg → SW.Lane KC)

/-- Direct fields. -/
def h (i) := s.direct i (v i)
/-- Unrestricted solution (only used through middle degrees). -/
def y := Tree.build G s.P (s.h v) Set.univ s.V
/-- Source. -/
def j := Tree.tip G s.P (s.h v) s.V
/-- Near-pole residues. -/
def back (i) := s.almost i (s.j v (coat i))

def amp : KC := Tree.amp G s.P (s.h v) univ

def stress : Tree.M KC :=
  ∑ i, (-EE.pair (EE.raise G⁻¹ (s.h v i)) (s.back v i)) •
    Matrix.vecMulVec (G⁻¹ *ᵥ s.P i) (G⁻¹ *ᵥ s.P i)

theorem head : s.y v ∅ = G := Tree.build_empty ..

theorem single (i) : s.y v {i} = s.h v i := Tree.build_singleton ..

variable [SW.Theory]

theorem tt (i) : TT G (s.P i) (s.V {i}) (s.h v i) := (s.frame i).tt_writeTT _

theorem polar (i) : Tree.Polar G (s.P i) (s.h v i) := by
  have w := s.tt v i
  exact ⟨by rw [Tree.sq, Tree.dot, inv_g]; exact s.null i, w.1.1,
    by rw [inv_g]; exact w.2.1, by rw [inv_g]; exact w.2.2⟩

theorem back_polar (i) : Tree.Polar G (-s.P i) (s.back v i) := by
  have w : Tree.Polar G (s.P i) (s.back v i) := s.polar (fun _ => s.reply i _) _
  exact ⟨by simpa [Tree.sq, Tree.dot, Matrix.mulVec_neg] using w.null, w.symm,
    by rw [Matrix.mulVec_neg, Matrix.mulVec_neg, w.transverse, neg_zero], w.trace⟩

theorem shell : Tree.Shell G s.P (s.h v) univ where
  metric := good_g
  symm i _ := (s.tt v i).1.1
  symbol i _ := by
    have w := s.tt v i
    rw [inv_g]
    exact (Theory.symbol_eq_zero (s.set i) (s.null i) w.slice).mpr w
  conserve := s.conserve
  hard _ _ l m := (s.gap ⟨m, by simpa using l.2⟩).ne_zero

omit [Request] [Design] [Forecast] in
private theorem prop (k v : Tree.V KC) (f : Tree.M KC)
    (hf : f.IsSymm) (nf : k ᵥ* f = 0) :
    Tree.propagator G k v f = -virtual G k v (Tree.sq G k)⁻¹ f := by
  have e : f *ᵥ k = 0 := by rw [← hf.eq, Matrix.mulVec_transpose, nf]
  have t : SW.test k v f = f := by
    have g := Theory.test_decomp k v f hf
    rw [SW.sq, e, dotProduct_zero, mul_zero, zero_smul, sub_self,
      show EE.sym v 0 = 0 by ext <;> simp [EE.sym], add_zero] at g
    exact g
  have sy : (Tree.revLower G f).IsSymm := by
    have sym : (G * f * G).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, good_g.isSymm.eq, hf.eq, mul_assoc]
    exact sym.sub (good_g.isSymm.smul _)
  change (-(Tree.sq G k)⁻¹) • _ =
    -((Tree.sq G k)⁻¹ • cut k v (Tree.revLower G (SW.test k v f)))
  rw [neg_smul, cut, t, SW.symm, sy.eq, smul_add, ← add_smul, EE.half_add_half, one_smul]
  rfl

variable [Tree.Theory]

theorem solve (m : Middle I) : s.y v I = s.off I (s.j v I) := by
  have g := Model.tip_facts (v := s.V) (s.shell v) (lt_of_le_of_ne (subset_univ _) m.short) m.1
  exact (Model.step _ _ _ _ m.1).trans (prop _ _ _ g.1 g.2)

theorem missing (i) : EE.pair (s.h v i) (s.j v (coat i)) = s.amp v := by
  rw [show coat i = univ.erase i by ext; simp [coat]]
  exact ((s.shell v).shellFacts (card_univ.trans_ge many)).tip (mem_univ i) s.V

omit [Request] [Design] [Forecast] [SW.Theory] [Tree.Theory] in
private theorem dual_shift {a b d : KC} (h : EE.half * a = b / (4 * d)) (c : KC) :
    c * a = c * b / (2 * d) := by
  have e : a = 2 * (b / (4 * d)) := by rw [← h, two_mul, ← add_mul, EE.half_add_half, one_mul]
  rw [e]
  ring

theorem residue (i) : EE.pair (EE.raise G⁻¹ (s.h v i)) (s.back v i) =
    s.amp v / (2 * (p.S.delta s.t i : KC)) := by
  rw [← s.missing v i, inv_g, ← EE.pair_raise good_g.isSymm, h, direct, writeTT,
    EE.sum_pair, EE.sum_pair, sum_div]
  apply sum_congr rfl
  intro j _
  rw [EE.smul_pair, EE.smul_pair, EE.pair_raise good_g.isSymm]
  have e := (s.frame i).read_write (s.reply i (s.j v (coat i)))
  exact dual_shift (congrFun e j) _

omit [Request] [Design] [Forecast] [SW.Theory] [Tree.Theory] in
theorem cm_inv (g) : cm g⁻¹ = (cm g)⁻¹ := by
  let φ := algebraMap K KC
  change φ.mapMatrix g⁻¹ = (φ.mapMatrix g)⁻¹
  rw [Matrix.inv_def, Matrix.inv_def, ← φ.map_adjugate, ← φ.map_det,
    Series.mapMatrix_smul]
  simp

omit [Request] [Design] [Forecast] [SW.Theory] [Tree.Theory] in
private theorem contract (g : Tree.M K) (b : Tree.M K) (q : Tree.V K) :
    let u := g⁻¹ *ᵥ q
    let w := (cm g)⁻¹ *ᵥ cv q
    EE.pair (cm b) (Matrix.vecMulVec w w) = (↑(u ⬝ᵥ (b *ᵥ u)) : KC) := by
  intro u w
  have e : w = cv u := by
    dsimp [u, w]
    rw [← cm_inv]
    funext
    simp [Matrix.mulVec, dotProduct, cv, cm, KC.ofK_sum]
  rw [e]
  simp [EE.pair, dotProduct, Matrix.vecMulVec_apply, Matrix.mulVec, cm, cv, KC.ofK_sum,
    mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

def row (l : Fin 2) : KC := p.S.payRow s.r l
def column (l : Fin 2) : KC := p.S.column s.t l

/-- Action times soft column (with the stress sign). -/
theorem soft (l) : EE.pair (s.screen l) (s.stress v) / s.row l = -s.amp v * s.column l := by
  rw [column, Stage.column, KC.ofK_div, ← mul_div_assoc]
  apply congrArg (· / s.row l)
  rw [stress, EE.pair_sum, Tree.softFactor, KC.ofK_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [EE.pair_smul, s.residue, screen, P, G, contract]
  simp only [KC.ofK_div, KC.ofK_mul, KC.ofK_ofNat]
  change -(_ / _) * _ = _ * (_ / (2 * (↑(p.S.delta s.t i) : KC)))
  rw [← neg_div, div_mul_eq_mul_div, mul_div_assoc]

/-- Plus polarization lane. -/
def lane (a : KC) : SW.Lane KC := ![a, 0]

def act : KC := p.S.action s.t

omit [SW.Theory] in
theorem amp_lane (a : Leg → KC) :
    s.amp (lane ∘ a) = (∏ i, a i) * s.act := by
  have e : s.h (lane ∘ a) = fun i => a i • s.H i 0 := by
    funext i; simp [h, direct, writeTT, lane, Fin.sum_univ_two]
  have k : s.act = Tree.amp G s.P (fun i => s.H i 0) univ :=
    s.map.amp (h := Gen.basis 1 1 (p.S.trans s.t) 0) (fun _ _ => rfl)
  rw [amp, e, Model.amp_rescale, k]

theorem amp_beat {v'} (h : ∀ i, Beat z (v i) (v' i)) :
    Beat z (s.amp v) (s.amp v') :=
  Model.amp_beat rent_g rent_det (fun i _ => s.rent_p i)
    (fun _ l m => s.gap ⟨m, by simpa using l.2⟩)
    (fun i _ => s.direct_beat i (h i))

omit [SW.Theory] [Tree.Theory] in
section

theorem rent_column (l) : Price 0 (s.column l) := (s.ok.ready.stage.rank.column ..).ofK

theorem lowRow (h : p.OK) (r l) : Low (2*tilt p.t.y) (p.S.payRow r l) := by
  have g : ExactPrice (tilt p.t.y) (p.S.yaw r) := h.ready.sound.yaw _
  have t : 0 < tilt p.t.y := by xpay p.t.y.pos []
  rw [Stage.payRow]; split <;> zprice [g, t]

theorem low_row (l) : Low (2*tilt p.t.y) (s.row l) := (lowRow s.ok s.r l).ofK

end

/-- Final stress estimate. The tight echo accuracy before paying rows;
coarser accuracy on direct lanes suffices afterwards. -/
theorem approximate (l) {e} (ez : e ≤ z - 2*tilt p.t.y)
    {a : Leg → KC} (h : ∀ i, Beat e (v i) (lane (a i)))
    {f} (b : Beat z f (s.stress v)) :
    Price e (EE.pair (s.screen l) f / s.row l +
      (∏ i, a i) * s.act * s.column l) := by
  have g : Price e (EE.pair (s.screen l) f / s.row l - -s.amp v * s.column l) := by
    rw [← s.soft, ← sub_div, ← EE.pair_sub]
    exact ((rent_pair (s.rent_screen l) b.gap).div (s.low_row l)).mono (by simpa)
  have d := (s.amp_beat v (v' := lane ∘ a) h).gap.neg.mul (s.rent_column l)
  rw [s.amp_lane, add_zero, neg_sub, sub_mul] at d
  rw [neg_mul, sub_neg_eq_add] at g
  rw [sub_eq_add_neg, add_comm] at d
  simpa [← add_assoc] using g.add d

end Reed

/-! ### Iteration

Apply on a family X of readings of the same transaction (so, with one
lane per leg at each reading). Wage and phase have already been stripped
from jets; the source is precisely the echo on proper channels. The
wave solution estimates and replacement of jets by frequency products
can use **family-wide** price bounds as input. -/

namespace Reed

variable {p : SetUp} (s : Reed p) {X : Type}
variable {z : ℝ} {Λ ρ : KC}
  {v : X → Leg → SW.Lane KC}
  {g : X → Depth → Finset Leg → Tree.M KC}
  {u : X → Finset Leg → Tree.M KC}

variable (z Λ ρ v g u) in
structure Concert : Prop where
  positive : 0 < z
  slow : Price z ρ
  lam : Price z Λ
  head (x) (d : Depth) : Beat z (g x d ∅) (d.freq (0 : Tree.V KC) • G)
  jets {I : Finset Leg} (h : I.Nonempty) (n : I ≠ univ) (c : KC) : (∀ x, Price 0 (c • u x I)) →
    ∀ x d, Beat z (c • g x d I) (d.freq (s.Q I) • c • u x I)
  pure (x i) : Beat z (u x {i}) (s.h (v x) i)
  mixed {I} : Middle I → (∀ x, Price 0 (Scan.tip Λ (g x) I)) →
    ∀ x, Beat z (u x I) (s.off I (Scan.tip Λ (g x) I))
  aligned (i) : (∀ x, Price 0 (Scan.tip Λ (g x) (coat i))) →
    ∀ x, Beat z (ρ • u x (coat i)) (s.almost i (Scan.tip Λ (g x) (coat i)))

omit [Request] [Design] [Forecast] in
theorem rent_freq (d : Depth) {q : Tree.V KC} (h : Price 0 q) :
    Price 0 (d.freq q) := by
  cases d with
  | val => exact Price.one
  | d i => exact h i
  | dd i j => rw [Depth.freq]; simpa only [zero_add] using (h i).mul (h j)

namespace Concert

variable {s} (h : s.Concert z Λ ρ v g u)
include h

private theorem follow {I : Finset Leg} (a : I.Nonempty) (b : I ≠ univ)
    {c : KC} {Y : X → Tree.M KC} (k : ∀ x, Beat z (c • u x I) (Y x)) (x d) :
    Beat z (c • g x d I) (d.freq (s.Q I) • Y x) :=
  Beat.trans (h.jets a b c (fun x => (k x).left) x d)
    (Beat.smat (.refl (rent_freq d (s.rent_q I))) (k x))

variable [SW.Theory] [Tree.Theory]

theorem follow_tree (I : Finset Leg) (m : I.card + 2 ≤ Fintype.card Leg) (x d) :
    Beat z (g x d I) (d.freq (s.Q I) • s.y (v x) I) := by
  induction I using Finset.strongInductionOn generalizing x d with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | a
    · rw [s.head, Q, Tree.mom, sum_empty]
      exact h.head x d

    have b : I ≠ univ := by rintro rfl; simp at m
    rw [← one_smul KC (g x d I)]
    refine h.follow a b (Y := fun x => s.y (v x) I) ?_ x d
    intro x
    rw [one_smul]
    by_cases r : I.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp r
      rw [s.single]
      exact h.pure ..
    have k : Middle I := ⟨by have := a.card_pos; omega, m⟩
    have t (y) : Beat z (Scan.tip Λ (g y) I) (s.j (v y) I) :=
      Model.beat_tip k.1 h.positive h.lam rent_det fun J lt d =>
        ih J lt (by have := card_lt_card lt; omega) y d
    rw [s.solve _ k]
    exact Beat.trans (h.mixed k (fun y => (t y).left) x) (s.off_beat k (t x))

theorem follow_coat (i x d) :
    Beat z (ρ • g x d (coat i)) (d.freq (-s.P i) • s.back (v x) i) := by
  rw [← s.opposite]
  have t (y) : Beat z (Scan.tip Λ (g y) (coat i)) (s.j (v y) (coat i)) :=
    Model.beat_tip (sizable i) h.positive h.lam rent_det fun J lt d =>
      h.follow_tree J (by
        have := card_lt_card lt
        rw [coat, card_compl, card_singleton] at this
        omega) y d
  refine h.follow (pos i) (short i) (Y := fun x => s.back (v x) i) (fun y => ?_) x d
  exact Beat.trans (h.aligned i (fun x => (t x).left) y) (s.almost_beat i (t y))

theorem full (x) : Beat z (ρ • Scan.tip Λ (g x) univ) (s.stress (v x)) := by
  refine Scan.stress many (h.head x)
    (fun I m d => (h.follow_tree I m x d).left) (fun i d => ?_)
    (fun i d => h.follow_coat i x d)
    h.positive h.slow h.lam good_g rent_det (s.polar _) (s.back_polar _)
  have e := h.follow_tree {i} (by rw [card_singleton]; exact many) x d
  rwa [s.single, Q, Tree.mom, sum_singleton] at e

end Concert

end Reed
namespace Reed

open Pane (cv)
variable {p : SetUp} (s : Reed p)

/-! ### Carrier jet prices -/

abbrev bonus (p : SetUp) : ℝ := 1e-30 * p.t.db
abbrev scope (p : SetUp) : ℝ := 0.018 * p.t.db

abbrev scale := p.S.scale s.r

def pace : KC := (KC.I * (s.scale : KC))⁻¹
def rho : KC := ↑(p.t.energy (s.cl univ) / s.scale)

theorem positive (p : SetUp) : 0 < bonus p := by xpay p.t.y.pos []

theorem scale_low : Low (-0.99 * fast p.t.y) s.scale := s.ok.ready.stage.bank.low _

theorem speed : Price (scope p + bonus p) s.pace := by
  have i : Low 0 KC.I := by zprice []
  exact (i.mul s.scale_low.ofK).inv.mono (by xpay p.t.y.pos [])

theorem slow : Price (bonus p) s.rho :=
  ((s.ok.ready.sound.old s.paid.1).price.div s.scale_low).ofK.mono (by xpay p.t.y.pos [])

def k (I : Finset Leg) (i : Fin 4) (x : KV 4) : KC :=
  ↑((2*K.pi / s.scale) * (s.theme I).cov x i)

variable {I : Finset Leg}

theorem k_beat (h : I.Nonempty) (g : I ≠ univ) {x} (hx : x ∈ Glass.patch) (i) :
    Beat (bonus p) (s.k I i x) (s.Q I i) := by
  refine Beat.by_right (positive p).le (s.rent_q I i) ?_
  have h1 : Price (Stage.newFee p.t.y)
      ((2*K.pi / p.S.scale (p.S.ray (s.cl I))) • (p.S.phase (s.cl I)).cov x -
        p.S.chord s.t (p.S.key (s.cl I))) :=
    s.ok.ready.sound.chord ((s.which h).new g).1 x hx
  rw [(s.which h).ray, (s.which h).phase] at h1
  rw [k, ← s.chord h g, cv, ← KC.ofK_sub]
  exact (h1 i).ofK.mono (by rw [Stage.newFee]; xpay p.t.y.pos [])

variable [ArcTheory] [ElemTheory]

theorem motion (h : I.Nonempty) (g : I ≠ univ) (u : K)
    {x} (hx : disc (scope p) x ⊆ Glass.patch) :
    Scan.Motion s.pace (scope p) (bonus p) x (s.Q I) (s.chant u I) (s.k I) where
  bonus_nonneg := (positive p).le
  speed := s.speed
  ne := KC.wave_ne_zero _
  nice _ := ((hol_wave _).atZ (.disc ..)).comp
    (((s.theme I).hol_base.add (Hol.const _)).atZ .univ)
  freq i y _ := by
    have d := (s.theme I).diff_base y (Pi.single i 1)
    simp only [dotProduct_single, mul_one] at d
    have e := (d.add (.const ((s.theme I).k*u))).wave.difZ
    unfold chant
    rw [Cal.D_zoom, e, add_zero, k, pace]
    push_cast
    have n : KC.I ≠ 0 := by zprice []
    field_simp
  hol i := by
    intro a t r
    exact ((Arc.const _).mul (((s.theme I).hol_cov.apply i) t (fun _ _ => trivial))).ofK
  beat i _ hy := s.k_beat h g (hx hy) i

end Reed

namespace Reed

/-! ### Currency -/

omit [Request] [Design] [Forecast] in
section

theorem rent_coin (q) : Price q (coin q) := by rw [coin]; zprice []

theorem coin_ne (q) : coin q ≠ 0 := by rw [coin]; zprice []

theorem coin_neg (q) : coin (-q) = (coin q)⁻¹ := by simp [coin, mon_neg]

variable {q r : ℝ} {A : Type} [AddCommGroup A] [Module KC A] [Prices A]
  [PriceSMul KC A]

theorem pay {x : A} (h : Price q x) : Price 0 (coin (-q) • x) :=
  (neg_add_cancel q) ▸ ((rent_coin (-q)).smul h)

theorem pay_more {x : A} (h : Price (q+r) x) : Price r (coin (-q) • x) :=
  (neg_add_cancel_left q r) ▸ ((rent_coin (-q)).smul h)

theorem earn_more {x : A} (h : Price r (coin (-q) • x)) : Price (q+r) x := by
  simpa only [coin_neg, smul_inv_smul₀ (coin_ne q)] using (rent_coin q).smul h

theorem earn {x : A} (h : Price 0 (coin (-q) • x)) : Price q x := by
  simpa using earn_more h

theorem pay_gap {a b : A} (h : Price (q+r) (a-b)) :
    Price r (coin (-q) • a - coin (-q) • b) := by rw [← smul_sub]; exact pay_more h

end

end Reed

end

/-! ## Squarefree returns: echo venue

At a transaction (`Reed`), use `Seat`s where:

* Some clause on the ray is active,
* All axial hard modes are audible according to the same seat,
* Among audible clauses only this transaction can be new.

Thus when reading the squarefree source the strict-subset hard
metric inputs support only modes of signed-leg charges. If occupied,
we must furthermore be near this transaction's slot. Use the
axial code to read the all-plus mode as germs, building the jet input
for the echo. Even when the descriptor isn't active we get exact
agreement of echo source and all-plus code due (both zero).
No analytically coherent choice of seat is needed.

`Ticket` is the PDE/bookkeeping hypothesis; `Rehearsal`
carries the axial-solution accuracy. See `total` (echo),
`slots` (support), `song_return` (stress approximation).
-/

section

open Finset T.Glide E.Place Pict SetUp
open Pane (cm cv)

variable [Zoom]

structure Seat where
  z : K4
  v : K
  ξ : K
  η : K

variable [Request] [Design] [Forecast]
variable {p : SetUp}

namespace Reed

variable (s : Reed p) (x : Seat)

abbrev stage := p.glassPlate s.r

abbrev port := (p.C.pane s.r).port

/-- Near the transaction, at slot price. -/
def slot (η : K) : Prop := Price (slit p.t.y) (η - p.S.slot s.t)

def key : KV 2 := ![x.ξ, x.η] - p.clock (s.port x.z)

def air : Air := ![(s.port x.z) 0, x.v, x.ξ, x.η, x.z 2, x.z 3]

def dial (u : K) : Key Feed := Pict.key (s.key x) ![0, 2*K.pi*u, x.v]

abbrev tune (k : p.Step) := s.score k (s.key x 0) x.z (s.slot x.η)

structure Here (c : p.S.Clause) : Prop where
  ray : p.S.ray c = s.r
  site : p.Site c x.ξ x.η x.z

structure Lit : Prop where
  here : ∃ c, s.Here x c
  hear {D f j} : p.AxHard f → p.Uses D f → IntK j →
    ∀ X ∈ disc p.t.F75 (s.stage.chart x.z), orbit f 0 x.v (s.key x) j X ≠ 0 →
    ∃ c, Stage.Letter.ink c ∈ D ∧ p.S.ax c = j ∧ s.Here x c ∧
      ∀ t, p.S.atTx c = some t → t = s.t

theorem tune_sound (k) : (s.tune x k).Sound := s.sound ..

variable {s x}
variable {c : p.S.Clause}

theorem local_key (h : p.S.ray c = s.r) :
    p.localKey c x.ξ x.η x.z = s.key x := by rw [SetUp.localKey, pane, h]; rfl

theorem local_stage (h : p.S.ray c = s.r) :
    p.stagePlate c = s.stage := by rw [stagePlate, h]

theorem local_air (h : p.S.ray c = s.r) :
    p.air c x.v x.ξ x.η x.z = s.air x := by rw [SetUp.air, pane, h]; rfl

theorem Here.core (h : s.Here x c) : p.Core (s.port x.z) := by
  rw [port, ← h.ray]
  exact s.ok.site_core h.site

theorem Here.slot (h : s.Here x c) (g : p.S.atTx c = some s.t) : s.slot x.η :=
  s.ok.ready.separation.slot (s.ok.site_at h.site) g

theorem of_onAir (ray : p.S.ray c = s.r) (h : p.OnAir c (s.air x)) :
    s.Here x c := by
  rw [← local_air ray, s.ok.onAir] at h
  exact ⟨ray, h⟩

theorem Lit.patch (h : s.Lit x) : x.z ∈ Glass.patch :=
  let ⟨_, e⟩ := h.here; e.site.1

theorem slot.small {η} (h : s.slot η) : |η - p.S.slot s.t| ≤ p.t.ticket :=
  SetUp.OK.slot_small h

private theorem collision (sx : s.slot x.η) (h : s.Here x c)
    {t} (g : p.S.atTx c = some t) : t = s.t := by
  have e := SetUp.OK.slot_small (s.ok.ready.separation.slot (s.ok.site_at h.site) g)
  refine (s.ok.ready.separation.slot_unique
    ((s.ok.book.roster.new g).1.symm.trans h.ray) .zero ?_).1
  rw [add_zero]
  rw [abs_sub_comm] at e
  exact (abs_sub_le _ x.η _).trans ((add_le_add e sx.small).trans
    (by rw [← two_mul]; gcongr; exact (mon_pos _).le; norm_num))

theorem lit (lib : p.Library) (sx : s.slot x.η) (h : s.Here x c) : s.Lit x := by
  refine ⟨⟨c, h⟩, ?_⟩
  intro _ _ _ a b e X m n
  have lim := sx.small.trans (le_mul_of_one_le_left (mon_pos _).le (by norm_num : (1:K) ≤ 2))
  rw [← local_stage h.ray] at m
  rw [← local_key h.ray] at n
  obtain ⟨d, i, j, r, k⟩ := lib.bill_slot h.site h.ray lim a b mem_disc_self e m n
  have hd : s.Here x d := ⟨r.trans h.ray, k⟩
  exact ⟨d, i, j, hd, fun _ => collision sx hd⟩

theorem Here.lit (lib : p.Library) (h : s.Here x c) (g : p.S.atTx c = some s.t) :
    s.Lit x := Reed.lit lib (h.slot g) h

theorem arrange (lib : p.Library) (h : s.Here x c) :
    ∃ (u : Reed p) (η : K), IntK (η-x.η) ∧
      u.Here {x with η := η} c ∧ u.Lit {x with η := η} := by
  obtain ⟨η, i, site, bill⟩ := lib.bill h.site
  by_cases g : ∃ d t, s.Here {x with η := η} d ∧ p.S.atTx d = some t
  · obtain ⟨d, t, hd, tx⟩ := g
    have hu : (mk s.ok t).Here {x with η := η} d := ⟨(s.ok.book.roster.new tx).1, hd.site⟩
    exact ⟨_, _, i, ⟨(h.ray.trans hd.ray.symm).trans hu.ray, site⟩, hu.lit lib tx⟩
  refine ⟨s, x.η, by rw [sub_self]; exact .zero, h, (show s.Lit x from ⟨⟨c, h⟩, ?_⟩)⟩
  intro _ _ _ a b e X m n
  rw [← local_stage h.ray] at m
  rw [← local_key h.ray] at n
  obtain ⟨d, l, j, r, k⟩ := bill a b mem_disc_self e m n
  have ray := r.trans h.ray
  cases tx : p.S.atTx d with
  | none => exact ⟨d, l, j, ⟨ray, site_old k tx _⟩, by simp [tx]⟩
  | some t => exact (g ⟨d, t, ⟨ray, k⟩, tx⟩).elim

theorem seat (ray : p.S.ray c = s.r) {w} (h : p.OnAir c w) :
    ∃ x, s.Here x c ∧ s.air x = w :=
  ⟨⟨p.site c w, w 1, w 2, w 3⟩, ⟨ray, s.ok.site_air h⟩, by
    rw [← local_air ray]
    exact s.ok.air_site c h.1⟩

variable {k : p.Step} {I : Finset Leg} {y : Braid}

theorem Lit.audible (h : s.Lit x) (a : I.Nonempty) (b : I ≠ univ)
    (hy : p.AxHard y) (u : p.Uses (p.badge (p.page k I)) y)
    {j} (e : IntK j)
    {X} (m : X ∈ disc p.t.F75 (s.stage.chart x.z))
    (n : orbit y 0 x.v (s.key x) j X ≠ 0) :
    (s.tune x k).allow I j ∧ (j = s.pitch I → s.Here x (s.cl I)) := by
  obtain ⟨d, i, rfl, hd, only⟩ := h.hear hy u e X m n
  obtain ⟨t, f, g, sgn, -, ax⟩ := s.ok.badge_page a b i
  obtain rfl := only t g
  refine ⟨⟨fun _ => hd.slot g, f, sgn, ax⟩, fun j => ?_⟩
  rwa [← s.ok.book.roster.unique (hd.ray.trans (s.which a).ray.symm)
    (j.trans (s.which a).ax.symm)]

/-! ### Venue and boost -/

open Filter

section
variable (s)

def J (z) := cm (s.stage.jac z)
def M (z) := cm (s.stage.M z)
def sc : KC := ↑((s.stage.unit ^ 2)⁻¹)
def vol (z) := KC.sqrt (-(s.stage.cart (s.stage.chart z)).det)

def lam := s.sc⁻¹ * s.pace ^ 2 * p.s.Λ

/-- The boosted metric on an axial orbit and spacetime chart. -/
def room (y : Braid) (x : Seat) (u : K) (z : K4) :=
  boost .metric s.stage z (y (s.dial x u) (s.stage.chart z))

theorem calcJ (z) : Cal.Jac s.stage.chart z = s.stage.jac z := by rfl

theorem jac (z) : EE.Spot.jac KC s.stage.chart z = s.J z := by
  rw [EE.Spot.jac, calcJ]
  rfl

theorem brick (f : MF) (z) :
    s.sc • EE.Spot.pull s.stage.chart f z =
      boost .metric s.stage z (f (s.stage.chart z)) := by
  rw [EE.Spot.pull, jac]
  rfl

omit [Request] [Design] [Forecast] in
private theorem cm_det (g) : (cm g).det = (↑g.det : KC) :=
  ((algebraMap K KC).map_det _).symm

private theorem lit_glass : s.stage.g.Lit s.stage.a p.t.w p.t.db s.stage.l :=
  (s.ok.ray_ink s.r).lit

variable [Pane.Factory]

theorem law : s.stage.Law := Pane.Factory.plate (s.ok.ray_ink s.r)

theorem sc_ne : s.sc ≠ 0 := by
  unfold sc; simp [s.law.unit_pos.ne']

theorem rent_lam : Price (bonus p) s.lam := by
  have u : Price 0 s.stage.unit :=
    s.law.unit.mono (show 0 ≤ 1.9 * p.t.db by xpay p.t.y.pos [])
  have a : Price 0 s.sc⁻¹ := by rw [sc, ← KC.ofK_inv, inv_inv]; zprice [u]
  have b : Price (bonus p) (s.pace^2) := by
    rw [pow_two]; exact (s.speed.mul s.speed).mono (by xpay p.t.y.pos [])
  have l : Price 0 p.s.Λ := by
    rw [s.ok.lawful.lam]; exact s.ok.lawful.lam_price.ofK
  rw [lam]; zprice [a, b, l]

theorem cart {z} (m : z ∈ Glass.patch) :
    boost .metric s.stage z (s.stage.cart (s.stage.chart z)) = s.M z := by
  rw [M, s.law.metric m, T.Glide.pull]
  let φ := algebraMap K KC
  change _ = φ.mapMatrix _
  rw [Series.mapMatrix_smul, map_mul, map_mul]
  rfl

theorem valid {z} (m : z ∈ Glass.patch) : EE.Spot.IsChartAt s.stage.chart z :=
  ⟨Cal.niceV_zoom.mpr ((s.law.chart.hol z m).atZ (.disc ..)), by
    rw [calcJ]
    exact s.law.det m⟩

theorem det_j {z} (m : z ∈ Glass.patch) : (s.J z).det ≠ 0 := by
  rw [J, cm_det]; simp [s.law.det m]

theorem det_cart {z} (m : z ∈ Glass.patch) : (s.stage.cart (s.stage.chart z)).det ≠ 0 := by
  rw [Pane.Plate.cart, cm_det]
  simpa using! (s.ok.regular.cart_det (s.law.into m)).ne

theorem vol_calc {z} (m : z ∈ Glass.patch) :
    (↑(s.stage.vol z) : KC) = s.sc ^ 2 * (s.J z).det * s.vol z := by
  have d : (s.stage.a.gCart (s.stage.chart z)).det < 0 :=
    s.ok.regular.cart_det (s.law.into m)
  rw [J, cm_det, vol, Pane.Plate.cart, cm_det, ← KC.ofK_neg, KC.sqrt_ofK
    (neg_pos.mpr d)]
  unfold Pane.Plate.vol sc
  push_cast
  ring

theorem vol_ne {z} (m : z ∈ Glass.patch) : s.vol z ≠ 0 := by
  have l := (s.law.price_vol m).ofK.low.ne_zero
  rw [s.vol_calc m] at l
  exact right_ne_zero_of_mul l

theorem vol_stub (x : Seat) (m : x.z ∈ Glass.patch) :
    s.stage.vol (stub (s.air x)) = s.stage.vol x.z := by
  have e : stub (s.air x) = slide (-(x.z 0)) (-(x.z 1)) x.z := by
    funext i; fin_cases i <;> simp [air, SetUp.stub, slide]
  have n : stub (s.air x) ∈ Glass.patch := ⟨m.1, m.2⟩
  rw [s.law.vol n, s.law.vol m, e, Pane.Plate.M, s.lit_glass.slide_metric m]

end

theorem Lit.work (h : s.Lit x) : s.stage.chart x.z ∈ p.scene.work := by
  obtain ⟨_, j⟩ := h.here
  show p.scene.workX (p.t.b.level (p.t.b.pocketChart (s.port x.z)))
  rw [Door.level_chart s.ok.regular (s.ok.shelf_pocket j.core.shelf)]
  exact j.core.1

theorem Lit.head (h : s.Lit x) (a : Key Feed) :
    Pict.venue p.s a (s.stage.chart x.z) = s.stage.cart (s.stage.chart x.z) :=
  s.ok.lawful.venue_carriage (p.b.work_carriage .fan h.work) (Pict.sky a)

section

variable (s)

private theorem hol_M : Hol s.M Glass.patch := by
  have h : Hol s.stage.M Glass.patch := s.lit_glass.hol_metric
  intro _ t m
  exact arc_matrix_iff.mpr fun i j => ((h t m).entry i j).ofK

private theorem flat {z} (m : z ∈ Glass.patch) :
    Beat (bonus p) (s.M z) G := by
  refine Beat.by_right (positive p).le rent_g ?_
  have e : Stage.flat = (Glass.plane : KMat 4 4) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h : Price (bonus p) (s.stage.M z - Stage.flat) := by
    rw [e]
    exact (s.lit_glass.flat m).mono (by xpay p.t.y.pos [])
  intro i j
  change Price _ ((↑(s.stage.M z i j) : KC) - ↑(Stage.flat i j))
  rw [← KC.ofK_sub]
  exact (h i j).ofK

omit [Request] [Design] [Forecast] in
private theorem patch {z} (m : z ∈ Glass.patch) : disc 0 z ⊆ Glass.patch :=
  fun _ d => let e := high_pi_iff.mp (mem_disc.mp d)
             OK.patch_move m (e 2) (e 3)

private theorem patch_scope {z} (m : z ∈ Glass.patch) :
    disc (scope p) z ⊆ Glass.patch :=
  fun _ d => patch m ((mem_disc.mp d).mono (by xpay p.t.y.pos []))

theorem beat_M [ArcTheory] [Cal.ZoomTheory] {z} (m : z ∈ Glass.patch) (d : Depth) :
    Beat (bonus p) (Scan.rake s.pace d s.M z) (d.freq (0 : Tree.V KC) • G) :=
  Beat.trans
    (Scan.still (positive p).le s.speed (s.hol_M.mono (patch_scope m))
      (fun _ d => (s.flat (patch_scope m d)).left) d)
    (Beat.smat (.refl (rent_freq d Price.zero)) (s.flat m))

end

section

private theorem tiny (p : SetUp) : 0 ≤ p.t.F75 := by xpay p.t.y.pos []

variable [Pane.Factory]

private theorem Lit.map (h : s.Lit x) :
    Set.MapsTo s.stage.chart (disc p.t.F75 x.z) (disc p.t.F75 (s.stage.chart x.z)) :=
  fun _ d =>
    let e := mem_disc.mp d
    (s.law.lip h.patch (e.mono (tiny p)) e.price).high
      (lt_add_of_pos_right _ (show 0 < 0.9*p.t.db by xpay p.t.y.pos []))

private theorem Lit.head_near (h : s.Lit x) (a : Key Feed) :
    (fun z => s.sc • EE.Spot.pull s.stage.chart (Pict.venue p.s a) z)
      =ᶠ[nhdsZ x.z] s.M := by
  refine (NearZ.disc ..).mono fun z (d : z ∈ disc p.t.F75 x.z) => ?_
  have c := s.ok.lawful.carriage_width (p.b.work_carriage .fan h.work) (h.map d)
  have eq : Pict.venue p.s a (s.stage.chart z) = s.stage.cart (s.stage.chart z) :=
    s.ok.lawful.venue_carriage c (Pict.sky a)
  simp only [Set.mem_ofPred_eq]
  rw [s.brick, eq]
  exact s.cart (Reed.patch h.patch ((mem_disc.mp d).mono (tiny p)))

end

/-! ### Room for the derivatives -/

section
open scoped ZoomCalc.ZMove

omit [Request] [Design] [Forecast] in
private theorem hol_slice {w} {y : Braid} (u : Width w y) (a X) :
    Hol (y a) (disc w X) :=
  (u.hol (a, X)).comp ((Hol.const a).pair Hol.id)
    (fun _ d => mem_disc.mpr (high_prod_iff.mpr ⟨by simp, d⟩))

private theorem lifts_dial (s : Reed p) (x) : Lifts (s.dial x) := by
  have a : Lifts (fun u => ![0, 2*K.pi*u, x.v]) := by zmove
  apply LiftsOn.pi
  rintro (j | j)
  · exact a.apply j
  · exact .const _

private theorem period_dial (s : Reed p) (x) (hy : p.AxHard y) :
    PeriodicZ (fun u => y (s.dial x u)) := by
  intro u j e
  have b : Turn (2*K.pi*j) := by
    rw [Turn, mul_div_cancel_left₀]
    · exact cartInt_k.mp e
    · exact mul_ne_zero (by norm_num) K.pi_pos.ne'
  have eq : ![0, 2*K.pi*(u+j), x.v] = ![0, 2*K.pi*j, 0] + ![0, 2*K.pi*u, x.v] := by
    ext i; fin_cases i <;> simp [mul_add, add_comm]
  simp only [dial]
  rw [eq, hy.sync.beat (s.ok.beat_turn b)]

variable [Pane.Factory]

private theorem room_ok (lib : p.Library) (h : s.Lit x) (hy : p.AxHard y) :
    Score.Room (disc p.t.F75 x.z) (s.room y x) := by
  have sub : disc p.t.F75 x.z ⊆ disc 0 x.z := fun _ d => (mem_disc.mp d).mono (tiny p)
  refine ⟨.disc .., fun u => ?_, ?_, ?_⟩
  · have q := (hol_slice (lib.ax.width hy) (s.dial x u) _).comp
      ((s.law.chart.hol _ h.patch).mono sub) h.map
    intro _ t m
    have j := (s.law.jac.hol _ h.patch).mono sub t m
    exact (Arc.const s.sc).smul' (((arc_matrix_iff.mpr
      (fun i k => (j.entry k i).ofK)).mul (q t m)).mul
      (arc_matrix_iff.mpr fun i k => (j.entry i k).ofK))

  · have m : Set.MapsTo Prod.snd {z : K × K4 | z.2 ∈ disc p.t.F75 x.z} Glass.patch :=
      fun _ d => patch h.patch (sub d)
    have j := s.law.jac.lifts.comp LiftsOn.id.snd m
    have q := hy.lifts.comp (((s.lifts_dial x).comp LiftsOn.id.fst (fun _ _ => trivial)).pair
      (s.law.chart.lifts.comp LiftsOn.id.snd m)) (fun _ _ => trivial)
    exact (LiftsOn.const s.sc).smul (((LiftsOn.matrix (fun i k => (j.entry k i).ofK)).mul q).mul
      (.matrix fun i k => (j.entry i k).ofK))
  · intro _ _ u j e
    simp only [room]
    have e' : y (s.dial x (u+j)) = y (s.dial x u) := s.period_dial x hy _ _ e
    rw [e']

end

section
variable (s)

private theorem orbit_raw (x) (f : Braid) (j X) :
    fourierCoeffZ (fun u => f (s.dial x u) X) j = orbit f 0 x.v (s.key x) j X :=
  Matrix.ext fun a b => map_fourierCoeffZ (Matrix.entryLinearMap KC KC a b) _ _

private theorem orbit_brick (x) (f : Braid) (j z) (a : KC) (U V : KM) :
    fourierCoeffZ (fun u => a • (U * f (s.dial x u) (s.stage.chart z) * V)) j =
    a • (U * orbit f 0 x.v (s.key x) j (s.stage.chart z) * V) := by
  rw [← orbit_raw, fourierCoeffZ_smul]
  apply congrArg
  let L : KM →ₗ[KC] KM := (LinearMap.mulRight KC V).comp (LinearMap.mulLeft KC U)
  exact (map_fourierCoeffZ L _ _).symm

private theorem mode (x) (y : Braid) (j z) :
    Score.mode (s.room y x) j z = boost .metric s.stage z
      (orbit y 0 x.v (s.key x) j (s.stage.chart z)) :=
  s.orbit_brick ..

omit [Request] [Design] [Forecast] in
private theorem inert_boost (i P z) : boost i P z 0 = 0 := by
  cases i <;> simp [boost]

variable {s}

theorem read (lib : p.Library) (hy : p.AxHard y)
    (a : I.Nonempty) (h : s.Here x (s.cl I)) (i) :
    boost i s.stage x.z
      (orbit y 0 x.v (s.key x) (s.pitch I) (s.stage.chart x.z)) =
    s.chant (s.key x 0) I x.z • p.code i y (s.cl I) (s.air x) := by
  rw [← local_air h.ray, (lib.law i).site hy h.site]
  simp only [SetUp.read, local_key h.ray, local_stage h.ray,
    primary, (s.which a).phase, (s.which a).ax, chant, smul_inv_smul₀ (KC.wave_ne_zero _)]

theorem quiet (a : I.Nonempty) (g : ¬ s.Here x (s.cl I)) (i) (f : Braid) :
    p.code i f (s.cl I) (s.air x) = 0 :=
  ite_eq_right fun n => g (of_onAir (s.which a).ray n)

theorem read_pitch (lib : p.Library) (hy : p.AxHard y)
    (a : I.Nonempty) (h : s.Lit x) (i) :
    boost i s.stage x.z
      (orbit y 0 x.v (s.key x) (s.pitch I) (s.stage.chart x.z)) =
    s.chant (s.key x 0) I x.z • p.code i y (s.cl I) (s.air x) := by
  by_cases here : s.Here x (s.cl I)
  · exact read lib hy a here i
  rw [quiet a here, smul_zero]
  refine Eq.trans ?_ (inert_boost i s.stage x.z)
  apply congrArg; by_contra n
  have e := (s.ok.ready.sound.carrier (s.cl I)).index
  rw [(s.which a).ax] at e
  obtain ⟨c, -, ax, w, -⟩ := h.hear hy hy.uses e _ mem_disc_self n
  have same := s.ok.book.roster.unique (w.ray.trans (s.which a).ray.symm)
    (ax.trans (s.which a).ax.symm)
  exact here (same ▸ w)

end

/-! ### Positive mode jets -/

section

variable (s x)

/-- Follow the clocks at fixed passive arguments. -/
def move (z : K4) : Seat where
  z := z
  v := x.v
  ξ := (s.key x + p.clock (s.port z)) 0
  η := (s.key x + p.clock (s.port z)) 1

theorem center : s.move x x.z = x := by
  simp only [move, key, sub_add_cancel]; rfl

theorem freeze (z) : s.key (s.move x z) = s.key x := by
  ext i; fin_cases i <;> simp [key, move] <;> rfl

/-- Holomorphic and site stability part of axial solution estimates. -/
def Scope : Prop :=
  ∀ {x c}, s.Here x c → ∀ {A}, p.Packed A →
    (∀ z ∈ disc (scope p) x.z, s.Here (s.move x z) c) ∧
    Hol (fun z => A c (s.air (s.move x z))) (disc (scope p) x.z)

open scoped Classical

def band (y : Braid) (I : Finset Leg) (z : K4) :=
  if s.Here x (s.cl I) then p.codeY y (s.cl I) (s.air (s.move x z)) else 0

def wave (y : Braid) (I : Finset Leg) (z : K4) :=
  s.chant (s.key x 0) I z • s.band x y I z

def toll (k : p.Step) (y : Braid) (I : Finset Leg) :=
  clip k I • p.codeY y (s.cl I) (s.air x)

def jet (k : p.Step) (y : Braid) (I : Finset Leg) (d : Depth) :=
  (s.tune x k).fee I • Scan.rake s.pace d (s.wave x y I) x.z

variable {s x}

variable (lib : p.Library) (wide : s.Scope) (h : s.Lit x)
variable (a : I.Nonempty) (b : I ≠ univ)
variable (hy : p.AxHard y) (u : p.Uses (p.badge (p.page k I)) y)

section

include lib wide hy in
private theorem hol_band :
    Hol (s.band x y I) (disc (scope p) x.z) := by
  by_cases g : s.Here x (s.cl I)
  · unfold band
    simp only [ite_eq_left g]
    exact (wide g ((lib.law _).packed hy)).2
  unfold band
  simp only [ite_eq_right g]; exact .const _

include a in
private theorem here_band :
    s.band x y I x.z = p.codeY y (s.cl I) (s.air x) := by
  rw [band, center]
  split
  · rfl
  · exact (quiet a ‹_› _ _).symm

include lib wide h a b hy

theorem beat_jet [Cal.ZoomTheory] [ArcTheory] [ElemTheory]
    (m : KC) (l : ∀ f, s.Lit f → Price 0 (m • s.toll f k y I)) (d : Depth) :
    Beat (bonus p) (m • s.jet x k y I d) (d.freq (s.Q I) • m • s.toll x k y I) := by
  have hb (z) (n : z ∈ disc (scope p) x.z) :
      Price 0 ((m * clip k I) • s.band x y I z) := by
    rw [band, mul_smul]
    split
    · rename_i g
      have e := (wide g ((lib.law .metric).packed hy)).1 _ n
      exact l _ (e.lit lib ((s.which a).new b).1)
    · simp

  have e := (s.motion a b (s.key x 0) (patch_scope h.patch)).estimate
    (hol_band lib wide hy) hb d
  rw [here_band a, mul_assoc, mul_smul m (clip k I)] at e
  rw [jet, smul_smul]
  exact e

end

variable [Pane.Factory]
include lib wide h a b hy u

private theorem germ_pitch :
    Score.mode (s.room y x) (s.pitch I) =ᶠ[nhdsZ x.z] s.wave x y I := by
  by_cases g : s.Here x (s.cl I)
  · refine (NearZ.disc ..).mono fun z (n : z ∈ disc (scope p) x.z) => ?_
    simp only [Set.mem_ofPred_eq]
    rw [mode, wave, band, ite_eq_left g]
    have e := read lib hy a ((wide g ((lib.law .metric).packed hy)).1 _ n) .metric
    rw [freeze] at e
    exact e
  refine (NearZ.disc ..).mono fun z (n : z ∈ disc p.t.F75 x.z) => ?_
  simp only [Set.mem_ofPred_eq]
  rw [mode, wave, band, ite_eq_right g, smul_zero]
  have zero : orbit y 0 x.v (s.key x) (s.pitch I) (s.stage.chart z) = 0 := by
    by_contra nz
    exact g ((h.audible a b hy u (cartInt_k.mp ((s.tune_sound x k).int _)) (h.map n) nz).2 rfl)
  rw [zero, inert_boost]

private theorem chime [Cal.ZoomTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] (d) :
    (s.tune x k).Chime I (s.jet x k y I d)
      (fun v => Scan.rake s.pace d (s.room y x v) x.z) := by
  refine (room_ok lib h hy).chime mem_disc_self ?_ (germ_pitch lib wide h a b hy u) _ _
  intro j e g
  refine (NearZ.disc ..).mono fun z (n : z ∈ disc p.t.F75 x.z) => ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply]
  have zero : orbit y 0 x.v (s.key x) j (s.stage.chart z) = 0 := by
    by_contra nz
    exact g ((h.audible a b hy u (cartInt_k.mp e) (h.map n) nz).1)
  rw [mode, zero, inert_boost]

end

/-! ### Squarefree sale -/

section

def yard (F : p.Deg → Braid) (a : Key Feed) : Logic.Meter p.Var p.s.tune.key :=
  ⟨fun d => inert (F d a)⟩

def weigh (F : p.Deg → Braid) (d : p.Deg) : Braid :=
  fun a X => Logic.dens p.s.Λ (yard F a) d (0, X)

/-- Input report for one squarefree source. -/
structure Report (k : p.Step) (I : Finset Leg)
    (Y : Finset Leg → Braid) (f : Braid) (F : p.Deg → Braid) : Prop where
  head : F 0 = Pict.venue p.s
  erase : F (p.page k I) = 0
  strict {J} : J ⊂ I → J.Nonempty → F (p.page k J) = Y J
  nice (d) : Symm (F d) ∧ Width p.t.F75 (F d)
  bill {c : p.S.Clause} {ξ η z} : p.Site c ξ η z → ∀ {j}, IntK j → j ≠ 0 → ∀ v,
    orbit (weigh F (p.page k I)) 0 v (p.localKey c ξ η z) j ((p.stagePlate c).chart z) =
    orbit f 0 v (p.localKey c ξ η z) j ((p.stagePlate c).chart z)

/-- Squarefree-source hypotheses. -/
structure Ticket (k : p.Step) (Y F : Finset Leg → Braid) : Prop where
  hard {I : Finset Leg} : I.Nonempty → p.AxHard (F I)
  lane {I : Finset Leg} : I.Nonempty → I ≠ univ → p.AxHard (Y I) ∧ p.Uses (p.badge (p.page k I)) (Y I)
  sale {I : Finset Leg} : I.Nonempty → ∃ W, Report k I Y (F I) W

variable (s x k)
variable (Y F : Finset Leg → Braid)

/-- Echo inputs, squarefree. -/
def record (d : Depth) (I : Finset Leg) :=
  if I = ∅ then Scan.rake s.pace d s.M x.z else s.jet x k (Y I) I d

def echo := Scan.tip s.lam (s.record x k Y)

def fee := -(s.sc⁻¹ ^ 2 * s.pace ^ 2 * (s.vol x.z)⁻¹)

def raw (f : Braid) (u) :=
  s.fee x • ((s.J x.z)⁻¹ * f (s.dial x u) (s.stage.chart x.z) * (s.J x.z)⁻¹ᵀ)

/-- Normalization factor for billing. -/
def receipt : KC := ((s.scale : KC) ^ 2 * (s.stage.vol x.z : KC))⁻¹

variable {s x k Y F}

variable [Pane.Factory]
variable (h : s.Lit x)
include h

theorem receipt_ne : s.receipt x ≠ 0 :=
  inv_ne_zero (mul_ne_zero (pow_ne_zero _ s.scale_low.ofK.ne_zero)
    (s.law.price_vol h.patch).ofK.low.ne_zero)

private theorem normalize :
    s.fee x = s.receipt x * (s.J x.z).det := by
  have d := s.det_j h.patch
  rw [fee, pace, receipt, s.vol_calc h.patch, inv_pow (_ * _), mul_pow, KC.I_sq]
  field_simp

variable {W : p.Deg → Braid}
variable (r : Report k I Y (F I) W)
include r

private theorem sample {j} (e : IntK j) (n : j ≠ 0) :
    fourierCoeffZ (s.raw x (weigh W (p.page k I))) j =
      s.receipt x • boost .source s.stage x.z
        (orbit (F I) 0 x.v (s.key x) j (s.stage.chart x.z)) := by
  obtain ⟨c, m⟩ := h.here
  have bill := r.bill m.site e n x.v
  rw [local_key m.ray, local_stage m.ray] at bill
  unfold raw
  rw [orbit_brick, bill, normalize h, mul_smul]
  rfl

omit [Pane.Factory] in
private theorem cart_metric (u) :
    W 0 (s.dial x u) (s.stage.chart x.z) = s.stage.cart (s.stage.chart x.z) := by
  rw [r.head, h.head]

private theorem metric (u) :
    EE.Formal.IsMetricAt (Scan.slice (yard W (s.dial x u)) 0) (s.stage.chart x.z) := by
  constructor
  · intro d
    obtain ⟨a, b⟩ := r.nice d
    exact ⟨Cal.niceM_zoom.mpr ((hol_slice b _ _).atZ (.disc ..)),
      Eventually.of_forall (fun X => a _ X)⟩
  · change (W 0 _ _).det ≠ 0
    rw [cart_metric h r]
    exact s.det_cart h.patch

variable (lib : p.Library) (wide : s.Scope) (t : Ticket k Y F)

private theorem head_rake [Cal.ZoomTheory] (u d) :
    Scan.rake s.pace d
      (fun z => s.sc • EE.Spot.pull s.stage.chart (W 0 (s.dial x u)) z) x.z =
    s.record x k Y d ∅ := by
  rw [r.head, record, ite_eq_left rfl]
  symm
  apply (Scan.rake_linear ..).congr _ (h.head_near _).symm
  exact Cal.niceM_zoom.mpr (s.hol_M.atZ
    ((NearZ.disc ..).mono fun _ d => patch h.patch d))

include lib wide t
variable [Cal.ZoomTheory] [EE.Theory]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [FourierTheory]

open scoped Classical

private theorem snapshot :
    (s.tune x k).Chime I (s.echo x k Y I)
      (s.raw x (weigh W (p.page k I))) := by
  unfold echo lam raw fee
  simp only [← s.jac]
  refine Score.snapshot (F := fun u => yard W (s.dial x u)) (θ := fun _ => 0)
    (s.tune_sound x k) (p.leaf_inj k) s.sc_ne (s.vol_ne h.patch) _ _
    (s.valid h.patch) (metric h r) ?_ (fun u => head_rake h r u .val) ?_ ?_
  · intro u
    change KC.sqrt (-(W 0 _ _).det) = _
    rw [cart_metric h r]; rfl
  · intro u
    change W (p.page k I) _ = 0
    rw [r.erase]; rfl
  intro A lt d
  change (s.tune x k).Chime A _
    (fun u => Scan.rake s.pace d (fun z =>
      s.sc • EE.Spot.pull s.stage.chart (W (p.page k A) (s.dial x u)) z) x.z)
  rcases A.eq_empty_or_nonempty with rfl | a
  · simp only [page_empty, head_rake h r]
    exact Score.Chime.head (s.tune_sound x k) _
  have b : A ≠ univ := (lt_of_lt_of_le lt (subset_univ _)).ne
  obtain ⟨hy, u⟩ := t.lane a b
  simp only [record, ite_eq_right a.ne_empty, r.strict lt a, s.brick]
  exact chime lib wide h a b hy u d

omit r

/-- Exact tip. Includes dormant descriptors. -/
theorem total (a : I.Nonempty) :
    s.echo x k Y I = clip k I • s.receipt x • p.codeF (F I) (s.cl I) (s.air x) := by
  obtain ⟨W, r⟩ := t.sale a
  have i := (s.tune_sound x k).int I
  have n : s.pitch I ≠ 0 := by rw [← (s.which a).ax]; exact s.ok.book.roster.ne _
  rw [(snapshot h r lib wide t).value, sample h r (cartInt_k.mp i) n]
  change (clip k I * (s.chant (s.key x 0) I x.z)⁻¹) • s.receipt x • boost _ _ _
    (orbit _ 0 x.v _ (s.pitch I) _) = _
  rw [read_pitch lib (t.hard a) a h, mul_smul, smul_comm _ (s.receipt x),
    inv_smul_smul₀ (show s.chant (s.key x 0) I x.z ≠ 0 from KC.wave_ne_zero _)]

private theorem return_to (hc : s.Here x c) (old : p.S.atTx c = none)
    (pos : 0 < p.S.ax c) (n : p.codeF (F univ) c (s.air x) ≠ 0) :
    s.slot x.η ∧ c = s.cl univ := by
  obtain ⟨W, r⟩ := t.sale all
  have e := (s.ok.ready.sound.carrier c).index
  apply s.resolve (k := k) (u := s.key x 0) (z := x.z) hc.ray old pos
  apply (snapshot h r lib wide t).allow (cartInt_k.mpr e)
  rw [sample h r e pos.ne']
  refine smul_ne_zero (receipt_ne h) ?_
  intro g
  apply n
  rw [codeF, ← local_air hc.ray, (lib.law _).site (t.hard all) hc.site]
  simp only [SetUp.read, local_key hc.ray, local_stage hc.ray, g, smul_zero]

omit wide h
variable (s)

/-- Where can this squarefree return contribute on old air?
Only in one of the two slots paying *this* target. -/
theorem slots (zones : ∀ v : Reed p, v.Scope) {w} (n : p.codeF (F univ) (s.cl univ) w ≠ 0) :
    ∃ j ν, IntK (ν - w 3) ∧ Price (slit p.t.y) (ν - p.S.slot (s.t.1, j)) := by
  have packed := (lib.law .source).packed (t.hard all)
  obtain ⟨x, j, rfl⟩ := seat (s.which all).ray (packed.support _ _ n)
  obtain ⟨u, ν, e, i, l⟩ := arrange lib j
  have m := packed.period s.paid.1 (s.air x) e
  have w : u.air {x with η := ν} = s.air x + Pi.single 3 (ν-x.η) := by
    rw [air, air, port, ← j.ray.symm.trans i.ray]
    ext b; fin_cases b <;> simp
  rw [← w] at m
  obtain ⟨g, c⟩ := return_to l lib (zones u) t i s.paid.1 s.paid_pos (mt (m.symm.trans ·) n)
  have z : s.t.1 = u.t.1 := s.ok.ready.stage.bank.inj
    ((s.paid.2.symm.trans (congrArg p.S.part c)).trans u.paid.2)
  exact ⟨u.t.2, ν, e, by rw [z]; exact g⟩

end

/-! ### Rehearsal on air -/

section

variable (s k) (Y F : Finset Leg → Braid)

def net (w : Air) := ((s.scale : KC) ^ 2 * (s.stage.vol (stub w) : KC))⁻¹

def outlay (I : Finset Leg) (w) :=
  clip k I • s.net w • p.codeF (F I) (s.cl I) w

def receive (I : Finset Leg) (w) :=
  clip k I • p.codeY (Y I) (s.cl I) w

variable (v : Air → Leg → SW.Lane KC)

structure Rehearsal : Prop where
  bright (i w) : Beat (bonus p) (s.receive k Y {i} w) (s.direct i (v w i))
  mixed {A} : Middle A → (∀ w, Price 0 (s.outlay k F A w)) →
    ∀ w, Beat (bonus p) (s.receive k Y A w) (s.off A (s.outlay k F A w))
  aligned (i) : (∀ w, Price 0 (s.outlay k F (coat i) w)) →
    ∀ w, Beat (bonus p) (s.rho • s.receive k Y (coat i) w) (s.almost i (s.outlay k F (coat i) w))

variable {s k Y F v}

/-- Outlay can occur only when on air. -/
theorem outlay_active {w} (n : s.outlay k F I w ≠ 0) : p.OnAir (s.cl I) w := by
  by_contra b
  exact n (by simp [outlay, codeF, code, b])

variable [Pane.Factory] [Cal.ZoomTheory] [EE.Theory]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [FourierTheory]
variable (lib : p.Library) (wide : s.Scope) (t : Ticket k Y F)
include lib wide t

private theorem expense (h : s.Lit x) (a : I.Nonempty) :
    Scan.tip s.lam (s.record x k Y) I = s.outlay k F I (s.air x) := by
  rw [outlay, net, s.vol_stub x h.patch]
  exact total h lib wide t a

abbrev Viewers (s : Reed p) := {x : Seat // s.Lit x}

private theorem tally (a : I.Nonempty) (b : I ≠ univ)
    (e : ∀ x : Viewers s, Price 0 (Scan.tip s.lam (s.record x.val k Y) I)) (w) :
    Price 0 (s.outlay k F I w) := by
  by_cases n : s.outlay k F I w = 0
  · rw [n]; exact Price.zero
  obtain ⟨x, h, rfl⟩ := seat (s.which a).ray (outlay_active n)
  have l := h.lit lib ((s.which a).new b).1
  rw [← expense lib wide t l a]
  exact e ⟨x, l⟩

variable [ElemTheory] (r : s.Rehearsal k Y F v)
include r

private theorem music :
    s.Concert (bonus p) s.lam s.rho (fun x : Viewers s => v (s.air x.val))
      (fun x => s.record x.val k Y) (fun x I => s.receive k Y I (s.air x.val)) where
  positive := positive p
  slow := s.slow
  lam := s.rent_lam
  head x d := by
    rw [record, ite_eq_left rfl]
    exact s.beat_M x.property.patch d
  jets a b c e x d := by
    rw [record, ite_eq_right a.ne_empty]
    exact beat_jet lib wide x.property a b (t.lane a b).1 c (fun y h => e ⟨y, h⟩) _
  pure _ _ := r.bright ..
  mixed a e x := by
    rw [expense lib wide t x.property a.pos]
    exact r.mixed a (tally lib wide t a.pos a.short e) _
  aligned i e x := by
    rw [expense lib wide t x.property (pos i)]
    exact r.aligned i (tally lib wide t (pos i) (short i) e) _

variable [Tree.Theory] [SW.Theory]

/-- The opposite-pair estimate for a squarefree return on air. -/
theorem song_return {w} (h : p.OnAir (s.cl univ) w) (e : s.slot (w 3)) :
    Beat (bonus p) (s.rho • s.outlay k F univ w) (s.stress (v w)) := by
  obtain ⟨x, m, rfl⟩ := seat (s.which all).ray h
  have l := lit lib e m
  rw [← expense lib wide t l all]
  exact (music lib wide t r).full ⟨x, l⟩

end

end Reed

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Live
