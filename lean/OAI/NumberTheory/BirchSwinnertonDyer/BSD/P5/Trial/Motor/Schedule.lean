module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Gear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Run
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Scheduling both loops

Two gear schedules with the same jump index, the inner one going further.
Specifically at size `u`, the outer drops by a factor between
`exp (32*u)` and twice this; the inner correspondingly with 128 in
place of 32. Up to `u` steps, `512^n` in the inner error multiplier
costs at most `exp (9*u)`; even with inverse-cutoff factors (at most
`exp (35*u)` at the start of the inner schedule) we can meet all the
error bounds. The primitive prices are used at size `1000*u`.

The last theorem runs both schedules with a step count saving
a factor k+1 against size, provided u clears an exponential-in-k
barrier. The barrier also suffices as width bound for pulses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

namespace Motor

/-- Between zero and exp(e·u), in the range u≥3 we're concerned with. -/
structure E (u x e : ℝ) : Prop where
  size : 3 ≤ u
  nonneg : 0 ≤ x
  le : x ≤ exp (e*u)

namespace E

variable {u x y e f : ℝ}

theorem relax (h : E u x e) (hle : e ≤ f) : E u x f :=
  ⟨h.size, h.nonneg,
    h.le.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (by linarith only [h.size])))⟩

theorem out (h : E u x e) {t} (ht : e*u ≤ t) : x ≤ exp t :=
  h.le.trans (exp_le_exp.mpr ht)

theorem intro (hu : 3 ≤ u) (hx : 0 ≤ x) (hle : x ≤ exp u) : E u x 1 :=
  ⟨hu, hx, by rwa [one_mul]⟩

theorem small (hu : 3 ≤ u) (hx : 0 ≤ x) (hle : x ≤ u) : E u x 1 :=
  intro hu hx (hle.trans (le_trans (by linarith) (add_one_le_exp u)))

theorem two (hu : 3 ≤ u) : E u 2 1 := small hu (by norm_num) (by linarith)
theorem three (hu : 3 ≤ u) : E u 3 1 := small hu (by norm_num) hu

theorem target (hu : 3 ≤ u) (e : ℝ) : E u (exp (e*u)) e :=
  ⟨hu, (exp_pos _).le, le_rfl⟩

theorem mono (h : E u y e) (hx : 0 ≤ x) (hle : x ≤ y) : E u x e :=
  ⟨h.size, hx, hle.trans h.le⟩

theorem mul (hx : E u x e) (hy : E u y f) : E u (x*y) (e+f) :=
  ⟨hx.size, mul_nonneg hx.nonneg hy.nonneg, by
    rw [add_mul, exp_add]
    exact mul_le_mul hx.le hy.le hy.nonneg (exp_pos _).le⟩

theorem add (hx : E u x e) (hy : E u y f) : E u (x+y) (1 + max e f) :=
  ((two hx.size).mul (target hx.size (max e f))).mono (add_nonneg hx.nonneg hy.nonneg)
    (by rw [two_mul]
        exact add_le_add (hx.relax (le_max_left ..)).le (hy.relax (le_max_right ..)).le)

theorem inv_lower (h : E u (x⁻¹) e) (hx : 0 < x) :
    exp (-e * u) ≤ x := by
  rw [neg_mul, exp_neg]
  exact (inv_anti₀ (inv_pos.mpr hx) h.le).trans_eq (inv_inv x)

theorem of_lower (hu : 3 ≤ u) (h : exp (-e * u) ≤ x) :
    E u (x⁻¹) e := by
  have hp := (exp_pos _).trans_le h
  refine ⟨hu, (inv_pos.mpr hp).le, (inv_anti₀ (exp_pos _) h).trans_eq ?_⟩
  rw [neg_mul, exp_neg, inv_inv]

theorem pulse (hu : 3 ≤ u) : E u (exp (-(1000*u))) (-1000) := by
  rw [← neg_mul]; exact target hu _

theorem colors (hu : 3 ≤ u) (n : ℕ) (hn : n ≤ u) :
    E u (512 ^ n) 9 := by
  refine ⟨hu, by positivity, ?_⟩
  rw [show (512:ℝ) = 2 ^ 9 by norm_num, ← pow_mul]
  calc
    _ ≤ exp 1 ^ (9*n) := pow_le_pow_left₀ (by norm_num)
          ((by norm_num : (2:ℝ) ≤ 1+1).trans (add_one_le_exp _)) _
    _ ≤ _ := by
      rw [← exp_nat_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat, exp_le_exp]
      gcongr

end E

variable (P : Motor)

/-- Base clearing all steps, for gear jump parameter k. -/
def base (k : ℕ) := P.m 0 * P.m k * (P.d 0 * P.d k)

theorem base_pos (k : ℕ) : 0 < P.base k :=
  Nat.mul_pos (Nat.mul_pos (P.m_pos _) (P.m_pos _)) (Nat.mul_pos (P.d_pos _) (P.d_pos _))

def charge (k : ℕ) := max (P.D k) (P.H k)

/-- Parameters sufficient for schedules. -/
structure Prep where
  u : ℝ
  k : ℕ
  B : ℝ
  R : ℝ
  L : ℝ
  size : 3 ≤ u
  quota : L ≤ u
  count : 1 ≤ L
  rank : E u R 1
  width : P.c ≤ B
  cost : E u P.c 1
  guard : E u P.G 1
  weight : P.base k ≤ exp u
  safe_zero : P.Safe u B 0
  safe_jump : P.Safe u B k
  inner : Gear
  outer : Gear
  hi : inner.Aims k (P.charge k) L (exp (128*u))
  ho : outer.Aims k (P.charge k) L (exp (32*u))

variable {P}
namespace Prep
variable (s : P.Prep)

abbrev Aim (g : Gear) (e : ℝ) := g.Aims s.k (P.charge s.k) s.L (exp (e*s.u))

def J : Desk.Bounds where
  B := s.B
  lo := exp (-35*s.u)
  hi := exp s.u
  L := s.L
  m := ∏ i ∈ Finset.range s.inner.length, P.m (s.inner.k i)
  η := exp (-24*s.u)
  length := s.count
  nonneg := (exp_pos _).le

def steps := s.inner.length + s.outer.length
def wt := (P.base s.k) ^ s.steps

theorem u0 : 0 ≤ s.u := by linarith only [s.size]
theorem wt_pos : 0 < s.wt := pow_pos (P.base_pos _) _

variable {g : Gear} {e : ℝ}
theorem count' (h : s.Aim g e) : g.length ≤ s.L := by linarith only [h.quota]

theorem steps_le : (s.steps : ℝ) ≤ 2 * s.L := by
  rw [steps, Nat.cast_add, two_mul]
  exact add_le_add (s.count' s.hi) (s.count' s.ho)

theorem pow_bound (n : ℕ) : (↑(P.base s.k ^ n) : ℝ) ≤ exp (n * s.u) := by
  rw [Nat.cast_pow, exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) s.weight n

theorem clears (h : s.Aim g e) (d : ℕ → ℕ)
    (hd : d 0 * d s.k ∣ P.base s.k) (n : ℕ) :
    (∏ i ∈ Finset.range n, d (g.k i)) ∣ P.base s.k ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    refine mul_dvd_mul ih (dvd_trans ?_ hd)
    rcases h.either n with h|h <;> rw [h]
    · exact dvd_mul_right ..
    · exact dvd_mul_left ..

theorem clears_m : s.J.m ∣ P.base s.k ^ s.inner.length :=
  s.clears s.hi P.m (dvd_mul_right ..) _

theorem clears_both {a} (ha : 0 < a) :
    s.J.m * (s.outer.route ha).weightH P s.outer.length ∣ s.wt := by
  rw [wt, steps, pow_add]
  exact mul_dvd_mul s.clears_m (s.clears s.ho P.d (dvd_mul_left ..) _)

theorem bound_m : s.J.m ≤ exp (s.L * (1000 * s.u)) := by
  refine le_trans ?_ ((s.pow_bound s.inner.length).trans (exp_le_exp.mpr ?_))
  · exact_mod_cast Nat.le_of_dvd (pow_pos (P.base_pos _) _) s.clears_m
  · have := s.u0
    gcongr
    · linarith only [s.count]
    · exact s.count' s.hi
    · linarith

theorem bound_wt : s.wt ≤ exp ((4 * s.L)*(1000*s.u)) := by
  refine (s.pow_bound s.steps).trans (exp_le_exp.mpr ?_)
  have := s.u0
  gcongr <;> linarith only [s.u0, s.count, s.steps_le]

variable {a : ℝ}

theorem upper (h : s.Aim g e) (ha : 0 < a)
    (ha' : E s.u a 1) : E s.u ((g.route ha).a g.length) (1 + -e) := by
  have inv : E s.u (g.factor g.length)⁻¹ (-e) :=
    E.of_lower s.size (by rw [neg_neg]; exact h.lo)
  rw [g.cutoff, div_eq_mul_inv]
  exact ha'.mul inv

theorem lower (h : s.Aim g e) (ha : 0 < a) {j}
    (ha' : E s.u (a⁻¹) j) : E s.u ((g.route ha).a g.length)⁻¹ ((1+e)+j) := by
  have factor : E s.u (g.factor g.length) (1+e) :=
    ((E.two s.size).mul (E.target s.size _)).mono (g.factor_pos _).le h.hi
  rw [g.cutoff, inv_div, div_eq_mul_inv]
  exact factor.mul ha'

theorem fits (h : s.Aim g e) (he : e ≤ 128) (ha : 0 < a)
    (lo : E s.u (a⁻¹) 35) (hi : E s.u a 1) :
    (g.route ha).Fits P (1000*s.u/4) s.J.B g.length where
  start := by rw [g.start]; exact hi.out (by linarith only [s.u0])
  last := by
    have x := (s.lower h ha lo).relax (show (1+e)+35 ≤ 164 by linarith)
    exact x.out (by linarith only [s.u0])
  safe i _ := by
    change P.Safe _ s.B (g.k i)
    apply Safe.mono (v := s.u) _ (by linarith only [s.u0])
    rcases h.either i with r|r <;> rw [r]
    · exact s.safe_zero
    · exact s.safe_jump

theorem shiftH (ha : 0 < a) :
    (s.outer.route ha).totalH P s.outer.length ≤ 4 * P.H 0 * a := by
  have h : ∀ k, 0 ≤ P.H k := fun k => zero_le_one.trans (P.one_le_H _)
  exact s.outer.total ha h (s.ho.covers _ (h 0)
    ((le_mul_of_one_le_left (h _) (P.one_le_H 0)).trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) (h 0))))

theorem d0 (P : Motor) (k : ℕ) : 0 ≤ 32 * P.D k :=
  mul_nonneg (by norm_num) (zero_le_one.trans (P.one_le_D _))

theorem shift (ha : 0 < a) :
    (s.inner.route ha).total P s.inner.length ≤ P.G * a := by
  have h : ∀ k, 0 ≤ P.D k := fun k => zero_le_one.trans (P.one_le_D _)
  have hd : P.D s.inner.jump ≤ P.D 0 * 2 ^ s.inner.wait :=
    s.hi.covers _ (h 0)
      ((le_mul_of_one_le_left (h _) (P.one_le_D 0)).trans
        (mul_le_mul_of_nonneg_left (le_max_left ..) (h 0)))
  rw [show P.G = 4 * (32 * P.D 0) by unfold G; ring]
  exact s.inner.total ha (d0 P) (by rw [mul_assoc]; gcongr)

theorem steps_plus (h : s.Aim g e) : E s.u (g.length + 1) 1 :=
  E.small s.size (by positivity) (h.quota.trans s.quota)

theorem outer_ok (ha : 0 < a) (hi : a ≤ exp s.u) (lo : a⁻¹ ≤ exp s.u) :
    Nonempty (P.Outer s.J s.u s.R a s.wt) := by
  have hi' := E.intro s.size ha.le hi
  have lo' := E.intro s.size (inv_nonneg.mpr ha.le) lo
  refine ⟨{
    r := s.outer.route ha
    n := s.outer.length
    start := s.outer.start _
    fits := s.fits s.ho (by norm_num) ha (lo'.relax (by norm_num)) hi'
    lo := ?_
    hi := hi
    count := s.ho.quota
    shift := s.shiftH ha
    divides := s.clears_both ha
    error := ?_ }⟩
  · have last := (s.lower s.ho ha lo').relax (show (1:ℝ)+32+1 ≤ 35 by norm_num)
    exact last.inv_lower ((s.outer.route ha).apos _)
  · have tail := ((E.three s.size).mul s.rank).mul (s.upper s.ho ha hi')
    have pulses := (s.steps_plus s.ho).mul ((E.three s.size).mul (E.pulse s.size))
    have count := E.small s.size (by positivity) ((s.count' s.ho).trans s.quota)
    have forks := count.mul ((E.two s.size).mul (E.target s.size (-24)))
    rw [← neg_mul 2]
    exact (((tail.add pulses).add forks).relax (f := -2) (by norm_num)).le

theorem inner_ok (ha : 0 < a) (lo : s.J.lo ≤ a) (hi : a ≤ s.J.hi) :
    Nonempty (Desk.Plan P s.J (1000*s.u) s.R a) := by
  have x := E.intro s.size ha.le hi
  have y : E s.u a⁻¹ 35 := E.of_lower s.size lo
  have count := (s.count' s.hi).trans s.quota
  have colors := E.colors s.size s.inner.length count
  have terms := (colors.mul s.cost).mul (x.add y)
  refine ⟨{
    r := s.inner.route ha
    n := s.inner.length
    δ := exp (-32*s.u)
    size := by linarith only [s.size]
    start := s.inner.start _
    fits := s.fits s.hi le_rfl ha y x
    count := count.trans (by linarith only [s.u0])
    shift := s.shift ha
    sparse := fun t _ ht => s.inner.sparse ha (d0 P) t ht
    delta := by rw [← exp_neg, exp_le_exp]; linarith only [s.u0]
    δ_pos := exp_pos _
    δ_lt := ?_
    budget := ?_
    width := s.width
    length := s.hi.quota
    weight := rfl
    terms := (terms.relax (f := 1000) (by norm_num)).le
    many_error := ?_
    cutoff_error :=
      ((s.rank.mul ((E.target s.size (-32)).mul x)).relax (f := -24) (by norm_num)).le }⟩
  · rw [neg_mul, exp_neg, ← one_div, one_div_lt_one_div (exp_pos _) (by norm_num)]
    linarith only [add_one_le_exp (32*s.u), s.size]
  · rw [show 1000*s.u/2 = 500*s.u by ring]
    exact (((E.target s.size 500).add (s.guard.mul x)).relax
      (f := 1000) (by norm_num)).le
  · have tail := ((E.two s.size).mul s.rank).mul (s.upper s.hi ha x)
    have pulses := (s.steps_plus s.hi).mul ((E.two s.size).mul (E.pulse s.size))
    exact ((terms.mul (tail.add pulses)).relax (f := -24) (by norm_num)).le

theorem drive {B : ℝ} (hB : B ≤ s.B) : P.Drive s.J s.u B s.R s.wt where
  size := by linarith only [s.size]
  width := hB
  quota := s.quota
  inner _ := s.inner_ok
  inner_wt := s.bound_m
  positive := s.wt_pos
  bound := s.bound_wt
  outer _ := s.outer_ok

end Prep

variable (P)

/-- Size and pulse width sufficient to safely use this ratio. -/
def assurance (k : ℕ) :=
  max (P.threshold k)
    (max (max (log (P.m k)) (log (P.d k)))
      (max ((1 + 32 * P.D k) * ratio k) ((1 + P.H k) * ratio k)))

/-- Barrier for the two schedules. -/
def barrier (B R : ℝ) (k : ℕ) :=
  max (max (max (max 3 R) B) (max P.c P.G))
    (max (max (P.assurance 0) (P.assurance k))
      (max (log (P.base k)) ((P.charge k + k + 2) * (k + 1))))

theorem growth (B R : ℝ) : ExpLin Nat.cast (P.barrier B R) := by
  have r : ExpLin Nat.cast ratio := by
    refine (((Lin.refl Nat.cast).add (.const _ 1)).mul_const (log 2)).exp.congr fun k => ?_
    rw [← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rfl
  have c := ExpLin.const Nat.cast
  have v := ExpLin.refl Nat.cast
  have s : ExpLin Nat.cast P.assurance :=
    P.grows_threshold.max ((P.grows_m.max P.grows_d).max
      ((((c 1).add ((c 32).mul P.grows_D)).mul r).max (((c 1).add P.grows_H).mul r)))
  have w := P.grows_D.max P.grows_H
  unfold barrier
  refine (c _).max (((c _).max s).max (.max ?_
    (((w.add v).add (c 2)).mul (v.add (c 1)))))
  refine (((c (log (P.m 0))).add P.grows_m).add ((c (log (P.d 0))).add P.grows_d)).congr
    fun k => ?_
  have := P.d_pos k
  have := P.d_pos 0
  have := P.m_pos k
  have := P.m_pos 0
  unfold base
  push_cast
  rw [log_mul, log_mul, log_mul] <;> positivity

theorem safe {k : ℕ} {W u : ℝ} (hw : P.assurance k ≤ W) (hu : W ≤ u) : P.Safe u W k := by
  simp only [assurance, max_le_iff] at hw
  obtain ⟨t,⟨m,d⟩,x,y⟩ := hw
  exact ⟨t.trans hu, (log_le_iff_le_exp (by exact_mod_cast P.m_pos k)).mp (m.trans hu),
    (log_le_iff_le_exp (by exact_mod_cast P.d_pos k)).mp (d.trans hu), x, y⟩

theorem schedules {k : ℕ} (hk : Gear.κ ≤ k + 1) {B R : ℝ} (hR : 0 ≤ R)
    {W u : ℝ} (hW : P.barrier B R k ≤ W) (hu : W ≤ u) :
    ∃ J, ∃ e : ℕ, P.Drive J u B R (P.base k ^ e) ∧
      J.B = W ∧ J.L = Gear.κ * u / (k + 1) ∧ e ≤ 2 * u ∧ log (P.base k) ≤ W := by
  simp only [barrier, max_le_iff] at hW
  obtain ⟨⟨⟨⟨three,r⟩,b⟩,c,g⟩,⟨z,j⟩,wt,wait⟩ := hW
  have charge0 : 0 ≤ P.charge k :=
    le_max_of_le_left (zero_le_one.trans (P.one_le_D k))
  have h3 := three.trans hu
  have h1 : 1 ≤ u := by linarith only [h3]
  have h0 := zero_le_one.trans h1
  obtain ⟨i,hi⟩ := Gear.gears charge0 h1 (wait.trans hu) (T := exp (128*u))
    (one_le_exp (by positivity)) le_rfl
  obtain ⟨o,ho⟩ := Gear.gears charge0 h1 (wait.trans hu) (T := exp (32*u))
    (one_le_exp (by positivity)) (exp_le_exp.mpr (by linarith only [h0]))
  let s : P.Prep :=
    { u := u
      k := k
      B := W
      R := R
      L := Gear.κ * u / (k + 1)
      size := h3
      quota := by rw [div_le_iff₀ (by positivity), mul_comm]; gcongr
      count := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hi.quota
      rank := E.small h3 hR (r.trans hu)
      width := c
      cost := E.small h3 (zero_le_one.trans P.one_le_c) (c.trans hu)
      guard := E.small h3 P.G_pos.le (g.trans hu)
      weight := (log_le_iff_le_exp (by exact_mod_cast P.base_pos k)).mp (wt.trans hu)
      safe_zero := P.safe z hu
      safe_jump := P.safe j hu
      inner := i
      outer := o
      hi := hi
      ho := ho }
  exact ⟨s.J, s.steps, s.drive b, rfl, rfl,
    s.steps_le.trans (mul_le_mul_of_nonneg_left s.quota (by norm_num)), wt⟩

end Motor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
