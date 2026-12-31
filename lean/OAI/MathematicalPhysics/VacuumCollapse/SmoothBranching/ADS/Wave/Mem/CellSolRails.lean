module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolZone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRaysTiny

/-!
# Rails of a profile path

Reflecting proof (ADS hcell).

* Geometry and estimates on the frequency paths for trials at
  each (fixed) label.
* Separation of these frequencies. Balanced quadruples.
* Gliding; helicity-split stamp.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith
open ZoomCalc Pack

section
variable [Zoom]

/-! ## Rails -/

/-- A helicity-pair of packets at the same label. -/
structure Duo where
  L : Line
  f : Chirps
  U : Sheets

def Duo.g (d : Duo) : Chirps := fun j ψ => d.L.β * d.f j ψ

def Duo.bowl (d : Duo) (j : Fin 2) : Bowl := ⟨d.L.τ, d.L.β, d.f j⟩

end

section
variable [Request] [Design] [Block] [Loom]

/-- Path at one label, with width parameters. -/
structure Rail where
  w : Word
  p : ℝ
  e : ℝ
  d : K → Duo

namespace Rail

variable (P : Rail)

def L (t) := (P.d t).L
def f (j) (t) := (P.d t).f j
def g (j) (t) := (P.d t).g j
def U (j) (t) := (P.d t).U j
def bowl (j) (t) := (P.d t).bowl j

def shared (t ψ : K) := (P.f 0 t ψ + P.f 1 t ψ) / 2
def common (t : K) := (P.L t).β • P.shared t

abbrev Cloth (r : ℝ) := CutWeb (A := KC) P.p r P.e

end Rail

namespace Tour

theorem car_self_ne (i : Clr) : Stem.car i i ≠ 0 := by simp [Stem.car]

theorem car_support {i j : Clr} (h : Stem.car i j ≠ 0) : j = i :=
  by_contra fun hn => h (Pi.single_eq_of_ne hn _)

theorem car_inj : Function.Injective Stem.car := by
  intro i j e
  apply car_support
  rw [← e]
  exact car_self_ne i

theorem car_short (i : Clr) : Short (Stem.car i) := by
  constructor
  · intro j
    rw [Stem.car, Pi.single_apply]
    split <;> simp
  · intro j n
    rw [Stem.car, Pi.single_apply]
    split
    · simpa using Loom.L_large n
    · simpa using Loom.L_pos

open Classical

variable (T : Tour)

def car (i : Clr) : Rail :=
  ⟨Stem.car i, (T.v 0).pc i, (T.v 0).ec i,
    fun t => ⟨(T.s t).line i, (T.x t).f i, (T.s t).amp (T.x t) i⟩⟩

def harm (w : Word) : Rail :=
  ⟨w, (T.v 0).pw w, (T.v 0).ew w, fun t =>
    ⟨(T.s t).lineH w, fun _ => ((T.s t).bowlH (T.x t) w).f, (T.s t).ampH (T.x t) w⟩⟩

abbrev Active := (T.s 0).Active

def cast := {w | (T.s 0).board.Positive w ∧ (T.s 0).board.Pure w}
def active := Finset.univ.filter T.Active
def stars := T.active.image Stem.car

inductive On : Rail → Prop
  | car {i : Clr} : T.Active i → On (T.car i)
  | harm {w : Word} : Harm w → w ∈ T.cast → On (T.harm w)

def pick (w : Word) : Rail :=
  haveI : Nonempty Rail := ⟨T.harm w⟩
  Classical.epsilon fun P => T.On P ∧ P.w = w

variable {P Q : Rail} {w : Word} {i : Clr}

theorem mem_active : i ∈ T.active ↔ T.Active i := by simp [active]
theorem mem_stars : w ∈ T.stars ↔ ∃ i, T.Active i ∧ Stem.car i = w := by
  simp [stars, T.mem_active]

variable {T}

theorem cast_car (hi : T.Active i) : Stem.car i ∈ T.cast := by
  refine ⟨⟨⟨car_short i, i, car_self_ne i, hi, fun j hj => by rw [car_support hj]⟩, ?_⟩,
    fun j k hj hk => by rw [car_support hj, car_support hk]⟩
  simpa [Canopy.F, Stem.car, Pi.single_apply] using
    (T.sound zero_mem_delta).valid.basic.f_pos hi 0

theorem star_car (hi : T.Active i) : Stem.car i ∈ T.stars :=
  T.mem_stars.mpr ⟨_, hi, rfl⟩

theorem cast_stars (h : w ∈ T.stars) : w ∈ T.cast := by
  obtain ⟨_, hi, rfl⟩ := T.mem_stars.mp h
  exact cast_car hi

variable (T) in
theorem not_star (h : Harm w) : w ∉ T.stars := by
  intro hs
  obtain ⟨i, _, he⟩ := T.mem_stars.mp hs
  exact h i he

theorem On.cast (h : T.On P) : P.w ∈ T.cast := by
  cases h with
  | car hi => exact cast_car hi
  | harm _ hw => exact hw

theorem On.short (h : T.On P) : Short P.w := h.cast.1.1.1

theorem On.star (h : T.On P) (hs : P.w ∈ T.stars) : ∃ i, T.Active i ∧ P = T.car i := by
  cases h with
  | car hi => exact ⟨_, hi, rfl⟩
  | harm hh _ => exact (T.not_star hh hs).elim

theorem On.eq (h : T.On P) (k : T.On Q) (e : P.w = Q.w) : P = Q := by
  cases h <;> cases k
  · rw [show _ = _ from car_inj e]
  · rename_i hh _
    exact (hh _ e).elim
  · rename_i hh _ _ _
    exact (hh _ e.symm).elim
  · exact congrArg T.harm e

theorem cast_iff : w ∈ T.cast ↔ ∃ P, T.On P ∧ P.w = w := by
  constructor
  · intro h
    by_cases hh : ∃ i, Stem.car i = w
    · obtain ⟨i, rfl⟩ := hh
      exact ⟨_, .car (h.1.1.uses (car_self_ne i)).2.1, rfl⟩
    · exact ⟨_, .harm (not_exists.mp hh) h, rfl⟩
  · rintro ⟨_, h, rfl⟩
    exact h.cast

theorem On.pick (h : T.On P) : T.pick P.w = P := by
  obtain ⟨k, e⟩ : T.On (T.pick P.w) ∧ _ :=
    Classical.epsilon_spec (cast_iff.mp h.cast)
  exact k.eq h e

/-! ## Belt -/

section
variable (T)

/-- Mild cost parameter. -/
abbrev cost := T.m * c 14

theorem cost_range :
    0 ≤ T.m ∧ 10 ^ 12 * T.m ≤ T.cost ∧ 1000 * T.cost ≤ floss T.cost ∧
    10 * floss T.cost ≤ T.M.fee T.p := by
  unfold cost floss Meter.fee
  price [T.M.m_cost T.p]

abbrev ℓ := (T.s 0).ell

def belt : Zone.Belt where
  ℓ := T.ℓ
  r := T.M.r
  m := T.cost
  H := T.M.H
  D := T.M.D
  margin :=
    { pos := (T.sound zero_mem_delta).ell_pos
      price := (T.sound zero_mem_delta).ell
      nonneg := by rarith [T.cost_range]
      small := by rarith [T.cost_range, T.M.losses T.p, T.good.ledger]
      margin := by rarith [T.cost_range, T.M.losses T.p, T.good.ledger] }
  ledger := by price [T.cost_range, T.M.losses T.p, T.good.ledger]

end

section
variable (T)

/-- Price of one longitude derivative on the base. -/
abbrev gentle := T.M.sig - T.M.m T.M.r * c 12

/-- Step size exponent for frequencies, times. -/
abbrev stride := T.M.a * c 16

theorem costs :
    0 ≤ T.m ∧ T.gentle ≤ T.M.sig ∧
    1000 * (T.M.sig - T.gentle) ≤ T.cost ∧ 10 ^ 12 * T.m ≤ T.cost ∧
    1000 * T.cost ≤ floss T.cost ∧ 10 * floss T.cost ≤ T.M.fee T.p ∧
    T.M.fee T.p ≤ T.stride ∧ 0 < T.stride ∧ 1000 * T.stride ≤ T.M.H := by
  obtain ⟨m, cst, f, e⟩ := T.cost_range
  refine ⟨m, ?_, ?_, cst, f, e, ?_⟩
  · unfold gentle
    price [T.M.m_cost T.M.r]
  · unfold gentle cost
    price [T.M.m_min T.p, m]
  · unfold stride Meter.fee
    price [T.M.m_cost T.p, T.M.a_cost]

theorem width_w (w : Word) (t : K := 0) :
    T.M.r ≤ (T.v t).ew w ∧ (T.v t).ew w ≤ (T.v t).pw w ∧
    (T.v t).pw w ≤ T.M.r + 2 * T.m ∧ T.p ≤ (T.v t).pw w := by
  simp only [Venue.ew, Venue.pw, v, Seat.venue]
  split
  · have h := le_trans (le_max_left _ _) (T.good.span T.width)
    exact ⟨le_rfl, T.width.1, h, le_rfl⟩
  · exact ⟨T.good.sat.1, le_max_right .., T.good.span T.width, le_max_left ..⟩

end

theorem width_i (T : Tour) (i : Clr) (t : K := 0) :
    T.M.r ≤ (T.v t).ec i ∧ (T.v t).ec i ≤ (T.v t).pc i ∧
    (T.v t).pc i ≤ T.M.r + 2 * T.m ∧ T.p ≤ (T.v t).pc i :=
  T.width_w _ t

theorem On.width_p (h : T.On P) (t : K := 0) : P.p = (T.v t).pw P.w := by cases h <;> rfl
theorem On.width_e (h : T.On P) (t : K := 0) : P.e = (T.v t).ew P.w := by cases h <;> rfl

theorem On.width (h : T.On P) :
    T.M.r ≤ P.e ∧ P.e ≤ P.p ∧ P.p ≤ T.M.r + 2 * T.m ∧ T.p ≤ P.p := by
  rw [h.width_p, h.width_e]
  exact T.width_w _

/-- Any supporting-color frequency can use the label bandwidth:
the label would also be satellite-charged. -/
theorem On.wider (h : T.On P) (hi : P.w i ≠ 0) (t : K := 0) :
    (T.v t).pc i ≤ P.p := by
  rw [h.width_p t, Venue.pc]
  unfold Venue.pw
  split
  · exact (T.width_w P.w t).2.2.2
  · next h =>
      obtain rfl := car_support h
      rw [ite_eq_right hi]

/-! ## Geometry of the lines -/

variable {t : K}

section
variable (T) (ht : t ∈ delta)
include ht

theorem ell_eq : (T.s t).ell = T.ℓ := congrArg Prod.fst (T.fixed ht).1
theorem β_eq : (T.s t).β = (T.s 0).β := congrArg (·.2.1) (T.fixed ht).1
theorem flag_eq : (T.s t).flag = (T.s 0).flag := congrArg (·.2.2.1) (T.fixed ht).1
theorem sign_eq : (T.s t).sign = (T.s 0).sign := congrArg (·.2.2.2.1) (T.fixed ht).1

theorem active_iff : (T.s t).Active i ↔ T.Active i := by
  rw [Menu.Active, T.flag_eq ht]; rfl

theorem pure_iff : (T.s t).board.Pure w ↔ (T.s 0).board.Pure w := by
  simp only [Canopy.Pure, Seat.board, Menu.can, T.flag_eq ht]

theorem shot_iff : (T.s t).board.Shot w ↔ (T.s 0).board.Shot w := by
  simp only [Canopy.Shot, Canopy.Uses, Seat.board, Menu.can, T.flag_eq ht]

theorem basic : (T.s t).board.Basic T.M.primary :=
  (T.sound ht).valid.basic

theorem exact_β (hi : T.Active i) : ExactPrice 0 ((T.s t).β i) := by
  have h : ExactPrice 0 |(T.s t).β i| := (T.basic ht).b_price ((T.active_iff ht).mpr hi)
  zprice [h]

theorem line_valid (hi : T.Active i) : ((T.s t).line i).Valid :=
  ⟨(T.basic ht).τ_price ((T.active_iff ht).mpr hi), T.exact_β ht hi⟩

theorem line_pair {j} (hi : T.Active i) (hj : T.Active j) :
    ((T.s t).line i).With ((T.s t).line j) ∧
    ((T.s t).line i = (T.s t).line j ↔ (T.s 0).flag i = (T.s 0).flag j) := by
  rw [← T.flag_eq ht]
  let C := (T.s t).board
  have hi' : C.flag i ≠ 0 := (T.active_iff ht).mpr hi
  have hj' : C.flag j ≠ 0 := (T.active_iff ht).mpr hj
  have bi : C.impact i = _ := (T.sound ht).beta hi'
  have bj : C.impact j = _ := (T.sound ht).beta hj'
  by_cases h : |C.flag i| = |C.flag j|
  · obtain ⟨e, u⟩ : _ ∧ C.b i = C.b j := (T.basic ht).chamber hi' h
    by_cases v : C.flag i = C.flag j
    · have l : (T.s t).line i = (T.s t).line j := by
        refine Line.ext rfl e (bi.symm.trans (Eq.trans ?_ bj))
        rw [Canopy.impact, Canopy.impact, v, u]
      exact ⟨⟨rfl, .inl l⟩, iff_of_true l v⟩
    have q := (abs_eq_abs.mp h).resolve_left v
    have l : (T.s t).β i = -(T.s t).β j := by
      rw [← bi, ← bj, Canopy.impact, Canopy.impact, u, q]
      rcases lt_or_gt_of_ne hj' with k | k
      · simp [k, k.not_gt]
      · simp [k, k.not_gt]
    refine ⟨⟨rfl, .inr (.inl ⟨e, l⟩)⟩, iff_of_false (fun he => ?_) v⟩
    exact (T.exact_β ht hj).ne_zero (neg_eq_self.mp (l.symm.trans (congrArg Line.β he)))
  have prim : T.M.primary = true := by
    cases hp : T.M.primary
    · exact (h ((T.basic ht).one_chamber hp _ _ hi' hj')).elim
    · rfl
  have d := (T.basic ht).τ_apart prim _ _ hi' hj' h
  exact ⟨⟨rfl, .inr (.inr d)⟩, iff_of_false
    (fun e => d.ne_zero (sub_eq_zero.mpr (congrArg Line.τ e)))
    (fun e => h (congrArg abs e))⟩

end

namespace On

variable (h : T.On P)
include h

theorem support : ∃ i, P.w i ≠ 0 :=
  h.cast.1.1.2.imp fun _ hi => hi.1

theorem active (hi : P.w i ≠ 0) : T.Active i := (h.cast.1.1.uses hi).2.1

theorem line (ht : t ∈ delta) (hi : P.w i ≠ 0) :
    P.L t = (T.s t).line i := by
  have ne := h.cast.1.1.ne_zero
  have agree {j} (hj : P.w j ≠ 0) : (T.s t).line j = (T.s t).line i :=
    (T.line_pair ht (h.active hj) (h.active hi)).2.mpr (h.cast.2 j i hj hi)
  cases h with
  | car _ =>
    obtain rfl := car_support hi
    rfl
  | harm _ _ =>
    exact Line.ext rfl
      (Canopy.avg_eq _ _ ne (fun _ hj => congrArg Line.τ (agree hj)))
      (Canopy.avg_eq _ _ ne (fun _ hj => congrArg Line.β (agree hj)))

theorem valid (ht : t ∈ delta) : (P.L t).Valid := by
  obtain ⟨i, hi⟩ := h.support
  rw [h.line ht hi]
  exact T.line_valid ht (h.active hi)

theorem β_eq (ht : t ∈ delta) : (P.L t).β = (P.L 0).β := by
  obtain ⟨i, hi⟩ := h.support
  rw [h.line ht hi, h.line zero_mem_delta hi]
  exact congrFun (T.β_eq ht) i

theorem pair (k : T.On Q) (ht : t ∈ delta) : (P.L t).With (Q.L t) := by
  obtain ⟨i, hi⟩ := h.support
  obtain ⟨j, hj⟩ := k.support
  rw [h.line ht hi, k.line ht hj]
  exact (T.line_pair ht (h.active hi) (k.active hj)).1

theorem agree (k : T.On Q) (ht : t ∈ delta) : P.L t = Q.L t ↔ P.L 0 = Q.L 0 := by
  obtain ⟨i, hi⟩ := h.support
  obtain ⟨j, hj⟩ := k.support
  rw [h.line ht hi, k.line ht hj, h.line zero_mem_delta hi, k.line zero_mem_delta hj]
  rw [(T.line_pair ht (h.active hi) (k.active hj)).2,
    (T.line_pair zero_mem_delta (h.active hi) (k.active hj)).2]

theorem sum_ne (k : T.On Q) : P.w + Q.w ≠ 0 := by
  intro e
  have hp : 0 < (T.s 0).board.F (P.w + Q.w) 0 := by
    simpa only [Canopy.F, Pi.add_apply, add_mul, Finset.sum_add_distrib] using
      add_pos h.cast.1.2 k.cast.1.2
  rw [e] at hp
  simp [Canopy.F] at hp

theorem line_balance {R S} (k : T.On Q) (m : T.On R) (n : T.On S)
    (eq : P.w + Q.w = R.w + S.w) (ne : P.w ≠ R.w) :
    (Q.L 0 = P.L 0 ∧ R.L 0 = P.L 0 ∧ S.L 0 = P.L 0) ∨
    (P.w = S.w ∧ Q.w = R.w ∧ P.L 0 ≠ Q.L 0) := by
  let p (X : Rail) := if X.L 0 = P.L 0 then X.w else 0
  have aux {X} (x : T.On X) (i) :
      p X i = if (T.s 0).line i = P.L 0 then X.w i else 0 := by
    by_cases hi : X.w i = 0
    · simp [p, apply_ite (fun f : Word => f i), hi]
    rw [← x.line zero_mem_delta hi]
    unfold p; split <;> rfl
  have e : p P + p Q = p R + p S := by
    funext i
    rw [Pi.add_apply, Pi.add_apply, aux h, aux k, aux m, aux n]
    split
    · exact congrFun eq i
    · rfl
  simp only [p, ↓reduceIte] at e
  split_ifs at e with x y z <;> try simp only [zero_add, add_zero] at e
  · exact .inl ⟨x, y, z⟩
  · exact (n.cast.1.1.ne_zero (by simpa using eq.symm.trans e)).elim
  · exact (m.cast.1.1.ne_zero (by simpa using eq.symm.trans e)).elim
  · exact (h.sum_ne k e).elim
  · exact (k.cast.1.1.ne_zero (by simpa using eq.trans e.symm)).elim
  · exact (ne e).elim
  · rw [e, add_comm R.w] at eq
    exact .inr ⟨e, add_left_cancel eq, Ne.symm x⟩
  · exact (h.cast.1.1.ne_zero e).elim

end On

/-! ## Separation -/

/-- Frequency combination (on helicity averages). -/
def mix (w : Word) (v : Clr → Chirps) :=
  ∑ i, (w i / 2) • (v i 0 + v i 1)

theorem mix_add (u v : Word) (x : Clr → Chirps) :
    mix (u + v) x = mix u x + mix v x := by
  simp only [mix, Pi.add_apply, add_div, add_smul, Finset.sum_add_distrib]

theorem mix_sub_price {p} {u v : Clr → Chirps} (h : Short w) (d : Price p (u - v)) :
    Price p (mix w u - mix w v) := by
  unfold mix
  rw [← Finset.sum_sub_distrib]
  refine .sum fun i _ => ?_
  rw [← smul_sub, add_sub_add_comm]
  have a : Price 0 (w i / 2) := by zprice [h.price i]
  exact (a.smul (Price.add (d i 0) (d i 1))).mono (by rw [zero_add])

theorem mix_can (T : Tour) (ht : t ∈ delta) (w : Word) (x : Vars) (ψ) :
    mix w x.f ψ = (T.s t).ell ^ 2 * ((T.s t).can x).F w ψ := by
  rw [mix, Finset.sum_apply, Canopy.F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Menu.can]
  field_simp [(T.sound ht).ell.ne_zero]

theorem On.mix (h : T.On P) (ht : t ∈ delta) : P.shared t = mix P.w (T.x t).f := by
  funext ψ
  rw [T.mix_can ht]
  cases h with
  | car hi =>
    rw [← T.mix_can ht]
    rename_i i
    show ((T.x t).f i 0 ψ + (T.x t).f i 1 ψ) / 2 = mix (Stem.car i) _ _
    rw [mix, Finset.sum_eq_single i]
    · simp [Stem.car]
      ring
    · intro j _ h
      simp [Stem.car, Pi.single_eq_of_ne h]
    · simp
  | harm _ _ =>
    exact add_self_div_two _

theorem On.balance {R S} (h : T.On P) (k : T.On Q) (m : T.On R) (n : T.On S)
    (eq : P.w + Q.w = R.w + S.w)
    (ht : t ∈ delta) (a : Q.L t = P.L t) (b : R.L t = P.L t) (c : S.L t = P.L t) :
    P.common t + Q.common t = R.common t + S.common t := by
  unfold Rail.common
  rw [a, b, c, h.mix ht, k.mix ht, m.mix ht, n.mix ht,
    ← smul_add, ← smul_add, ← mix_add, ← mix_add, eq]

section
variable [Echo.Rays.RowSeparation] (T) (ht : t ∈ delta)
include ht

theorem mix_gap {u v}
    (h : (T.s t).board.Shot u) (k : (T.s t).board.Shot v) (ne : u ≠ v) (ψ) :
    Low 0 (mix u (T.s t).base.f ψ - mix v (T.s t).base.f ψ) := by
  have scale i (hi : (T.s t).board.flag i ≠ 0) :
      Low (-2 * T.M.r) ((T.s t).board.f i 0) := by
    refine ((T.sound ht).scales i hi).low.mono ?_
    change -2 * (T.v t).ec i ≤ _
    rarith [T.width_i i t]
  have gap := Echo.Rays.RowSeparation.gap (e₁ := false) (e₂ := false)
    (T.sound ht).valid scale h k ne (by simp) (by simp) ψ
  rw [T.mix_can ht, T.mix_can ht, ← mul_sub]
  exact (((T.sound ht).ell.pow 2).low.mul gap).mono (by push_cast; rarith [])

theorem mix_low (h : (T.s t).board.Shot w) (ψ) :
    Low 0 (mix w (T.s t).base.f ψ) := by
  have ne : -w ≠ w := fun e => h.ne_zero (neg_eq_self.mp e)
  have gap := T.mix_gap ht h h.neg ne.symm ψ
  have e : mix (-w) (T.s t).base.f = -mix w (T.s t).base.f := by
    simp only [mix, Pi.neg_apply, neg_div, neg_smul, Finset.sum_neg_distrib]
  rw [e, Pi.neg_apply, sub_neg_eq_add, ← two_mul] at gap
  zprice [gap]

theorem positive_iff : (T.s t).board.Positive w ↔ (T.s 0).board.Positive w := by
  unfold Canopy.Positive
  rw [← T.shot_iff ht]
  refine and_congr_right fun h => ?_
  have pos {a} (ha : a ∈ delta) :
      0 < (T.s a).board.F w 0 ↔ 0 < mix w (T.s a).base.f 0 := by
    rw [T.mix_can ha, mul_pos_iff_of_pos_left (pow_pos (T.sound ha).ell_pos 2)]
    rfl
  rw [pos ht, pos zero_mem_delta]
  have d : Price T.stride (mix w (T.s t).base.f 0 - mix w (T.s 0).base.f 0) :=
    mix_sub_price h.1 (T.step ht).2.2.1 0
  have p : 0 < T.stride := by rarith [T.costs]
  zprice +sign [p, d, T.mix_low ht h 0]

variable {T}

theorem On.positive (h : T.On P) : (T.s t).board.Positive P.w :=
  (T.positive_iff ht).mpr h.cast.1

theorem On.gap (h : T.On P) (k : T.On Q) (ne : P.w ≠ Q.w) (ψ) :
    Low 0 (P.shared t ψ - Q.shared t ψ) := by
  have g := T.mix_gap ht (h.positive ht).1 (k.positive ht).1 ne ψ
  have s : Price 0.97 ((T.x t).f - (T.s t).base.f) := by
    show Price _ ((T.s t).base.f + (T.z t).f - _)
    simpa using (T.stop ht).visit.fsmall
  rw [h.mix ht, k.mix ht]
  have d : Price 0.97
      ((Tour.mix P.w (T.x t).f ψ - Tour.mix Q.w (T.x t).f ψ) -
       (Tour.mix P.w (T.s t).base.f ψ - Tour.mix Q.w (T.s t).base.f ψ)) := by
    rw [sub_sub_sub_comm]
    exact (mix_sub_price h.short s ψ).sub (mix_sub_price k.short s ψ)
  zprice [d, g]

end

theorem On.pure (h : T.On P) (ht : t ∈ delta) : (T.s t).board.Pure P.w :=
  (T.pure_iff ht).mpr h.cast.2

theorem On.shared_eq (h : T.On P) (ht : t ∈ delta) :
    P.shared t = ((T.s t).bowlH (T.x t) P.w).f := by
  rw [h.mix ht]
  exact funext (T.mix_can ht _ _)

section
variable [Through] [CoverTheory] [Echo.Rays.RowSeparation]

theorem On.shared_freq (h : T.On P) (ht : t ∈ delta) (ψ) :
    0 < P.shared t ψ ∧ ExactPrice (2 * T.M.r - 2 * P.e) (P.shared t ψ) := by
  rw [h.shared_eq ht, h.width_e t]
  exact (T.view ht).freqH (h.positive ht) ψ

theorem On.freq (h : T.On P) (ht : t ∈ delta) (j ψ) :
    0 < P.f j t ψ ∧ ExactPrice (2 * T.M.r - 2 * P.e) (P.f j t ψ) := by
  have g := (T.view ht).freqH (h.positive ht) ψ
  cases h with
  | car hi => exact (T.view ht).freq ((T.active_iff ht).mpr hi) j ψ
  | harm _ _ => exact g

end

/-! ## Kinematics -/

structure Skims (T : Tour) (p : ℝ) (f : K → K → K) : Prop where
  ribbon {t : K} : t ∈ delta → Ribbon p (f t)
  slow {t : K} : t ∈ delta → Speed T.gentle (f t)
  step {t : K} : t ∈ delta → Price T.stride (f t - f 0)
  speed {t : K} : t ∈ delta → Speed T.stride (f t - f 0)
  arc : Arc f

namespace Skims

variable {p p' : ℝ} {f g : K → K → K}

theorem mono (h : T.Skims p f) (hp : p ≤ p') : T.Skims p' f :=
  { h with ribbon ht := (h.ribbon ht).mono hp }

theorem congr (h : T.Skims p f) (e : Set.EqOn f g delta) : T.Skims p g where
  ribbon ht := e ht ▸ h.ribbon ht
  slow ht := e ht ▸ h.slow ht
  step ht := by rw [← e ht, ← e zero_mem_delta]; exact h.step ht
  speed ht := by rw [← e ht, ← e zero_mem_delta]; exact h.speed ht
  arc := h.arc.congr e

theorem zero : T.Skims p 0 where
  ribbon _ := .zero
  slow _ := .zero
  step _ := by simp
  speed _ := by simpa using Speed.zero
  arc := .const _

theorem add (h : T.Skims p f) (k : T.Skims p g) : T.Skims p (f + g) where
  ribbon ht := (h.ribbon ht).add (k.ribbon ht)
  slow ht := (h.slow ht).add (k.slow ht)
  step ht := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact (h.step ht).add (k.step ht)
  speed ht := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact (h.speed ht).add (k.speed ht)
  arc := fun ψ => (h.arc ψ).add (k.arc ψ)

theorem smul (h : T.Skims p f) {a : K} (ha : Price 0 a) : T.Skims p (a • f) where
  ribbon ht := (Ribbon.const a).smul (h.ribbon ht)
  slow ht := by simpa using (h.slow ht).smul ha
  step ht := by simpa [smul_sub] using ha.smul (h.step ht)
  speed ht := by simpa [smul_sub] using (h.speed ht).smul ha
  arc := fun ψ => (Arc.const a).smul (h.arc ψ)

theorem sum {ι : Type} {s : Finset ι} {f : ι → K → K → K}
    (h : ∀ i ∈ s, T.Skims p (f i)) : T.Skims p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Skims

theorem base_pc (T : Tour) (i : Clr) (t) :
    ((T.s t).venue T.M.r T.M.sat T.M.r).pc i ≤ (T.v 0).pc i := by
  simp only [Venue.pc, Venue.pw, Seat.venue, v]
  split
  · exact T.width.1
  · exact max_le_max T.width.1 le_rfl

section
variable [ArcTheory]

theorem skims_base (T : Tour) (i j) :
    T.Skims ((T.v 0).pc i) (fun t => (T.s t).base.f i j) := by
  have slow {t} (ht : t ∈ delta) : Speed T.gentle ((T.s t).base.f i j) :=
    ⟨fun ψ => HolAt.hasDifZ ⟨_, (((T.sound ht).shape.f i).ribbon j).hol ψ⟩ _,
      fun ψ => ((T.sturdy ht).slow i j ψ).2.1⟩
  exact
    { ribbon ht := (((T.sound ht).shape.f i).ribbon j).mono (T.base_pc i _)
      slow := slow
      step ht := (T.step ht).2.2.1 i j
      speed ht :=
        { hasDifZ := ((slow ht).sub (slow zero_mem_delta)).hasDifZ
          price ψ := by
            have d := ((slow ht).hasDifZ ψ).sub ((slow zero_mem_delta).hasDifZ ψ)
            exact d.difZ.symm ▸ (T.step ht).2.2.2.2 i j ψ }
      arc := T.arc_base.2.1 i j }

theorem skims_f (T : Tour) (i j) :
    T.Skims ((T.v 0).pc i) (fun t => (T.x t).f i j) :=
  (T.skims_base i j).add (g := fun t => (T.z t).f i j)
    { ribbon ht := ((T.fit ht).f i).ribbon j
      slow ht := ((T.ball ht).bright.df i j).mono (by rarith [T.good.ledger, T.costs])
      step ht :=
        (((T.ball ht).light.f i j).sub ((T.ball zero_mem_delta).light.f i j)).mono
          (by rarith [T.good.ledger, T.costs])
      speed ht :=
        (((T.ball ht).bright.df i j).sub ((T.ball zero_mem_delta).bright.df i j)).mono
          (by rarith [T.good.ledger, T.costs])
      arc := T.arc_z.2.1 i j }

namespace On
variable (h : T.On P)
include h

theorem skims_shared : T.Skims P.p P.shared := by
  let f i j t := (T.x t).f i j
  have aux i : T.Skims P.p ((P.w i / 2) • (f i 0 + f i 1)) := by
    by_cases hi : P.w i = 0
    · rw [hi, zero_div, zero_smul]
      exact .zero
    · exact (((T.skims_f i 0).add (T.skims_f i 1)).mono (h.wider hi)).smul
        (by zprice [h.short.price i])
  refine (Skims.sum (s := Finset.univ) (fun i _ => aux i)).congr (fun t ht => ?_)
  rw [Finset.sum_apply, h.mix ht]
  rfl

theorem skims_f (j) : T.Skims P.p (P.f j) := by
  have s := h.skims_shared
  cases h with
  | car hi => exact T.skims_f _ _
  | harm hh hw =>
    refine s.congr (fun _ _ => funext fun _ => ?_)
    exact add_self_div_two _

theorem skims_g (j) : T.Skims P.p (P.g j) :=
  ((h.skims_f j).smul (h.valid zero_mem_delta).radius.price).congr fun _ ht => by
    rw [Pi.smul_apply, ← h.β_eq ht]; rfl

theorem skims_common : T.Skims P.p P.common :=
  (h.skims_shared.smul (h.valid zero_mem_delta).radius.price).congr fun _ ht => by
    rw [Pi.smul_apply, ← h.β_eq ht]; rfl

end On

end

namespace On
variable (h : T.On P)
include h

theorem frm_eq (ht : t ∈ delta) : (P.L t).frm = (P.L 0).frm := by
  obtain ⟨i, hi⟩ := h.support
  rw [h.line ht hi, h.line zero_mem_delta hi]
  exact (T.fixed ht).2.1

theorem time (ht : t ∈ delta) : Price T.stride ((P.L t).τ - (P.L 0).τ) := by
  obtain ⟨i, hi⟩ := h.support
  rw [h.line ht hi, h.line zero_mem_delta hi]
  exact (T.step ht).1 i

theorem arc_L : Arc P.L := by
  obtain ⟨i, hi⟩ := h.support
  exact ⟨(Arc.const _).congr fun _ ht => (h.frm_eq ht).symm,
    (T.arc_times i).congr fun _ ht => by rw [h.line ht hi]; rfl,
    (Arc.const _).congr fun _ ht => (h.β_eq ht).symm⟩

theorem glide {f : K → K → K}
    (sk : T.Skims P.p (fun t => (P.L t).β • f t))
    (wn : ∀ t ∈ delta, Wind T.ℓ ((P.L t).β • f t))
    (fq : ∀ t ∈ delta, ∀ ψ, 0 < f t ψ ∧ ExactPrice (2 * T.M.r - 2 * P.e) (f t ψ)) :
    Zone.Gliding T.belt P.L (fun t => (P.L t).β • f t) := by
  have cost : floss T.belt.m ≤ T.stride := by
    show floss T.cost ≤ _
    rarith [T.costs]
  constructor
  · intro t ht
    have speed : -T.cost ≤ T.gentle := by rarith [T.good.ledger, T.costs]
    have width : P.p ≤ T.M.r + T.cost := by rarith [h.width, T.costs]
    refine ⟨h.valid ht, (sk.ribbon ht).mono width, wn t ht,
      fun ψ => ((sk.slow ht).price ψ).mono speed, fun ψ => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (h.valid ht).radius.ne_zero]
    show Freq T.cost _
    obtain ⟨pos, pr⟩ := fq t ht ψ
    exact ⟨pos, pr.price.mono (by rarith [h.width, T.costs]),
      pr.low.mono (by rarith [h.width, T.costs])⟩
  · exact
      { arc := ⟨h.arc_L, fun _ _ => rfl, sk.arc, Arc.const _⟩
        frame _ ht := by simp [h.frm_eq ht]
        rad _ ht := by simp [h.β_eq ht]
        time _ ht := (h.time ht).mono cost
        slope _ ht := (sk.step ht).mono cost
        lip _ ht ψ := ((sk.speed ht).price ψ).mono cost }

variable [Through] [CoverTheory] [Echo.Rays.RowSeparation]

theorem winding (ht : t ∈ delta) (j) :
    integralZ circleZ (P.g j t) / T.ℓ ^ 2 = (T.s t).wind (T.s t).base ⬝ᵥ P.w := by
  rw [← T.ell_eq ht]
  have d := (T.view ht).windH (h.positive ht) (h.pure ht) j
  cases h with
  | @car i _ =>
    show _ = _ ⬝ᵥ Stem.car i
    simp [Stem.car]
    exact (T.view ht).wind i j
  | harm _ _ => exact d

theorem wind (ht : t ∈ delta) (j) : Wind T.ℓ (P.g j t) := by
  rw [Wind, h.winding ht, dotProduct]
  refine Finset.sum_induction _ _ (fun _ _ => IntK.add) IntK.zero (fun i _ => ?_)
  have a := (T.sound ht).wind_even i
  apply IntK.mul _ (h.short.int i)
  simpa using a.add a

theorem common_int (ht : t ∈ delta) (j) :
    integralZ circleZ (P.common t) = integralZ circleZ (P.g j t) := by
  have e (k) : integralZ circleZ (P.g k t) = integralZ circleZ (P.g j t) := by
    have n : T.ℓ ^ 2 ≠ 0 := pow_ne_zero _ T.belt.margin.price.ne_zero
    exact (div_left_inj' n).mp ((h.winding ht k).trans (h.winding ht j).symm)
  have g : P.common t = fun ψ => (2 : K)⁻¹ • (P.g 0 t ψ + P.g 1 t ψ) := by
    funext ψ
    rw [Rail.common, Pi.smul_apply, Rail.shared]
    simp only [Rail.g, Rail.L, Rail.f, Duo.g, smul_eq_mul]
    ring
  rw [g, integralZ_smul, integralZ_add, e 0, e 1, smul_eq_mul]
  ring

variable [ArcTheory]

theorem glides (j) : Zone.Gliding T.belt P.L (P.g j) :=
  h.glide (f := P.f j) (h.skims_g j) (fun _ ht => h.wind ht j)
    (fun _ ht => h.freq ht j)

theorem glides_common : Zone.Gliding T.belt P.L P.common := by
  refine h.glide (f := P.shared) h.skims_common (fun t ht => ?_) (fun _ => h.shared_freq)
  show Wind _ (P.common t)
  rw [Wind, h.common_int ht 0]
  exact h.wind ht 0

end On

/-! ## When the lines move -/

/-- Lines are allowed to move. Then the data are constant in longitude. -/
def Sailing (T : Tour) := T.S = .whole ∧ T.M.primary = true

theorem On.stationary (h : T.On P) (hs : ¬ T.Sailing) (ht : t ∈ delta) :
    P.L t = P.L 0 := by
  refine Line.ext (h.frm_eq ht) ?_ (h.β_eq ht)
  obtain ⟨i, hi⟩ := h.support
  rw [h.line ht hi, h.line zero_mem_delta hi]
  show (T.s t).τ i = (T.s 0).τ i
  cases hp : T.M.primary
  · rw [(T.sound ht).central hp, (T.sound zero_mem_delta).central hp]
  · rw [T.stalled (fun hw => hs ⟨hw, hp⟩) t]

namespace Sailing

theorem base (hs : T.Sailing) (ht : t ∈ delta) : (T.s t).base.Rest :=
  ((T.sturdy ht).rest hs.2).base

theorem z (hs : T.Sailing) (ht : t ∈ delta) : (T.z t).Rest :=
  T.axial hs.1 hs.2 _ ht

theorem x (hs : T.Sailing) (ht : t ∈ delta) : (T.x t).Rest := by
  have a := hs.base ht
  have b := hs.z ht
  have c := a.add b
  refine ⟨c.m, c.f, ?_, c.geo, c.harm⟩
  intro i j ψ
  simp only [Tour.x, Seat.atZ]
  rw [a.u i j ψ, b.u i j ψ]

theorem spin_zero (hs : T.Sailing) (ht : t ∈ delta) :
    helDiff (T.z t).f = 0 := by
  funext i ψ
  show (T.z t).f i 1 ψ - (T.z t).f i 0 ψ = 0
  have e : (T.z t).f i 1 (ψ + K.pi) = _ := ((T.fit ht).f i).flip 0 ψ
  rw [← e, (hs.z ht).f i 1 ψ, (hs.z ht).f i 1 (ψ + K.pi), sub_self]

theorem steady (hs : T.Sailing) (h : T.On P) (ht : t ∈ delta) (j ψ) :
    P.f j t ψ = P.f j t 0 ∧ P.U j t ψ = P.U j t 0 := by
  have b := hs.base ht
  have r := hs.x ht
  cases h with
  | @car i _ =>
    refine ⟨r.f i j ψ, ?_⟩
    show (T.s t).amp (T.x t) i j ψ = (T.s t).amp (T.x t) i j 0
    simp only [Seat.amp, Seat.tint, Menu.naked, Bowl.phys, Bowl.D, Menu.bowl,
      b.f i j ψ, b.u i j ψ, r.f i j ψ, r.m i j ψ, r.u i j ψ]
  | @harm w _ _ =>
    have e : ((T.s t).bowlH (T.x t) w).f ψ = ((T.s t).bowlH (T.x t) w).f 0 := by
      simp only [Menu.bowlH, Canopy.F, Menu.can, r.f _ _ ψ]
    refine ⟨e, ?_⟩
    show (T.s t).ampH (T.x t) w j ψ = (T.s t).ampH (T.x t) w j 0
    simp only [Menu.ampH, Pi.smul_apply, Bowl.phys, Bowl.D, e, r.harm, Pi.zero_apply]

end Sailing

/-! ## Using a shared stamp -/

end Tour

def Rail.split (P : Rail) (j : Fin 2) (t : K) := P.g j t - P.common t

namespace Tour

variable {T : Tour} {P : Rail} {t : K}

namespace On
variable (h : T.On P)
include h

theorem split_formula (j : Fin 2) : ∃ i a, Price 0 (a : K) ∧
    ∀ t ∈ delta, P.split j t = a • helDiff (T.z t).f i := by
  cases h with
  | @car i hi =>
    let s : K := if j = 0 then -1 else 1
    have ps : Price 0 s := by unfold s; split <;> zprice []
    refine ⟨i, s * (T.s 0).β i / 2, by zprice [ps, T.exact_β zero_mem_delta hi], ?_⟩
    intro t ht
    funext ψ
    simp only [Rail.split, Rail.g, Rail.common, Rail.shared, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Rail.L, Rail.f, Duo.g, Tour.car, x, Menu.line, Seat.atZ, Vars.add_f,
      Pi.add_apply, helDiff, T.β_eq ht]
    have same := ((T.sound ht).twin i).2.1
    unfold s
    fin_cases j <;> simp [same] <;> ring
  | @harm w _ _ =>
    refine ⟨0, 0, .zero, fun t _ => ?_⟩
    rw [zero_smul, Rail.split, sub_eq_zero]
    funext ψ
    simp [Rail.g, Rail.common, Rail.shared, Rail.f, Rail.L, Tour.harm, Duo.g]

theorem split_price (ht : t ∈ delta) (j) :
    Price (2 * T.M.r - 7 * T.M.H) (P.split j t) := by
  obtain ⟨i, a, pa, e⟩ := h.split_formula j
  rw [e t ht]
  exact (pa.smul ((T.ball ht).spin_f i)).mono (by rarith [T.good.ledger])

theorem split_zero (hs : T.Sailing) (ht : t ∈ delta) (j) : P.split j t = 0 := by
  obtain ⟨i, a, pa, e⟩ := h.split_formula j
  rw [e t ht, hs.spin_zero ht, Pi.zero_apply, smul_zero]

theorem split_step (hw : T.S = .whole) (ht : t ∈ delta) (j) :
    Price (2 * T.M.r) (P.split j t - P.split j 0) := by
  cases hp : T.M.primary
  · obtain ⟨i, a, pa, e⟩ := h.split_formula j
    rw [e t ht, e 0 zero_mem_delta, ← smul_sub]
    have d := (T.small hw hp t ht).spin_f
    rw [Vars.sub_f, helDiff_sub] at d
    exact (pa.smul (d i)).mono (by rarith [T.good.ledger])
  · rw [h.split_zero ⟨hw, hp⟩ ht, h.split_zero ⟨hw, hp⟩ zero_mem_delta, sub_self]
    exact .zero

variable [ArcTheory]

theorem split_arc (j) : Arc (P.split j) :=
  fun ψ => ((h.skims_g j).arc ψ).sub (h.skims_common.arc ψ)

theorem split_ribbon (ht : t ∈ delta) (j) : Ribbon P.p (P.split j t) :=
  ((h.skims_g j).ribbon ht).sub (h.skims_common.ribbon ht)

theorem split_focus (ht : t ∈ delta) (j) :
    Price (2 * T.M.r) (P.split j (Zone.focus T.S * t) - P.split j 0) := by
  cases hw : T.S
  · rw [Zone.focus, one_mul]
    exact h.split_step hw ht j
  · rw [Zone.focus]
    have b : BoundArc _ (P.split j) := ⟨h.split_arc j, fun _ ha => h.split_price ha j⟩
    have p : Price 0.01 (mon 0.01 * t) := by
      simpa using (Price.mon 0.01).mul (High.price ht)
    exact (b.price_sub (p.high (by norm_num)) zero_mem_delta
      (by simpa using p : Price 0.01 _)).mono (by price [T.good.ledger])

variable [Through] [CoverTheory] [Echo.Rays.RowSeparation]

omit [ArcTheory] in
theorem split_mean (ht : t ∈ delta) (j) : integralZ circleZ (P.split j t) = 0 :=
  (integralZ_sub ..).trans (sub_eq_zero.mpr (h.common_int ht j).symm)

omit [ArcTheory] in
theorem split_wind (ht : t ∈ delta) (j) : Wind T.ℓ (P.split j t) := by
  rw [Wind, h.split_mean ht, zero_div]; exact .zero

variable [RibbonTheory]

theorem stamp_split (ht : t ∈ delta) (j) :
    Ribbon P.p (stamp T.ℓ (P.split j t)) := by
  refine RibbonTheory.stamp_ribbon (h.split_ribbon ht j) (h.split_wind ht j) (fun ψ => ?_)
  have ell : ExactPrice T.M.r T.ℓ := T.belt.margin.price
  exact ((h.split_price ht j ψ).div (ell.pow 2).low).mono
    (by push_cast; rarith [T.good.ledger, h.width])

theorem arc_stamp_split (j) : Arc fun t => stamp T.ℓ (P.split j (Zone.focus T.S * t)) := by
  have f : Price 0 (Zone.focus T.S) := by
    unfold Zone.focus
    split
    · exact .one
    · exact (Price.mon _).mono (by norm_num)
  have d : Set.MapsTo (Zone.focus T.S * ·) delta delta := by
    intro t ht
    show High 0 _
    simpa using f.mul_high ht
  refine RibbonTheory.arc_stamp (fun _ ht => h.split_ribbon (d ht) j) ?_
    (fun _ ht => h.split_wind (d ht) j) ?_
  · exact fun ψ => (h.split_arc j ψ).comp ((Arc.const _).mul .id) d
  · intro t ht ψ
    dsimp only
    rw [mul_zero]
    have ell : ExactPrice T.M.r T.ℓ := T.belt.margin.price
    exact ((h.split_focus ht j ψ).div (ell.pow 2).low).mono (by push_cast; rw [sub_self])

end On

end Tour
end

/-! ## Radiation at a sample -/

namespace Duo
variable [Zoom] (d : Duo) (ℓ : K)

def write (v : Sheets) := d.L.render ℓ d.g v
def wave := d.write ℓ d.U
def read (j : Fin 2) (a : Rad) := d.L.unpackOne ℓ j (d.g j) a

/-- Current coordinates. -/
def raw (j : Fin 2) (a : Rad) := ℓ ^ 2 • d.read ℓ j a

theorem write_single (j) (v) :
    d.write ℓ (Pi.single j v) = d.L.packOne ℓ j (d.g j) v := by
  rw [write, Line.render, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, Line.packOne_zero]
  · simp

structure Ready (row : RayRow) (p r e : ℝ) : Prop where
  tune : TunedPair row p r e ℓ d.L d.g
  amp (j) : CutWeb p r e (d.U j)

namespace Ready

variable [Kinematics] {d ℓ} {row : RayRow} {p r e : ℝ} (h : d.Ready ℓ row p r e)
  {a : Rad} {v : Sheets}
include h

theorem wave : Tube p row (d.wave ℓ) := h.tune.render_tube h.amp
theorem read (ha : Tube p row a) (j) : CutWeb p r e (d.read ℓ j a) :=
  (h.tune j).unpackOne_web j ha
theorem read_write (hv : ∀ j, CutWeb p r e (v j)) (j) : d.read ℓ j (d.write ℓ v) = v j :=
  congrFun (h.tune.recover_render hv) j
theorem read_wave (j) : d.read ℓ j (d.wave ℓ) = d.U j := h.read_write h.amp j

theorem raw (ha : Tube p row a) (j) : CutWeb p r e (d.raw ℓ j a) :=
  (h.read ha j).const_smul (ℓ ^ 2)

/-- Pairing against a current. -/
theorem nip (ha : Tube p row a) (hv : ∀ j, CutWeb p r e (v j)) :
    kip2 (d.write ℓ v) a = ∑ j, Zone.circleIP (v j) (d.raw ℓ j a) := by
  let w j := d.read ℓ j a
  have e : d.L.render ℓ d.g w = a := h.tune.render_recover ha
  have k := h.tune.render_kip2 hv (v := w) (h.read ha)
  rw [e, Finset.smul_sum] at k
  rw [Duo.write, k]
  simp only [Zone.circleIP, Duo.raw, Pi.smul_apply, kip2_real_right, integralZ_smul, w]

theorem nip_one (ha : Tube p row a) (j) {u} (hu : CutWeb p r e u) :
    kip2 (d.L.packOne ℓ j (d.g j) u) a = Zone.circleIP u (d.raw ℓ j a) := by
  have hv i : CutWeb p r e ((Pi.single j u : Sheets) i) := by
    rw [Pi.single_apply]
    split
    · exact hu
    · exact .zero
  rw [← d.write_single, h.nip ha hv, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi]
    simp [Zone.circleIP]
  · simp
end Ready
end Duo

namespace Tour
variable [Request] [Design] [Block] [Loom] (T : Tour)

def X (t) := (T.s t).waves (T.x t)
def roof (t) := (T.s t).roof T.M.primary (T.x t)
def row (t) (P : Rail) := (T.roof t).row false P.w

abbrev weight (w) := T.belt.weight (w ∈ T.stars)

theorem weight_car {i} (hi : T.Active i) : T.weight (Stem.car i) = 0 :=
  ite_eq_left (star_car hi)

theorem weight_harm {w} (hw : Harm w) : T.weight w = 2 * T.M.r - T.M.H :=
  ite_eq_right (T.not_star hw)

abbrev Fits (t) := Sheaf.Fits (T.roof t) false T.p

abbrev tube (t) (P : Rail) := Tube P.p (T.row t P)

theorem price_harm {t} (ht : t ∈ delta) : Price (2 * T.M.r - T.M.H) (T.x t).harm := by
  show Price _ ((T.s t).base.harm + (T.z t).harm)
  rw [(T.sound ht).harm, zero_add]
  exact (T.ball ht).harm.mono (by rarith [])

variable [Through] [CoverTheory] {P : Rail} {t : K}

theorem fits (ht : t ∈ T.S.samples) : T.Fits t (T.X t) :=
  (T.window ht).waves

namespace On
variable {T} (h : T.On P)
include h

theorem cloth (ht : t ∈ delta) (j) : P.Cloth T.M.r (P.U j t) := by
  cases h with
  | car _ => exact (T.view ht).amp _ j
  | harm _ _ => exact (T.view ht).ampH _ j

theorem wave (ht : t ∈ delta) : T.X t P.w = (P.d t).wave T.ℓ := by
  rw [← T.ell_eq ht]
  cases h with
  | car _ => exact (T.view ht).waves_car _
  | harm hh _ => exact (T.view ht).waves_harm hh

theorem price_U (ht : t ∈ delta) (j) : Price (T.weight P.w) (P.U j t) := by
  cases h with
  | @car i hi =>
    rw [show (T.car i).w = Stem.car i from rfl, T.weight_car hi]
    exact (T.view ht).price_amp i j
  | @harm w hw _ =>
    rw [show (T.harm w).w = w from rfl, T.weight_harm hw]
    exact (T.view ht).price_ampH w (T.price_harm ht w) j

theorem tube (ht : t ∈ T.S.samples) {a} (ha : T.Fits t a) : T.tube t P (a P.w) := by
  unfold Tour.tube
  rw [h.width_p t]
  exact (T.window ht).tube (by simp) ha (h.pure (T.S.samples_subset ht))

theorem ready [Echo.Rays.RowSeparation] (ht : t ∈ T.S.samples) :
    (P.d t).Ready T.ℓ (T.row t P) P.p T.M.r P.e := by
  have d := T.S.samples_subset ht
  refine ⟨?_, h.cloth d⟩
  have pos := h.positive d
  have pure := h.pure d
  rw [← T.ell_eq d]
  cases h with
  | car hi => exact (T.window ht).tuned ((T.active_iff d).mpr hi)
  | harm _ _ => exact (T.window ht).tunedH pos pure
end On

variable [Echo.Rays.RowSeparation]

/-- No pure waves off-cast. -/
theorem cast_of_fits (ht : t ∈ delta) {a} (ha : T.Fits t a)
    {w} (pure : (T.s t).board.Pure w) (ne : a w ≠ 0) :
    w ∈ T.cast :=
  ⟨(T.positive_iff ht).mp (((T.view ht).positive w).mp (ha.shot ne)),
    (T.pure_iff ht).mp pure⟩

theorem off (ht : t ∈ T.S.samples) {w} (hw : w ∉ T.cast) : T.X t w = 0 := by
  by_contra ne
  have d := T.S.samples_subset ht
  exact hw (T.cast_of_fits d (T.fits ht) ((T.view d).pure ne) ne)

end Tour

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
