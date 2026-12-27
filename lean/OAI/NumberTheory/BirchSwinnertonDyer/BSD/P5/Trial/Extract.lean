module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Bootstrap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Error
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
open _root_.CategoryTheory CategoryTheory Real Filter
open P2 P3 P3.Odd P4 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound
variable {R : Realization} [R.World] {P : Primary}

structure Pairing (R : Realization) [R.World] (P : Primary) where
  law : (R.kit P).Laws
  β : ℝ
  one_le : 1 ≤ β
  ready : (R.kit P).Reach β id
  M : Mill R P
  H : ℝ
  d : ℕ
  mech : Mechanics R P H d

namespace Pairing
variable (k : Pairing R P)

lemma pos : 0 < k.β := zero_lt_one.trans_le k.one_le
lemma den_one : (1:ℝ) ≤ 16*k.d := by
  have : (1:ℝ) ≤ k.d := by exact_mod_cast k.mech.pos
  linarith
lemma den_pos : (0:ℝ) < 16*k.d := zero_lt_one.trans_le k.den_one
lemma mill_pos : 0 < k.M.d := zero_lt_one.trans_le k.M.one_le

structure Demand (k : Pairing R P) where
  s : (R.kit P).Scene
  v : ℝ
  D : ℕ
  size : 1 ≤ v
  list_pos : 0 < D
  list_le : log D ≤ v
  fit : s.Fits v
  win : s.Window 1 (pace v)

def span (v : ℝ) := (pace v + 1) * k.β

namespace Demand
variable {k} (d : k.Demand)

abbrev m := (R.kit P).mass d.s.b
def a := d.s.a / k.β
def δ := d.a / (16*k.d)
def w := d.δ / k.M.d
abbrev n := flare d.v
def t := 4 * d.δ * d.n
def c := max d.a d.t
def q := k.β * d.c
def z := d.s.z + exp d.v + d.t + 2*d.q + (k.H+1)*d.c

lemma ha : 0 < d.a := div_pos d.s.pos k.pos
lemma low : d.a ≤ d.s.a := div_le_self d.s.pos.le k.one_le
lemma sa : k.β * d.a = d.s.a := mul_div_cancel₀ _ k.pos.ne'
lemma hδ : 0 < d.δ := div_pos d.ha k.den_pos
lemma hw : 0 < d.w := div_pos d.hδ k.mill_pos
lemma wd : k.M.d * d.w = d.δ := mul_div_cancel₀ _ k.mill_pos.ne'
lemma ac : d.a ≤ d.c := le_max_left ..
lemma hc : 0 < d.c := d.ha.trans_le d.ac
lemma cq : d.c ≤ d.q := le_mul_of_one_le_left d.hc.le k.one_le
lemma hq : 0 ≤ d.q := d.hc.le.trans d.cq
lemma ht : 0 ≤ d.t := by have := d.hδ; unfold t; positivity
lemma last : 0 ≤ (k.H+1)*d.c := mul_nonneg (by linarith [k.mech.shift]) d.hc.le
lemma late : d.s.z ≤ d.z := by unfold z; linarith [d.ht, d.hq, d.last, exp_pos d.v]

lemma lo : d.s.a ≤ d.m - d.s.p := by simpa using d.win.lo
lemma long : d.m + d.s.a ≤ d.s.z := by simpa using d.win.long
lemma early : d.s.p ≤ d.m := by linarith [d.lo, d.s.pos]
lemma through : d.m ≤ d.s.z := by linarith [d.long, d.s.pos]
lemma wide : d.m - d.s.p ≤ pace d.v * k.β * d.a := by
  rw [mul_assoc, d.sa]
  exact d.win.upper

lemma budget (h : d.a < d.c) : k.d * (2*d.t + 2*d.c) ≤ d.n * d.a := by
  have ct : d.c = d.t := max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le
  calc
    _ = d.n * ((16*k.d)*d.δ) := by rw [ct]; unfold t; ring
    _ ≤ d.n * d.a := by rw [δ, mul_div_cancel₀ _ k.den_pos.ne']

abbrev small := { d.s with a := d.a, z := d.z, pos := d.ha }
abbrev big := { d.s with a := d.c, z := d.z, pos := d.hc, b := Backdrop.pin d.s.b threeP d.q }

lemma small_win : d.small.Window k.β (k.span d.v) := by
  constructor
  · exact d.sa.le.trans d.lo
  · change d.m - d.s.p ≤ (pace d.v + 1) * k.β * d.a
    linarith [d.wide, mul_pos k.pos d.ha]
  · exact ((add_le_add le_rfl d.sa.le).trans d.long).trans d.late

lemma big_win : d.big.Window k.β (k.span d.v) := by
  have e : (R.kit P).mass d.big.b = d.m + d.q := mass_pin ..
  constructor
  · rw [Kit.Scene.width, e]
    change d.q ≤ d.m + d.q - d.s.p
    linarith [d.early]
  · rw [Kit.Scene.width, e]
    change d.m + k.β * d.c - d.s.p ≤ (pace d.v + 1) * k.β * d.c
    have h := d.wide.trans (mul_le_mul_of_nonneg_left d.ac
      (mul_pos (pace_pos _) k.pos).le)
    linarith
  · rw [e]
    change d.m + d.q + d.q ≤ d.z
    unfold z; linarith [d.through,d.ht,d.last, exp_pos d.v]

abbrev ask : Pour k.M where
  x := d.s.x
  b := d.s.b
  s := d.s.p
  t := d.s.prefixEnd
  w := d.w
  N := twoP.val ^ (d.n+d.n) * threeP.val ^ d.n * d.D
  st := by change _ ≤ d.m - d.s.a; linarith [d.lo]
  pos := d.hw
  npos := mul_pos (mul_pos (pow_pos twoP.prop.pos _) (pow_pos threeP.prop.pos _)) d.list_pos
  width := by
    rw [d.wd]
    have : d.δ ≤ d.s.a := (div_le_self d.ha.le k.den_one).trans d.low
    change d.m - d.s.a + d.δ ≤ d.m
    linarith

lemma two : d.ask.fee twoP (d.n+d.n) ≤ d.t := by
  change k.M.d * d.w * _ * _ ≤ _
  rw [d.wd, Nat.cast_add]
  have : log twoP.val ≤ 2 :=
    (log_le_sub_one_of_pos (Nat.cast_pos.mpr twoP.prop.pos)).trans (by norm_num [twoP])
  refine (mul_le_mul_of_nonneg_left this (mul_nonneg d.hδ.le (by positivity))).trans ?_
  unfold t; exact le_of_eq (by ring)

lemma three : d.ask.fee threeP d.n ≤ d.q := by
  change k.M.d * d.w * _ * _ ≤ _
  rw [d.wd]
  refine le_trans ?_ ((show d.t ≤ d.c from le_max_right ..).trans d.cq)
  have : log threeP.val ≤ 4 :=
    (log_le_sub_one_of_pos (Nat.cast_pos.mpr threeP.prop.pos)).trans (by norm_num [threeP])
  refine (mul_le_mul_of_nonneg_left this (mul_nonneg d.hδ.le (by positivity))).trans ?_
  unfold t; exact le_of_eq (by ring)

lemma through_z : d.m ≤ d.z := d.through.trans d.late
lemma pz : d.s.p ≤ d.z := d.early.trans d.through_z

abbrev F (u) : d.s.start ⟶ (R.kit P).L d.s.x d.s.p u := d.ask.pour u

abbrev pulse : d.s.start ⟶ d.small.band := d.F d.z
lemma hit {g h : d.small.band ⟶ d.small.band}
    (hg : d.small.Repro k.β 1 g) (hh : d.big.Repro k.β 1 h) :
    Joint twoP threeP d.n d.pulse g h := by
  refine k.mech.pass d.ask d.early d.pz d.ht d.hq d.ha d.ac d.budget ?_
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) d.two d.three hg.1 hh.1
  change d.m + _ + _ + _ ≤ d.z
  unfold z; linarith [d.through,d.hq, exp_pos d.v]

end Demand

variable {k} {I : Type} (d : I → k.Demand)

lemma div_inv {u x : I → ℝ} (h : ExpLin u (fun i => (x i)⁻¹)) (b : ℝ) :
    ExpLin u (fun i => (x i / b)⁻¹) := by
  simpa only [mul_inv_rev, inv_inv, div_eq_mul_inv] using (ExpLin.const u b).mul h

abbrev scale := fun i => (d i).v
variable (ctl : (R.kit P).Control (scale d) (fun i => (d i).s))
include ctl

lemma controls :
    (R.kit P).Control (scale d) (fun i => (d i).small) ∧
    (R.kit P).Control (scale d) (fun i => (d i).big) := by
  have a : ExpLin (scale d) (fun i => (d i).a) := ctl.cutoff.div_const _
  have a' : ExpLin (scale d) (fun i => (d i).a⁻¹) := div_inv ctl.inv _
  have dd : ExpLin (scale d) (fun i => (d i).δ) := a.div_const _
  have t : ExpLin (scale d) (fun i => (d i).t) :=
    ((ExpLin.const _ _).mul dd).mul (expLin_flare (scale d))
  have c : ExpLin (scale d) (fun i => (d i).c) := a.max t
  have q : ExpLin (scale d) (fun i => (d i).q) := (ExpLin.const _ _).mul c
  have z : ExpLin (scale d) (fun i => (d i).z) :=
    (((ctl.right.add (Lin.refl _).exp).add t).add ((ExpLin.const _ _).mul q)).add
      ((ExpLin.const _ _).mul c)
  refine ⟨⟨a,a',ctl.bg,ctl.left,z⟩,
    ⟨c,a'.of_le' (fun i => ?_),size_pin (p := fun _ => threeP) ctl.bg (.const ..) q,
      ctl.left,z⟩⟩
  rw [abs_of_pos (inv_pos.mpr (d i).big.pos)]
  exact inv_anti₀ (d i).ha (d i).ac

end Pairing

namespace Pairing
variable (k : Pairing R P)

lemma always : (R.kit P).Always k.β := k.ready.always k.law k.pos.le

namespace Demand
variable {k} (d : k.Demand)

lemma gap : d.s.p ≤ d.s.prefixEnd := d.ask.st
lemma through_end : d.s.prefixEnd ≤ d.m := sub_le_self _ d.s.pos.le
lemma far : d.s.p + exp d.v ≤ d.z := by
  unfold z
  linarith [d.early,d.through,d.ht,d.hq,d.last]

abbrev Band (u) := (R.kit P).L d.s.x d.s.p u
abbrev crop (z u) := (R.kit P).crop d.s.x d.s.p z d.s.p u
abbrev short := d.s.prefixEnd

lemma raw_short {u v} (le : u ≤ v) : d.F v ≫ d.crop v u = d.F u :=
  d.ask.shorten le

/-- The corrected pulse, lands even at the low cutoff. -/
structure Roll where
  G : ∀ u, d.s.start ⟶ d.Band u
  stream : (R.kit P).Stream d.s.x d.s.y d.s.b d.a d.s.p G
  pre : G d.short = 𝟙 _

lemma correct {g} (hg : d.small.Repro k.β 1 g) : ∃ o : d.Roll, o.G d.z = d.pulse ≫ g := by
  have land : (R.kit P).Sends (d.pulse ≫ g) ⊤ d.small.view := .comp .top hg.1.send
  obtain ⟨G,h,e⟩ := Kit.spread k.law (separates _ _) k.always d.s.pair d.ha d.early d.pz
    d.small_win.long (k.law.supp_comp (d.ask.over d.z (Set.mem_insert _ _)) hg.2) land
  refine ⟨⟨G,h,?_⟩,e⟩
  have tz := d.through_end.trans d.through_z
  rw [← h.short d.gap tz, e, Category.assoc, hg.1.pre_one d.through_end]
  exact d.ask.pre tz

lemma pin (p : Nat.Primes) (n) (h : p.val ^ n ∣ d.D) :
    d.ask.fee p n ≤ d.t := by
  change k.M.d * d.w * _ * _ ≤ _
  rw [d.wd, mul_assoc]
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  have hv : d.v ≤ d.n := by
    refine le_trans ?_ (le_flare d.v)
    rw [pace, abs_of_pos (zero_lt_one.trans_le d.size)]
    linarith only [add_one_le_exp (1 + d.v)]
  have low : n * log p.val ≤ d.v := by
    rw [← log_pow]
    refine (log_le_log (pow_pos hp _) ?_).trans d.list_le
    exact_mod_cast Nat.le_of_dvd d.list_pos h
  unfold t
  have := mul_le_mul_of_nonneg_left (low.trans hv) d.hδ.le
  linarith [mul_nonneg d.hδ.le (Nat.cast_nonneg (α := ℝ) d.n)]

namespace Roll

variable {d} (o : d.Roll)
abbrev diff (u) := d.F u - o.G u

lemma short {u v} (hu : d.s.p ≤ u) (le : u ≤ v) :
    o.diff v ≫ d.crop v u = o.diff u := by
  rw [Preadditive.sub_comp, d.raw_short le, o.stream.short hu le]

open SharedCat

/-- The snapshot controls error on the sensor list even at later endpoints. -/
lemma sensor (p : Nat.Primes) (n) (h : p.val ^ n ∣ d.D) {u} (hu : d.s.p ≤ u) :
    erk ((R.eye p n).map (o.diff u)) ≤ erk ((R.eye p n).map (o.diff d.z)) := by
  rcases le_total u d.z with e|e
  · rw [← o.short hu e, Functor.map_comp]
    exact erk_comp_le_left ..
  let b := Backdrop.pin d.s.b p d.t
  have m : (R.kit P).mass b = d.m + d.t := mass_pin ..
  have w : d.s.p ≤ (R.kit P).mass b := by rw [m]; linarith [d.early,d.ht]
  have l : (R.kit P).mass b + k.β * d.a ≤ d.z := by
    rw [m,d.sa]
    unfold z
    linarith [d.long,d.hq,d.last,exp_pos d.v]
  obtain ⟨g,r,-⟩ := k.always d.s.pair d.ha w (l.trans e)
  have land : Subobject.push ((R.eye p n).map (o.diff u)) ⊤ ≤
      (R.kit P).V d.s.x b d.a d.s.p u (p,n) := by
    rw [diff, Functor.map_sub, sub_eq_add_neg]
    refine (Subobject.push_add_le ..).trans (sup_le ?_ ?_)
    · exact k.mech.lands d.ask p n (dvd_mul_of_dvd_right h _) d.ha (d.pin p n h) hu
    · rw [Subobject.push_neg]
      exact (o.stream.lands hu (p,n)).trans (k.mech.widen p n d.early d.ht d.ha hu)
  have v : (R.eye p n).map _ = (R.eye p n).map (o.diff u) := r.recover d.pz l e (p,n) land
  rw [← Category.assoc, o.short d.pz e] at v
  rw [← v, Functor.map_comp]
  exact erk_comp_le_left ..

end Roll
end Demand
end Pairing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
