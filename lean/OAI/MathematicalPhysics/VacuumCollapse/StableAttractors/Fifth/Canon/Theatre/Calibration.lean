module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Theatre.Spaces
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonEngine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonMode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd

/-!
# Calibrating lineups

Algebraic transfer between higher-slot solutions in LF units and
actual lineups at physical jets. We use it to carry out the dirty
solution of the force engine.

In particular we can set up evolution of the mixed solutions along
plot paths without assuming a priori that the higher slot inputs
are plotted. This ultimately comes from a complete-space inversion in
the plotted algebra, together with pointwise uniqueness.

* Algebra. Main result `Return.calibrate` — compare the physical
  solution and LF one by pulling both to a third (local LF)
  problem and using filtered uniqueness. Used twice, for the nominal
  and dual calculations.
* Dirty solutions. Build an LF lineup (`backdrop`) in the theatre
  algebra. Calibrate against physical at all points. The solution,
  in stripped convention, must have plots for free.
* Physical velocity. Apply this to an arc and recover velocity of the
  solution. This gives, among other things, the physical solution in
  dual numbers needed for the second calibration (`Decor`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Theatre

set_option autoImplicit false

open scoped Accelerate Reckon.DualCache
set_option synthInstance.maxSize 512

open ER DualNumber
open Ring (inverse)
open Ep (K)

open Finset

open scoped Price

/-!
# Algebra

Conventions:

* `Lineup` over a sheet b: insert wave fields into middle slots
  (`stitch`).
* `Shell`: reduced acceleration residual F vanishes in all middle slots;
  its top coefficient is minus the force.
* Physical lineup: the germ of given data (at one spacetime point,
  so the algebra is over physical jets). Satisfies shell.
* LF lineup: phase peeled, in L = modulation frequency units, with
  high twist in the derivative. For comparison ask only for
  `Higher`: vanishing F on *non-singleton* middle slots.

The transformation LF → physical is a slot multiplier morphism
(`Return`): each single slot picks up its oscillation times L⁻¹
(in dual numbers also allowing a reset); thus the product `M s`
on chord s. Also there is a dimensional factor L^n according to
the quantity scaled: n=0 on the metric, 1 on its first derivatives,
2 on F etc. Using integral homogeneity as a rate link lets us
scale these quantities without redoing their algebra.

## Scaling morphisms
-/

section Algebra
variable {R S ι : Type} [CommRing R] [CommRing S]
variable {D : Diff (Fin 4) R} {E : Diff (Fin 4) S}

/-- A change of differentiation units by a factor L. -/
structure Rung (D : Diff (Fin 4) R) (E : Diff (Fin 4) S) where
  map : R →+* S
  L : S
  unit : IsUnit L
  const (i) : E i L = 0
  diff (i x) : E i (map x) = L * map (D i x)

namespace Rung
variable (h : Rung D E)

def factor (n : ℤ) : S := ↑(h.unit.unit ^ n)

lemma factor_add (m n : ℤ) : h.factor (m+n) = h.factor m * h.factor n := by
  simp [factor, zpow_add]

lemma factor_zero : h.factor 0 = 1 := by simp [factor]

lemma factor_one : h.factor 1 = h.L := by simp [factor]

lemma factor_nat (n : ℕ) : h.factor n = h.L ^ n := by simp [factor]

lemma factor_const (n : ℤ) (i : Fin 4) : E i (h.factor n) = 0 := by
  induction n using Int.induction_on with
  | zero => rw [factor_zero, E.one]
  | succ n ih =>
    rw [factor_add, factor_one, E.mul, h.const, ih, mul_zero, zero_mul, zero_add]
  | pred n ih =>
    rw [← sub_add_cancel (-(n:ℤ)) 1, factor_add, factor_one, E.mul,
      h.const, mul_zero] at ih
    exact h.unit.mul_right_cancel (by rw [zero_mul]; simpa only [add_zero] using ih)

variable [Algebra ℚ R] [Algebra ℚ S]

/-- Change of units as a rate link: homogeneous grade n. -/
def link : RateLink 1 D E where
  rel a x y := (x = 0 ∧ y = 0) ∨ ∃ n : ℤ, a = n ∧ y = h.factor n * h.map x
  zero' := .inl ⟨rfl, rfl⟩
  add' := by
    rintro a x y u v (⟨rfl, rfl⟩ | ⟨m, rfl, rfl⟩) g
    · simpa
    rcases g with ⟨rfl, rfl⟩ | ⟨n, e, rfl⟩
    · exact .inr ⟨_, rfl, by simp⟩
    · cases Int.cast_injective e; exact .inr ⟨_, rfl, by rw [RingHom.map_add, mul_add]⟩
  mul' := by
    rintro a b x y u v (⟨rfl, rfl⟩ | ⟨m, rfl, rfl⟩) g
    · exact .inl (by simp)
    rcases g with ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩
    · exact .inl (by simp)
    · exact .inr ⟨m+n, by simp, by rw [factor_add, RingHom.map_mul, mul_mul_mul_comm]⟩
  rat' q := .inr ⟨0, by simp, by rw [factor_zero, one_mul, RingHom.map_rat_algebraMap]⟩
  diff' i := by
    rintro (⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩)
    · exact .inl ⟨D.zero i, E.zero i⟩
    · exact .inr ⟨n+1, by simp, by
        rw [E.mul, factor_const, diff, factor_add, factor_one, zero_mul, zero_add, mul_assoc]⟩

lemma int {x : R} {y : S} {n : ℤ} :
    h.link.rel n x y ↔ y = h.factor n * h.map x := by
  refine ⟨?_, fun e => .inr ⟨_, rfl, e⟩⟩
  rintro (⟨rfl, rfl⟩ | ⟨m, e, g⟩)
  · simp
  · cases Int.cast_injective e; exact g

lemma nat {x : R} {y : S} {n : ℕ} :
    h.link.rel n x y ↔ y = h.L ^ n * h.map x := by
  rw [← Int.cast_natCast, int, factor_nat]

lemma zero {x : R} {y : S} : h.link.rel 0 x y ↔ y = h.map x := by
  rw [← Nat.cast_zero, nat, pow_zero, one_mul]

lemma one {x : R} {y : S} : h.link.rel 1 x y ↔ y = h.L * h.map x := by
  simpa using h.nat (x := x) (y := y) (n := 1)

lemma two {x : R} {y : S} : h.link.rel 2 x y ↔ y = h.L ^ 2 * h.map x := by
  exact_mod_cast h.nat (x := x) (y := y) (n := 2)

end Rung

lemma vec_smul (f : R →+* S) (a : R) (v : ι → R) :
    vecMap f (a • v) = f a • vecMap f v :=
  funext fun _ => RingHom.map_mul f _ _

lemma vec_zero (f : R →+* S) : vecMap f (0 : ι → R) = 0 := funext fun _ => RingHom.map_zero f

lemma vec_neg (f : R →+* S) (x : ι → R) :
    vecMap f (-x) = -vecMap f x := funext fun _ => RingHom.map_neg f _

lemma vec_sub (f : R →+* S) (x y : ι → R) :
    vecMap f (x-y) = vecMap f x - vecMap f y := funext fun _ => RingHom.map_sub f _ _

lemma zoom_apply (z : R) (x : Sheet R) (i) :
    zoom z x i = z ^ i.weight * x i := by
  cases i
  · rw [IdSheet.weight, pow_zero, one_mul]; rfl
  · rw [IdSheet.weight, pow_one]; rfl
  · rfl
  · rfl

lemma zoom_cancel {z : R} {w : S} (f : R →+* S) (h : w * f z = 1) (x : Sheet R) :
    zoom w (vecMap f (zoom z x)) = vecMap f x := by
  funext i
  rw [zoom_apply, vecMap, zoom_apply, RingHom.map_mul, RingHom.map_pow,
    ← mul_assoc, ← mul_pow, h, one_pow, one_mul]
  rfl

section
variable [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S) {x : Sheet R}

lemma map_u (g : x.Good) :
    Sheet.u (vecMap f x) = vecMap f x.u :=
  funext fun i => ((g.graph (D := .silent ..) (E := .silent ..) f
    (fun _ _ => RingHom.map_zero f)).u i).symm

lemma map_r (g : x.Good) : Sheet.r (vecMap f x) = f x.r :=
  ((g.graph (D := .silent ..) (E := .silent ..) f (fun _ _ => RingHom.map_zero f)).r).symm

/-- Dimensional scaling realized on the fields, including
homogeneous derived quantities via `RateLink.Fields`. -/
lemma Rung.fields (h : Rung D E) (g : x.Good) :
    h.link.Fields x (zoom h.L (vecMap h.map x)) where
  metric _ := h.zero.mpr rfl
  aux _ := h.one.mpr rfl
  lam := by rw [mul_one, h.two]; rfl
  f _ := by rw [mul_one, h.two]; rfl
  u i := h.zero.mpr (congrFun (map_u h.map g) i)
  r := h.zero.mpr (map_r h.map g)

end

/-- LF-to-physical scaling, also puts back phases on slots. -/
structure Return (t : D.Twist Slot) (E : Diff (Fin 4) S) extends Rung D E where
  m : Slot → S
  unit_m (j) : IsUnit (m j)
  phase (i j) : E i (m j) = L * map (t.freq j i) * m j

namespace Return
variable {t : D.Twist Slot} (h : Return t E)

def M (s : Chord) : S := ∏ j ∈ s, h.m j

lemma unit_M (s : Chord) : IsUnit (h.M s) :=
  prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one (fun j _ => h.unit_m j)

lemma phase_M (i : Fin 4) (s : Chord) :
    E i (h.M s) = h.L * h.map (t.freqAt s i) * h.M s := by
  unfold M Diff.Twist.freqAt
  induction s using Finset.induction with
  | empty => simp [E.one]
  | @insert j s hj ih =>
    rw [prod_insert hj, E.mul, sum_insert hj, RingHom.map_add, ih, h.phase]
    ring

def slotMap : Band R →+* Band S := (Nil.rescale h.m).comp (Nil.map h.map)

lemma coeff_map (x : Band R) (s) :
    (h.slotMap x).coeff s = h.M s * h.map (x.coeff s) := rfl

/-- Scaling across slots: twisted differentiation becomes ordinary. -/
def band : Rung t.diff (E.nil (σ := Slot)) where
  map := h.slotMap
  L := Nil.C h.L
  unit := h.unit.map _
  const i := by
    refine Nil.ext fun s => ?_
    rw [Diff.nil_coeff, Nil.coeff_C, Nil.coeff_zero]
    split
    · exact h.const i
    · exact E.zero i
  diff i x := by
    refine Nil.ext fun s => ?_
    rw [Diff.nil_coeff, Nil.coeff_C_mul, coeff_map, coeff_map, t.coeff_diff,
      E.mul, h.diff, h.phase_M, RingHom.map_add, RingHom.map_mul]
    ring

lemma band_coeff (x : Band R) (n : ℕ) (s : Chord) :
    (h.band.L ^ n * h.band.map x).coeff s =
      (h.L ^ n * h.M s) * h.map (x.coeff s) := by
  change (Nil.C h.L ^ n * h.slotMap x).coeff s = _
  rw [← RingHom.map_pow, Nil.coeff_C_mul, coeff_map, mul_assoc]

lemma band_vec [Algebra ℚ R] [Algebra ℚ S]
    {x : ι → Band R} {y : ι → Band S} {n : ℕ} (k : h.band.link.vec n x y) (s) :
    coeffV y s = (h.L ^ n * h.M s) • vecMap h.map (coeffV x s) :=
  funext fun i => by
    change (y i).coeff s = _
    rw [h.band.nat.mp (k i)]
    exact h.band_coeff _ _ _

end Return

/-! ## Lineups -/

lemma mid_single (j : Slot) : mid {j} := by
  refine ⟨by simp, fun h => ?_⟩
  simpa using congrArg Finset.card h

/-- Insert middle coefficients. -/
def stitch (b : Sheet R) (a : Chord → Ten R) : Sheet (Band R) := fun i =>
  ⟨fun s => if s = ∅ then b i else if s = univ then 0 else Sheet.wave (a s) i⟩

variable (b : Sheet R) (a : Chord → Ten R)

lemma stitch_coeff (i) (s) : (stitch b a i).coeff s =
    if s = ∅ then b i else if s = univ then 0 else Sheet.wave (a s) i := rfl

lemma stitch_mid {s} (h : mid s) : coeffV (stitch b a) s = Sheet.wave (a s) :=
  funext fun _ => by rw [coeffV, stitch_coeff, ite_eq_right h.1, ite_eq_right h.2]

lemma stitch_g {s} (h : mid s) : coeffV (stitch b a).g s = a s :=
  funext fun i => congrFun (stitch_mid b a h) (.g i)

lemma stitch_empty : coeffV (stitch b a) ∅ = b := rfl

private lemma stitch_flat (i) (h : ∀ v : Ten R, Sheet.wave v i = 0) :
    stitch b a i = Nil.C (b i) :=
  Nil.ext fun s => by simp [stitch_coeff, h]

lemma lineup : Lineup b (stitch b a) where
  base := stitch_empty ..
  aux := funext fun i => stitch_flat b a (.a i) (fun _ => rfl)
  lam := stitch_flat b a .lam (fun _ => rfl)
  f := funext fun i => stitch_flat b a (.f i) (fun _ => rfl)
  top := rfl

lemma Return.stitch_zoom {t : D.Twist Slot} (h : Return t E)
    {v : Chord → Ten S} (k : ∀ s, mid s → v s = h.M s • vecMap h.map (a s)) :
    zoom h.band.L (vecMap h.band.map (stitch b a)) =
      stitch (zoom h.L (vecMap h.map b)) v := by
  refine funext fun i => Nil.ext fun s => ?_
  rw [zoom_apply, vecMap, h.band_coeff, stitch_coeff, stitch_coeff]
  split
  · subst s; simp [Return.M, zoom_apply, vecMap]
  next hs =>
    split
    · simp
    next h' =>
      rw [k s ⟨hs, h'⟩]
      cases i <;> simp [IdSheet.weight, Sheet.wave, Sheet.mk, vecMap]

variable {b a}

lemma lineup_map {x : Sheet (Band R)} (hx : Lineup b x) (f : R →+* S) :
    Lineup (vecMap f b) (vecMap (Nil.map f) x) := by
  have flat : ∀ i, x i = Nil.C (b i) → Nil.map f (x i) = Nil.C (f (b i)) := by
    intro i e
    rw [e]
    exact Nil.ext fun s => by rw [Nil.coeff_map, Nil.coeff_C, Nil.coeff_C]; split <;> simp
  exact {
    base := congrArg (vecMap f) hx.base
    aux := funext fun i => flat (.a i) (congrFun hx.aux i)
    lam := flat .lam hx.lam
    f := funext fun i => flat (.f i) (congrFun hx.f i)
    top := (congrArg (vecMap f) hx.top).trans (vec_zero f)
  }

/-! ## Mapping rigs

How to push higher solutions and staging through a cost-preserving
differential ring morphism, even raising the symbol rate in the target. -/

/-- Differential morphism to a second LF ring. -/
structure Push (D : Diff (Fin 4) R) (E : Diff (Fin 4) S) where
  f : R →+* S
  diff (i x) : f (D i x) = E i (f x)

namespace Push
open scoped Reckon
variable (p : Push D E)

lemma curl {x : Four R} (h : D.CurlFree x) : E.CurlFree (vecMap p.f x) :=
  fun i j => by unfold vecMap; rw [← p.diff, ← p.diff, h]

lemma const {x : R} (h : ∀ i, D i x = 0) (i) : E i (p.f x) = 0 := by
  rw [← p.diff, h, RingHom.map_zero]

variable [Algebra ℚ R] [Algebra ℚ S]

abbrev graph := RateLink.graph p.f p.diff

lemma graph_vec (x : ι → R) : p.graph.vec 0 x (vecMap p.f x) := fun _ => rfl

lemma bil (g : b.Good) (x y : Four R) :
    Raw.bil (Sheet.u (vecMap p.f b)) (vecMap p.f x) (vecMap p.f y) =
      p.f (Raw.bil b.u x y) := by
  rw [map_u p.f g]
  symm
  change p.graph.rel 0 (Raw.bil ..) (Raw.bil ..)
  reckon [p.graph_vec b.u, p.graph_vec x, p.graph_vec y]

variable (r : Rig D)

/-- Coherent LF data in the target ring. -/
def rig : Rig E where
  base := vecMap p.f r.base
  P j := vecMap p.f (r.P j)
  a j := vecMap p.f (r.a j)
  h := p.f r.h
  i := p.f r.i
  I j := p.f (r.I j)
  P_closed j := p.curl (r.P_closed j)
  a_closed j := p.curl (r.a_closed j)
  const_h := p.const r.const_h
  const_i := p.const r.const_i
  const_I j := p.const (r.const_I j)
  i_sq := by rw [← RingHom.map_mul, r.i_sq, RingHom.map_neg, RingHom.map_one]
  I_sq _ := by rw [← RingHom.map_mul, r.I_sq, RingHom.map_neg, RingHom.map_one]
  unit_h := r.unit_h.map _
  good := r.good.map _
  cross j := by rw [p.bil r.good]; exact (r.cross j).map _
  self j := by rw [Raw.quad, p.bil r.good]; exact (r.self j).map _
  across j := by rw [p.bil r.good]; exact (r.across j).map _

lemma high (j i) : p.f (r.high.freq j i) = (p.rig r).high.freq j i := by
  simp only [Rig.high, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.map_add, RingHom.map_mul,
    map_inv_unit _ r.unit_h, Rig.imag, Rig.low]
  split
  · rw [Pi.smul_apply, smul_eq_mul, RingHom.map_mul]; rfl
  · rw [Pi.zero_apply, RingHom.map_zero, RingHom.map_neg]; rfl

lemma twist (i) (x : Band R) :
    Nil.map p.f (r.high.diff i x) = (p.rig r).high.diff i (Nil.map p.f x) :=
  Nil.ext fun s => by
    rw [Nil.coeff_map, Diff.Twist.coeff_diff, Diff.Twist.coeff_diff,
      RingHom.map_add, p.diff, RingHom.map_mul, Nil.coeff_map]
    simp only [Diff.Twist.freqAt, map_sum, p.high]

lemma F {x : Sheet (Band R)} (g : x.Good) (s) :
    coeffV (Sheet.F (vecMap (Nil.map p.f) x) (p.rig r).high.diff) s =
      vecMap p.f (coeffV (x.F r.high.diff) s) :=
  congrArg (coeffV · s) (funext fun i => ((g.graph _ (p.twist r)).F i).symm)

lemma higher {x : Sheet (Band R)} (h : r.Higher b x) (g : b.Good) :
    (p.rig r).Higher (vecMap p.f b) (vecMap (Nil.map p.f) x) :=
  ⟨lineup_map h.toLineup _, fun _ u v => by rw [p.F r (h.good g), h.eq _ u v, vec_zero]⟩

end Push

variable [Algebra ℚ R] [Algebra ℚ S]
variable {W : Worth R} {U : Worth S} {e d : ℝ}

/-- Cost-preserving map. -/
def Pays (f : R →+* S) (W : Worth R) (U : Worth S) : Prop :=
  ∀ ⦃a x⦄, W.pay a x → U.pay a (f x)

namespace Pays
section
variable {f : R →+* S} (h : Pays f W U)
include h

lemma vec {x : ι → R} (k : W.vec d x) : U.vec d (vecMap f x) := fun i => h (k i)

lemma funded (g : b.Funded W d) :
    Sheet.Funded U d (vecMap f b) where
  toGood := g.map f
  metric i := h (g.metric i)
  aux i := h (g.aux i)
  lam := h g.lam
  f i := h (g.f i)
  u := by rw [map_u _ g.toGood]; exact h.vec g.u
  r := by rw [map_r _ g.toGood]; exact h g.r

lemma reasonable {x} (g : Reasonable W x) :
    Reasonable U (vecMap (Nil.map f) x) :=
  fun s => (g s).imp (fun _ k => h.vec k)

lemma inverse {x} (g : IsUnit x) (k : W.pay d (inverse x)) :
    U.pay d (inverse (f x)) := by
  rw [← map_inv_unit _ g]; exact h k

end

variable {r : Rig D} {c : ℝ}

lemma sized (p : Push D E) (h : Pays p.f W U)
    (k : r.Sized e d W) (l : d ≤ c) :
    (p.rig r).Sized e c U where
  base := (h.funded k.base).mono (by price)
  P j := h.vec (k.P j)
  a j := h.vec (k.a j)
  i := h k.i
  I j := h (k.I j)
  h := h k.h
  inv_h := h.inverse r.unit_h k.inv_h
  cross j := by
    simp only [Push.rig, p.bil r.good]
    exact h.inverse (r.cross j) (k.cross j)
  self j := by
    simp only [Push.rig, Raw.quad, p.bil r.good]
    exact h.inverse (r.self j) (k.self j)
  across j := by
    simp only [Push.rig, p.bil r.good]
    exact h.inverse (r.across j) (k.across j)
  null j := by
    simp only [Push.rig, Raw.quad, p.bil r.good]
    exact h (k.null j)
  ortho j := by
    simp only [Push.rig, p.bil r.good]
    exact h (k.ortho j)

lemma stage (p : Push D E) (h : Pays p.f W U)
    (k : r.Stage W e d b) (l : d ≤ c) (m : c < e)
    (s : U.Slope (c-e) E) :
    (p.rig r).Stage U e c (vecMap p.f b) where
  nonneg := k.nonneg.trans l
  lt := m
  hi := k.hi
  slope := s
  sized := h.sized p k.sized l
  funded := (h.funded k.funded).mono (by price)
  close := by
    simp only [Push.rig, map_u _ k.funded.toGood, map_u _ r.good, ← vec_sub]
    exact h.vec k.close

end Pays

omit [Algebra ℚ R] in
def Push.id (D : Diff (Fin 4) R) : Push D D :=
  ⟨RingHom.id R, fun _ _ => rfl⟩

/-- Inclusion of cost budgets. -/
def Wider (V W : Worth R) := Pays (RingHom.id R) W V

variable {V : Worth R} {r : Rig D}

lemma Wider.funded (h : Wider V W) (k : b.Funded W d) :
    b.Funded V d := Pays.funded h k

lemma Wider.sized (h : Wider V W) (k : r.Sized e d W) :
    r.Sized e d V := Pays.sized (Push.id D) h k le_rfl

lemma Wider.stage (h : Wider V W) (k : r.Stage W e d b)
    (s : V.Slope (d-e) D) : r.Stage V e d b :=
  Pays.stage (Push.id D) h k le_rfl k.lt s

/-! ## A local LF algebra

Given a change of units LF → physical, divide the derivative locally
by L to get the corresponding LF target.
-/

namespace Rung
omit [Algebra ℚ R]
variable (h : Rung D E)
section
omit [Algebra ℚ S]

def low : Diff (Fin 4) S :=
  rescaled E (h.factor (-1)) (h.factor_const (-1))

lemma factor_mul : h.factor (-1) * h.L = 1 := by
  rw [← factor_one, ← factor_add, neg_add_cancel, factor_zero]

def push : Push D h.low where
  f := h.map
  diff i x := by
    change _ = h.factor (-1) * E i _
    rw [h.diff, ← mul_assoc, factor_mul, one_mul]

def here : Rung h.low E where
  map := RingHom.id _
  L := h.L
  unit := h.unit
  const := h.const
  diff i x := by
    change E i x = h.L * (h.factor (-1) * E i x)
    rw [← mul_assoc, mul_comm h.L, factor_mul, one_mul]

end

lemma slope_low {z : S} (s : U.Slope d E)
    (hz : U.pay (-e) z) (k : z * h.L = 1) :
    U.Slope (d-e) h.low := by
  have eq := h.unit.mul_right_cancel (k.trans h.factor_mul.symm)
  intro a x hx i
  subst z
  exact (hz.mul (s hx i)).mono (by price)

end Rung

/-- Factorization: a `Return` acts by `push` (LF → local LF),
then this scaling and phase restoration on local data. -/
def Return.localLF (h : Return r.high E) : Return (h.push.rig r).high E where
  toRung := h.here
  m := h.m
  unit_m := h.unit_m
  phase i j := by rw [← h.push.high]; exact h.phase i j

lemma stitch_priced (base : W.vec 0 b.g)
    (midcost : ∀ s, mid s → ∃ t, W.vec t (a s)) :
    Reasonable W (stitch b a) := by
  intro s
  by_cases he : s = ∅
  · subst s
    refine ⟨0, ?_⟩
    change W.vec _ (Sheet.g (coeffV _ _))
    rw [stitch_empty]; exact base
  by_cases ht : s = univ
  · subst s; rw [(lineup b a).top]; exact ⟨0, .zero⟩
  rw [stitch_g _ _ ⟨he, ht⟩]
  exact midcost s ⟨he, ht⟩

/-! ## Calibration -/

/-- Physical shell, with mid coefficients separated out. -/
structure Shell (D : Diff (Fin 4) R) (x : Sheet (Band R)) (f : Ten R) : Prop where
  eq (s) : mid s → coeffV (x.F D.nil) s = 0
  top : -coeffV (x.F D.nil) univ = f

-- Separate A helps avoid projecting a coefficient through Sheet.F by defeq.

private lemma Shell.intro
    {x : Sheet (Band R)} {v : Ten R} {A : Ten (Band R)}
    (h : ∀ s, s ≠ ∅ → ∀ i, (A i).coeff s = if s = univ then -v i else 0)
    (e : x.F D.nil = A) :
    Shell D x v where
  eq s hs := by
    rw [e]
    exact funext fun i => (h s hs.1 i).trans (ite_eq_right hs.2)
  top := by
    rw [e, neg_eq_iff_eq_neg]
    exact funext fun i => (h _ univ_nonempty.ne_empty i).trans (ite_eq_left rfl)

namespace Return

/-- Agreement of an LF sheet x with a physical lineup (base b₀,
waves w, force f): consequences for middle slots, force, and
constraint, given the base agreement in `calibrate`. Includes vanishing
*in physical jets* of LF equation terms in all middle slots (even
singles). -/
structure Calibrated (h : Return r.high E) (x : Sheet (Band R)) (b₀ : Sheet S)
    (w : Chord → Ten S) (f : Ten S) : Prop where
  metric (s) : mid s → w s = h.M s • vecMap h.map (coeffV x.g s)
  mode (s) : mid s → vecMap h.map (coeffV (x.F r.high.diff) s) = 0
  force : f = (h.L^2 * h.M univ) • vecMap h.map (r.force x)
  constraint (s) : coeffV ((stitch b₀ w).C E.nil) s =
    (h.L * h.M s) • vecMap h.map (coeffV (x.C r.high.diff) s)

variable {x : Sheet (Band R)} {b₀ : Sheet S} {w : Chord → Ten S} {f : Ten S} {c : ℝ}

/-- Sufficient to check the lineup itself transforms correctly. -/
lemma aligned (h : Return r.high E)
    (good : x.Good) (sh : Shell E (stitch b₀ w) f)
    (k : zoom h.band.L (vecMap h.band.map x) = stitch b₀ w) :
    h.Calibrated x b₀ w f := by
  have link : h.band.link.Fields x (stitch b₀ w) := k ▸ h.band.fields good
  have F (s) : coeffV ((stitch b₀ w).F E.nil) s =
      (h.L ^ 2 * h.M s) • vecMap h.map (coeffV (x.F r.high.diff) s) :=
    h.band_vec (n := 2) (by simpa only [mul_one, Nat.cast_ofNat] using link.F) s
  constructor
  · intro s hs
    have m := h.band_vec (x := x.g) (y := (stitch b₀ w).g) (n := 0)
      (by rw [Nat.cast_zero]; exact link.metric) s
    rw [pow_zero, one_mul] at m
    exact (stitch_g _ _ hs).symm.trans m
  · intro s hs
    exact ((h.unit.pow 2).mul (h.unit_M s)).smul_left_cancel.mp
      (by rw [← F, sh.eq s hs, smul_zero])
  · rw [← sh.top, F, Rig.force, vec_neg, smul_neg]
  · intro s
    have e := h.band_vec (x := x.C r.high.diff) (y := (stitch b₀ w).C E.nil) (n := 1)
      (by rw [Nat.cast_one]; exact link.C) s
    rw [pow_one] at e
    exact e

/-- Calibration. Given
* a reasonably priced LF lineup x with F vanishing on higher middle slots;
* a physical solution with matching base and singles and with some finite
  costs on its mid slots after taking out their multipliers;

the lineups agree in every respect needed downstream.

Pull the physical solution to LF units *locally*. Both LF lineups now have
vanishing of F on higher middle slots; so they agree by filtered uniqueness. -/
theorem calibrate (h : Return r.high E)
    (st : r.Stage W e d b) (hx : r.Higher b x) (rx : Reasonable W x)
    (pays : Pays h.map W U) (sep : U.Separates)
    (le : d ≤ c) (lt : c < e) (slope : U.Slope (c-e) h.low)
    (sh : Shell E (stitch b₀ w) f)
    (base : zoom h.L (vecMap h.map b) = b₀)
    (single : ∀ j, w {j} = h.M {j} • vecMap h.map (coeffV x.g {j}))
    (priced : ∀ s, mid s → ∃ v, w s = h.M s • v ∧ ∃ a, U.vec a v) :
    h.Calibrated x b₀ w f := by
  choose! v link cost using priced
  let b' := vecMap h.map b
  let r' := h.push.rig r
  let z := stitch b' v
  have st' : r'.Stage U e c b' := pays.stage h.push st le lt slope
  have lineup' : Lineup b' z := lineup ..
  have rz : Reasonable U z := stitch_priced st'.funded.metric cost
  -- The local solution puts back to physical.
  have restore : zoom h.localLF.band.L (vecMap h.localLF.band.map z) = stitch b₀ w := by
    rw [← base]
    exact h.localLF.stitch_zoom b' v link
  have localMatch := h.localLF.aligned (lineup'.good st'.funded.toGood) sh restore
  have higher : r'.Higher b' z := by
    refine ⟨lineup', fun s l u => ?_⟩
    -- Local LF pass acts by identity on scalars before L/phase scaling.
    have vanish : ∀ v : Ten S, vecMap h.localLF.map v = 0 → v = 0 := fun _ e => e
    exact vanish _ (localMatch.mode s ⟨by rintro rfl; simp at l, u⟩)
  -- Uniqueness: mapping x to the local LF algebra gives z.
  have eq : vecMap (Nil.map h.push.f) x = z :=
    st'.unique_wave sep (h.push.higher _ hx st.funded.toGood) higher
      (pays.reasonable rx) rz (fun j => (h.unit_M {j}).smul_left_cancel.mp
        ((single j).symm.trans (localMatch.metric _ (mid_single j))))
  rw [← eq] at restore
  exact h.aligned (hx.good st.funded.toGood) sh restore

end Return

end Algebra

/-!
# Dirty solutions

For the dirty bounds we don't need any of the variation or
certification apparatus. However we will also use the dirty results
as a crucial first step in constructing the actual lineup for a lit
situation.
-/

open Scale

variable [Epoch] [Ladder]

section
variable {play : Play}
variable {T : Theatre play}

omit [Epoch] [Ladder] in
lemma shell {u : ℋ Burst} {x : ℋ (X 4)} (h : Burst.OnShell u x) :
    Shell del (stitch (Base.germ u.b x) (fun s => Jc x (u.wave s))) (Jc x u.force) :=
  Shell.intro h rfl

def Point.rung (p : T.Point) : Rung T.D del where
  map := p.ev
  L := p.ev T.L
  unit := T.L_unit.map _
  const i := by rw [← p.d0, T.L_rep.const_pd, RingHom.map_zero]
  diff i x := by rw [← p.d0, T.d0_eq, RingHom.map_mul]

lemma global (T : Theatre play) : T.W.Deluxe (T.d-T.e) T.D := deluxe _

lemma wider (s : Set T.Point) : Wider (cost s) T.W := fun _ _ h => restrict h s

def Point.nominal (p : T.Point) : Return T.rig.high del where
  toRung := p.rung
  m := p.multiplier
  unit_m := p.unit_mul
  phase i j := p.diff_mul j i

/-! ## Peeling phases -/

/-- Strip a physical field by the total nominal phase for s. -/
def peel [Cur] {ι : Type} (k : Packet play) (s : Chord) (f : X 4 → ι → ℂ) :
    X 4 → ι → ℂ :=
  fun x => oscInv k s x • f x

section
variable {ι : Type}

omit [Epoch] [Ladder] in
lemma peel_top [Cur] (k : Packet play) (f : X 4 → ι → ℂ) :
    peel k univ f = k.p.strip f := by
  funext x
  rw [peel, oscInv, phase_top]; rfl

omit [Epoch] [Ladder] in
lemma restore_peel [Cur] (k : Packet play) (s : Chord) (f : X 4 → ι → ℂ) (x : X 4) :
    osc k s x • peel k s f x = f x := by
  rw [peel, osc, oscInv, smul_smul, ex_mul_neg, one_smul]

variable (p : T.Point) {s : Chord} {f : ℋ (X 4 → ι → ℂ)}

lemma Point.cj_peel {v : ι → Germ} :
    K.CJ p.x (peel p.k s f) v ↔ K.CJ p.x f (p.O s • v) := by
  constructor
  · intro h
    simpa only [restore_peel] using cj_smul h (p.osc_jet s)
  · intro h
    have g := cj_smul h (p.inv_jet s)
    rw [smul_smul, mul_comm, p.oj, one_smul] at g
    exact g

lemma Point.restore_sym [Fintype ι] {a c : ℝ}
    (h : K.Sym c a (peel p.k s f) p.x) (d : c ≤ 1) : K.Sym 1 a f p.x := by
  simpa only [zero_add, restore_peel] using (p.osc_sym s).ksmul (h.kcost d)

end

namespace Point
variable (p : T.Point)

lemma M (s : Chord) : p.nominal.M s = p.O s * p.ev T.Li ^ s.card := p.product_mul s

variable {f : ℋ CT} {s : Chord} {v : Ten Germ}

lemma restore_jet (h : K.CJ p.x (peel p.k s f) v) :
    Jc p.x f = p.nominal.M s • (p.ev T.L ^ s.card • v) := by
  rw [p.M, smul_smul, mul_assoc, ← mul_pow, p.ev_Li_mul, one_pow, mul_one]
  exact cj_eq (p.cj_peel.mp h)

/-- Finite price in LF units follows from coarse symbol cost, via
the same nominal peeling. -/
lemma restore_priced {a c : ℝ} (h : K.Sym c a (peel p.k s f) p.x) :
    ∃ v, Jc p.x f = p.nominal.M s • v ∧ ∃ b, (K.jetWorth c).vec b v :=
  let g := CJ.of_sym h
  ⟨_, p.restore_jet g, _, ((cj_sym g).mpr h).smul (pow_pay (p.ev_L_pay c) _)⟩

end Point

/-! ## Calibrating in the theatre -/

/-- Plotted lineup from nominal singles. -/
def backdrop (T : Theatre play) : Sheet (Band T.R) :=
  (T.stage.extend_wave T.complete priced T.single).choose

lemma backdrop_spec (T : Theatre play) :
    T.rig.Higher T.lowBurst T.backdrop ∧
    ∀ j, coeffV T.backdrop.g {j} = T.single j :=
  (T.stage.extend_wave T.complete priced T.single).choose_spec

/-- Wave in physical units but still stripped. -/
def wave (T : Theatre play) (s : Chord) : Ten T.R :=
  T.Li ^ s.card • coeffV T.backdrop.g s

/-- Likewise here, with L⁻² because this is a four-slot quantity of weight 2. -/
def force (T : Theatre play) : Ten T.R :=
  T.Li ^ 2 • T.rig.force T.backdrop

namespace Point
variable (p : T.Point)

lemma L_inv : p.ev T.L * p.ev T.Li = 1 := (mul_comm ..).trans p.ev_Li_mul

lemma zoom_low :
    zoom (p.ev T.L) (vecMap p.ev T.lowBurst) = Base.germ p.k.u.b p.x :=
  zoom_cancel p.ev p.L_inv _

lemma pays {c : ℝ} (h : T.d ≤ c) : Pays p.ev T.W (K.jetWorth c) :=
  fun _ _ k => JBd.cost (at_pt k p) h

abbrev Calibrated (u : ℋ Burst) : Prop :=
  p.nominal.Calibrated T.backdrop (Base.germ u.b p.x)
    (fun s => Jc p.x (u.wave s)) (Jc p.x u.force)

lemma restore_single {u : ℋ Burst} {j : Slot} {v : Ten T.R}
    (h : K.CJ p.x (u.stripped p.k.p {j}) (vecMap p.ev v)) :
    Jc p.x (u.wave {j}) = p.nominal.M {j} • vecMap p.ev (T.L • v) := by
  rw [vec_smul, p.restore_jet (s := {j}) h, card_singleton, pow_one]

lemma restore_u (j : Slot) :
    Jc p.x (p.k.u.wave {j}) = p.nominal.M {j} • vecMap p.ev (T.single j) :=
  p.restore_single ((T.raw_rep j).cj p)

/-- Agreement also applies to a decoupled physical solution at the same
parameters which agrees just at empty and single slots. -/
lemma match_burst {u : ℋ Burst} {h : ℝ} (sh : Burst.Shape T.e T.d p.k.p u h)
    (eq : Burst.OnShell u p.x) (base : Base.germ u.b p.x = Base.germ p.k.u.b p.x)
    (low : ∀ j, Jc p.x (u.wave {j}) = Jc p.x (p.k.u.wave {j})) :
    p.Calibrated u := by
  obtain ⟨c, a, gap, coarse⟩ := sh.coarse
  have le : T.d ≤ max c T.d := le_max_right ..
  refine p.nominal.calibrate T.stage T.backdrop_spec.1
    (fun _ => T.global.vector _) (p.pays le) (jet_separates _)
    le (max_lt gap (by price [T.prices]))
    (p.rung.slope_low (K.jetSlope _) (p.ev_Li_pay _) p.ev_Li_mul)
    (shell eq) (p.zoom_low.trans base.symm) ?_ ?_
  · intro j
    rw [low, T.backdrop_spec.2]
    exact p.restore_u j
  · intro s hs
    exact p.restore_priced ((coarse s hs _ p.hx).kcost (le_max_left ..))

/-- Any admissible sample: calibration at each of its world points. -/
lemma agree : p.Calibrated p.k.u :=
  p.match_burst p.valid.shape (p.valid.shell _ p.hx) rfl (fun _ => rfl)

lemma cj_wave {s} (hs : mid s) :
    K.CJ p.x (p.k.u.wave s) (Jc p.x (p.k.u.wave s)) := by
  obtain ⟨_, _, gap, coarse⟩ := p.valid.shape.coarse
  exact CJ.of_sym (p.restore_sym (s := s) (coarse s hs _ p.hx) (by price [T.prices]))

lemma cj_force : K.CJ p.x p.k.u.force (Jc p.x p.k.u.force) := by
  obtain ⟨_, _, h⟩ := p.valid.shape.force
  exact CJ.of_sym (h _ p.hx)

/-- Cost on any single, in physical convention. -/
lemma single_wave (j : Slot) : K.Sym 1 (-1+play.h) (p.k.u.wave {j}) p.x :=
  p.restore_sym (s := {j}) (p.valid.shape.single j _ p.hx) (by price [T.prices])

lemma peel_wave {s} (hs : mid s) :
    K.CJ p.x (p.k.u.stripped p.k.p s) (vecMap p.ev (T.wave s)) := by
  apply (p.cj_peel (s := s)).mpr
  have h := p.cj_wave hs
  rw [p.agree.metric s hs, p.M] at h
  rw [wave, vec_smul, RingHom.map_pow, smul_smul]
  exact h

/-- For a quantity of weight n on a slot of size at least n,
the scaling back to physical is by O(s) times L^(n-|s|). -/
lemma weight_factor (s : Chord) (n : ℕ) (hn : n ≤ s.card) :
    p.nominal.L^n * p.nominal.M s = p.O s * p.ev (T.Li ^ (s.card - n)) := by
  rw [p.M, RingHom.map_pow, ← pow_mul_pow_sub (p.ev T.Li) hn, mul_left_comm]
  change _ * (p.ev T.L ^ n * _) = _
  rw [← mul_assoc (p.ev T.L ^ n), ← mul_pow, p.L_inv, one_pow, one_mul]

lemma peel_force :
    K.CJ p.x (peel p.k univ p.k.u.force) (vecMap p.ev T.force) := by
  apply p.cj_peel.mpr
  rw [force, vec_smul, smul_smul]
  have h := p.cj_force
  rw [p.agree.force, p.weight_factor _ _ (by decide)] at h
  exact h

end Point

/-- Hence the physical waves, in all middle slots, were plotted
(after stripping), with some uniform cost, after all. -/
lemma wave_mild (T : Theatre play) {s} (hs : mid s) :
    ∃ a, T.Mild a (fun k => k.u.stripped k.p s) :=
  (T.global.vector (T.wave s)).imp fun _ => RepC.mild fun i p => p.peel_wave hs i

/-- Local force cost, allowing extra smallness at some slots. -/
lemma force_cost (s : Set T.Point) (w : Slot → ℝ)
    (h : ∀ j, (cost s).vec (w j + (T.e-1)) (T.single j)) :
    (cost s).vec (2 + ∑ j, w j) T.force := by
  have d := deluxe s
  have st := (wider s).stage T.stage d.slope
  have g := st.force_cost T.backdrop_spec.1 (fun _ => d.vector _) w
    (fun j => by rw [T.backdrop_spec.2]; exact h j)
  exact (g.smul (square_pay (restrict T.Li_pay s))).mono (by price [T.prices])

lemma force_pay (T : Theatre play) : T.W.vec (2 + 4*play.h) T.force := by
  have g := force_cost Set.univ (fun _ => play.h) T.single_pay
  simpa only [W, sum_const, card_slot_univ, nsmul_eq_mul, Nat.cast_ofNat] using g

lemma force_mild (T : Theatre play) :
    T.Mild (2 + 4*play.h) (fun k => peel k univ k.u.force) :=
  RepC.mild (fun i p => p.peel_force i) T.force_pay

lemma strip_mild (T : Theatre play) :
    T.Mild (2 + 4*play.h) (fun k => k.p.strip k.u.force) := by
  simpa only [peel_top] using T.force_mild

namespace Point
variable (p : T.Point) {u : ℋ Burst} {j : Slot}

/-- If muted along a ray through x then the slow wave has zero
jet, at every point on the segment. -/
lemma mute_slot {x : ℋ (X 4)} {v : Ten Germ}
    (hu : K.CJ p.x (u.stripped p.k.p {j}) v)
    (hy : Sight.Seg (p.k.p.eye j.1) x p.x) (m : Burst.Mute p.k.p u j x) :
    v = 0 := by
  refine (p.unit_o {j}).smul_left_cancel.mp ?_
  rw [smul_zero, ((p.cj_peel (s := {j}) (f := u.wave {j})).mp hu).zero_iff]
  intro w
  have h := m (p.x 1) (p.hx.coord _) w
  exact h.congr (((p.valid.polar.eye _).seg_atV hy).mono fun e => by rw [e])

/-- Mute → the given slot can take arbitrarily small prices at the point;
so too the force. -/
lemma force_mute (m : Burst.Mute p.k.p p.k.u j p.x) :
    K.Negl (p.k.u.force p.x) := by
  have zero : vecMap p.ev (T.single j) = 0 := by
    rw [single, vec_smul, p.mute_slot ((T.raw_rep j).cj p) (.refl _ p.hx) m, smul_zero]
  have cheap (a : ℝ) : T.Wjet.vec a (vecMap p.ev T.force) := by
    let w (l : Slot) := play.h + if l = j then a - 2 - 4*play.h else 0
    have sw : 2 + ∑ l, w l = a := by
      simp only [w, sum_add_distrib, sum_ite_eq', sum_const, card_slot_univ,
        nsmul_eq_mul, Nat.cast_ofNat, ite_eq_left (mem_univ j)]
      ring
    have k : ∀ l, (cost {p}).vec (w l + (T.e-1)) (T.single l) := by
      intro l i q hq
      rcases Set.mem_singleton_iff.mp hq with rfl
      by_cases e : l = j
      · have z : q.ev (T.single j i) = 0 := congrFun zero i
        rw [e, z]
        exact .zero
      · simp only [w, ite_eq_right e, add_zero]
        exact at_pt (T.single_pay l i) q
    rw [← sw]
    exact fun i => force_cost _ w k i p rfl
  have z : vecMap p.ev T.force = 0 :=
    funext fun i => jet_separates T.d _ (fun a => cheap a i)
  exact (p.cj_peel.mp p.peel_force).zero_iff.mp (by rw [z, smul_zero]) []

end Point

section
variable {e d h : ℝ} {n : ℋ Base} {p : ℋ Polar} {u : ℋ Burst}

/-- Theatre without variation. -/
def dim (v : Speeds e d) (h : ℝ) : Theatre (.dim h) := ⟨e, d, v⟩

def dimSample (v : Speeds e d) (s : Valid e d n p u h) : (dim v h).Sample :=
  ⟨⟨p, u, n⟩, s⟩

end
end

/-!
# Physical velocity

A lit point also has variation `v` obtained (in the relevant
components) by tiny-arc differentiation of physical solutions. We apply the dirty
solution above all along that arc. The phases are fixed on it,
giving plots in both physical and stripped conventions. Moreover
the base and singles agree at arc zero with the given nominal ones,
all as physical jets. So by pointwise lineup uniqueness the entire
lineup agrees.

Transfer of the shell to the velocity is in the physical convention.
For estimates we differentiate in the stripped convention; our
complete-space construction of dirty solutions ensured uniform prices
even for mixed waves. This gives us the local hypotheses we'll need
to run calibration a second time over dual numbers.
-/

/-! ## Naturality

Here nothing is being scaled. We will transport the shell first
from physical solutions along an arc to the shell over the arc ring;
then to the velocity. For the constraint it suffices always to
consider single slots and use the linearization. -/

section Transfer
omit [Epoch] [Ladder]

variable {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
variable {D : Diff (Fin 4) R} {E : Diff (Fin 4) S}
variable {P : RateLink 0 D E}
variable {b : Sheet R} {b' : Sheet S}

lemma fields_vec (g : P.Fields b b') : P.vec 0 b b' := by
  have f := g.f
  have l := g.lam
  rw [mul_zero] at f l
  intro i
  cases i with
  | g i => exact g.metric i
  | a i => exact g.aux i
  | lam => exact l
  | f i => exact f i

variable {a : Chord → Ten R} {a' : Chord → Ten S}

private lemma take_coeff {x : ι → Band R} {y : ι → Band S}
    (h : (P.nil 0).vec (2*0) x y) (s) : P.vec 0 (coeffV x s) (coeffV y s) := by
  intro i
  simpa only [Pi.zero_apply, sum_const_zero, add_zero, mul_zero, coeffV] using h i s

lemma stitch_F (g : b.Good) (g' : b'.Good) (f : P.Fields b b')
    (ha : ∀ s, mid s → P.vec 0 (a s) (a' s)) (s) :
    P.vec 0 (coeffV ((stitch b a).F D.nil) s)
      (coeffV ((stitch b' a').F E.nil) s) := by
  have k : (P.nil 0).vec 0 (stitch b a) (stitch b' a') := by
    intro i u
    rw [stitch_coeff, stitch_coeff]
    simp only [Pi.zero_apply, sum_const_zero, add_zero]
    split
    · exact fields_vec f i
    next he =>
      split
      · exact P.zero'
      next ht =>
        cases i with
        | g j => exact ha u ⟨he, ht⟩ j
        | _ => exact P.zero'
  have l := k.increment.nil_fields ((lineup b a).good g) ((lineup b' a').good g')
    (by rw [stitch_empty, stitch_empty]; exact f)
  exact take_coeff l.F s

lemma Shell.transfer {v : Ten R} {v' : Ten S}
    (sh : Shell D (stitch b a) v) (u : P.Unique)
    (g : b.Good) (g' : b'.Good) (f : P.Fields b b')
    (ha : ∀ s, mid s → P.vec 0 (a s) (a' s)) (hv : P.vec 0 v v') :
    Shell E (stitch b' a') v' where
  eq s hs := u.vec (stitch_F g g' f ha s) (by rw [sh.eq s hs]; exact .zero)
  top := u.vec (stitch_F g g' f ha univ).neg (by rw [sh.top]; exact hv)

lemma shell_pi {b : Sheet (ι → R)} {a : Chord → Ten (ι → R)} {v : Ten (ι → R)}
    (g : b.Good)
    (sh : ∀ t, Shell D (stitch (evalPi b t) (fun s => evalPi (a s) t)) (evalPi v t)) :
    Shell D.pi (stitch b a) v := by
  have k (t : ι) (s : Chord) := stitch_F g (Sheet.good_pi.mp g t) (g.pi_link D t)
    (a' := fun u => evalPi (a u) t) (fun _ _ => RateLink.vec_pi D t _) s
  constructor
  · intro s hs
    refine funext fun i => funext fun t => ?_
    exact (k t s i).trans (congrFun ((sh t).eq s hs) i)
  · refine funext fun i => funext fun t => ?_
    exact ((k t univ).neg i).trans (congrFun (sh t).top i)

/-- Singleton constraint. -/
def cslot (D : Diff (Fin 4) R) (b : Sheet R) (v : Ten R) : Four R :=
  b.linC D (Sheet.wave v)

lemma stitch_C (g : b.Good) (j : Slot) :
    coeffV ((stitch b a).C D.nil) {j} = cslot D b (a {j}) := by
  rw [Sheet.singleton_C _ ((lineup b a).good g), stitch_empty,
    stitch_mid _ _ (mid_single j)]
  rfl

lemma cslot_transfer (f : P.Fields b b') {v : Ten R} {v' : Ten S}
    (h : P.vec 0 v v') :
    P.vec 0 (cslot D b v) (cslot E b' v') := by
  simpa only [cslot, add_zero] using f.linC h.wave

lemma cslot_pi (b : Sheet (ι → R)) (g : b.Good) (v : Ten (ι → R)) (t : ι) :
    evalPi (cslot D.pi b v) t = cslot D (evalPi b t) (evalPi v t) :=
  funext (cslot_transfer (g.pi_link D t) (RateLink.vec_pi D t v))

lemma cslot_fst (b : Sheet R[ε]) (g : b.Good) (v : Ten R[ε]) :
    fstV (cslot D.onDual b v) = cslot D b.fst (fstV v) :=
  let via_link : ∀ {x : Four R[ε]} {y}, (RateLink.atFst D).vec 0 x y → fstV x = y :=
    fun h => funext h
  via_link (cslot_transfer (g.fst_link D) (RateLink.vec_fst D v))

end Transfer

/-! ## Actual (unreset) lineup in dual numbers -/

namespace Point
variable {play : Play} {T : Theatre play} (p : T.Point)

lemma nom_good : (Base.germ p.k.u.b p.x).Good :=
  (p.valid.regular.toOk.funded p.hx le_rfl).toGood

lemma cj_constraint (j : Slot) : K.CJ p.x (p.k.u.constraint j)
    (cslot del (Base.germ p.k.u.b p.x) (Jc p.x (p.k.u.wave {j}))) :=
  (p.valid.regular.toOk.lift p.hx).linCℂ (p.cj_wave (mid_single j))

end Point

variable {T : Theatre .lit}

namespace Point
variable (p : T.Point)

/-- Base for physical paired lineup. -/
def ba : Sheet DGerm := Base.paired p.k.u.b p.k.v.b p.x

/-- Proper wave coefficients at given base and slot parameters. -/
def acted (s : Chord) : Ten DGerm :=
  pairVar (Jc p.x (p.k.u.wave s)) (Jc p.x (p.k.v.wave s))

def source : Ten DGerm :=
  pairVar (Jc p.x p.k.u.force) (Jc p.x p.k.v.force)

def constraint (j : Slot) : Four DGerm := cslot dualDiff p.ba (p.acted {j})

lemma ba_good : p.ba.Good := Sheet.good_dual.mpr p.nom_good

lemma constraint_fst (j : Slot) :
    K.CJ p.x (p.k.u.constraint j) (fstV (p.constraint j)) := by
  unfold constraint
  rw [cslot_fst _ p.ba_good]
  exact p.cj_constraint j

end Point

/-! ## Arc differentiation -/

namespace Sample
open scoped Dominance

variable (r : T.Sample)

/-- Fix one dirty solution arc per sample. -/
def gain : ℋ ℝ := r.lit.motion.choose
def arc : ℋ (ℝ → Burst) := r.lit.motion.choose_spec.choose

lemma motion : Motion T.e T.d r.k.p r.k.u r.k.v r.gain r.arc :=
  r.lit.motion.choose_spec.choose_spec

lemma polar : Polar.Path .arc (fun _ => r.k.p) where
  same _ _ := .all ⟨rfl, rfl⟩
  freq := .const r.valid.polar.freq.bd.modt
  inv := .const (by dominance only [r.valid.polar.freq])
  plot j _ hx := .const ((T.a_mild j).regular (r.pt hx)).kval.modt
  close _ _ _ _ _ := by simp only [sub_self]; exact Fine.zero

/-- See it as a move in a dimmed theatre. Same speeds,
fixed sample reference as reference throughout. Nominal budget 10. -/
def move : (dim T.speeds 10).Move where
  m := .arc
  path := fun t => ⟨r.k.p, r.arc t, r.k.u.b⟩
  adm := fun t ht => (dimSample _ (r.motion.valid t ht)).adm
  polar := polar r
  fixed := fun _ _ => .all rfl
  base := r.motion.base_plot
  single j x hx := (Plot.const ((r.pt hx).inv_sym {j}).kval.modt).smul
    (r.motion.single_plot j x hx)
  help := trivial

end Sample

abbrev arcDiff : Diff (Fin 4) K.ArcJet := del.pi

/-- Velocity link (no reset). -/
def link (g : ℋ ℝ) : RateLink 0 arcDiff dualDiff := K.velocity g 0

def ja (x : ℋ (X 4)) (f : ℋ (ℝ → CT)) : Ten K.ArcJet :=
  fun i t => Jc x (f t.val) i

namespace Point
variable (p : T.Point)

section
variable (f : Burst → CT) (s : Chord) {a : ℝ}
variable (h : (dim T.speeds 10).Mild a (fun k => peel k s (f k.u)))
    (tan : Ev (f p.k.v = p.gain • K.pcoeff .arc (fun t => f (p.arc t)) 1))
include h tan

/-- Differentiating in the peeled convention preserves the slow
symbol rate. -/
lemma vary : K.Sym T.d (100+a) (peel p.k s (f p.k.v)) p.x := by
  have k : K.Sym T.d a (K.pcoeff .arc (fun t => peel p.k s (f (p.arc t))) 1) p.x :=
    sym_pcoeff (m := .arc) (fun t ht => h.regular (p.move.pt t ht p.hx)) 1
  apply ((Gauge.Sym.kconst p.motion.cost).ksmul k).congr
  refine tan.mono fun e => Filter.Eventually.of_forall fun y => ?_
  let L : CT →ₗ[ℝ] CT := {
    toFun := peel p.k s
    map_add' _ _ := funext fun _ => smul_add ..
    map_smul' r v := funext fun x => smul_comm (oscInv p.k s x) r (v x) }
  change L (f p.k.v) y = p.gain • K.pcoeff .arc (fun t => L (f (p.arc t))) 1 y
  rw [e, map_smul, ← pcoeff_map]
  rfl

/-- Differentiating in the physical convention is the velocity
link, provided the zero parameter agrees with nominal. -/
lemma follow (e : Jc p.x (f (p.arc 0)) = Jc p.x (f p.k.u)) :
    (link p.gain).vec 0 (ja p.x (fun t => f (p.arc t)))
      (pairVar (Jc p.x (f p.k.u)) (Jc p.x (f p.k.v))) := by
  have d : T.d ≤ 1 := by price [T.prices]
  have reg (t : ℋ ℝ) (ht : K.PlotDom .arc t) (y : ℋ (X 4)) (hy : World y) :
      K.Sym 1 a (f (p.arc t)) y :=
    (p.pt hy).restore_sym (s := s) (h.regular (p.move.pt t ht hy)) d
  have plot (y : ℋ (X 4)) (hy : World y) : K.Plot .arc (fun t => f (p.arc t) y) := by
    have g : K.Plot .arc (fun t => peel p.k s (f (p.arc t)) y) := h.plot p.move y hy
    have m : K.Modt (osc p.k s y) := ((p.pt hy).osc_sym s).kval.modt
    simpa only [restore_peel] using (Plot.const m).smul g
  rw [← e]
  refine (velocity_cj p.motion.cost.modt Negl.zero.modt
    (z := ja p.x (fun t => f (p.arc t)))
    (fun t => CJ.of_sym (reg _ t.property _ p.hx))).mpr
    ⟨plots_pds reg plot p.hx, CJ.of_sym (reg _ Bd.zero _ p.hx), ?_⟩
  simp only [zero_mul, zero_smul, sub_zero]
  exact cj_congr (CJ.of_sym (p.restore_sym (p.vary f s h tan) d)) (tan.mono fun k => congrFun k)

end

lemma tan_wave (s) :
    Ev (p.k.v.wave s = p.gain • K.pcoeff .arc (fun t => (p.arc t).wave s) 1) :=
  p.motion.tangent.mono fun e => congrArg (fun v => v.wave s) e

lemma tan_force :
    Ev (p.k.v.force = p.gain • K.pcoeff .arc (fun t => (p.arc t).force) 1) :=
  p.motion.tangent.mono fun e => congrArg Burst.force e

lemma cj_force_v : K.CJ p.x p.k.v.force (Jc p.x p.k.v.force) :=
  CJ.of_sym (p.restore_sym (p.vary Burst.force univ (force_mild _) p.tan_force)
    (by price [T.prices]))

lemma v_single (j : Slot) :
    K.Sym T.d 109 (p.k.v.stripped p.k.p {j}) p.x :=
  (p.vary (fun u => u.wave {j}) {j} (raw_mild _ j) (p.tan_wave {j})).kmono
    (by simp only [Play.h]; price)

lemma v_wave {s} (hs : mid s) : ∃ a, K.Sym T.d a (p.k.v.stripped p.k.p s) p.x :=
  let ⟨_, h⟩ := (dim T.speeds 10).wave_mild hs
  ⟨_, p.vary (fun u => u.wave s) s h (p.tan_wave s)⟩

lemma u_wave {s} (hs : mid s) : ∃ a, K.Sym T.d a (p.k.u.stripped p.k.p s) p.x :=
  (T.wave_mild hs).imp fun _ h => h.regular p

def arcBase : Sheet K.ArcJet :=
  Base.path (fun t => (p.arc t).b) p.x

def arcWave (s : Chord) : Ten K.ArcJet := ja p.x (fun t => (p.arc t).wave s)

def arcForce : Ten K.ArcJet := ja p.x (fun t => (p.arc t).force)

lemma arc_good : p.arcBase.Good :=
  Sheet.good_pi.mpr (fun t => (p.move.pt t.val t.property p.hx).nom_good)

lemma on_shell :
    Shell arcDiff (stitch p.arcBase p.arcWave) p.arcForce :=
  shell_pi p.arc_good fun t => shell ((p.motion.valid _ t.property).shell _ p.hx)

lemma arc_constraint (j) (t : K.Param .arc) : K.CJ p.x ((p.arc t.val).constraint j)
    (evalPi (cslot arcDiff p.arcBase (p.arcWave {j})) t) := by
  unfold arcDiff
  rw [cslot_pi _ p.arc_good]
  exact (p.move.pt _ t.property p.hx).cj_constraint j

lemma zero_single (j) :
    Jc p.x ((p.arc 0).wave {j}) = Jc p.x (p.k.u.wave {j}) := by
  unfold Jc
  funext i
  refine jet_unique_world (d := 1) (a := -1+10) (b := -1+0.006) (by price)
    (fun _ hy => ((p.move.pt 0 Bd.zero hy).single_wave j).apply i)
    (fun _ hy => ((p.pt hy).single_wave j).apply i) (fun y hy => ?_) p.hx
  exact fun a => Bd.coord (p.motion.single j _ hy a) i

lemma fields :
    (link p.gain).Fields p.arcBase p.ba :=
  let m := p.motion
  Base.arc_fields m.cost.modt Negl.zero.modt
    p.valid.regular.toOk p.lit.window.clean.sized
    (fun t ht => (m.valid t ht).regular.toOk)
    (fun t ht y hy => ((m.valid t ht).close y hy).mono (by price))
    m.base_plot m.base m.base_var p.hx

lemma zero_base :
    Base.germ (p.arc 0).b p.x = Base.germ p.k.u.b p.x :=
  funext fun i => (velocity_fst (fields_vec p.fields i)).symm

/-- The arc starts at true nominal even in mid slots and force:
compare both via `match_burst`, using hypotheses only on base
and singleton matching and the hypotheses on each solution. -/
lemma at_zero :
    (∀ s, mid s → Jc p.x ((p.arc 0).wave s) = Jc p.x (p.k.u.wave s)) ∧
    Jc p.x (p.arc 0).force = Jc p.x p.k.u.force :=
  let h := p.motion.valid _ .zero
  let g := p.match_burst h.shape (h.shell _ p.hx) p.zero_base p.zero_single
  ⟨fun s hs => (g.metric s hs).trans (p.agree.metric s hs).symm,
    g.force.trans p.agree.force.symm⟩

lemma wave_link {s} (hs : mid s) :
    (link p.gain).vec 0 (p.arcWave s) (p.acted s) := by
  obtain ⟨_, h⟩ := (dim T.speeds 10).wave_mild hs
  exact p.follow (fun u => u.wave s) s h (p.tan_wave s) (p.at_zero.1 s hs)

lemma force_link :
    (link p.gain).vec 0 p.arcForce p.source :=
  p.follow Burst.force univ (force_mild _) p.tan_force p.at_zero.2

/-- Shell differentiates on the nose in physical jets. -/
lemma shell :
    Shell dualDiff (stitch p.ba p.acted) p.source :=
  p.on_shell.transfer (P := link p.gain) velocity_unique
    p.arc_good p.ba_good p.fields
    (fun _ hs => p.wave_link hs) p.force_link

lemma constraint_link (j) :
    (link p.gain).vec 0 (cslot arcDiff p.arcBase (p.arcWave {j})) (p.constraint j) :=
  cslot_transfer p.fields (p.wave_link (mid_single j))

lemma constraint_snd (j) :
    K.CJ p.x (p.gain • K.pcoeff .arc (fun t => (p.arc t).constraint j) 1)
      (sndV (p.constraint j)) := by
  have l := ((velocity_cj p.motion.cost.modt Negl.zero.modt
    (f := fun t => (p.arc t).constraint j) (p.arc_constraint j)).mp (p.constraint_link j)).2.2
  simpa only [zero_mul, zero_smul, sub_zero] using l

end Point

section
omit [Epoch] [Ladder]

def val0 : Germ →+* K.A ℂ := (Jet.eval₀ (S := ℚ)).toRingHom

/-- Price the value alone of a physical germ. -/
def valueWorth : Worth Germ where
  pay a z := Scale.A.Bd a (val0 z)
  mono' h := h.mono
  zero' := by rw [RingHom.map_zero]; exact .zero
  add' h g := by rw [RingHom.map_add]; exact h.add g
  mul' h g := by rw [RingHom.map_mul]; exact h.mul g
  rat' q := JBd.val ((K.jetWorth (ι := Fin 4) 0).rat' q)

lemma value_wider (c : ℝ) : Wider valueWorth (K.jetWorth c) := fun _ _ h => JBd.val h

lemma value_pay {a : ℝ} {x : ℋ (X 4)} {ι : Type} [Fintype ι] {f : ℋ (X 4 → ι → ℂ)}
    {v : ι → Germ} (j : K.CJ x f v) (k : K.Bd a (f x)) :
    valueWorth.vec a v := by
  intro i
  have e : K.asc (f x i) = val0 (v i) := (j i).val
  change Scale.A.Bd _ (val0 _)
  exact e ▸ ((asc_bd (k.coord i).modt).mpr (k.coord i))

end

namespace Point
variable (p : T.Point)

/-- Small physical constraint (on values) on both projections. -/
lemma constraint_price (j) :
    (valueWorth.dual variationGap).vec (-1.973 * Ep.b)
      (coeffV ((stitch p.ba p.acted).C dualDiff.nil) {j}) := by
  rw [stitch_C p.ba_good]
  change (valueWorth.dual _).vec _ (p.constraint j)
  have fst := value_pay (p.constraint_fst j) (p.lit.constraint j _ p.hx)
  have snd : valueWorth.vec (-0.078 * Ep.b) (sndV (p.constraint j)) := by
    apply value_pay (p.constraint_snd j)
    simp only [Pi.smul_apply, pcoeff_apply]
    exact p.motion.constraint j _ p.hx
  exact fun i => ⟨(fst i).mono (by price), (snd i).mono (by price)⟩

end Point

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Theatre
