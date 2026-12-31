module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.BV
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveAngle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Pouring profiles

Reflecting proof, ADS isynth. Bounds on thin-band profiles carrying
longitude cusp estimates. We use rescaled latitude derivatives and
polynomial weights. Important here are the variable-width
coordinate changes to pass from the profile of a single envelope
(in adapted oscillator coordinates) to the common beam scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow

section
open ZoomCalc Ultra

variable [Zoom]

abbrev Sheet := K → K → K

def mer (f : Sheet) (y φ : K) := slope (fun t => f t φ) y
def lat (f : Sheet) (y : K) := slope (f y)

/-- Bandwidth; support condition on the vertical coordinate. -/
structure Warp (p : ℝ) (f : Sheet) : Prop where
  periodic (y) : PeriodicAngle (f y)
  lifts : Lifts (Function.uncurry f)
  hol (x) : Hol (Function.uncurry f) (disc p x)
  off {y} : ¬Price 0 y → ∀ φ, f y φ = 0

/-- Polynomial weight. -/
def bag (y : K) (d : ℕ) := ((1 + |y|)^d)⁻¹

def Dry (b : Budget) (n : ℕ) (M : K) (f : Sheet) : Prop :=
  ∀ y d, Fret b n (bag y d * M) (f y)

/-- Thin-band profile control: size `M` up to the budget `b`; longitude
regularity through `n` (two means bounded variation of the derivative)
through `k` vertical derivatives. -/
structure Pour (p : ℝ) (b : Budget) (n k : ℕ) (M : K) (f : Sheet) : Prop where
  warp : Warp p f
  bound (i) : i ≤ k → Dry b n M ((mer^[i]) f)

variable {p : ℝ} {f g : Sheet} {u : K → K}

/-! ### Band calculus -/

namespace Warp

theorem zero : Warp p (fun _ _ => 0) := ⟨fun _ => fun _ _ _ => rfl, .const _, fun _ => .const _,
  fun _ _ => rfl⟩

theorem sub (h : Warp p f) (k : Warp p g) : Warp p (fun y φ => f y φ - g y φ) :=
  ⟨fun y => (h.periodic y).sub (k.periodic y), h.lifts.sub k.lifts,
   fun x => (h.hol x).sub (k.hol x),
   fun a φ => by rw [h.off a, k.off a, sub_self]⟩

theorem mul (h : Warp p f) (k : Ribbon p u) : Warp p (fun y φ => u φ * f y φ) :=
  ⟨fun y => k.periodic.mul (h.periodic y), (LiftsOn.id.snd.post k.lifts).mul h.lifts,
   fun x => ((k.hol x.2).comp Hol.id.snd (by rw [disc_prod]; exact fun _ a => a.2)).mul (h.hol x),
   fun a φ => by rw [h.off a, mul_zero]⟩

theorem y_mul (h : Warp p f) : Warp p (fun y φ => y * f y φ) :=
  ⟨fun y _ _ a => congrArg (y * ·) (h.periodic y _ a), LiftsOn.id.fst.mul h.lifts,
    fun x => Hol.id.fst.mul (h.hol x), fun a φ => by rw [h.off a, mul_zero]⟩

theorem ribbon (h : Warp p f) (y) : Ribbon p (f y) where
  periodic := h.periodic y
  lifts := ((LiftsOn.const y).pair .id).post h.lifts
  hol φ := (h.hol (y, φ)).comp ((Hol.const y).pair .id)
    (by rw [disc_prod]; exact fun _ a => ⟨mem_disc_self, a⟩)

theorem strip (h : Warp p f) (φ) : Lifts (fun y => f y φ) :=
  (LiftsOn.id.pair (.const φ)).post h.lifts

theorem holY (h : Warp p f) (y φ) : HolAt (fun t => f t φ) y :=
  ⟨p, (h.hol (y, φ)).comp (Hol.id.pair (.const φ))
    (by rw [disc_prod]; exact fun _ a => ⟨a, mem_disc_self⟩)⟩

theorem point (h : Warp p f) (x) : HolAt (Function.uncurry f) x := ⟨p, h.hol x⟩

variable [ArcTheory]

theorem has (h : Warp p f) (y φ) : HasDifZ (fun t => f t φ) y 1 (mer f y φ) :=
  (h.holY y φ).hasDifZ 1

open Function in
theorem mer_eq (h : Warp p f) :
    uncurry (mer f) = (fun x => difZ (uncurry f) x (1, 0)) :=
  funext fun x => (((HasDifZ.id (x := x.1) (v := 1)).pair (.const x.2)).comp (h.point _)).difZ

open Function in
theorem lat_eq (h : Warp p f) :
    uncurry (lat f) = (fun x => difZ (uncurry f) x (0, 1)) :=
  funext fun x => (((HasDifZ.const (x := x.2) (v := 1) x.1).pair .id).comp (h.point _)).difZ

theorem mer_mul (h : Warp p f) (v : K → K) :
    mer (fun y φ => v φ * f y φ) = fun y φ => v φ * mer f y φ :=
  funext fun _ => funext fun _ => ((h.has _ _).const_smul _).difZ

open Function

variable [TransferTheory] [FilterTheory]

private theorem warp_d (h : Warp p f) (v) (e : uncurry g = fun x => difZ (uncurry f) x v)
    (per : ∀ y, PeriodicAngle (g y)) : Warp p g := by
  refine ⟨per, ?_, ?_, ?_⟩
  · rw [e]
    exact (h.lifts.difZ_local (fun x _ => ⟨Set.subset_univ _, h.hol x⟩)).comp
      (f := fun x => (x, v))
      (LiftsOn.id.pair (.const v)) (fun _ _ => ⟨trivial, trivial⟩)
  · intro x
    rw [e]
    exact (h.hol x).hol_difZ_const (.disc ..) _
  intro y a φ
  change uncurry g (y, φ) = 0
  rw [e]
  apply HasDifZ.difZ
  refine (HasDifZ.const 0).congr ?_
  filter_upwards [disc_mem_nhdsZ 0] with x hx
  rw [disc_prod] at hx
  exact (h.off (fun t => a (by
    simpa using t.sub (mem_disc.mp hx.1).price)) x.2).symm

theorem y (h : Warp p f) : Warp p (mer f) :=
  h.warp_d _ h.mer_eq (fun _ φ _ a =>
    congrArg (fun v => slope v _) (funext fun y => h.periodic y φ a))

theorem lon (h : Warp p f) : Warp p (lat f) :=
  h.warp_d _ h.lat_eq (fun y φ _ a =>
    slope_period (h.ribbon y) (fun _ => h.periodic y _ a) φ)

theorem comm (h : Warp p f) : mer (lat f) = lat (mer f) := by
  apply uncurry_injective
  rw [h.lon.mer_eq, h.y.lat_eq, h.lat_eq, h.mer_eq]
  exact funext fun x => (h.point x).difZ_comm ..

end Warp

variable {b : Budget} {M N : K} {n k : ℕ}

namespace Dry

theorem mono (h : Dry b n M f) (a : M ≲ₖ[b] N) : Dry b n N f :=
  fun y d => (h y d).mono (.mul .rfl a)

theorem fret (h : Dry b n M f) (y) : Fret b n M (f y) := by
  simpa only [bag, pow_zero, inv_one, one_mul] using h y 0

theorem mul [Wispy b] [IntegrationTheory] [GenericTheory] (h : Dry b n M f) (s : Fret b n N u) :
    Dry b n (N*M) (fun y φ => u φ * f y φ) :=
  fun y d => by rw [mul_left_comm]; exact s.mul (h y d)

end Dry

namespace Pour

theorem mono (h : Pour p b n k M f) (a : M ≲ₖ[b] N) : Pour p b n k N f :=
  ⟨h.warp, fun i l => (h.bound i l).mono a⟩

theorem up (h : Pour p b n k M f) {c} (a : b ≤ c) : Pour p c n k M f :=
  ⟨h.warp, fun i l y d => (h.bound i l y d).up a⟩

theorem down (h : Pour p b n k M f) {m} (a : m ≤ n) : Pour p b m k M f :=
  ⟨h.warp, fun i l y d => (h.bound i l y d).down a⟩

theorem cut (h : Pour p b n k M f) {i} (a : i ≤ k) : Pour p b n i M f :=
  ⟨h.warp, fun j l => h.bound j (l.trans a)⟩

theorem dry (h : Pour p b n k M f) : Dry b n M f :=
  h.bound 0 (Nat.zero_le _)

theorem eq (h : Pour p b n k M f) (e : ∀ y φ, g y φ = f y φ) :
    Pour p b n k M g := (funext fun y => funext (e y)) ▸ h

theorem build (h : Warp p f) (d : Dry b n M f) (step : ∀ i, i < k → Pour p b n i M (mer f)) :
    Pour p b n k M f := by
  refine ⟨h, ?_⟩
  rintro (_|i) l
  · exact d
  rw [Function.iterate_succ_apply]
  exact (step i l).bound i le_rfl

theorem zero : Pour p b n k M (fun _ _ => 0) := by
  induction k using Nat.strong_induction_on with | h k ih =>
  refine build .zero (fun _ _ => .zero) (fun i l => ?_)
  exact (ih i l).eq (fun _ _ => (HasDifZ.const _).difZ)

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem y (h : Pour p b n k M f) {i} (a : i < k) : Pour p b n i M (mer f) :=
  ⟨h.warp.y, fun j l => by
    rw [← Function.iterate_succ_apply]
    exact h.bound _ (l.trans_lt a)⟩

variable [IntegrationTheory] [GenericTheory]

theorem sub (h : Pour p b n k M f) (t : Pour p b n k M g) :
    Pour p b n k M (fun y φ => f y φ - g y φ) := by
  induction k using Nat.strong_induction_on generalizing f g with | h k ih =>
  refine build (h.warp.sub t.warp) (fun y d => (h.dry y d).sub (t.dry y d)) (fun i l => ?_)
  exact (ih i l (h.y l) (t.y l)).eq (fun _ _ =>
    ((h.warp.has _ _).sub (t.warp.has _ _)).difZ)

theorem neg (h : Pour p b n k M f) : Pour p b n k M (fun y φ => -f y φ) := by
  simpa only [zero_sub] using zero.sub h

theorem add (h : Pour p b n k M f) (t : Pour p b n k M g) :
    Pour p b n k M (fun y φ => f y φ + g y φ) := by
  simpa only [sub_neg_eq_add] using h.sub t.neg

theorem sum {α : Type*} {s : Finset α} {v : α → Sheet}
    (h : ∀ i ∈ s, Pour p b n k M (v i)) :
    Pour p b n k M (fun y φ => ∑ i ∈ s, v i y φ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s ni ih =>
    simp only [Finset.sum_insert ni]
    exact (h i (by simp)).add (ih fun j l => h j (by simp [l]))

variable [Wispy b]

theorem mul (h : Pour p b n k M f) (r : Ribbon p u) (s : Fret b n N u) :
    Pour p b n k (N*M) (fun y φ => u φ * f y φ) := by
  induction k using Nat.strong_induction_on generalizing f with | h k ih =>
  refine build (h.warp.mul r) (h.dry.mul s) (fun i l => ?_)
  rw [h.warp.mer_mul]
  exact ih i l (h.y l)

theorem scale (h : Pour p b n k M f) (c : K) : Pour p b n k (c*M) (fun y φ => c * f y φ) :=
  h.mul (.const _) (.const .rfl)

end Pour

theorem y_bag (y : K) (d : ℕ) : y * bag y (d+1) ≲ₖ[b] bag y d := by
  unfold bag
  rw [pow_succ]
  have t : y ≲ₖ[b] 1 + |y| := .of_abs_le
    ((le_add_of_nonneg_left zero_le_one).trans (le_abs_self _))
  kgrow [t]

theorem bag_mono {x y : K} (h : y ≲ₖ[b] x) (d : ℕ) : bag x d ≲ₖ[b] bag y d := by
  have a : 1 ≲ₖ[b] 1 + |x| := .of_abs_le
    (by rw [abs_one]; exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _))
  have c : x ≲ₖ[b] 1 + |x| := .of_abs_le
    ((le_add_of_nonneg_left zero_le_one).trans (le_abs_self _))
  unfold bag
  kgrow [(a.add (h.trans c).abs).pow d, (show (1 + |y|)^d ≠ 0 by positivity)]

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [Wispy b]

theorem Pour.y_mul (h : Pour p b n k M f) :
    Pour p b n k M (fun y φ => y * f y φ) := by
  induction k using Nat.strong_induction_on generalizing f with | h k ih =>
  refine build h.warp.y_mul (fun y d => ?_) (fun i l => ?_)
  · refine ((Fret.const .rfl).mul (h.dry y (d+1))).mono ?_
    rw [← mul_assoc]
    exact (y_bag ..).mul .rfl
  refine ((h.cut l.le).add (ih i l (h.y l))).eq (fun y φ => ?_)
  simpa only [one_mul] using! (HasDifZ.id.mul (h.warp.has y φ)).difZ

theorem Pour.absorb [RibbonTheory] (h : Pour p b n k M f) {c} (a : High p c) :
    Pour p b n k M (fun y φ => c * lat f y φ) := by
  induction k using Nat.strong_induction_on generalizing f with | h k ih =>
  refine build (h.warp.lon.mul (.const c))
    (fun y d => (h.dry y d).absorb (h.warp.ribbon y) a) (fun i l => ?_)
  rw [h.warp.lon.mer_mul (fun _ => c), h.warp.comm]
  exact ih i l (h.y l)

end

/-! ### Width changes -/

open scoped KArith
open ZoomCalc Ultra

variable [Zoom]

/-- Positive width of unit order. -/
structure Spool (p : ℝ) (b : Budget) (n : ℕ) (u : K → K) : Prop where
  ribbon : Ribbon p u
  pos (x) : 0 < u x
  lower (x) : 1 ≲ₖ[b] u x
  fret : Fret b n 1 u

def wind (u : K → K) (f : Sheet) (y φ : K) := f (u φ * y) φ

variable {p : ℝ} {b : Budget} {f : Sheet} {u v : K → K} {n : ℕ}

namespace Spool

theorem down (h : Spool p b n u) {m} (l : m ≤ n) : Spool p b m u := { h with fret := h.fret.down l }

theorem val (h : Spool p b n u) (x) : u x ≲ₖ[b] 1 := h.fret.val x

theorem one : Spool p b n (fun _ => 1) := ⟨.const _, fun _ => one_pos, fun _ => .rfl, .const .rfl⟩

theorem step (h : Spool p b n u) (l : 1 ≤ n) (x t) : u (x+t) - u x ≲ₖ[b] t := by
  simpa only [one_mul] using h.fret.step l t x

end Spool

theorem Warp.wind' [Wispy b] (h : Warp p f) (w : Spool p b n u) (l : 1 ≤ n) (p₀ : 0 ≤ p) :
    Warp p (wind u f) := by
  have off {y} (a : ¬Price 0 y) (φ) : wind u f y φ = 0 :=
    h.off (fun k => a (by kgrow [k, w.lower φ, wisp_le b])) _
  refine ⟨?_, ?_, ?_, off⟩
  · intro y φ m e
    unfold wind
    rw [w.ribbon.periodic φ e, h.periodic _ φ e]
  · exact (((LiftsOn.id.snd.post w.ribbon.lifts).mul LiftsOn.id.fst).pair LiftsOn.id.snd).post h.lifts
  rintro ⟨y, φ⟩
  rw [disc_prod]
  by_cases a : Price 0 y
  · refine (h.hol (u φ*y, φ)).comp
      ((((w.ribbon.hol φ).comp Hol.id.snd (fun _ d => d.2)).mul Hol.id.fst).pair Hol.id.snd) ?_
    rintro ⟨z, ψ⟩ ⟨d, e⟩
    rw [disc_prod]
    refine ⟨?_, e⟩
    have s := w.step l φ (ψ-φ)
    rw [add_sub_cancel] at s
    change High p (u ψ*z - u φ*y)
    rw [show u ψ*z - u φ*y = u ψ*(z-y)+(u ψ-u φ)*y by karith]
    kgrow [a, s, w.val ψ, wisp_le b, show High p (z-y) from d, show High p (ψ-φ) from e]
  refine (Hol.const 0).congr ?_
  rintro ⟨z, ψ⟩ ⟨d, _⟩
  have d' : Price 0 (z-y) := (mem_disc.mp d).price.mono p₀
  exact (off (fun k => a (by simpa using k.sub d')) ψ).symm

variable [ArcTheory]

theorem Warp.has_line (h : Warp p f) (y φ d) :
    HasDifZ (fun t => f t φ) y d (d * mer f y φ) := by
  have k := (h.holY y φ).hasDifZ d
  rw [(h.holY y φ).difZ_eq_smul] at k
  exact k

theorem Warp.wind_mer (h : Warp p f) (v : K → K) :
    mer (wind v f) = fun y φ => v φ * wind v (mer f) y φ := by
  funext y φ
  have d : HasDifZ (fun t => v φ*t) y 1 (v φ) := by
    simpa using (HasDifZ.id (x := y) (v := 1)).const_smul (v φ)
  exact (d.comp (h.holY _ φ)).difZ.trans (h.has_line _ _ _).difZ

section sample

variable [IntegrationTheory] [GenericTheory]

omit [ArcTheory] in
theorem sample_le {a c x : K} (l : Lifts u) (m : Lifts v)
    (d : ∀ t, HasDifZ u t 1 (v t)) (h : x ∈ Set.Icc a c) :
    |u x| ≤ |u a| + ∫ᶻ t in a..c, |v t| := by
  have := boxZ_pos_of_le (a := a) (b := x) (fun _ => h.1)
  have := boxZ_pos_of_le (a := x) (b := c) (fun _ => h.2)
  rw [← boxZ_add_k (b := x) (m.abs.restrict _)]
  apply (show |u x| ≤ |u a| + |u x - u a| by simpa using abs_add_le (u a) (u x - u a)).trans
  rw [← integralZ_eq_sub (l.restrict _) (m.restrict _) (fun t _ => d t)]
  exact add_le_add le_rfl ((abs_integralZ_le_integralZ_abs (m.restrict _).integrableZ).trans
    (le_add_of_nonneg_right (integralZ_nonneg (m.abs.restrict _).integrableZ
      (fun _ _ => abs_nonneg _))))

variable [Wispy b] {M a c : K}

omit [ArcTheory] in
theorem sample_toll {g : Sheet} (l : Lifts (Function.uncurry f))
    (m : Lifts (Function.uncurry g))
    (d : ∀ x φ, HasDifZ (fun t => f t φ) x 1 (g x φ))
    (t : Toll b M (f a)) (s : ∀ x ∈ Set.Icc a c, Toll b M (g x))
    (ul : Lifts u) (uh : ∀ φ, u φ ∈ Set.Icc a c) (e : c-a ≲ₖ[b] 1) :
    Toll b M (fun φ => f (u φ) φ) := by
  have ac := (uh 0).1.trans (uh 0).2
  have := boxZ_pos_of_le (a := a) (b := c) (fun _ => ac)
  have cost : Toll b M (fun φ => ∫ᶻ x in a..c, |g x φ|) := by
    refine (toll_integral
      (((LiftsOn.id.snd.pair LiftsOn.id.fst).post m.abs).restrict _)
      (fun x hx => (s x (by rwa [boxZ_set_k, Set.uIcc_of_le ac] at hx)).abs)
      (.const M)).mono ?_
    rw [integralZ_const, boxZ_mass, Cart.content_k, smul_eq_mul]
    exact e.mul_left (.abs .rfl)
  refine (t.abs.add cost).cover ((ul.pair .id).post l) (fun φ => .of_abs_le ?_)
  exact (sample_le ((LiftsOn.id.pair (.const φ)).post l) ((LiftsOn.id.pair (.const φ)).post m)
    (fun x => d x φ) (uh φ)).trans (le_abs_self _)

omit [ArcTheory] [IntegrationTheory] [GenericTheory] in
theorem uin {x y : K} (hx : x ∈ Set.Icc a c) (hy : y ∈ Set.Icc a c) :
    Set.uIcc x y ⊆ Set.Icc a c :=
  Set.Icc_subset_Icc (le_min hx.1 hy.1) (max_le hx.2 hy.2)

omit [ArcTheory] in
/-- Sampling the family `f x` at a moving point preserves longitude
bounds, provided we control some additional derivatives in the family
parameter. `g, j` are first and second derivatives.

For second differences:
* differentiate through the moving point to first order, modulo
  acceptable second-order errors;
* the L¹ bound for the second difference in the longitude variable
  persists even after sampling: use one derivative to estimate through
  the sampling range (`sample_toll`).
-/
theorem sample_fret {g j : Sheet} (l : Lifts (Function.uncurry f))
    (m : Lifts (Function.uncurry g))
    (d : ∀ x φ, HasDifZ (fun t => f t φ) x 1 (g x φ))
    (e : ∀ x φ, HasDifZ (fun t => g t φ) x 1 (j x φ))
    (s : ∀ x ∈ Set.Icc a c, Fret b n M (f x))
    (v : ∀ x ∈ Set.Icc a c, ∀ φ, g x φ ≲ₖ[b] M)
    (g₁ : 2 ≤ n → ∀ x ∈ Set.Icc a c, Fret b n M (g x))
    (up : 2 ≤ n → ∀ x ∈ Set.Icc a c, ∀ φ, j x φ ≲ₖ[b] M)
    (w : Fret b n 1 u) (wu : ∀ φ, u φ ∈ Set.Icc a c) (small : c-a ≲ₖ[b] 1) :
    Fret b n M (fun φ => f (u φ) φ) := by
  have ch (φ x y) := chordZ ((LiftsOn.id.pair (.const φ)).post l) (fun t => d t φ) x y
  dsimp only [Function.uncurry] at ch
  have dl := (w.lifts.pair .id).post l
  refine ⟨dl, fun φ => (s _ (wu φ)).val φ, ?_, ?_⟩
  · intro i h φ
    obtain ⟨z, hz, eq⟩ := ch (φ+h) (u φ) (u (φ+h))
    have st := w.step i h φ
    rw [one_mul] at st
    exact Air.asK (((v z (uin (wu _) (wu _) hz) (φ+h)).mul st).add
      ((s _ (wu φ)).step i h φ)) (by karith [eq])
  intro i h
  have i' : 1 ≤ n := by omega
  have slide (φ t) :
      (f (u (φ+t)) (φ+t) - f (u φ) (φ+t)) - g (u φ) φ * (u (φ+t)-u φ) ≲ₖ[b] M*t^2 := by
    obtain ⟨z, hz, eq⟩ := ch (φ+t) (u φ) (u (φ+t))
    rw [eq, ← sub_mul]
    have st := w.step i' t φ
    rw [one_mul] at st
    have tiny : z-u φ ≲ₖ[b] t := (KBound.of_abs_le (Set.abs_sub_left_of_mem_uIcc hz)).trans st
    obtain ⟨y, hy, eq'⟩ := chordZ ((LiftsOn.id.pair (.const (φ+t))).post m)
      (fun x => e x (φ+t)) (u φ) z
    dsimp only [Function.uncurry] at eq'
    rw [sq, ← mul_assoc]
    exact (Air.asK (((up i y (uin (wu _) (uin (wu _) (wu _) hz) hy) (φ+t)).mul tiny).add
      ((g₁ i _ (wu φ)).step i' t φ)) (by karith [eq'])).mul st
  have tw {F : Sheet} (L : Lifts (Function.uncurry F)) :
      Lifts (Function.uncurry fun x => hop h (F x)) :=
    (((LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const h))).post L).sub L).add
      (((LiftsOn.id.fst.pair (LiftsOn.id.snd.sub (.const h))).post L).sub L)
  have aa : a ∈ Set.Icc a c := ⟨le_rfl, (wu 0).1.trans (wu 0).2⟩
  have t := sample_toll (tw l) (tw m)
    (fun x φ => ((d x _).sub (d x φ)).add ((d x _).sub (d x φ)))
    ((s a aa).cost i h) (fun x hx => (g₁ i x hx).cost i h) w.lifts wu small
  have r := w.cost i h
  rw [one_mul] at r
  have both := t.add (r.mul ((w.lifts.pair .id).post m) (fun φ => v _ (wu φ) φ))
  refine (both.add (Toll.ofVal ((hop_lift dl h).sub both.lifts) ?_)).eq
    (fun _ => (add_sub_cancel ..).symm)
  intro φ
  have t' := slide φ (-h)
  rw [neg_sq, ← sub_eq_add_neg] at t'
  exact Air.asK ((slide φ h).add t') (by dsimp only [hop, Function.uncurry]; karith)

end sample

variable [IntegrationTheory] [GenericTheory] [Wispy b] {M : K}

omit [ArcTheory] in
theorem extrema (l : Lifts u) (h : PeriodicAngle u) :
    ∃ i j, ∀ x, u x ∈ Set.Icc (u i) (u j) := by
  have c := (boxZ (-K.pi) K.pi).compact_set
  rw [boxZ_set_k] at c
  obtain ⟨i, _, lo⟩ := c.exists_isMinOn ⟨_, Set.left_mem_uIcc⟩ (l.restrict _)
  obtain ⟨j, _, hi⟩ := c.exists_isMaxOn ⟨_, Set.left_mem_uIcc⟩ (l.restrict _)
  refine ⟨i, j, fun x => ?_⟩
  rw [← h.wrapAngle_eq x]
  have b := Set.Icc_subset_uIcc (abs_le.mp (abs_wrapAngle_le_pi x))
  exact ⟨lo b, hi b⟩

omit [IntegrationTheory] [GenericTheory] in
theorem Warp.ray (h : Warp p f) (x y φ) :
    HasDifZ (fun t => f (t*y) φ) x 1 (y * mer f (x*y) φ) := by
  have d : HasDifZ (fun t => t*y) x 1 y := by
    simpa using (HasDifZ.id.mul (HasDifZ.const (x := x) (v := 1) y))
  exact (h.has_line _ _ _).difZ ▸ d.comp (h.holY _ _)

variable [FilterTheory] [TransferTheory]

theorem Dry.wind' (h : Dry b n M f) (hf : Warp p f)
    (y₁ : Dry b 0 M (mer f)) (full : 2 ≤ n → Pour p b n 2 M f)
    (w : Spool p b n u) : Dry b n M (wind u f) := by
  obtain ⟨i, j, band⟩ := extrema w.fret.lifts w.ribbon.periodic
  intro y d
  have bag' x (l : x ∈ Set.Icc (u i) (u j)) d : bag (x*y) d ≲ₖ[b] bag y d :=
    bag_mono (by kgrow [(w.lower i).trans (.of_le (w.pos i).le l.1)]) _
  have pay d : y * (bag y (d+1) * M) ≲ₖ[b] bag y d * M := by
    rw [← mul_assoc]; exact (y_bag ..).mul .rfl
  refine sample_fret (f := fun x φ => f (x*y) φ)
    (g := fun x φ => y * mer f (x*y) φ) (j := fun x φ => y * (y * mer (mer f) (x*y) φ))
    (((LiftsOn.id.fst.mul (.const y)).pair LiftsOn.id.snd).post hf.lifts)
    ((LiftsOn.const y).mul (((LiftsOn.id.fst.mul (.const y)).pair LiftsOn.id.snd).post hf.y.lifts))
    (fun x φ => hf.ray x y φ)
    (fun x φ => (hf.y.ray x y φ).const_smul y)
    ?_ ?_ ?_ ?_ w.fret band ((w.val _).sub (w.val _))
  · exact fun x l => (h _ d).mono ((bag' x l d).mul .rfl)
  · intro x l φ
    exact (KBound.mul .rfl (((y₁ _ (d+1)).val φ).trans ((bag' x l _).mul .rfl))).trans (pay _)
  · intro e x l
    exact ((Fret.const .rfl).mul
      (((full e).bound 1 (by decide) _ (d+1)).mono ((bag' x l _).mul .rfl))).mono (pay _)
  · intro e x l φ
    have t := (((full e).bound 2 le_rfl _ (d+2)).val φ).trans ((bag' x l _).mul .rfl)
    exact (KBound.mul .rfl ((KBound.mul .rfl t).trans (pay _))).trans (pay _)

variable {k : ℕ}

theorem Pour.wind' (h : Pour p b n k M f) (h₁ : Pour p b 0 (k+1) M f)
    (full : 2 ≤ n → Pour p b n (k+2) M f) (w : Spool p b n u)
    (l : 1 ≤ n) (p₀ : 0 ≤ p) :
    Pour p b n k M (wind u f) := by
  induction k using Nat.strong_induction_on generalizing f with | h k ih =>
  refine build (h.warp.wind' w l p₀)
    (h.dry.wind' h.warp (h₁.bound 1 (by omega)) (fun i => (full i).cut (by omega)) w) ?_
  intro i e
  rw [h.warp.wind_mer]
  have t := ih i e (h.y e) (h₁.y (by omega)) (fun d => (full d).y (by omega))
  simpa only [one_mul] using t.mul w.ribbon w.fret

/-- Bounds to all orders in latitude. -/
abbrev Run (p : ℝ) (b : Budget) (n : ℕ) (M : K) (f : Sheet) :=
  ∀ {k}, Pour p b n k M f

omit [ArcTheory] [IntegrationTheory] [GenericTheory] [Wispy b] [FilterTheory] [TransferTheory] in
theorem Run.reg (h : Run p b n M f) : Warp p f := (h (k := 0)).warp

omit [ArcTheory] [IntegrationTheory] [GenericTheory] [Wispy b] [FilterTheory] [TransferTheory] in
theorem Run.tap (h : Run p b n M f) : Dry b n M f := (h (k := 0)).dry

omit [IntegrationTheory] [GenericTheory] [Wispy b] in
theorem Run.mer' (h : Run p b n M f) : Run p b n M (mer f) := h.y (Nat.lt_succ_self _)

theorem Run.spin (h : Run p b n M f) (w : Spool p b n u) (l : 1 ≤ n) (p₀ : 0 ≤ p) :
    Run p b n M (wind u f) :=
  h.wind' (h.down (Nat.zero_le _)) (fun _ => h) w l p₀

omit [ArcTheory] [FilterTheory] [TransferTheory] in
theorem Spool.mix (h : Spool p b n u) (k : Spool p b n v) {t : K} (ht : t ∈ Set.Icc (0:K) 1) :
    Spool p b n (fun φ => v φ + (u φ - v φ) * t) := by
  have lo φ : min (u φ) (v φ) ≤ v φ + (u φ - v φ)*t := by
    have a := mul_le_mul_of_nonneg_right (min_le_left (u φ) (v φ)) ht.1
    have c := mul_le_mul_of_nonneg_right (min_le_right (u φ) (v φ)) (sub_nonneg.mpr ht.2)
    karith [a, c]
  refine ⟨k.ribbon.add ((h.ribbon.sub k.ribbon).mul (.const t)),
    fun φ => (lt_min (h.pos _) (k.pos _)).trans_le (lo φ), ?_, ?_⟩
  · intro φ
    rcases min_le_iff.mp (lo φ) with a | a
    · exact (h.lower _).trans (.of_le (h.pos _).le a)
    · exact (k.lower _).trans (.of_le (k.pos _).le a)
  · exact k.fret.add (((h.fret.sub k.fret).mul (.const (.of_le ht.1 ht.2))).mono (by
      rw [one_mul]))

variable {N : K}

theorem Run.twin (h : Run p b n M f) (w : Spool p b n u) (z : Spool p b n v)
    (e : Fret b n N (fun φ => u φ - v φ)) (l : 1 ≤ n) (p₀ : 0 ≤ p) :
    Run p b n (N*M) (fun y φ => wind u f y φ - wind v f y φ) := by
  intro k
  induction k using Nat.strong_induction_on generalizing f with | h k ih =>
  have H : Run p b n M (mer f) := h.mer'
  refine Pour.build ((h.reg.wind' w l p₀).sub (h.reg.wind' z l p₀)) ?_ ?_
  · intro y d
    let G (φ t : K) := y * wind (fun x => v x + (u x - v x)*t) (mer f) y φ
    have a : Lifts (Function.uncurry G) :=
      (LiftsOn.const y).mul
        ((((LiftsOn.id.fst.post z.fret.lifts).add
          ((LiftsOn.id.fst.post e.lifts).mul LiftsOn.id.snd)).mul (.const y)
          |>.pair LiftsOn.id.fst).post H.reg.lifts)
    have at_t (t) (ht : t ∈ unitZ.set) : Fret b n (bag y d * M) (fun φ => G φ t) := by
      rw [unitZ_set_k] at ht
      exact (H.spin (w.mix z ht) l p₀ (k := 0)).y_mul.dry y d
    have i := fret_integral (a.restrict _) at_t (.const _)
    rw [unitZ_const] at i
    rw [mul_left_comm]
    refine (e.mul (i.mono (.abs .rfl))).eq (fun φ => ?_)
    have r := meltZ ((LiftsOn.id.mul (.const y)).post (h.reg.strip φ))
      ((LiftsOn.const y).mul ((LiftsOn.id.mul (.const y)).post (H.reg.strip φ)))
      (fun t => h.reg.ray t y φ) (v φ) (u φ - v φ)
    rw [add_sub_cancel] at r
    exact r
  · intro i d
    have t := (ih i d h.mer').mul w.ribbon w.fret
    rw [one_mul] at t
    refine (t.add ((H.spin z l p₀).mul (w.ribbon.sub z.ribbon) e)).eq (fun y φ => ?_)
    refine (((h.reg.wind' w l p₀).has y φ).sub ((h.reg.wind' z l p₀).has y φ)).difZ.trans ?_
    rw [h.reg.wind_mer, h.reg.wind_mer]
    karith

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens
