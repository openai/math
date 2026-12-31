module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Series.BJetUnit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel

/-!
# Many-clock elimination by formal contraction

Abstract WKB engine, positive-degree part. ADS B (especially bchirp: field equation &
carrier elimination; breact: multiple tiers, comparisons, peeling).

* Degrees are multiindices in a finite tag set; coefficients are **actual fields**
  in spacetime and in phase shifts for an arbitrary finite ordered set of axes.
* `Loom.solve` solves the simultaneous projected system; `Loom.corr` is the
  resulting correction in the effective (mean) equation.
* Proof by literal Picard iteration on all coefficients at once; no syntactic
  tree/edge/moment reasoning nor support charges required of the fixed point argument.
* The iterates lift to **any** graded grammar (`Master`). One can build such grammars
  to handle kernel couplings, differentiated moments, twist identities, leakage, etc.
* Simultaneously and separately, `Tariff` controls prices, in particular truncation by
  accuracy. No positivity needed to solve!
* Thus we can enrich with new invariants without changing the iteration. And assertions
  for multiple suitable prices, footprints or domains cost nothing extra.
* Partial input (even missing the coefficient at the degree **currently** being solved)
  is handled by unconditional triangularity.

Here: definitions, the main statement (`Logic.Theory`), causality and the grammar lemma.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Logic

open ZoomCalc
open scoped Classical

/-! ## Engine

The axes in `α` increase from faster to slower.
`g` (slow metric) has slots for the clocks, for convenience; it must ignore them.
`seed a` lives on the single projection `P_a`, as do the outputs.
`L : Loom` names the operator data, **not** any formal inputs or accompanying
grammar/price packages. All algorithms here are total.
-/

variable [Zoom] {α : Type} {ι : α → Type} {σ β : Type}

abbrev Scalar (ι : α → Type) := Clocks ι × K4 → KC
abbrev Meter (σ : Type) (ι : α → Type) := Series σ (GM ι)
abbrev Threads (σ : Type) (ι : α → Type) := α → Meter σ ι

structure Loom (ι : α → Type) where
  Λ : KC
  ops : α → Raw.Ops (Clocks ι)

section

/-- Put the series innermost at a point. -/
def pack (h : Meter σ ι) (z : Clocks ι × K4) : Matrix (Fin 4) (Fin 4) (Series σ KC) :=
  Matrix.of fun i j => ⟨fun n => h n z i j⟩

def point (h : Series σ (Scalar ι)) (z : Clocks ι × K4) : Series σ KC :=
  ⟨fun n => h n z⟩

variable [Finite σ]

/-- Formal inverse metric, by a finite geometric series at each degree. -/
@[no_expose]
def upper (h : Meter σ ι) : Meter σ ι :=
  ⟨fun n z => Matrix.of fun i j =>
    Series.invMIt n.size (Series.C (h 0 z).det⁻¹) (pack h z) i j n⟩

/-- Formal volume density (square root). -/
@[no_expose]
def volume (h : Meter σ ι) : Series σ (Scalar ι) :=
  ⟨fun n z => Series.volMIt n.size (Series.C EE.half) (Series.C (h 0 z).det⁻¹)
    (Series.C (KC.sqrt (-(h 0 z).det))) (pack h z) n⟩

/-- Entrywise spacetime derivative with phase shifts fixed. -/
def dxMeter (k : Fin 4) (h : Meter σ ι) : Meter σ ι :=
  ⟨fun n z => Matrix.of fun i j => dx k (fun z' => h n z' i j) z⟩

/-- Einstein density, using actual spacetime derivatives with phase shifts fixed,
and formal series arithmetic. -/
@[no_expose]
def dens (Λ : KC) (h : Meter σ ι) : Meter σ ι :=
  ⟨fun n z => Matrix.of fun i j =>
    EE.density (Series.C Λ) (point (volume h) z) (pack h z) (pack (upper h) z)
      (fun k => pack (dxMeter k h) z)
      (fun k l => pack (dxMeter k (dxMeter l h)) z)
      i j n⟩

end

section

variable [Finite σ] [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]

/-- Suppress one degree. -/
def excise {R : Type} [Zero R] (n : MI σ) (h : Series σ R) : Series σ R :=
  ⟨fun m => if m = n then 0 else h m⟩

/-- Positive-degree nonlinear part of the Einstein density.
The plain field, not a projection yet. -/
@[no_expose]
def quad (Λ : KC) (h : Meter σ ι) : Meter σ ι :=
  ⟨fun n => if n = 0 then 0 else dens Λ (excise n h) n⟩

/-- Combine the slow metric and the through waves. -/
@[no_expose]
def stitch (g : Meter σ ι) (y : Threads σ ι) : Meter σ ι :=
  ⟨fun n =>
    letI := Fintype.ofFinite α
    g n + ∑ a, y a n⟩

namespace Loom

variable (L : Loom ι) (g : Meter σ ι) (seed : Threads σ ι)

/-- Update of all through waves. Written in triangular form. On the valid domain
it is exactly
`seed + C y − T proj(density(stitch g y))`.
-/
@[no_expose]
def turn (y : Threads σ ι) : Threads σ ι :=
  fun a => ⟨fun n => if n = 0 then 0 else
    seed a n + (L.ops a).C (y a n) -
      (L.ops a).T (Clocks.proj a (quad L.Λ (stitch g y) n) + Raw.lin L.Λ (freeze (g 0) 0) (y a n))⟩

/-- Same update, written directly in terms of the projected density. -/
@[no_expose]
def rawTurn (y : Threads σ ι) : Threads σ ι :=
  fun a => ⟨fun n =>
    seed a n + (L.ops a).C (y a n) -
      (L.ops a).T (Clocks.proj a (dens L.Λ (stitch g y) n))⟩

/-- Picard iterates, starting at 0. -/
@[no_expose]
def trial : ℕ → Threads σ ι :=
  Nat.rec 0 fun _ => L.turn g seed

@[no_expose]
def profileLimit (v : ℕ → GM ι) : GM ι :=
  if h : ∃ z, Convs v z then h.choose else 0

/-- Output waves, with single coefficient defaulting to zero if divergent. -/
@[no_expose]
def solve : Threads σ ι :=
  fun a => ⟨fun n => profileLimit (fun k => L.trial g seed k a n)⟩

/-- Restored metric. -/
def fabric : Meter σ ι :=
  stitch g (L.solve g seed)

/-- Mean correction in the effective equation. -/
@[no_expose]
def corr : Meter σ ι :=
  ⟨fun n =>
    Clocks.before Set.univ (quad L.Λ (L.fabric g seed) n) -
    Clocks.before Set.univ (quad L.Λ g n)⟩

end Loom
end

/-! ## Qualification by a master grammar

`β` arbitrary cases/parameters. `G` is only for scalar profiles jointly considered
across the cases. It sees no operator data, budgets or convergence rates.

To close the solver we need more:
* `Frame`: zone & price contraction parameters.
* `Works F L`: static validity. Implies `Master`. The operators in `L` must respect
  `G` and land in the sane Y class; projected Gram tensors must be sane F (no
  symmetry required); and there are linear contraction checks per axis per case.
* `Ready F L g seed`: includes `Works`, adds input checks (notably on g★) and
  qualitative boundedness of all coefficients.
-/

abbrev Grammar (σ β : Type) (ι : α → Type) :=
  MI σ → (β → Scalar ι) → Prop

/-- Entrywise grammar. -/
def OK (G : Grammar σ β ι) (n : MI σ) (f : β → GM ι) : Prop :=
  ∀ i j, G n (fun b z => f b z i j)

set_option genSizeOf false in
set_option genInjectivity false in
/-- An *overlay* for checking solutions and obtaining estimates. -/
structure Frame (σ β : Type) (ι : α → Type) where
  D : Set (MI σ)
  G : Grammar σ β ι
  w : ℝ
  gain : ℝ
  zone : β → α → Raw.Zone (Clocks ι)
  wt : β → α → ℝ → GM ι → Prop

section
variable [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]

structure Master (D : Set (MI σ)) (G : Grammar σ β ι) (w : ℝ) : Prop where
  down : MI.Down D
  uniform {n f} : n ∈ D → G n f → ∀ b, UniformZ w (f b)
  zero {n} : n ∈ D → G n 0
  one : G 0 1
  half : G 0 (fun _ _ => EE.half)
  neg {n f} : n ∈ D → G n f → G n (-f)
  add {n f g} : n ∈ D → G n f → G n g → G n (f + g)
  mul {m n f g} : (m+n) ∈ D → G m f → G n g → G (m+n) (f*g)
  dx {n f} : n ∈ D → G n f → ∀ i, G n (fun b => dx i (f b))
  mean {n f} : n ∈ D → G n f → G n (fun b => Clocks.before Set.univ (f b))
  proj {n f} : n ∈ D → G n f → ∀ a, G n (fun b => Clocks.proj a (f b))
  lim {n} {v : ℕ → β → Scalar ι} {f} : n ∈ D → (∀ k, G n (v k)) →
    Convs v f → G n f

/-- Qualification of a projected metric coefficient. -/
structure YOK (F : Frame σ β ι) (n : MI σ) (a : α) (y : β → GM ι) : Prop where
  ok : OK F.G n y
  only (b) : Clocks.Only a (y b)
  sane (b) : (F.zone b a).saneY (y b)

structure Works (F : Frame σ β ι) (L : β → Loom ι) : Prop where
  master : Master F.D F.G F.w
  lambda : F.G 0 (fun b _ => (L b).Λ)
  lambda_price (b) : Price (-F.w) (L b).Λ
  gain_pos : 0 < F.gain
  gain_le : F.gain ≤ F.w
  sane {n a f} : n ∈ F.D → OK F.G n f → (∀ b, Clocks.Only a (f b)) →
    ∀ b, (F.zone b a).saneF (f b)
  C {n a y} : n ∈ F.D → YOK F n a y →
    YOK F n a (fun b => ((L b).ops a).C (y b))
  T {n a f} : n ∈ F.D → OK F.G n f → (∀ b, Clocks.Only a (f b)) →
    YOK F n a (fun b => ((L b).ops a).T (f b))
  sane_lim {n a} {v : ℕ → β → GM ι} {y} :
    n ∈ F.D → (∀ k, YOK F n a (v k)) →
    Convs v y →
    OK F.G n y → (∀ b, Clocks.Only a (y b)) → ∀ b, (F.zone b a).saneY (y b)
  contracts (b a) :
    ((L b).ops a).Contracts (F.zone b a) (L b).Λ F.w F.gain (F.wt b a)

/-- Healthy background. -/
structure Background (w : ℝ) (g : KM) : Prop where
  symmetric : g.IsSymm
  price : Price (-w) g
  negative : g.det.re < 0
  lower : Low w g.det.re

/-- Through-wave data. -/
structure ThreadOK (F : Frame σ β ι) (y : β → Threads σ ι) : Prop where
  zero (b a) : y b a 0 = 0
  yok {n} : n ∈ F.D → ∀ a, YOK F n a (fun b => y b a n)
  bounded {n} : n ∈ F.D → ∃ p, ∀ b a, Price p (y b a n)

/-- Grammatical metric, including degree zero atoms for the inverse and volume. -/
structure Fits (D : Set (MI σ)) (G : Grammar σ β ι) (g : β → Meter σ ι) : Prop where
  ok {n} : n ∈ D → OK G n (fun b => g b n)
  det : G 0 (fun b z => (g b 0 z).det⁻¹)
  vol : G 0 (fun b z => KC.sqrt (-(g b 0 z).det))

/-- Checks on the metric input. -/
structure Ground (F : Frame σ β ι) (g : β → Meter σ ι) : Prop where
  fits : Fits F.D F.G g
  slow {n} : n ∈ F.D → ∀ b, Clocks.Free Set.univ (g b n)
  bounded {n} : n ∈ F.D → ∃ p, ∀ b, Price p (g b n)
  star (b z) : Background F.w (g b 0 z)
  gw (b a) : (F.zone b a).gw (freeze (g b 0) 0)

structure Ready (F : Frame σ β ι) (L : β → Loom ι) (g : β → Meter σ ι)
    (seed : β → Threads σ ι) : Prop where
  works : Works F L
  ground : Ground F g
  seed_ok : ThreadOK F seed

/-! ## Tariffs -/

structure Tariff (σ : Type) where
  /-- Domain; may be smaller than the solver domain. -/
  D : Set (MI σ)
  /-- Base price, positive degrees only. -/
  p : MI σ → ℝ
  /-- Reserve paid whenever two positive degrees meet. -/
  reserve : ℝ

structure Tariff.Balanced (t : Tariff σ) : Prop where
  down : MI.Down t.D
  add {m n} : (m+n) ∈ t.D → m ≠ 0 → n ≠ 0 →
    t.p (m+n) + t.reserve ≤ t.p m + t.p n

structure Tariff.Valid (t : Tariff σ) (w : ℝ) : Prop extends t.Balanced where
  width : 0 < w
  bound : 10000*w ≤ t.reserve

/-- Positive terms pay tariff plus extra. -/
def Paid {R : Type} [Prices R] (t : Tariff σ) (extra : ℝ) (h : Series σ R) : Prop :=
  ∀ ⦃n⦄, n ∈ t.D → n ≠ 0 → Price (t.p n + extra) (h n)

/-- Payment in axis weights. This implies ordinary payment for each wave.
It suffices (with `Works`) to have ordinary payment with an extra `F.w`. -/
def Weighed (F : Frame σ β ι) (b : β) (t : Tariff σ) (extra : ℝ)
    (y : Threads σ ι) : Prop :=
  ∀ ⦃n⦄, n ∈ t.D → n ≠ 0 → ∀ a, F.wt b a (t.p n + extra) (y a n)

/-- Funding one case at a tariff (on all positive degrees admitted by the tariff).
Degrees not in `t.D` need nothing, even if checked by `Ready`. -/
structure Funds (F : Frame σ β ι) (b : β) (t : Tariff σ)
    (g : Meter σ ι) (seed : Threads σ ι) : Prop where
  valid : t.Valid F.w
  sub : t.D ⊆ F.D
  paid : Paid t 0 g
  weighed : Weighed F b t 0 seed

end

/-! ## Basic formulas -/

section

variable (h : Meter σ ι) (z : Clocks ι × K4) (i j : Fin 4) (n : MI σ)

@[simp] theorem pack_apply : pack h z i j n = h n z i j := rfl

@[simp] theorem point_apply (f : Series σ (Scalar ι)) : point f z n = f n z := rfl

theorem dxMeter_apply (k : Fin 4) :
    dxMeter k h n z i j = dx k (fun z' => h n z' i j) z := rfl

variable [Finite σ]

theorem upper_apply :
    upper h n z i j =
    Series.invMIt n.size (Series.C (h 0 z).det⁻¹) (pack h z) i j n := by rfl

theorem volume_apply :
    volume h n z =
    Series.volMIt n.size (Series.C EE.half) (Series.C (h 0 z).det⁻¹)
      (Series.C (KC.sqrt (-(h 0 z).det))) (pack h z) n := by rfl

theorem pack_dens (Λ : KC) :
    pack (dens Λ h) z =
    EE.density (Series.C Λ) (point (volume h) z) (pack h z) (pack (upper h) z)
      (fun k => pack (dxMeter k h) z)
      (fun k l => pack (dxMeter k (dxMeter l h)) z) := by rfl

theorem dens_apply (Λ : KC) :
    dens Λ h n z i j =
    EE.density (Series.C Λ) (point (volume h) z) (pack h z) (pack (upper h) z)
      (fun k => pack (dxMeter k h) z)
      (fun k l => pack (dxMeter k (dxMeter l h)) z) i j n := by rfl

end

section

omit [Zoom]

variable {R : Type} [Zero R] (n : MI σ) (f : Series σ R)

@[simp] theorem excise_same : excise n f n = 0 := ite_eq_left rfl

theorem excise_of_ne {n m : MI σ} (h : m ≠ n) : excise n f m = f m := ite_eq_right h

end

theorem stitch_apply [Fintype α] (g : Meter σ ι) (y : Threads σ ι) (n : MI σ) :
    stitch g y n = g n + ∑ a, y a n := by
  change g n + (letI := Fintype.ofFinite α; ∑ a, y a n) = _
  rw [Subsingleton.elim (Fintype.ofFinite α) (inferInstance : Fintype α)]

section

variable [Finite σ]

@[simp] theorem quad_zero (Λ : KC) (h : Meter σ ι) : quad Λ h 0 = 0 := ite_eq_left rfl

theorem quad_of_ne (Λ : KC) (h : Meter σ ι) {n : MI σ} (hn : n ≠ 0) :
    quad Λ h n = dens Λ (excise n h) n :=
  ite_eq_right hn

end

namespace Loom

theorem convs_profileLimit {v : ℕ → GM ι} (h : ∃ z, Convs v z) :
    Convs v (profileLimit v) := by
  rw [profileLimit, dite_eq_left h]
  exact h.choose_spec

variable [Finite σ] [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]
variable (L : Loom ι) (g : Meter σ ι) (seed y : Threads σ ι) (a : α)

@[simp] theorem turn_zero : L.turn g seed y a 0 = 0 := ite_eq_left rfl

theorem turn_of_ne {n : MI σ} (hn : n ≠ 0) :
    L.turn g seed y a n = seed a n + (L.ops a).C (y a n) -
      (L.ops a).T (Clocks.proj a (quad L.Λ (stitch g y) n) +
        Raw.lin L.Λ (freeze (g 0) 0) (y a n)) :=
  ite_eq_right hn

theorem rawTurn_apply (n : MI σ) :
    L.rawTurn g seed y a n = seed a n + (L.ops a).C (y a n) -
      (L.ops a).T (Clocks.proj a (dens L.Λ (stitch g y) n)) := by rfl

@[simp] theorem trial_zero : L.trial g seed 0 = 0 := by rfl

theorem trial_succ (k : ℕ) :
    L.trial g seed (k+1) = L.turn g seed (L.trial g seed k) := by rfl

theorem solve_apply (n : MI σ) :
    L.solve g seed a n = profileLimit (fun k => L.trial g seed k a n) := by rfl

theorem corr_apply (n : MI σ) :
    L.corr g seed n =
    Clocks.before Set.univ (quad L.Λ (L.fabric g seed) n) -
    Clocks.before Set.univ (quad L.Λ g n) := by rfl

@[simp] theorem corr_zero : L.corr g seed 0 = 0 := by rw [corr_apply, quad_zero, quad_zero, sub_self]

end Loom

end Logic
end

section
namespace Logic

open ZoomCalc

section

variable [Zoom] {α : Type} {ι : α → Type} {σ β : Type}
variable [Finite σ] [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]

/-! ## Leading bounds and increments -/

structure Bound (F : Frame σ β ι) (b : β) (L : Loom ι) (g : Meter σ ι) (seed : Threads σ ι)
    (t : Tariff σ) : Prop where
  weighed : Weighed F b t 0 (L.solve g seed)
  solve (a) : Paid t 0 (L.solve g seed a)
  error (k : ℕ) (a) : Paid t (k*F.gain) (L.solve g seed a - L.trial g seed k a)
  fabric : Paid t 0 (L.fabric g seed)
  corr : Paid t (t.reserve - 500*F.w) (L.corr g seed)
  dens : Paid t (-(500*F.w)) (dens L.Λ (L.fabric g seed))

/-- Output increment bounds. A price increment of `d` is passed through
without any losses additional to the absolute bounds. -/
structure Delta (F : Frame σ β ι) (b : β) (L : Loom ι)
    (g g' : Meter σ ι) (seed seed' : Threads σ ι)
    (t : Tariff σ) (d : ℝ) : Prop where
  weighed : Weighed F b t d (L.solve g seed - L.solve g' seed')
  solve (a) : Paid t d (L.solve g seed a - L.solve g' seed' a)
  fabric : Paid t d (L.fabric g seed - L.fabric g' seed')
  corr : Paid t (t.reserve - 500*F.w + d) (L.corr g seed - L.corr g' seed')
  dens : Paid t (d - 500*F.w) (dens L.Λ (L.fabric g seed) - dens L.Λ (L.fabric g' seed'))

/-! ## Main correctness package -/

structure Correct (F : Frame σ β ι) (L : β → Loom ι) (g : β → Meter σ ι)
    (seed : β → Threads σ ι) : Prop where
  /-- Qualification of the fixed point. -/
  solve_ok : ThreadOK F (fun b => (L b).solve (g b) (seed b))
  fabric_ok {n} (hn : n ∈ F.D) : OK F.G n (fun b => (L b).fabric (g b) (seed b) n)
  dens_ok {n} (hn : n ∈ F.D) :
    OK F.G n (fun b => dens (L b).Λ ((L b).fabric (g b) (seed b)) n)
  corr_ok {n} (hn : n ∈ F.D) : OK F.G n (fun b => (L b).corr (g b) (seed b) n)
  /-- Fixed point equation (positive degrees give the triangular updates). -/
  fp {n} (hn : n ∈ F.D) (b a) :
    (L b).solve (g b) (seed b) a n =
    (L b).turn (g b) (seed b) ((L b).solve (g b) (seed b)) a n
  /-- Uniqueness through `n`, with local qualifications. -/
  unique {n} (hn : n ∈ F.D) (b) (y : Threads σ ι)
    (hsane : ∀ m ≤ n, ∀ a, (F.zone b a).saneY (y a m))
    (hreg : ∀ m ≤ n, ∀ a, UniformZ F.w (y a m))
    (hbound : ∀ m ≤ n, ∀ a, ∃ p, Price p (y a m))
    (hfp : ∀ m ≤ n, ∀ a, y a m = (L b).turn (g b) (seed b) y a m)
    (a) : y a n = (L b).solve (g b) (seed b) a n
  /-- The update (also at degree zero) is exactly the raw projected formula. -/
  turn_eq {y : β → Threads σ ι} (hy : ThreadOK F y) {n} (hn : n ∈ F.D) (b a) :
    (L b).turn (g b) (seed b) (y b) a n =
    (L b).rawTurn (g b) (seed b) (y b) a n
  /-- The effective equation after averaging out the axes. -/
  effective {n} (hn : n ∈ F.D) (b) :
    Clocks.before Set.univ (dens (L b).Λ ((L b).fabric (g b) (seed b)) n) =
    dens (L b).Λ (g b) n + (L b).corr (g b) (seed b) n
  /-- Qualification already for finite Picard iterates. -/
  trial_ok (k) : ThreadOK F (fun b => (L b).trial (g b) (seed b) k)
  /-- Convergence of Picard iteration, uniform even across cases. -/
  limit {n} (hn : n ∈ F.D) (a) :
    Convs (fun k b => (L b).trial (g b) (seed b) k a n)
      (fun b => (L b).solve (g b) (seed b) a n)
  bound {b t} (h : Funds F b t (g b) (seed b)) :
    Bound F b (L b) (g b) (seed b) t
  lip {g' seed'} (hr : Ready F L g' seed') {b t d}
    (h : Funds F b t (g b) (seed b))
    (h' : Funds F b t (g' b) (seed' b))
    (hbackground : Price (d + 1000*F.w) (g b 0 - g' b 0))
    (hg : Paid t d (g b - g' b))
    (hseed : Weighed F b t d (seed b - seed' b)) :
    Delta F b (L b) (g b) (g' b) (seed b) (seed' b) t d

end

class Theory : Prop where
  /-- Many-clock WKB theorem. -/
  correct [Zoom] {α : Type} {ι : α → Type} {σ β : Type}
    [Finite σ] [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]
    {F : Frame σ β ι} {L : β → Loom ι} {g : β → Meter σ ι} {seed : β → Threads σ ι}
    (h : Ready F L g seed) : Correct F L g seed

namespace Ready
export Theory (correct)
end Ready

end Logic
end

section

/-! ## Polynomial operations for the inverse metric and volume -/

namespace EE.Rel

variable {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
variable [Fintype ι] [DecidableEq ι]

section

variable (P : Rel R S)
variable {δ half di vm : R} {δ' half' di' vm' : S}
variable {g : Matrix ι ι R} {g' : Matrix ι ι S}

theorem inv1It (k : ℕ) (hd : P.r 0 δ δ') :
    P.r 0 (Series.inv1It k δ) (Series.inv1It k δ') := by
  induction k with
  | zero => exact P.one
  | succ k ih => exact P.sub P.one (P.mul hd ih)

theorem sqrt1It (k : ℕ) (hh : P.r 0 half half') (hd : P.r 0 δ δ') :
    P.r 0 (Series.sqrt1It k half δ) (Series.sqrt1It k half' δ') := by
  unfold Series.sqrt1It
  apply P.add P.one
  induction k with
  | zero => exact P.zero
  | succ k ih =>
    rw [Series.sqrt1Tail_succ, Series.sqrt1Tail_succ]
    exact P.mul hh (P.sub hd (P.mul ih ih))

variable {p q : ℕ}

/-- If the relation holds with no fee on the normalized determinant difference,
the fee for the inverse iterations is just that for the leading determinant
reciprocal plus that for the adjugate. -/
theorem invMIt_fee (k : ℕ) (hi : P.r p di di') (hg : P.mat q g g')
    (hd : P.r 0 (di*g.det-1) (di'*g'.det-1)) :
    P.mat (p + Fintype.card ι * q) (Series.invMIt k di g) (Series.invMIt k di' g') :=
  P.smul_mat (P.mul hi (P.inv1It k hd)) (P.adjugate hg)

theorem volMIt_fee (k : ℕ) (hh : P.r 0 half half') (hv : P.r p vm vm')
    (hd : P.r 0 (di*g.det-1) (di'*g'.det-1)) :
    P.r p (Series.volMIt k half di vm g) (Series.volMIt k half' di' vm' g') :=
  P.mul hv (P.sqrt1It k hh hd)

theorem invMIt (k : ℕ) (hi : P.r 0 di di') (hg : P.mat 0 g g') :
    P.mat 0 (Series.invMIt k di g) (Series.invMIt k di' g') :=
  P.invMIt_fee k hi hg (P.sub (P.mul hi (P.det hg)) P.one)

theorem volMIt (k : ℕ) (hh : P.r 0 half half') (hi : P.r 0 di di')
    (hv : P.r 0 vm vm') (hg : P.mat 0 g g') :
    P.r 0 (Series.volMIt k half di vm g) (Series.volMIt k half' di' vm' g') :=
  P.volMIt_fee k hh hv (P.sub (P.mul hi (P.det hg)) P.one)

end

variable {X : Type} (P : Rel R (X → S))
variable {half di vm : R} {half' di' vm' : X → S}
variable {g : Matrix ι ι R} {g' : X → Matrix ι ι S}

theorem invMIt_pi (k : ℕ) (hi : P.r 0 di di') (hg : P.mat_pi 0 g g') :
    P.mat_pi 0 (Series.invMIt k di g) (fun x => Series.invMIt k (di' x) (g' x)) := by
  intro i j
  refine P.family (P.invMIt k hi hg i j) fun x => ?_
  apply (eval x).invMIt <;> (repeat' intro) <;> rfl

theorem volMIt_pi (k : ℕ) (hh : P.r 0 half half') (hi : P.r 0 di di')
    (hv : P.r 0 vm vm') (hg : P.mat_pi 0 g g') :
    P.r 0 (Series.volMIt k half di vm g)
      (fun x => Series.volMIt k (half' x) (di' x) (vm' x) (g' x)) := by
  refine P.family (P.volMIt k hh hi hv hg) fun x => ?_
  apply (eval x).volMIt <;> (repeat' intro) <;> rfl

end EE.Rel

namespace Logic

open ZoomCalc

/-! ## Causality and compatibility with specializing clocks -/

variable {α α' : Type} {ι : α → Type} {ι' : α' → Type} {σ β : Type}

section

variable [Finite σ]

/-- Agreement of series through a degree, as a relation compatible with
all the polynomial operations. -/
private def agree (n : MI σ) (R : Type) [CommRing R] [Algebra ℚ R] :
    EE.Rel (Series σ R) (Series σ R) where
  r _ f g := ∀ m ≤ n, f m = g m
  mono h _ := h
  add h h' m hm := congrArg₂ (· + ·) (h m hm) (h' m hm)
  neg h m hm := congrArg (- ·) (h m hm)
  zero _ _ := rfl
  one _ _ := rfl
  half _ _ := rfl
  mul h h' m hm := by
    rw [Series.mul_apply, Series.mul_apply]
    apply Finset.sum_congr rfl
    intro u hu
    have he := MI.mem_split.mp hu
    rw [← he] at hm
    exact congrArg₂ (· * ·) (h _ (le_self_add.trans hm)) (h' _ (le_add_self.trans hm))

variable [Zoom]
variable {g : Meter σ ι} {g' : Meter σ ι'} {n : MI σ}

private theorem agree_pack {z z'} (h : ∀ m ≤ n, g m z = g' m z') :
    (agree n KC).mat 0 (pack g z) (pack g' z') :=
  fun i j m hm => congrArg (fun w : KM => w i j) (h m hm)

theorem upper_local {z z'} (h : ∀ m ≤ n, g m z = g' m z') :
    upper g n z = upper g' n z' := by
  refine Matrix.ext fun i j => ?_
  rw [upper_apply, upper_apply, h 0 zero_le]
  exact (agree n KC).invMIt _ (fun _ _ => rfl) (agree_pack h) i j n le_rfl

theorem volume_local {z z'} (h : ∀ m ≤ n, g m z = g' m z') :
    volume g n z = volume g' n z' := by
  rw [volume_apply, volume_apply, h 0 zero_le]
  exact (agree n KC).volMIt _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (agree_pack h) n le_rfl

theorem dens_local (Λ : KC) {z z'} (h : ∀ m ≤ n, g m z = g' m z')
    (hd : ∀ k m, m ≤ n → dxMeter k g m z = dxMeter k g' m z')
    (hdd : ∀ k l m, m ≤ n →
      dxMeter k (dxMeter l g) m z = dxMeter k (dxMeter l g') m z') :
    dens Λ g n z = dens Λ g' n z' := by
  have hv : (agree n KC).r 0 (point (volume g) z) (point (volume g') z') :=
    fun _ hm => volume_local (fun i hi => h i (hi.trans hm))
  have hu : (agree n KC).mat 0 (pack (upper g) z) (pack (upper g') z') :=
    agree_pack fun _ hm => upper_local (fun i hi => h i (hi.trans hm))
  have hdens : (agree n KC).mat 0 (pack (dens Λ g) z) (pack (dens Λ g') z') := by
    rw [pack_dens, pack_dens]
    exact (agree n KC).density (fun _ _ => rfl) hv (agree_pack h) hu
      (fun k => agree_pack (hd k)) (fun k l => agree_pack (hdd k l))
  exact Matrix.ext fun i j => hdens i j n le_rfl

variable {θ : Clocks ι} {θ' : Clocks ι'}

omit [Finite σ] in
theorem dxMeter_frozen (h : ∀ x, g n (θ,x) = g' n (θ',x))
    (k : Fin 4) (x : K4) :
    dxMeter k g n (θ,x) = dxMeter k g' n (θ',x) := by
  refine Matrix.ext fun i j => ?_
  simp only [dxMeter_apply, dx]
  unfold freeze
  simp only [h]

theorem dens_frozen (Λ : KC)
    (h : ∀ m ≤ n, ∀ x, g m (θ,x) = g' m (θ',x)) (x : K4) :
    dens Λ g n (θ,x) = dens Λ g' n (θ',x) :=
  dens_local Λ (fun m hm => h m hm x)
    (fun k m hm => dxMeter_frozen (h m hm) k x)
    (fun k l m hm => dxMeter_frozen (dxMeter_frozen (h m hm) l) k x)

theorem quad_frozen (Λ : KC)
    (h : ∀ m < n, ∀ x, g m (θ,x) = g' m (θ',x)) (x : K4) :
    quad Λ g n (θ,x) = quad Λ g' n (θ',x) := by
  by_cases h0 : n = 0
  · subst n
    rw [quad_zero, quad_zero]
    rfl
  rw [quad_of_ne _ _ h0, quad_of_ne _ _ h0]
  refine dens_frozen Λ ?_ x
  rintro m hm y
  rcases hm.eq_or_lt with rfl|hlt
  · rw [excise_same, excise_same]
    rfl
  rw [excise_of_ne _ hlt.ne, excise_of_ne _ hlt.ne]
  exact h m hlt y

end

variable [Zoom]

section

variable [Finite σ]
variable {g g' : Meter σ ι} {n : MI σ}

theorem dens_causal (Λ : KC) (h : ∀ m ≤ n, g m = g' m) :
    dens Λ g n = dens Λ g' n := by
  funext ⟨θ,x⟩
  exact dens_frozen Λ (fun m hm _ => congrFun (h m hm) _) x

theorem quad_causal (Λ : KC) (h : ∀ m < n, g m = g' m) :
    quad Λ g n = quad Λ g' n := by
  funext ⟨θ,x⟩
  exact quad_frozen Λ (fun m hm _ => congrFun (h m hm) _) x

theorem dens_free [DecidableEq α] (Λ : KC) {s : Set α}
    (h : ∀ m ≤ n, Clocks.Free s (g m)) : Clocks.Free s (dens Λ g n) :=
  fun a ha θ t x => dens_frozen Λ (fun m hm => h m hm a ha θ t) x

theorem quad_free [DecidableEq α] (Λ : KC) {s : Set α}
    (h : ∀ m < n, Clocks.Free s (g m)) : Clocks.Free s (quad Λ g n) :=
  fun a ha θ t x => quad_frozen Λ (fun m hm => h m hm a ha θ t) x

omit [Finite σ] in
theorem stitch_congr [Finite α] {y y' : Threads σ ι}
    (hg : g n = g' n) (hy : ∀ a, y a n = y' a n) :
    stitch g y n = stitch g' y' n := by
  let := Fintype.ofFinite α
  simp only [stitch_apply, hg, hy]

variable [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]

namespace Loom

variable (L : Loom ι) {seed seed' : Threads σ ι}

theorem turn_causal {y y' : Threads σ ι} {a : α}
    (hg : ∀ m < n, g m = g' m) (hy : ∀ m < n, ∀ a, y a m = y' a m)
    (hs : seed a n = seed' a n) (ha : y a n = y' a n) :
    L.turn g seed y a n = L.turn g' seed' y' a n := by
  by_cases h : n = 0
  · rw [h, turn_zero, turn_zero]
  have hq : quad L.Λ (stitch g y) n = quad L.Λ (stitch g' y') n :=
    quad_causal _ fun m hm => stitch_congr (hg m hm) (hy m hm)
  rw [turn_of_ne _ _ _ _ _ h, turn_of_ne _ _ _ _ _ h,
    hq, hs, ha, hg 0 (zero_le.lt_of_ne (Ne.symm h))]

theorem trial_causal (hg : ∀ m < n, g m = g' m)
    (hs : ∀ m ≤ n, ∀ a, seed a m = seed' a m) (k : ℕ) (a : α) :
    L.trial g seed k a n = L.trial g' seed' k a n := by
  induction k generalizing n a with
  | zero => rw [trial_zero, trial_zero]
  | succ k ih =>
    rw [trial_succ, trial_succ]
    refine L.turn_causal hg ?_ (hs n le_rfl a) (ih hg hs a)
    intro m hm
    exact ih (fun i hi => hg i (hi.trans hm)) (fun i hi => hs i (hi.trans hm.le))

/-- Unconditional triangularity of the solver. This works even if no grammar
or price hypotheses have been checked on the inputs yet. -/
theorem solve_causal (hg : ∀ m < n, g m = g' m)
    (hs : ∀ m ≤ n, ∀ a, seed a m = seed' a m) (a : α) :
    L.solve g seed a n = L.solve g' seed' a n := by
  rw [solve_apply, solve_apply]
  exact congrArg profileLimit (funext fun k => L.trial_causal hg hs k a)

theorem fabric_causal (hg : ∀ m ≤ n, g m = g' m)
    (hs : ∀ m ≤ n, ∀ a, seed a m = seed' a m) :
    L.fabric g seed n = L.fabric g' seed' n :=
  stitch_congr (hg n le_rfl) (L.solve_causal (fun m hm => hg m hm.le) hs)

/-- Strict causality for the correction after eliminating waves:
it does not even use the seeds at the current degree. -/
theorem corr_causal (hg : ∀ m < n, g m = g' m)
    (hs : ∀ m < n, ∀ a, seed a m = seed' a m) :
    L.corr g seed n = L.corr g' seed' n := by
  have hf : ∀ m < n, L.fabric g seed m = L.fabric g' seed' m :=
    fun _ hm => L.fabric_causal (fun i hi => hg i (hi.trans_lt hm))
      (fun i hi => hs i (hi.trans_lt hm))
  rw [corr_apply, corr_apply, quad_causal _ hf, quad_causal _ hg]

end Loom
end

/-! ## Preserving whole-series invariants

We give an algebraic lemma for families satisfying a property compatible
with ring operations, spacetime differentiation and limits. Use this both
for the grammar lemma and for refinements, e.g. relations across different
degrees.

The cases/parameters `β` are deliberately kept outside the series: even when
using families we can work with single-case operations. Inside a series is a
field, not a scalar value at a point.
-/

def entry (h : Meter σ ι) (i j : Fin 4) : Series σ (Scalar ι) :=
  ⟨fun n z => h n z i j⟩

@[simp]
theorem entry_apply (h : Meter σ ι) (i j : Fin 4) (n : MI σ) (z) :
    entry h i j n z = h n z i j := rfl

abbrev WebRule (σ β : Type) (ι : α → Type) :=
  (β → Series σ (Scalar ι)) → Prop

def Entries (P : WebRule σ β ι) (h : β → Meter σ ι) : Prop :=
  ∀ i j, P (fun b => entry (h b) i j)

variable [Finite σ]

structure Web (D : Set (MI σ)) (P : WebRule σ β ι) : Prop where
  zero : P 0
  one : P 1
  half : P (fun _ => Series.C (fun _ => EE.half))
  add {f g} : P f → P g → P (f + g)
  neg {f} : P f → P (-f)
  mul {f g} : P f → P g → P (f * g)
  dx {f} : P f → ∀ i, P (fun b => ⟨fun n => dx i (f b n)⟩)
  lim {v : ℕ → β → Series σ (Scalar ι)} {f} : (∀ k, P (v k)) →
    (∀ n ∈ D, Convs (fun k b => v k b n) (fun b => f b n)) → P f

variable {D : Set (MI σ)} {P : WebRule σ β ι}

/-- Input checks for forming the density. -/
structure WebInput (P : WebRule σ β ι) (h : β → Meter σ ι) : Prop where
  entries : Entries P h
  det : P (fun b => Series.C (fun z => (h b 0 z).det⁻¹))
  vol : P (fun b => Series.C (fun z => KC.sqrt (-(h b 0 z).det)))

namespace Web

variable (W : Web D P)

/-! Zipping families on a product. -/

private abbrev Sample (β : Type) (ι : α → Type) := β × Clocks ι × K4

private def zip (v : Sample β ι → Series σ KC) : β → Series σ (Scalar ι) :=
  fun b => ⟨fun n z => v (b,z) n⟩

private theorem zip_C (v : Sample β ι → KC) :
    zip (σ := σ) (fun x => Series.C (v x)) =
      fun b => Series.C (fun z => v (b,z)) := by
  funext b
  apply Series.ext; intro n; funext z
  change Series.C (v (b,z)) n = _
  classical
  rw [Series.C_apply, Series.C_apply]
  split <;> rfl

private theorem zip_mul (v w : Sample β ι → Series σ KC) :
    zip (v * w) = zip v * zip w := by
  funext b
  apply Series.ext; intro n; funext z
  change (v (b,z) * w (b,z)) n = (zip v b * zip w b) n z
  rw [Series.mul_apply, Series.mul_apply, Finset.sum_apply]
  rfl

/- Use the relation API as a unary logical relation (ignore the term
on the left). -/

include W in
private def rel : EE.Rel (Series σ KC) (Sample β ι → Series σ KC) where
  r _ _ v := P (zip v)
  mono h _ := h
  add := W.add
  neg := W.neg
  mul h h' := by rw [zip_mul]; exact W.mul h h'
  zero := W.zero
  one := by
    change P (zip fun _ => 1)
    rw [← (Series.C (σ := σ) (R := KC)).map_one, zip_C]
    change P (fun _ => Series.C 1)
    rw [map_one]
    exact W.one
  half := by
    have e : (EE.half : Sample β ι → Series σ KC) =
        fun _ => Series.C EE.half := by
      funext x
      rw [EE.map_half]
      exact EE.map_half (Pi.evalRingHom (fun _ => Series σ KC) x)
    rw [e, zip_C]
    exact W.half

include W

private theorem rel_C (v : Sample β ι → KC)
    (hv : P (fun b => Series.C (fun z => v (b,z)))) :
    W.rel.r 0 0 (fun x => Series.C (v x)) := by
  change P (zip _)
  rw [zip_C]
  exact hv

private theorem rel_mat {h : β → Meter σ ι} (hh : Entries P h) :
    W.rel.mat_pi 0 0 (fun x => pack (h x.1) x.2) :=
  hh

theorem dxMeter_entries {h : β → Meter σ ι} (hh : Entries P h)
    (k : Fin 4) : Entries P (fun b => dxMeter k (h b)) :=
  fun i j => W.dx (hh i j) k

end Web

/-- Approximation of `upper` by fixed number of steps. -/
def upperIter (k : ℕ) (h : Meter σ ι) : Meter σ ι :=
  ⟨fun n z => Matrix.of fun i j =>
    Series.invMIt k (Series.C (h 0 z).det⁻¹) (pack h z) i j n⟩

def volumeIter (k : ℕ) (h : Meter σ ι) : Series σ (Scalar ι) :=
  ⟨fun n z =>
    Series.volMIt k (Series.C EE.half) (Series.C (h 0 z).det⁻¹)
      (Series.C (KC.sqrt (-(h 0 z).det))) (pack h z) n⟩

namespace Web

variable (W : Web D P) {h : β → Meter σ ι}
include W

private theorem scalar {fee x v} (hv : W.rel.r fee x v)
    {f : β → Series σ (Scalar ι)} (e : (fun z : Sample β ι => point (f z.1) z.2) = v) :
    P f := by subst v; exact hv

private theorem mat {fee x v} (hv : W.rel.mat_pi fee x v)
    {f : β → Meter σ ι} (e : (fun z : Sample β ι => pack (f z.1) z.2) = v) :
    Entries P f := by subst v; exact hv

theorem upperIter_entries (hh : WebInput P h) (k : ℕ) :
    Entries P (fun b => upperIter k (h b)) :=
  W.mat (W.rel.invMIt_pi k
    (W.rel_C (fun x => (h x.1 0 x.2).det⁻¹) hh.det)
    (W.rel_mat hh.entries)) rfl

theorem volumeIter_rule (hh : WebInput P h) (k : ℕ) :
    P (fun b => volumeIter k (h b)) :=
  W.scalar (W.rel.volMIt_pi k
    (W.rel_C (fun _ => EE.half) W.half)
    (W.rel_C (fun x => (h x.1 0 x.2).det⁻¹) hh.det)
    (W.rel_C (fun x => KC.sqrt (-(h x.1 0 x.2).det)) hh.vol)
    (W.rel_mat hh.entries)) rfl

theorem dens_of (Λ : β → KC)
    (hΛ : P (fun b => Series.C (fun _ => Λ b)))
    (hh : Entries P h)
    (hu : Entries P (fun b => upper (h b)))
    (hv : P (fun b => volume (h b))) :
    Entries P (fun b => dens (Λ b) (h b)) := by
  have hv' : W.rel.r 0 0 (fun x => point (volume (h x.1)) x.2) := hv
  refine W.mat (W.rel.density_pi
    (W.rel_C (fun x => Λ x.1) hΛ) hv'
    (W.rel_mat hh) (W.rel_mat hu)
    (dg := fun _ => 0) (dg' := fun x k => pack (dxMeter k (h x.1)) x.2)
    (fun k => W.rel_mat (W.dxMeter_entries hh k))
    (ddg := fun _ _ => 0) (ddg' := fun x k l => pack (dxMeter k (dxMeter l (h x.1))) x.2)
    (fun k l => W.rel_mat (W.dxMeter_entries (W.dxMeter_entries hh l) k))) ?_
  exact funext fun _ => pack_dens _ _ _

end Web

/-! ## Algebra of a master grammar -/

variable [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]

/-- A basic rule: each coefficient is grammatical, through the specified domain. -/
def Across (D : Set (MI σ)) (G : Grammar σ β ι) : WebRule σ β ι :=
  fun f => ∀ ⦃n⦄, n ∈ D → G n (fun b => f b n)

namespace Master

variable {G : Grammar σ β ι} {w : ℝ} {n : MI σ}
variable (m : Master D G w)
include m

section

omit [Finite σ]

theorem sub {f g} (hn : n ∈ D) (hf : G n f) (hg : G n g) :
    G n (f - g) := by
  rw [sub_eq_add_neg]
  exact m.add hn hf (m.neg hn hg)

theorem sum {δ : Type*} {s : Finset δ} {f : δ → β → Scalar ι} (hn : n ∈ D)
    (hf : ∀ i ∈ s, G n (f i)) :
    G n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact m.zero hn
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact m.add hn (hf i (Finset.mem_insert_self ..))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem ok_zero (hn : n ∈ D) : OK G n 0 :=
  fun _ _ => m.zero hn

theorem ok_neg {f} (hn : n ∈ D) (hf : OK G n f) : OK G n (-f) :=
  fun i j => m.neg hn (hf i j)

theorem ok_add {f g} (hn : n ∈ D) (hf : OK G n f) (hg : OK G n g) :
    OK G n (f + g) :=
  fun i j => m.add hn (hf i j) (hg i j)

theorem ok_sub {f g} (hn : n ∈ D) (hf : OK G n f) (hg : OK G n g) :
    OK G n (f - g) :=
  fun i j => m.sub hn (hf i j) (hg i j)

theorem ok_sum {δ : Type*} {s : Finset δ} {f : δ → β → GM ι}
    (hn : n ∈ D) (hf : ∀ i ∈ s, OK G n (f i)) :
    OK G n (∑ i ∈ s, f i) := by
  intro i j
  have e : (fun b z => (∑ k ∈ s, f k) b z i j) = ∑ k ∈ s, fun b z => f k b z i j := by
    funext b z
    simp only [Finset.sum_apply, Matrix.sum_apply]
  rw [e]
  exact m.sum hn (fun k hk => hf k hk i j)

end

theorem across_C {v} (hv : G 0 v) :
    Across D G (fun b => Series.C (v b)) := by
  intro n hn
  by_cases h : n = 0
  · subst n
    simp only [Series.C_zero]
    exact hv
  · simp only [Series.C_ne _ h]
    exact m.zero hn

theorem web : Web D (Across D G) where
  zero _ hn := m.zero hn
  one := by
    have e : Across D G (fun _ => Series.C 1) := m.across_C m.one
    rwa [map_one] at e
  half := m.across_C m.half
  add hf hg _ hn := m.add hn (hf hn) (hg hn)
  neg hf _ hn := m.neg hn (hf hn)
  dx hf k _ hn := m.dx hn (hf hn) k
  lim hv hlim _ hn := m.lim hn (fun k => hv k hn) (hlim _ hn)
  mul {f g} hf hg n hn := by
    have e : (fun b => (f*g) b n) =
        ∑ i ∈ n.split, (fun b => f b i.1) * (fun b => g b i.2) := by
      funext b
      rw [Pi.mul_apply, Series.mul_apply, Finset.sum_apply]
      rfl
    rw [e]
    apply m.sum hn
    intro i hi
    obtain rfl := MI.mem_split.mp hi
    exact m.mul hn (hf (m.down.mem hn le_self_add)) (hg (m.down.mem hn le_add_self))

variable {h : β → Meter σ ι}

theorem webInput (hh : Fits D G h) : WebInput (Across D G) h where
  entries i j _ hn := hh.ok hn i j
  det := m.across_C hh.det
  vol := m.across_C hh.vol

theorem ok_upper (hh : Fits D G h) (hn : n ∈ D) :
    OK G n (fun b => upper (h b) n) := by
  have e : (fun b => upper (h b) n) = fun b => upperIter n.size (h b) n := by
    funext b z
    exact Matrix.ext fun i j => upper_apply ..
  rw [e]
  exact fun i j => m.web.upperIter_entries (m.webInput hh) n.size i j hn

theorem volume_rule (hh : Fits D G h) : Across D G (fun b => volume (h b)) := by
  intro n hn
  have e : (fun b => volume (h b) n) = fun b => volumeIter n.size (h b) n := by
    funext b z
    exact volume_apply ..
  rw [e]
  exact m.web.volumeIter_rule (m.webInput hh) n.size hn

/-- Grammaticality of the Einstein density. -/
theorem ok_dens (Λ : β → KC) (hΛ : G 0 (fun b _ => Λ b))
    (hh : Fits D G h) (hn : n ∈ D) :
    OK G n (fun b => dens (Λ b) (h b) n) :=
  fun i j => m.web.dens_of Λ (m.across_C hΛ) (m.webInput hh).entries
    (fun i j _ hk => m.ok_upper hh hk i j) (m.volume_rule hh) i j hn

end Master

omit [Finite σ] [Finite α] [∀ a, Finite (ι a)] [LinearOrder α] in
theorem Fits.extend {G : Grammar σ β ι} {h h' : β → Meter σ ι} (hh : Fits D G h)
    (hz : ∀ b, h' b 0 = h b 0) (hok : ∀ ⦃n⦄, n ∈ D → OK G n (fun b => h' b n)) :
    Fits D G h' where
  ok hn := hok hn
  det := by simp only [hz]; exact hh.det
  vol := by simp only [hz]; exact hh.vol

theorem Master.ok_quad {G : Grammar σ β ι} {w : ℝ} {h : β → Meter σ ι}
    (m : Master D G w) (Λ : β → KC) (hΛ : G 0 (fun b _ => Λ b))
    (hh : Fits D G h) {n} (hn : n ∈ D) :
    OK G n (fun b => quad (Λ b) (h b) n) := by
  by_cases h0 : n = 0
  · subst n
    simp only [quad_zero]
    exact m.ok_zero hn
  simp only [quad_of_ne _ _ h0]
  refine m.ok_dens Λ hΛ (h := fun b => excise n (h b)) ?_ hn
  refine hh.extend (fun _ => excise_of_ne _ (Ne.symm h0)) ?_
  intro k hk
  by_cases he : k = n
  · subst k
    simp only [excise_same]
    exact m.ok_zero hn
  simp only [excise_of_ne _ he]
  exact hh.ok hk

end Logic
end

section
namespace Logic

open ZoomCalc

/-! ## True formal inverse and volume -/

variable [Zoom] {α σ β : Type} {ι : α → Type} [Finite σ]

section

variable {g : Meter σ ι} {z : Clocks ι × K4} (hg : (g 0 z).det ≠ 0)
include hg

private theorem normalized :
    Series.C ((g 0 z).det⁻¹) (0 : MI σ) * (pack g z).det 0 = 1 := by
  rw [Series.C_zero, Series.det_zero]
  exact inv_mul_cancel₀ hg

theorem pack_upper :
    pack (upper g) z = Series.invM (Series.C ((g 0 z).det⁻¹)) (pack g z) := by
  apply Matrix.ext; intro i j
  apply Series.ext; intro n
  rw [pack_apply, upper_apply]
  exact Series.invMIt_agree (normalized hg) n.size i j (Nat.le_refl n.size)

theorem point_volume :
    point (volume g) z =
    Series.volM (Series.C EE.half) (Series.C ((g 0 z).det⁻¹))
      (Series.C (KC.sqrt (-(g 0 z).det))) (pack g z) := by
  apply Series.ext; intro n
  rw [point_apply, volume_apply]
  exact Series.volMIt_agree _ _ (normalized hg) n.size (Nat.le_refl n.size)

theorem upper_mul : pack (upper g) z * pack g z = 1 := by
  rw [pack_upper hg]
  exact Series.invM_mul (normalized hg)

theorem mul_upper : pack g z * pack (upper g) z = 1 := by
  rw [pack_upper hg]
  exact Series.mul_invM (normalized hg)

theorem upper_zero : upper g 0 z = (g 0 z)⁻¹ := by
  have e := congrArg Series.head.mapMatrix (upper_mul hg)
  rw [map_mul, map_one] at e
  exact (Matrix.inv_eq_left_inv e).symm

theorem volume_zero : volume g 0 z = KC.sqrt (-(g 0 z).det) := by
  rw [← point_apply, point_volume hg, Series.volM_zero, Series.C_zero]

omit hg in
theorem volume_sq (hneg : (g 0 z).det.re < 0) :
    point (volume g) z * point (volume g) z = -(pack g z).det := by
  have hd : (g 0 z).det ≠ 0 := by
    intro h
    rw [h, KC.zero_re] at hneg
    exact lt_irrefl _ hneg
  rw [point_volume hd]
  refine Series.volM_sq_neg (normalized hd) ?_ ?_
  · rw [← map_add, EE.half, ← map_add, show (2⁻¹ : ℚ) + 2⁻¹ = 1 by norm_num, map_one, map_one]
  · rw [← map_mul, ← map_mul, ← sq, KC.sq_sqrt, neg_mul, mul_inv_cancel₀ hd, map_neg, map_one]
    rw [KC.neg_re]
    exact neg_pos.mpr hneg

variable {n : MI σ} {k : ℕ}

theorem upperIter_stable (h : n.size ≤ k) :
    upperIter k g n z = upper g n z := by
  apply Matrix.ext; intro i j
  rw [← pack_apply (upper g), pack_upper hg]
  exact Series.invMIt_agree (normalized hg) k i j h

theorem volumeIter_stable (h : n.size ≤ k) :
    volumeIter k g n z = volume g n z := by
  rw [← point_apply (f := volume g), point_volume hg]
  exact Series.volMIt_agree _ _ (normalized hg) k h

end

namespace Web

variable {D : Set (MI σ)} {P : WebRule σ β ι}
variable (W : Web D P) {g : β → Meter σ ι} (hg : WebInput P g)
variable (hdet : ∀ b z, (g b 0 z).det ≠ 0)
include W hg hdet

theorem upper_entries : Entries P (fun b => upper (g b)) := by
  intro i j
  apply W.lim (fun k => W.upperIter_entries hg k i j)
  intro n hn p
  apply (Filter.eventually_ge_atTop n.size).mono
  intro k hk
  simp only [entry, upperIter_stable (hdet _ _) hk, sub_self]
  exact Price.zero

theorem volume_rule : P (fun b => volume (g b)) := by
  apply W.lim (fun k => W.volumeIter_rule hg k)
  intro n hn p
  apply (Filter.eventually_ge_atTop n.size).mono
  intro k hk
  have e : ∀ b, volumeIter k (g b) n = volume (g b) n :=
    fun b => funext fun z => volumeIter_stable (hdet b z) hk
  simp only [e, sub_self]
  exact Price.zero

theorem dens_entries {Λ : β → KC} (hΛ : P (fun b => Series.C (fun _ => Λ b))) :
    Entries P (fun b => dens (Λ b) (g b)) :=
  W.dens_of Λ hΛ hg.entries (W.upper_entries hg hdet) (W.volume_rule hg hdet)

end Web
end Logic
end

namespace Logic

open ZoomCalc

namespace Loom

variable [Zoom] {α : Type} {ι : α → Type} {σ : Type}
variable [Finite σ] [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]

variable (L : Loom ι) (g : Meter σ ι) (seed : Threads σ ι)

@[simp] theorem trial_head (k : ℕ) (a : α) :
    L.trial g seed k a 0 = 0 := by
  cases k with
  | zero => rw [trial_zero]; rfl
  | succ _ => rw [trial_succ, turn_zero]

@[simp] theorem solve_zero (a : α) : L.solve g seed a 0 = 0 := by
  rw [solve_apply]
  simp only [trial_head]
  exact (convs_profileLimit ⟨0, .const 0⟩).uniq (.const 0)

@[simp] theorem fabric_zero : L.fabric g seed 0 = g 0 := by
  let := Fintype.ofFinite α
  simp only [fabric, stitch_apply, solve_zero, Finset.sum_const_zero, add_zero]

end Loom

/-! ## Tariff examples -/

namespace Tariff

variable {σ : Type} [Finite σ]

/-- A tariff from arbitrary per-tag prices and a fixed reserve. -/
def weighted (D : Set (MI σ)) (f : σ → ℝ) (r : ℝ) : Tariff σ where
  D := D
  p n := MI.weight f n + r
  reserve := r

/-- Constant price per tag. -/
def linear (D : Set (MI σ)) (c r : ℝ) : Tariff σ where
  D := D
  p n := c * n.size + r
  reserve := r

/-- Constant price per tag, through a given total degree. -/
def cap (k : ℕ) (c r : ℝ) : Tariff σ := linear {n | n.size ≤ k} c r

variable {D : Set (MI σ)} {f : σ → ℝ} {c r w : ℝ} {k : ℕ}

theorem weighted_balanced (h : MI.Down D) : (weighted D f r).Balanced where
  down := h
  add _ _ _ := by
    dsimp only [weighted]
    rw [MI.weight_add]
    exact le_of_eq (by abel)

theorem weighted_valid (h : MI.Down D) (hw : 0 < w) (hr : 10000*w ≤ r) :
    (weighted D f r).Valid w :=
  ⟨weighted_balanced h, hw, hr⟩

theorem linear_balanced (h : MI.Down D) : (linear D c r).Balanced where
  down := h
  add _ _ _ := by
    dsimp only [linear]
    rw [MI.size_add, Nat.cast_add, mul_add]
    exact le_of_eq (by abel)

theorem linear_valid (h : MI.Down D) (hw : 0 < w) (hr : 10000*w ≤ r) :
    (linear D c r).Valid w :=
  ⟨linear_balanced h, hw, hr⟩

theorem cap_balanced : (cap (σ := σ) k c r).Balanced :=
  linear_balanced (MI.down_size k)

theorem cap_valid (hw : 0 < w) (hr : 10000*w ≤ r) :
    (cap (σ := σ) k c r).Valid w :=
  ⟨cap_balanced, hw, hr⟩

end Tariff
end Logic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
