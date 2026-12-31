module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Two.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorTStdLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory

/-!
# Two moments: analytic preparations

Regularity helpers, smooth periodic wrapping, solution of a small
lattice system and Fourier decay estimates for a family of brackets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Two

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZRead

/-!
# Bookkeeping regularity on a region

`Reg T k s f` records `Regular` estimates about centers in `s`.
The main regions are the whole space and the elements of price zero (`mild`).
We collect elementary, integration and differentiation rules.
-/

section
open ZoomCalc
open scoped Matrix
open Set
open scoped FastAdd

-- For uniformity throughout we use all the shape hypotheses, including
-- for many simple lemmas that don't require them.

set_option linter.unusedSectionVars false

def mild {X : Type} [Prices X] : Set X := {x | Price 0 x}

def Stable {X : Type} [Prices X] [Sub X] (T : ℝ) (s : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ s → disc T x ⊆ s

variable [Zoom] {T U k p q : ℝ}
variable {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
variable {A A₀ : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

variable {s t : Set X} {D : Set A}

theorem stable_univ : Stable T (univ : Set X) := fun _ _ => subset_univ _

theorem stable_mild (hT : 0 ≤ T) : Stable T (mild : Set X) := by
  intro x hx y hy
  change Price 0 x at hx
  change Price 0 y
  simpa only [sub_add_cancel] using ((mem_disc.mp hy).mono hT).price.add hx

structure Reg (T k : ℝ) (s : Set X) (f : X → A) : Prop where
  lifts : LiftsOn f s
  hol {x} : x ∈ s → Hol f (disc T x)
  cost {x} : x ∈ s → ∀ y ∈ disc T x, Price k (f y)

variable {f g : X → A}

theorem Regular.reg (h : Regular T k f) : Reg T k univ f :=
  ⟨h.lifts, fun {_} _ => h.hol _, fun {_} _ y _ => h.price y⟩

namespace Reg

theorem price (h : Reg T k s f) {x} (hx : x ∈ s) : Price k (f x) :=
  h.cost hx x (by rw [mem_disc, sub_self]; exact .zero)

theorem regular (h : Reg T k univ f) : Regular T k f :=
  ⟨fun _ => h.hol trivial, h.lifts, fun _ => h.price trivial⟩

theorem of_stable (hs : Stable T s) (hl : LiftsOn f s)
    (hh : ∀ x ∈ s, Hol f (disc T x)) (hp : ∀ x ∈ s, Price k (f x)) :
    Reg T k s f :=
  ⟨hl, fun {_} => hh _, fun hx y hy => hp y (hs hx hy)⟩

theorem atZ (h : Reg T k s f) {x} (hx : x ∈ s) : HolAt f x :=
  (h.hol hx).atZ ⟨_, Subset.rfl⟩

theorem mono (h : Reg T k s f) (hp : p ≤ k) : Reg T p s f :=
  ⟨h.lifts, h.hol, fun hx y hy => (h.cost hx y hy).mono hp⟩

theorem restr (h : Reg T k s f) (ht : t ⊆ s) : Reg T k t f :=
  ⟨h.lifts.mono ht, fun hx => h.hol (ht hx), fun hx => h.cost (ht hx)⟩

theorem subdisc (htu : T ≤ U) {x : X} : disc U x ⊆ disc T x :=
  fun _ hy => mem_disc.mpr ((mem_disc.mp hy).mono htu)

theorem thin (h : Reg T k s f) (htu : T ≤ U) : Reg U k s f :=
  ⟨h.lifts, fun hx => (h.hol hx).mono (subdisc htu),
    fun hx y hy => h.cost hx y (subdisc htu hy)⟩

theorem add (hf : Reg T k s f) (hg : Reg T k s g) :
    Reg T k s (fun x => f x + g x) :=
  ⟨hf.lifts.add hg.lifts, fun hx => (hf.hol hx).add (hg.hol hx),
    fun hx y hy => (hf.cost hx y hy).add (hg.cost hx y hy)⟩

theorem sub {f : X → A} {g : X → A}
    (hf : Reg T k s f) (hg : Reg T k s g) :
    Reg T k s (fun x => f x - g x) :=
  ⟨hf.lifts.sub hg.lifts, fun hx => (hf.hol hx).sub (hg.hol hx),
    fun hx y hy => (hf.cost hx y hy).sub (hg.cost hx y hy)⟩

theorem neg {f : X → A}
    (hf : Reg T k s f) :
    Reg T k s (fun x => -f x) :=
  ⟨hf.lifts.neg, fun hx => (hf.hol hx).neg,
    fun hx y hy => (hf.cost hx y hy).neg⟩

theorem smul {f : X → K} {g : X → A}
    (hf : Reg T p s f) (hg : Reg T k s g) :
    Reg T (p + k) s (fun x => f x • g x) :=
  ⟨hf.lifts.smul hg.lifts, fun hx => (hf.hol hx).smul (hg.hol hx),
    fun hx y hy => (hf.cost hx y hy).smul (hg.cost hx y hy)⟩

theorem mul {f : X → K} {g : X → K}
    (hf : Reg T p s f) (hg : Reg T k s g) :
    Reg T (p + k) s (fun x => f x * g x) :=
  ⟨hf.lifts.mul hg.lifts, fun hx => (hf.hol hx).mul (hg.hol hx),
    fun hx y hy => (hf.cost hx y hy).mul (hg.cost hx y hy)⟩

theorem cmul {f : X → KC} {g : X → KC}
    (hf : Reg T p s f) (hg : Reg T k s g) :
    Reg T (p + k) s (fun x => f x * g x) :=
  ⟨hf.lifts.mul hg.lifts, fun hx => (hf.hol hx).mul (hg.hol hx),
    fun hx y hy => (hf.cost hx y hy).mul (hg.cost hx y hy)⟩

theorem pair {f : X → A} {g : X → B}
    (hf : Reg T k s f) (hg : Reg T k s g) :
    Reg T k s (fun x => (f x, g x)) :=
  ⟨hf.lifts.pair hg.lifts, fun hx => (hf.hol hx).pair (hg.hol hx),
    fun hx y hy => (hf.cost hx y hy).pair (hg.cost hx y hy)⟩

theorem fst {f : X → A × B}
    (hf : Reg T k s f) :
    Reg T k s (fun x => (f x).1) :=
  ⟨hf.lifts.fst, fun hx => (hf.hol hx).fst,
    fun hx y hy => (hf.cost hx y hy).fst⟩

theorem snd {f : X → A × B}
    (hf : Reg T k s f) :
    Reg T k s (fun x => (f x).2) :=
  ⟨hf.lifts.snd, fun hx => (hf.hol hx).snd,
    fun hx y hy => (hf.cost hx y hy).snd⟩

theorem smull {r : X → K} (hr : Reg T 0 s r) (hf : Reg T k s f) :
    Reg T k s (fun x => r x • f x) := (hr.smul hf).mono (by rw [zero_add])

theorem smulr {r : X → K} (hr : Reg T k s r) (hf : Reg T 0 s f) :
    Reg T k s (fun x => r x • f x) := (hr.smul hf).mono (by rw [add_zero])

theorem mull {f g : X → K} (hf : Reg T 0 s f) (hg : Reg T k s g) :
    Reg T k s (fun x => f x * g x) := hf.smull hg

theorem mulr {f g : X → K} (hf : Reg T k s f) (hg : Reg T 0 s g) :
    Reg T k s (fun x => f x * g x) := hf.smulr hg

theorem const {a : A} (ha : Price k a) : Reg T k s (fun _ => a) :=
  ⟨.const a, fun _ => .const a, fun _ _ _ => ha⟩

theorem zero : Reg T k s (fun _ => (0:A)) := const .zero

theorem one : Reg T 0 s (fun _ => (1:K)) := const .one

theorem sum {ι : Type} {t : Finset ι} {h : X → ι → A}
    (hh : ∀ i ∈ t, Reg T k s (fun x => h x i)) :
    Reg T k s (fun x => ∑ i ∈ t, h x i) :=
  ⟨.sum (fun i hi => (hh i hi).lifts),
    fun hx => .sum (fun i hi => (hh i hi).hol hx),
    fun hx y hy => .sum (fun i hi => (hh i hi).cost hx y hy)⟩

theorem linear (hf : Reg T k s f) (L : A →ₗ[K] B) (hp : ∀ ⦃a⦄, Price k a → Price k (L a)) :
    Reg T k s (fun x => L (f x)) :=
  ⟨hf.lifts.linear L, fun hx => (hf.hol hx).linear L,
    fun hx y hy => hp (hf.cost hx y hy)⟩

theorem apply {ι : Type} [Finite ι] {f : X → ι → A} (hf : Reg T k s f) (i : ι) :
    Reg T k s (fun x => f x i) :=
  hf.linear (LinearMap.proj i) (fun _ h => h.apply i)

theorem pi {ι : Type} [Finite ι] {f : X → ι → A}
    (hf : ∀ i, Reg T k s (fun x => f x i)) : Reg T k s f :=
  ⟨.pi (fun i => (hf i).lifts), fun hx _ ha hm i => (hf i).hol hx ha hm,
    fun hx y hy i => (hf i).cost hx y hy⟩

theorem entry {ι κ : Type} [Finite ι] [Finite κ] {f : X → Matrix ι κ A}
    (hf : Reg T k s f) (i : ι) (j : κ) : Reg T k s (fun x => f x i j) :=
  ((apply (f := fun x i j => f x i j) hf i).apply j)

theorem matrix {ι κ : Type} [Finite ι] [Finite κ] {f : X → Matrix ι κ A}
    (hf : ∀ i j, Reg T k s (fun x => f x i j)) : Reg T k s f :=
  pi (f := fun x i j => f x i j) (fun i => pi (hf i))

theorem vec {f g : X → A}
    (hf : Reg T k s f) (hg : Reg T k s g) :
    Reg T k s (fun x => ![f x, g x]) := by
  apply pi; intro i
  fin_cases i
  · exact hf
  · exact hg

theorem mildId : Reg 0 0 mild (fun x : X => x) :=
  of_stable (stable_mild le_rfl) .id (fun _ _ => .id) (fun _ => fun h => h)

theorem re {f : X → KC} (hf : Reg T k s f) : Reg T k s (fun x => (f x).re) :=
  hf.linear KC.reₗ (fun _ h => h.1)

theorem ofK {f : X → K} (hf : Reg T k s f) : Reg T k s (fun x => KC.ofK (f x)) :=
  hf.linear (Algebra.linearMap K KC) (fun _ h => h.ofK)

/-! ## Precomposition -/

theorem pre {g : A → B} (hg : Reg U k D g) (hl : LiftsOn f s)
    (hh : ∀ x ∈ s, Hol f (disc T x)) (hd : ∀ x ∈ s, MapsTo f (disc T x) (disc U (f x)))
    (hs : MapsTo f s D) : Reg T k s (fun x => g (f x)) :=
  ⟨hg.lifts.comp hl hs, fun hx => (hg.hol (hs hx)).comp (hh _ hx) (hd _ hx),
    fun hx _ hy => hg.cost (hs hx) _ (hd _ hx hy)⟩

theorem through_disc [ArcTheory] (hf : Reg U p s f) {x} (hx : x ∈ s)
    (h : U ≤ T) (hq : q ≤ p + T - U) :
    MapsTo f (disc T x) (disc q (f x)) := by
  intro y hy
  exact ((hf.hol hx).high_sub_disc (hf.cost hx) (subdisc h hy)
    (by rw [mem_disc, sub_self]; exact .zero) (mem_disc.mp hy)).mono hq

theorem comp [ArcTheory] {g : A → B} (hg : Reg T k D g)
    (hf : Reg 0 0 s f) (hT : 0 ≤ T) (hs : MapsTo f s D) :
    Reg T k s (fun x => g (f x)) :=
  hg.pre hf.lifts (fun _ => (hf.thin hT).hol)
    (fun _ hx => hf.through_disc hx hT (by rw [zero_add, sub_zero])) hs

theorem mild_comp [ArcTheory] {g : A → B} (hg : Reg T k mild g)
    (hf : Reg 0 0 s f) (hT : 0 ≤ T) : Reg T k s (fun x => g (f x)) :=
  hg.comp hf hT fun _ hx => hf.price hx

theorem thru [ArcTheory] {g : A → B} (hg : Reg 0 k univ g) (hf : Reg T 0 s f) :
    Reg T k s (fun x => g (f x)) :=
  hg.pre hf.lifts (fun _ => hf.hol)
    (fun _ hx => hf.through_disc hx le_rfl (by rw [add_sub_cancel_right])) (mapsTo_univ _ _)

theorem global_comp [ArcTheory] {g : A → B} (hg : Reg T k univ g)
    (hf : Reg 0 0 s f) (hT : 0 ≤ T) : Reg T k s (fun x => g (f x)) :=
  hg.comp hf hT (mapsTo_univ _ _)

/-! ## Elementary operations -/

section
variable [ElemTheory]

theorem cos : Reg 0 0 univ K.cos :=
  of_stable stable_univ (by zread) (fun x _ => hol_cos x) (fun _ _ => by zprice [])

theorem sin : Reg 0 0 univ K.sin :=
  of_stable stable_univ (by zread) (fun x _ => hol_sin x) (fun _ _ => by zprice [])

theorem wave : Reg 0 0 univ KC.wave :=
  of_stable stable_univ (by zread) (fun x _ => hol_wave x) (fun _ _ => by zprice [])

end

theorem exact_on_disc [ArcTheory] (hf : Reg T p s f)
    {x} (hx : x ∈ s) (hl : Low p (f x)) {y} (hy : y ∈ disc T x) :
    ExactPrice p (f y) := by
  have h : High p (f y - f x) := hf.through_disc hx le_rfl (by simp) hy
  exact ⟨hf.cost hx y hy, by simpa using hl.sub h.sub_symm⟩

theorem inv [ArcTheory] {f : X → K} (hf : Reg T p s f)
    (hl : ∀ x ∈ s, Low p (f x)) : Reg T (-p) s (fun x => (f x)⁻¹) where
  lifts := hf.lifts.inv (fun x hx => (hl x hx).ne_zero)
  hol hx := (hf.hol hx).inv (fun _ hy => hf.exact_on_disc hx (hl _ hx) hy)
  cost hx _ hy := (hf.exact_on_disc hx (hl _ hx) hy).low.inv

theorem sqrt0 [ElemTheory] [ArcTheory] {f : X → K} (hf : Reg T 0 s f)
    (hl : ∀ x ∈ s, Low 0 (f x)) : Reg T 0 s (fun x => K.sqrt (f x)) where
  lifts := by zread [hf.lifts]
  hol hx := (hol_sqrt (hl _ hx)).comp (hf.hol hx) (hf.through_disc hx le_rfl (by simp))
  cost hx y hy := by zprice [hf.cost hx y hy]

theorem inv0 [ArcTheory] {f : X → K} (hf : Reg T 0 s f)
    (hl : ∀ x ∈ s, Low 0 (f x)) : Reg T 0 s (fun x => (f x)⁻¹) :=
  (hf.inv hl).mono (by rw [neg_zero])

theorem div0 [ArcTheory] {f g : X → K} (hf : Reg T k s f) (hg : Reg T 0 s g)
    (hl : ∀ x ∈ s, Low 0 (g x)) : Reg T k s (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact hf.mulr (hg.inv0 hl)

/-! ## Differentiation -/

theorem dif [ArcTheory] (hf : Reg T k s f) (hs : Stable T s)
    {v : X} (hv : Price 0 v) : Reg T (k - T) s (fun x => difZ f x v) where
  hol hx := (hf.hol hx).hol_difZ_const (.disc _ _) v
  cost hx _ hy := by
    simpa only [add_zero] using (hf.hol hx).price_difZ_disc (hf.cost hx) hy hv
  lifts := by
    apply LiftsOn.limit
    intro r
    obtain ⟨q, hq, hqr⟩ : ∃ q, T < q ∧ r ≤ -q + (k + 2 * (q - T)) := by
      refine ⟨max (T + 1) (r - k + 2 * T), ?_, ?_⟩
      · exact lt_of_lt_of_le (lt_add_one T) (le_max_left _ _)
      · linarith [le_max_right (T + 1) (r - k + 2 * T)]
    have hp : Price q (mon q • v) := by simpa only [add_zero] using (Price.mon q).smul hv
    refine ⟨fun x => (mon q)⁻¹ • (f (x + mon q • v) - f x), ?_, ?_⟩
    · refine (LiftsOn.const _).smul ((hf.lifts.comp (LiftsOn.id.add (.const _)) ?_).sub hf.lifts)
      intro x hx
      exact hs hx (by rw [mem_disc, add_sub_cancel_left]; exact hp.high hq)
    · intro x hx
      have h := (ExactPrice.mon q).low.inv.smul
        ((hf.hol hx).price_taylor₂Z (hf.cost hx) (hp.high hq) hp)
      rw [(hf.atZ hx).difZ_dir_smul, smul_sub, inv_smul_smul₀ (mon_pos q).ne'] at h
      exact h.mono hqr

/-! ## Integration -/

theorem slice {g : X × A → B} (hg : Reg T k (s ×ˢ D) g)
    {a} (ha : a ∈ D) : Reg T k s (fun x => g (x, a)) :=
  hg.pre (LiftsOn.id.pair (.const a)) (fun _ _ => Hol.id.pair (.const a))
    (fun _ _ _ hy => High.pair hy (by rw [sub_self]; exact .zero)) (fun _ hx => ⟨hx, ha⟩)

theorem slice_mild {g : X × A → B} (hg : Reg T k mild g) {a} (ha : Price 0 a) :
    Reg T k mild (fun x => g (x, a)) :=
  slice (D := mild) (hg.restr (fun _ h => ⟨h.1, h.2⟩)) ha

section
variable {Y Y₀ : Type} [Reps Y Y₀] {μ : MeasureZ Y} [μ.Finite] {F : X × Y → B}

theorem lift_fiber (hl : LiftsOn F (s ×ˢ μ.set)) {x} (hx : x ∈ s) :
    LiftsOn (fun a => F (x, a)) μ.set :=
  hl.comp ((LiftsOn.const x).pair .id) (fun _ ha => ⟨hx, ha⟩)

variable [IntegrationTheory]

theorem integral_dif (hs : Stable T s)
    (hl : LiftsOn F (s ×ˢ μ.set)) (hr : ∀ a ∈ μ.set, Reg T k s (fun x => F (x, a)))
    {x} (hx : x ∈ s) (v) :
    HasDifZ (fun x => ∫ᶻ a, F (x, a) ∂μ) x v
      (∫ᶻ a, difZ (fun y => F (y, a)) x v ∂μ) :=
  hasDifZ_integralZ_hol (fun a ha => (hr a ha).hol hx)
    (fun _ hy => (lift_fiber hl (hs hx hy)).integrableZ) (.disc _ _) v

theorem integral_reg [GenericTheory] (hs : Stable T s) (hm : Price 0 μ.mass)
    (hl : LiftsOn F (s ×ˢ μ.set)) (hr : ∀ a ∈ μ.set, Reg T k s (fun x => F (x, a))) :
    Reg T k s (fun x => ∫ᶻ a, F (x, a) ∂μ) where
  lifts := LiftsOn.integralZ_finite hl
  hol hx := hol_integralZ (fun a ha => (hr a ha).hol hx)
    (fun _ hy => (lift_fiber hl (hs hx hy)).integrableZ)
  cost hx y hy := by
    simpa only [zero_add] using price_integralZ_finite hm (lift_fiber hl (hs hx hy))
      (fun a ha => (hr a ha).cost hx y hy)
end

section
variable {μ : MeasureZ A} [μ.Finite] [IntegrationTheory]
  {F : X × A → B}

theorem int_mild [GenericTheory] (hf : Reg T k mild F)
    (hT : 0 ≤ T) (hm : Price 0 μ.mass) (hb : μ.set ⊆ mild) :
    Reg T k mild (fun x => ∫ᶻ a, F (x, a) ∂μ) :=
  integral_reg (stable_mild hT) hm
    (hf.lifts.mono (fun _ h => ⟨h.1, hb h.2⟩)) (fun _ ha => hf.slice_mild (hb ha))

theorem dif_int_mild (hf : Reg T k mild F)
    (hT : 0 ≤ T) (hb : μ.set ⊆ mild) {x} (hx : Price 0 x) (v) :
    HasDifZ (fun x => ∫ᶻ a, F (x, a) ∂μ) x v
      (∫ᶻ a, difZ (fun y => F (y, a)) x v ∂μ) :=
  integral_dif (stable_mild hT)
    (hf.lifts.mono (fun _ h => ⟨h.1, hb h.2⟩)) (fun _ ha => hf.slice_mild (hb ha)) hx v

end

end Reg

end

/-!
# A periodic wrap and standard smooth lifts

Use a smooth periodic map equal to the identity near zero.
This gets local data onto a torus (and extends it globally) without
spurious boundary terms or loss on zoom widths.
-/

section
open ZoomCalc
open scoped Matrix
open Ultra Set
open scoped ContDiff

/-! ## Standard lift tools -/
section
variable [Zoom] {A R B S : Type} [Reps A R] [Reps B S]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [RepsCart A R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [RepsCart B S]
  [TransferTheory] {f : R → S} {x : A} {u : Hy R}

theorem std_reads (hf : ContDiff ℝ ∞ f)
    (hx : Limited x) (hu : Reads x u) : Reads (shadowZ A B f x) (f u) :=
  let ⟨_, h⟩ := hx
  h.reads_shadowZ hf.contDiffAt hu

theorem std_limited (hf : ContDiff ℝ ∞ f) (hx : Limited x) :
    Limited (shadowZ A B f x) :=
  let ⟨_, h⟩ := hx
  (h.shadowZ_map hf.contDiffAt).limited

theorem reg_std (hf : ContDiff ℝ ∞ f) :
    Reg 0 0 {x | Limited x} (shadowZ A B f) where
  lifts := ⟨f, fun _ hx _ => std_reads hf hx⟩
  hol hx :=
    let ⟨_, h⟩ := hx
    h.hol_shadowZ_disc hf.contDiffAt
  cost hx _ hy :=
    let ⟨_, h⟩ := hx
    (h.on_disc hy).price_shadowZ hf.contDiffAt

end

/-! ## Angle on a cap -/

namespace Cap

open Real

def sq (x : ℝ) := x ^ 2 + expNegInvGlue (1 / 2 - x)

theorem sq_pos (x : ℝ) : 0 < sq x := by
  by_cases hx : x = 0
  · subst x; simpa [sq] using expNegInvGlue.pos_of_pos (show 0 < (1:ℝ) / 2 by norm_num)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (expNegInvGlue.nonneg _)

def angle (v : V 2) := (arctan (v 1 / √(sq (v 0)))) / (2 * π)

theorem angle_smooth : ContDiff ℝ ∞ angle := by
  have hs : ContDiff ℝ ∞ sq :=
    (contDiff_id.pow 2).add (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  unfold angle
  apply ContDiff.div_const
  exact ((contDiff_apply ℝ ℝ 1).div ((hs.comp (contDiff_apply ℝ ℝ 0)).sqrt
    (fun _ => (sq_pos _).ne')) (fun _ => (sqrt_pos.mpr (sq_pos _)).ne')).arctan

end Cap

def omegaR (x : ℝ) : V 2 := ![Real.cos x, Real.sin x]

theorem omegaR_smooth : ContDiff ℝ ∞ omegaR := by
  rw [contDiff_pi]; intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

open Real in
def wrapR (x : ℝ) := Cap.angle (omegaR (2 * π * x))

theorem wrapR_smooth : ContDiff ℝ ∞ wrapR :=
  Cap.angle_smooth.comp (omegaR_smooth.comp (contDiff_const.mul contDiff_id))

open Real in
theorem wrapR_periodic (x : ℝ) (n : ℤ) : wrapR (x + n) = wrapR x := by
  unfold wrapR omegaR
  rw [mul_add, mul_comm _ (n:ℝ), cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

open Real in
theorem wrapR_eq {x : ℝ} (hx : |x| ≤ 1 / 16) : wrapR x = x := by
  let t := 2 * π * x
  have h : |t| < π / 3 := by
    unfold t; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    exact mul_le_mul_of_nonneg_left hx (by positivity) |>.trans_lt (by linarith [pi_pos])
  have hc : 1 / 2 ≤ cos t := by
    rw [← cos_pi_div_three, ← cos_abs t]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) h.le
  change arctan (sin t / √(Cap.sq (cos t))) / (2 * π) = x
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (show |t| < π / 2 from h.trans (by linarith [pi_pos]))
  rw [Cap.sq, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hc), add_zero,
    sqrt_sq (by linarith), ← tan_eq_sin_div_cos, arctan_tan h₁ h₂]
  exact mul_div_cancel_left₀ _ (by positivity)

variable [Zoom]

theorem omega_limited (t : K) : Limited (omega t) := by
  refine limited_pi_iff.mpr fun i => .of_bound (r := 1) ?_
  rw [map_one]
  fin_cases i
  · exact t.abs_cos_le_one
  · exact t.abs_sin_le_one

theorem omega_reads {t : K} {T : Hy ℝ} (h : Reads t T) :
    Reads (omega t) (omegaR T) := by
  unfold omega omegaR; zread [h]

theorem reg_omega [ElemTheory] : Reg 0 0 univ omega :=
  Reg.cos.vec Reg.sin

def spin (x : K) := omega (2 * K.pi * x)

theorem reg_spin [ElemTheory] : Reg 0 0 univ spin := by
  refine reg_omega.pre (by zread) (fun _ _ => (Hol.const _).mul .id)
    (fun x _ y hy => ?_) (mapsTo_univ _ _)
  rw [mem_disc, ← mul_sub]
  zprice [hy]

def wrap (x : K) : K :=
  shadowZ (KV 2) K Cap.angle (spin x)

section
variable [TransferTheory]

theorem reg_wrap [ElemTheory] [ArcTheory] : Reg 0 0 univ wrap :=
  (reg_std Cap.angle_smooth).comp reg_spin le_rfl (fun _ _ => omega_limited _)

theorem wrap_limited (x : K) : Limited (wrap x) :=
  std_limited Cap.angle_smooth (omega_limited _)

theorem wrap_reads {x : K} {X : Hy ℝ} (h : Reads x X) :
    Reads (wrap x) (wrapR X) :=
  std_reads Cap.angle_smooth (omega_limited _) (omega_reads (by zread [h]))

theorem wrap_periodic (x : K) {n : K} (h : IntK n) : wrap (x + n) = wrap x := by
  obtain ⟨_, hn⟩ := h
  exact (wrap_reads ((Reads.rep x).add hn)).eq (wrap_reads (.rep _))
    (.of_forall (wrapR_periodic _ _))

theorem wrap_eq {x : K} (hx : |x| < 1 / 16) : wrap x = x := by
  have r : Reads (1 / 16 : K) ((1:ℝ) / 16) := by zread; norm_num
  exact (wrap_reads (.rep x)).eq (.rep x)
    (((Reads.rep x).abs.ev_lt r hx).mono fun h => wrapR_eq h.le)
end

def tile (x : KV 2) : KV 2 := fun j => wrap (x j)

-- No zoom dependence.

def tileR (x : V 2) : V 2 := fun j => wrapR (x j)

omit [Zoom] in
theorem tileR_smooth : ContDiff ℝ ∞ tileR :=
  contDiff_pi.mpr fun j => wrapR_smooth.comp (contDiff_apply ℝ ℝ j)

variable [TransferTheory]

theorem tile_limited (x : KV 2) : Limited (tile x) :=
  limited_pi_iff.mpr fun _ => wrap_limited _

theorem tile_reads {x} {X : Hy (V 2)} (h : Reads x X) : Reads (tile x) (tileR X) :=
  fun j => wrap_reads (h j)

theorem tile_periodic : PeriodicZ tile :=
  fun _ _ h => funext fun j => wrap_periodic _ (cartInt_k.mp (cartInt_pi.mp h j))

theorem tile_eq {x : KV 2} (hx : ∀ j, |x j| < 1 / 16) : tile x = x :=
  funext fun j => wrap_eq (hx j)

theorem reg_tile [ElemTheory] [ArcTheory] : Reg 0 0 univ tile := by
  refine Reg.pi fun j => ?_
  exact reg_wrap.pre (by zread) (fun _ _ => Hol.id.apply j)
    (fun _ _ _ hy => (mem_disc.mp hy).apply j) (mapsTo_univ _ _)

end

/-!
# Inverting a small lattice perturbation

Solve an equation on the frequency lattice which will arise by
composing a parametrix with the moment map. We have a small off-diagonal
decay bound and exact support restriction to differences of price zero.
As a consequence we lose neither width nor price.

The lattice and its summation are not locally finite; we work over
the zoom field, including a liftability condition. Key steps:

* Dimension-counting on representatives of bounded box problems
  (an extra scalar unknown gives a normalized homogeneous solution).
* Max principle from row bounds.
* Rapid decay outside any excess bandwidth, by maximizing with
  polynomial weights; thus exact support at the original bandwidth.
-/

section
open ZoomCalc
open scoped Matrix
open Ultra Micro

namespace Grid

/-! ## Row majorant -/

def tailR (x : V 2) : ℝ := ((1 + ∑ j, (2 * Real.pi * x j) ^ 2) ^ 2)⁻¹

theorem tailR_pos (x : V 2) : 0 < tailR x := by unfold tailR; positivity

theorem tailR_eq (n : Λ 2) : tailR (grid n) = sob (-4) n := by
  rw [sob_apply, Real.rpow_neg (brk_pos _).le, Real.rpow_ofNat]
  rw [show 4 = 2 * 2 from rfl, pow_mul, brk, Real.sq_sqrt (by positivity)]
  rfl

def budget : ℝ := 1 + ∑' n : Λ 2, tailR (grid n)

theorem budget_pos : 0 < budget :=
  add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun _ => (tailR_pos _).le)

theorem sum_tail_le (s : Finset (Λ 2)) (m : Λ 2) :
    ∑ n ∈ s, tailR (grid m - grid n) ≤ budget := by
  have hsum : Summable fun n : Λ 2 => tailR (grid n) := by
    simp_rw [tailR_eq]; exact summable_sob (by norm_num)
  rw [budget]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  refine le_trans ?_ (hsum.sum_le_tsum (s.map (Equiv.subLeft m).toEmbedding)
    (fun _ _ => (tailR_pos _).le))
  rw [Finset.sum_map]
  apply Finset.sum_le_sum fun n _ => ?_
  change _ ≤ tailR (grid (m - n))
  rw [grid_sub]

def tiny (ι : Type) [Fintype ι] : ℝ :=
  (budget * (Fintype.card ι + 1) * 4)⁻¹

theorem tiny_pos (ι : Type) [Fintype ι] : 0 < tiny ι := by
  have := budget_pos
  unfold tiny; positivity

section
variable [Zoom]

def tail (x : KV 2) : K := ((1 + ∑ j, (2 * K.pi * x j) ^ 2) ^ 2)⁻¹

theorem tail_pos (x : KV 2) : 0 < tail x := by unfold tail; positivity

theorem reads_tail {x : KV 2} {X : Hy (V 2)} (h : Reads x X) :
    Reads (tail x) (tailR X) := by
  unfold tail tailR
  zread [h]
  positivity

theorem integer_rep {m : KV 2} (hm : CartInt m) :
    ∃ M : Hy (Λ 2), Reads m (grid M) := by
  have h (j) : IntK (m j) := cartInt_k.mp (cartInt_pi.mp hm j)
  unfold IntK at h
  choose M hM using h
  exact ⟨(fun j => M j), hM⟩

theorem integral_tail_le [IntegrationTheory] {a b m : KV 2}
    (ha : CartInt a) (hb : CartInt b) (hm : CartInt m) :
    ∫ᶻ n, tail (m - n) ∂gridBoxZ a b ≤ K.real budget := by
  obtain ⟨A, hA⟩ := integer_rep ha
  obtain ⟨B, hB⟩ := integer_rep hb
  obtain ⟨M, hM⟩ := integer_rep hm
  refine (reads_gridBoxZ_pi (g := fun x => tailR (grid M - x)) ?_ hA hB).le (.real _) ?_
  · intro x _ X hX
    exact reads_tail (hM.sub hX)
  · exact Ev.of_forall (sum_tail_le _ M)

end

/-! ## Normalized raw solution -/

variable {ι : Type} [Fintype ι]

theorem normalized_kernel (L : (Option ι → ℂ) →ₗ[ℂ] (ι → ℂ)) :
    ∃ u, L u = 0 ∧ (∀ i, ‖u i‖ ≤ 1) ∧ (∃ i, ‖u i‖ = 1) := by
  have h : L.ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  have hmax j : ‖v j‖ ≤ ‖v i‖ := hi j (Finset.mem_univ j)
  have hp : 0 < ‖v i‖ := by
    by_contra! he
    exact h0 (funext fun j => norm_le_zero_iff.mp ((hmax j).trans he))
  rw [LinearMap.mem_ker] at hv
  refine ⟨(v i)⁻¹ • v, by rw [map_smul, hv, smul_zero], ?_, i, ?_⟩
  · intro j
    rw [Pi.smul_apply, norm_smul, norm_inv]
    exact (inv_mul_le_one₀ hp).mpr (hmax j)
  · rw [Pi.smul_apply, norm_smul, norm_inv, inv_mul_cancel₀ hp.ne']

theorem raw_kernel (s : Finset (Λ 2)) (H : ι → ι → V 2 × V 2 → ℂ)
    (f : ι → V 2 → ℂ) :
    ∃ (c : ℂ) (z : ι → Λ 2 → ℂ), ‖c‖ ≤ 1 ∧ (∀ i m, ‖z i m‖ ≤ 1) ∧
      (∀ i m, m ∉ s → z i m = 0) ∧
      (‖c‖ = 1 ∨ ∃ i m, m ∈ s ∧ ‖z i m‖ = 1) ∧
      ∀ i m, m ∈ s →
        z i m + ∑ j, ∑ n ∈ s, H i j (grid m, grid n) * z j n = c * f i (grid m) := by
  let L : (Option (ι × s) → ℂ) →ₗ[ℂ] (ι × s → ℂ) := {
    toFun := fun v p => v (some p) +
      (∑ j, ∑ n : s, H p.1 j (grid p.2, grid n) * v (some (j, n))) -
      v none * f p.1 (grid p.2)
    map_add' := by
      intros
      funext
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_mul]
      abel
    map_smul' := by
      intro c v
      funext
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_add, Finset.mul_sum,
        mul_left_comm _ c, mul_assoc]
  }
  obtain ⟨v, hv, hb, i, hi⟩ := normalized_kernel L
  let z (j : ι) (n : Λ 2) := if h : n ∈ s then v (some (j, ⟨n, h⟩)) else 0
  have hz (j) (n : s) : z j n = v (some (j, n)) := dite_eq_left n.2
  refine ⟨_, z, hb none, ?_, fun _ _ h => dite_eq_right h, ?_, ?_⟩
  · intro j n; unfold z; split
    · exact hb _
    · simp
  · rcases i with _|⟨i, m⟩
    · exact .inl hi
    · exact .inr ⟨i, m, m.2, by rw [hz, hi]⟩
  · intro j m hm
    simp_rw [← s.sum_attach, hz]
    have eq := congrFun hv (j, ⟨m, hm⟩)
    rw [show z j m = _ from hz j ⟨m, hm⟩]
    exact sub_eq_zero.mp eq

/-! ## Discrete readings -/

def snap (X : V 2) : Λ 2 := fun j => round (X j)

@[simp] theorem snap_grid (M : Λ 2) : snap (grid M) = M :=
  funext fun _ => round_intCast _

theorem ev_all {P : Hy (ι → Prop)} : Ev (∀ i, P i) ↔ ∀ i, Ev (P i) :=
  Filter.eventually_all

theorem ev_some {P : Hy (ι → Prop)} : Ev (∃ i, P i) ↔ ∃ i, Ev (P i) := by
  apply not_iff_not.mp
  rw [← ev_not]
  simp only [not_exists, ev_all, ev_not]

variable [Zoom]

section
variable {a b m : KV 2} {A B M : Hy (Λ 2)}

theorem rep_integer (hm : Reads m (grid M)) : CartInt m := by
  rw [cartInt_pi]; intro j; rw [cartInt_k]
  exact ⟨M j, hm j⟩

theorem snap_reads {X : Hy (V 2)} (hm : Reads m (grid M)) (hX : Reads m X) :
    Ev (snap X = M) := by
  simp only [funext_iff, ev_all]
  intro j
  have h : Reads (1 / 2 : K) ((1:ℝ) / 2) := by zread; norm_num
  filter_upwards [((hm j).sub h).ev_lt (hX j) (by linarith),
    (hX j).ev_lt ((hm j).add h) (by linarith)] with _ h g
  exact round_eq_iff.mpr ⟨h.le, g⟩

theorem mem_iff (ha : Reads a (grid A)) (hb : Reads b (grid B))
    (hm : Reads m (grid M)) :
    m ∈ (gridBoxZ a b).set ↔ Ev (M ∈ Finset.Icc A B) := by
  have h {x y : KV 2} {X Y : Hy (Λ 2)} (hx : Reads x (grid X)) (hy : Reads y (grid Y)) :
      Cart.LE x y ↔ Ev (X ≤ Y) := by
    rw [Cart.le_pi, show Ev (X ≤ Y) = Ev (∀ j, X j ≤ Y j) from rfl, ev_all]
    refine forall_congr' fun j => ?_
    have iff : Cart.LE (x j) (y j) ↔ x j ≤ y j := ⟨fun h => h (), fun h _ => h⟩
    exact iff.trans ((hx j).le_int_iff (hy j))
  rw [mem_gridBoxZ_set, and_iff_right (rep_integer hm), h ha hm, h hm hb]
  simp only [Finset.mem_Icc, ev_and]

theorem reads_mem (ha : Reads a (grid A)) (hb : Reads b (grid B))
    (h : Ev (M ∈ Finset.Icc A B)) :
    ∃ m : KV 2, m ∈ (gridBoxZ a b).set ∧ Reads m (grid M) := by
  have hmod (j) : Moderate (grid M j) := by
    refine ((ha j).abs.add (hb j).abs).moderate.of_bound (.of_abs_le ?_)
    filter_upwards [h] with _ h
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp h
    have ga : grid A j ≤ grid M j := Int.cast_le.mpr (h₁ j)
    have gb : grid M j ≤ grid B j := Int.cast_le.mpr (h₂ j)
    apply le_trans _ (le_abs_self _)
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (grid A j), abs_nonneg (grid B j)]
    · linarith [le_abs_self (grid B j), abs_nonneg (grid A j)]
  choose m hm using fun j => (hmod j).exists_value
  have r : Reads m (grid M) := hm
  exact ⟨m, (mem_iff ha hb r).mpr h, r⟩

end

theorem reads_ball {w : Hy ℂ} (h : Ev (‖w‖ ≤ 1)) : ∃ c : KC, Reads c w := by
  have hr : Moderate w.re := (Moderate.const 1).of_bound (.of_abs_le
    (h.mono fun g => ((Complex.abs_re_le_norm _).trans g).trans (le_abs_self _)))
  have hi : Moderate w.im := (Moderate.const 1).of_bound (.of_abs_le
    (h.mono fun g => ((Complex.abs_im_le_norm _).trans g).trans (le_abs_self _)))
  exact ⟨_, hr.reads.mk hi.reads⟩

theorem lift_grid (W : Hy (Λ 2 → ℂ)) (h : Ev (∀ M, ‖W M‖ ≤ 1)) :
    ∃ w : KV 2 → KC,
      ModelsOn w (fun X => W (snap X)) gridZ.set := by
  choose w hw using fun m : KV 2 =>
    reads_ball (w := W (snap (rep m))) (h.all _)
  refine ⟨w, ?_⟩
  intro m hm X hX
  obtain ⟨M, hM⟩ := integer_rep hm
  apply (hw m).congr
  filter_upwards [snap_reads hM (.rep _), snap_reads hM hX] with _ e e'
  rw [e, e']

/-! ## Nontrivial homogeneous solution in a box -/

abbrev Kernel (ι : Type) := ι → ι → KV 2 × KV 2 → KC
abbrev Data (ι : Type) := ι → KV 2 → KC

def row (H : Kernel ι) (z : Data ι) (μ : MeasureZ (KV 2)) (i : ι) (m : KV 2) : KC :=
  ∑ j, ∫ᶻ n, H i j (m, n) * z j n ∂μ

structure BoxData (z : Data ι) (a b : KV 2) : Prop where
  lifts i : LiftsOn (z i) gridZ.set
  supp i {m} : CartInt m → z i m ≠ 0 → m ∈ (gridBoxZ a b).set

def BoxSol (H : Kernel ι) (z f : Data ι) (a b : KV 2) : Prop :=
  ∀ i m, m ∈ (gridBoxZ a b).set → z i m + row H z (gridBoxZ a b) i m = f i m

variable {H : Kernel ι} {f z : Data ι} {a b : KV 2}

theorem box_kernel [IntegrationTheory]
    (ha : CartInt a) (hb : CartInt b)
    (hH : ∀ i j, LiftsOn (H i j) (gridZ.set ×ˢ gridZ.set))
    (hf : ∀ i, LiftsOn (f i) gridZ.set) :
    ∃ (c : KC) (z : Data ι),
      (c.abs = 1 ∨ ∃ i m, m ∈ (gridBoxZ a b).set ∧ (z i m).abs = 1) ∧
      BoxData z a b ∧ BoxSol H z (fun i m => c * f i m) a b := by
  obtain ⟨A, hA⟩ := integer_rep ha
  obtain ⟨B, hB⟩ := integer_rep hb
  unfold LiftsOn at hH hf
  choose D hD using hH
  choose F hF using hf
  obtain ⟨C, hC⟩ := ev_exists.mp (Ev.of_forall
    (raw_kernel (Finset.Icc A B) (fun i j => D i j) (fun i => F i)))
  obtain ⟨W, hW⟩ := ev_exists.mp hC
  clear hC
  simp only [ev_and] at hW
  obtain ⟨hc₀, hW₀, hsupp, hone, heq⟩ := hW
  obtain ⟨c, hc⟩ := reads_ball hc₀
  choose z hz using fun i => lift_grid (W i) (hW₀.all i)
  have hz' (i) {m : KV 2} {M : Hy (Λ 2)} (hm : Reads m (grid M)) :
      Reads (z i m) (W i M) := by
    simpa only [snap_grid] using hz i (rep_integer hm) hm
  refine ⟨c, z, ?_, ⟨fun i => ⟨_, hz i⟩, ?_⟩, ?_⟩
  · rcases ev_or.mp hone with h|h
    · exact .inl (hc.norm.eq .one h)
    obtain ⟨i, h⟩ := ev_some.mp h
    obtain ⟨M, h⟩ := ev_exists.mp h
    obtain ⟨m, hmem, hm⟩ := reads_mem hA hB h.left
    exact .inr ⟨i, m, hmem, (hz' i hm).norm.eq .one h.right⟩
  · intro i m hm hne
    obtain ⟨M, hM⟩ := integer_rep hm
    rw [mem_iff hA hB hM]
    by_contra h
    exact hne ((hz' i hM).eq .zero ((ev_not.mpr h).mp ((hsupp.all i).all M)))
  · intro i m hmem
    obtain ⟨M, hM⟩ := integer_rep hmem.1
    have r (j) :
        Reads (∫ᶻ n, H i j (m, n) * z j n ∂gridBoxZ a b)
          (∑ n ∈ Finset.Icc A B, D i j (grid M, grid n) * W j n) := by
      have hr := reads_gridBoxZ_pi (f := fun n => H i j (m, n) * z j n)
        (g := fun N => D i j (grid M, N) * W j (snap N))
        (fun n hn _ hN =>
          (@hD i j (m, n) ⟨hmem.1, hn.1⟩ _ (hM.pair hN)).mul (hz j hn.1 hN)) hA hB
      exact hr.congr (.of_forall (Finset.sum_congr rfl fun n _ =>
        show D i j (grid M, grid n) * W j (snap (grid n)) = _ from by rw [snap_grid]))
    exact ((hz' i hM).add (.sum fun j _ => r j)).eq (hc.mul (hF i hmem.1 hM))
      (((mem_iff hA hB hM).mp hmem).mp ((heq.all i).all M))

/-! ## Max principle -/

structure Small (H : Kernel ι) : Prop where
  lifts i j : LiftsOn (H i j) (gridZ.set ×ˢ gridZ.set)
  localizes i j {m n} : CartInt m → CartInt n → H i j (m, n) ≠ 0 → Price 0 (m - n)
  bound i j {m n} : CartInt m → CartInt n →
    (H i j (m, n)).abs ≤ K.real (tiny ι) * tail (m - n)

theorem tiny_budget :
    (Fintype.card ι : K) * (K.real (tiny ι) * K.real budget) ≤ 1 / 4 := by
  have h : (Fintype.card ι : ℝ) * (tiny ι * budget) ≤ 1 / 4 := by
    unfold tiny
    have := budget_pos
    field_simp
    linarith
  simpa only [map_mul, map_div₀, map_one, map_ofNat, map_natCast] using
    K.real_strictMono.monotone h

theorem abs_sum (w : ι → KC) : (∑ i, w i).abs ≤ ∑ i, (w i).abs := by
  exact ((.sum fun i _ => .rep (w i) : Reads (∑ i, w i) (∑ i, rep (w i)))).norm.le
    (.sum fun i _ => (Reads.rep (w i)).norm) (.of_forall (norm_sum_le ..))

section
variable [IntegrationTheory] [GenericTheory]

theorem row_le (hs : Small H) (ha : CartInt a) (hb : CartInt b)
    (hz : BoxData z a b) (i : ι) {m : KV 2} (hm : CartInt m) {C : K} (hC : 0 ≤ C)
    (h : ∀ j n, n ∈ (gridBoxZ a b).set → Price 0 (m - n) → (z j n).abs ≤ C) :
    (row H z (gridBoxZ a b) i m).abs ≤ C / 4 := by
  have ht : 0 ≤ K.real (tiny ι) := by
    simpa only [map_zero] using K.real_strictMono.monotone (tiny_pos ι).le
  have each (j) :
      (∫ᶻ n, H i j (m, n) * z j n ∂gridBoxZ a b).abs ≤
      K.real (tiny ι) * K.real budget * C := by
    have hl : LiftsOn (fun n => H i j (m, n) * z j n) (gridBoxZ a b).set := by
      zread [hs.lifts i j, hz.lifts j]
      · exact fun _ hn => ⟨hm, hn.1⟩
      · exact fun _ hn => hn.1
    have hl' : LiftsOn (fun n => (H i j (m, n) * z j n).abs) (gridBoxZ a b).set := by
      zread [hl]
    have hg : LiftsOn (fun n => K.real (tiny ι) * tail (m - n) * C) (gridBoxZ a b).set := by
      unfold tail
      zread
      intros; positivity
    refine (norm_integralZ_le_integralZ_norm hl.integrableZ).trans
      ((integralZ_mono hl'.integrableZ hg.integrableZ ?_).trans ?_)
    · intro n hn
      have hp := mul_nonneg ht (tail_pos (m - n)).le
      by_cases he : H i j (m, n) = 0
      · rw [he, zero_mul, KC.abs_zero]; exact mul_nonneg hp hC
      rw [KC.abs_mul]
      exact mul_le_mul (hs.bound i j hm hn.1)
        (h j n hn (hs.localizes i j hm hn.1 he)) (KC.abs_nonneg _) hp
    · rw [integralZ_mul_const, integralZ_const_mul]
      gcongr
      exact integral_tail_le ha hb hm
  refine (abs_sum _).trans ((Finset.sum_le_sum fun j _ => each j).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ hC
  simpa only [one_div] using tiny_budget (ι := ι)

theorem box_max [Nonempty ι] {g : ι → KV 2 → K} (hne : (gridBoxZ a b).set.Nonempty)
    (hg : ∀ i, LiftsOn (g i) (gridBoxZ a b).set) :
    ∃ i m, m ∈ (gridBoxZ a b).set ∧
      ∀ j n, n ∈ (gridBoxZ a b).set → g j n ≤ g i m := by
  choose m hm hmax using fun i =>
    (gridBoxZ a b).compact_set.exists_isMaxOn hne (hg i)
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun i => g i (m i)) Finset.univ_nonempty
  exact ⟨i, m i, hm i, fun j _ hn =>
    (hmax j hn).trans (hi j (Finset.mem_univ _))⟩

theorem stability (hs : Small H) (ha : CartInt a) (hb : CartInt b)
    (hz : BoxData z a b) (he : BoxSol H z f a b) (j : ι) {n}
    (hn : n ∈ (gridBoxZ a b).set) :
    ∃ i m, m ∈ (gridBoxZ a b).set ∧ (z j n).abs ≤ 2 * (f i m).abs := by
  have : Nonempty ι := ⟨j⟩
  have hl (i) : LiftsOn (fun m => (z i m).abs) (gridBoxZ a b).set := by
    zread [hz.lifts i]
    exact fun _ hm => hm.1
  obtain ⟨i, m, hm, hmax⟩ := box_max ⟨n, hn⟩ hl
  refine ⟨i, m, hm, (hmax j n hn).trans ?_⟩
  have hr := row_le hs ha hb hz i hm.1 (KC.abs_nonneg _) (fun _ _ h _ => hmax _ _ h)
  have ht := KC.abs_add_le (f i m) (-row H z (gridBoxZ a b) i m)
  conv_lhs at ht => rw [← he i m hm, add_neg_cancel_right]
  rw [KC.abs_neg] at ht
  linarith [(z i m).abs_nonneg]

end

theorem integralZ_cmul {α : Type} (μ : MeasureZ α) (c : KC) (g : α → KC) :
    (∫ᶻ x, c * g x ∂μ) = c * integralZ μ g :=
  (map_integralZ μ g (LinearMap.mulLeft K c)).symm

theorem row_cmul (H : Kernel ι) (z : Data ι) (c : KC) (μ i m) :
    row H (fun j n => c * z j n) μ i m = c * row H z μ i m := by
  simp only [row, mul_left_comm _ c, integralZ_cmul, Finset.mul_sum]

theorem box_solve [IntegrationTheory] [GenericTheory]
    (hs : Small H) (ha : CartInt a) (hb : CartInt b)
    (hf : ∀ i, LiftsOn (f i) gridZ.set) :
    ∃ z, BoxData z a b ∧ BoxSol H z f a b := by
  obtain ⟨c, z, h1, hz, he⟩ := box_kernel ha hb hs.lifts hf
  have hc : c ≠ 0 := by
    rintro rfl
    rcases h1 with h|⟨j, n, hn, h⟩
    · rw [KC.abs_zero] at h; exact zero_ne_one h
    obtain ⟨_, _, _, hle⟩ := stability hs ha hb hz he j hn
    rw [h, zero_mul, KC.abs_zero, mul_zero] at hle
    exact not_le_of_gt zero_lt_one hle
  refine ⟨fun i m => c⁻¹ * z i m, ⟨?_, ?_⟩, ?_⟩
  · intro i; zread [hz.lifts i]
  · intro i m hm h
    exact hz.supp i hm (right_ne_zero_of_mul h)
  · intro i m hm
    rw [row_cmul, ← mul_add, he i m hm, inv_mul_cancel_left₀ hc]

/-! ## Bandwidth -/

theorem weight_shift {x y : K} (hx : ¬ Price 0 x) (h : Price 0 (x - y)) (N : ℕ) :
    |x| ^ N ≤ 2 * |y| ^ N := by
  have hx0 : x ≠ 0 := by zprice [hx]
  have hr : High 0 (1 - y / x) := by
    rw [one_sub_div hx0]
    zprice [h, hx]
  generalize he : y / x = r at hr
  have hp : High 0 (1 - r ^ N) := by
    induction N with
    | zero => rw [pow_zero, sub_self]; exact .zero
    | succ N ih =>
      rw [pow_succ, show 1 - r ^ N * r = (1 - r) + (1 - r ^ N) * r by ring]
      apply hr.add
      simpa only [add_zero] using ih.mul_price (show Price 0 r by zprice [hr])
  have hb : (1 / 2 : K) ≤ r ^ N := by
    have := hp.abs_lt (show Low 0 (1 / 2 : K) by zprice [])
    rw [abs_of_pos (by norm_num : (0:K) < 1 / 2)] at this
    linarith [le_abs_self (1 - r ^ N)]
  replace hb := hb.trans (le_abs_self _)
  rw [← he, abs_pow, abs_div, div_pow, le_div_iff₀ (by positivity)] at hb
  linarith

theorem price_via_weights {x y : K} {p k : ℝ} (hy : y ≠ 0)
    (h : ∀ N : ℕ, Price (N * p + k) (|x| ^ N * y)) : Price p x := by
  by_contra hx
  obtain ⟨r, hr⟩ := exists_exact (show |x| ≠ 0 by zprice [hx])
  have hpr : r < p := by zprice [hx, hr]
  obtain ⟨s, hs⟩ := exists_exact hy
  obtain ⟨N, hN⟩ := exists_nat_gt ((s - k) / (p - r))
  rw [div_lt_iff₀ (sub_pos.mpr hpr)] at hN
  have := (h N).le ((hr.pow N).mul hs).low
  linarith

structure Band (T k : ℝ) (f : Data ι) : Prop where
  lifts i : LiftsOn (f i) gridZ.set
  price i {m} : CartInt m → Price k (f i m)
  supp i {m} : CartInt m → f i m ≠ 0 → Price (-T) m

section
variable [IntegrationTheory] [GenericTheory] {T k : ℝ}

theorem band_box (hs : Small H) (ha : CartInt a) (hb : CartInt b)
    (hz : BoxData z a b) (he : BoxSol H z f a b)
    (hT : 0 ≤ T) (hf : Band T k f) : Band T k z := by
  have hp (j) {n} (hn : CartInt n) : Price k (z j n) := by
    by_cases h : z j n = 0
    · rw [h]; exact .zero
    obtain ⟨i, m, hm, hle⟩ := stability hs ha hb hz he j (hz.supp j hn h)
    rw [← price_norm_iff]
    exact Price.of_le (by zprice [hf.price i hm.1]) (KC.abs_nonneg _) hle
  refine ⟨hz.lifts, hp, ?_⟩
  intro j n hn hne l
  have : Nonempty ι := ⟨j⟩
  have hmem := hz.supp j hn hne
  apply price_via_weights (k := k) (mt KC.abs_eq_zero.mp hne)
  intro N
  have hl (i) : LiftsOn (fun m => |m l|^N * (z i m).abs) (gridBoxZ a b).set := by
    zread [hz.lifts i]
    exact fun _ hm => hm.1
  obtain ⟨i, m, hm, hmax⟩ := box_max ⟨n, hmem⟩ hl
  refine Price.of_le ?_ (mul_nonneg (by positivity) (KC.abs_nonneg _)) (hmax j n hmem)
  by_cases hw : Price (-T) (m l)
  · exact (hw.abs.pow N).mul (hp i hm.1).norm
  have hf0 : f i m = 0 := by
    by_contra h
    exact hw ((hf.supp i hm.1 h).apply l)
  have h0 : ¬Price 0 (m l) := by zprice [hw, hT]
  have hpos : 0 < |m l| ^ N := pow_pos (abs_pos.mpr (by zprice [h0])) _
  have hr : (row H z (gridBoxZ a b) i m).abs ≤ (2 * (z i m).abs) / 4 := by
    refine row_le hs ha hb hz i hm.1 (mul_nonneg (by norm_num) (KC.abs_nonneg _)) ?_
    intro s t ht hc
    have hshift := weight_shift (y := t l) h0 (hc.apply l) N
    apply le_of_mul_le_mul_left _ hpos
    refine (mul_le_mul_of_nonneg_right hshift (KC.abs_nonneg _)).trans ?_
    rw [mul_assoc, mul_left_comm _ 2]
    exact mul_le_mul_of_nonneg_left (hmax s t ht) (by norm_num)
  have eq := he i m hm
  rw [hf0] at eq
  have : (z i m).abs = 0 := by
    rw [eq_neg_of_add_eq_zero_left eq, KC.abs_neg] at hr ⊢
    linarith [(row H z (gridBoxZ a b) i m).abs_nonneg]
  rw [this, mul_zero]
  exact .zero

end

theorem big_box (p : ℝ) :
    ∃ a b : KV 2, CartInt a ∧ CartInt b ∧
      ∀ m, CartInt m → Price p m → m ∈ (gridBoxZ a b).set := by
  let b : KV 2 := fun _ => (mon (p - 1)).floor + 1
  have hb : CartInt b := cartInt_pi.mpr (fun _ => cartInt_k.mpr ((IntK.floor _).add .one))
  refine ⟨-b, b, hb.neg, hb, fun m hm hp => ?_⟩
  have h (j) : |m j| ≤ b j :=
    (High.abs_lt_mon (p := p - 1) (by zprice [hp.apply j])).le.trans
      (K.lt_floor_add_one _).le
  rw [mem_gridBoxZ_set, Cart.le_pi, Cart.le_pi]
  exact ⟨hm, fun j _ => (abs_le.mp (h j)).1, fun j _ => (abs_le.mp (h j)).2⟩

/-- A small matrix perturbation of identity is surjective preserving
both bandwidth and price on liftable sequences. -/
theorem solve [IntegrationTheory] [GenericTheory] {T k : ℝ}
    (hs : Small H) (hT : 0 ≤ T) (hf : Band T k f) :
    ∃ z : Data ι, Band T k z ∧
      ∀ i m, CartInt m → z i m + row H z gridZ i m = f i m := by
  obtain ⟨a, b, ha, hb, hbig⟩ := big_box (-T)
  obtain ⟨z, hz, he⟩ := box_solve hs ha hb hf.lifts
  have hband := band_box hs ha hb hz he hT hf
  refine ⟨z, hband, fun i m hm => ?_⟩
  by_cases hp : Price (-T) m
  · rw [← he i m (hbig m hm hp)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => gridZ_eq_gridBoxZ ?_ ?_
    · zread [hs.lifts i j, hz.lifts j]
      exact fun _ hn => ⟨hm, hn⟩
    · exact fun n hn h => hz.supp j hn (right_ne_zero_of_mul h)
  have hz0 : z i m = 0 := by_contra fun h => hp (hband.supp i hm h)
  have hf0 : f i m = 0 := by_contra fun h => hp (hf.supp i hm h)
  rw [hz0, hf0, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  intro n hn
  by_contra h
  have hp' := hs.localizes i j hm hn (left_ne_zero_of_mul h)
  have hp'' := hband.supp j hn (right_ne_zero_of_mul h)
  zprice [hp, hp', hp'', hT]

end Grid

end

/-!
# Fourier estimate for the angular error bracket

In the parametrix, residuals per mode have the form of a wave times a
periodic envelope. Here we estimate the contribution to the envelope
from a single angle of a packet (before multiplying by the packet mass
density). Its Fourier coefficients have price-zero frequencies by
regularity, and decay like a fourth power by applying an elliptic
multiplier. For the latter estimate, because we want smallness even
by a standard constant, we use reads and standard compactness.
-/

open ZoomCalc
open scoped Matrix
open Set Ultra
open scoped ContDiff

section
variable [Zoom]

theorem pairZ_dot (x y : KV 2) : pairZ x y = x ⬝ᵥ y := by
  simp only [pairZ_pi, pairZ_k, dotProduct]

theorem wave_dot (x y : KV 2) : waveZ x y = KC.wave (x ⬝ᵥ y) :=
  congrArg KC.wave (pairZ_dot x y)

theorem coeff_le [GenericTheory] [IntegrationTheory]
    {f : KV 2 → KC} (hf : Lifts f) {C : K} (h : ∀ x ∈ unitZ.set, (f x).abs ≤ C) (k) :
    (fourierCoeffZ f k).abs ≤ C := by
  have hl : Lifts (fun x => waveZ (-k) x * f x) := by
    simp only [wave_dot, dotProduct]
    zread [hf]
  have hl' : Lifts (fun x => (f x).abs) := by zread [hf]
  rw [fourierCoeffZ_apply]
  apply (norm_integralZ_le_integralZ_norm (hl.integrableZ _)).trans
  simp only [KC.abs_mul, abs_waveZ, one_mul]
  exact (integralZ_mono (hl'.integrableZ _) (LiftsOn.const C).integrableZ h).trans_eq
    (unitZ_const C)

/-- Convenient envelope estimate. -/
structure Decay (c : K) (f : KV 2 → KC) : Prop where
  localizes {k} : CartInt k → fourierCoeffZ f k ≠ 0 → Price 0 k
  bound {k} : CartInt k → (fourierCoeffZ f k).abs ≤ c * Grid.tail k

end

namespace Bracket

/-! ## Elliptic multiplier -/

section
variable [Zoom] {f : KV 2 → KC}

structure Nice (f : KV 2 → KC) : Prop where
  reg : Reg 0 0 univ f
  per : PeriodicZ f

def d (f : KV 2 → KC) (i : Fin 2) (x : KV 2) :=
  difZ f x (Pi.single i 1)

def L (f : KV 2 → KC) (x : KV 2) :=
  f x - (d (d f 0) 0 x + d (d f 1) 1 x)

variable [ArcTheory]

theorem Nice.der (hf : Nice f) (i : Fin 2) : Nice (d f i) where
  reg := (hf.reg.dif stable_univ (by
    intro j; rw [Pi.single_apply]; split; exact .one; exact .zero)).mono (by rw [sub_zero])
  per x z hz := difZ_congr_line (Filter.Eventually.of_forall fun t => by
    rw [add_right_comm, hf.per _ _ hz])

theorem Nice.lap (hf : Nice f) : Nice (L f) where
  reg := hf.reg.sub (((hf.der 0).der 0).reg.add ((hf.der 1).der 1).reg)
  per x z hz := by
    unfold L
    rw [hf.per _ _ hz, ((hf.der 0).der 0).per _ _ hz, ((hf.der 1).der 1).per _ _ hz]

variable [FourierTheory] {k : KV 2}

theorem Nice.coeff_d (hf : Nice f) (hk : CartInt k) (i : Fin 2) :
    fourierCoeffZ (d f i) k =
      KC.I * KC.ofK (2 * K.pi * k i) * fourierCoeffZ f k := by
  have h (x) : HasDifZ f x (Pi.single i 1) (d f i x) :=
    (hf.reg.atZ trivial).hasDifZ _
  rw [fourierCoeffZ_of_hasDifZ hf.reg.lifts hf.per (hf.der i).reg.lifts h hk,
    pairZ_dot, dotProduct_single, mul_one, smul_eq_mul]

theorem Nice.coeff_L (hf : Nice f) (hk : CartInt k) :
    fourierCoeffZ (L f) k =
      KC.ofK (1 + ∑ i, (2 * K.pi * k i) ^ 2) * fourierCoeffZ f k := by
  have h (i) :
      fourierCoeffZ (d (d f i) i) k =
        -(KC.ofK (2 * K.pi * k i) ^ 2) * fourierCoeffZ f k := by
    rw [(hf.der i).coeff_d hk, hf.coeff_d hk, ← mul_assoc, ← pow_two, mul_pow,
      KC.I_sq, neg_one_mul]
  unfold L
  rw [fourierCoeffZ_sub, fourierCoeffZ_add, h, h, Fin.sum_univ_two]
  simp only [KC.ofK_add, KC.ofK_one, KC.ofK_pow]
  ring

theorem Nice.decay [GenericTheory] [IntegrationTheory]
    (hf : Nice f) {c} (h : ∀ x ∈ unitZ.set, (L (L f) x).abs ≤ c) : Decay c f where
  localizes hk hne := by
    simpa only [neg_zero] using
      (hol_iff_fourierCoeffZ hf.reg.lifts hf.per).mp (fun _ => hf.reg.hol trivial) _ hk hne
  bound {k} hk := by
    have b := coeff_le hf.lap.lap.reg.lifts h k
    rw [hf.lap.coeff_L hk, hf.coeff_L hk, ← mul_assoc, ← pow_two, ← KC.ofK_pow,
      KC.abs_mul, KC.abs_ofK, abs_of_nonneg (sq_nonneg _)] at b
    rw [Grid.tail, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact b

end

/-! ## Parameters and standard compactness -/

abbrev ErrR := ℝ × V 2 × V 2
abbrev LocR := V 2 × V 2
abbrev ParamR := ErrR × LocR

abbrev Err [Zoom] := K × KV 2 × KV 2
abbrev Loc [Zoom] := KV 2 × KV 2
abbrev Param [Zoom] := Err × Loc

def derR (G : ParamR × V 2 → ℂ) (i : Fin 2) (z : ParamR × V 2) :=
  fderiv ℝ G z (0, Pi.single i 1)

def lapR (G : ParamR × V 2 → ℂ) (z : ParamR × V 2) :=
  G z - (derR (derR G 0) 0 z + derR (derR G 1) 1 z)

structure Good (G : ParamR × V 2 → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ G
  zero l x : G ((0, l), x) = 0

variable {G : ParamR × V 2 → ℂ}

theorem Good.der (hg : Good G) (i : Fin 2) : Good (derR G i) where
  smooth := (hg.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  zero l x := by
    have h := ((hg.smooth.differentiable (by simp)) ((0, l), x)).hasFDerivAt
    have h' := h.comp x ((hasFDerivAt_const ((0, l) : ParamR) x).prodMk (hasFDerivAt_id x))
    rw [show G ∘ Prod.mk (0, l) = fun _ => 0 from funext (hg.zero l)] at h'
    exact DFunLike.congr_fun (h'.unique (hasFDerivAt_const _ _)) (Pi.single i 1)

theorem Good.lap (hg : Good G) : Good (lapR G) where
  smooth := hg.smooth.sub (((hg.der 0).der 0).smooth.add ((hg.der 1).der 1).smooth)
  zero l x := by
    rw [lapR, hg.zero, ((hg.der 0).der 0).zero, ((hg.der 1).der 1).zero, add_zero, sub_zero]

theorem Good.small (hg : Good G) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ (e : ErrR) (l : LocR) (x : V 2), ‖e‖ ≤ δ → ‖l‖ ≤ 1 → ‖x‖ ≤ 1 →
      ‖G ((e, l), x)‖ < c := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall 0 1).uniformContinuousOn_of_continuous
      hg.smooth.continuous.continuousOn) c hc
  refine ⟨min 1 (δ / 2), by positivity, fun e l x he hl hx => ?_⟩
  obtain ⟨he₁, he₂⟩ := le_min_iff.mp he
  have hb (e' : ErrR) (he' : ‖e'‖ ≤ 1) : ((e', l), x) ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    exact max_le (max_le he' hl) hx
  rw [← dist_zero_right, ← hg.zero l x]
  refine h _ (hb e he₁) _ (hb _ (by simp)) ?_
  rw [Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_self, dist_self]
  exact max_lt (max_lt (by linarith) hδ) hδ

section
variable [Zoom]

/-- A parameter family modeled near all limited points. -/
def Model (F : Param → KV 2 → KC) (g : ParamR × V 2 → ℂ) :=
  ModelsOn (Function.uncurry F) g (shadowsIn (Param × KV 2) univ)

variable {F : Param → KV 2 → KC}

theorem Model.shadow (h : Model F G) (hg : Good G)
    {p : Param} {x : KV 2} {p' : ParamR} {x' : V 2}
    (hp : Shadows p p') (hx : Shadows x x') : Shadows (F p x) (G (p', x')) :=
  (h (a := (p, x)) ⟨_, trivial, hp.pair hx⟩ (.rep _)).shadows
    ((hg.smooth.continuous.tendsto _).comp (hp.pair hx).rep_tendsto)

variable [TransferTheory]

theorem Model.der (h : Model F G) (hg : Good G) (i : Fin 2) :
    Model (fun p => d (F p) i) (derR G i) := by
  rintro ⟨p, x⟩ hz X hX
  have e : d (F p) i x =
      difZ (Function.uncurry F) (p, x) (0, Pi.single i 1) := by
    refine difZ_congr_line (Filter.Eventually.of_forall ?_)
    simp [Function.uncurry]
  rw [Function.uncurry_apply_pair, e]
  have hv : Reads ((0 : Param), (Pi.single i 1 : KV 2)) ((0:ParamR), (Pi.single i 1 : V 2)) := by
    refine .pair .zero (fun j => ?_)
    simp only [Pi.single_apply]; split; exact .one; exact .zero
  exact ModelsOn.reads_difZ h (rateZ_standard (fun _ _ => hg.smooth.contDiffAt)).tame
    ⟨0, shadowsIn_disc hz⟩ hX hv

theorem Model.lap (h : Model F G) (hg : Good G) :
    Model (fun p => L (F p)) (lapR G) := by
  intro z hz X hX
  exact (h hz hX).sub ((((h.der hg 0).der (hg.der 0) 0) hz hX).add
    (((h.der hg 1).der (hg.der 1) 1) hz hX))

end

/-! ## The bracket -/

/-- Standard amplitude on normalized frequencies, and observation coefficient
on position and direction. -/
abbrev Amp := V 2 → ℝ
abbrev Obs := V 2 × V 2 → ℝ

def raw (a : Amp) (b : Obs) (z : ParamR × V 2) : ℂ :=
  let s := z.1.1.1
  let ν := z.1.1.2.1
  let u := z.1.1.2.2
  let p := z.1.2.1
  let w := z.1.2.2
  let y := tileR z.2
  a p * (Complex.exp ((↑(2 * Real.pi * (ν ⬝ᵥ y) : ℝ) : ℂ) * Complex.I)
    * b (s • y, w + u) - b (0, w))

variable {a : Amp} {b : Obs}

theorem good_raw (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    Good (raw a b) where
  smooth := by
    have ht : ContDiff ℝ ∞ (fun z : ParamR × V 2 => tileR z.2) :=
      tileR_smooth.comp contDiff_snd
    have dot : ContDiff ℝ ∞ (fun z : ParamR × V 2 => z.1.1.2.1 ⬝ᵥ tileR z.2) := by
      unfold dotProduct
      refine ContDiff.sum fun i _ => ?_
      exact ((contDiff_apply _ _ i).comp contDiff_fst.fst.snd.fst).mul
        ((contDiff_apply _ _ i).comp ht)
    unfold raw
    have cast {g : ParamR × V 2 → ℝ} (hg : ContDiff ℝ ∞ g) :
        ContDiff ℝ ∞ (fun z => (g z : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    refine (cast (ha.comp contDiff_fst.snd.fst)).mul (ContDiff.sub (ContDiff.mul ?_ ?_) ?_)
    · exact ((cast (contDiff_const.mul dot)).mul contDiff_const).cexp
    · exact cast (hb.comp ((contDiff_fst.fst.fst.smul ht).prodMk
        (contDiff_fst.snd.snd.add contDiff_fst.fst.snd.snd)))
    · exact cast (hb.comp (contDiff_const.prodMk contDiff_fst.snd.snd))
  zero l x := by simp [raw]

section
variable [Zoom]

abbrev amp (a : Amp) := shadowZ (KV 2) K a
abbrev obs (b : Obs) := shadowZ (KV 2 × KV 2) K b

def term (a : Amp) (b : Obs) (s : K) (ν v p w x : KV 2) : KC :=
  KC.ofK (amp a p) * (waveZ ν (tile x) * KC.ofK (obs b (s • tile x, v)) -
    KC.ofK (obs b (0, w)))

def full (a : Amp) (b : Obs) (z : Param) :=
  term a b z.1.1 z.1.2.1 (z.2.2 + z.1.2.2) z.2.1 z.2.2

variable [TransferTheory]

theorem model_full (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    Model (full a b) (raw a b) := by
  rintro ⟨⟨⟨s, ν, u⟩, p, w⟩, x⟩ ⟨_, _, hz⟩ X hX
  have hs : Limited s := hz.fst.fst.fst.limited
  have hu : Limited u := hz.fst.fst.snd.snd.limited
  have hp : Limited p := hz.fst.snd.fst.limited
  have hw : Limited w := hz.fst.snd.snd.limited
  have rt := tile_reads hX.snd
  rw [Function.uncurry_apply_pair, full, term, wave_dot]
  refine (std_reads ha hp hX.fst.snd.fst).ofK.mul
    (Reads.sub (Reads.mul (Reads.wave ?_) ?_) ?_)
  · exact Reads.sum fun i _ => (hX.fst.fst.snd.fst i).mul (rt i)
  · exact (std_reads hb (limited_prod_iff.mpr ⟨hs.smul (tile_limited _), hw.add hu⟩)
      ((hX.fst.fst.fst.smul rt).pair (hX.fst.snd.snd.add hX.fst.fst.snd.snd))).ofK
  · exact (std_reads hb (limited_prod_iff.mpr ⟨.zero, hw⟩) (.pair .zero hX.fst.snd.snd)).ofK

theorem term_periodic (a : Amp) (b : Obs) (s ν v p w) : PeriodicZ (term a b s ν v p w) := by
  intro x z hz
  unfold term
  rw [tile_periodic _ _ hz]

variable [ArcTheory] [ElemTheory]

theorem term_nice (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {s : K} {ν v p w : KV 2} (hs : Limited s) (hν : Limited ν)
    (hv : Limited v) (hp : Limited p) (hw : Limited w) :
    Nice (term a b s ν v p w) := by
  refine ⟨?_, term_periodic a b s ν v p w⟩
  have hdot : Reg 0 0 univ (fun x => ν ⬝ᵥ tile x) :=
    Reg.sum fun i _ => (Reg.const (hν.price.apply i)).mull (reg_tile.apply i)
  have ho : Reg 0 0 univ (fun x => obs b (s • tile x, v)) :=
    (reg_std hb).comp (((Reg.const hs.price).smull reg_tile).pair (Reg.const hv.price))
      le_rfl (fun _ _ => limited_prod_iff.mpr ⟨hs.smul (tile_limited _), hv⟩)
  unfold term
  simp only [wave_dot]
  have h1 := ((Reg.wave.thru hdot).cmul ho.ofK).mono (show (0:ℝ) ≤ 0 + 0 by norm_num)
  exact ((Reg.const ((reg_std ha).price hp)).ofK.cmul
    (h1.sub (Reg.const ((reg_std hb).price
      (limited_prod_iff.mpr ⟨.zero, hw⟩))).ofK)).mono (by norm_num)

end

section
variable [Zoom]

theorem sv_bound {δ : ℝ} (hδ : 0 ≤ δ) {x : KV 2}
    (hx : ∀ i, |x i| ≤ K.real δ) :
    ∃ y : V 2, Shadows x y ∧ ‖y‖ ≤ δ := by
  have hl : Limited x := limited_pi_iff.mpr fun i => .of_bound (hx i)
  obtain ⟨y, hy⟩ := hl
  exact ⟨y, hy, (pi_norm_le_iff_of_nonneg hδ).mpr
    (fun i => (hy.apply i).abs.le (.real _) (hx i))⟩

theorem sv_one {x : KV 2} (hx : ∀ i, |x i| ≤ 1) :
    ∃ y : V 2, Shadows x y ∧ ‖y‖ ≤ 1 :=
  sv_bound zero_le_one (by rwa [map_one])

end

theorem small [ArcTheory] [ElemTheory] [TransferTheory] [GenericTheory]
    [IntegrationTheory] [FourierTheory]
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ [Zoom] (s : K) (ν v p w : KV 2),
      |s| ≤ K.real δ → (∀ i, |ν i| ≤ K.real δ) → (∀ i, |v i - w i| ≤ K.real δ) →
      (∀ i, |p i| ≤ 1) → (∀ i, |w i| ≤ 1) →
      Decay (K.real c) (term a b s ν v p w) := by
  have hg := good_raw ha hb
  obtain ⟨δ, hδ, h⟩ := hg.lap.lap.small hc
  refine ⟨δ, hδ, ?_⟩
  intro _ s ν v p w hs hν hu hp hw
  obtain ⟨s', rs⟩ := Limited.of_bound hs
  obtain ⟨ν', rν, hν'⟩ := sv_bound hδ.le hν
  obtain ⟨u', ru, hu'⟩ := sv_bound (x := v - w) hδ.le hu
  obtain ⟨p', rp, hp'⟩ := sv_one hp
  obtain ⟨w', rw', hw'⟩ := sv_one hw
  have hv : Limited v :=
    (sub_add_cancel v w) ▸ ru.limited.add rw'.limited
  refine (term_nice ha hb rs.limited rν.limited hv rp.limited rw'.limited).decay ?_
  intro x hx
  rw [mem_unitZ_set_pi] at hx
  obtain ⟨x', rx, hx'⟩ := sv_one (x := x) fun i => by
    have hi := hx i
    rw [unitZ_set_k] at hi
    exact (abs_of_nonneg hi.1).trans_le hi.2
  have he : ‖(s', ν', u')‖ ≤ δ := by
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (rs.abs.le (.real _) hs) (max_le hν' hu')
  have hl : ‖(p', w')‖ ≤ 1 := by rw [Prod.norm_def]; exact max_le hp' hw'
  have rz := (((model_full ha hb).lap hg).lap hg.lap).shadow hg.lap.lap
    ((rs.pair (rν.pair ru)).pair (rp.pair rw')) rx
  have hh := (rz.norm.lt (.real _) (h _ _ _ he hl hx')).le
  simpa only [full, add_sub_cancel] using hh

end Bracket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Two
