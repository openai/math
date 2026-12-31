module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Resolve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.RespondCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Grade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Surf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Stitch

/-!
# Response framework

Inversion machinery, then the setup for the metric step.

# Returning all high signals

Here is the basic inversion scheme for the exterior profile equations,
used for both metric and optics.

* There's a list of nonlinear systems `F s` on profiles, one per
  high (non-low) signal s. We seek one field v, solving each such
  system after projecting its output onto s. We also require v to have
  zero low projection (its soft value is prescribed).
* Linearized systems `L s` have solvers supplied by
  `Profile.ResolveTheory`. Each commutes with all signal projections,
  so we can build the inverse for the list.
* With a nonlinear secant bound and small high residual at zero, we get
  the desired solution (`solve`). There's an optional region of
  prescribed zero.
* `erase` gives an a priori method of uniqueness (also useful for kernel
  results, or for uniqueness assumptions slightly weaker than in the
  existence proof).

Also, changing variables in an individual solver by pointwise linear
conjugations. We include dropping extra components (e.g., solving a
complexified system and projecting on its real part).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

-- Standing calculus instances for the parameter and field spaces
-- of the inversion lemmas; we don't minimize these on sublemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped RealArith

section
namespace Focus

open ZoomCalc Profile
open scoped FastAdd

variable [Zoom] [Profile.Theory] [GenericTheory] [IntegrationTheory]
variable {I I₀ X X₀ Y Y₀ : Type} [Reps I I₀]
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]

local notation "Family" => I → Ang → X → Y
local notation "Op" => (X → Y) → X → Y

variable (P : Pad I) (M : Mesh X) (a : I → Profile.Prism X)
  (N : Set X)

/-- A solution key for one signal; operator additionally local on aperture. -/
structure LocalKey (s : Signal) (op : Op) (cost : ℝ) : Prop
    extends BulkKeyAt cost P M a s N op where
  congr {f g} : Set.EqOn f g M.s → Set.EqOn (op f) (op g) M.s
  mute {f} : Set.EqOn f 0 (M.s ∩ N) → Set.EqOn (op f) 0 (M.s ∩ N)

structure Bank (L : Signal → Op) (cost : ℝ) : Prop where
  sound : Sound P M a
  nonneg : 0 ≤ cost
  key (s) : s ≠ .low → LocalKey P M a N s (L s) cost

def Quiet (v : Family) : Prop :=
  ∀ i ∈ P.s, ∀ θ, ∀ x ∈ M.s, x ∈ N → v i θ x = 0

structure Fits (p : ℝ) (v : Family) : Prop where
  stitch : Stitch P M a p v
  hush : Quiet P M N v

def Pays (p : ℝ) (v : Family) : Prop :=
  ∀ i ∈ P.s, ∀ θ, ∀ x ∈ M.s, Price p (v i θ x)

variable {P M a N} {v w : I → Ang → X → Y} {s : Signal}
    {L : Signal → (X → Y) → X → Y} {p q cost : ℝ}

namespace Pays

theorem mono (h : Pays P M p v) (e : q ≤ p) : Pays P M q v :=
  fun _ t _ _ u => (h _ t _ _ u).mono e

theorem zero : Pays P M p (0 : Family) :=
  fun _ _ _ _ _ => .zero

end Pays

namespace Fits

theorem pays (h : Fits P M a N p v) : Pays P M p v :=
  h.stitch.price

theorem mono (h : Fits P M a N p v) (e : q ≤ p) :
    Fits P M a N q v :=
  ⟨h.stitch.mono e,h.hush⟩

theorem reprice (h : Fits P M a N p v) (e : Pays P M q v) :
    Fits P M a N q v :=
  ⟨h.stitch.reprice e,h.hush⟩

theorem zero : Fits P M a N p (0 : Family) :=
  ⟨.zero,fun _ _ _ _ _ _ => rfl⟩

theorem sub (h : Fits P M a N p v) (k : Fits P M a N p w) :
    Fits P M a N p (v-w) :=
  ⟨h.stitch.sub k.stitch, fun _ t _ _ u z =>
    sub_eq_zero.mpr ((h.hush _ t _ _ u z).trans (k.hush _ t _ _ u z).symm)⟩

theorem add (h : Fits P M a N p v) (k : Fits P M a N p w) :
    Fits P M a N p (v+w) :=
  ⟨h.stitch.add k.stitch, fun _ t _ _ u z =>
    (congrArg₂ (·+·) (h.hush _ t _ _ u z) (k.hush _ t _ _ u z)).trans (zero_add _)⟩

theorem sum {J : Type*} (u : Finset J) {f : J → Family}
    (h : ∀ j ∈ u, Fits P M a N p (f j)) :
    Fits P M a N p (∑ j ∈ u, f j) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert j u hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih (fun i t => h i (Finset.mem_insert_of_mem t)))

end Fits

def space (P : Pad I) (M : Mesh X) (a : I → Profile.Prism X) (N : Set X) :
    Grade (Family) where
  fits := Fits P M a N
  zero := .zero
  sub := Fits.sub
  mono := Fits.mono

theorem complete : (space (Y := Y) P M a N).Complete := by
  let S : Set (I × Ang × X) := {t | t.1 ∈ P.s ∧ t.2.2 ∈ M.s}
  refine Grade.complete_fields S (fun f t => f t.1 t.2.1 t.2.2)
    (fun _ _ _ => rfl) (fun f => ⟨fun i θ x => f (i,θ,x), rfl⟩)
    (fun _ _ h _ t => Fits.pays h _ t.1 _ _ t.2) ?_
  intro p v h
  constructor
  · apply Stitch.limit
    intro q
    obtain ⟨w,k,e⟩ := h q
    exact ⟨w,Fits.stitch k,fun i t θ x u => e (i,θ,x) ⟨t,u⟩⟩
  · intro i t θ x u z
    symm
    apply eq_of_price
    intro q
    obtain ⟨w,k,e⟩ := h q
    rw [← Fits.hush k i t θ x u z]
    exact e (i,θ,x) ⟨t,u⟩

/-! ## Row projection -/

variable (P M a N)

structure Row (s : Signal) (p : ℝ) (v : Family) : Prop extends Fits P M a N p v where
  pureOn : ∀ i ∈ P.s, PureOn s (v i) M.s

def rows : Grade (Signal → Family) where
  fits p f := ∀ s, Row P M a N s p (f s)
  zero _ := ⟨.zero, fun _ _ => .zero⟩
  sub h k s := ⟨(h s).toFits.sub (k s).toFits, fun _ t => ((h s).pureOn _ t).sub ((k s).pureOn _ t)⟩
  mono h e s := ⟨(h s).toFits.mono e,(h s).pureOn⟩

variable {P M a N}

def pi (s : Signal) : (Family) →ₗ[K] Family where
  toFun v i := sectionOf s (v i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c v := funext fun i => map_smul (sectionOf s) c (v i)

theorem pi_apply (s : Signal) (v : Family) (i θ x) :
    pi s v i θ x = slice s (fun ρ => v i ρ x) θ :=
  rfl

namespace Fits

theorem pi (h : Fits P M a N p v) (s : Signal) (sa : Sound P M a) :
    Row P M a N s p (Focus.pi s v) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact h.stitch.sectionOf sa s
  · intro i t θ x u z
    rw [pi_apply, show (fun ρ => v i ρ x) = 0 from funext fun ρ => h.hush i t ρ x u z, map_zero]
    rfl
  · exact fun i t => h.stitch.pure_sectionOf sa t s

end Fits

theorem Row.along (h : Row P M a N s p v) (i) (hi : i ∈ P.s) :
    Along M s N (v i) :=
  ⟨h.pureOn i hi,h.hush i hi⟩

theorem Row.all (h : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ M.s, v i θ x = 0) :
    Row P M a N s p v :=
  ⟨⟨Stitch.zero.congr (fun _ t _ _ u => (h _ t _ _ u).symm),
     fun _ t _ _ u _ => h _ t _ _ u⟩,
    fun _ t => PureOn.zero.congr (fun _ _ u => (h _ t _ _ u).symm)⟩

theorem sum_pi (v : Family) (i θ x) :
    ∑ s : Signal, pi s v i θ x = v i θ x :=
  sum_sectionOf_apply (v i) θ x

theorem pi_sum {f : Signal → Family} (sa : Sound P M a)
    (h : ∀ s, Row P M a N s p (f s)) (s) (i) (hi : i ∈ P.s) (θ x) (hx : x ∈ M.s) :
    pi s (∑ t, f t) i θ x = f s i θ x := by
  have e (t) : pi s (f t) i θ x = if s = t then f t i θ x else 0 :=
    ((h t).pureOn i hi).section hx ((h t).stitch.torus sa hi hx) s θ
  simp only [map_sum, Finset.sum_apply,e]
  simp

/-! ## Key along the projected row -/

def lift (op : Op) (v : Family) : Family :=
  fun i θ => op (v i θ)

namespace LocalKey

variable {op : (X → Y) → X → Y}

theorem id (hc : 0 ≤ cost) :
    LocalKey P M a N s (fun v : X → Y => v) cost where
  solve h k := ⟨_,h.mono (sub_le_self _ hc),k,fun _ _ _ _ _ => rfl⟩
  bound _ _ _ _ _ _ h := fun _ _ t => (h _ _ t).mono (sub_le_self _ hc)
  stitch h := h.mono (sub_le_self _ hc)
  comm _ _ _ _ _ _ _ _ := rfl
  congr := fun h => h
  mute := fun h => h

theorem fits (h : LocalKey P M a N s op cost)
    (g : Fits P M a N p v) : Fits P M a N (p-cost) (lift op v) :=
  ⟨h.stitch g.stitch,
    fun i t θ _ u z => h.mute (f := v i θ)
      (fun _ a => g.hush i t θ _ a.1 a.2) ⟨u,z⟩⟩
theorem commute (h : LocalKey P M a N s op cost)
    (g : Fits P M a N p v) (i) (t : i ∈ P.s) (θ x) (u : x ∈ M.s) :
    lift op (pi s v) i θ x = pi s (lift op v) i θ x :=
  h.comm t (g.stitch.at_param t) s θ x u

theorem est (h : LocalKey P M a N s op cost)
    (sa : Sound P M a) (g : Fits P M a N p v)
    (e : Pays P M q (pi s (lift op v))) :
    Pays P M (q-cost) (pi s v) := by
  intro i t
  have r := g.pi s sa
  refine h.bound t (r.stitch.at_param t) (r.along i t) (fun θ x u => ?_)
  change Price q (lift _ _ i θ x)
  rw [h.commute g i t θ x u]
  exact e i t θ x u

theorem batch (h : LocalKey P M a N s op cost)
    (r : Row P M a N s p v) :
    ∃ x, Row P M a N s (p-cost) x ∧
      ∀ i ∈ P.s, ∀ θ, ∀ z ∈ M.s, op (x i θ) z = v i θ z :=
  let ⟨x,g,k,e⟩ := h.solve r.stitch r.along
  ⟨x,⟨⟨g,fun i t => (k i t).silent⟩,fun i t => (k i t).pure⟩,e⟩

end LocalKey
/-- Extend by the identity operator at low. -/
def pad (L : Signal → Op) (s : Signal) : Op :=
  if s = .low then id else L s

def lin (L : Signal → Op) (v : Family) (s : Signal) : Family :=
  pi s (lift (pad L s) v)

namespace Bank

theorem all (h : Bank P M a N L cost) (s) :
    LocalKey P M a N s (pad L s) cost := by
  rw [pad]
  split
  · exact .id h.nonneg
  · exact h.key s ‹_›

theorem bound (h : Bank P M a N L cost)
    (g : Fits P M a N p v)
    (e : ∀ s, Pays P M q (lin L v s)) :
    Pays P M (q-cost) v := by
  intro i t θ x u
  rw [← sum_pi v]
  exact .sum fun s _ => (h.all s).est h.sound g (e s) i t θ x u

theorem grips (h : Bank P M a N L cost) :
    Grips (space P M a N) (rows P M a N) (lin L) cost where
  bound := ⟨cost, fun _ _ g s => ((h.all s).fits g).pi s h.sound⟩
  est g e := Fits.reprice g (h.bound g (fun s => (e s).pays))
  onto {p w} r := by
    choose f g k using fun s => (h.all s).batch (r s)
    let v := ∑ s, f s
    have a : Fits P M a N (p-cost) v := .sum _ (fun s _ => (g s).toFits)
    refine ⟨v,a,fun _ s => Row.all ?_⟩
    intro i t θ x u
    apply sub_eq_zero.mpr
    rw [lin, ← (h.all s).commute a i t θ x u, ← k s i t θ x u]
    exact (h.all s).congr (pi_sum h.sound g s i t θ) u

/-- A priori uniqueness mechanism: at every price for v, can upgrade
the prices of the projected linear outputs. -/
theorem erase (h : Bank P M a N L cost) (g : Fits P M a N p v)
    (mean : ∀ i ∈ P.s, ∀ x ∈ M.s, average (v i) x = 0)
    {gain} (gap : cost < gain)
    (step : ∀ q, p ≤ q → Fits P M a N q v →
      ∀ s : Signal, s ≠ .low → Pays P M (q+gain) (pi s (lift (L s) v))) :
    ∀ i ∈ P.s, ∀ θ, ∀ x ∈ M.s, v i θ x = 0 := by
  let level (n : ℕ) := p + n • (gain-cost)
  have inc n : Pays P M (level n) v := by
    induction n with
    | zero => simpa only [level, zero_smul, add_zero] using g.pays
    | succ n ih =>
      rw [show level (n+1) = level n + gain - cost by
        simp only [level, succ_nsmul, add_sub_assoc, add_assoc]]
      refine h.bound g (fun s => ?_)
      rw [lin,pad]
      split
      · subst s
        intro i t θ x u
        change Price _ (sectionOf .low (v i) θ x)
        rw [sectionOf_low (g.stitch.torus h.sound t u), mean i t x u]
        exact .zero
      · exact step _ (le_add_of_nonneg_right (nsmul_nonneg (sub_nonneg.mpr gap.le) _))
          (g.reprice ih) s ‹_›
  intro i t θ x u
  apply eq_of_price
  intro q
  rw [sub_zero]
  obtain ⟨n,z⟩ := Archimedean.arch (q-p) (sub_pos.mpr gap)
  exact (inc n i t θ x u).mono (sub_le_iff_le_add'.mp z)

end Bank

/-! ## Nonlinear inversion -/

def nonlinear (F : Signal → (Family) → Family) (v : Family)
    (s : Signal) : Family :=
  if s = .low then pi s v else pi s (F s v)

/-- On the price-p ball, the systems indexed by the high signals
have slope L (up to price gain). -/
structure Taut (P : Pad I) (M : Mesh X) (a : I → Profile.Prism X) (N : Set X)
    (F : Signal → (Family) → Family) (L : Signal → Op) (p gain : ℝ) : Prop where
  regular (s : Signal) : s ≠ .low →
    ∀ {v}, Fits P M a N p v → ∃ q, Fits P M a N q (F s v)
  step (s : Signal) : s ≠ .low →
    ∀ {v w q}, p ≤ q → Fits P M a N p v → Fits P M a N q w →
      Pays P M (q+gain) (F s (v+w) - F s v - lift (L s) w)

variable {F : Signal → (I → Ang → X → Y) → (I → Ang → X → Y)}
  {gain : ℝ}

theorem Fits.sub' (g : Fits P M a N p v) (k : Fits P M a N q w) :
    Fits P M a N (min p q) (v-w) :=
  (g.mono (min_le_left ..)).sub (k.mono (min_le_right ..))

theorem Bank.slope (h : Bank P M a N L cost)
    (t : Taut P M a N F L p gain) :
    Slope (space P M a N) (rows P M a N) (nonlinear F) (lin L) p gain := by
  intro q e v w g k s
  simp only [Pi.sub_apply,lin,nonlinear,pad]
  split
  · change Row _ _ _ _ _ _ (pi s (v+w) - pi s v - pi s w)
    rw [map_add,add_sub_cancel_left,sub_self]
    exact Row.all (fun _ _ _ _ _ => rfl)
  · rename_i hs
    obtain ⟨_,r⟩ := t.regular s hs (Fits.add g (Fits.mono k e))
    obtain ⟨_,b⟩ := t.regular s hs g
    rw [← map_sub, ← map_sub]
    exact (((r.sub' b).sub' ((h.key s hs).fits k)).reprice
      (t.step s hs e g k)).pi s h.sound

/-- Soft in all the high systems (for the whole family).
We'll only need this for the systems evaluated at zero correction. -/
def Flat (P : Pad I) (M : Mesh X) (f : Signal → Family) : Prop :=
  ∀ s : Signal, s ≠ .low → ∀ i ∈ P.s, ∀ θ, ∀ x ∈ M.s, f s i θ x = f s i 0 x

theorem Bank.solve (h : Bank P M a N L cost)
    (t : Taut P M a N F L p gain) (gap : cost < gain)
    (e : ∀ s : Signal, s ≠ .low → Pays P M (p+cost) (pi s (F s 0))) :
    ∃ v, Fits P M a N p v ∧
      (Flat P M (fun s => F s 0) → v = 0) ∧
      (∀ i ∈ P.s, ∀ x ∈ M.s, average (v i) x = 0) ∧
      ∀ s : Signal, s ≠ .low → ∀ i ∈ P.s, ∀ θ, ∀ x ∈ M.s,
        sectionOf s (F s v i) θ x = 0 := by
  by_cases b : Flat P M (fun s => F s 0)
  · refine ⟨0,.zero,fun _ => rfl,fun _ _ _ _ => ?_,fun s hs i hi θ x hx => ?_⟩
    · rw [Pi.zero_apply, map_zero]
      rfl
    · have g : (fun ρ => F s 0 i ρ x) = (fun _ => F s 0 i 0 x) :=
        funext fun ρ => b s hs i hi ρ x hx
      rw [sectionOf_apply, g, slice_const, ite_eq_right hs]
      rfl
  obtain ⟨v,g,k⟩ := (h.slope t).solve h.grips gap complete (by
    intro s
    rw [nonlinear]
    split
    · exact Fits.zero.pi _ h.sound
    · rename_i hs
      obtain ⟨_,r⟩ := t.regular s hs .zero
      have m := r.pi s h.sound
      exact ⟨m.reprice (e s hs),m.pureOn⟩)
  have z s i (hi : i ∈ P.s) θ x (hx : x ∈ M.s) : nonlinear F v s i θ x = 0 := by
    apply eq_of_price
    intro q
    rw [sub_zero]
    exact (k q s).pays i hi θ x hx
  refine ⟨v,g,fun c => (b c).elim,fun i hi x hx => ?_,fun s hs i hi θ x hx => ?_⟩
  · rw [← sectionOf_low ((Fits.stitch g).torus h.sound hi hx) 0]
    have w := z .low i hi 0 x hx
    rw [nonlinear,ite_eq_left rfl] at w
    exact w
  · have w := z s i hi θ x hx
    rw [nonlinear,ite_eq_right hs] at w
    exact w

/-! ## Conjugating a key -/

variable {Z Z₀ : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]

def Transfer (M : Mesh X) (p : ℝ) (U : X → Y →ₗ[K] Z) : Prop :=
  ∀ y, Price 0 y → Fringe M.pad p (fun x => U x y)

theorem Transfer.stitch {U : X → Y →ₗ[K] Z}
    (h : Transfer M q U) (g : Stitch P M a p v) :
    Stitch P M a (p+q) (fun i θ x => U x (v i θ x)) := by
  let := Fintype.ofFinite (Cart.Index Y)
  have s : Stitch P M a (p+q)
      (fun i θ x => ∑ j, Cart.coord (v i θ x) j • U x (Cart.unit j)) :=
    .sum fun j _ => (g.coord.apply j).smul
      (.soft (f := fun _ x => U x _) (h _ (Cart.price_unit j)).right)
  exact s.congr (by intros; simp only [← map_smul, ← map_sum, Cart.sum_coord])

theorem Transfer.price {U : X → Y →ₗ[K] Z}
    (h : Transfer M q U) {x} (hx : x ∈ M.s) {y} (hy : Price p y) :
    Price (p+q) (U x y) := by
  let := Fintype.ofFinite (Cart.Index Y)
  rw [← Cart.sum_coord y,map_sum]
  refine .sum fun i _ => ?_
  rw [map_smul]
  exact (Cart.price_iff.mp hy i).smul ((h _ (Cart.price_unit i)).price hx)

structure Retracts (M : Mesh X) (op : Op) (base : (X → Z) → X → Z)
    (A : X → Y →ₗ[K] Z) (A' : X → Z →ₗ[K] Y)
    (B : X → Y →ₗ[K] Z) (B' : X → Z →ₗ[K] Y) (ε : ℝ) : Prop where
  i : Transfer M (-ε) A
  i' : Transfer M (-ε) A'
  j : Transfer M (-ε) B
  j' : Transfer M (-ε) B'
  ii : ∀ x ∈ M.s, Function.LeftInverse (A' x) (A x)
  jj : ∀ x ∈ M.s, Function.LeftInverse (B' x) (B x)
  up {f x} : x ∈ M.s → HolAt f x →
    base (fun y => A y (f y)) x = B x (op f x)
  down {f x} : x ∈ M.s → HolAt f x →
    op (fun y => A' y (f y)) x = B' x (base f x)

theorem along_map (A : X → Y →ₗ[K] Z) {v}
    (h : Along M s N v) :
    Along M s N (fun θ x => A x (v θ x)) :=
  ⟨h.pure.map A, fun _ _ t z => by rw [h.silent _ _ t z, map_zero]⟩

theorem Retracts.key {op : Op} {base : (X → Z) → X → Z}
    {A A' B B' ε target}
    (h : Retracts M op base A A' B B' ε)
    (sa : Sound P M a) (k : BulkKeyAt cost P M a s N base)
    (ct : cost + 2*ε ≤ target) :
    BulkKeyAt target P M a s N op where
  solve g d := by
    obtain ⟨z,r,b,c⟩ := k.solve (h.j.stitch g)
      (fun i t => along_map B (d i t))
    refine ⟨_, (h.i'.stitch r).mono (by rarith [ct]), fun i t => along_map A' (b i t), ?_⟩
    intro i t θ x u
    rw [h.down u (r.holAt sa t θ u), c i t θ x u, h.jj x u]
  stitch g :=
    ((h.j'.stitch (k.stitch (h.i.stitch g))).mono (by rarith [ct])).congr
      (fun _ t θ x u => by rw [h.up u (g.holAt sa t θ u), h.jj x u])
  bound := by
    intro i t q v g d p c θ x u
    have r := sa.at_param t
    have w := k.bound t (h.i.stitch g) (along_map A d)
      (p := p + -ε) (fun η y b => by
        rw [h.up b (g.holAt r (i := 0) trivial η b)]
        exact h.j.price b (c η y b)) θ x u
    rw [← h.ii x u (v θ x)]
    exact (h.i'.price u w).mono (by rarith [ct])
  comm := by
    intro i t p v g s θ x u
    have r := sa.at_param t
    have k0 := k.comm t (h.i.stitch g) s θ x u
    apply (h.jj x u).injective
    rw [← h.up u ((g.sectionOf r s).holAt r (i := 0) trivial θ u)]
    have e : (fun y => A y (sectionOf s v θ y)) =
        sectionOf s (fun ρ y => A y (v ρ y)) θ :=
      funext fun _ => map_slice _ s _ θ
    rw [e,k0, map_sectionOf, sectionOf_apply, sectionOf_apply]
    simp only [h.up u (g.holAt r (i := 0) trivial _ u)]

/-! ## Probing a nonlinear operator

A convenience for verifying the slope condition and for its derivative
version in kernel arguments. We test a plane at amplified radii and
use arc estimates. Include liftability so the pointwise estimates can
also be used on projections.
-/

variable [ArcTheory]

/-- Angle-family decay; no profile assertion. -/
structure Decay (p : ℝ) (f : Ang → Y) : Prop where
  price (θ) : Price p (f θ)
  lift : Lifts f

namespace Decay

variable {f : Ang → Y}

theorem mono (h : Decay p f) (e : q ≤ p) : Decay q f :=
  ⟨fun θ => (h.price θ).mono e,h.lift⟩

theorem slice (h : Decay p f) (s θ) :
    Price p (Profile.slice s f θ) :=
  price_slice h.lift h.price _ _

theorem congr (h : Decay p f) {g} (e : ∀ θ, f θ = g θ) : Decay p g :=
  funext e ▸ h

theorem slice_eq (h : Decay p f) {x : Y} {s θ} (e : x = Profile.slice s f θ) :
    Price p x :=
  e.symm ▸ h.slice s θ

end Decay

abbrev cell := Mesh.disc 0 (disc 0 (0 : K × K))

def ax (r : ℝ) (t : K × K) := mon (-r) * t.1
def byway (p : ℝ) (t : K × K) := mon (-p) * t.2

def Panel (q p c : ℝ) (f : Ang → K → K → Y) : Prop :=
  Fringe (cell.pad.prod (Mesh.disc ΛG Set.univ).pad) c
    (fun t => f t.2 (ax q t.1) (byway p t.1))

namespace Panel

theorem cozy : cell.Cozy :=
  Mesh.cozy_disc fun _ => disc_subset

theorem var : Fringe cell.pad 0 id :=
  .mesh .id (fun _ h => by
    have k := (mem_disc.mp h).price
    rwa [sub_zero] at k) (fun _ _ => .id)

theorem horiz (q : ℝ) : Fringe cell.pad (-q) (ax q) := by
  have h := (Fringe.const (.mon (-q))).mul var.fst
  rwa [add_zero] at h

theorem vert (p : ℝ) : Fringe cell.pad (-p) (byway p) := by
  have h := (Fringe.const (.mon (-p))).mul var.snd
  rwa [add_zero] at h

theorem assemble {f : Ang → K → K → Y} {c}
    {g : K × K → Ang → X → Y} {a : Profile.Prism X}
    {x : X} (hx : x ∈ M.s) (sa : a.Good M)
    (h : Stitch cell.pad M (fun _ => a) c g)
    (e : ∀ t θ, g t θ x = f θ (ax q t) (byway p t)) :
    Panel q p c f :=
  ((h.physical (sa.reindex (.const (b := 0) trivial))).comp
    (.pair .left (.pair .right (.const hx)))).congr (fun _ _ => e _ _)

def slope (f : Ang → K → K → Y) (θ : Ang) (x y : K) :=
  difZ (f θ x) y 1

variable {f : Ang → K → K → Y} {c : ℝ}

theorem slope_eq (f : Ang → K → K → Y) (θ t) :
    slope f θ (ax q t) (byway p t) =
      difZ (fun z => f θ (ax q z) (byway p z)) t (0,mon p) := by
  refine difZ_congr_line (.of_forall fun u => ?_)
  simp only [ax, byway, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_zero, mul_one, add_zero, mul_add,
    mul_left_comm (mon (-p)) u, ← mon_add, neg_add_cancel, mon_zero]

theorem slope_panel (h : Panel q p c f) :
    Panel q p (c+p) (slope f) := by
  have j := Fringe.diff_left_var h cozy (.const (.pair .zero (.mon p)))
  change Fringe _ (c+p-0) _ at j
  rw [sub_zero] at j
  exact j.congr fun _ _ => (slope_eq ..).symm

theorem hol (h : Panel q p c f) (θ) :
    Hol (fun t => f θ (ax q t) (byway p t)) cell.s :=
  (Fringe.fixRight h (y := θ) trivial).hol cozy (x := 0) mem_disc_self

theorem eval (h : Panel q p c f) {t} (ht : t ∈ cell.s) :
    Decay c (fun θ => f θ (ax q t) (byway p t)) :=
  let j := Fringe.fixLeft h ht
  ⟨fun _ => j.price trivial, j.lift⟩

theorem move (h : Panel q p c f) (hq : 0 < q) :
    Decay (c+q) (fun θ => f θ 1 0 - f θ 0 0) := by
  let t : K × K := (mon q,0)
  have dp : Price q (t-0) := by rw [sub_zero]; exact .pair (.mon q) .zero
  have ht : t ∈ cell.s := mem_disc.mpr (dp.high hq)
  have step : Decay (c+q-0) (fun θ => f θ (ax q t) (byway p t) - f θ (ax q 0) (byway p 0)) :=
    ⟨fun θ => (h.hol θ).price_sub_disc (fun _ u => (h.eval u).price θ) ht mem_disc_self dp,
      (h.eval ht).lift.sub (h.eval mem_disc_self).lift⟩
  simpa only [sub_zero,ax,byway,t,mul_zero, Prod.fst_zero, Prod.snd_zero,
    ← mon_add, neg_add_cancel, mon_zero] using step

theorem slope_move (h : Panel q p c f) (hq : 0 < q) :
    Decay (c+p+q) (fun θ => slope f θ 1 0 - slope f θ 0 0) :=
  h.slope_panel.move hq

theorem secant (h : Panel q p c f) (hq : 0 < q) (hp : q ≤ p) :
    Decay (c+p+q) (fun θ => f θ 1 1 - f θ 1 0 - slope f θ 0 0) := by
  let t : K × K := (mon q,0)
  let u : K × K := t + (0,mon p)
  have dt : Price q (t-0) := by rw [sub_zero]; exact .pair (.mon q) .zero
  have du : Price p (u-t) := by rw [add_sub_cancel_left]; exact .pair .zero (.mon p)
  have ht : t ∈ cell.s := mem_disc.mpr (dt.high hq)
  have hu : u ∈ cell.s := disc_subset ht (mem_disc.mpr (du.high (hq.trans_le hp)))
  have step : Decay (c+p-0+q-0) (fun θ =>
      f θ (ax q u) (byway p u) - f θ (ax q t) (byway p t) -
        slope f θ (ax q 0) (byway p 0)) := by
    refine ⟨fun θ => ?_, ((h.eval hu).lift.sub (h.eval ht).lift).sub
      (h.slope_panel.eval mem_disc_self).lift⟩
    have k := (h.hol θ).price_secant_disc (fun _ v => (h.eval v).price θ) ht hu hp dt du
    rw [show u-t = _ from add_sub_cancel_left t _, ← slope_eq] at k
    exact k
  simpa only [ax, byway, t, u, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    add_zero, zero_add, sub_zero, mul_zero, ← mon_add, neg_add_cancel, mon_zero] using step

end Panel

theorem Pays.project {p' : ℝ} (h : Pays P M p v)
    (g : Stitch P M a p' v) (sa : Sound P M a) (s) :
    Pays P M p (pi s v) :=
  ((g.reprice h).sectionOf sa s).price

end Focus
end

/-! ## Organizing the fixed day and dictionary hypotheses -/

section

open ZoomCalc Profile Bell Set
open scoped FastAdd

variable [Zoom] {d : Day} {c : Concert} {l : Label K}

structure Pass (d : Day) (c : Concert) : Prop where
  sound : d.Sound
  big : 10^200 ≤ d.k
  ok : c.Ok

variable {I I₀ : Type} [Reps I I₀]

structure Batch (d : Day) (c : Concert) (P : Pad I) (l : I → Label K) : Prop extends Pass d c where
  visible : d.Visible c P l

abbrev Seat (d : Day) (c : Concert) (l : Label K) := Batch d c soloPad (fun _ => l)

namespace Pass

variable (D : Pass d c)
include D

theorem ret : d.ret ∈ Icc d.ret 1 := ⟨le_rfl,D.sound.ground.mem.2⟩

theorem rt : d.ret ∈ Icc (-1) 1 :=
  ⟨(by norm_num : (-1:K) ≤ 0).trans D.sound.ground.mem.1,D.ret.2⟩

theorem huge : 10^100 ≤ d.tickCost := by
  have z : (10:ℝ)^200 ≤ d.k := by exact_mod_cast D.big
  unfold Day.tickCost
  exact (le_div_iff₀ (by norm_num)).mpr ((by norm_num : (10:ℝ)^100 * 1000000000000 ≤ 10^200).trans z)

theorem k_least : d.tickCost ≤ d.k := by
  have e := D.huge
  unfold Day.tickCost at *
  rarith [e]

variable [Bell.Theory]

theorem catalog : d.Catalog := Bell.Theory.catalog D.sound

theorem plump : d.Plump := Bell.Theory.plump D.sound

end Pass

variable {P : Pad I} {L : I → Label K}

theorem Seat.valid (D : Seat d c l) : d.Valid c l :=
  D.visible.valid 0 trivial

theorem Seat.family (D : Seat d c l) : Batch d c P (fun _ => l) :=
  ⟨D.toPass,D.valid.visible⟩

namespace Batch

variable (D : Batch d c P L)
include D

theorem at_i {i} (hi : i ∈ P.s) : Seat d c (L i) :=
  ⟨D.toPass,(D.visible.valid i hi).visible⟩

variable [Bell.Theory]

theorem fest : d.Festival c P L :=
  Bell.Theory.festival D.sound D.visible

theorem yard : Sound P (yardM c) (fun i => d.stagePrism c (L i)) := D.fest.yard

theorem ice : Sound P (iceM d c) (fun i => d.stagePrism c (L i)) := D.fest.ice D.ret

theorem reel : Sound P (reelM d c) (fun i => d.optPrism c (L i)) := D.fest.reel D.ret

theorem sea : Sound P (Mesh.wall c.rate (d.booth.Sea d.ret)) (fun i => d.stagePrism c (L i)) :=
  D.fest.sea D.ret

end Batch
/-! ## Margin arithmetic

We will use a fixed, generous fee `probeFee` to absorb derivative
costs and nonlinear constants of the operators. With inputs priced
`p`, `q`, a panel probed at the reduced prices captures first-order
estimates and second-order gain up to small multiples of the fee.
The day has tick budget much larger even than this.
-/

scoped notation "probeFee" => (10^60 : ℝ)

namespace Focus

variable [Profile.Theory] {X X₀ Y Y₀ : Type}
  [Reps X X₀] [Reps Y Y₀]
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]

def east (q : ℝ) := ax (q-probeFee)
def north (p : ℝ) := byway (p-probeFee)
abbrev Probe (q p : ℝ) (f : Ang → K → K → Y) : Prop :=
  Panel (q-probeFee) (p-probeFee) (-probeFee) f

variable {q p : ℝ} {M : Mesh X} {a : Profile.Prism X}
variable [GenericTheory] [IntegrationTheory] [ArcTheory]

theorem pan {f : Ang → X → Y} (h : Pat M a q f) :
    Stitch cell.pad M (fun _ => a) probeFee (fun t θ => east q t • f θ) :=
  ((Stitch.soft (f := fun t _ => east q t)
    ((Panel.horiz _).comp .left)).smul h.family).mono (by rarith)

theorem pan' {f : Ang → X → Y} (h : Pat M a q f) :
    Stitch cell.pad M (fun _ => a) probeFee (fun t θ => north q t • f θ) :=
  ((Stitch.soft (f := fun t _ => north q t)
    ((Panel.vert _).comp .left)).smul h.family).mono (by rarith)

theorem pan_fringe {f : X → Y} (h : Fringe M.pad q f) :
    Fringe (cell.pad.prod M.pad) probeFee (fun z => east q z.1 • f z.2) :=
  (((Panel.horiz _).comp .left).smul h.right).mono (by rarith)

variable {f : Ang → K → K → Y}

theorem probe_move (h : Probe q p f) (hq : probeFee < q) :
    Decay (q-2*probeFee) (fun θ => f θ 1 0 - f θ 0 0) :=
  (h.move (by rarith [hq])).mono (by rarith)

theorem probe_deriv (h : Probe (d.tickCost/2) p f) (D : Pass d c) :
    Decay (p+d.tickCost/4) (fun θ => Panel.slope f θ 1 0 - Panel.slope f θ 0 0) :=
  (h.slope_move (by rarith [D.huge])).mono (by rarith [D.huge])

theorem probe_secant (h : Probe (d.tickCost/2) p f) (D : Pass d c) (hp : d.tickCost/2 ≤ p) :
    Decay (p+d.tickCost/4) (fun θ => f θ 1 1 - f θ 1 0 - Panel.slope f θ 0 0) :=
  (h.secant (by rarith [D.huge]) (by rarith [hp])).mono (by rarith [D.huge])

end Focus
/-! ## Working apertures -/

abbrev iceZone (d : Day) := d.booth.Ice d.ret
abbrev seaZone (d : Day) := d.booth.Sea d.ret
abbrev reelZone (d : Day) := d.booth.Reel d.ret
abbrev seaM (d : Day) (c : Concert) := Mesh.wall c.rate (seaZone d)

theorem sea_le : seaM d c ≤ iceM d c :=
  Mesh.cord_set sea_subset_ice

theorem wall_yard {x} (h : z x = 0) : x ∈ Yard :=
  mem_yard (by rw [h, abs_zero]; exact mul_nonneg (by norm_num) (mon_pos _).le)

theorem yard_hall : Yard ⊆ Day.hall :=
  fun _ h => ((price_z_yard h).high (by unfold wallFee; rarith)).abs_lt_mon.le

theorem near_aperture {X : Type} [Prices X] [Sub X] {M : Mesh X} (h : M.Cozy) {x} (hx : x ∈ M.s) :
    M.s ∈ nhdsZ x :=
  Filter.mem_of_superset (h.nhds hx) (h.sub hx)

namespace Pass

variable (D : Pass d c)
include D

theorem rate : c.rate ∈ Icc 0 wallFee :=
  ⟨(by rarith : (0 : ℝ) ≤ σG).trans D.ok.rate.1,
    D.ok.rate.2.trans (by unfold wallFee; rarith)⟩

theorem y_fringe : Fringe (yardM c).pad 0 d.y :=
  D.sound.stored.fringe_cord (by rarith [D.ok.rate.1])

theorem g_fringe (S) : Fringe (Mesh.wall c.rate S).pad 0 d.g :=
  D.sound.ground.stored.fringe_cord (by rarith [D.ok.rate.1])

variable [SpoolTheory]

theorem yard_belt : Belt c.rate wallFee Yard :=
  belt_yard wallFee_pos D.rate

theorem ice_belt : Belt c.rate wallFee (iceZone d) :=
  belt_ice D.sound.ground.ticks D.sound.ground.frugal D.rate D.rt

theorem sea_belt : Belt c.rate wallFee (seaZone d) :=
  belt_sea D.sound.ground.ticks D.sound.ground.frugal D.rate D.rt

variable {x : KV 4}

theorem yard_near (hx : x ∈ Yard) : Yard ∈ nhdsZ x :=
  near_aperture D.yard_belt.cozy hx

theorem ice_near (hx : x ∈ iceZone d) : iceZone d ∈ nhdsZ x :=
  near_aperture D.ice_belt.cozy hx

theorem sea_near (hx : x ∈ seaZone d) : seaZone d ∈ nhdsZ x :=
  near_aperture D.sea_belt.cozy hx
end Pass

theorem Batch.reel_near [Bell.Theory] (D : Batch d c P L)
    {z} (hz : z ∈ reelZone d) : reelZone d ∈ nhdsZ z :=
  near_aperture D.reel.cozy hz

theorem foam_near [SpoolTheory] {h} (p : Price 0 h) {x} (hx : x ∈ Foam h) :
    Foam h ∈ nhdsZ x := by
  have c := (cozy_cord (r := 0) (f := wallFee) wallFee_pos.le).cut (sat_foam p)
  exact Filter.mem_of_superset (near_aperture c ⟨trivial,hx⟩) inter_subset_right

def clip {X Y : Type} [Zero Y] (S : Set X) (f : Ang → X → Y) (θ : Ang) : X → Y :=
  S.indicator (f θ)

section
variable {X Y : Type} [Zero Y] {S : Set X} {x : X}

theorem clip_eq (h : x ∈ S) (f : Ang → X → Y) (θ) : clip S f θ x = f θ x :=
  indicator_of_mem h _

theorem clip_off (h : x ∉ S) (f : Ang → X → Y) (θ) : clip S f θ x = 0 :=
  indicator_of_notMem h _
end

end

/-!
# The metric step: outer setup

* Translations, periods and locality.
* The collar response: use the Surf solution; associated initial
  metric and price estimates.
* Set up the metric-step claims we will need (Engine). Given an
  initial metric (such as from the collar response), we want to
  prescribe this as the metric in soft projection and on a certain
  foam, but solve for the metric otherwise.
-/

set_option linter.unusedSectionVars true

open ZoomCalc Profile Bell
open scoped FastAdd

variable [Zoom]

abbrev Paints := Ang → KV 4 → Paint K
abbrev Metrics := Ang → KV 4 → Sq 4 K
abbrev Vectors := Ang → KV 4 → KV 4

/-! ## Locality, periods -/

variable {d : Day} {c : Concert} {l : Label K} {v : KV 4}

open Filter

/-- Compare germs, allowing translation. -/
def Together {A : Type} (v x : KV 4) (f g : KV 4 → A) : Prop :=
  ∀ᶠ y in nhdsZ x, f y = g (y + v)

namespace Together

variable {x : KV 4} {A : Type} {f g : KV 4 → A}

theorem val (h : Together v x f g) : f x = g (x+v) := of_eventually_nhdsZ (P := fun y => f y = g (y+v)) h

theorem near (h : Together v x f g) : ∀ᶠ y in nhdsZ x, Together v y f g :=
  eventually_eventually_nhdsZ h

theorem post (h : Together v x f g) {B : Type} (F : A → B) :
    Together v x (fun y => F (f y)) (fun y => F (g y)) :=
  Eventually.mono h (fun _ => congrArg F)

theorem dif [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    (h : Together v x f g) (u) : difZ f x u = difZ g (x+v) u := by
  apply difZ_congr_line
  filter_upwards [(limZ_line x u).tendsto.eventually h] with t ht
  rw [add_right_comm x v]
  exact ht

variable {m n : KV 4 → Sq 4 K}

theorem dm (h : Together v x m n) (i) : EE.Spot.dm m x i = EE.Spot.dm n (x+v) i :=
  Matrix.ext fun j k => (h.post (· j k)).dif _

theorem jet (h : Together v x m n) : WAction.jet m x = WAction.jet n (x+v) :=
  Prod.ext h.val (Prod.ext (funext h.dm)
    (funext fun i => funext fun j => dm (h.near.mono (fun _ t => t.dm j)) i))

theorem dz (o : Together v x omega omega) :
    WAction.dz K omega x = WAction.dz K omega (x+v) :=
  funext fun _ => (o.post (algebraMap K K)).dif _

theorem wjet (h : Together v x m n) (o : Together v x omega omega) :
    WAction.wjet omega m x = WAction.wjet omega n (x+v) := by
  have dd : WAction.ddz K omega x = WAction.ddz K omega (x+v) :=
    Matrix.ext fun i j =>
      have s : Together v x (WAction.dz K omega) (WAction.dz K omega) :=
        o.near.mono (fun _ t => t.dz)
      (s.post (· j)).dif _
  rw [WAction.wjet,WAction.wjet,o.val,o.dz,dd,h.jet]

theorem B (h : Together v x m n) (o : Together v x omega omega) :
    WAction.B omega m x = WAction.B omega n (x+v) := by
  simp only [WAction.B,WAction.T,WAction.data,h.wjet o,h.val,Pi.zero_apply]

end Together

theorem B_agree {m n : KV 4 → Sq 4 K} {x} (h : m =ᶠ[nhdsZ x] n) :
    WAction.B omega m x = WAction.B omega n x := by
  have t : Together 0 x m n := by unfold Together; simp only [add_zero]; exact h
  simpa using t.B (Eventually.of_forall (by simp))

open AxK

/-- A true period (in particular changes only time). -/
def Noon (d : Day) := Deck.Slides d.booth.trueSpace

namespace Noon

variable (s : Noon d v)
include s

theorem sp (x) : ksp (x+v) = ksp x := by
  obtain ⟨i,-,rfl⟩ := (Ticks.slides_trueSpace _).mp s
  ext j
  fin_cases j <;> simp [ksp]

theorem rad (x) : srad (x+v) = srad x := by rw [srad,srad,s.sp]

theorem wall (x) : z (x+v) = z x := by rw [z,z,s.rad]

theorem together (x) : Together v x omega omega :=
  Eventually.of_forall (fun y => by rw [omega,omega,s.rad])

theorem X (x) : Together v x Drum.X Drum.X :=
  Eventually.of_forall (fun y => by simp only [Drum.X,sdir,s.rad,s.sp])

theorem fabric (x b) :
    d.seed.drum.fabricAt (x+v) b = d.seed.drum.fabricAt x b := by
  symm
  simp only [Drum.fabricAt,Drum.coframe,(s.X x).val,(s.X x).dif,(s.together x).dif]

theorem yard (x) : x + v ∈ Yard ↔ x ∈ Yard := by simp only [Yard,YardAt,Set.mem_ofPred_eq,s.wall]

theorem foam (x h) : x+v ∈ Foam h ↔ x ∈ Foam h := by simp only [Foam,Set.mem_ofPred_eq,s.wall]

theorem ice (x) : x + v ∈ iceZone d ↔ x ∈ iceZone d := by
  simp only [iceZone,Ticks.Ice,Ticks.Lane,Set.mem_union,Set.mem_ofPred_eq,s.rad,s.yard]

theorem curtain (x) : yardCurtain (x+v) = yardCurtain x := by rw [yardCurtain,yardCurtain,s.wall]

theorem map {S : Set (KV 4)} {r} (e : ∀ x, x+v ∈ S ↔ x ∈ S) :
    (Mesh.wall r S).pad.Map (Mesh.wall r S).pad (· + v) := by
  refine ⟨.add .id (.const v), ?_⟩
  rintro f ⟨⟨h,k⟩,hf⟩
  refine ⟨⟨h.add (.const v), ?_⟩, fun _ ht => (e _).mpr (hf ht)⟩
  intro t ht
  change High r ((f t + v) - (f 0 + v)) ∧
    High 0 ((z (f t + v) - z (f 0 + v)) / (|z (f 0+v)| + _))
  rw [add_sub_add_right_eq_sub,s.wall,s.wall]
  exact k ht

theorem pat [Bell.Theory] {S : Set (KV 4)} {p} (e : ∀ x, x+v ∈ S ↔ x ∈ S)
    {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Reps Y Y₀]
    {f : Ang → KV 4 → Y}
    (D : Seat d c l) (h : Pat (Mesh.wall c.rate S) (d.stagePrism c l) p f) :
    Pat (Mesh.wall c.rate S) (d.stagePrism c l) p (fun θ x => f θ (x+v)) := by
  have k := h.pull (s.map e)
  rw [D.catalog.stage_period _ _ s] at k
  exact k

theorem g (D : Pass d c) (x) : d.g (x+v) = d.g x :=
  D.sound.cloth.stored.tile (d.booth.space_true.trans s) x

theorem y (D : Pass d c) (x) : d.y (x+v) = d.y x :=
  D.sound.stored.tile (d.booth.space_true.trans s) x

end Noon

/-! ## Collar work -/

structure Collar (d : Day) (c : Concert) (l : Label K) (W : Cmd K)
    (y : Paints) (m : Metrics) : Prop where
  law : LawY d W.μ y
  fabric : ∀ θ, ∀ x ∈ Yard, m θ x = d.seed.drum.fabric (y θ) x
  pat : Pat (yardM c) (d.stagePrism c l) 0 y
  close : CloseY d (d.tickCost/2) y

variable {W V : Cmd K} {y y' : Paints} {m m' : Metrics}

namespace Collar

variable [SurfTheory]

theorem wake (h : Collar d c l W y m) (D : Seat d c l) (w : Ordered d c l W) :
    WakeY d W.μ y :=
  SurfTheory.wake D.sound D.big D.valid h.law h.pat h.close w.μ

theorem unique (h : Collar d c l W y m) (D : Seat d c l) (k : Collar d c l W y' m')
    (θ) (x) (hx : x ∈ Yard) :
    y θ x = y' θ x ∧ m θ x = m' θ x := by
  have t := SurfTheory.unique D.sound D.big D.valid h.law h.pat h.close k.law k.pat k.close θ x hx
  exact ⟨t,by rw [h.fabric θ x hx,k.fabric θ x hx,Drum.fabric,Drum.fabric,t]⟩

variable [Bell.Theory] [SurfPool] [SpoolTheory] [Profile.Theory]

theorem move (h : Collar d c l W y m) (D : Seat d c l)
    (w : Ordered d c l W) (k : Ordered d c l V) (s : Noon d v)
    (μ : ∀ θ, ∀ x ∈ Yard, V.μ θ x = W.μ θ (x+v))
    (a : ∀ θ, ∀ x ∈ Yard, y' θ x = y θ (x+v))
    (b : ∀ θ, ∀ x ∈ Yard, m' θ x = m θ (x+v)) :
    Collar d c l V y' m' := by
  have j θ x (hx : x ∈ Yard) : Together v x (y' θ) (y θ) :=
    mem_of_superset (D.yard_near hx) (fun _ => a θ _)
  refine ⟨⟨?_,?_,?_⟩, ?_, ?_, ?_⟩
  · intro θ x hx
    rw [a θ x hx,h.law.skew θ _ ((s.yard x).mpr hx)]
  · intro θ x hx
    have t := (s.yard x).mpr hx
    rw [SurfPool.wave_shift D.sound.good s ((h.wake D w).sound θ _ t) (j θ x hx)]
    exact h.law.wave θ _ t
  · intro θ x hx
    have t := wall_yard hx
    refine SurfPool.cauchy_shift D.sound.good s hx (j _ _ t)
      (w.μ.holAt D.fest.wall (show 0 ∈ _ from trivial) θ ((s.yard x).mpr t))
      (k.μ.holAt D.fest.wall (show 0 ∈ _ from trivial) θ t)
      (Eventually.of_forall (fun _ u => μ θ _ (wall_yard u))) ?_
    exact h.law.wall θ _ ((s.wall x).trans hx)
  · intro θ x hx
    rw [b θ x hx,h.fabric θ _ ((s.yard x).mpr hx),Drum.fabric,Drum.fabric,a θ x hx,s.fabric]
  · exact (s.pat s.yard D h.pat).congr (fun _ _ θ x hx => (a θ x hx).symm)
  · intro θ x hx
    rw [a θ x hx, ← s.y D.toPass x]
    exact h.close θ _ ((s.yard x).mpr hx)

theorem congr (h : Collar d c l W y m) (D : Seat d c l)
    (w : Ordered d c l W) (k : Ordered d c l V)
    (μ : ∀ θ, Set.EqOn (W.μ θ) (V.μ θ) Yard)
    (a : ∀ θ, Set.EqOn (y θ) (y' θ) Yard)
    (b : ∀ θ, Set.EqOn (m θ) (m' θ) Yard) :
    Collar d c l V y' m' := by
  apply h.move D w k (show Noon d 0 from Deck.Slides.zero)
  · intro θ x hx
    rw [add_zero,μ θ hx]
  · intro θ x hx
    rw [add_zero,a θ hx]
  · intro θ x hx
    rw [add_zero,b θ hx]

theorem tiled (h : Collar d c l W y m) (D : Seat d c l)
    (w : Ordered d c l W) (t : W.Tiled d) (θ)
    (s : Noon d v) (x) (hx : x ∈ Yard) :
    y θ (x+v) = y θ x ∧ m θ (x+v) = m θ x := by
  have k : Collar d c l W (fun ρ t => y ρ (t+v)) (fun ρ t => m ρ (t+v)) :=
    h.move D w w s (fun ρ _ z => (t.μ ρ s z).symm) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  exact k.unique D h θ x hx

end Collar

namespace Collar

theorem soft [SurfTheory] (h : Collar d c l W y m) (D : Seat d c l)
    (w : Ordered d c l W) (k : W.Soft) (θ x) (hx : x ∈ Yard) :
    y θ x = y 0 x ∧ m θ x = m 0 x := by
  have t := (h.wake D w).soft k θ x hx
  exact ⟨t,by rw [h.fabric θ x hx,h.fabric 0 x hx,Drum.fabric,Drum.fabric,t]⟩

theorem zero [Profile.Theory] (D : Seat d c l) :
    Collar d c l 0 (fun _ => d.y) (fun _ => d.g) :=
  ⟨⟨fun _ x _ => D.sound.skew x,
    fun _ x hx => D.sound.wave x (yard_hall hx),
    fun θ x hx => by
      rw [show (0 : Cmd K).μ θ = 0 from rfl,add_zero]
      exact D.sound.cauchy x hx⟩,
   fun _ x hx => D.sound.fabric x (yard_hall hx),
   .soft D.y_fringe.right,
   fun _ _ _ => by rw [sub_self]; exact .zero⟩

end Collar

variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {L : I → Label K}

abbrev YardS (d : Day) (c : Concert) (P : Pad I) (L : I → Label K)
    {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Reps Y Y₀] :=
  Stitch (B := Y) P (yardM c) (fun i => d.stagePrism c (L i))

theorem collar [SurfTheory] (D : Batch d c P L)
    {V} (w : Order d c P L d.tickCost V) :
    ∃ y m, YardS d c P L 0 y ∧ YardS d c P L 0 m ∧
      ∀ i ∈ P.s, Collar d c (L i) (V i) (y i) (m i) ∧ CloseY d (9*d.tickCost/10) (y i) := by
  obtain ⟨y,h,e⟩ := SurfTheory.solve D.sound D.big D.visible w.μ
  have q : (0.9:ℝ)*d.tickCost = 9*d.tickCost/10 := by norm_num; ring
  rw [q] at e
  have k i (t : i ∈ P.s) : CloseY d (d.tickCost/2) (y i) :=
    (e i t).2.mono (by rarith [D.huge])
  exact ⟨_,_,h,SurfTheory.fabric D.sound D.big D.visible h k,fun i t =>
    ⟨⟨(e i t).1,fun _ _ _ => rfl,h.at_param t,k i t⟩,(e i t).2⟩⟩

/-! ## Initial metrics -/

/-- Initial metric: stencil plus soft variation. -/
def start (d : Day) (m : Metrics) (W : Cmd K) (θ : Ang) :=
  stencil d m θ + W.β

/-- Foam parameter and its standing compatibility with command. -/
def Width (a : K) := a ∈ Set.Icc (1/4 : K) 1

def Deep (d : Day) (a : K) (W : Cmd K) :=
  ∀ x ∈ iceZone d, x ∈ Foam a → W.β x = 0

theorem quarter : Width (1/4) :=
  ⟨le_rfl,by norm_num⟩

theorem depth (w : Ordered d c l W) : Deep d (1/4) W :=
  w.foam 0 trivial

variable {a : K}

namespace Width

theorem foam (h : Width a) : Foam a ⊆ Foam 2 :=
  foam_mono (h.2.trans (by norm_num))

theorem yard (h : Width a) {x} (i : x ∈ iceZone d) (f : x ∈ Foam a) : x ∈ Yard :=
  ice_foam_yard ⟨i,foam_mono (by norm_num : (2:K) ≤ 8) (h.foam f)⟩

theorem price (h : Width a) : Price 0 a :=
  Price.one.of_le (le_trans (by norm_num) h.1) h.2

end Width

theorem start_mem (h : Width a) (w : Deep d a W)
    (m : Metrics) (θ) {x} (i : x ∈ iceZone d) (f : x ∈ Foam a) :
    start d m W θ x = m θ x := by
  rw [start,Pi.add_apply,w _ i f,add_zero,stencil,yardCurtain_one (h.foam f),one_smul,add_sub_cancel]

theorem start_outside (m : Metrics) (W : Cmd K) (θ) {x} (i : x ∈ iceZone d) (k : x ∉ Yard) :
    start d m W θ x = d.g x + W.β x := by
  have z8 : 8 * wallUnit < z x := lt_of_not_ge (fun h => k (ice_mem_yard i h))
  have t : 3 * wallUnit ≤ 8 * wallUnit :=
    mul_le_mul_of_nonneg_right (by norm_num) wallUnit_pos.le
  rw [start,Pi.add_apply,stencil,yardCurtain_zero (t.trans z8.le),zero_smul,add_zero]

theorem start_congr {θ ρ} (h : Set.EqOn (m θ) (m' ρ) Yard)
    (b : Set.EqOn W.β V.β (iceZone d)) :
    Set.EqOn (start d m W θ) (start d m' V ρ) (iceZone d) := by
  intro x hx
  by_cases k : x ∈ Yard
  · simp only [start, stencil, Pi.add_apply, h k,b hx]
  rw [start_outside _ _ _ hx k,start_outside _ _ _ hx k,b hx]

theorem start_tiled (D : Pass d c)
    (t : W.Tiled d) (θ) (h : TilesOn d.booth.trueSpace Yard (m θ)) :
    TilesOn d.booth.trueSpace (iceZone d) (start d m W θ) := by
  intro v s x hx
  change Noon d v at s
  by_cases k : x ∈ Yard
  · simp only [start, stencil, Pi.add_apply,s.g D,s.curtain,h s k,t.β s hx]
  rw [start_outside _ _ _ hx k,
    start_outside _ _ _ ((s.ice x).mpr hx) (mt (s.yard x).mp k),s.g D,t.β s hx]

abbrev IceS (d : Day) (c : Concert) (P : Pad I) (L : I → Label K)
    {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Reps Y Y₀] :=
  Stitch (B := Y) P (iceM d c) (fun i => d.stagePrism c (L i))

abbrev IceP (d : Day) (c : Concert) (l : Label K)
    {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Reps Y Y₀] :=
  Pat (B := Y) (iceM d c) (d.stagePrism c l)

structure Lining (d : Day) (c : Concert) (P : Pad I) (L : I → Label K)
    (a : K) (f : I → Metrics) : Prop where
  close : IceS d c P L (9*d.tickCost/10) (fun i θ => f i θ - d.g)
  symm : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ iceZone d, (f i θ x).IsSymm
  vacuum : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ iceZone d, x ∈ Foam a → WAction.B omega (f i θ) x = 0

theorem lining [SurfTheory] [SpoolTheory] [Profile.Theory] [ArcTheory] [ElemTheory]
    (D : Batch d c P L) {U M} {Y : I → Paints}
    (h : Width a) (w : Order d c P L d.tickCost U) (e : ∀ i ∈ P.s, Deep d a (U i))
    (pat : YardS d c P L 0 M)
    (k : ∀ i ∈ P.s, Collar d c (L i) (U i) (Y i) (M i) ∧ CloseY d (9*d.tickCost/10) (Y i)) :
    Lining d c P L a (fun i => start d (M i) (U i)) := by
  constructor
  · have s : YardS d c P L (9*d.tickCost/10) (fun i θ => M i θ - d.g) := by
      refine (pat.sub (.soft (D.g_fringe _).right)).reprice (fun i hi θ x hx => ?_)
      rw [(k i hi).1.fabric θ x hx]
      exact SurfTheory.fabric_price D.sound (by rarith [D.huge]) (k i hi).2 θ x hx
    have b : IceS d c P L (9*d.tickCost/10) (fun i _ => (U i).β) :=
      .soft (w.β.mono (by rarith [D.huge]))
    refine ((s.curtain D.rate).add b).congr (fun i _ θ x _ => ?_)
    rw [Pi.sub_apply,start,Pi.sub_apply,Pi.add_apply,stencil,add_assoc,add_sub_cancel_left]
  · intro i hi θ x hx
    have g := D.sound.cloth.symm x
    have b := w.symm i hi x hx
    by_cases t : x ∈ Yard
    · rw [start,Pi.add_apply,stencil,(k i hi).1.fabric θ x t]
      exact (g.add (((d.seed.drum.fabric_symm _ _).sub g).smul _)).add b
    · rw [start_outside _ _ _ hx t]
      exact g.add b
  · intro i hi θ x hx fx
    have u := (k i hi).1.wake (D.at_i hi) (w.at_param hi)
    rw [← u.ein θ x (h.yard hx fx)]
    apply B_agree
    filter_upwards [D.ice_near hx,foam_near h.price fx] with z hz fz
    exact (start_mem h (e i hi) _ θ hz fz).trans ((k i hi).1.fabric θ z (h.yard hz fz))

/-! ## Metric-step target -/

/-- Agreement through foam with initial field and vanishing errors. -/
def Boot (d : Day) (a : K) (f g E : Metrics) (ξ : Vectors) : Prop :=
  ∀ θ, ∀ x ∈ iceZone d, x ∈ Foam a →
    g θ x = f θ x ∧ E θ x = 0 ∧ ξ θ x = 0

theorem Boot.quarter {f g E ξ} (h : Boot d a f g E ξ) (w : Width a) :
    Boot d (1/4) f g E ξ :=
  fun θ x hx fx => h θ x hx (foam_mono w.1 fx)

structure Pieced (d : Day) (c : Concert) (l : Label K)
    (f g E : Metrics) (ξ : Vectors) : Prop where
  base : NearMetric d c l (iceZone d) g
  pat : IceP d c l 0 ξ
  ein : ∀ θ, ∀ x ∈ iceZone d, E θ x = WAction.B omega (g θ) x
  mean : ∀ x ∈ iceZone d, average (g-f) x = 0
  gauge : Gauge d (iceZone d) (g-f)
  sliced : Sliced d (iceZone d) E ξ
  boot : Boot d (1/4) f g E ξ

def FlatRun (d : Day) (P : Pad I) (f : I → Metrics) : Prop :=
  ∀ i ∈ P.s, ∀ θ, Set.EqOn (f i θ) (f i 0) (iceZone d)

structure Engine : Prop where
  create {I I₀ : Type} [Reps I I₀] {P : Pad I} {d c L a f}
      (D : Batch d c P L) (h : Width a) (k : Lining d c P L a f) :
    ∃ g E ξ, IceS d c P L 0 g ∧ IceS d c P L 0 E ∧ IceS d c P L 0 ξ ∧
      IceS d c P L (4*d.tickCost/5) (fun i θ => g i θ - d.g) ∧
      ∀ i ∈ P.s, Pieced d c (L i) (f i) (g i) (E i) (ξ i) ∧
        Boot d a (f i) (g i) (E i) (ξ i) ∧
        (FlatRun d P f → ∀ θ, ∀ x ∈ iceZone d, g i θ x = f i θ x ∧ ξ i θ x = 0)
  unique {d c l f g E ξ g' E' ξ'} (D : Seat d c l) :
    Pieced d c l f g E ξ → Pieced d c l f g' E' ξ' →
    ∀ θ, ∀ x ∈ iceZone d, g θ x = g' θ x ∧ E θ x = E' θ x ∧ ξ θ x = ξ' θ x
  conservation {d c l f g E ξ} (D : Seat d c l) :
    Pieced d c l f g E ξ →
    (∀ θ, ∀ x ∈ iceZone d, (E θ x).IsSymm) ∧
    (∀ θ, ∀ x ∈ seaZone d, resDiv omega (g θ) (E θ) x = 0)
  kernel {d c l g v ξ p} (D : Seat d c l) :
    MetricKernelData d c l g v ξ p → ∀ θ, ∀ x ∈ iceZone d, v θ x = 0 ∧ ξ θ x = 0
  slice {d c l e g E ξ p q} (D : Seat d c l) :
    e ∈ Set.Icc d.ret 1 → SliceData d c l (d.booth.Sea e) g E ξ p q →
    ∀ θ, ∀ x ∈ d.booth.Sea e, Price (p-d.tickCost) (E θ x) ∧ Price (p-d.tickCost) (ξ θ x)

/-! ## Using metric conditions -/

section
variable {Y X : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    {f g : Ang → X → Y} {x y : X}

theorem avg_at (h : ∀ θ, f θ x = g θ y) :
    average f x = average g y :=
  congrArg avg (funext h)

theorem part_at (h : ∀ θ, f θ x = g θ y) (s θ) :
    sectionOf s f θ x = sectionOf s g θ y :=
  congrFun (congrArg (slice s) (funext h)) θ

end

namespace Pieced

variable {f g E f' g' E' : Metrics} {ξ ξ' : Vectors}

/-- Translate; also permits modification off the aperture. -/
theorem move [SpoolTheory] [Bell.Theory]
    (h : Pieced d c l f g E ξ) (D : Seat d c l) (s : Noon d v)
    (i : ∀ θ, ∀ x ∈ iceZone d, f' θ x = f θ (x+v))
    (j : ∀ θ, ∀ x ∈ iceZone d, g' θ x = g θ (x+v))
    (k : ∀ θ, ∀ x ∈ iceZone d, E' θ x = E θ (x+v))
    (t : ∀ θ, ∀ x ∈ iceZone d, ξ' θ x = ξ θ (x+v)) :
    Pieced d c l f' g' E' ξ' := by
  have diff θ x (hx : x ∈ iceZone d) : (g'-f') θ x = (g-f) θ (x+v) := by
    simp only [Pi.sub_apply,i θ x hx,j θ x hx]
  have next x := (s.ice x).mpr
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,⟨?_,?_⟩,?_⟩
  · exact (s.pat s.ice D h.base.pat).congr (fun _ _ θ _ hx => (j θ _ hx).symm)
  · intro θ x hx
    rw [j θ x hx]; exact h.base.symm θ _ (next x hx)
  · intro θ x hx
    rw [j θ x hx,← s.g D.toPass x]; exact h.base.near θ _ (next x hx)
  · exact (s.pat s.ice D h.pat).congr (fun _ _ θ _ hx => (t θ _ hx).symm)
  · intro θ x hx
    have a : Together v x (g' θ) (g θ) :=
      mem_of_superset (D.ice_near hx) (fun _ => j θ _)
    rw [k θ x hx,h.ein θ _ (next x hx),a.B (s.together x)]
  · exact fun x hx => (avg_at (fun θ => diff θ x hx)).trans (h.mean _ (next x hx))
  · intro u hu θ x hx
    rw [part_at (fun ρ => diff ρ x hx), ← D.catalog.stem_period u s x]
    exact h.gauge u hu θ _ (next x hx)
  · exact fun x hx => (avg_at (fun θ => t θ x hx)).trans (h.sliced.zero _ (next x hx))
  · intro u hu θ x hx
    rw [part_at (fun ρ => k ρ x hx),part_at (fun ρ => t ρ x hx),
      ← D.catalog.stem_period u s x, ← s.g D.toPass x]
    exact h.sliced.jump u hu θ _ (next x hx)
  · intro θ x hx fx
    rw [i θ x hx,j θ x hx,k θ x hx,t θ x hx]
    exact h.boot θ _ (next x hx) ((s.foam _ _).mpr fx)

variable [SpoolTheory] [Bell.Theory]

theorem congr (h : Pieced d c l f g E ξ) (D : Seat d c l)
    (i : ∀ θ, Set.EqOn (f θ) (f' θ) (iceZone d))
    (j : ∀ θ, Set.EqOn (g θ) (g' θ) (iceZone d))
    (k : ∀ θ, Set.EqOn (E θ) (E' θ) (iceZone d))
    (t : ∀ θ, Set.EqOn (ξ θ) (ξ' θ) (iceZone d)) :
    Pieced d c l f' g' E' ξ' := by
  apply h.move D (show Noon d 0 from Deck.Slides.zero) <;> intro θ x hx <;> rw [add_zero]
  · exact (i θ hx).symm
  · exact (j θ hx).symm
  · exact (k θ hx).symm
  · exact (t θ hx).symm

theorem tiled (h : Pieced d c l f g E ξ) (D : Seat d c l)
    (eng : Engine) (t : ∀ θ, TilesOn d.booth.trueSpace (iceZone d) (f θ))
    (s : Noon d v) (θ x) (hx : x ∈ iceZone d) :
    g θ (x+v) = g θ x ∧ E θ (x+v) = E θ x ∧ ξ θ (x+v) = ξ θ x :=
  have k : Pieced d c l f
      (fun ρ y => g ρ (y+v)) (fun ρ y => E ρ (y+v)) (fun ρ y => ξ ρ (y+v)) :=
    h.move D s (fun ρ _ z => (t ρ s z).symm)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  eng.unique D k h θ x hx

end Pieced

/-! ## Link with reports -/

variable {R : Report K}

theorem boot_through (h : Width a) (k : Deep d a W) :
    Boot d a (start d R.m W) R.g R.E R.ξ ↔ Through d a R := by
  constructor
  · intro b
    exact ⟨fun θ _ x y => (b θ _ x y).1.trans (start_mem h k R.m θ x y),
      fun θ _ x y => (b θ _ x y).2.1, fun θ _ x y => (b θ _ x y).2.2⟩
  · intro b
    exact fun θ _ x y => ⟨(b.g θ _ x y).trans (start_mem h k R.m θ x y).symm,
      b.E θ _ x y,b.ξ θ _ x y⟩

theorem mean_iff (m g : Metrics) (x) :
    average (g-start d m W) x = 0 ↔ average (g-stencil d m) x = W.β x := by
  rw [show start d m W = stencil d m + (fun _ => W.β) from rfl, ← sub_sub, map_sub,
    average_const,Pi.sub_apply,sub_eq_zero]

theorem gauge_iff (m g : Metrics) :
    Gauge d (iceZone d) (g-start d m W) ↔ Gauge d (iceZone d) (g-stencil d m) := by
  have e (s : Signal) (hs : s ≠ .low) :
      sectionOf s (g-start d m W) = sectionOf s (g-stencil d m) := by
    rw [show start d m W = stencil d m + (fun _ => W.β) from rfl, ← sub_sub, map_sub,
      sectionOf_const, ite_eq_right hs, sub_zero]
  exact ⟨fun h s t => e s t ▸ h s t, fun h s t => (e s t).symm ▸ h s t⟩

theorem Receipt.side (h : Receipt d c l W R) : Collar d c l W R.y R.m :=
  ⟨h.collar,h.fabric,h.hem.yard.fst,h.small.y⟩

theorem Receipt.near (h : Receipt d c l W R) : NearMetric d c l (iceZone d) R.g :=
  ⟨h.hem.ice.fst,h.symm,h.small.g⟩

theorem Receipt.middle (h : Receipt d c l W R) (w : Ordered d c l W) :
    Pieced d c l (start d R.m W) R.g R.E R.ξ :=
  ⟨h.near,h.hem.ice.snd.snd,h.ein,
   fun x hx => (mean_iff _ _ _).mpr (h.avg_g x hx),
   (gauge_iff _ _).mpr h.gauge,h.sliced,
   (boot_through quarter (depth w)).mpr h.through⟩

/-! ### Angle shifts -/

variable {u : Ang}

theorem LawY.translate {μ} (h : LawY d μ y) (k : double u = u) :
    LawY d (fun θ => μ (θ+u)) (fun θ => y (θ+u)) where
  skew _ := h.skew _
  wave _ := h.wave _
  wall θ := by simpa only [map_add,k] using h.wall (θ+u)

theorem Gauge.translate {U g} (h : Gauge d U g) (u : Ang) :
    Gauge d U (fun θ => g (θ+u)) := by
  intro s t θ x hx
  rw [sectionOf_translate]
  exact h s t (θ+u) x hx

variable [IntegrationTheory]

theorem Sliced.translate {U E ξ} (h : Sliced d U E ξ) (u : Ang)
    (k : ∀ x ∈ U, Torus (fun θ => ξ θ x)) :
    Sliced d U (fun θ => E (θ+u)) (fun θ => ξ (θ+u)) where
  zero x hx := ((k x hx).avg_translate u).trans (h.zero x hx)
  jump s t θ x hx := by
    rw [sectionOf_translate,sectionOf_translate]
    exact h.jump s t (θ+u) x hx

variable [SpoolTheory] [Profile.Theory] [ArcTheory] [ElemTheory] [Bell.Theory]

theorem Receipt.shift (h : Receipt d c l W R) (D : Seat d c l) (k : Spin c u) :
    Receipt d c l (W.shift u) (R.shift u) where
  collar := h.collar.translate k.diag
  fabric _ := h.fabric _
  symm _ := h.symm _
  ein _ := h.ein _
  avg_g x hx := by
    have s : IceP d c l 0 (R.g - stencil d R.m) :=
      h.hem.ice.fst.sub
        (.add (.soft (D.g_fringe _).right)
          ((h.hem.yard.snd.sub (.soft (D.g_fringe _).right)).curtain D.rate))
    exact ((s.torus D.ice (show 0 ∈ _ from trivial) hx).avg_translate u).trans (h.avg_g x hx)
  gauge := h.gauge.translate u
  sliced := h.sliced.translate u
    (fun _ => h.hem.ice.snd.snd.torus D.ice (show 0 ∈ _ from trivial))
  through := ⟨fun _ => h.through.g _,fun _ => h.through.E _,fun _ => h.through.ξ _⟩
  avg_a z hz :=
    ((h.hem.reel.fst.torus D.reel (show 0 ∈ _ from trivial) hz).avg_translate u).trans (h.avg_a z hz)
  opt _ := h.opt _
  soft θ z hz := (h.soft (θ+u) z hz).trans
    ((h.hem.reel.snd.torus D.reel (show 0 ∈ _ from trivial) hz).avg_translate u).symm
  small := ⟨fun _ => h.small.y _,fun _ => h.small.g _,fun _ => h.small.a _⟩
  hem :=
    ⟨h.hem.yard.translate D.yard (.const trivial) (fun _ _ => k.can),
      h.hem.ice.translate D.ice (.const trivial) (fun _ _ => k.can),
      h.hem.reel.translate D.reel (.const trivial) (fun _ _ => k.can (l := l))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond
