module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.CrossAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.CrossBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Crossing model: interface and tools

This is the handoff in the Mc four-wave test:

* the local WKB side models the singles and pairs, the contact interactions,
  and the test of each triple interaction against an adjoint beam;
* the exact slot side will plug these into the slot equations, eliminating
  unknown triple *solutions* by testing against the same adjoint beam.

The local interactions use minus Taylor coefficients of the residual at
frozen environment. All pairings are bilinear, not sesquilinear.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter MeasureTheory
open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced SmoothBranching.WJ Stabilization.Branching.WJ Stabilization.Beam Stabilization.Sweep
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "H" => Ten ℂ
local notation "U" => Ground (Ten ℝ)
local notation "X" => V 4

@[expose] public section

/-! ## The model -/

section
open SmoothBranching.Cc Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor Stabilization.Slots

abbrev Slot := Finset (Fin 4)
abbrev Board (J : Type) := Ground (Table (JetIx SymIx) J ℝ)

/-- Nonlinear mixing using jet-coordinate tables. -/
def interaction {J : Type} (τ : Board J) (p : Slot → U) (S : Slot) : Ground (J → ℝ) :=
  fun t x => mix (τ t x) (fun A => coords ((p A).j2 t x)) S 1

section
open Stabilization.Branching.Rig.Probe.Gaussian

abbrev DiffCoeff := Jet2 G →L[ℝ] G

def realJet (z : Jet2 H) : Jet2 G :=
  ((realPart z.1.1, fun i => realPart (z.1.2 i)), fun i j => realPart (z.2 i j))
def imagJet (z : Jet2 H) : Jet2 G :=
  ((imagPart z.1.1, fun i => imagPart (z.1.2 i)), fun i j => imagPart (z.2 i j))

def onComplex (d : DiffCoeff) (z : Jet2 H) : H :=
  packC (d (realJet z), d (imagJet z))

def principal (d : DiffCoeff) (ξ : X) (A : H) : H :=
  onComplex d (0, fun i j => (-(ξ i : ℂ) * (ξ j : ℂ)) • A)

end

variable {J : Type} [Fintype J] {n : ℕ}

section
variable [Zoom]

/-- A local equation's table with total differential degree ≤ 2. -/
structure MildBoard (P : Hy ℝ) (τ : Hy (Board J)) : Prop where
  mild (n : ℕ) : Mild P (fun t x => τ t x n)
  high (n : ℕ) (i : Fin n → JetIx SymIx) : 2 ≤ n → 2 < jetDegree i →
    Ev (∀ t x, τ t x n i = 0)

/-- Wave table with correct top coefficients. -/
structure WaveBoard (P : Hy ℝ) (h : Hy Cell) (τ : Hy (Board SymIx)) : Prop
    extends MildBoard P τ where
  top (n : ℕ) (i : Fin n → JetIx SymIx) : 2 ≤ n → jetDegree i = 2 →
    Ev (∀ t x, τ t x n i = topTable Reduced.form (h.u t x) n i)

structure Emitter (P : Hy ℝ) (h : Hy Cell) (z : Hy U) (d : Hy Diff2) : Prop where
  mild : Mild P d
  symbol : Ev (∀ t x ξ A, principal (d t x) ξ A =
    Bsource (h.u t x) ξ A (Stab.Laser.cVec (z t x)))

end

/-- The leading quantity, via triple interactions paired with adjoint beams. -/
def tested (P : ℝ) (τ : Board SymIx) (p : Slot → U) (q : Fin 4 → U) : ℝ :=
  -∑ i, brickPair 0 P (interaction τ p (Finset.univ.erase i)) (q i)

/-- Response to a matched adjoint beam source. The local adjoint equation
is only needed on support permitted to the triple solutions. -/
structure BackTest [Zoom] (b : Hy BackgroundE) (γ : Hy ℕ) (P : Hy ℝ)
    (h : Hy Cell) (c : Hy (Choir n)) (Δ : Hy (X → Mat 4 4)) (Z : Hy U)
    (j : Fin 4 → Fin n) (τ : Hy (Board SymIx))
    (p : Hy (Slot → U)) (d : Hy Diff2) (q : Hy (Fin 4 → U)) : Prop where
  faint (i : Fin 4) : Faint P (q i)
  hard (i : Fin 4) : Ev (∀ x ∉ c.stage.hard i (j i), (q i).uncurry =ᶠ[𝓝 x] 0)
  adjoint (i : Fin 4) (x : Hy X) : Ev (0.1275 ≤ torRadF (sp x)) →
    ‖(LC.run (LC.formal (op γ h)) (q i)).uncurry x -
      r • apply2 d (p {i}).uncurry x‖ ≺₀[poly] 1
  off (h : ¬∀ i, j i = j 3) : tested P τ p q ≺₀[poly] 1
  diag (a : Fin n) (h : ∀ i, j i = a) :
    tested P τ p q -
      c.gain r b a *
      (Complex.I * c.pitch b a * Complex.exp (Complex.I * c.Y b Δ a)).re *
      c.Z b Z (2 * T) a ≲[subp] r ^ (0.2 : ℝ)

/-- Interaction estimates, using slots only through pair order. -/
structure Contact [Zoom] (P : Hy ℝ) (j : Fin 4 → Fin n)
    (p : Hy (Slot → U)) (τ : Hy (Board J)) : Prop where
  faint (S : Slot) : 2 ≤ S.card → S.card ≤ 3 → Faint P (interaction τ p S)
  off (h : ¬∀ i, j i = j 3) : Ev (interaction τ p Finset.univ = 0)
  full {z : Hy (Ground (J → ℝ))} : Mild P z →
    r * brickPair 0 P (interaction τ p Finset.univ) z ≲[subp] r ^ (0.2 : ℝ)

/-- Local singles and pairs sufficient to calculate full fourth actors. -/
structure Model [Zoom] (b : Hy BackgroundE) (γ : Hy ℕ) (P : Hy ℝ)
    (base h : Hy Cell) (c : Hy (Choir n)) (Δ : Hy (X → Mat 4 4))
    (j : Fin 4 → Fin n) (τ : Hy (Board SymIx)) (p : Hy (Slot → U)) : Prop where
  faint (S : Slot) : Faint P (p S)
  hard (S : Slot) (i : Fin 4) (hi : i ∈ S) :
    Ev (∀ x ∉ c.stage.hard i (j i), (p S).uncurry =ᶠ[𝓝 x] 0)
  zero (S : Slot) : 2 < S.card → Ev (p S = 0)
  safe (S : Slot) : Ev (∀ t, h.shop.Safe t ((p S - one (c.waves j) S) t))
  single (i : Fin 4) :
    Tiny P (LC.run (op γ h) (p {i}) - LC.run (op γ base) (c.waves j i))
  pair (S : Slot) : S.card = 2 →
    Tiny P (LC.run (op γ h) (p S) - interaction τ p S)
  contact {I : Type} [Fintype I] {σ : Hy (Board I)} :
    MildBoard P σ → Contact P j p σ
  echo {Z z : Hy U} {d : Hy Diff2} :
    Tracks P Z z → Emitter P h z d →
    ∃ q : Hy (Fin 4 → U), BackTest b γ P h c Δ Z j τ p d q

end

/-!
## Working with the crossing model

Some algebraic facts on interaction operations. Support tools allow us to
prove that interactions for mixed labels vanish, or to localize an
interaction to the crossing ball. In the last section we use these tools to
reduce to a single crossing in the modeling task.

First, some bookkeeping tools used throughout the analysis.
-/

/-!
### Bookkeeping at two precisions

The stationary calculation can tolerate small fixed-power errors: we
propagate leading terms under polynomial operations using `Leads`. The
localization and resonance arguments also need errors smaller than
*all* powers (`Dust`).
-/

section

variable {E F G' : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G']

def Dust [Zoom] (x : Hy E) : Prop := ‖x‖ ≺[poly] 1

structure Leads [Zoom] (δ : Hy ℝ) (x y : Hy E) : Prop where
  left : ‖x‖ ≲[subp] 1
  right : ‖y‖ ≲[subp] 1
  error : ‖x - y‖ ≲[subp] δ

variable {δ δ' : Hy ℝ} {x y z : Hy E} {ι : Type*} {s : Finset ι}

section
variable {b : Budget}

theorem bound_sum {f : Hy (ι → E)}
    (h : ∀ i ∈ s, ‖f i‖ ≲[b] δ) : ‖∑ i ∈ s, f i‖ ≲[b] δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .norm_zero_bound
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).norm_add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem pi_est [Fintype ι] (f : Hy (ι → E)) :
    ‖f‖ ≲[b] ‖∑ i, ‖f i‖‖ :=
  .norm_of_le (.of_forall (by
    intro w
    have hx : 0 ≤ ∑ i, ‖f i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Real.norm_of_nonneg hx]
    exact (pi_norm_le_iff_of_nonneg hx).mpr fun i =>
      Finset.single_le_sum (f := fun i => ‖f i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))) .rfl

theorem bound_pi [Fintype ι] {f : Hy (ι → E)}
    (h : ∀ i, ‖f i‖ ≲[b] δ) : ‖f‖ ≲[b] δ :=
  (pi_est f).trans (bound_sum (f := fun i => ‖f i‖) fun i _ => by
    simp only [norm_norm]; exact h i)

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G']

theorem bound_map (L : E →L[ℝ] F) (h : ‖x‖ ≲[b] δ) : ‖L x‖ ≲[b] δ :=
  .norm_of_le (.of_forall (L.le_opNorm _)) ((.const _ : _ ≲[b] _).mul_left h)

end

variable [Zoom]

namespace Dust
open scoped SmoothBranching.Ultra.Grow

theorem small (h : Dust x) : ‖x‖ ≺[poly] 1 := h

theorem zero : Dust (E := E) 0 := by unfold Dust; simp only [norm_zero]; ugrow []

theorem of_bound {w : Hy F} (h : Dust x) (g : ‖w‖ ≲[poly] ‖x‖) : Dust w :=
  g.trans_strict h.small

theorem congr (h : Dust x) (e : Ev (x = y)) : Dust y := h.of_bound (.norm_ev_eq (e.mono Eq.symm))

theorem of_le {w : Hy F} (h : Dust x) (g : Ev (‖w‖ ≤ ‖x‖)) : Dust w :=
  h.of_bound (.norm_of_le g .rfl)

theorem norm (h : Dust x) : Dust ‖x‖ := h.of_le (.of_forall (norm_norm _).le)

theorem add (h : Dust x) (g : Dust y) : Dust (x + y) := h.small.norm_add g.small

theorem neg (h : Dust x) : Dust (-x) := h.of_le (.of_forall (norm_neg _).le)

theorem sum {f : Hy (ι → E)} (h : ∀ i ∈ s, Dust (f i)) : Dust (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pi [Fintype ι] {f : Hy (ι → E)} (h : ∀ i, Dust (f i)) : Dust f :=
  (sum (f := fun i => ‖f i‖) (s := Finset.univ) fun i _ => (h i).norm).of_bound (pi_est _)

theorem apply [Fintype ι] {f : Hy (ι → E)} (h : Dust f) (i : ι) : Dust (f i) :=
  h.of_le (.of_forall (norm_le_pi_norm _ i))

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G']

theorem map (L : E →L[ℝ] F) (h : Dust x) : Dust (L x) :=
  h.of_bound (bound_map L .rfl)

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G') {w : Hy F}
    (h : Dust x) (g : ‖w‖ ≲[poly] 1) : Dust (L x w) :=
  h.of_bound (.norm_of_le (.of_forall ((L x).le_opNorm _)) ((bound_map L .rfl).mul_right g))

theorem mul {R : Type*} [NormedRing R] {x y : Hy R}
    (h : Dust x) (g : ‖y‖ ≲[poly] 1) : Dust (x * y) :=
  h.of_bound (.norm_of_le (.of_forall (norm_mul_le _ _)) (.mul_right .rfl g))

end Dust

section
variable {R : Type*} [NormedCommRing R] {f : Hy (ι → R)}

omit [Zoom] in
theorem bound_prod {b : Budget} (h : ∀ i ∈ s, ‖f i‖ ≲[b] 1) : ‖∏ i ∈ s, f i‖ ≲[b] 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact .norm_of_le (.of_forall (norm_mul_le _ _))
      ((h i (Finset.mem_insert_self ..)).mul_left
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Dust.prod (h : ∀ i ∈ s, ‖f i‖ ≲[poly] 1)
    {i : ι} (hi : i ∈ s) (g : Dust (f i)) : Dust (∏ i ∈ s, f i) := by
  classical
  exact (g.mul (bound_prod (s := s.erase i) (f := f) fun j hj => h j (Finset.mem_of_mem_erase hj))).congr
    (.of_forall (Finset.mul_prod_erase _ _ hi))

end

namespace Leads

theorem symm (h : Leads δ x y) : Leads δ y x :=
  ⟨h.right, h.left, h.error.norm_gap_symm⟩

theorem trans (h : Leads δ x y) (g : Leads δ y z) : Leads δ x z :=
  ⟨h.left, g.right, h.error.norm_gap_trans g.error⟩

theorem mono (h : Leads δ x y) (g : δ ≲[subp] δ') : Leads δ' x y :=
  ⟨h.left, h.right, h.error.trans g⟩

theorem refl (h : ‖x‖ ≲[subp] 1) : Leads δ x x := ⟨h, h, .norm_gap_self⟩

theorem const (a : E) : Leads (E := E) δ a a := refl (.const _)

theorem of_error (e : ‖x - y‖ ≲[subp] δ) (hy : ‖y‖ ≲[subp] 1) (hd : δ ≲[subp] 1) :
    Leads δ x y := by
  refine ⟨?_, hy, e⟩
  simpa only [sub_add_cancel] using (e.trans hd).norm_add hy

theorem congr_left (h : Leads δ x y) (e : Ev (x = z)) : Leads δ z y :=
  ⟨(.norm_ev_eq (e.mono Eq.symm) : _ ≲[subp] _).trans h.left, h.right,
    .trans (.norm_ev_eq (e.mono fun hi => congrArg (· - _) hi.symm)) h.error⟩

theorem congr_right (h : Leads δ x y) (e : Ev (y = z)) : Leads δ x z :=
  (h.symm.congr_left e).symm

theorem add {w : Hy E} (h : Leads δ x y) (g : Leads δ z w) : Leads δ (x + z) (y + w) :=
  ⟨h.left.norm_add g.left, h.right.norm_add g.right,
    by simpa only [← sub_add_sub_comm] using h.error.norm_add g.error⟩

theorem sum {f g : Hy (ι → E)} (h : ∀ i ∈ s, Leads δ (f i) (g i)) :
    Leads δ (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨bound_sum fun i hi => (h i hi).left, bound_sum fun i hi => (h i hi).right,
    by simp only [← Finset.sum_sub_distrib]; exact bound_sum fun i hi => (h i hi).error⟩

theorem pi [Fintype ι] {f g : Hy (ι → E)} (h : ∀ i, Leads δ (f i) (g i)) : Leads δ f g :=
  ⟨bound_pi fun i => (h i).left, bound_pi fun i => (h i).right, bound_pi fun i => (h i).error⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G']

theorem map (L : E →L[ℝ] F) (h : Leads δ x y) : Leads δ (L x) (L y) :=
  ⟨bound_map L h.left, bound_map L h.right, by simp only [← map_sub]; exact bound_map L h.error⟩

theorem apply [Fintype ι] {f g : Hy (ι → E)} (h : Leads δ f g) (i : ι) :
    Leads δ (f i) (g i) := h.map (ContinuousLinearMap.proj i)

theorem clm {L M : Hy (E →L[ℝ] F)} (h : Leads δ L M) (g : Leads δ x y) :
    Leads δ (L x) (M y) := by
  refine ⟨.norm_of_le (.of_forall (L.le_opNorm _)) (h.left.mul_left g.left),
    .norm_of_le (.of_forall (M.le_opNorm _)) (h.right.mul_left g.right), ?_⟩
  refine .norm_gap_trans (g := L y) ?_ ?_
  · simp only [← map_sub]
    exact .norm_of_le (.of_forall (L.le_opNorm _)) (h.left.mul_left g.error)
  · exact .norm_of_le (.of_forall ((L - M).le_opNorm _)) (h.error.mul_right g.right)

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G') {v w : Hy F}
    (h : Leads δ x y) (g : Leads δ v w) : Leads δ (L x v) (L y w) :=
  (h.map L).clm g

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]

theorem mul {x y z w : Hy R} (h : Leads δ x y) (g : Leads δ z w) :
    Leads δ (x * z) (y * w) := h.bilinear (ContinuousLinearMap.mul ℝ R) g

theorem prod {f g : Hy (ι → R)} (h : ∀ i ∈ s, Leads δ (f i) (g i)) :
    Leads δ (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Leads

end

/-! ### Interactions -/

section
open SmoothBranching.Cc

section
variable {ι : Type*} {s : Finset ι} {B : Budget} {A P : Hy ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cycle_sum_pt {f : Hy (ι → Ground E)}
    (hf : ∀ i ∈ s, Cycle B A P (f i)) :
    Cycle B A P (fun t x => ∑ i ∈ s, f i t x) :=
  (Cycle.sum hf).congr (.of_forall (by intro; funext t x; rw [Finset.sum_apply, Finset.sum_apply]))

theorem cycle_mul_pt {f g : Hy (Ground ℝ)}
    (hf : Cycle B 1 P f) (hg : Cycle B 1 P g) :
    Cycle B 1 P (fun t x => f t x * g t x) :=
  hf.bilinear_one hg (ContinuousLinearMap.mul ℝ ℝ)

theorem cycle_prod_pt {f : Hy (ι → Ground ℝ)}
    (hf : ∀ i ∈ s, Cycle B 1 P (f i)) :
    Cycle B 1 P (fun t x => ∏ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Cycle.const (by simp only [norm_one]; exact .rfl)
  | @insert a s h ih =>
    simp only [Finset.prod_insert h]
    exact cycle_mul_pt (hf a (Finset.mem_insert_self ..))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end

variable {J : Type} [Fintype J]

theorem interaction_fast [Zoom] {P : Hy ℝ} {τ : Hy (Board J)} (hτ : MildBoard P τ)
    {p : Hy (Slot → U)} (hp : ∀ S : Slot, Fast P (p S)) (S : Slot) :
    Fast P (interaction τ p S) := by
  refine Cycle.pi fun j => ?_
  unfold interaction mix
  simp only [Pi.one_apply, one_mul]
  refine cycle_sum_pt fun n _ => cycle_sum_pt fun parts _ => cycle_sum_pt fun i _ =>
    cycle_mul_pt (((hτ.mild n).fast.apply i).apply j) ?_
  exact cycle_prod_pt fun l _ =>
    ((hp (parts l)).j2.map coordsL.toContinuousLinearMap).apply (i l)

variable {p p' : Slot → U} {S : Slot} {i : Fin 4} {x : X}

omit [Fintype J] in
theorem interaction_at (τ : Board J) (p : Slot → U) (S : Slot) (x : X) :
    (interaction τ p S).uncurry x =
      mix (τ.uncurry x) (fun A => coords (j2 (p A).uncurry x)) S 1 := by
  simp only [← Ground.uncurry_j2]
  rfl

omit [Fintype J] in
theorem interaction_congr (τ : Board J)
    (h : ∀ A, A.Nonempty → A ⊂ S → p A = p' A) :
    interaction τ p S = interaction τ p' S := by
  funext t y
  exact mix_congr_input fun A hA hs => by rw [h A hA hs]

omit [Fintype J] in
theorem interaction_zero (τ : Board J) (hi : i ∈ S)
    (h : ∀ A : Slot, i ∈ A → A ⊂ S → (p A).uncurry =ᶠ[𝓝 x] 0) :
    (interaction τ p S).uncurry x = 0 := by
  rw [interaction_at]
  funext j
  refine Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun a ha =>
    Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
  replace ha := mem_parts.mp ha
  obtain ⟨l, hl, -⟩ := ha.existsUnique hi
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  dsimp only
  rw [j2_congr (h _ hl (ha.ssubset (Finset.mem_Icc.mp hn).1 l)), Stab.Laser.j2_zero]
  exact congrFun (map_zero coordsL) _

/-- Missing-leaf argument with errors. -/
theorem interaction_dust [Zoom] {P : Hy ℝ} {τ : Hy (Board J)} (hτ : MildBoard P τ)
    {p : Hy (Slot → U)} (hp : ∀ S : Slot, Fast P (p S)) {x : Hy X} (hi : i ∈ S)
    (h : ∀ A : Slot, i ∈ A → A ⊂ S → Dust (j2 (p A).uncurry x)) :
    Dust ((interaction τ p S).uncurry x) := by
  simp only [interaction_at]
  refine Dust.pi fun j => ?_
  unfold mix
  simp only [Pi.one_apply, one_mul]
  refine Dust.sum fun n hn => Dust.sum fun a ha => Dust.sum fun k _ => ?_
  replace ha := mem_parts.mp ha
  obtain ⟨l, hl, -⟩ := ha.existsUnique hi
  have hc : Dust (∏ q : Fin n, coords (j2 (p (a q)).uncurry x) (k q)) := by
    refine Dust.prod (fun q _ => ?_) (Finset.mem_univ l) ?_
    · simp only [← Ground.uncurry_j2]
      exact (((hp _).j2.map coordsL.toContinuousLinearMap).apply _).bound x
    · have he := ((h _ hl (ha.ssubset (Finset.mem_Icc.mp hn).1 l)).map
        coordsL.toContinuousLinearMap).apply (k l)
      exact he
  exact (hc.mul ((((hτ.mild n).fast.apply k).apply j).bound x)).congr
    (.of_forall (mul_comm ..))

/-- Propagate a leading approximation through an interaction. -/
theorem Leads.mix [Zoom] {I K : Type} [Fintype I]
    [NormedCommRing K] [NormedAlgebra ℝ K]
    {δ : Hy ℝ} {t t' : Hy (Table I J K)}
    {v v' : Hy (Slot → I → K)}
    (ht : ∀ n ∈ Finset.Icc 2 S.card, ∀ i, Leads δ (t n i) (t' n i))
    (hv : ∀ A, A.Nonempty → A ⊂ S → Leads δ (v A) (v' A)) :
    Leads δ (Cc.mix t v S 1) (Cc.mix t' v' S 1) := by
  refine Leads.pi fun j => ?_
  simp only [Cc.mix, Pi.one_apply, one_mul]
  refine Leads.sum fun n hn => Leads.sum fun a ha => Leads.sum fun k _ => ?_
  replace ha := mem_parts.mp ha
  exact ((ht n hn k).apply j).mul (Leads.prod fun l _ =>
    (hv _ (ha.nonempty l) (ha.ssubset (Finset.mem_Icc.mp hn).1 l)).apply (k l))

end

end

/-!
## Reducing to one crossing

It suffices to model one quartet at a time (`of_diagonal`). In the
off-diagonal case with mixed copy indices, just paste the fields along
those slots where the indices agree. The hard supports and their
separation force mixed interactions to vanish identically.

Importantly, these support arguments do **not** use localization for a
triple *solution*. Instead, we have hard support of the adjoint return
beams, and can paste those too.
-/

namespace Off

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor Stabilization.Slots Classical

variable {n : ℕ} {j : Fin 4 → Fin n} {S : Slot} {a : Fin n} {J : Type}

def Solid (j : Fin 4 → Fin n) (S : Slot) (a : Fin n) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, j i = a

def paste (j : Fin 4 → Fin n) (p : Fin n → Slot → U) (S : Slot) : U :=
  if h : ∃ a, Solid j S a then p h.choose S else 0

section
variable (p : Fin n → Slot → U)

theorem pasted (h : Solid j S a) : paste j p S = p a S := by
  have ex : ∃ a, Solid j S a := ⟨a, h⟩
  obtain ⟨i, hi⟩ := h.1
  rw [paste, dite_eq_left ex, (ex.choose_spec.2 i hi).symm.trans (h.2 i hi)]

theorem blank (h : ¬ ∃ a, Solid j S a) : paste j p S = 0 := dite_eq_right h

theorem paste_one (j : Fin 4 → Fin n) (i : Fin 4) : paste j p {i} = p (j i) {i} :=
  pasted p ⟨Finset.singleton_nonempty i, by simp⟩

theorem paste_mix (τ : Board J) (h : Solid j S a) :
    interaction τ (paste j p) S = interaction τ (p a) S :=
  interaction_congr τ fun _ hA hS => pasted p ⟨hA, fun i hi => h.2 i (hS.1 hi)⟩

theorem same_incident (c : Choir n) (h : Solid j S a) :
    one (c.waves j) S = one (c.waves (fun _ => a)) S :=
  Finset.sum_congr rfl fun i _ => by
    by_cases e : S = {i}
    · have hi : i ∈ S := e ▸ Finset.mem_singleton_self _
      simp only [ite_eq_left e, Choir.waves, h.2 i hi]
    · rw [ite_eq_right e, ite_eq_right e]

theorem no_incident (c : Choir n) (h : ¬∃ a, Solid j S a) : one (c.waves j) S = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun (e : S = {i}) =>
    h ⟨j i, e ▸ ⟨Finset.singleton_nonempty i, by simp⟩⟩

end

/-- Hard supports of slot fields. -/
def Guard (s : Stage n) (j : Fin 4 → Fin n) (p : Slot → U) : Prop :=
  ∀ (A : Slot), ∀ i ∈ A, ∀ x ∉ s.hard i (j i), (p A).uncurry =ᶠ[𝓝 x] 0

section
variable {s : Stage n} {p : Slot → U} {x : X} {P ρ : ℝ}

theorem all_legs (τ : Board J) (hp : Guard s j p)
    (hx : (interaction τ p S).uncurry x ≠ 0) : ∀ i ∈ S, x ∈ s.hard i (j i) :=
  fun i hi => by
    by_contra hn
    exact hx (interaction_zero τ hi fun A hi _ => hp A i hi x hn)

theorem no_overlap (r : Arranged P ρ s) (hS : S.Nonempty) (h : ¬∃ a, Solid j S a)
    (hx : ∀ i ∈ S, x ∈ s.hard i (j i)) : False := by
  obtain ⟨k, hk⟩ := hS
  refine h ⟨j k, ⟨k, hk⟩, fun i hi => ?_⟩
  by_cases e : i = k
  · exact congrArg j e
  · exact (r.clash e (hx i hi) (hx k hk)).1

theorem no_overlap_mix (τ : Board J) (r : Arranged P ρ s) (hp : Guard s j p)
    (hS : S.Nonempty) (h : ¬∃ a, Solid j S a) : interaction τ p S = 0 := by
  suffices h : ∀ x, (interaction τ p S).uncurry x = 0 by
    funext t y
    simpa [Ground.uncurry] using h (tx t y)
  exact fun _ => by_contra fun hx => no_overlap r hS h (all_legs τ hp hx)

theorem no_test (τ : Board SymIx) {q : Fin 4 → U}
    (r : Arranged P ρ s) (hp : Guard s j p)
    (hq : ∀ i, ∀ x ∉ s.hard i (j i), (q i).uncurry =ᶠ[𝓝 x] 0)
    (h : ¬∃ a, Solid j Finset.univ a) : tested P τ p q = 0 := by
  rw [tested, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  let f := interaction τ p (Finset.univ.erase i)
  have e (x) : f.uncurry x ⬝ᵥ (q i).uncurry x = 0 := by
    by_cases hf : f.uncurry x = 0
    · rw [hf, zero_dotProduct]
    have hz : x ∉ s.hard i (j i) := by
      intro hx
      refine no_overlap r Finset.univ_nonempty h (x := x) fun k hk => ?_
      by_cases he : k = i
      · exact he ▸ hx
      · exact all_legs τ hp hf k (Finset.mem_erase.mpr ⟨he, hk⟩)
    have he : (q i).uncurry x = 0 := (hq i x hz).self_of_nhds
    rw [he, dotProduct_zero]
  change brickPair _ _ f _ = _
  simp only [brickPair, e, integral_zero]

end

theorem run_zero (l : Op) : LC.run l 0 = 0 := by
  have h := Ground.j2_smul 0 (0 : U)
  rw [zero_smul, zero_smul] at h
  funext t x
  rw [LC.run, h]
  exact map_zero (LC.residL SymIx ℝ (l t x))

theorem pair_zero [Fintype J] (v : Ground (J → ℝ)) (P : ℝ) : brickPair 0 P 0 v = 0 := by
  simp only [brickPair, Ground.uncurry, Pi.zero_apply, zero_dotProduct, integral_zero]

theorem no_mono (h : ¬∃ a, Solid j Finset.univ a) (a : Fin n) : ¬∀ i, j i = a :=
  fun e => h ⟨a, Finset.univ_nonempty, fun i _ => e i⟩

variable [Zoom] {b : Hy BackgroundE} {γ : Hy ℕ} {P : Hy ℝ}
    {c : Hy (Choir n)} {base h : Hy Cell} {Δ : Hy (X → Mat 4 4)}
    {τ : Hy (Board SymIx)}

theorem mixed (hr : Ev (Arranged P Zoom.r c.stage))
    (hm : ¬∃ a, Solid j Finset.univ a)
    {p : Hy (Fin n → Slot → U)}
    (hp : ∀ a : Fin n, Model b γ P base h c Δ (fun _ => a) τ (p a)) :
    Model b γ P base h c Δ j τ (paste j p) := by
  have hard (S : Slot) (i : Fin 4) (hi : i ∈ S) :
      Ev (∀ x ∉ c.stage.hard i (j i), (paste j p S).uncurry =ᶠ[𝓝 x] 0) := by
    by_cases e : ∃ a, Solid j S a
    · obtain ⟨a, e⟩ := e
      simp only [pasted _ e]
      rw [e.2 i hi]
      exact (hp a).hard S i hi
    · simp only [blank _ e]
      exact .of_forall (by intro; exact fun _ _ => EventuallyEq.refl _ _)
  have guard : Ev (Guard c.stage j (paste j p)) :=
    eventually_all.mpr fun S => eventually_all.mpr fun i => eventually_all.mpr fun hi => hard S i hi
  have vanishes {J : Type} (σ : Hy (Board J)) {S : Slot}
      (hS : S.Nonempty) (e : ¬∃ a, Solid j S a) :
      Ev (interaction σ (paste j p) S = 0) := by
    filter_upwards [hr, guard] with _ r g using no_overlap_mix _ r g hS e
  refine ⟨?_, hard, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S
    by_cases e : ∃ a, Solid j S a
    · obtain ⟨a, e⟩ := e
      simp only [pasted _ e]
      exact (hp a).faint S
    · simp only [blank _ e]; exact .zero
  · intro S hS
    by_cases e : ∃ a, Solid j S a
    · obtain ⟨a, e⟩ := e
      simp only [pasted _ e]
      exact (hp a).zero S hS
    · exact .of_forall (blank _ e)
  · intro S
    by_cases e : ∃ a, Solid j S a
    · obtain ⟨a, e⟩ := e
      simp only [pasted _ e]
      simp_rw [same_incident _ e]
      exact (hp a).safe S
    · simp only [blank _ e, no_incident _ e, sub_zero]
      exact .of_forall (by intro; exact fun _ _ _ => rfl)
  · intro i
    simp only [paste_one]
    exact (hp (j i)).single i
  · intro S hS
    by_cases e : ∃ a, Solid j S a
    · obtain ⟨a, e⟩ := e
      simp only [pasted _ e, paste_mix _ _ e]
      exact (hp a).pair S hS
    · simp only [blank _ e, run_zero]
      apply Tiny.zero.congr
      filter_upwards [vanishes τ (Finset.card_pos.mp (by omega)) e] with _ he
      rw [he, sub_zero]
      rfl
  · intro I _ σ hσ
    have v := vanishes σ Finset.univ_nonempty hm
    refine ⟨?_, fun _ => v, ?_⟩
    · intro S hS hS'
      by_cases e : ∃ a, Solid j S a
      · obtain ⟨a, e⟩ := e
        simp only [paste_mix _ _ e]
        exact ((hp a).contact hσ).faint S hS hS'
      · exact Faint.zero.congr ((vanishes σ (Finset.card_pos.mp (by omega)) e).mono Eq.symm)
    · intro z _
      refine .trans (.of_ev_eq (y := 0) ?_) ?_
      · filter_upwards [v] with _ he
        rw [he, pair_zero, mul_zero]
      exact .zero
  · intro Z z d hz hd
    choose q hq using fun a => (hp a).echo hz hd
    refine ⟨fun i => q (j i) i, (fun i => (hq (j i)).faint i),
      (fun i => (hq (j i)).hard i), ?_, ?_, fun a ha => (no_mono hm a ha).elim⟩
    · intro i
      simp only [paste_one]
      exact (hq (j i)).adjoint i
    · intro _
      have hhard : Ev (∀ i, ∀ x ∉ c.stage.hard i (j i), (q (j i) i).uncurry =ᶠ[𝓝 x] 0) :=
        eventually_all.mpr fun i => (hq (j i)).hard i
      left
      filter_upwards [hr, guard, hhard] with _ r g u using no_test _ r g u hm

public theorem of_diagonal (act : Active b P c.stage)
    (hd : ∀ a : Fin n, ∃ p : Hy (Slot → U),
      Model b γ P base h c Δ (fun _ => a) τ p) :
    ∃ p : Hy (Slot → U), Model b γ P base h c Δ j τ p := by
  by_cases hm : ∃ a, Solid j Finset.univ a
  · obtain ⟨a, -, hj⟩ := hm
    have e : j = fun _ => a := funext fun i => hj i (Finset.mem_univ i)
    rw [e]
    exact hd a
  · choose p hp using hd
    let k : Hy (Fin n → Slot → U) := fun a => p a
    exact ⟨_, mixed act.arranged hm (p := k) hp⟩

end Off

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross
