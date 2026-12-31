module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Conduct

/-!
# Matrix acts on ports; reduces Conduct to single-edge action

In this phase we act on all allowed ports at a given level
(`port`; using the literal coordinates in the product).
This does not involve horizontal conditions or even validity of
the desk.

Then we show how the action will also work on solutions,
once we can transport horizontal conditions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX

set_option autoImplicit false

open Studio Gait Palace
open scoped NNReal ENNReal

attribute [local instance] ACloud.real

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment}
  (B : Braid D dye) (T : TanShift D.E)
  (d : Desk K) {I J : Type} [Fintype I] [Fintype J]
  (r : Echo.Radar K I) (s : Echo.Radar K J) (M : Matrix J I ℝ)

variable (z : X.Level)

namespace Stroke

variable (x : ℕ)

def pick (i : I) (u : J → (stage B T d r z).Stream x) :
    (stage B T d s z).Stream x :=
  fun k j => u j k i

theorem pick_ball (i : I) (u : J → (stage B T d r z).Stream x) (δ : ℝ≥0)
    (hu : ∀ j, u j ∈ (port B T d r z x).ball δ) :
    pick B T d r s z x i u ∈ (port B T d s z x).ball δ := by
  have h (j) := (stage B T d r z).tune_ball.mp (hu j)
  refine (stage B T d s z).tune_ball.mpr ⟨fun k j => (h j).1 k i, ?_⟩
  intro a b e
  exact funext fun j => congrFun ((h j).2 e) i

theorem pick_tame (i : I) (u : J → (port B T d r z x).tame) :
    pick B T d r s z x i (fun j => (u j).val) ∈ (port B T d s z x).tame := by
  intro c hc
  obtain ⟨δ,h⟩ := ACloud.pi_few (fun _ => port B T d r z x) Finset.univ
    (fun j => (u j).val) (fun j _ => (u j).property) c hc
  refine ⟨δ, le_trans (T.target.valid.anti ?_) h⟩
  intro m hm
  exact pick_ball B T d r s z x i (fun j => m • (u j).val) δ (fun j => hm j (Finset.mem_univ _))

def column (i : I) :
    (port B T d r z x).tame →ₗ[T.target.R] (port B T d s z x).tame :=
  let parts := LinearMap.pi fun j => (port B T d r z x).action (M j i)
  let sum : (J → (port B T d r z x).tame) →ₗ[T.target.R] (port B T d s z x).tame :=
    { toFun := fun u => ⟨_, pick_tame B T d r s z x i u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  sum ∘ₗ parts

def bar (k) (i : I) :
    (port B T d r z x).tame →ₗ[T.target.R] (B.cloud T (d.page x k)).tame :=
  LinearMap.proj i ∘ₗ LinearMap.proj k ∘ₗ notes B T d r z x

theorem column_apply (i : I) (u) (k) (j : J) :
    bar B T d s z x k j (column B T d r s M z x i u) = M j i • bar B T d r z x k i u :=
  (port B T d r z x).map_act (B.cloud T _) (bar B T d r z x k i) (M j i) u

theorem column_ball (i : I) (δ : ℝ≥0) (u)
    (hu : u.val ∈ (port B T d r z x).ball δ) :
    ∃ ε, (column B T d r s M z x i u).val ∈ (port B T d s z x).ball ε := by
  let b := Finset.univ.sup (fun j => ‖M j i‖₊)
  have h (j) : |M j i| ≤ b :=
    show ‖M j i‖₊ ≤ b from Finset.le_sup (f := fun j => ‖M j i‖₊) (Finset.mem_univ j)
  exact ⟨b*δ, pick_ball B T d r s z x i _ _ (fun j => (port B T d r z x).act_mem (h j) hu)⟩

end Stroke

open Stroke

def stroke (x : ℕ) :
    (port B T d r z x).tame →ₗ[T.target.R] (port B T d s z x).tame :=
  ∑ i, column B T d r s M z x i

theorem stroke_tuning (x) :
    Tuning (notes B T d r z x) (notes B T d s z x) M (stroke B T d r s M z x) := by
  intro u k
  funext j
  change bar B T d s z x k j _ = ∑ i, M j i • bar B T d r z x k i u
  rw [stroke, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => column_apply B T d r s M z ..

theorem stroke_ball (x) (δ : ℝ≥0) (u)
    (hu : u.val ∈ (port B T d r z x).ball δ) :
    ∃ ε, (stroke B T d r s M z x u).val ∈ (port B T d s z x).ball ε := by
  classical
  rw [stroke, LinearMap.sum_apply]
  generalize (Finset.univ : Finset I) = F
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0, (port B T d s z x).zero 0⟩
  | @insert i F hi ih =>
    obtain ⟨a,h⟩ := ih
    obtain ⟨b,h'⟩ := column_ball B T d r s M z x i δ u hu
    rw [Finset.sum_insert hi]
    exact ⟨_, (port B T d s z x).add h' h⟩

/-- Remaining claim to get `Conduct`, for each M: single-edge compatibility. -/
def Carries : Prop :=
  ∀ x y, x ≠ y → ∀ l : Label K, l.Valid →
    ∀ u v, (d.orchestra B T r).Eqn x y l u.val v.val →
      (d.orchestra B T s).Eqn x y l
        (stroke B T d r s M z x u).val (stroke B T d r s M z y v).val

abbrev Prepped := ∀ A, (d.concerto B T r).Ready A (tests 0.06)

theorem playsThrough
    (pr : Prepped B T d r) (ps : Prepped B T d s)
    (h : ∀ z, z.tiny → Carries B T d r s M z) : PlaysThrough B T d r s M := by
  refine ⟨fun z => ⟨_, stroke_tuning B T d r s M z, h z⟩, ?_⟩
  intro A
  let tag := (stage B T d r .slow).hallTag A (tests 0.06)
  let lift := LinearMap.pi fun x =>
    (port B T d s .slow x).tame.subtype ∘ₗ stroke B T d r s M .slow x ∘ₗ tag x
  have lands u : lift u ∈ ((d.orchestra B T s).auditorium A).tame := by
    obtain ⟨_,supp,edge⟩ := (pr A).tame.mp u.property
    have off x (hx : x ∉ A) : lift u x = 0 := by
      have : tag x u = 0 := Subtype.ext (supp x hx)
      change (stroke B T d r s M .slow x (tag x u)).val = 0
      rw [this, map_zero]; rfl
    apply (ps A).tame.mpr
    refine ⟨ACloud.pi_tame_finite (port B T d s .slow) A _ ?_ off, off, ?_⟩
    · exact fun x _ => (stroke B T d r s M .slow x (tag x u)).property
    · intro x hx y hy l hl
      exact h .slow trivial x y hl.1 l hl.2.1 (tag x u) (tag y u) (edge x hx y hy l hl)
  refine ⟨lift.codRestrict _ lands, ?_⟩
  intro u z
  exact stroke_tuning B T d r s M .slow z.1 (tag z.1 u) z.2

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX
