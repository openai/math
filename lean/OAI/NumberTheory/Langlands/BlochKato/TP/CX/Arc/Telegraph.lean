module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

/-!
# Snapshot wires in a Zoom

Elementwise helpers for recording finitely many outputs in the stage-wise
(fixed coefficient) encoding used in TP END.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal
open TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open Function Scale

variable {E : Point} (T : Zoom E)
variable {A B : ℕ → Type}
  [∀ n, AddCommGroup (A n)] [∀ n, Module E.R (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module E.R (B n)]

/-- Two halves of an often-used iff; use `drop` when producing a literal
wire zero, `fails` in `filter_upwards` to use it pointwise. -/
lemma drop {f : ∀ n, A n →ₗ[E.R] B n} {x : T.Obj A}
    (hx : ∀ᶠ w in T.env, f (T.idx w) (T.rep x w) = 0) : T.lin f x = 0 := by
  apply T.ext
  filter_upwards [T.rep_lin f x, T.rep_zero (X := B), hx] with _ he gz gz'
  rw [he,gz,gz']

lemma fails {f : ∀ n, A n →ₗ[E.R] B n} {x : T.Obj A} (h : T.lin f x = 0) :
    ∀ᶠ w in T.env, f (T.idx w) (T.rep x w) = 0 := by
  filter_upwards [T.rep_lin f x, T.rep_zero (X := B)] with _ he gz
  rw [← he, h, gz]


theorem rep_sum {ι : Type} (s : Finset ι) (x : ι → T.Obj A) :
    ∀ᶠ w in T.env, T.rep (∑ i ∈ s, x i) w = ∑ i ∈ s, T.rep (x i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using T.rep_zero (X := A)
  | insert i s hi ih =>
    filter_upwards [T.rep_add (x i) (∑ j ∈ s, x j), ih] with _ he h
    rw [Finset.sum_insert hi, he, h, Finset.sum_insert hi]

variable {ι : Type} [Fintype ι] {W : ι → ℕ → Type}
    [∀ i n, AddCommGroup (W i n)] [∀ i n, Module E.R (W i n)]

/-- Bundle separate wires into a single snapshot. -/
def merge : (∀ i, T.Obj (W i)) →ₗ[T.target.R] T.Obj (fun n => ∀ i, W i n) := by
  classical
  exact ∑ i, (T.lin fun n => LinearMap.single E.R (fun j => W j n) i).comp (LinearMap.proj i)

theorem rep_merge (x : ∀ i, T.Obj (W i)) :
    ∀ᶠ w in T.env, T.rep (merge T x) w = fun i => T.rep (x i) w := by
  classical
  simp only [merge,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  let mk (i : ι) (n : ℕ) : W i n →ₗ[E.R] ∀ i, W i n := LinearMap.single E.R (fun j => W j n) i
  filter_upwards [rep_sum T Finset.univ (fun i => T.lin (mk i) (x i)),
    eventually_all.mpr fun i => T.rep_lin (mk i) (x i)] with w he hg
  rw [he]
  simp [hg,mk]

  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    exact Pi.single_eq_of_ne ne.symm _
  · simp

theorem merge_zero {x : ∀ i, T.Obj (W i)} (h : merge T x = 0) (i : ι) : x i = 0 := by
  apply T.ext
  filter_upwards [rep_merge T x, T.rep_zero (X := fun n => ∀ i, W i n),
    T.rep_zero (X := W i)] with w he hz hz'
  rw [h,hz] at he
  rw [hz']
  exact congrFun he.symm i


/-! Transmission estimates for assembling the wires. The innocent-looking
factors of finite cardinal here matter: auxiliary rolls, stages and arithmetic
bounties use different index sets. -/

section
variable (E : Point) {X Y Z V : Type}
  [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
  [AddCommGroup Z] [Module E.R Z] [AddCommGroup V] [Module E.R V]

def bitRate (f : X →ₗ[E.R] Y) : ℝ≥0∞ := E.length f.range

theorem channel (f : X →ₗ[E.R] Y) (g : X →ₗ[E.R] Z)
    (h : ∀ x, f x = 0 → g x = 0) :
    bitRate E g ≤ bitRate E f := by
  unfold bitRate
  rw [E.length_range, E.length_range]
  exact E.h_mono Subset.rfl (fun x hx => LinearMap.mem_ker.mpr (h x (LinearMap.mem_ker.mp hx)))

theorem channelLoss (f : X →ₗ[E.R] Y) (g : X →ₗ[E.R] Z) (a : Z →ₗ[E.R] V)
    (h : ∀ x, f x = 0 → a (g x) = 0) :
    bitRate E g ≤ bitRate E f + E.length a.ker := by
  rw [bitRate, ← E.length_map_add_length _ a, ← LinearMap.range_comp]
  exact add_le_add (channel E f (a.comp g) h) (E.length_mono inf_le_right)


private theorem array (f : X →ₗ[E.R] ι → Y)
    (g : ι → X →ₗ[E.R] Y) (e : ∀ x i, f x i = g i x) :
    bitRate E f ≤ ∑ i, bitRate E (g i) := by
  let F : f.range →ₗ[E.R] ∀ i, (g i).range := LinearMap.pi fun i =>
    ((LinearMap.proj i).comp f.range.subtype).codRestrict _ (by
      rintro ⟨-, x, rfl⟩
      exact ⟨x,(e _ _).symm⟩)
  have inj : Injective F := fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  exact (E.length_le_of_injective _ inj).trans (E.length_pi _).le

theorem multicast (g : ι → X →ₗ[E.R] Y) (f : X →ₗ[E.R] Z)
    (h : ∀ x, (∀ i, g i x = 0) → f x = 0) :
    bitRate E f ≤ ∑ i, bitRate E (g i) :=
  (channel E (LinearMap.pi g) f (fun x hx => h x (congrFun hx))).trans
    (array E _ g (fun _ _ => rfl))

/-- When every tuple of input signals can be sent. -/
theorem replicate (g : X →ₗ[E.R] Y) (f : Z →ₗ[E.R] V)
    (batch : (ι → X) →ₗ[E.R] Z)
    (h : ∀ x, f (batch x) = 0 → ∀ i, g (x i) = 0) :
    Fintype.card ι * bitRate E g ≤ bitRate E f := by
  let G : (ι → X) →ₗ[E.R] (ι → g.range) :=
    LinearMap.pi fun i => g.rangeRestrict.comp (LinearMap.proj i)
  have ran : G.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    choose x hx using fun i => (y i).property
    exact ⟨x, funext fun i => Subtype.ext (hx i)⟩
  calc
    _ = bitRate E G := by
      unfold bitRate
      rw [ran,E.length_top,E.length_pi]
      simp
    _ ≤ bitRate E (f.comp batch) := channel E _ _ (fun x hx =>
      funext fun i => Subtype.ext (h x hx i))
    _ ≤ _ := E.length_mono (LinearMap.range_comp_le_range ..)

end

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
