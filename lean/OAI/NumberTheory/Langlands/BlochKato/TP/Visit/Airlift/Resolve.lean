module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Rows
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Cylinder
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force

/-! Linear-sized batch implication forces single-row cost tending to zero. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Scale Amp Filter
open scoped ENNReal Topology

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

variable {E : Point} {κ : ℕ → Cardinal.{0}} (T : Transfer (fun _ => E) κ)
variable (I : ℕ → Type) [∀ n, Finite (I n)]

theorem resolve_lim {X : ℕ → Type} [∀ n, MulAction E.M (X n)] [∀ n, Nonempty (X n)]
    (P Q : ∀ n, Set (X n))
    (a : ∀ᶠ n in uf.f, E.Stable (P n))
    (b : ∀ᶠ n in uf.f, E.Stable (Q n))
    (size : ∀ᶠ n in uf.f, n+1 ≤ Nat.card (I n))
    (h : ∀ x : T.Obj (fun n => I n → X n), Rows T P x → Rows T Q x) :
    Tendsto (fun n => E.h (P n) (Q n)) uf.f (𝓝 0) := by
  have lift {A : ∀ n, Set (X n)} (st : ∀ᶠ n in uf.f, E.Stable (A n)) :
      ∀ᶠ n in uf.f, E.Stable {x : I n → X n | ∀ i, x i ∈ A n} := by
    filter_upwards [st] with n s
    exact fun m _ x i => s m (x i)
  have f := (T.set_subset_iff_tendsto (lift a) (lift b)).mp (fun x => h x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds f
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [a,size] with n s sz
  let := Fintype.ofFinite (I n)
  rw [h_power s, ←Nat.card_eq_fintype_card, ←mul_assoc]
  refine le_mul_of_one_le_left' ?_
  rw [←weight_cancel n]
  apply mul_le_mul_right
  rw [unit_eq, ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_of_le_one_right (by positivity) ?_).trans ?_
  · exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
  · exact_mod_cast sz

theorem resolve {X : Type} [MulAction E.M X] [Nonempty X]
    (P Q : Set X) (a : E.Stable P) (b : E.Stable Q)
    (size : ∀ᶠ n in uf.f, n+1 ≤ Nat.card (I n))
    (h : ∀ x : T.Obj (fun n => I n → X), Rows T (fun _ => P) x → Rows T (fun _ => Q) x) :
    E.h P Q = 0 :=
  tendsto_nhds_unique tendsto_const_nhds
    (resolve_lim T I (fun _ => P) (fun _ => Q)
      (eventually_const.mpr a) (eventually_const.mpr b) size h)


/--
Fixed goal in the Arch model (a cost estimate at `z`). One can
adjoin auxiliaries reaching good tuples at cost tending to zero;
zoomed analysis shows **every row** of such tuples pays goal cost;
then the estimate holds.
-/
theorem stow
    {X : Type} [MulAction E.M X] (z : X) (goal : X → Prop) (c : ℝ) (hc : 0 ≤ c)
    {Y : ℕ → Type} [∀ n, Nonempty (Y n)] [∀ n, MulAction E.M (Y n)]
    (f : ∀ n, Y n → X) (ef : ∀ n, E.Equivar (f n))
    (P : ∀ n, Set (Y n)) (st : ∀ᶠ n in uf.f, E.Stable (P n))
    (fare : ℕ → ℝ) (low : Tendsto fare uf.f (𝓝 0))
    (reach : ∀ᶠ n in uf.f, E.Force (fare n) (fun m => m • z ∈ f n '' P n))
    (size : ∀ᶠ n in uf.f, n+1 ≤ Nat.card (I n))
    (h : ∀ y : T.Obj (fun n => I n → Y n), Rows T P y →
      Rows T (fun n => {u | E.Force c (fun m => goal (m • f n u))}) y) :
    E.Force c (fun m => goal (m • z)) := by
  let B := {x : X | E.Force c (fun m => goal (m • x))}
  have b : E.Stable B := by
    intro m x hx
    exact (Point.Force.residual hx m).imp fun _ p => by rwa [← mul_smul]
  have t := resolve_lim T I P (fun n => f n ⁻¹' B) st
    (Eventually.of_forall fun n => b.preimage (ef n)) size h
  let a := E.stable_orbit z
  have free : E.h (MulAction.orbit E.M z) B ≤ 0 := by
    have l : Tendsto (fun n => ENNReal.ofReal (fare n)) uf.f (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal low
    rw [← zero_add (0 : ℝ≥0∞)]
    refine ge_of_tendsto (l.add t) ?_
    filter_upwards [reach] with n r
    rw [(ef n).h_preimage]
    refine (a.h_triangle _ _).trans (add_le_add ?_ le_rfl)
    rw [E.h_orbit]
    exact r.2
  have w : E.h (MulAction.orbit E.M z) {x | goal x} ≤ .ofReal c := by
    refine (a.h_triangle B _).trans ?_
    exact (add_le_add free (E.h_le.mpr fun _ hx => hx.2)).trans (zero_add _).le
  rw [E.h_orbit] at w
  exact ⟨hc,w⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
