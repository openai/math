module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Step.Armed.Promote
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Sectors

/-!
# Reading the promoted recipe at one chosen slot assignment
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


open scoped Classical

namespace Postflight

variable {J L C : Type} [Finite J] [Finite L]

lemma board_roll (f : J → Rod V C L) (σ) :
    Quiver.board (roll f) σ = ⨆ j, (f j).board σ := by
  simp [← roll_singletons,Quiver.board_finsum]

lemma board_remainder_le (f : J → Rod V C L) (j) (σ) (z) :
    Quiver.board (roll f - {f j}) σ ≤ z ↔ ∀ i, i ≠ j → (f i).board σ ≤ z := by
  let := Fintype.ofFinite J
  have e : roll f - {f j} =
      ∑ i ∈ Finset.univ.erase j, ({f i} : Quiver V _ _) := by
    rw [← roll_singletons, finsum_eq_sum_of_fintype,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp
  simp [e,Quiver.board_le,Multiset.mem_sum]

  constructor
  · exact fun h i hi => h _ i hi rfl
  · rintro h _ i hi rfl
    exact h i hi


/-- Specialize the ghost coordinate. At g=0, a pad observed through
the booth has definitionally the same rates and losses as the original. -/
def booth (g : ℕ) (a : Pad V L) : Pad V L :=
  fun p i => a p (i.1,i.2.1,g)

lemma booth_fan (g : ℕ) (A : Stack V L) (a : J → Actor L) (σ : Scale) (z : J → ℝ) :
    booth g (fan A a σ z) = booth g (A σ 0) ⊔ ⨆ j, (a j).b.send (a j).x σ (z j) := by
  have sup (x y : Pad V L) : booth g (x ⊔ y) = booth g x ⊔ booth g y := rfl
  rw [fan,sup,map_iSup_finite (booth g) rfl sup]
  rfl

end Postflight

namespace Step.Armed
open Postflight

variable {I J : Type} [Fintype I] [Fintype J]
variable {u : I → Bundle V} {s : Step u} {t : J → Lot} {k : ℝ}
variable (p : s.Armed t k)

lemma trailing (g) (σ : Scale) : (σ ∘ p.ρ g) ∘ s.extra = σ ∘ p.slot :=
  funext fun c => congrArg σ (p.extra g c)

lemma base (g) (σ : Scale) :
    s.file.q.board (σ ∘ p.ρ g) = booth g (p.A σ 0) := by
  change _ = booth g (plate p.A σ)
  rw [p.cover]
  funext r i
  exact s.file.q.ghost _ _ i.1 i.2.1 i.2.2 g

lemma ground_slot (g) (σ : Scale) :
    p.ground.board (σ ∘ p.ρ g) = booth g (p.A σ 0) := by
  rw [ground, Quiver.board_add, p.base, board_roll]
  refine sup_eq_left.mpr (iSup_le fun j => ?_)
  have eq : (p.anchor j).y (σ ∘ p.ρ g) = (p.castMember j).b.time σ 0 := by
    rw [p.anchor_y,Post.time,mul_zero,add_zero,p.trailing]
    rfl
  rw [(p.anchor j).board_axis rfl rfl,eq]
  intro r i
  exact p.fresh.ready.pin_of_mem (on_roll p.castMember j) σ 0 r (i.1,i.2.1,g)

lemma flag_slot (g) (σ : Scale) (j) :
    (p.flag j).y (σ ∘ p.ρ g) = (p.castMember j).b.time σ (σ p.n) := by
  rw [p.flag_y, p.trailing]
  rw [ahead, LinearMap.add_apply, Post.time]
  rfl

lemma flag_board (g) (σ : Scale) (j) :
    (p.flag j).board (σ ∘ p.ρ g) = (p.castMember j).b.send (p.castMember j).x σ (σ p.n) := by
  rw [(p.flag j).board_axis rfl rfl,p.flag_slot]; rfl

lemma pad_slot (g) (σ : Scale) :
    p.promote.file.pad (p.ρ g) σ = booth g (fan p.A p.castMember σ (fun _ => σ p.n)) := by
  rw [File.pad, p.pile, Quiver.board_add, p.ground_slot, board_roll, booth_fan]
  simp only [p.flag_board]

lemma moved_slot (g) (σ : Scale) (j) (d) :
    p.promote.file.q.moved (p.flag j) (σ ∘ p.ρ g) (d * (p.castMember j).b.pole.sign)
    = booth g (fan p.A p.castMember σ (pulse j d (σ p.n))) := by
  have ex :
      axis (V := V) (p.flag j).code ((p.castMember j).b.time σ (σ p.n) + d * (p.castMember j).b.pole.sign)
      = (p.castMember j).b.send (p.castMember j).x σ (pulse j d (σ p.n) j) := by
    rw [Post.send, Post.time, Post.time, pulse, ite_eq_left rfl, mul_add, add_assoc, mul_comm d]
    rfl
  rw [Quiver.moved, p.erase_flag, Quiver.board_add, p.ground_slot, booth_fan, sup_assoc,
    p.flag_slot, ex]
  apply congrArg ((booth g (p.A σ 0)) ⊔ ·)
  apply eq_of_forall_ge_iff
  intro z
  rw [sup_le_iff, board_remainder_le, iSup_le_iff]
  constructor
  · rintro ⟨h,e⟩ i
    by_cases hi : i = j
    · exact hi ▸ e
    simpa [p.flag_board,pulse,hi] using h i hi
  · exact fun h => ⟨fun i hi => by simpa [p.flag_board,pulse,hi] using h i, h j⟩

end Step.Armed

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
