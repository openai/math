module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Postflight.Fan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Delivery
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Product

/-!
# Promotion of representatives at the free tick

We add rear records (at their sites) and flags (advanced by one tick)
for the whole list. The rear records witness readiness at the flags.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}

namespace Step.Armed
open Postflight

variable {I J : Type} [Fintype I] [Fintype J]
variable {u : I → Bundle V} {s : Step u} {t : J → Lot} {k : ℝ}
variable (p : s.Armed t k)

def n := p.slot p.last

def castMember (j) := (t j).actor (Dial.clock p.slot (p.d j)) (p.y j)

lemma fresh : FreeTick p.A p.castMember p.n :=
  let h := p.motions.1
  let dry := p.motions.2
  ⟨h.ready, dry.uses h, fun j => dry.clock (on_roll p.castMember j)⟩

def ahead (j) :=
  p.d j + (t j).o.sign • Dial.tick p.last

def rear (j : J) : Rod V s.tail.C s.L :=
  Rod.post (p.d j) (info (p.y j))

def front (j : J) : Rod V s.tail.C s.L :=
  Rod.post (p.ahead j) (info (p.y j))

def anchor (j) := s.write (p.rear j)

def flag (j) := s.write (p.front j)

def ground : Quiver V s.frame.C s.L :=
  s.file.q + roll p.anchor

lemma anchor_y (j) (σ) : (p.anchor j).y σ = p.d j (σ ∘ s.extra) :=
  add_zero _

lemma flag_y (j) (σ) : (p.flag j).y σ = p.ahead j (σ ∘ s.extra) :=
  add_zero _


/-- Promoted recipe. -/
abbrev promote : Step u :=
  { s with
    added := s.added + roll p.rear + roll p.front
    reads := by
      intro r m
      simp only [Multiset.mem_add, mem_roll] at m
      rcases m with ((h | ⟨j,rfl⟩) | ⟨j,rfl⟩)
      · exact s.reads _ h
      · exact p.ok j
      · exact p.ok j }

lemma outputs_promote :
    p.promote.outputs = s.outputs + roll p.anchor + roll p.flag := by
  change (s.added + roll p.rear + roll p.front).map s.write = _
  simp only [Multiset.map_add, map_roll]
  rfl

lemma cap_promote : p.promote.file.cap = s.file.cap := by
  have cost : p.promote.added.cost = s.added.cost := by
    simp [promote,← roll_singletons,Quiver.cost_finsum,rear,front]
  exact congrArg ((∑ᶠ i, (u i).file.cap) + ·) cost

lemma pile : p.promote.file.q = p.ground + roll p.flag := by
  rw [ground, file_q, p.outputs_promote, file_q, ← add_assoc, ← add_assoc]
  rfl

def representative (j : J) : p.promote.file.Point :=
  ⟨p.flag j, by rw [p.pile]; exact Multiset.mem_add.mpr (.inr (on_roll p.flag j)), rfl⟩

lemma roster : File.rods p.representative ≤ p.promote.stage := by
  change (∑ᶠ j, ({p.flag j} : Quiver V _ _)) ≤ _
  rw [roll_singletons, stage, p.outputs_promote]
  exact le_add_self.trans le_self_add

open scoped Classical

lemma erase_flag (j) :
    p.promote.file.q - {p.flag j} = p.ground + (roll p.flag - {p.flag j}) := by
  rw [p.pile, add_tsub_assoc_of_le (by simp)]

/-- Back witness in all resolutions. -/
lemma back (j) (rigid) :
    p.promote.file.Back rigid (p.promote.file.q - {p.flag j}) (p.flag j) (t j).o := by
  have mbr : p.anchor j ∈ p.promote.file.q - {p.flag j} := by
    rw [p.erase_flag,ground]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (on_roll p.anchor j))))
  have disp (σ) :
      ((p.flag j).y σ - (p.anchor j).y σ) * (t j).o.sign =
        σ (s.extra p.last) := by
    rw [p.flag_y,p.anchor_y,ahead,LinearMap.add_apply,add_sub_cancel_left,
      LinearMap.smul_apply,smul_eq_mul,mul_right_comm,← sq,Pole.sign_sq,one_mul]
    rfl
  unfold File.Back
  intro good
  have ok ρ : good ρ (p.anchor j).y := by
    refine ⟨Quiver.holds_of_mem mbr rfl,?_⟩
    simp only [disp]
    exact Scale.tendsto_coord _
  exact ⟨fun ρ _ => ⟨_, ok ρ⟩, fun _ => ⟨_, fun ρ _ => ok ρ⟩⟩

end Step.Armed

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
