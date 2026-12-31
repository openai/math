module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Strip.Play

/-! Back and forward copy on an individual response. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology
open Thin Desk
open scoped Classical
set_option autoImplicit false

open Strip

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}

lemma Strip.between {L : Type} [Finite L] {x y z : ℝ} (o : Pole)
    (lo : 0 ≤ (y-x) * o.sign) (hi : 0 ≤ (z-y) * o.sign)
    {c : Code L} {a : Pad V L} (l : axis c x ≤ a) (r : axis c z ≤ a) :
    axis c y ≤ a := by
  let b : Post := ⟨0, o⟩
  have send (w : ℝ) : b.send (V := V) c 0 (o.sign * w) = axis c w := by
    simp [b, Post.send, Post.time]
  rw [← send] at l r ⊢
  exact b.interpolate c 0 (by linarith) (by linarith) l r

namespace File
variable {F : File V} {r : Rod V F.A.C F.L} {o : Pole}
  {rigid : Bool} {W : Quiver V F.A.C F.L}

/-- Back can be witnessed without using the occurrence itself. -/
lemma Back.erase (h : F.Back rigid W r o) (le : W ≤ F.q) (m : r ∈ F.q) :
    F.Back rigid (F.q - {r}) r o := by
  let good (q : Quiver V F.A.C F.L) (ρ : F.A.C → ℕ) (y : Dial F.A.C) :=
    q.Holds y r.code ∧
    Tendsto (fun σ ↦ (r.y (σ ∘ ρ) - y (σ ∘ ρ))*o.sign) through atTop

  have drop {ρ y} (g : good W ρ y) : good (F.q - {r}) ρ y := by
    have ne : r.y ≠ y := by
      rintro rfl
      obtain ⟨_, t⟩ := (g.2.eventually (eventually_gt_atTop 0)).exists
      simp at t
    refine ⟨fun a b test ↦ g.1.mono le a b (fun v mv ax ey ↦ test v ?_ ax ey), g.2⟩
    rw [← tsub_add_cancel_of_le (show ({r} : Quiver V _ _) ≤ F.q by simpa)] at mv
    rcases Multiset.mem_add.mp mv with t|t
    · exact t
    · exact False.elim (ne ((Multiset.mem_singleton.mp t) ▸ ey))
  refine ⟨fun ρ hr ↦ (h.1 ρ hr).imp fun _ ↦ drop, ?_⟩
  intro b
  obtain ⟨y, g⟩ := h.2 b
  exact ⟨y, fun ρ hr ↦ drop (g ρ hr)⟩

namespace Response
variable {e : ℝ} (h : F.Response r o e)
include h

lemma slot : Slot F.q r :=
  ⟨⟨h.axial, h.free⟩, h.mem⟩

/-- Forward copy cost on every realization. -/
lemma tends_copy (back : F.Back rigid W r o) (le : W ≤ F.q)
    {ρ} (hr : F.A.Realizes ρ) (d : ℝ) (hd : 0 ≤ d) :
    Tendsto (fun σ ↦
      (F.pad ρ σ ⊔ axis r.code (r.y (σ ∘ ρ) + d * o.sign)).rate - (F.pad ρ σ).rate)
      through (𝓝 (d*e)) := by
  obtain ⟨y, g, t⟩ := (back.erase le h.mem).1 ρ hr
  refine (h.tends ρ hr d).congr' ?_
  filter_upwards [t.eventually (eventually_ge_atTop 0)] with σ good
  rw [Quiver.moved]
  congr 2
  let x := σ ∘ ρ
  have base : F.pad ρ σ = (F.q - {r}).board x ⊔ axis r.code (r.y x) := by
    rw [← r.board_axis h.axial h.free, ← Quiver.board_singleton, ← Quiver.board_add,
      tsub_add_cancel_of_le h.slot.sub]
    rfl
  rw [base]
  refine le_antisymm (sup_le_sup le_sup_left le_rfl)
    (sup_le (sup_le le_sup_left ?_) le_sup_right)
  apply Strip.between o good _ (le_sup_of_le_left (g.axis_le x)) le_sup_right
  change 0 ≤ (r.y x + _ - r.y x) * _
  simpa [mul_assoc] using hd

end Response
end File

lemma nice_motions [Kit V] {C L : Type} [Finite L] [Nonempty L]
    {q : Quiver V C L} (sep : q.Separates) {r} (m : r ∈ q) (ax : r.x = 0)
    (bare : r.flags = []) (x z) :
    (q.board x).Nice ∧ (q.moved r x z).Nice ∧
      (q.board x ⊔ axis r.code (r.y x + z)).Nice := by
  have s : Slot q r := ⟨⟨ax, bare⟩, m⟩
  rw [← solo_no, ← pitch, ← s.solo_yes]
  exact ⟨Kit.nice sep x, s.nice sep .., s.nice sep ..⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
