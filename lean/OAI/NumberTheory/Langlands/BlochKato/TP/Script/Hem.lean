module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Fine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Tile
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.StencilTools

/-!
# A tighter stencil rule for the registry

Each anchor respects floor-rounded box endpoints; this makes support
conditions automatic. Each piece shifts in a box of radius twice mesh.
Any fine actor admits such a stencil.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ED Poles ArithmeticGeometry.Langlands.Script Compiler

namespace Ruler

variable {α : Type} (d : Ruler)

def Footprint (w : Box α) (z : α → ℤ) : Prop :=
  ∀ i, d.slot (-(w i).2) ≤ z i ∧ z i ≤ d.slot (w i).1

/-- Shift allowance of the piece at an anchor. -/
def room (z : α → ℤ) : Box α := Compiler.point (d.tick ∘ z) + pad (2*d.δ)

theorem slot_footprint {w} {t : α → ℝ} (ht : Inside t w) :
    d.Footprint w (d.slot ∘ t) :=
  fun i => ⟨d.slot_mono (neg_le.mp (ht i).2), d.slot_mono (ht i).1⟩

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

theorem around_room (t : α → ℝ) :
    around (P:=P) t d.δ ≤ box ∘ d.room (d.slot ∘ t) := by
  intro i
  rw [around, Function.comp_apply, box_le_box]
  have h := d.lt_tick (t i)
  rw [tick_succ] at h
  change t i + _ ≤ d.tick (d.slot (t i)) + 2*d.δ ∧
    _ - t i ≤ -d.tick (d.slot (t i)) + 2*d.δ
  exact ⟨by linarith, by linarith [d.pos, d.tick_slot_le (t i)]⟩

theorem cube_room (z : α → ℤ) :
    d.cube (P:=P) z ≤ box ∘ d.room z := by
  intro i
  rw [cube, span, tick_succ, Function.comp_apply, box_le_box]
  change _ + d.δ ≤ d.tick (z i) + 2*d.δ ∧
    -d.tick (z i) ≤ -d.tick (z i) + 2*d.δ
  constructor <;> linarith [d.pos]

def stage {N : ℕ} (hN : 0 < N) : Ruler :=
  ⟨(N:ℝ)⁻¹, by positivity⟩

theorem price {w} {z : α → ℤ} (hz : d.Footprint w z) :
    Compiler.point (d.tick ∘ z) ≤ w + pad (2*d.δ) := by
  intro i
  have h := d.lt_tick (-(w i).2)
  rw [tick_succ] at h
  change d.tick (z i) ≤ (w i).1 + 2*d.δ ∧ -d.tick (z i) ≤ (w i).2 + 2*d.δ
  exact ⟨by linarith [d.le_slot.mp (hz i).2, d.pos],
         by linarith [d.tick_mono (hz i).1, d.pos]⟩

end Ruler
namespace Desk

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b}

def limitBox (D : Desk b) (x : D.R) (w : Box α) : Prop := D.Shift (box ∘ w) x

structure Hem (D : Desk b) (d : Ruler) (w : Box α) (s : Stencil α D.R) : Prop where
  foot {z} (hz : s z ≠ 0) : d.Footprint w z
  room (z) : D.limitBox (s z) (d.room z)

variable {d : Ruler} {w : Box α} {s : Stencil α D.R}

namespace Hem

theorem fits {N} {hN : 0 < N} (hs : D.Hem (Ruler.stage hN) w s) :
    s.Fits D.limitBox N 2 w := by
  refine ⟨fun z hz => ?_, fun z => ?_⟩
  · simp only [post, div_eq_mul_inv]
    exact (Ruler.stage hN).price (hs.foot hz)
  · simp only [post, div_eq_mul_inv]
    exact hs.room z

theorem off (hs : D.Hem d w s) {z} (hz : s z ≠ 0) {i} (hi : w i = 0) : z i = 0 := by
  have := hs.foot hz i
  simp [hi] at this
  exact le_antisymm this.2 this.1

theorem onAxis {i} (hs : D.Hem d w s) (hw : ∀ k, k ≠ i → w k = 0) : s.On i :=
  fun _ hz k hk => hs.off hz (hw k hk)

theorem onPair {i j} (hs : D.Hem d w s)
    (hw : ∀ k, k ≠ i → k ≠ j → w k = 0) : s.OnPair i j :=
  fun _ hz k hi hj => hs.off hz (hw k hi hj)

theorem thin [Nonempty α] (hs : D.Hem d w s) (hw : ∀ i, -(w i).2 = (w i).1) :
    s.Thin :=
  ⟨Classical.ofNonempty, fun i => d.slot (w i).1, fun _ hz i _ =>
    le_antisymm (hs.foot hz i).2 (by simpa only [hw i] using (hs.foot hz i).1)⟩

theorem zero : D.Hem d w 0 :=
  ⟨fun hz => (hz rfl).elim, fun _ => Shift.zero⟩

theorem pour {J : Type*} [Fintype J] {z : J → α → ℤ} {x : J → D.R}
    (hz : ∀ j, d.Footprint w (z j))
    (hx : ∀ j, D.Shift (box ∘ d.room (z j)) (x j)) :
    D.Hem d w (Stencil.pour Finset.univ z x) := by
  refine ⟨?_, fun u => ?_⟩
  · intro u hu
    obtain ⟨j, _, rfl, _⟩ := Stencil.pour_used hu
    exact hz j
  · classical
    rw [Stencil.pour, Finsupp.finsetSum_apply]
    refine Shift.sum (fun j _ => ?_)
    rw [Stencil.single, Finsupp.single_apply]
    split
    · subst u; exact hx j
    · exact Shift.zero

end Hem

theorem Fine.hem [IsOrderedAddMonoid P] {x} (hx : D.Fine w x) (d : Ruler) :
    ∃ s, D.Hem d w s ∧ s.total = x := by
  obtain ⟨J, hJ, hm⟩ := Submodule.mem_span_finite_of_mem_span (hx _ d.pos)
  have hr : Set.range (Subtype.val : J → D.R) = J := Subtype.range_coe
  rw [← hr] at hm
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
  choose t ht he using fun j : J => hJ j.property
  refine ⟨_, Hem.pour (fun j => d.slot_footprint (ht j))
    (fun j => ((he j).smul (c j)).mono (d.around_room _)), ?_⟩
  rwa [Stencil.total_pour]

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
