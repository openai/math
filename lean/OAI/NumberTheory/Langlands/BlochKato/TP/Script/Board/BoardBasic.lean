module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Passing from local to global lanes on a Board
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board

open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  (b : Board C α P V)

variable {i : α} {l : Lens V} {p : α → P}

theorem col_zero (i l p) : b.col i l p 0 := by
  change bipro.tuple (fun _ => 0) ∈ _
  rw [bipro.tuple_zero]
  exact Sb.zero_mem _

theorem zero_mem_lineAt (i l p) : 0 ∈ b.lineAt i l p :=
  ⟨0, b.col_zero .., fun _ => map_zero _⟩

theorem line_zero (i l) : b.line i l 0 := ⟨0, b.zero_mem_lineAt ..⟩

theorem wire_of_mem_lineAt {z} (hz : z ∈ b.lineAt i l p) (j) : z j ∈ b.grid.wire p :=
  let ⟨_, _, hx⟩ := hz
  ⟨_, hx j⟩

@[simp] theorem incl_mem_lineAt {x} :
    (fun j => b.grid.incl p (x j)) ∈ b.lineAt i l p ↔ b.col i l p x := by
  refine ⟨?_, fun hx => ⟨x, hx, fun _ => rfl⟩⟩
  rintro ⟨y, hy, he⟩
  exact (show y = x from funext fun j => b.grid.incl_injective _ (he j)) ▸ hy

theorem line_of_col {x} (hx : b.col i l p x) :
    b.line i l (fun j => b.grid.incl p (x j)) :=
  ⟨p, b.incl_mem_lineAt.mpr hx⟩

namespace Valid
variable [Scalar C] [Measured C] [Division] [TorsionData]
  [Module ℝ P] [Poles P] [AddCommGroup V] [Module Torsion.P V]

variable {b} {h : V → ℝ} (hb : b.Valid h)
include hb

theorem line_incl (hl : l.Valid) {x} :
    b.line i l (fun j => b.grid.incl p (x j)) ↔ b.col i l p x := by
  refine ⟨?_, b.line_of_col⟩
  rintro ⟨q, y, hy, he⟩
  have h : p ≤ p ⊔ q := le_sup_left
  have h' : q ≤ p ⊔ q := le_sup_right
  rw [← hb.col_inc _ _ hl h]
  have e : (fun j => b.grid.inc h (x j)) = (fun j => b.grid.inc h' (y j)) :=
    funext fun j => b.grid.incl_injective _ (by
      rw [b.grid.incl_inc, b.grid.incl_inc]
      exact (he j).symm)
  rw [e]
  exact (hb.col_inc _ _ hl h' _).mpr hy

theorem mem_lineAt_iff (hl : l.Valid) {z} :
    z ∈ b.lineAt i l p ↔ (∀ j, z j ∈ b.grid.wire p) ∧ b.line i l z := by
  refine ⟨fun hz => ⟨b.wire_of_mem_lineAt hz, p, hz⟩, ?_⟩
  rintro ⟨hw, hz⟩
  obtain ⟨x, hx⟩ := Classical.skolem.mp hw
  refine ⟨x, (hb.line_incl hl).mp ?_, hx⟩
  exact (show (fun j => b.grid.incl p (x j)) = z from funext hx).symm ▸ hz

theorem lineAt_mono (i) (hl : l.Valid) : Monotone (b.lineAt i l) := by
  intro p q hpq z hz
  exact (hb.mem_lineAt_iff hl).mpr ⟨fun _ => b.grid.wire_mono hpq (b.wire_of_mem_lineAt hz _), p, hz⟩

theorem line_trace (i) (hl : l.Valid) (hp : 2 * l.cost h < width (p i))
    {x} (hx : x ∈ b.grid.wire p) :
    ∃ y : Bool → l.Index → b.grid.Space, (∀ j, y j ∈ b.lineAt i l p) ∧
      (∑ j, y j (.inl j)) = x := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, hy, e⟩ := hb.trace i l hl p hp x
  exact ⟨fun j k => b.grid.incl p (y j k), fun j => b.incl_mem_lineAt.mpr (hy j),
    by rw [← map_sum, e]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ls : ι → Lens V}

theorem line_vanish (i) (hs : ∀ j, (ls j).Valid) : VanishLaw (b.line i) ls := by
  intro c hc u hu
  obtain ⟨p, x, hx⟩ := b.grid.exists_incl_pi u
  have he : u = (fun s => b.grid.incl p (x s)) := (funext hx).symm
  subst u
  have hcol : ColumnSlices (fun l => b.col i l p) ls x :=
    fun j s => (hb.line_incl (hs _)).mp (hu j s)
  simp_rw [← Grid.incl_smul, ← map_sum, hb.vanish i p ls hs c hc x hcol, map_zero]

theorem line_hit (i) (hs : ∀ j, (ls j).Valid) (hl : l.Valid) : HitLaw (b.line i) ls l := by
  intro c hc u hu
  obtain ⟨p, x, hx⟩ := b.grid.exists_incl_pi u
  have he : u = (fun s => b.grid.incl p (x s)) := (funext hx).symm
  subst u
  have hcol : ColumnSlices (fun l => b.col i l p) ls x :=
    fun j s => (hb.line_incl (hs _)).mp (hu j s)
  simp_rw [← Grid.incl_smul, ← map_sum]
  exact b.line_of_col (hb.hit i p ls hs _ hl c hc x hcol)

theorem exists_mem_lineAt (hl : l.Valid)
    (hp : 0 < vol (p - axial i (strip (l.cost h)))) :
    ∃ z ∈ b.lineAt i l p, ∃ j, z (.inl j) ≠ 0 := by
  by_contra! h
  have : b.lane i l p = ⊥ := by
    apply bot_unique
    intro t ht
    let x := fun j => bipro.proj (fun _ : l.Index => b.grid.obj p) j t
    have he : bipro.tuple x = t := bipro.tuple_eta _
    have hx : b.col i l p x := by rwa [col, he]
    have hx' : x = 0 := hb.detect i l hl p x hx
      (fun j => Grid.incl_eq_zero.mp (h _ (b.incl_mem_lineAt.mpr hx) j))
    rw [← he, hx']
    exact bipro.tuple_zero _
  rw [← hb.rank _ _ hl, this, (len C).sb_bot] at hp
  exact lt_irrefl _ hp

end Valid
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board
