module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Fine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Fly
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardBasic

/-!
# Fine driver supply
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script
open Filter
open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

theorem Ruler.exists_center
    {α P : Type} [Fintype α] [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
    (d : Ruler) {p : α → P} (hp : ∀ i, 0 ≤ width (p i)) {z} (hz : z ∈ d.foot p) :
    ∃ t, Inside t (cover ∘ p) ∧ d.cube z ≤ around (P := P) t d.δ := by
  rw [d.mem_foot] at hz
  refine ⟨fun i => max (-(cover (p i)).2) (d.tick (z i)), fun i =>
    ⟨max_le (neg_le_iff_add_nonneg.mpr ((hp i).trans (width_le_cover _)))
      (d.le_slot.mp (hz i).2), neg_le.mpr (le_max_left ..)⟩, fun i => ?_⟩
  have h := d.slot_lt.mp (lt_add_of_le_of_pos (hz i).1 zero_lt_one)
  rw [d.tick_succ, add_comm] at h
  rw [cube, span, around, tick_succ, box_le_box]
  exact ⟨add_le_add (le_max_right ..) le_rfl,
    neg_le_sub_iff_le_add.mpr (max_le h.le (le_add_of_nonneg_left d.pos.le))⟩

namespace Desk

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b} [Fintype α] [Measured C] [IsOrderedAddMonoid P]
  [AddCommGroup V] [Module Torsion.P V] {h : V → ℝ}
  (hb : b.Valid h) {p : α → P}

include hb

theorem ev_grains {d : Ruler} {ρ : Rate} (hg : d.Good ρ p)
    (hp : ∀ i, 0 ≤ width (p i))
    {x : b.Sample} (hx : ρ.Within p x) :
    ∀ᶠ F in D.pilot, F x ∈ D.grains (cover ∘ p) d.δ := by
  filter_upwards [fly (D := D) hb.rect hg hx] with F hF
  obtain ⟨y, hy, e, _⟩ := hF
  rw [← e]
  refine Submodule.sum_mem _ fun z _ => ?_
  obtain ⟨t, ht, htz⟩ := d.exists_center hp z.property
  exact Submodule.subset_span ⟨t, ht, (hy z).mono htz⟩

omit [Fintype α] [Measured C] [IsOrderedAddMonoid P] [AddCommGroup V] [Module Torsion.P V] hb in
theorem mul_grains_neutral {δ : ℝ} {r z : D.R} {w} (hr : r ∈ D.grains w δ)
    (hz : D.Shift 0 z) : r * z ∈ D.grains w δ := by
  have ha : around (P := P) (α := α) 0 0 = 0 := by
    funext i
    simp [around]
    exact map_zero _
  have hz' : z ∈ D.grains 0 0 :=
    Submodule.subset_span ⟨0, fun _ => by simp; exact le_rfl, by rwa [ha]⟩
  simpa only [add_zero] using mul_grains hr hz'

theorem fine_of_width_zero {r : D.R} (hr : D.Shift p r) (hp : ∀ i, width (p i) = 0) :
    D.Fine (cover ∘ p) r := by
  intro δ hδ
  let d : Ruler := ⟨δ, hδ⟩
  obtain ⟨ρ, hg⟩ := d.exists_good (fun _ : Unit => p)
  choose x hx hn using fun ε => hb.rect.exists_ne (p := p + fun _ => strip (ρ.step ε)) fun i =>
    by simpa [hp] using ρ.pos ε
  have hw : ρ.Within p x := hx
  obtain ⟨F, ⟨hi, hs⟩, hg⟩ :=
    (((D.frequently_inj hw.trial hn).and_eventually (D.ev_shift hw.trial)).and_eventually
      (ev_grains hb (hg ()) (fun i => (hp i).ge) hw)).exists
  obtain ⟨u, he, hu⟩ := exists_unit hb hs hi hp
  rw [← he] at hg
  simpa using mul_grains_neutral hg (show D.Shift 0 (↑(u⁻¹) * r) by simpa using hu.mul hr)

variable {l : Lens V}

/-- Find an opening actor tuple at any fineness. -/
theorem exists_grains (i : α) (hl : l.Valid) (hn : 0 ≤ l.cost h)
    {δ : ℝ} (hδ : 0 < δ) :
    let q := axial i (strip (l.cost h) : P)
    ∃ a : l.Index → D.R, D.Opens (b.line i l) q a ∧
      (∃ j, D.Inj (a (.inl j))) ∧
      (∀ t, a t ∈ D.grains (cover ∘ q) δ) := by
  intro q
  let wire (ε : ℝ) := q + fun _ => strip ε
  obtain ⟨j, hj⟩ : ∃ j, ∀ ε, 0 < ε → ∃ z ∈ b.lineAt i l (wire ε), z (.inl j) ≠ 0 := by
    by_contra! hh
    choose e he hz using hh
    let ε := min (e false) (e true)
    obtain ⟨z, hz', j, hj⟩ := hb.exists_mem_lineAt hl
      (i := i) (p := wire ε) (by
        change 0 < vol (q + _ - q)
        rw [add_sub_cancel_left, vol_pos_iff]
        exact fun _ => by rw [width_strip]; exact lt_min (he _) (he _))
    have hle : ε ≤ e j := by cases j; exact min_le_left ..; exact min_le_right ..
    exact hj (hz j _ (hb.lineAt_mono i hl (add_le_add le_rfl fun _ => strip_mono hle) hz'))
  obtain ⟨ρ, hg⟩ := Ruler.exists_good ⟨δ, hδ⟩ (fun _ : Unit => q)
  choose x hx hn' using fun ε => hj _ (ρ.pos ε)
  have hw t : ρ.Within q (fun ε => x ε t) := fun ε => b.wire_of_mem_lineAt (hx ε) t
  have hp k : 0 ≤ width (q k) := by
    rcases eq_or_ne k i with rfl | hk
    · simpa [q] using hn
    · simp [q, hk]
  have ev : ∀ᶠ F in D.pilot,
      let a := fun t => F (fun ε => x ε t)
      (∀ t, D.Shift q (a t)) ∧ D.OnLine i l a ∧
      (∀ t, a t ∈ D.grains (cover ∘ q) δ) :=
    (eventually_all.mpr fun t => D.ev_shift (hw t).trial).and
      ((D.ev_line hl (fun t => (hw t).trial) (fun ε => ⟨_, hx ε⟩)).and
        (eventually_all.mpr fun t => ev_grains hb (hg ()) hp (hw t)))
  obtain ⟨F, hi, hs, hl', hg⟩ :=
    ((D.frequently_inj (hw (.inl j)).trial hn').and_eventually ev).exists
  exact ⟨_, opens hb hl hs hl' (.of_one (.inl j) hi), ⟨j, hi⟩, hg⟩

theorem exists_opens (i : α) (hl : l.Valid) (hn : 0 ≤ l.cost h) :
    ∃ a : l.Index → D.R, D.Opens (b.line i l) (axial i (strip (l.cost h))) a ∧
      ∃ j, D.Inj (a (.inl j)) :=
  let ⟨a, ha, hi, _⟩ := D.exists_grains hb i hl hn one_pos
  ⟨a, ha, hi⟩

theorem fine_of_line {i : α} (hl : l.Valid) (hn : 0 ≤ l.cost h)
    {a : l.Index → D.R} (hs : ∀ t, D.Shift (axial i (strip (l.cost h))) (a t))
    (ha : D.OnLine i l a) (t) :
    D.Fine (cover ∘ axial i (strip (l.cost h) : P)) (a t) := by
  intro δ hδ
  obtain ⟨c, hc, _, hg⟩ := D.exists_grains hb i hl hn hδ
  obtain ⟨z, hz, he⟩ := hc.factor hs ha
  rw [sub_self] at hz
  rw [← he]
  exact mul_grains_neutral (hg t) hz

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
