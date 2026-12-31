module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rendered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strong
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Exhibits
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Choir
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Lighthouse

/-!
# Court and axes

The stage data used for Crown, common to all trials on that stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio CMP Local

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Court (S : Stage K) where
  ready : S.Ready
  chord : ∀ U, (S.F U).Chord
  strong : Armor.Strong S
  B : Album S.nominal
  affix : Affix S.F B
  illustrated : affix.Illustrated
  sky : B.Sky
  checked : B.Checked S.b
  benchmark : ∀ p : ℕ, p.Prime → B.Benchmark p
  G : ℕ → Globe
  works : ∀ i, (G i).Works
  C : Carillon S.spools (tack K) G
  L : Chimes C
  reachable : L.Reachable S.bed.Wide
  lighthouse : Lighthouse S L

/-- Active axes, observers (allow equality), scratch pair. -/
structure Axes (b : ℕ → ℝ) where
  J : Finset ℕ
  card : J.card = 4
  wide : ∀ i ∈ J, b i = 1
  x : ℕ
  y : ℕ
  hx : x ∈ J
  hy : y ∈ J
  u : ℕ
  z : ℕ
  hu : u ∉ J
  hz : z ∉ J
  bu : b u = 1
  bz : b z = 1
  ne : u ≠ z

namespace Axes
variable {b : ℕ → ℝ} (a : Axes b)

theorem other {i} (hi : i ∈ a.J) :
    ∃ j ∈ a.J, i ≠ j ∧ b j = 1 := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (a.J.erase i).card by
    rw [Finset.card_erase_of_mem hi, a.card]; decide)
  obtain ⟨ne, hj⟩ := Finset.mem_erase.mp hj
  exact ⟨j, hj, ne.symm, a.wide _ hj⟩

theorem pick (h : Studio.Rendered b) {x y : ℕ} (hx : b x = 1) (hy : b y = 1) :
    ∃ a : Axes b, a.x = x ∧ a.y = y := by
  have I := h.one
  obtain ⟨D, hD, card⟩ := I.exists_subset_card_eq 4
  let P : Finset ℕ := {x, y}
  have low : P.card ≤ 4 :=
    Finset.card_insert_le x {y} |>.trans (by simp)
  have high : 4 ≤ (P ∪ D).card :=
    card ▸ Finset.card_le_card Finset.subset_union_right
  obtain ⟨J, inside, outside, num⟩ := Finset.exists_subsuperset_card_eq
    Finset.subset_union_left low high
  have wide (i) (hi : i ∈ J) : b i = 1 := by
    rcases Finset.mem_union.mp (outside hi) with hp | hd
    · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      exact hp.elim (fun e ↦ e ▸ hx) (fun e ↦ e ▸ hy)
    · exact hD hd
  obtain ⟨u, bu, hu⟩ := I.exists_notMem_finset J
  obtain ⟨z, bz, hz⟩ := I.exists_notMem_finset (insert u J)
  rw [Finset.mem_insert, not_or] at hz
  exact ⟨⟨J, num, wide, x, y, inside (by simp [P]), inside (by simp [P]),
    u, z, hu, hz.2, bu, bz, Ne.symm hz.1⟩, rfl, rfl⟩

theorem nonempty (h : Studio.Rendered b) : Nonempty (Axes b) := by
  obtain ⟨_, hx⟩ := h.one.nonempty
  obtain ⟨a, _⟩ := pick h hx hx
  exact ⟨a⟩

end Axes

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
