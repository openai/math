module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Shuffle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Almost

/-!
# Padding grids, scatter and gather for unary rules
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal


section

variable {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [DecidableEq P]

theorem Apart.whole_insert {g : Finset P} (hg : Apart g) {m : P} (h : Off (whole g) m) :
    whole (Insert.insert m g) = m + whole g := by
  by_cases hm : m ∈ g
  · rw [Finset.insert_eq_of_mem hm]
    have hz := (inf_eq_right.mpr (hg.le_whole hm)).symm.trans h
    rw [hz, zero_add]
  exact Finset.sum_insert hm

end

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {I : ℕ → Type}
variable {x : ℕ} {d : Plan P S I} {g : Mesh I P} {c : Plan P S (Expand g)}

namespace Space

variable [IsOrderedAddMonoid P]
variable {s : Space P S}
variable (ok : s.OK)
include ok

theorem OK.pad_grid {g : Finset P} {d : Twist P S} (hg : Apart g)
    (hp : s.price g ≤ s.bed.w d x) :
    ∃ f, s.Critical x d f ∧ g ⊆ f := by
  classical
  obtain ⟨m, hm, eq⟩ := ok.fresh hg.whole_nonneg (sub_nonneg.mpr hp)
  refine ⟨_, ⟨hg.insert hm.symm, ?_⟩, Finset.subset_insert ..⟩
  rw [← pole_whole, hg.whole_insert hm.symm, map_add, pole_whole, eq, sub_add_cancel]

theorem OK.pad (hg : Nets g) (hp : s.Cheap x d g) :
    ∃ f : Mesh I P, Nets f ∧ s.Exact x d f ∧ ∀ᶠ n in Scale.uf.f, ∀ i, g n i ⊆ f n i := by
  obtain ⟨f, hf⟩ := choose_rows ((hg.and hp).mono fun _ ⟨hg,hp⟩ i ↦ ok.pad_grid (hg i) (hp i))
  exact ⟨f, hf.mono fun _ h i ↦ (h i).1.1, hf.mono fun _ h i ↦ (h i).1.2,
    hf.mono fun _ h i ↦ (h i).2⟩

end Space

variable {X : World P S} {A : System X}
variable {z : A.ambient I} {w : A.ambient (Expand g)}
variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

namespace Gauge.RuleOn

variable {u : Gauge A}
variable (hu : u.Rule)
include hu
variable (ok : A.OK)
include ok

theorem echo {J} {e : Plan P S J} (hd : X.s.Good d) (he : X.s.Good e)
    {C} (hc : X.s.Paths x x d e C) (hz : z ∈ u.val d) :
    ∃ v ∈ u.val e, A.Echo x e C z v := by
  obtain ⟨v, hv, h⟩ := ok.echo_exists hd.high he.high (Space.paths_diag.mp hc) (hu.le hd hz)
  exact ⟨v, hu.closed ok (fun h ↦ h.high) x hd he hc hz hv h, h⟩

theorem scatter_cells (hd : X.s.Good d) (hc : X.s.Good c)
    (hs : X.s.Shuffle x x d c) (hz : z ∈ u.val d) :
    ∃ w ∈ u.val c, A.Echo x c (scatter g) z w :=
  hu.echo ok hd hc hs.scatter_paths hz

theorem gather_cells (hd : X.s.Good d) (hc : X.s.Good c)
    (hs : X.s.Shuffle x x d c) (hg : Nets g) (hp : X.s.Cheap x d g)
    (hw : w ∈ u.val c) :
    ∃ z ∈ u.val d, A.Echo x c (scatter g) z w := by
  obtain ⟨f,hf,hp',sub⟩ := ok.space.pad hg hp
  obtain ⟨z,hz,h⟩ := hu.echo ok hc hd (hs.gather_paths hf hp') hw
  exact ⟨z,hz,h.to_scatter hs sub⟩

end Gauge.RuleOn

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
