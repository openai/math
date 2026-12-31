module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys.Extension

/-!
# Reading block cochains on short fans

`G.read J D s` reads the component at face s of a block cochain
on a short fan D (face containing s). It gives zero if the face request
is invalid.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys
noncomputable section

open DC
open scoped Classical

variable {R : Type} [Ring R] {h : ℝ} (G : Germ R h)

def read (J : Set ℕ) (D : ShortFan h) (s : Finset ℕ) :
    G.extend.block J →ₗ[R] G.val D :=
  if ok : Live J s ∧ s ⊆ D.val.face then
    { toFun := fun x => G.evalShort D (Fan.area_le_full.mpr ok.2) (x s ⟨ok.1⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0

variable {J : Set ℕ} {s : Finset ℕ}

lemma read_good (D : ShortFan h) (hs : Live J s) (sub : s ⊆ D.val.face) (x) :
    G.read J D s x = G.evalShort D (Fan.area_le_full.mpr sub) (x s ⟨hs⟩) := by
  rw [read, dite_eq_left (And.intro hs sub)]
  rfl

lemma read_bad (D : ShortFan h) (bad : ¬ (Live J s ∧ s ⊆ D.val.face)) :
    G.read J D s = 0 := dite_eq_right bad

lemma res_read {D F : ShortFan h} (p : D ≤ F) (hs : Live J s) (sub : s ⊆ F.val.face)
    (x) : G.res p (G.read J F s x) = G.read J D s x := by
  rw [G.read_good F hs sub, G.read_good D hs (sub.trans p.1), res_evalShort]

lemma read_p (J) (D) (s) (n x) :
    G.read J D s ((G.extend.block J).p n x) = if n = s.card then G.read J D s x else 0 := by
  by_cases good : Live J s ∧ s ⊆ D.val.face
  · rw [G.read_good D good.1 good.2, G.read_good D good.1 good.2, cell_p]
    split <;> simp
  · simp [G.read_bad D good]

lemma read_d (D : ShortFan h) (hs : Live J s) (sub : s ⊆ D.val.face) (x) :
    G.read J D s ((G.extend.block J).d x) =
      ∑ i ∈ s, Cell.sign s i • G.read J D (s.erase i) x := by
  rw [G.read_good D hs sub, cell_d, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split
  next k =>
    rw [G.read_good D k ((Finset.erase_subset _ _).trans sub), map_zsmul, evalShort_res]
  next k =>
    rw [G.read_bad D (fun p => k p.1), map_zero, LinearMap.zero_apply, smul_zero]

lemma read_ext {x y : G.extend.block J}
    (test : ∀ s, Live J s → ∀ D : ShortFan h, s ⊆ D.val.face →
      G.read J D s x = G.read J D s y) : x = y := by
  funext s hs
  refine G.ext_evalShort _ _ (fun D d => ?_)
  have sub := Fan.area_le_full.mp d
  simpa only [G.read_good D hs.down sub] using test s hs.down D sub

lemma read_project (D : ShortFan h) (hs : Live J s) (sub : s ⊆ D.val.face) (x) :
    G.read J D s ((G.extend.project (.full J)).f x) =
      G.read Set.univ D s x := by
  rw [G.read_good D hs sub, project_apply,
    G.read_good D (show Live Set.univ s from ⟨hs.1,Set.subset_univ _⟩) sub]
  rfl

/-- Construct cochains by specifying all the readings. -/
def record (J : Set ℕ) (f : ∀ D : ShortFan h, Finset ℕ → G.val D)
    (compat : ∀ {D F : ShortFan h} (p : D ≤ F) (s), Live J s → s ⊆ F.val.face →
      G.res p (f F s) = f D s) :
    G.extend.block J :=
  fun s hs => ⟨fun D _ => f D s,
    fun p _ e => compat p s hs.down (Fan.area_le_full.mp e)⟩

lemma read_record (D : ShortFan h) (hs : Live J s) (sub : s ⊆ D.val.face) (f compat) :
    G.read J D s (G.record J f compat) = f D s := by
  rw [G.read_good D hs sub]
  rfl

variable {G} {H : Germ R h}

lemma read_map (f : G.Hom H) (J D s x) :
    H.read J D s ((f.extend.cx (.full J)).f x) =
      f.app D (G.read J D s x) := by
  by_cases good : Live J s ∧ s ⊆ D.val.face
  · rw [H.read_good D good.1 good.2, G.read_good D good.1 good.2, Hom.cx_apply]
    rfl
  · simp [G.read_bad D good, H.read_bad D good]

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys
