module

public import OAI.NumberTheory.Langlands.AG.GrassExpansion
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.Chern
import OAI.NumberTheory.Langlands.AG.Op.Projective
import OAI.NumberTheory.Langlands.AG.GrassInd
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# Grassmann expansion

Base case by Lagrange on projective bundles, induction by incidence.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {X : Space k} {M : QC X} {ι : Type}

lemma Slices.proj_iso {k : Type} [CommRing k] {X : Space k} {M : QC X} {ι : Type}
    [Subsingleton ι] (s : Slices M ι) (i : ι) : IsIso (s.proj i) := by
  let : Unique ι := { default := i, uniq := fun _ => Subsingleton.elim .. }
  exact QC.isIso_of_app_bijective _ fun _ x =>
    (Equiv.piUnique (fun j => (s.line j).obj x)).bijective.comp (s.bijective x)

variable [ChernAPI k]

private abbrev single (i : ι) : Pieces ι 1 := ⟨{i},by simp⟩

lemma Slices.hyperplane_single (s : Slices M ι) (i : ι) :
    A.pull (s.grass ⟨{i},by simp⟩) (hyperplane M) = chern (s.line i) 1 := by
  have r := (Grass.hasRank_Q M 1).isBundle
  let j : (single i).val := ⟨i,Finset.mem_singleton_self _⟩
  have := (s.out (single i)).proj_iso j
  rw [hyperplane, ← chern_pull r]
  exact chern_iso (r.pull _) (asIso ((s.out (single i)).proj j)) _

private lemma bijective : Function.Bijective (single (ι := ι)) := by
  refine ⟨fun i j h => Finset.singleton_injective (congrArg Subtype.val h), ?_⟩
  intro I
  obtain ⟨i,e⟩ := Finset.card_eq_one.mp I.2
  exact ⟨i,Subtype.ext e.symm⟩

variable (k) [ProperCancel (Space k)] [ProjChowAPI k] [FlatBasic k]

theorem GrassExpansion.api : GrassExpansionAPI k := by
  apply GrassExpansion.induction
  intro X M ι _ _ K _ φ s z hz hr
  have he := (projLaw s.hasRank).expansion (φ := φ) (s := fun i => s.grass (single i))
    (e := fun _ => rfl) hz.2 (fun i => by rw [s.hyperplane_single]; exact hz.1 i)
  refine he.reindex (Equiv.ofBijective single bijective) (fun _ => rfl) ?_
  intro i
  have e : ({i} : Finset ι)ᶜ = Finset.univ.erase i := by ext; simp
  simp [single,stripe,e]

end OAI.NumberTheory.Langlands.AG
