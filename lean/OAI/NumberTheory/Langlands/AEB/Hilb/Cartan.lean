module

public import OAI.NumberTheory.Langlands.AEB.Hilb.Arena
import OAI.NumberTheory.Langlands.AEB.Hilb.LocalCompact
import OAI.NumberTheory.Langlands.RCLike

/-!
# Maximal compacts in the archimedean group
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AEB.Hilb

open Langlands

open Langlands.MGL _root_.NumberField

variable {n : ℕ} {F : Type} [Field F] [NumberField F]


def cartan : Subgroup (ArchGL n F) := Subgroup.pi Set.univ (fun _ => maxK _ _)

lemma mem_cartan {g : ArchGL n F} :
    g ∈ cartan ↔ ∀ v, g v ∈ maxK n v.Comp := by
  simp [cartan, Subgroup.mem_pi]

lemma compact_cartan : IsCompact (cartan (n := n) (F := F) : Set (ArchGL n F)) :=
  isCompact_univ_pi (fun v => isCompact_maxK n v.Comp)

private lemma single_cartan [DecidableEq (InfinitePlace F)]
    (v : InfinitePlace F) {g : MGL n v.Comp} (hg : g ∈ maxK n v.Comp) :
    (Pi.mulSingle v g : ArchGL n F) ∈ cartan := by
  refine mem_cartan.mpr fun w => ?_
  by_cases e : w = v
  · subst w; simpa
  · rw [Pi.mulSingle_eq_of_ne e]; exact (maxK _ _).one_mem

lemma maximal_cartan (H : Subgroup (ArchGL n F))
    (hH : IsCompact (H : Set (ArchGL n F))) (h : cartan ≤ H) :
    H ≤ cartan := by
  classical
  intro g hg
  refine mem_cartan.mpr fun v => ?_
  let J := H.map (Pi.evalMonoidHom _ v)
  let := archRCLike v.Comp
  refine (local_compact J (hH.image (continuous_apply v))).2 ?_ ⟨g, hg, rfl⟩
  exact fun z hz => ⟨_, h (single_cartan v hz), by simp⟩

lemma standard_of_maximal (K : Subgroup (ArchGL n F))
    (hc : IsCompact (K : Set (ArchGL n F)))
    (mx : ∀ H : Subgroup (ArchGL n F), IsCompact (H : Set (ArchGL n F)) → K ≤ H → H ≤ K) :
    Standard K := by
  have conj (v : InfinitePlace F) : ∃ a, ∀ g ∈ K, a * g v * a⁻¹ ∈ maxK n v.Comp := by
    let := archRCLike v.Comp
    obtain ⟨a, ha⟩ := (local_compact (K.map (Pi.evalMonoidHom _ v))
      (hc.image (continuous_apply v))).1
    exact ⟨a, fun g hg => ha _ ⟨g, hg, rfl⟩⟩
  choose a ha using conj
  let H := cartan.comap (MulAut.conj a).toMonoidHom
  have cp : IsCompact (H : Set (ArchGL n F)) :=
    ((Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)).isCompact_preimage.mpr
      compact_cartan
  have le : K ≤ H := fun g hg => (mem_cartan (g := a * g * a⁻¹)).mpr fun v => ha v g hg
  exact ⟨a, fun g => ⟨fun hg v => ha v g hg, fun hg => mx H cp le
    ((mem_cartan (g := a * g * a⁻¹)).mpr hg)⟩⟩

lemma Standard.generation {K : Subgroup (ArchGL n F)} (h : Standard K)
    (H : Subgroup (ArchGL n F)) (le : K ≤ H) (op : IsOpen (H : Set (ArchGL n F)))
    (g : ArchGL n F) : g ∈ H := by
  classical
  obtain ⟨a, ha⟩ := h
  let H' := H.comap (MulAut.conj a⁻¹).toMonoidHom
  have hon : IsOpen (H' : Set (ArchGL n F)) :=
    op.preimage ((continuous_const.mul continuous_id').mul continuous_const)
  have i : cartan ≤ H' := by
    intro x hx
    refine le ((ha (a⁻¹ * x * (a⁻¹)⁻¹)).mpr ?_)
    apply mem_cartan.mp
    simpa [mul_assoc] using hx
  have htop : Subgroup.pi Set.univ (fun _ => ⊤) ≤ H' := by
    refine Subgroup.pi_le_iff.mpr fun v => ?_
    rw [Subgroup.map_le_iff_le_comap]
    let := archRCLike v.Comp
    exact fun x _ => local_generation _ (fun _ hy => i (single_cartan v hy))
      (hon.preimage (continuous_mulSingle v)) x
  have hv : a * g * a⁻¹ ∈ H' := htop (Subgroup.mem_pi _ |>.mpr (by simp))
  change a⁻¹ * _ * (a⁻¹)⁻¹ ∈ H at hv
  simpa [mul_assoc] using hv

end OAI.NumberTheory.Langlands.AEB.Hilb
