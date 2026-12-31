module

public import OAI.NumberTheory.Langlands.AG.HigherAPI
public import OAI.NumberTheory.Langlands.AG.QC.Twist
public import OAI.NumberTheory.Langlands.AG.QC.TensorExact
public import OAI.NumberTheory.Langlands.AG.ExactBasic
import OAI.NumberTheory.Langlands.AG.ExactAPI
import OAI.NumberTheory.Langlands.AG.QC.Vanish
public import Mathlib.Data.Int.Interval

/-!
# High vanishing tools
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space QC Filter

variable {k : Type} [CommRing k] {X Y : Space k} {M N T : QC X} {f : X ⟶ Y}

lemma SEPair.twist [IsScheme X] {u : M ⟶ N} {v : N ⟶ T}
    (h : SEPair u v) (L : Line X) (n : ℤ) :
    SEPair (tensorHom u (𝟙 (L.pow n).sheaf)) (tensorHom v (𝟙 (L.pow n).sheaf)) := by
  have := (L.pow n).isLine.isBundle.isFlat.tensorRight_leftExact
  exact h.map (tensorRight _)

namespace SerreProof

lemma finite_line (L : Line X) : L.sheaf.IsFinite :=
  fun _ x => (L.isLine x).finite

lemma finite_twist (hm : M.IsFinite) (L : Line X) (n : ℤ) : (M.twist L n).IsFinite :=
  hm.tensor (finite_line _)

def rotate (M N T : QC X) : (M.tensor N).tensor T ≅ (M.tensor T).tensor N :=
  tensorAssoc .. ≪≫ tensorIso (Iso.refl M) (tensorComm _ _) ≪≫ (tensorAssoc ..).symm

def swapTwist (M : QC X) (L L' : Line X) (n m : ℤ) :
    (M.twist L n).twist L' m ≅ (M.twist L' m).twist L n :=
  rotate ..

def twIso (e : M ≅ N) (L : Line X) (n : ℤ) : M.twist L n ≅ N.twist L n :=
  tensorIso e (Iso.refl _)

lemma high_of_residues {P : ℤ → Prop} {d : ℤ} (hd : 0 < d)
    (h : ∀ i ∈ Finset.Ico 0 d, ∀ᶠ n in atTop, P (i + d*n)) :
    ∀ᶠ n in atTop, P n := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((eventually_all_finset _).mpr h)
  filter_upwards [eventually_ge_atTop (a*d)] with n hn
  rw [← Int.emod_add_mul_ediv n d]
  exact ha _ ((Int.le_ediv_iff_mul_le hd).mpr hn) _
    (Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩)

/-- Vanishing property for all finite modules. -/
def High (f : X ⟶ Y) (L : Line X) : Prop :=
  ∀ M : QC X, M.IsFinite → ∀ᶠ n in atTop, (M.twist L n).AcyclicOver f

lemma High.of_pow {L : Line X} {d : ℤ} (hd : 0 < d)
    (h : High f (L.pow d)) : High f L := by
  intro M hm
  refine high_of_residues hd (fun i _ => ?_)
  filter_upwards [h _ (finite_twist hm L i)] with n hn
  exact hn.of_iso ((M.twistAddIso ..).symm ≪≫
    tensorIso (Iso.refl _) (L.powMulIso _ _).symm)

variable [HigherAPI] [QcSepScheme X] [QcSepScheme Y]

lemma eventually_acyclic_all {α β : Type*} {l : Filter α} {P : β → Prop} {M : α → β → QC X}
    (h : ∀ i, ∀ᶠ n in l, ∀ m, P m → IsZero ((rpush f (i+1)).obj (M n m))) :
    ∀ᶠ n in l, ∀ m, P m → (M n m).AcyclicOver f := by
  obtain ⟨d,hd⟩ := HigherAPI.cd f
  have : ∀ᶠ n in l, ∀ i ∈ Finset.range d, ∀ m, P m → IsZero ((rpush f (i+1)).obj (M n m)) :=
    (eventually_all_finset _).mpr fun i _ => h i
  filter_upwards [this] with n hn m hm i
  rcases lt_or_ge i d with hi | hi
  · exact hn i (Finset.mem_range.mpr hi) m hm
  · exact hd _ (by omega) _

lemma eventually_acyclic {α : Type*} {l : Filter α} {M : α → QC X}
    (h : ∀ i, ∀ᶠ n in l, IsZero ((rpush f (i+1)).obj (M n))) :
    ∀ᶠ n in l, (M n).AcyclicOver f := by
  simpa using eventually_acyclic_all (l := l) (P := fun _ : Unit => True)
    (M := fun n _ => M n) (f := f) (by simpa)

end SerreProof
end OAI.NumberTheory.Langlands.AG
