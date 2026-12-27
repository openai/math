module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Purity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.UrnOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpsPatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.KilnGlueImpl

/-!
# Gluing and purity
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {R : Realization} [R.World] {α β I : Type} [Finite I] [LinearOrder I]
    {b : Budget α} {A : α → AxBlock ℝ I} {w : α → Wrd I}

variable {v : α → Wrd I} {P : Panel b I}
variable {u : Urn R b A w} {t : Urn R b A v} {k : Letter → ℝ}
variable {κ : Type*} [Finite κ]

/-- Paints can be tested after finite partition. -/
lemma Paints.of_patch {V : Set I} {hp : P.Safe} {f : BrushAll V w v}
    (a : OpenOn R A P V) (col : α → κ)
    (h : ∀ j, ∃ u' t' hp', u.Pulls (fiberIn col j) .rfl u' ∧
      t.Pulls (fiberIn col j) .rfl t' ∧
      u'.Paints t' (P := P.pull (fiberIn col j) .rfl) hp' (fun i => f i.val)) :
    u.Paints t hp f := by
  exact Paints.of_patch_impl a col h

lemma Pure.patch (hw : WrdCtrl b.u w) (col : α → κ)
    (u' : ∀ j, Urn R (b.comp (fiberIn col j)) (A ∘ fiberIn col j) (w ∘ fiberIn col j))
    (h : ∀ j, (u' j).Pure k) :
    ∃ x : Urn R b A w, x.Pure k ∧ ∀ j, x.Pulls (fiberIn col j) .rfl (u' j) := by
  exact Pure.patch_impl hw col u' h

lemma Pure.of_cover (R : Realization) [R.World] (hw : WrdCtrl b.u w)
    (g : κ → Set α) (cov : ∀ i, ∃ j, i ∈ g j)
    (h : ∀ j, ∃ x : Urn R (b.comp (Subtype.val : g j → α))
      (A ∘ Subtype.val) (w ∘ Subtype.val), x.Pure k) :
    ∃ x : Urn R b A w, x.Pure k := by
  exact Pure.of_cover_impl R hw g cov h

lemma Pure.exists_empty [IsEmpty α] (R : Realization) [R.World]
    (A : α → AxBlock ℝ I) (hw : WrdCtrl b.u w) (k : Letter → ℝ) :
    ∃ x : Urn R b A w, x.Pure k :=
  Pure.of_cover R hw (κ := Empty) (fun _ => Set.univ) (by simp) (fun j => nomatch j)

lemma Pure.bleach (h : u.Pure k) (x : I) {c} (hc : Lin b.u c)
    {s : Cut (Ctrl b.u ℝ)} (hs : Slate c s.val) :
    ∃ t, Urn.Pure t k ∧ u.Bleaches x c s t := by
  exact Pure.bleach_impl h x hc hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn
