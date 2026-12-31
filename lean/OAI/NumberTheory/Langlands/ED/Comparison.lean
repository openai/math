module

public import OAI.NumberTheory.Langlands.ED.PencilBasic
public import OAI.NumberTheory.Langlands.ED.MarkMatrix
import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-! # Comparing families along substitutions -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

variable [Division] {C : Ac}
variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]

/-- A natural isomorphism along a substitution. -/
structure Compares (D : Set (Width d)) (A : Diagram d C)
    (E : Set (Width e)) (B : Diagram e C) (L : Matrix d e GaussRat) : Prop where
  mem : ∀ W ∈ D, W.pull L ∈ E
  iso : A.IsoOn (B.subst L) D

variable {D : Set (Width d)} {E : Set (Width e)} {G : Set (Width f)}
variable {A : Diagram d C} {B : Diagram e C} {X : Diagram f C}
variable {L : Matrix d e GaussRat} {M : Matrix e f GaussRat}

theorem Diagram.IsoOn.subst {B' : Diagram e C} (h : B.IsoOn B' E)
    (hm : ∀ W ∈ D, W.pull L ∈ E) : (B.subst L).IsoOn (B'.subst L) D := by
  obtain ⟨i,hi⟩ := h.exists_iso
  exact .mk (fun W hw => i _ (hm W hw)) (fun _ _ hw hv f => hi _ _ (Division.pull L f))

namespace Compares

theorem app (h : Compares D A E B L) {W} (hw : W ∈ D) :
    Nonempty (IsoA (A W) (B (W.pull L))) :=
  h.iso.app hw

theorem subst (h : ∀ W ∈ D, W.pull L ∈ E) : Compares D (B.subst L) E B L :=
  ⟨h, .refl⟩

theorem mono (h : Compares D A E B L) {D' E'} (s : D' ⊆ D) (t : E ⊆ E') :
    Compares D' A E' B L :=
  ⟨fun W hw => t (h.mem W (s hw)), h.iso.mono s⟩

variable [Division.Laws]
open Division.Laws

theorem refl [DecidableEq d] : Compares D A D A 1 := by
  refine ⟨by simp, .mk (fun W _ => .ofEq (congrArg A (W.pull_one).symm)) ?_⟩
  intro W V _ _ f
  exact A.map_symbols W.pull_one.symm V.pull_one.symm
    (g := Division.pull 1 f) (by rw [symbol_pull, changeVars_id])

theorem trans (h : Compares D A E B L) (k : Compares E B G X M) :
    Compares D A G X (L*M) where
  mem W hw := by rw [W.pull_mul]; exact k.mem _ (h.mem _ hw)
  iso := by
    refine (h.iso.trans (k.iso.subst h.mem)).trans ?_
    refine .mk (fun W _ => .ofEq (congrArg X (W.pull_mul L M).symm)) ?_
    intro W V _ _ f
    exact X.map_symbols (W.pull_mul L M).symm (V.pull_mul L M).symm
      (f := Division.pull M (Division.pull L f)) (g := Division.pull (L*M) f)
      (by simp [symbol_pull, changeVars_changeVars])

theorem id : Compares D A D A (markMatrix id) := by
  classical
  rw [markMatrix_id]
  exact refl

theorem comp {s : d → e} {t : e → f}
    (h : Compares D A E B (markMatrix s)) (k : Compares E B G X (markMatrix t)) :
    Compares D A G X (markMatrix (t ∘ s)) := by
  rw [← markMatrix_mul]
  exact h.trans k

end Compares
end OAI.NumberTheory.Langlands.ED
