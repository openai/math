module

public import OAI.NumberTheory.Langlands.AG.PerfectionLocal

/-!
# Test-perfect image classifiers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {Z W : Space k} (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

/-- Condition on perfect field points. -/
structure Weather (X : Space k) where
  fine {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p] :
    X (CommAlgCat.of k K) → Prop

variable {p}

def Weather.pull (H : Weather p X) (f : Y ⟶ X) : Weather p Y :=
  ⟨fun x => H.fine (f.app x)⟩

def Weather.Fair (H : Weather p X) (f : Y ⟶ X) : Prop :=
  ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    (x : Y (CommAlgCat.of k K)), H.fine (f.app x)

/-- Corepresents this condition on perfect local sheaf probes. -/
structure Glass (H : Weather p X) (f : Y ⟶ X) : Prop where
  fair : H.Fair f
  ext {Z : Space k} [Zariski Z] [PerfectLocal p Z] {u v : Z ⟶ Y} : u ≫ f = v ≫ f → u = v
  lift {Z : Space k} [Zariski Z] [PerfectLocal p Z] (u : Z ⟶ X) : H.Fair u → ∃ v, v ≫ f = u

variable {H : Weather p X} {f : Y ⟶ X}

namespace Glass

lemma base (h : Glass H f) {j : W ⟶ Z} {g : Z ⟶ X} {i : W ⟶ Y}
    (s : IsPullback i j f g) : Glass (H.pull g) j where
  fair x := show H.fine ((j ≫ g).app x) by rw [← s.w]; exact h.fair _
  ext e := s.hom_ext (h.ext (by rw [Category.assoc,Category.assoc,s.w,
      ← Category.assoc,e,Category.assoc])) e
  lift u hu := by
    obtain ⟨v,hv⟩ := h.lift (u ≫ g) hu
    obtain ⟨w,_,hw⟩ := s.exists_lift v u hv
    exact ⟨w,hw⟩

end OAI.NumberTheory.Langlands.AG.Glass
