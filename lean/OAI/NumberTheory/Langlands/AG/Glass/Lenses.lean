module

public import OAI.NumberTheory.Langlands.AG.Glass
public import OAI.NumberTheory.Langlands.AG.Space.Lift

/-!
# Composites through an intermediate weather
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {Z W : Space k} (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

namespace Glass
variable {p} {H H' : Weather p X} {D : Weather p Y} {f : Y ⟶ X} {g : Z ⟶ Y}

lemma compound (hf : Glass H f) (hg : Glass D g)
    (e : ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
      (y : Y (CommAlgCat.of k K)), D.fine y ↔ H'.fine (f.app y))
    (l : ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
      (x : X (CommAlgCat.of k K)), H'.fine x → H.fine x) :
    Glass H' (g ≫ f) where
  fair x := (e _).mp (hg.fair x)
  ext t := hg.ext (hf.ext (by rw [Category.assoc,Category.assoc,t]))
  lift u hu := by
    obtain ⟨v,rfl⟩ := hf.lift u (fun x => l _ (hu x))
    obtain ⟨w,rfl⟩ := hg.lift v (fun x => (e _).mpr (hu x))
    exact ⟨_,(Category.assoc ..).symm⟩

lemma perfected (hf : Glass H f) : Glass H (perfection.proj p Y ≫ f) where
  fair _ := hf.fair _
  ext {Z} _ _ _ _ t :=
    have : IsPerfect p Z := PerfectLocal.isPerfect p
    perfection.hom_ext p (hf.ext (by rw [Category.assoc,Category.assoc,t]))
  lift {Z} _ _ u h := by
    obtain ⟨v,rfl⟩ := hf.lift u h
    have : IsPerfect p Z := PerfectLocal.isPerfect p
    exact ⟨_,perfection.homLift_proj_assoc p v f⟩

end OAI.NumberTheory.Langlands.AG.Glass
