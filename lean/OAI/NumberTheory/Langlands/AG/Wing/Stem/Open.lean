module

public import OAI.NumberTheory.Langlands.AG.Wing.Clean
public import OAI.NumberTheory.Langlands.AG.Wing.Chart
public import OAI.NumberTheory.Langlands.AG.Rose.BlowupBase
public import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Charts on the petals -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Wing
open QC

variable {k : Type} [CommRing k] {X Y Z : Space k} {ι : Type}
open Space

namespace Stem

variable (u : Stem X ι)

def base (i : Y ⟶ X) : (u.pull i).S ⟶ u.S := Rose.base (freeLift u.x) i

lemma base_pb (i : Y ⟶ X) : IsPullback (u.base i) (u.pull i).s u.s i :=
  Rose.base_isPullback (freeLift u.x) i

lemma stamp_base (i : Y ⟶ X) :
    u.stamp.pull (u.base i) = (u.pull i).stamp := rfl

lemma base_iso (i : Y ⟶ X) (h : Set.range (ptMap i) ⊆ u.ideal.good) :
    IsIso (u.pull i).s :=
  Rose.isIso_of_top _ ((u.ideal.pull_eq_top i).mpr h)

namespace Clean

variable {u} {d : ℕ} (h : u.Clean d)
include h

lemma plainC : Plain u.C (d-Nat.card ι) := by
  obtain ⟨U,i,c,hi,hc,B,g,⟨I,hI,hcard,j,hj⟩,hg⟩ := h.chart
  let x := AffSpace.lift g (fun j => (u.x j).pull i)
  let y := AffSpace.lift (𝟙 B) (fun _ : ι => 0)
  suffices e : IsPullback c (c ≫ g) x y from
    ⟨I,hI,hcard,_,(hg.base e).comp hj⟩

  have := hi.mono
  apply IsPullback.mk'
  · refine AffSpace.hom_ext rfl (fun j => ?_)
    change (u.x j).pull (c ≫ i) = 0
    exact (congrArg (β := (unit u.C).Sec) (fun f => (u.x j).pull f) hc).trans (u.x_c j)
  · intro W a b e _
    apply (cancel_mono u.c).mp
    rw [← hc, ← Category.assoc, ← Category.assoc, e]
  · intro W a b e
    have he (j) : (u.x j).pull (a ≫ i) = 0 :=
      congrArg (β := (unit W).Sec) (fun f => (AffSpace.coord _ j).pull f) e
    have hc' : u.liftC _ he ≫ c = a :=
      (cancel_mono i).mp (by rw [Category.assoc, hc, liftC_c])
    exact ⟨_,hc',by rw [← Category.assoc,hc']; exact congrArg (· ≫ AffSpace.π _ _) e⟩

lemma chartS : ∃ (W B : Space k) (i : W ⟶ u.S) (g : W ⟶ (Taut.M B ι).total),
    Plain B (d-Nat.card ι) ∧ OpenImm i ∧ OpenImm g ∧
    (∃ j, j ≫ i = u.ds) ∧
    ∃ iso : ((QC.pull i).obj u.stamp.L.dual.sheaf) ≅
          ((QC.pull (g ≫ (Taut.M B ι).totalProj)).obj (Taut.M B ι)),
      Sec.map iso.hom (u.stamp.sec.pull i) = (Taut.M B ι).taut.pull g := by
  obtain ⟨U,i,c,hi,hc,B,g,hB,hg⟩ := h.chart
  have hp := u.base_pb i
  refine ⟨_, B, u.base i, (u.pull i).tautMap g, hB, hi.base hp.flip,
    hg.base ((u.pull i).tautMap_isPullback g).flip, ?_, .refl _, rfl⟩
  have e : u.ds ≫ u.s = (u.d ≫ c) ≫ i := by rw [Category.assoc,hc,ds_s]
  exact ⟨_,hp.lift_fst _ _ e⟩

end Clean
end Stem
end OAI.NumberTheory.Langlands.AG.Wing
