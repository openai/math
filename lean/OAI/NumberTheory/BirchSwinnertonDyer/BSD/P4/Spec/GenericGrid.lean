module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.GenericBoard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Acyclic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Family
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Price
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Algebra

/-!
# Torsion via regular approximations

Bridge to `HasTorsion`. The approximation property is obtained using
analytic deformation, but its consequence — the prescription of the
torsion — does not depend on deformation data. We test *all* approximations
of the given kind, by sequential continuity as proved in Dyad.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter MeasureTheory
open scoped Topology ENNReal

namespace BSD.P4.Spec

open BSDSpec.Ports
open P3 P3.Vol P3.Dyad P3.Jensen P3.Paired

variable {𝕜 : Type} [RCLike 𝕜]
variable {P : Probe.{0}} [P.Saturated] {B : P.Stone}
  (q : B.Privacy) {R : ZMod 2 → Ban 𝕜 P}

abbrev gGrid (Q : Pair (Ban 𝕜 P) (ZMod 2)) : Grid (gBoard q 𝕜) Q.R where
  a := Q.blocks.a
  b := Q.blocks.b
  c := Q.blocks.c
  p := Q.blocks.p
  aa := Q.isDiff.aa
  ab := Q.isDiff.ab
  pa := Q.isDiff.pa
  pb := Q.isDiff.pb

namespace BridgeGrid

def back (g : Grid (gBoard q 𝕜) R) : Pair (Ban 𝕜 P) (ZMod 2) where
  R := R
  blocks := ⟨g.a, g.b, g.c, g.p⟩
  isDiff := ⟨g.aa, g.ab, g.pa, g.pb⟩

variable (g : Grid (gBoard q 𝕜) R) (s : ℕ → Grid (gBoard q 𝕜) R)

lemma rapid {X Y : Ban 𝕜 P} (f : ℕ → (X ⟶ Y)) :
    Grid.Rapid (B := gBoard q 𝕜) f ↔ Rapid f := (rapid_criterion f).symm

lemma swift : Grid.Swift s ↔ RapidPair (back q ∘ s) := by
  simp only [Grid.Swift, rapid, RapidPair]
  have subZero {X Y : Ban 𝕜 P} (f : ℕ → (X ⟶ Y)) : Rapid (fun n ↦ f n - 0) ↔ Rapid f := by simp
  constructor
  · intro h t i
    obtain ⟨a,b,c,p⟩ := h i
    cases t
    · exact (subZero _).mpr a
    · exact (subZero _).mpr b
    · exact (subZero _).mpr c
    · exact p
  · intro h i
    exact ⟨(subZero _).mp (h .a i), (subZero _).mp (h .b i), (subZero _).mp (h .c i), h .p i⟩

lemma acyclic (Q : Pair (Ban 𝕜 P) (ZMod 2)) :
    (gGrid q Q).Acyclic ↔ Acyclic Q := GridTest.hits_iff Q

lemma charge (i) :
    g.charge i = fill (differential (back q g) (i+1)) (differential (back q g) (i+1+1)) :=
  GridTest.charges (back q g) i

lemma fill_iff {ι : Type*} {S : ι → ZMod 2 → Ban 𝕜 P}
    (s : ∀ j, Grid (gBoard q 𝕜) (S j)) :
    (∀ i (ε : ℝ≥0∞), 0 < ε → ∃ t, ∀ n, (s n).charge i t ≤ ε) ↔
      TightFill (fun j => back q (s j)) := by
  simp only [charge]
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨_, (sub_add_cancel i 1).symm⟩
    exact h j
  · exact fun h i => h (i+1)

lemma approaches :
    g.Approaches s ↔
      RapidPair (back q ∘ s) ∧
      TightFill (back q ∘ s) ∧
      (∀ n i, IsIso ((back q (s n)).blocks.p i)) ∧
      ∀ t i, Tendsto (fun n => (back q (s n)).blocks.get t i)
        atTop (𝓝 ((back q g).blocks.get t i)) := by
  rw [Grid.Approaches, swift, fill_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr Iff.rfl ?_
  constructor
  · intro h t i
    obtain ⟨a,b,c,p⟩ := h i
    cases t <;> [exact a; exact b; exact c; exact p]
  · exact fun h i => ⟨h .a i, h .b i, h .c i, h .p i⟩

private lemma diff (Q : Pair (Ban 𝕜 P) (ZMod 2))
    (h : FastPair Q) (hp : ∀ i, IsIso (Q.blocks.p i)) :
    τ Q = (gGrid q Q).difference := by
  rw [τ_pivot Q h hp, Det.L_eq_D_real (h.p 1), Det.L_eq_D_real (h.p 0)]
  rfl

lemma done (Q : Pair (Ban 𝕜 P) (ZMod 2)) (h : FastPair Q)
    (ac : Acyclic Q) (ex : ∃ s, (gGrid q Q).Approaches s) :
    HasTorsion (gGrid q Q) (τ Q) := by
  refine ⟨(swift ..).mpr h.rapidPair, (acyclic q Q).mpr ac, ex, fun s hs ↦ ?_⟩
  obtain ⟨rap,tight,iso,lim⟩ := (approaches ..).mp hs
  refine ⟨fun n i ↦ (priceable_iff q).mpr ((rap.fastPair n).p i).nuclear, ?_⟩
  have t : Tendsto (fun n ↦ τ (back q (s n))) atTop (𝓝 (τ Q)) :=
    τ_tendsto Q (fun n ↦ (back q (s n)).blocks) (fun n ↦ (back q (s n)).isDiff)
      rap tight h ac lim
  exact t.congr (fun n ↦ diff q _ (rap.fastPair n) (iso n))

end BridgeGrid

theorem gHasTorsion (F : Pair (Entire (Ban ℂ P)) (ZMod 2)) (h : RapidSeries F)
    (hp : ∀ᵐ z : ℂ ∂volume, ∀ i, IsIso ((F.map (Entire.eval z)).blocks.p i))
    (z : ℂ) (hz : Acyclic (F.map (Entire.eval z))) :
    HasTorsion (gGrid q (F.map (Entire.eval z))) (τ (F.map (Entire.eval z))) := by
  refine BridgeGrid.done q _ (h.fastPair z) hz ?_
  obtain ⟨u,hu⟩ := grid_sequence F h hp z hz
  exact ⟨fun n ↦ gGrid q (F.map (Entire.eval (u n))), (BridgeGrid.approaches ..).mpr hu⟩

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
