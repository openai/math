module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Quote
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Darn
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt

/-!
# Paying the leaf fee

The overlap guard uses flipped profiles: their *dual* height
keeps the original leaf bound.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Spine

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {S : Stage K} (J : Spine S) {A : Type} {χ : AbsGal ℚ → A} {B : ℝ} {b : Holes}
variable (r : Pixel.ReceiptAPI K) (g : ∀ M, (S.F M).Elite)

open Quotes TimeGroup

include r g

private lemma stitch_color (m : Menu K χ B b) (M : Coef) (X : Test)
    (i) (hi : i ∈ X.leaves) (s : (X.win i).Short B) (H) (bd : ∀ t, X.win i t ≤ H)
    {U} (f : Test.Follows χ U) :
    J.Stitch M X i U (drip K i (H • b)) := by
  obtain ⟨ne,leaf⟩ := Finset.mem_erase.mp hi
  have n := ((X.win i).nonneg 0).trans (bd _)
  let y := jet (H • b)
  have ny : 0 ≤ y := fun x => by
    rw [show y = jet _ from rfl,jet_apply,Finsupp.smul_apply]
    exact mul_nonneg n (m.nonneg _)
  let a (T : Test.Sand) := turn (X.chip K i T)
  have ta T : seam X.root i (a T) = X.duo K i T := seam_turn ..
  have pn T : 0 ≤ a T := Seam.flip_nonneg.mpr (X.chip_bud K i T).1
  have pb T : ∃ L, (a T).InBox L := by
    obtain ⟨L,h⟩ := Seam.exists_box (X.chip_bud K i T).2
    exact ⟨L,h.flip⟩
  have apart z : a U z = 0 ∨ a Uᶜ z = 0 := by
    simp only [a, Seam.turn_eq_flip, Seam.flip_apply]
    rcases X.chip_apart K i U z⁻¹ with h|h <;> simp [h]
  let F T := (a T).profile (pn T) (pb T)
  have bound T z : (F T).dual z ≤ H := by
    unfold F
    rw [Seam.profile_dual_apply]
    simp only [a,Seam.turn_eq_flip,Seam.flip_flip]
    rw [Test.chip_val,Test.edge,Seam.tint_apply]
    split_ifs <;> first | exact bd _ | exact n
  have pos T z (h : 0 < F T z) :
      gal K z⁻¹ ∈ T ∧ 0 < X.win i (-z.1.toAdd) := by
    change 0 < a T z at h
    simp only [a,Seam.turn_eq_flip,Seam.flip_apply] at h
    have k := pos_of_mul_pos_right h (Real.exp_pos _).le
    rw [Test.chip_val,Test.edge,Seam.tint_apply] at k
    split_ifs at k
    · exact ⟨‹_›,k⟩
    all_goals exact (lt_irrefl _ k).elim
  have band : Bands χ B H (F U) (F Uᶜ) := by
    refine ⟨n,bound _,bound _,fun d z h k => ?_⟩
    obtain ⟨t,p⟩ := pos _ _ h
    obtain ⟨t',p'⟩ := pos _ _ k
    refine ⟨?_,fun e => t' (f e t)⟩
    have := s.dist p p'
    rw [Real.dist_eq, show -d.1.toAdd - -(d*z).1.toAdd = z.1.toAdd from by simp] at this
    exact this

  have mono T V (p : ∀ z, X.chip K i T z = 0 ∨ X.chip K i V z = 0) :
      (S.F M).Monic {X.duo K i V} (X.duo K i T) :=
    (g M).disjoint ne (X.chip_bud ..).1 (X.chip_bud ..).1
      (X.chip_bud ..).2 (X.chip_bud ..).2 p
  refine J.stitch_guard M X hi U (Pegs.drip leaf _) ?_
    (mono _ _ (fun z => (X.chip_apart K i U z).symm))
  apply (g M).guard (X.duo_nonneg ..) (X.duo_nonneg ..)
    (mono _ _ (X.chip_apart K i U))
  rw [← ta,← ta]
  have hh : 0 < halfRate := by unfold halfRate; positivity
  exact r.split ne.symm (pn _) (pb _) (pn _) (pb _) ny apart hh hh
    (by norm_num [halfRate]) (m.shield band)

theorem market (R : Rates K) [R.Valid] (echo : Echo K) : J.Market := by
  intro _ χ lc B n
  obtain ⟨_,m⟩ := menu R echo n lc
  exact ⟨_,m.nonneg,m.calm,fun M _ i hi s H bd T p _ f =>
    J.stitch_color r g m M T i (by rwa [p.leaves]) (by rwa [p.fan]) H (by rwa [p.fan]) f⟩

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
