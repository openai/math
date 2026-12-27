module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KillDefs

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LinearPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModelPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile.Match

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace LiftFile

open CategoryTheory

variable {A : AV ℚ} {P M : Biext A.toGS A.toGS} {m : ℤ}

open GS.Var in
private lemma swap_of (h : P.IsAdjoint P.flip (𝟙 _) (𝟙 _))
    (F : M.Morphism P (𝟙 _) (m • 𝟙 _)) : Nonempty (M.Morphism M.flip (𝟙 _) (𝟙 _)) := by
  rw [Biext.morphism_iff,F.line_cl,F.flip.line_cl]
  have k := (h.zsmul m).pair_eq (fst _ _) (snd _ _)
  exact k

private lemma cancel {K : Type} [Field K] {G H : GS K} [G.IsAV] [H.IsAV]
    {Q : Biext G G} {L B : Biext H H} {u : G ⟶ H}
    (F : B.Morphism L (𝟙 _) (m • 𝟙 _)) (E : Q.Morphism L u (m • u)) :
    Nonempty (Q.Morphism B u u) := by
  rw [Biext.morphism_iff,E.line_cl,F.line_cl]
  conv_lhs => rw [show m • u = u ≫ (m • 𝟙 H) by simp]
  rfl

private lemma sheets (F : M.Morphism P (𝟙 _) (m • 𝟙 _)) (hm : A.KillsComponents m)
    (p : Nat.Primes) :
    ∃ U : Sheet M p, U.G.IsNeron ∧ (A.GoodAt p → U.Good) := by
  let N := (A.bc (adic p)).localNeron
  let f := frac p
  have : (N.scheme.bc f).IsAV := GS.IsAV.of_iso (asIso N.generic)
  obtain ⟨Q, ⟨E⟩⟩ := ModelExtension.extend_scaled ℚ_[p] N.scheme N.scheme
    (hm p).kills (P.bc (adic p)) N.generic N.generic
  obtain ⟨D⟩ := cancel (F.bc (adic p)) E
  let U : Sheet M p := {
    G := N
    iso := inferInstance
    smooth := inferInstance
    ft := inferInstance
    separated := inferInstance
    usable := Or.inl (A.bc _).localNeron_spec
    L := Q
    matchLine := D }
  exact ⟨U,(A.bc _).localNeron_spec,fun h => ⟨h.2,h.1⟩⟩

/-- Producing integral lifts on Néron models. -/
lemma workshop (h : P.IsAdjoint P.flip (𝟙 _) (𝟙 _)) (hm : A.KillsComponents m)
    {r : ℕ} (y : Fin r → A.toGS.pts ℚ) :
    ∃ C : LiftFile A.toGS r, C.Covers P y m ∧ C.Neron ∧ ∀ q, A.GoodAt q → C.Good q := by
  obtain ⟨M,⟨F⟩⟩ := P.exists_pull (𝟙 _) (m • 𝟙 _)
  obtain ⟨D⟩ := swap_of h F
  choose U k using sheets F hm
  apply assemble U D y (fun p _ => (k p).1.bijective_points.2 _)
  intro _ _ _ _ _ _ C
  exact ⟨C,⟨rfl,⟨F⟩⟩, fun p => (k p).1, fun p => (k p).2⟩

end LiftFile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
