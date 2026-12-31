module

public import OAI.NumberTheory.Langlands.Duality.Over
public import OAI.NumberTheory.Langlands.Duality.Fseq.Counts
import OAI.NumberTheory.Langlands.Duality.Form.OverLift
import OAI.NumberTheory.Langlands.FRep.TrivializedMap

/-!
# Local dimensions and duality in matching residue characteristic

For potentially semistable representations, assuming period-ring facts and the
specific comparison data `Inputs`. We also conclude that the classes trivialized by
BdR are trivialized by Bst. This step does not use p-adic monodromy.

With monodromy (`PotOfDR`) we apply this calculation to all de Rham representations.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality.LocalP

open ArithmeticGeometry.Langlands GroupTheory.Langlands

open Function Module Fseq

variable [PeriodRings] [PeriodRingFacts]
variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Specific period information for (continuous) local representations paired
into the Tate line, assuming the first potentially semistable. -/
structure Info (i : AbsGal K →* Gp p) (X Y : FRep ℚ_[p] (AbsGal K)) : Prop where
  good : Good i X
  pot : Y.PotStAdmissible i
  total : t i X + t i Y = Y.dim * absDegree K
  pair : StPair i X Y

class Inputs [PeriodRings] [PeriodRingFacts] : Prop where
  info
    {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (α : ClosureHom ℚ_[p] K) (ha : Isometry α.base)
    {X Y : FRep ℚ_[p] (AbsGal K)} (cX : X.IsContinuous) (cY : Y.IsContinuous)
    (P : Form (cycloQ K p) X Y) (lx : Bijective P.b) (ly : Bijective P.b.flip)
    (hX : X.PotStAdmissible α.galMap.toMonoidHom) :
    Info α.galMap.toMonoidHom X Y

class PotOfDR [PeriodRings] : Prop where
  pot
    {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (h : (resChar K).val = p)
    {X : FRep ℚ_[p] (AbsGal K)} (cX : X.IsContinuous)
    (dX : deRhamHere p X) :
    X.PotStAdmissible (pGal K p h)

variable {i : AbsGal K →* Gp p} {X Y : FRep ℚ_[p] (AbsGal K)}
variable [GC.LocalPT]
variable {P : Form (cycloQ K p) X Y}
variable {I : Type} [Finite I] {L : Lat X I} {M : Lat Y I}

omit [GC.LocalPT] [LocalFld K] [IsUltrametricDist K] in
theorem st_le : X.trivialized (BSt.rep i) 1 ≤ X.pCondition i .g :=
  FRep.trivialized_le (inclS i).toLinearMap ((inclS i).isIntertwining _ _) (inclS_one i)

section
variable (H : P.Dual L M) (hx : Info i X Y) (hy : Info i Y X)
    (ci : Continuous i) (hk : (resChar K).val = p)
include H hx hy ci hk

theorem match_f : P.Match (X.pCondition i .f) (Y.pCondition i .f) where
  dim := by
    rw [hx.good.f ci L.cont, hy.good.f ci M.cont, H.flip.euler, ite_eq_left hk, ← hx.total]
    omega
  orth := P.orth_f i ci M.cont hy.good.lift

theorem match_st :
    P.Match (X.pCondition i .g) (Y.pCondition i .e) ∧
    X.trivialized (BSt.rep i) 1 = X.pCondition i .g := by
  have orth := P.orth_g_e i ci M.cont hy.good.lift
  have bound := H.bound orth
  have lower : finrank ℚ_[p] Y.H1 ≤
      finrank ℚ_[p] (X.trivialized (BSt.rep i) 1) + finrank ℚ_[p] (Y.pCondition i .e) := by
    have low := hx.good.st_ge ci L.cont hx.pair
    have ee := hy.good.e ci M.cont
    rw [H.flip.euler, ite_eq_left hk, ← hx.total]
    omega
  obtain ⟨tt⟩ := GC.LocalPT.exists_theory p K
  have := local_finite tt L.cont
  have e : X.trivialized (BSt.rep i) 1 = X.pCondition i .g :=
    Submodule.eq_of_le_of_finrank_le st_le (by omega)
  rw [e] at lower
  exact ⟨⟨le_antisymm bound lower, orth⟩, e⟩

end

variable [Inputs]

omit [GC.LocalPT] in
theorem info (H : P.Dual L M) (α : ClosureHom ℚ_[p] K) (ha : Isometry α.base)
    (hX : X.PotStAdmissible α.galMap.toMonoidHom) :
    Info α.galMap.toMonoidHom X Y :=
  Inputs.info α ha L.cont M.cont P H.bijective H.flip.bijective hX

theorem good_st (α : ClosureHom ℚ_[p] K) (ha : Isometry α.base) (hk : (resChar K).val = p)
    (cX : X.IsContinuous) (hX : X.PotStAdmissible α.galMap.toMonoidHom) :
    Good α.galMap.toMonoidHom X ∧
    X.trivialized (BdR.rep α.galMap.toMonoidHom) 1 ≤
      X.trivialized (BSt.rep α.galMap.toMonoidHom) 1 := by
  let Z := X.dual.twist (cycloQ K p).toMonoidHom
  have cZ : Z.IsContinuous := cX.dual.twist _ (cycloQ K p).continuous
  obtain ⟨_, _, H⟩ := Form.dual_lattices cX cZ _ (evaluation_bijective ..)
  have hx := info H α ha hX
  have hz := info H.flip α ha hx.pot
  exact ⟨hx.good, (match_st H hx hz α.galMap.continuous hk).2.ge⟩

theorem facts_at (h : (resChar K).val = p)
    (cX : X.IsContinuous) (hX : X.PotStAdmissible (pGal K p h)) : LocalFacts X := by
  have ha := isometry_pClosure K p h
  have ci : Continuous (pGal K p h) := (pClosure K p h).galMap.continuous
  have gx : Good (pGal K p h) X := (good_st _ ha h cX hX).1
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, X.localCondition_at h, gx.f ci cX, tangent, dite_eq_left h, ← gx.t_eq,
      Nat.add_sub_cancel]
  · rw [hc, hc, X.localCondition_at h, gx.f ci cX, pole, dite_eq_left h, ← be_dim, gx.e ci cX,
      Nat.add_comm]
  · intro Y _ P I _ L M H b
    have hx := info H _ ha hX
    have hy := info H.flip _ ha hx.pot
    rw [X.localCondition_at h, Y.localCondition_at h]
    cases b with
    | strict => exact P.match_bot
    | e => exact H.match_flip (match_st H.flip hy hx ci h).1
    | f => exact match_f H hx hy ci h
    | g => exact (match_st H hx hy ci h).1
    | relaxed => exact H.match_flip P.flip.match_bot

theorem local_rational [PotOfDR] : LocalRational where
  facts := by
    intro p _ K _ _ _ X c d
    by_cases h : (resChar K).val = p
    · exact facts_at h c (PotOfDR.pot h c d)
    · exact facts_away c h

end OAI.NumberTheory.Langlands.Duality.LocalP
