module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GammaCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SharpAPI

/-!
# Leak cutoff for product sections; template
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Filter Tower
open scoped Ac

variable [ActiveTapeAPI] [SharpAPI] [HaveTiltTrick]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
    [T.Valid] [SecondCountableTopology T.K]
    (A : T.Atlas) [A.Valid]
    {J : Type} [Finite J] (y : J) {w : ℝ} (hw : 0 ≤ w)

private theorem cutoff {X} {p : (T.prod J).pred X}
    {q : (T.prod J).pred (A.wire hw ⊗ₒ X)}
    (hq : (T.const y).mem q)
    (h : ∀ ε > (0 : ℝ), ∃ᶠ f in Profile.thin T.K, gap q (A.hatch y hw p f) < f.mass * ε) :
    q ≤ A.Γ y hw p := by
  let e := T.active y
  rw [← (T.prod J).map_hom_inv (tBraid X _) q, Atlas.Γ, PP.map_hom_le_iff,
    ← e.cut₂_le_cut₂, e.cut₂_sections]
  apply (e.gamma_source_good A).leak hw (e.core p)
    ((e.clear₂_iff _).mpr ((T.const y).map (tBraid X (A.wire hw)).inv hq))
  intro ε hε
  refine (h ε hε).mono fun f hf => ?_
  change gap _ ((e.cut p).boxPlus ((e.atlas A).label.kernel w f)) < _
  rw [← e.cut₂_test_one A hw, e.gap_cut₂, ← (T.prod J).gap_map_hom (tBraid X _),
    PP.map_hom_inv, A.braid_test_one]
  exact hf

variable [KernelAPI] [ChargeTensorAPI]

private theorem laws : A.GammaLaws y hw where
  rank e _ _ _ p := e.rank_Γ A hw p
  of_const hp := GammaProof.of_const A y hw hp
  inf p q := GammaProof.inf A y hw p q
  sInf s := GammaProof.sInf A y hw s
  pre f q := GammaProof.pre A y hw f q
  rad h r _ p := GammaProof.rad A y hw h r p
  leak p _ hε := A.Γ_leak y hw p hε
  le_of_leak hq h := cutoff A y hw hq h
  cyl Y _ p := GammaProof.cyl A y hw Y p
  lcyl X _ q := GammaProof.lcyl A y hw X q

theorem GammaAPI.template : GammaAPI where
  toProductLawsAPI := inferInstance
  gamma A _ _ _ y _ hw := laws A y hw

end OAI.NumberTheory.Langlands.FundamentalCurve
