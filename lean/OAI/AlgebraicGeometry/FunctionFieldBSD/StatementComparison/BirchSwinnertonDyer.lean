module

public import OAI.ArithmeticGeometry.FunctionField.BirchSwinnertonDyer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BirchSwinnertonDyer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.LocalSetup
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.ProperSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Volume
import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.LSeries
import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.TateShafarevich
import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Height
import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Degrees


@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
open OAI.ArithmeticGeometry.FunctionField

variable {B : Base} {G D : AGp (Sp B.K)} (hG : G.AbVar) (hD : D.AbVar)

private lemma normalized : Normalized (degrees B) := fun _ => rfl

private def VolumeMatch (M : OAI.ArithmeticGeometry.FunctionField.Neron (B := curve B) (av hG))
    (V : VolumeData M) (m : NeronModel B.η.hom G) : Prop :=
  V.χ = B.lieEuler m.G ∧
    ∏ᶠ v : (curve B).Place, (M.c v : ℝ) =
      ∏ᶠ v : B.V, (componentNumber m.G v.x : ℝ)

private lemma formula_eq (r : ℝ) {M V m} (e : VolumeMatch hG M V m) :
    formula (av hG) (restrictions hG) (av hD) r M V = BSD.formula B G D m r := by
  unfold formula BSD.formula
  erw [e.1, e.2, torsion, torsion, ← Nat.card_congr (shaEquiv hG)]
  rfl

variable [LocalSetup]

private lemma polys (c : BSD.Claim B G) :
    ∃! pol, LocalPolynomials (B := curve B) A.allPrimes (av hG) pol := by
  simp only [locals_iff]
  obtain ⟨p,h,u⟩ := c.polynomials
  exact ⟨fun v => p (places B v),h,fun q k => funext fun v => congrFun (u _ k) (places B v)⟩

variable [ProperHeights] [TheoremA]

omit [LocalSetup] [ProperHeights] in
private lemma av_all (X : AV (curve B).K) :
    ∃ (G : AGp (Sp B.K)) (hG : G.AbVar), av hG = X :=
  av_surjective X

private lemma result (c : BSD.Claim B G)
    (V : ∀ M, VolumeData (B := curve B) (A := av hG) M)
    (matchVol : ∀ M, ∃ m, VolumeMatch hG M (V M) m) :
    Result (av hG) picard (degrees B) A.allPrimes (restrictions hG) V where
  sha :=
    have := c.sha
    Finite.of_equiv _ (shaEquiv hG)
  mw := mw hG c
  torsion := Nat.finite_of_card_ne_zero (by erw [torsion]; exact c.torsion)
  dual := by
    obtain ⟨E,F,p⟩ := c.dual
    exact ⟨av p.right,F,(dual_iff hG p.right F).mpr p⟩
  heights D F p := by
    obtain ⟨E,hE,rfl⟩ := av_all (B := B) D
    exact heights hG hE _ normalized c ((dual_iff hG hE F).mp p)
  neron := c.neron.map (neron hG)
  polynomials := polys hG c
  rational pol s := by
    obtain ⟨n,d,p⟩ := c.rational _ ((locals_iff hG _).mp s)
    exact ⟨n,d,(continuation_iff pol n d).mpr p⟩
  leading D F p j nj r R pol s n d rat M := by
    obtain ⟨E,hE,rfl⟩ := av_all (B := B) D
    have dual := (dual_iff hG hE F).mp p
    obtain ⟨h,H⟩ := (c.heights E F dual).height.exists
    rw [nt_unique (degrees B) nj (nt hG hE h _ normalized dual H)] at R
    obtain ⟨m,hm⟩ := matchVol M
    erw [rank hG, formula_eq hG hE _ hm]
    exact leading (c.leading E F dual h H r ((regulator_iff hG hE h r).mp R)
      _ ((locals_iff hG _).mp s) n d ((continuation_iff _ _ _).mp rat) m)

private lemma for_curve (B : Base) :
    ForBase picard A.allPrimes (curve B) := by
  refine ⟨inferInstance, degrees B, fun v => setup v, fun X => ?_⟩
  obtain ⟨G,hG,rfl⟩ := av_all (B := B) X
  have c := TheoremA.bsd B G hG
  choose V hV using fun M =>
    (show ∃ V, ∃ m, VolumeMatch hG M V m from exists_volume hG c M)
  exact ⟨_,V,result hG c V hV⟩

theorem birch : OAI.ArithmeticGeometry.FunctionField.Birch := by
  refine ⟨picard,A.allPrimes,fun C => ?_⟩
  obtain ⟨B,rfl⟩ := curve_surjective C
  refine ⟨inferInstance, ?_⟩
  rw [← generic_eq]
  exact for_curve B

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
