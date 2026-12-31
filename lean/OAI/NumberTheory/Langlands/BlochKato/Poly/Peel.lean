module

import OAI.NumberTheory.Langlands.FRep.SimpleBase
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.BlochKato.Poly.TwistForm
import OAI.NumberTheory.Langlands.BlochKato.Poly.Witt
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic

/-!
# Parity dévissage
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open Filter

variable [PeriodRings] [LocalWDData]
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {X U V : FRep (QpBar p) (AbsGal F)}

@[expose] def SimpleParity : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)},
    X.Geometric → X.HasWeight ι (-1) → X.Simple →
    Polarizable X (cycloPow F p 1) 1 → Even (X.ordL ι ∅)

variable [AnalyticOrders] [GeoAPI]

private lemma ord_add (g : X.Geometric) (w : X.HasWeight ι (-1)) (e : U.SES X V) :
    X.ordL ι ∅ = U.ordL ι ∅ + V.ordL ι ∅ := by
  have bad : Set.Finite {v | ¬ X.Good v} := g.eventually_good
  have l := e.isSubquotient_left
  have r := e.isSubquotient_right
  rw [← (g.normalization ι).central w bad.toFinset, (g.normalization ι).ses e,
    ((g.of_subquotient l).normalization ι).central (w.of_isSubquotient l),
    ((g.of_subquotient r).normalization ι).central (w.of_isSubquotient r)]
  simp

private lemma all_even (h : SimpleParity)
    (g : X.Geometric) (w : X.HasWeight ι (-1)) (px : Polarizable X (cycloPow F p 1) 1) :
    Even (X.ordL ι ∅) := by
  induction hn : X.dim using Nat.strong_induction_on generalizing X with
  | h n ih =>
    rcases Nat.eq_zero_or_pos X.dim with hz|pos
    · rw [(g.normalization ι).dim_zero hz]; exact ⟨0,by simp⟩
    obtain ⟨U,W,s,i,e,pair⟩ := px.peel pos
    have gu := g.of_subquotient i.isSubquotient
    have wu := w.of_isSubquotient i.isSubquotient
    have gw := g.of_subquotient e.isSubquotient_left
    have ww := w.of_isSubquotient e.isSubquotient_left
    change W.SES X U.dagger at e
    have lt : W.dim < n := by
      rw [← hn, e.dim,FRep.dim_dagger]
      exact Nat.lt_add_of_pos_right s.dim_pos
    rw [ord_add g w e, (gu.normalization ι).central_dual wu]
    rcases pair with ⟨pu,pw⟩ | ⟨Z,ez,pz⟩
    · exact (ih _ lt gw ww pw rfl).add (h gu wu s pu)
    · have lz : Z.dim < n := lt_of_le_of_lt (by rw [ez.dim]; simp) lt
      rw [ord_add gw ww ez,add_comm _ (Z.ordL ..),add_assoc]
      exact (ih _ lz (gw.of_subquotient ez.isSubquotient_right)
        (ww.of_isSubquotient ez.isSubquotient_right) pz rfl).add ⟨_,rfl⟩

lemma parity_of_simple (h : SimpleParity) : ParityTheorem := by
  intros E F H _ _ _ _ _ _ _ _ Y y r x χ alt _ g w
  exact all_even h g w (y.twist_form r x alt)

end OAI.NumberTheory.Langlands.BlochKato.Poly
