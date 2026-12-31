module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bower.Bessel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bower.Total
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ballot
public import OAI.NumberTheory.Langlands.Provision
public import OAI.NumberTheory.Langlands.HilbRep.HilbertAPI
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
import OAI.NumberTheory.Langlands.ED.Scalar.Space

/-! # Estimating by extending to form-complete -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bower

open ArithmeticIntersections Arith ED Extension

open _root_.MeasureTheory
attribute [local instance] InnerProductSpace.complexToReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {φ : Map R S}
variable {I : Type} {U : UFrame I} {p : Passage U (fun _ => R) S}
variable [R.Ambient] [S.Ambient] [S.FormComplete]
variable (g : ScalarBallot p φ l m s l' m' s')
variable (car : g.strong.wireEmb.Carries m.D m'.D)

private theorem restrict {H J : HilbRep (TimeGroup G)} {f : Profile G} {c}
    (h : J.Bessel f c) (i : H →ₗᵢ[ℂ] J) (e : H.Intertwines J i) :
    H.Bessel f c := by
  have eq (x) : i (f.mean H x) = f.mean J (i x) := by
    rw [f.mean_apply,f.mean_apply]
    refine (i.toContinuousLinearMap.integral_comp_comm (f.mean_integrable H x)).symm.trans ?_
    congr 1
    funext z
    exact (map_smul (i.restrictScalars ℝ) _ _).trans (congrArg _ (e _ _))
  intro _ _ v hv
  have ht : Orthonormal ℝ (i ∘ v) :=
    ⟨fun j => (i.norm_map _).trans (hv.1 j),
     fun _ _ ne => Eq.trans (congrArg Complex.re (i.inner_map_map _ _)) (hv.2 ne)⟩
  simpa only [Function.comp_apply, ← eq,i.norm_map] using h ht

variable [Division] [Division.Laws] [PencilExtension.{0}]

variable [HeightAPI] [ProvisionAPI] [Resolutions]

theorem one_level (h : l.UnitPhase m) (hs : s.Valid)
    (c : Bool) (form : c = true → R.FormComplete) :
    m.D.ScalesDegree ∧
    Valid m.D c (m.horiz c).toArithModel ∧ (m.horiz c).R.Coherent ∧
      HeightLaw m.D s (m.horiz c).toArithModel (actual m.D s c) := by
  have fair : Fair l m := ⟨h,inferInstance⟩
  have p := ProvisionAPI.get fair c form
  have set : m.D.HeightSetup s c :=
    ⟨inferInstance,hs,inferInstance,p.optimizer.D_scales,
      p.optimizer.toAction.D_continuous,form⟩
  exact ⟨set.scales,valid_horiz form,p.horiz.coherent,
    m.unitary_heightRep s c,actual_good set,actual_total set⟩

variable [SetupPricesAPI] [EvalMPAPI] [RatesAPI]
variable [BasedLifts] [BasedTestAPI] [BasedUniqueAPI]

include g car

theorem under_bough
    (est : ∀ f, l'.RegularLSC f → (m'.heightRep s' true).Bessel f (l'.slotCost f))
    (models : ∀ c, ∃ M : Model m.D, Valid m.D c M ∧
      M.R.Coherent ∧ M.R.Trimmed ∧ M.R.IsDense) :
    BowerLevel l m s := by
  have left := one_level g.left g.left_valid
  have scale := (left false (by simp)).1
  have right := one_level g.right g.right_valid true (fun _ => inferInstance)
  obtain ⟨scale',valid,_,mark⟩ := right
  have pulled {c} {M} (h : Valid m.D c M) :
      ∃ k : Marks M.R (m'.heightRep s' true), Marked m.D s M k := by
    obtain ⟨_,lift⟩ := exists_lift car h valid (by cases c <;> decide)
    exact ⟨_,lift.marked_pull h valid scale scale'
      g.left_valid g.right_valid g.scalar mark.marked⟩
  have prices := SetupPricesAPI.under g.left
  exact {
    prices := prices
    scales := scale
    translate := fun h => h.translated scale
    model := models
    actual := fun c form => (left c form).2
    height := by
      intro c M h coh
      obtain ⟨k,gk⟩ := pulled h
      obtain ⟨_,_,u,b,d⟩ := totalize (scalar_valid g.left_valid).isHeight mark.unitary gk
      exact ⟨_,_,u,b,d⟩
    estimate := by
      intro c M H k h law f hf
      obtain ⟨j,hj⟩ := pulled h
      obtain ⟨i,t⟩ := Marks.exists_relates law.marked hj law.total
      have r := g.fair_rates
      apply besselReport prices hf
      rw [r.cost hf.eligible]
      exact restrict (est f (r.regularLSC ▸ hf))
        i t.equiv }

end OAI.NumberTheory.Langlands.FundamentalCurve.Bower
