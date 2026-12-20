module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.GapSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Results
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Ready
import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.StageSlots
import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Better
import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SymbolExists
import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Band

/-! Assemble stage uniform gap with the geometric inputs. -/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open BFlag Surf Detection Panel

variable [ExpansionLaw] [PrincipalLaw] [RecoveryLaw]
  {k : Type} [Field k] [IsAlgClosed k] {d q : ℕ} {B : Board k d q}

lemma Ready.vacuum {A T b w : ℕ} {c : ℤ} (R : B.Ready (q*A) T c b w)
    (s : B.Symbols A) {ρ : ℝ}
    {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℤ} (hm : Margins b m)
    {E : (B.D (q*A)).TB ι}
    (h : B.VacuumBase A c ρ E) (g : B.EvalGood A T E) :
    ∃ V : Vacuum (s.stage T w) (B.slot T m w E), ρ ≤ V.density := by
  have := R.adequate.fd_sec h.bound.neutral
  let v := Module.finBasis k (E.sec (B.baseD (q*A)))
  have rc := RecoveryLaw.recovers B s E v m h.bound.neutral g
    (R.enough.fits hm) (R.enough.fits_pair hm) (R.enough.fits_full hm)
  refine ⟨{
    twists := s.twists ..
    σ := Fin _
    v := B.secTip m w E ∘ v
    v_mem := R.v_mem hm h v
    v_ind := R.v_ind s hm h v
    v_span := R.v_span s hm h v
    E_ind := rc.E_ind
    recover := rc.recover }, ?_⟩
  simpa only [Vacuum.density, Fintype.card_fin, nh, R.adequate.dim_sec h.bound.neutral]
    using h.density

theorem geometric_gap [DetectionLaw] (a : B.Adequate) :
    ∃ A₀, ∀ A ≥ A₀, ∀ T c, ∃ b w, 0 < b ∧ b + 1 + q*A ≤ w ∧
      ∃ test, B.GeometricGap A T c b w test := by
  obtain ⟨A₀,h⟩ := B.symbols_of_scalar a.scalarSystem
  refine ⟨A₀,?_⟩
  intro A hA T c
  obtain ⟨s⟩ := h A hA
  obtain ⟨b,w,hb,_,⟨R⟩⟩ := Ready.exists_ready a (q*A) T c
  obtain ⟨test,ok⟩ := DetectionLaw.gap (s.stage T w)
  refine ⟨b,w,hb,?_,test, ⟨fun _ hm _ => R.detect hm, ?_⟩⟩
  · have := B.Q.pos
    have := R.enough.width
    have : (b : ℤ) + 1 ≤ (2*q : ℤ)*(b+1) :=
      le_mul_of_one_le_left (by omega) (by omega)
    omega
  · intro ρ pos ι₀ ι _ _ _ _ _ _ m₀ m hm₀ mm E₀ E vac eval chg better
    obtain ⟨V,le⟩ := R.vacuum s hm₀ vac eval
    exact le_trans (add_le_add (le_refl _) (pow_le_pow_left₀ pos.le le _)) <|
      ok _ _ V (R.charged s (mm.margins hm₀) chg)
        (R.better s hm₀ mm vac.bound chg.bound better) (pos.trans_le le)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
