module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Frobenius
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Meridians
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.CorrectedPeriods
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.QuasiUnipotence

/-!
# Generic-test consequences
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter _root_.Topology PurePeriod
open scoped Matrix.Norms.Operator

variable {s : P.Strip} {p : P.H.Pt} {V : Coeff s.total.H n} {h : P.A[X]} {δ : n → ℤ}
  {a b : ℂ → s.total.H.Mark} {M : GL n ℂ}

lemma Over.loc {y} (u : Over s p y a) (v : Over s p y b) :
    ∀ᶠ z in high, s.total.H.loc (a z) = s.total.H.loc (b z) := by
  filter_upwards [u,v] with z h k
  apply s.total.injective_coord
  funext i
  cases i with
  | none => exact h.2.trans k.2.symm
  | some i =>
    exact congrFun ((s.base_coord _).symm.trans
      ((congrArg P.coord (h.1.trans k.1.symm)).trans (s.base_coord _))) i

private lemma diff {c : Option ℂ} (good : V.Good) (o : Over s p (chart c ∘ q) a)
    (ca : ∀ᶠ z in high, ContinuousAt a z) :
    ∀ᶠ z in high, DifferentiableAt ℂ (fun w => (V.P (a w)).val) z :=
  (o.glass ca).mono fun _ g => (good.aux_fits.analyticAt g).differentiableAt

private lemma step (good : V.Good) (m : Meridian V.toArithmeticSystem a M) :
    ∀ᶠ z in high, V.P (a (z+1)) = M * V.P (a z) := by
  filter_upwards [m.period] with z hz
  obtain ⟨e,eq⟩ := hz
  rw [good.P_eq _ _ e,eq]

lemma compare {y} (good : V.Good) (u : Over s p y a) (v : Over s p y b)
    (ca : ∀ᶠ z in high, ContinuousAt a z) (cb : ∀ᶠ z in high, ContinuousAt b z) :
    ∃ L, ∀ᶠ z in high, V.P (b z) = L * V.P (a z) := by
  obtain ⟨U,e,-,_,h⟩ := high_open ((u.loc v).and (ca.and cb))
  have x : ContinuousOn a U := fun z hz => (h z hz).2.1.continuousWithinAt
  have y : ContinuousOn b U := fun z hz => (h z hz).2.2.continuousWithinAt
  obtain ⟨z,hz⟩ := nonempty_of_mem e
  refine ⟨GeneralLinearGroup.map (algebraMap ℚ ℂ) (V.shift _ _ (h z hz).1),?_⟩
  filter_upwards [e] with w hw
  rw [good.P_eq _ _ (h w hw).1]
  exact congrArg (fun L => GeneralLinearGroup.map (algebraMap ℚ ℂ) L * V.P (a w))
    (V.shift_eq ⟨_,x.domRestrict⟩ ⟨_,y.domRestrict⟩ (fun t => (h _ t.prop).1) ⟨_,hw⟩ ⟨_,hz⟩)

theorem Test.initial (t : Test s V h δ p) (good : V.Good) (ne : s.eval p ≠ 0)
    (c : ℂ) (hc : (s.eval p).eval c = 0) :
    ∃ R D, Initial p V c ((h.map p.toRingHom).eval c) R D := by
  obtain ⟨a,M,m,o⟩ := meridian ne V.toArithmeticSystem (some c)
  obtain ⟨d,e⟩ := good.quasi m (o.glass m.cont)
  let B : ExponentialGauge n := ⟨M.val,d,e⟩
  let A := V.P ∘ a
  obtain ⟨s₁,s₂⟩ := o.simple.soft good.moderate m.cont
  have r : Orbit B A := ⟨diff good o m.cont,
    (step good m).mono fun _ eq => congrArg Units.val eq,s₁,s₂⟩
  have w := fun nz => t.other c hc nz a M m o
  refine ⟨B.res,B.correct A,⟨fun z => B.kill (t.clean c z a M m o),
    fun nz => r.nil (w nz)⟩,?_,r.mer_correct,r.mer_inv,
    fun nz => r.extends_correct (w nz),fun nz => r.extends_inv (w nz)⟩
  intro b v cb
  obtain ⟨L,g⟩ := compare good o v m.cont cb
  refine ⟨fun z => L * B.guard z,fun z => ?_,?_⟩
  · rw [Units.val_mul,mul_assoc]
    exact (B.F_der z).const_mul _
  filter_upwards [g] with z hz
  rw [← Units.val_mul,ExponentialGauge.correct,mul_assoc,mul_inv_cancel_left,hz]
  rfl

theorem Test.ordinary (t : Test s V h δ p) (good : V.Good) : Ordinary p V δ := by
  intro a o ca
  change Over s p (chart none ∘ q) a at o
  obtain ⟨M,m⟩ := exists_meridian V.toArithmeticSystem ca (o.loc (b := fun z => a (z+1)) (by
    filter_upwards [high_step.eventually o] with z hz
    simpa only [Function.comp_apply, q_step] using hz))
  obtain ⟨rfl,w₁,w₂⟩ := t.infinity a M m o
  obtain ⟨s₁,s₂⟩ := o.simple.soft good.moderate ca
  have per : ∀ᶠ z in high, V.P (a (z+1)) = V.P (a z) := by simpa using step good m
  have d := diff good o ca
  dsimp only
  constructor
  · obtain ⟨N,h⟩ := mer _ d (per.mono fun _ => congrArg Units.val) s₁
    refine Ext.mat (fun i j => ?_)
    have w := w₁.entry i j
    have e z : ((V.P (a z) * gradeUnit δ (qUnit z)⁻¹).val i j) =
        q z ^ (-δ j) • (V.P (a z)).val i j := by
      rw [Units.val_mul,gradeUnit_val,mul_diagonal,mul_comm,_root_.inv_zpow,
        ← _root_.zpow_neg, Units.val_zpow_eq_zpow_val]
      rfl
    simp_rw [e] at w ⊢
    exact Ext.scale N (h.entry i j) _ w
  · have di : ∀ᶠ z in high, DifferentiableAt ℂ (fun y => ((V.P (a y))⁻¹).val) z := by
      simp only [← Ring.inverse_unit]
      filter_upwards [d] with z e
      exact (differentiableAt_inverse (V.P (a z)).isUnit).comp z e
    obtain ⟨N,h⟩ := mer _ di (per.mono fun _ => congrArg (fun x : GL n ℂ => (x⁻¹).val)) s₂
    refine Ext.mat (fun i j => ?_)
    have w := w₂.entry i j
    simp only [_root_.mul_inv_rev, map_inv, inv_inv, Units.val_mul,
      gradeUnit_val,diagonal_mul,Units.val_zpow_eq_zpow_val] at w ⊢
    exact Ext.scale N (h.entry i j) (δ i) w
