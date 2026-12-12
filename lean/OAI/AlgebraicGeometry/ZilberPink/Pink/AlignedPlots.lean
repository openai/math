module

public import OAI.AlgebraicGeometry.ZilberPink.Pink
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RealCharts
public import OAI.AlgebraicGeometry.ZilberPink.Pink.HolomorphicLie

/-!
# Plots by alignment
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology Analytic

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant

open scoped Plot Matrix.Norms.Elementwise

namespace Datum

private lemma reg_mat (G : QGrp) {k : Reg} {n} (g : Cn n → G) (t) :
    RegAt k g t ↔ ModelRegAt k (fun z => G.mat (g z)) t := by
  rw [QGrp.regAt_mat,regAt_cn]
  let f (z) : G.n → G.n → ℂ := G.mat (g z)
  exact plotAt_model (p := f)

variable (D : Datum) {k : Reg} {n : ℕ} {p : Cn n → D.X} {t : Cn n}

lemma reg_balanced (hp : PlotAt k p t) {a : D.P} {x : D.X}
    (ea : Hodge.Align a (D.h x) (D.h (p t))) :
    ∃ g, RegAt k g t ∧ g t = a ∧ ∀ᶠ z in 𝓝 t, Hodge.Align (g z) (D.h x) (D.h (p z)) := by
  obtain ⟨_,y,f,r,e⟩ := hp
  change ∀ᶠ z in 𝓝 t, Hodge.Align (f z) (D.h y) (D.h (p z)) at e
  exact ⟨fun z => f z * ((f t)⁻¹ * a),QGrp.regAt_mul ((reg_mat _ _ _).mpr r) regAt_const,
    mul_inv_cancel_left _ _, e.mono fun _ h => h.mul (e.self_of_nhds.inv.mul ea)⟩

lemma plot_in (c : ∀ᶠ z in 𝓝 t, ContinuousAt p z)
    {g : Cn n → D.P} (h : RegAt k g t) (x : D.X)
    (e : ∀ᶠ z in 𝓝 t, Hodge.Align (g z) (D.h x) (D.h (p z))) : PlotAt k p t :=
  ⟨c,x,g,(reg_mat _ _ _).mp h,e⟩

lemma hol_in {T : Type} [TopologicalSpace T] [Plots T] {f : T → D.X} {a : T}
    (c : ∀ᶠ y in 𝓝 a, ContinuousAt f y) {g : T → D.P} (h : HolAt g a) (x : D.X)
    (e : ∀ᶠ y in 𝓝 a, Hodge.Align (g y) (D.h x) (D.h (f y))) :
    HolAt f a := by
  filter_upwards [eventually_eventually_nhds.mpr c,h.eventually,
    eventually_eventually_nhds.mpr e] with y cy hy ey
  refine ⟨cy.self_of_nhds,?_⟩
  rintro l le m p t rfl hp
  exact D.plot_in ((hp.continuousAt.eventually cy).mp (hp.eventually.mono fun _ hz h => h.comp hz.continuousAt))
    ((hy.mono le).comp (regAt_cn.mpr hp)) x (hp.continuousAt.eventually ey)

lemma hol_act (a : D.plus) (x : D.X) : HolAt (fun y => a • y) x := by
  have := D.continuous_act
  have c : Continuous (fun y : D.X => a • y) := continuous_const.smul continuous_id
  refine .of_forall fun y => ⟨c.continuousAt,?_⟩
  rintro l _ m p t rfl hp
  obtain ⟨g,h,-,e⟩ := D.reg_balanced hp (Hodge.align_one_iff.mpr rfl)
  exact D.plot_in (hp.eventually.mono fun _ hz => c.continuousAt.comp hz.continuousAt)
    (QGrp.regAt_mul (p := fun _ => a.val) regAt_const h) (p t)
    (e.mono fun z hz => (Hodge.align_of_conj (D.equivariant a (p z))).mul hz)
