module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.AlgebraicDeRhamFrame

/-!
# Connection descent
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}
namespace SNCModel
variable {C : SNCModel V} {N : ℕ} {x : C.T} {d : s.D} {i : C.ι}
variable {I : Type} [Fintype I] {z : C.T → I → ℂ} {b : Finset I} {δ : CDer}
variable [QForm V.X] [QForm C.T] {e : C.T → Mat s.n}

namespace QF
variable [DecidableEq I]

lemma coefficientDeriv (h : C.QF e (C.p d)) (hz : C.QChart z b (C.p d)) (W : C.EquivariantDerivation δ) :
    matrixDeriv (z ∘ C.p) δ W.β 0 (C.mark e) d = 0 := by
  apply s.eq_cm (W.regularizedAt d hz.chart.coord h.af).good.continuousAt continuousAt_const
  filter_upwards [qev_p hz.eventually,qev_p h.eventually] with y k a m
  rw [_root_.OAI.AlgebraicGeometry.ZilberPink.PurePeriod.coefficientDeriv,k.δ_zero (h.gold.pt m),map_zero,sub_zero]
  exact a.cm m W

lemma wheel (h : C.QF e (C.p d)) (hz : C.QChart z b (C.p d)) (W : C.EquivariantDerivation δ)
    (hd : d ∈ s.cm) (j) :
    (W.win d).act (PurePeriod.wheel (z ∘ C.p) b j (C.mark e) d) = 0 := by
  have k := hz.δ_zero (h.gold.pt hd) δ
  have r : δ (spoke b j ((z ∘ C.p) d)) = 0 := by
    unfold spoke
    split
    · exact congrFun k j
    · exact δ.map_one_eq_zero
  have ev := ((qev_p h.eventually).and (qev_p hz.eventually)).mono
    fun _ hy => hy.1.coefficientDeriv hy.2 W
  have a := (W.regularizedAt d hz.chart.coord h.af).comm j
  conv_rhs at a => rw [PurePeriod.coefficientDeriv,k,map_zero,sub_zero]
  have ax0 : (W.win d).act (ax (z ∘ C.p) j (C.mark e) d) = 0 :=
    a.symm.trans ((ax_congr hz.chart.sncChart.isoD (g := fun _ => 0) ev j).trans (ax_const ..))
  rw [PurePeriod.wheel,Slot.rule,r,ax0,smul_zero,zero_smul,add_zero]

lemma conn (h : C.QF e x) (hz : C.QChart z b x) (j) :
    QMorphAt (C.conn z b e j) x := by
  refine h.gold.descend (h.eventually.and hz.eventually)
    (fun _ hy => hy.1.af.conn hy.2.chart j) (fun d hd hy => h.gold.lightM (fun δ W => ?_))
  have u := hy.1.af.frame.mark_unit
  have p := W.act_ratio u (hy.1.cm hd W) (hy.1.wheel hy.2 W hd j)
  rwa [hy.1.af.frame.wheel_mark hy.2.chart.sncChart j,← mul_assoc,mat_inv_mul u,one_mul] at p

end QF
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
