module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundEval
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FinitePush
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Projection
import Mathlib.Data.Int.Interval

/-! Regularity bounds for forward images. -/

public section

open _root_.AlgebraicGeometry CategoryTheory Filter

namespace OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}} {L : X.Line} {K : Y.Line} {M : X.Mod}

namespace ModSh

section Affine

variable {f : X ⟶ Y} [IsAffineHom f] {N : Y.Mod} {u : Map f.map𝒪 N M}

lemma Map.IsPush.acyclic_iff (h : u.IsPush) (qc : M.QC) :
    N.Acyclic ↔ M.Acyclic :=
  forall_congr' fun i => forall_congr' fun _ =>
    (_root_.Equiv.ofBijective _ (h.bijective_H_affine qc i)).subsingleton_congr

lemma Map.IsPush.regular_iff (h : u.IsPush) (qc : M.QC) {b : ℤ} :
    N.Regular K b ↔ M.Regular (f.lineMap K) b := by
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [← map_zpow]
  exact (h.twist _).acyclic_iff (qc.twist _)

lemma Regular.fwd (f : X ⟶ Y) [IsAffineHom f] {b d q : ℤ}
    (h : M.Regular L b) (qc : M.QC)
    (e : (f.lineMap K).Isomorphic (L ^ q)) (hq : 0 < q) (hd : b ≤ q*d) :
    (M.fwd f).Regular K d := by
  refine ((M.isPush_counit f).regular_iff qc).mpr (Regular.of_isomorphic ?_ e.symm)
  intro n hn
  rw [← zpow_mul]
  exact h _ (hd.trans (mul_le_mul_of_nonneg_left hn hq.le))

end Affine
end ModSh

namespace LineBundle.Polarized
open ModSh

variable (f : X ⟶ Y) [IsFinite f] [Flat f]

private lemma regular_dpd_zero (pol : L.Polarized) (pol' : K.Polarized) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : X.Mod}, M.VB → M.Regular L 0 →
      (M.dual.fwd f).dual.Regular K C := by
  have := pol'.noetherian
  obtain ⟨B,-,res⟩ := pol.regular_resolution (QC.dimBound Y)
  let T := fun M : X.Mod => (M.dual.fwd f).dual
  have VB {M : X.Mod} (h : M.VB) : (T M).VB := (h.dual.fwd f).dual
  have ev : ∀ᶠ C in atTop, ∀ a ∈ Set.Icc 0 (0+B),
      (T (L^(-a)).toMod).Regular K C := by
    rw [eventually_all_finite (Set.finite_Icc ..)]
    intro a _
    obtain ⟨c,-,r⟩ := (VB (LineBundle.vb (L^(-a)))).fp.exists_regular pol'
    exact eventually_atTop.mpr ⟨c, fun _ => r.mono⟩
  obtain ⟨C,r,hC⟩ := (ev.and (eventually_ge_atTop 0)).exists
  refine ⟨C,hC, ?_⟩
  intro M h reg
  refine (res h.fp reg).regular h T (fun v => (VB v).fp.qc) ?_ ?_
  · intro A B C u v s va vb vc
    obtain ⟨_,_,t⟩ := s.dual va.fp vb.fp vc
    exact (t.fwd f vc.dual.fp.qc vb.dual.fp.qc va.dual.fp.qc).dual
      (vc.dual.fwd f).fp (vb.dual.fwd f).fp (va.dual.fwd f)
  · intro a ha n
    let L' := L ^ (-a)
    have e : ((powerTerm L a n).dual.fwd f).Equiv
        (ModSh.pi fun _ : Fin n => L'.toMod.dual.fwd f) :=
      ((piDual fun _ => L'.fp).fwd f).trans (fwdPi _ f).symm
    exact (Regular.pi fun _ : Fin n => r a ha).of_equiv
      (e.dual.trans (piDual fun _ => (L'.vb.dual.fwd f).fp)).symm

lemma regular_push_dual (pol : L.Polarized) (pol' : K.Polarized) {q : ℤ}
    (e : (f.lineMap K).Isomorphic (L ^ q)) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : X.Mod} {b d : ℤ}, M.VB → M.dual.Regular L b →
      b ≤ q*d → (M.fwd f).dual.Regular K (d+C) := by
  have := pol'.noetherian
  obtain ⟨C,hC,t⟩ := regular_dpd_zero f pol pol'
  refine ⟨C,hC, ?_⟩
  intro M b d h r hd
  have j : (f.lineMap (K^d)).Isomorphic (L^(q*d)) := by
    rw [map_zpow,zpow_mul]
    exact e.zpow d
  have r' : (M.dual.twist (f.lineMap (K^d))).Regular L 0 :=
    ((r.twist _).of_equiv (M.dual.twistIso j).symm).mono (by omega)
  have e₁ : ((M.dual.twist (f.lineMap (K^d))).dual.fwd f).Equiv
      ((M.fwd f).twist (K^d)⁻¹) :=
    ((((h.dual.fp.twistDual _).trans (h.bidual.symm.twist _)).trans
      (M.twistCongr (map_inv _ _).symm)).fwd f).trans (M.fwdTwist f _).symm
  rw [add_comm]
  apply Regular.of_twist
  exact (t (h.dual.twist _) r').of_equiv <| e₁.dual.trans <|
    ((h.fwd f).fp.twistDual _).trans ((M.fwd f).dual.twistCongr (inv_inv _))

lemma bound_push (pol : L.Polarized) (pol' : K.Polarized) {q : ℤ}
    (e : (f.lineMap K).Isomorphic (L ^ q)) (hq : 0 < q) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : X.Mod} {b d : ℤ}, M.HasBound L b →
      b ≤ q*d → (M.fwd f).HasBound K (d+C) := by
  have := pol'.noetherian
  obtain ⟨C,hC,t⟩ := regular_push_dual f pol pol' e
  exact ⟨C,hC, fun h hd =>
    ⟨h.vb.fwd f, (h.regular.fwd f h.vb.fp.qc e hq hd).mono (by omega),
      t h.vb h.regular_dual hd⟩⟩

end LineBundle.Polarized
end OAI.NumberTheory.Transcendence
