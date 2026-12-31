module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTail
import OAI.NumberTheory.Langlands.AFExact

/-!
# Generating samples — modularity in the horizontal presentation
(cf. `ArithmeticIntersections.KernelSource.SeeLattice` in observation ambient)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

open CategoryTheory.Langlands

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} (k : Film i t)

variable {X Y : H}

include k in
theorem right_exact (X : H) : (tRight (i X)).Exact :=
  letI := (k.neutral X).isBundle
  R.exact_right _

theorem mono {w} (hw : 0 < w) : Monotone (k.still hw (X := X)) :=
  fun _ _ h => inf_eq_left.mp ((k.inf hw ..).symm.trans
    (congrArg _ (inf_eq_left.mpr h)))

theorem push_le {w} (hw : 0 < w) (S : Sb (i X)) (f : Mor X Y) :
    (t.T hw ◁ₐ f).push (k.still hw S) ≤ k.still hw ((i.map f).push S) := by
  rw [Mor.push_le_iff,← k.pull]
  exact k.mono hw (Mor.push_le_iff.mp le_rfl)

theorem hit_sub (U : Sb X) :
    k.Hit (i.sub U) (fun w => (tLeft (t.T w.2)).sub U) where
  le w := by
    change (t.T w.prop ◁ₐ U.incl).range ≤ k.still _ (i.map U.incl).range
    simpa [k.top] using k.push_le w.prop ⊤ U.incl
  tends := by
    apply tendsto_const_nhds.congr
    intro w
    have e : (len H).sb ((tLeft (t.T w.prop)).sub U) = len H (t.T w.prop ⊗ₒ U.obj) :=
      (len H).rk_monic ((tLeft_exact _).map_monic U.incl_monic)
    have f : R.chi w (i.sub U).obj = _ :=
      R.chi_range_of_monic _ (k.exact.map_monic U.incl_monic)
    rw [e,f,len_tObj,k.width,(k.neutral _).chi,k.rank,sub_self]

variable {k} [R.Coherent] {S T : Sb (i X)}
    {a b : ∀ w : Wide, Sb (t.T w.2 ⊗ₒ X)}

private theorem pair_aux (ha : ∀ w, a w ≤ k.still w.2 S)
    (hb : ∀ w, b w ≤ k.still w.2 T)
    (hs : Tendsto (fun w => ((len H).sb (a w) - R.chi w S.obj) +
      ((len H).sb (b w) - R.chi w T.obj)) wide (𝓝 0)) :
    k.Hit S a ∧ k.Hit T b := by
  have h := hs.sub ((R.tendsto_capacity_sub_chi T.obj).comp tendsto_wide)
  rw [sub_self] at h
  have h₁ : k.Hit S a := by
    refine ⟨ha, tendsto_of_tendsto_of_tendsto_of_le_of_le h
      ((R.tendsto_capacity_sub_chi S.obj).comp tendsto_wide)
      (fun w => sub_le_iff_le_add.mpr (add_le_add le_rfl ?_)) (fun w => ?_)⟩
    · exact sub_le_sub ((Length.sb_mono _ (hb w)).trans (k.bound ..)) le_rfl
    · exact sub_le_sub ((Length.sb_mono _ (ha w)).trans (k.bound ..)) le_rfl
  exact ⟨h₁,hb,by simpa using hs.sub h₁.tends⟩

theorem Hit.lattice (ha : k.Hit S a) (hb : k.Hit T b) :
    k.Hit (S ⊔ T) (fun w => a w ⊔ b w) ∧ k.Hit (S ⊓ T) (fun w => a w ⊓ b w) := by
  refine pair_aux (fun w => sup_le ((ha.le w).trans (k.mono _ le_sup_left))
    ((hb.le w).trans (k.mono _ le_sup_right))) (fun w => ?_) ?_
  · rw [k.inf]; exact inf_le_inf (ha.le w) (hb.le w)
  have h := ha.tends.add hb.tends
  rw [add_zero] at h
  exact h.congr fun w => by
    symm
    rw [sub_add_sub_comm,Length.modular,R.chi_sup_add_chi_inf,sub_add_sub_comm]

omit [R.Coherent] in
theorem hit_ker (k : Film i t) (f : Mor X Y) :
    k.Hit (i.map f).ker (fun w => (t.T w.2 ◁ₐ f).ker) := by
  rw [← k.exact.sub_ker f]
  convert k.hit_sub f.ker using 1
  exact funext fun w => ((tLeft_exact _).sub_ker f).symm

theorem Hit.push (ha : k.Hit S a) (f : Mor X Y) :
    k.Hit ((i.map f).push S) (fun w => (t.T w.2 ◁ₐ f).push (a w)) where
  le w := (Mor.push_mono _ (ha.le w)).trans (k.push_le ..)
  tends := by
    have h := ha.tends.sub (ha.lattice (k.hit_ker f)).2.tends
    rw [sub_self] at h
    refine h.congr fun w => ?_
    rw [sub_sub_sub_comm, R.chi_push, sub_eq_iff_eq_add.mpr
      ((len H).sb_push_add (t.T w.2 ◁ₐ f) (a w)).symm]

theorem Hit.pull (ha : k.Hit S a) (f : Mor Y X) :
    k.Hit ((i.map f).pull S) (fun w => (t.T w.2 ◁ₐ f).pull (a w)) where
  le w := by rw [k.pull]; exact Mor.pull_mono _ (ha.le w)
  tends := by
    have hb : k.Hit (i.map f).range (fun w => (t.T w.2 ◁ₐ f).range) := by
      rw [← k.exact.sub_range f]
      convert k.hit_sub f.range using 1
      exact funext fun w => ((tLeft_exact _).sub_range f).symm
    have h := (ha.lattice hb).2.tends.add (k.hit_ker f).tends
    rw [add_zero] at h
    exact h.congr fun w => by
      rw [sub_add_sub_comm, R.chi_pull, Length.sb_pull, add_comm (R.chi _ _)]

omit [R.Coherent] in
theorem Hit.tensor (ha : k.Hit S a) (Y : H) :
    k.Hit ((i.mul X Y).hom.push ((tRight (i Y)).sub S))
      (fun w => (tAssoc _ _ _).hom.push ((tRight Y).sub (a w))) where
  le w := (Mor.push_mono _ ((tRight Y).sub_mono (ha.le w))).trans (k.tensor ..)
  tends := by
    have h := ha.tends.mul_const (len H Y)
    rw [zero_mul] at h
    refine h.congr fun w => ?_
    rw [R.chi_push_of_monic _ (i.mul ..).hom_monic,
      (len H).sb_push_monic (tAssoc ..).hom_monic]
    have e : R.chi w ((tRight (i Y)).sub S).obj = _ :=
      R.chi_range_of_monic _ ((k.right_exact Y).map_monic S.incl_monic)

    change _ = R.chi w (S.obj ⊗ₒ i Y) at e
    have d : (len H).sb ((tRight Y).sub (a w)) = len H ((a w).obj ⊗ₒ Y) :=
      (len H).rk_monic ((tRight_exact _).map_monic (a w).incl_monic)
    rw [d,e,(k.neutral Y).chi_tensor_left,k.rank,len_tObj,sub_mul]
    rfl

theorem Hit.still (ha : k.Hit S a) : k.Hit S (fun w => k.still w.2 S) where
  le _ := le_rfl
  tends :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ha.tends
      ((R.tendsto_capacity_sub_chi _).comp tendsto_wide)
      (fun w => sub_le_sub ((len H).sb_mono (ha.le w)) le_rfl)
      (fun _ => sub_le_sub (k.bound ..) le_rfl)

omit [R.Coherent] in
theorem Hit.slack (ha : k.Hit S a) (hb : k.Hit S b) :
    Tendsto (fun w => (len H).sb (a w) - (len H).sb (b w)) wide (𝓝 0) := by
  simpa using ha.tends.sub hb.tends

end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
