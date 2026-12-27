module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Relabel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Matrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Contract.ContractAccess

/-!
## Support and relabeling

Supported operators or relations are fixed over the indicated axes. Among
globally supported **tame rational** (or finite relation), this criterion
characterizes support on a countable set.
For general axis sets apply the test on some countable subset.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory P3.Support

variable (R : Realization) {S : Set ℝ} {f : End R.W.arch}

theorem realSupport_fixed (hf : f ∈ R.realSupport S) :
    Fixed R.axis R.archAction.operPerm S f := by
    rw [Contract.eq_realSupport] at hf
    exact R.program.real_fixed hf

theorem Λsupport_fixed {f : R.W.Λ} (hf : f ∈ R.Λsupport S) :
    Fixed R.axis R.archAction.operPerm S (R.W.actArch f) :=
  R.realSupport_fixed (R.arch_of_mem_Λsupport hf)

theorem Λsupport_of_fixed {f : R.W.Λ}
    (hs : S.Countable) (hf : f ∈ R.Λsupport Set.univ)
    (h : Fixed R.axis R.archAction.operPerm S (R.W.actArch f)) :
    f ∈ R.Λsupport S := by
    rw [Contract.eq_Λsupport] at hf ⊢
    refine R.program.rational_fixed_iff.mpr ⟨hf,S,hs,.rfl,fun g hg => ?_⟩
    exact Digits.arch_injective R (h g hg)

theorem Λsupport_fixed_iff {f : R.W.Λ} :
    f ∈ R.Λsupport S ↔ f ∈ R.Λsupport Set.univ ∧
      ∃ T ⊆ S, T.Countable ∧ Fixed R.axis R.archAction.operPerm T (R.W.actArch f) := by
  constructor
  · intro h
    obtain ⟨T,hT,hc,hf⟩ := R.Λsupport_countable h
    exact ⟨R.Λsupport_mono (Set.subset_univ _) h,T,hT,hc,R.Λsupport_fixed hf⟩
  · rintro ⟨h,T,hT,hc,hf⟩
    exact R.Λsupport_mono hT (R.Λsupport_of_fixed hc h hf)

variable (m : ℕ) [NeZero m] {I : Type} [Finite I] {A : Subobject (Power (R.Wmod m) I)}

theorem relations_fixed (hA : (R.relations m S).Good A) :
    Fixed R.axis ((R.modAction m).power I).subPerm S A := by
    rw [Contract.eq_relations] at hA
    exact R.program.system_fixed hA

theorem relations_of_fixed (hs : S.Countable) (hA : (R.relations m Set.univ).Good A)
    (h : Fixed R.axis ((R.modAction m).power I).subPerm S A) :
    (R.relations m S).Good A := by
    rw [Contract.eq_relations] at hA ⊢
    exact R.program.system_of_fixed hs hA h

variable {F : End (R.Wmod m)}

theorem finiteSupport_fixed (hF : F ∈ R.finiteSupport m S) :
    Fixed R.axis (R.modAction m).endPerm S F :=
  (PPSystem.fixed_mem ..).mp
    (show (PPSystem.fixed R.axis (R.modAction m) S).Good (graphRel F.asHom) from
      R.relations_fixed m (A := graphRel F.asHom) hF)

theorem finiteSupport_of_fixed (hs : S.Countable) (hF : F ∈ R.finiteSupport m Set.univ)
    (h : Fixed R.axis (R.modAction m).endPerm S F) : F ∈ R.finiteSupport m S := by
  have hg : F ∈ (PPSystem.fixed R.axis (R.modAction m) S).maps :=
    (PPSystem.fixed_mem ..).mpr h
  exact R.relations_of_fixed m (A := graphRel F.asHom) hs hF hg

end BSD.P2.Realization

namespace BSD.P3.Vol.Ban.Reiso

open _root_.CategoryTheory CategoryTheory Probe Precision

universe u
variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜] {X X' Y Y' W W' : Ban 𝕜 P}
variable {σ : P.Relabel} (e : Reiso σ X X') (d : Reiso σ Y Y') (w : Reiso σ W W')

theorem part_feasible (o : X ⟶ W) (f : X ⟶ Y) (r : ℝ) :
    w.part (feasible o f r) = feasible (e.arrow w o) (e.arrow d f) r := by
  unfold feasible
  rw [Relabel.Iso.part_image e.toIso, map_inf, Relabel.Iso.part_preimage _ d.toIso,
      part_ball, part_ball, arrow_hom, arrow_hom]

variable {m n : Type} [Finite m] [Finite n] (A : Matrix n m (End X))

theorem arrow_matrixPi :
    (pi (fun _ : m => e)).arrow (pi (fun _ : n => e)) (matrixPi A) =
      matrixPi (A.map e.oper) := by
  rw [eq_matrixPi_iff]
  intro i j
  rw [←arrow_ι (fun _ => e) j, ←arrow_π (fun _ => e) i, ←arrow_comp, ←arrow_comp,
      ι_matrixPi_π]
  rfl

theorem part_feasibleMat (i : m) (r : ℝ) :
    e.part (feasibleMat A i r) = feasibleMat (A.map e.oper) i r := by
  unfold feasibleMat
  rw [part_feasible (pi (fun _ => e)) (pi (fun _ => e)), arrow_matrixPi, arrow_π]

end BSD.P3.Vol.Ban.Reiso

namespace BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory P3.Support P3.Precision

variable (R : Realization) {m n : Type} [Finite m] [Finite n]
    {A : Matrix n m (End R.W.arch)}

theorem feasibleMat_fixed {S : Set ℝ} (h : ∀ i j, A i j ∈ R.realSupport S)
    (i : m) (r : ℝ) :
    Fixed R.axis R.archAction.toAction.partPerm S (feasibleMat A i r) := by
  intro g hg
  change (R.archAction.reiso g).part _ = _
  have he : A.map (R.archAction.reiso g).oper = A :=
    Matrix.ext fun i j => R.realSupport_fixed (h i j) g hg
  rw [(R.archAction.reiso g).part_feasibleMat, he]

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
