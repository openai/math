module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Ordinary
public import OAI.NumberTheory.Langlands.BlochKato.Section.Aut
public import Mathlib.Topology.MetricSpace.Isometry
import all OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Boundary
import all OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ModelTwist

/-!
# Symmetries of family systems

Each automorphism of F acts by isometries on generic cuts, and
naturally on models. This is the basis for nominal actions.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology

namespace Gap

universe u
variable {A : Type u} [CompleteLattice A] [MeetCont A] (e : A ≃o A)
variable {ι : Type*} {f : Filter ι} {g : ι → Gap A} {κ : Type*} {F : Filter κ} {G : κ → Gap A}

/-- Equivariance comparison via limiting costs. -/
theorem reg_le_of_cost (h : ∀ x y, cost f g (e x) (e y) ≤ cost F G x y) (x y) :
    reg f g (e x) (e y) ≤ reg F G x y := by
  refine Minor.le_sup (C := cost F G) (h := fun a b => reg f g (e a) (e b)) ?_ x y
  exact {
    le := fun _ _ => ((minor_reg ..).le ..).trans (h ..)
    zero := fun hab => (reg ..).zero (e.monotone hab)
    tri := fun _ _ _ => (reg ..).triangle ..
    lower := fun d _ => by
      rw [OrderIso.map_iSup]
      exact (minor_reg ..).lower (d.mono_comp _ (g := e) e.monotone) _
  }

theorem reg_eq_of_cost (h : ∀ x y, cost f g (e x) (e y) = cost F G x y) (x y) :
    reg f g (e x) (e y) = reg F G x y := by
  apply le_antisymm (reg_le_of_cost e (fun _ _ => (h ..).le) _ _)
  have h' (x y) : cost F G (e.symm x) (e.symm y) ≤ cost f g x y := by
    simp only [← h, OrderIso.apply_symm_apply, le_refl]
  simpa using reg_le_of_cost e.symm h' (e x) (e y)

theorem reg_perm (h : ∀ i x y, g i (e x) (e y) = g i x y) (x y) :
    reg f g (e x) (e y) = reg f g x y :=
  reg_eq_of_cost e (by simp only [cost,h,implies_true]) x y

end Gap

namespace FamSym

variable {D : DivSys} {F : Fam D} (σ τ : F.Aut)

@[simp] theorem band (i a x y) : F.band i a (σ x) (σ y) = F.band i a x y := by
  unfold Fam.band
  apply Gap.reg_perm
  simp

@[simp] theorem beta (i x y) : F.beta i (σ x) (σ y) = F.beta i x y := by
  unfold Fam.beta
  exact Gap.reg_perm _ (σ.band i) ..

@[simp] theorem genGap (x y) : F.genGap (σ x) (σ y) = F.genGap x y := by
  unfold Fam.genGap
  split
  · unfold Fam.rawGen
    apply Gap.reg_perm
    simp
  · rfl

@[simp] theorem bdGap (x y) : F.bdGap (σ x) (σ y) = F.bdGap x y := by
  simp [Fam.bdGap]

@[simp] theorem bd (x) : σ (F.bd x) = F.bd (σ x) := by
  unfold Fam.bd
  split
  · refine eq_of_forall_le_iff fun y => ?_
    change y ≤ σ (F.bdGap.sat x) ↔ y ≤ F.bdGap.sat (σ x)
    rw [← OrderIso.symm_apply_le, Gap.Lower.le_sat_iff F.lower_bdGap,
      Gap.Lower.le_sat_iff F.lower_bdGap, ← σ.bdGap, OrderIso.apply_symm_apply]
  · rfl

theorem small {x} (h : F.Small x) : F.Small (σ x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,(σ.iso.monotone hp).trans_eq (σ.scalar _)⟩

theorem large {x} (h : F.Large x) : F.Large (σ x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,(σ.scalar _).symm.trans_le (σ.iso.monotone hp)⟩

/-- Symmetry action on models. -/
@[expose] def model : F.Model ≃o F.Model where
  toFun M := ⟨σ M.val, by rw [← σ.bd, M.closed], σ.small M.small, σ.large M.large⟩
  invFun M := ⟨σ⁻¹ M.val, by rw [← bd, M.closed], σ⁻¹.small M.small, σ⁻¹.large M.large⟩
  left_inv M := Fam.Model.ext (σ.inv_apply_apply _)
  right_inv M := Fam.Model.ext (σ.apply_inv_apply _)
  map_rel_iff' := σ.iso.le_iff_le

@[simp] theorem val_model (M) : (σ.model M).val = σ M.val := rfl

@[simp] theorem model_one (M) : ((1 : F.Aut).model) M = M := rfl
@[simp] theorem model_mul (M) : (σ * τ).model M = σ.model (τ.model M) := rfl
@[simp] theorem model_symm : σ.model.symm = σ⁻¹.model := by ext; rfl

@[simp] theorem model_line (d) : σ.model (F.line d) = F.line d := Fam.Model.ext (σ.scalar _)
@[simp] theorem model_free : σ.model F.free = F.free := σ.model_line _

@[simp] theorem turn (d x) : σ (F.turn d x) = F.turn d (σ x) := by
  simp only [Fam.turn_def, bd, OrderIso.map_iSup, cut]

@[simp] theorem twist_model (d M) : σ.model (twist d M) = twist d (σ.model M) := by
  by_cases h : F.HasTwists
  · ext
    rw [val_model,F.twist_correct h,F.twist_correct h,turn,val_model]
  · rw [Fam.twistInst,dite_eq_right h]
    rfl

end FamSym

/-- Isometric extension from densely parametrized subsets. -/
theorem extend_isometry {A B C : Type*} [PseudoMetricSpace B] [MetricSpace C]
    [CompleteSpace C] {i : A → B} {f : A → C} (hi : DenseRange i)
    (hf : ∀ x y, dist (f x) (f y) = dist (i x) (i y)) :
    ∃ g, Isometry g ∧ ∀ x, g (i x) = f x := by
  let := PseudoMetricSpace.induced i inferInstance
  have ui : IsUniformInducing i :=
    ((isometry_iff_dist_eq (f := i)).mpr (fun _ _ => rfl)).isUniformInducing
  have uc := ((isometry_iff_dist_eq (f := f)).mpr hf).uniformContinuous
  have cg := (uniformContinuous_uniformly_extend ui hi uc).continuous
  have e := (ui.isDenseInducing hi).extend_eq uc.continuous
  exact ⟨_, isometry_iff_dist_eq.mpr (hi.induction_on₂
    (isClosed_eq ((cg.comp continuous_fst).dist (cg.comp continuous_snd)) continuous_dist)
    (by simpa only [e] using hf)), e⟩

namespace FamSym

variable {D : DivSys} {F : Fam D} (σ τ : F.Aut)

private theorem exists_generic : ∃ g : F.Generic → F.Generic, Isometry g ∧
    ∀ x, g (F.gen x) = F.gen (σ x) :=
  extend_isometry F.dense_gen (by simp [dist_eq_rdist, rdist, F.gap_gen])

private def gmap : F.Generic → F.Generic := σ.exists_generic.choose
private theorem iso_gmap : Isometry σ.gmap := σ.exists_generic.choose_spec.1
private theorem gmap_gen (x) : σ.gmap (F.gen x) = F.gen (σ x) := σ.exists_generic.choose_spec.2 x

private theorem gap_gmap : ∀ x y, gap (σ.gmap x) (σ.gmap y) = gap x y := by
  refine F.dense_gen.induction_on₂ (isClosed_eq ?_ continuous_gap) ?_
  · exact continuous_gap.comp (σ.iso_gmap.continuous.prodMap σ.iso_gmap.continuous)
  · simp [gmap_gen, F.gap_gen]

/-- Symmetry action on generic cuts. -/
def generic : F.Generic ≃o F.Generic where
  toFun := σ.gmap
  invFun := σ⁻¹.gmap
  left_inv x := F.dense_gen.induction_on x
    (isClosed_eq (σ⁻¹.iso_gmap.continuous.comp σ.iso_gmap.continuous) continuous_id)
    (by simp [gmap_gen])
  right_inv x := F.dense_gen.induction_on x
    (isClosed_eq (σ.iso_gmap.continuous.comp σ⁻¹.iso_gmap.continuous) continuous_id)
    (by simp [gmap_gen])
  map_rel_iff' {x y} := by
    change σ.gmap x ≤ σ.gmap y ↔ _
    rw [← gap_eq_zero,gap_gmap,gap_eq_zero]

theorem isometry_generic : Isometry σ.generic := σ.iso_gmap

@[simp] theorem generic_gen (x) : σ.generic (F.gen x) = F.gen (σ x) := σ.gmap_gen x
@[simp] theorem gap_generic (x y) : gap (σ.generic x) (σ.generic y) = gap x y := σ.gap_gmap ..
@[simp] theorem rk_generic (x) : rk (σ.generic x) = rk x := by
  simpa [gap] using σ.gap_generic x ⊥
@[simp] theorem generic_symm : σ.generic.symm = σ⁻¹.generic := by ext; rfl

@[simp] theorem generic_one (x) : ((1 : F.Aut).generic) x = x :=
  F.dense_gen.induction_on x
    (isClosed_eq (isometry_generic _).continuous continuous_id) (by simp)
@[simp] theorem generic_mul (x) : (σ * τ).generic x = σ.generic (τ.generic x) :=
  F.dense_gen.induction_on x
    (isClosed_eq (isometry_generic _).continuous
      (σ.isometry_generic.continuous.comp τ.isometry_generic.continuous)) (by simp)

@[simp] theorem rep (x) : σ (F.rep x) = F.rep (σ.generic x) := by
  refine eq_of_forall_le_iff fun y => ?_
  rw [← OrderIso.symm_apply_le, ← F.gen_gc, ← F.gen_gc, ← σ.generic.le_iff_le, generic_gen,
    OrderIso.apply_symm_apply]

@[simp] theorem actual_generic (x) : F.Actual (σ.generic x) ↔ F.Actual x := by
  rw [Fam.Actual, Fam.Actual, ← rep, ← generic_gen, σ.generic.injective.eq_iff]

@[simp] theorem sect (M x y) : σ (M.sect x y) = (σ.model M).sect (σ.generic x) (σ.generic y) := by
  simp [Fam.Model.sect]

@[simp] theorem model_spec (M N x) :
    σ.model (M.spec N x) = (σ.model M).spec (σ.model N) (σ.generic x) := by
  ext; simp

@[simp] theorem hilb (M x y w) :
    (σ.model M).hilb (σ.generic x) (σ.generic y) w = M.hilb x y w := by
  rw [Fam.Model.hilb,Fam.Model.hilb,← sect,← rep,FamSym.ell]

@[simp] theorem charge (M i x) : (σ.model M).charge i (σ.generic x) = M.charge i x := by
  refine iInf_congr fun a => ?_
  rw [val_model, ← rep, ← OrderIso.map_inf, rk_generic]
  nth_rw 1 [← σ.iso.map_bot]
  rw [band]

@[simp] theorem charges (M) : (σ.model M).charges = M.charges := by
  ext i
  simpa [Fam.Model.charges] using congrArg EReal.toReal (σ.charge M i ⊤)

@[simp] theorem chargesOn (M x y) :
    (σ.model M).chargesOn (σ.generic x) (σ.generic y) = M.chargesOn x y := by
  ext i
  simp [Fam.Model.chargesOn]

@[simp] theorem resid (M x y w) :
    (σ.model M).resid (σ.generic x) (σ.generic y) w = M.resid x y w := by
  simp [Fam.Model.resid,Fam.Model.poly]

@[simp] theorem chiOn (M x y) :
    (σ.model M).chiOn (σ.generic x) (σ.generic y) = M.chiOn x y := by
  simp [Fam.Model.chiOn]

@[simp] theorem chi (M) : (σ.model M).chi = M.chi := by
  simpa [Fam.Model.chi] using σ.chiOn M ⊥ ⊤

end FamSym

end OAI.NumberTheory.Langlands.BlochKato.Section
