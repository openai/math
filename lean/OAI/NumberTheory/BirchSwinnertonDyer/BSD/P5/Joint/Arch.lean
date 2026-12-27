module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Equalize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.LatRat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.LatRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.AdicDenom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rank


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

open Limits Det Probe.RAb

attribute [-simp] End.one_def End.mul_def

variable {S : Probe} [S.Saturated] {B : Lat S}

section

/-! ## Modulus of integral endomorphisms, and complexification -/

private lemma index_aux {M : Lat S} (g : M ⟶ M) (hg : g.Integral)
    [IsIso g.arch.hom] : 0 ≤ logDet g.arch.hom := by
  have : Mono (g.disc hg) := by
    have : Mono (g.disc hg ≫ M.incl) := by rw [Lat.Hom.disc_incl]; infer_instance
    exact mono_of_mono _ M.incl
  have : IsIso (Form.tgtMap (g.form hg)) :=
    inferInstanceAs (IsIso g.arch.hom)
  have h := Form.index (g.form hg)
  change logDet g.arch.hom + _ - _ =
    (cokernel (g.disc hg)).entropy.toReal - (kernel (g.disc hg)).entropy.toReal at h
  rw [add_sub_cancel_right, entropy_eq_zero.mpr (isZero_kernel_of_mono _),
    ENNReal.toReal_zero, sub_zero] at h
  rw [h]
  exact ENNReal.toReal_nonneg

/-- Complexified archimedean realization on endomorphisms. -/
def cx (B : Lat S) : End B →ₐ[ℚ] End B.arch.complex :=
  let g : End B →+* End B.arch.complex :=
    (Lat.archFunctor S ⋙ Ban.complexify S).mapEndRingHom B
  { g with
    commutes' := DFunLike.congr_fun
      (show g.comp (algebraMap ℚ (End B)) = algebraMap _ _ by apply Subsingleton.elim) }

lemma cx_apply (f : End B) : (cx B f).coeHom = f.coeHom.arch.complex := rfl

open Channels

private def d (x : End B.arch.complex) := (D x.coeHom).toReal / 2
private def r (x : End B.arch.complex) := (Ban.rk x.coeHom).toReal / 2

private lemma arch_log : Log (d (B := B)) r where
  mul x y hx hy := by
    have := (End.isUnit_iff _).mp hx
    have := (End.isUnit_iff _).mp hy
    unfold d
    rw [End.coeHom_mul, D_comp_real (.finite B.finite.complex) (.finite B.finite.complex),
      add_comm, add_div]
  dil e he z hz := by
    unfold d r
    rw [End.coeHom_add, End.coeHom_one, End.coeHom_smul,
      D_idempotent (congrArg End.coeHom he) (ne_top_of_le_ne_top
        B.finite.complex.rank_ne_top (Ban.rk_le_source _)) hz, EReal.toReal_coe]
    ring

private lemma d_cx (x : End B) :
    d (cx B x) = (D x.coeHom.arch).toReal := by
  unfold d
  rw [cx_apply, D_complex (.finite B.finite)]
  cases D x.coeHom.arch <;> simp [← EReal.coe_add]

private lemma r_cx (x : End B) :
    r (cx B x) = x.coeHom.rank := by
  unfold r
  rw [cx_apply, Ban.rk_complex, ENNReal.toReal_mul, Ban.rk_toReal_eq_dim_image B.finite]
  rw [ENNReal.toReal_ofNat, mul_div_cancel_left₀ _ (by norm_num)]
  rfl

/-! ## Integral operators on an enlarged lattice -/

section
open Lat

private def lifts (X Y : Lat S) : AddSubgroup (X.arch ⟶ Y.arch) where
  carrier := {f | ∃ g, HasDisc X Y f g}
  zero_mem' := ⟨_, hasDisc_zero ..⟩
  add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, k⟩; exact ⟨_,h.add k⟩
  neg_mem' := by rintro _ ⟨_, h⟩; exact ⟨_,h.neg⟩

private lemma enlarged {X Y Z : Lat S} (f : X ⟶ Y) (g : Y.arch ⟶ Z.arch) :
    g ∈ lifts f.enlarged Z ↔ g ∈ lifts Y Z ∧ f.arch ≫ g ∈ lifts X Z := by
  constructor
  · rintro ⟨a, ha⟩
    change a ≫ Z.incl = f.embedded ≫ g.hom at ha
    exact ⟨⟨Form.srcMap f.enlargeR ≫ a, by
      rw [HasDisc, Category.assoc, ha, Hom.enlargeR_embedded_assoc]⟩,
      ⟨Form.srcMap f.enlargeL ≫ a, by
      rw [HasDisc, Category.assoc, ha, Hom.enlargeL_embedded_assoc, Ban.comp_hom]⟩⟩
  · rintro ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
    rw [HasDisc, Ban.comp_hom] at ha
    rw [HasDisc] at hb
    have e : f.left ≫ a = f.right ≫ b := by
      rw [← cancel_mono Z.incl, Category.assoc, Category.assoc, ha, hb,
        Hom.right_incl_assoc]
    let p := f.enlarge_push_disc
    refine ⟨p.desc a b e, ?_⟩
    change _ ≫ _ = f.embedded ≫ _
    apply p.hom_ext
    · rw [IsPushout.inl_desc_assoc, Hom.enlargeL_embedded_assoc, ha]
    · rw [IsPushout.inr_desc_assoc, Hom.enlargeR_embedded_assoc, hb]

-- Sum B and its images under s, specifying the universal property.
private lemma sum_lat (s : Finset (End B)) :
    ∃ M incl h, ∀ (Y : Lat S) (g : B.arch ⟶ Y.arch),
      g ∈ lifts ⟨M, B.arch, incl, h⟩ Y ↔
        g ∈ lifts B Y ∧ ∀ x ∈ s, x.coeHom.arch ≫ g ∈ lifts B Y := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨_,_, B.isLatticeMap, fun Y g => ?_⟩
    change g ∈ lifts B Y ↔ _
    simp
  | @insert x s _ ih =>
    obtain ⟨M, incl, h, ih⟩ := ih
    let L : Lat S := ⟨M, B.arch, incl, h⟩
    obtain ⟨b, hb⟩ := ((ih L _).mp ⟨_, hasDisc_id L⟩).1
    let f := x.coeHom ≫ ofDisc B L _ _ hb
    refine ⟨_,_, f.enlarged.isLatticeMap, fun Y g => ?_⟩
    have ef : f.arch = x.coeHom.arch := Category.comp_id _
    erw [enlarged f g, ef, ih Y g, Finset.forall_mem_insert]
    tauto

private lemma integral (x : End B) (hx : IsUnit x) (hi : IsIntegral ℤ x) :
    0 ≤ d (cx B x) := by
  obtain ⟨s, hs⟩ := hi.fg_adjoin_singleton
  obtain ⟨M, incl, h, hM⟩ := sum_lat s
  let L : Lat S := ⟨M, B.arch, incl, h⟩
  let A := Algebra.adjoin ℤ ({x} : Set (End B))
  have lifts_all (y : End B) (hy : y ∈ A) : y.coeHom.arch ∈ lifts B L := by
    change y ∈ A.toSubmodule at hy
    dsimp only [A] at hy
    rw [← hs] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      have := ((hM L _).mp ⟨_, hasDisc_id L⟩).2 y hy
      rwa [Category.comp_id] at this
    | zero => exact (lifts B L).zero_mem
    | add _ _ _ _ hy hz => exact (lifts B L).add_mem hy hz
    | smul n _ _ hy => exact (lifts B L).zsmul_mem hy n
  have lift_x : x.coeHom.arch ∈ lifts L L := by
    have hxa : x ∈ A := Algebra.self_mem_adjoin_singleton ℤ x
    refine (hM _ _).mpr ⟨lifts_all x hxa, fun y hy => lifts_all (x*y) (A.mul_mem hxa ?_)⟩
    change y ∈ (Algebra.adjoin ℤ ({x} : Set (End B))).toSubmodule
    rw [← hs]
    exact Submodule.subset_span hy
  obtain ⟨a, ha⟩ := lift_x
  have := (End.isUnit_iff _).mp hx
  rw [d_cx, D_eq_logDet _ B.finite, EReal.toReal_coe]
  let f := ofDisc L L _ a ha
  have : IsIso f.arch.hom := inferInstanceAs (IsIso x.coeHom.arch.hom)
  exact index_aux f (integral_ofDisc ..)

end

/-! ## Channel ranks in a number field corner -/

open scoped ComplexConjugate

section
variable {K : Type*} [Field K] [NumberField K] (τ : K × ℚ →ₐ[ℚ] End B)

private def flip (x : Split K) : Split K :=
  (fun i => conj (x.1 (conjug i)), conj x.2)

private lemma flip_add (x y : Split K) : flip (x+y) = flip x + flip y := by
  simp [flip]
  rfl

private lemma d_flip (x : Split K) :
    d (split ((cx B).comp τ) (flip x)) = d (split ((cx B).comp τ) x) := by
  have pair : ∃ f g : B.arch ⟶ B.arch,
      (split ((cx B).comp τ) x).coeHom = f.complex + Complex.I • g.complex ∧
      (split ((cx B).comp τ) (flip x)).coeHom = f.complex - Complex.I • g.complex := by
    induction x using split_induction with
    | zero =>
      have : flip (0 : Split K) = 0 := by ext <;> simp [flip]
      exact ⟨0,0,by simp, by simp [this]⟩
    | add x y hx hy =>
      obtain ⟨f,g,h₁,h₂⟩ := hx
      obtain ⟨p,q,h₃,h₄⟩ := hy
      refine ⟨f+p,g+q,?_,?_⟩
      · rw [map_add, End.coeHom_add, h₁, h₃, Ban.add_complex, Ban.add_complex, smul_add]
        abel
      · rw [flip_add, map_add, End.coeHom_add, h₂, h₄, Ban.add_complex, Ban.add_complex, smul_add]
        abel
    | gen x q z =>
      rw [show flip (z • (fun i : E K => i x, (q:ℂ))) =
          conj z • (fun i => i x, (q:ℂ)) by
        apply Prod.ext
        · ext i : 1; simp [flip, conjug_apply]
        · simp [flip]]
      let f := (τ (x,q)).coeHom.arch
      refine ⟨z.re • f, z.im • f, ?_, ?_⟩ <;>
        rw [map_smul, split_rat, AlgHom.comp_apply, End.coeHom_smul, cx_apply,
          Ban.smul_complex, Ban.smul_complex, ← Complex.coe_smul z.re,
          ← Complex.coe_smul z.im, smul_smul]
      · rw [← add_smul, mul_comm, Complex.re_add_im]
      · rw [← sub_smul, show (z.re:ℂ) - Complex.I * z.im = conj z by
          apply Complex.ext <;> simp]
  obtain ⟨f,g,h₁,h₂⟩ := pair
  unfold d
  rw [h₁, h₂, D_conj _ _ (.finite B.finite.complex)]

private lemma r_conjug (i : E K) :
    r (split ((cx B).comp τ) (projector (conjug i))) =
      r (split ((cx B).comp τ) (projector i)) := by
  classical
  have inv : Function.Involutive (conjug (K := K)) :=
    fun _ => AlgHom.ext (fun _ => by simp [conjug_apply])
  have h₁ : flip (projector i) = projector (conjug i) := by
    apply Prod.ext
    · ext j : 1; simp [flip, projector, Pi.single_apply, inv.eq_iff]
    · simp [flip, projector]
  have h₂ : flip (1 : Split K) = 1 := by ext <;> simp [flip]
  have h := d_flip τ (1 + projector i)
  rw [flip_add, h₁, h₂, map_add, map_add, map_one,
      arch_log.two _ ((proj_idem _).map _), arch_log.two _ ((proj_idem _).map _)] at h
  exact mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne' h

open NumberField

private lemma map_integral {C T : Type*} [Ring C] [Ring T] [Algebra ℤ C] [Algebra ℤ T]
    (f : C →+* T) (x : C) (hx : IsIntegral ℤ x) : IsIntegral ℤ (f x) := by
  let g : C →ₐ[ℤ] T := { f with
    commutes' := DFunLike.congr_fun
      (show f.comp (algebraMap ℤ _) = algebraMap _ _ from Subsingleton.elim ..) }
  obtain ⟨p,hp,h⟩ := hx
  refine ⟨p,hp,?_⟩
  change Polynomial.aeval (g x) p = _
  rw [Polynomial.aeval_algHom_apply]
  rw [← Polynomial.aeval_def] at h
  rw [h, map_zero]

private lemma arch_weight (i : E K) :
    r (split ((cx B).comp τ) (projector i)) = (τ (1, 0)).coeHom.rank / Module.finrank ℚ K := by
  rw [arch_log.weight, AlgHom.comp_apply, r_cx]
  refine dirichlet _ (r_conjug τ) ?_
  intro u
  have hu : IsUnit (u : K) := u.isUnit.map (algebraMap (𝓞 K) K)
  rw [← arch_log.formula _ _ hu.ne_zero]
  refine integral _ ((Prod.isUnit_iff.mpr ⟨hu, isUnit_one⟩).map τ) ?_
  apply map_integral τ.toRingHom
  let f : (𝓞 K) × ℤ →ₐ[ℤ] K × ℚ :=
    (((algebraMap (𝓞 K) K).toIntAlgHom).prodMap (Algebra.ofId ..))
  have hi := (IsIntegral.of_finite (R := ℤ) (u.val, (1:ℤ))).map f
  change IsIntegral ℤ (_, (Algebra.ofId ℤ ℚ) 1) at hi
  rwa [map_one] at hi

/-- Channel rank formula from arithmetic units.

The complex embedding channels of any number field corner have equal rank,
computable from the total. Left side uses half the real rank of a complex image. -/
theorem channel_rank (i : E K) :
    (Ban.rk (split ((cx B).comp τ) (projector i)).coeHom).toReal / 2 =
      (τ (1, 0)).coeHom.rank / Module.finrank ℚ K :=
  arch_weight τ i

end

end

/-! ## Joint operator algebra -/

open scoped TensorProduct

variable {J : Type*} [Ring J]

noncomputable def liftCoeff {C : Type*} [Ring C] [Algebra ℂ C]
    (s : J →+* C) : ℂ ⊗[ℤ] J →ₐ[ℂ] C :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ C) s.toIntAlgHom
    (fun _ _ => Algebra.commutes ..)

lemma liftCoeff_tmul {C : Type*} [Ring C] [Algebra ℂ C] (s : J →+* C) (z : ℂ) (a : J) :
    liftCoeff s (z ⊗ₜ a) = z • s a := by
  rw [liftCoeff, Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
