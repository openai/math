module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Multiplicity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Equalize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerLinear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Functoriality of projected Euler factors and point ranks
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Splinter

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common CategoryTheory
open scoped TensorProduct

abbrev Ink := Euler (FPlace ℚ) × Multiplicative ℕ

abbrev EndC (A : AV ℚ) := ℂ ⊗[ℤ] End A.toGS

/-- Projected Euler data, together with projected rank. -/
@[expose] def voice (A : AV ℚ) (e : EndC A) : Ink :=
  (A.projEuler e, .ofAdd (A.projRank e))

variable {A B : AV ℚ} {e : EndC A}

attribute [local instance] AV.fg

private def charge (A : AV ℚ) : EndC A →ₗ[ℂ] ℂ :=
  LinearMap.trace ℂ _ ∘ₗ (A.ptAction ℂ (algebraMap ℚ ℚ)).toLinearMap

private lemma charged (he : IsIdempotentElem e) :
    (A.projRank e : ℂ) = charge A e := by
  have h := he.map (A.ptAction ℂ (algebraMap ℚ ℚ))
  symm
  apply LinearMap.IsProj.trace
  refine ⟨fun x => ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact LinearMap.congr_fun h.eq x

private lemma second {a b : Multiplicative ℕ} (h : (a.toAdd : ℂ) = b.toAdd) : a = b :=
  Multiplicative.toAdd.injective (Nat.cast_injective h)

private lemma voice_zero (A : AV ℚ) : voice A 0 = 1 := by
  refine Prod.ext ?_ (second ?_)
  · funext v
    refine polynomial_eq_of_power_sums (A.projEuler_monic v 0) Polynomial.monic_one (fun n => ?_)
    change (A.projEuler 0).tr v n = _
    rw [GS.projEuler_tr v .zero]
    simp
  · simp [voice, charged .zero]

private lemma voice_add {b : EndC A} (he : IsIdempotentElem e) (hb : IsIdempotentElem b)
    (h : IsIdempotentElem (e + b)) : voice A (e + b) = voice A e * voice A b := by
  refine Prod.ext ?_ (second ?_)
  · funext v
    refine polynomial_eq_of_power_sums (A.projEuler_monic v (e + b))
      ((A.projEuler_monic v e).mul (A.projEuler_monic v b)) (fun n => ?_)
    change (A.projEuler (e + b)).tr v n = (A.projEuler e * A.projEuler b).tr v n
    rw [Euler.tr_mul (A.projEuler_monic v _).ne_zero (A.projEuler_monic v _).ne_zero,
      GS.projEuler_tr v h, GS.projEuler_tr v he, GS.projEuler_tr v hb, map_add]
  · simp [voice, charged h, charged he, charged hb]

lemma voice_sum {ι : Type*} {b : ι → EndC A} (h : OrthogonalIdempotents b) (s : Finset ι) :
    voice A (∑ i ∈ s, b i) = ∏ i ∈ s, voice A (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [voice_zero]
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.prod_insert his, ← ih]
    refine voice_add (h.idem i) h.isIdempotentElem_sum ?_
    rw [← Finset.sum_insert his]
    exact h.isIdempotentElem_sum

section
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {e : Module.End ℂ V} {d : Module.End ℂ W}
    (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] V)
    (h : e = g ∘ₗ f) (k : d = f ∘ₗ g)

private def send (h : e = g ∘ₗ f) (k : d = f ∘ₗ g) :
    LinearMap.range e →ₗ[ℂ] LinearMap.range d :=
  f.restrict (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, by rw [h, k]; rfl⟩)

private lemma there_back (he : IsIdempotentElem e) :
    send g f k h ∘ₗ send f g h k = LinearMap.id := by
  ext ⟨_, x, rfl⟩
  change (g ∘ₗ f) (e x) = e x
  rw [← h, ← Module.End.mul_apply, he]
end

lemma voice_swap {d : EndC B} (he : IsIdempotentElem e) (hd : IsIdempotentElem d)
    (f : ℂ ⊗[ℤ] (A.toGS ⟶ B.toGS)) (g : ℂ ⊗[ℤ] (B.toGS ⟶ A.toGS))
    (h : endAsHom e = tcomp g f) (k : endAsHom d = tcomp f g) :
    voice A e = voice B d := by
  refine Prod.ext ?_ (second ?_)
  · funext v
    let := padicComplex (auxPrime v)
    let H := GS.vpcCoeff (K := ℚ) (auxPrime v)
    have u : A.actVpC _ e = H.act g ∘ₗ H.act f := by
      rw [GS.actVpC_eq, h, CoeffRealization.act_comp]
    have w : B.actVpC _ d = H.act f ∘ₗ H.act g := by
      rw [GS.actVpC_eq, k, CoeffRealization.act_comp]
    change frobPoly true (A.projρVC (auxPrime v) e) v = frobPoly true (B.projρVC (auxPrime v) d) v
    refine frobPoly_equiv true (.ofLinearEquiv
      (.ofLinearMap (send _ _ u w) (send _ _ w u)
        (there_back _ _ w u (hd.map _)) (there_back _ _ u w (he.map _))) ?_) v
    exact fun s x => Subtype.ext (GS.vpcCoeff_comm (auxPrime v) f s x)
  · change (A.projRank e : ℂ) = B.projRank d
    rw [charged he, charged hd]
    simp only [charge, GS.ptAction, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      CoeffRealization.endAct_eq, h, k, CoeffRealization.act_comp]
    exact LinearMap.trace_comp_comm' _ _

lemma voice_conj {b : EndC A} (he : IsIdempotentElem e) (hb : IsIdempotentElem b)
    (h : IsConj e b) : voice A e = voice A b := by
  obtain ⟨u, h⟩ := h
  exact voice_swap he hb (endAsHom ((u : EndC A) * e)) (endAsHom ↑u⁻¹)
    (by rw [← endAsHom_mul, Units.inv_mul_cancel_left])
    (by rw [← endAsHom_mul, h.eq, Units.mul_inv_cancel_right])

abbrev EndQ (A : AV ℚ) := ℚ ⊗[ℤ] End A.toGS

/-- The factor cut out by a rational idempotent, up to isogeny. -/
structure Cut (A : AV ℚ) (e : EndQ A) where
  obj : AV ℚ
  i : ℚ ⊗[ℤ] (obj.toGS ⟶ A.toGS)
  q : ℚ ⊗[ℤ] (A.toGS ⟶ obj.toGS)
  top : endAsHom e = tcomp i q
  bot : tcomp q i = 1 ⊗ₜ 𝟙 _

theorem Cut.nonempty {e : EndQ A} (he : IsIdempotentElem e) : Nonempty (Cut A e) := by
  obtain ⟨⟨f, d⟩, h⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ _ 1) (endAsHom e)
  obtain ⟨X, q, i, hf⟩ := GS.exists_image f
  have := hf.fpqcExact.epi
  have := hf.mono
  let r := ((d : ℤ) : ℚ)
  have hr : r ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.property)
  have eqn : endAsHom e = r⁻¹ ⊗ₜ (q ≫ i) := by
    rw [← smul_right_inj hr, TensorProduct.smul_tmul', smul_eq_mul, mul_inv_cancel₀ hr, hf.fac]
    exact (Int.cast_smul_eq_zsmul ℚ _ _).trans h
  refine ⟨⟨⟨X, hf.isAV⟩, 1 ⊗ₜ i, r⁻¹ ⊗ₜ q, ?_, ?_⟩⟩
  · rw [eqn, tcomp_tmul, one_mul]
  rw [tcomp_tmul, mul_one]
  let L := Linear.comp (S := ℤ) _ _ _ q ∘ₗ (Linear.comp X X _).flip i
  have := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  apply Module.Flat.lTensor_preserves_injective_linearMap L (fun _ _ a =>
    (cancel_mono i).mp ((cancel_epi q).mp a))
  rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
  change r⁻¹ ⊗ₜ (q ≫ (i ≫ q) ≫ i) = 1 ⊗ₜ[ℤ] (q ≫ 𝟙 _ ≫ i)
  have z := congrArg endAsHom he.eq
  rw [endAsHom_mul, eqn, tcomp_tmul, Category.assoc] at z
  rw [Category.id_comp, Category.assoc, ← smul_right_inj (inv_ne_zero hr),
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one]
  exact z

open P5.Joint.Channels

@[expose] def vivid (A : AV ℚ) : EndQ A →ₐ[ℚ] EndC A :=
  (Algebra.TensorProduct.map (algebraMap ℚ ℂ).toIntAlgHom (AlgHom.id ℤ _)).toRingHom.toRatAlgHom

section

private def tint {X Y : GS ℚ} : ℚ ⊗[ℤ] (X ⟶ Y) →ₗ[ℤ] ℂ ⊗[ℤ] (X ⟶ Y) :=
  TensorProduct.map (algebraMap ℚ ℂ).toIntAlgHom.toLinearMap LinearMap.id

private lemma vivid_eq (x : EndQ A) :
    endAsHom (vivid A x) = tint (endAsHom x) := rfl

private lemma tint_comp {X Y Z : GS ℚ} (x : ℚ ⊗[ℤ] (Y ⟶ Z)) (y : ℚ ⊗[ℤ] (X ⟶ Y)) :
    tint (tcomp x y) = tcomp (tint x) (tint y) := by
  induction x with
  | add _ _ ih ik => simp [ih, ik]
  | tmul =>
    induction y with
    | add _ _ ih ik => simp [ih, ik]
    | tmul => simp [tint]

lemma Cut.voice_corner {e : EndQ A} (he : IsIdempotentElem e) (r : Cut A e) :
    voice A (vivid A e) = voice r.obj 1 := by
  refine voice_swap (he.map _) .one (tint r.q) (tint r.i) ?_ ?_
  · rw [vivid_eq, r.top, tint_comp]
  · rw [← tint_comp, r.bot]
    simp [tint]

variable {K : Type*} [Field K] [NumberField K]

/-- Single-channel projector for a *unital* field action. -/
@[expose] def ray (τ : K →ₐ[ℚ] EndQ A) (i : E K) : EndC A :=
  split ((vivid A).comp (τ.comp (AlgHom.fst ℚ K ℚ))) (projector i)

lemma ray_idem (τ : K →ₐ[ℚ] EndQ A) (i : E K) : IsIdempotentElem (ray τ i) :=
  (proj_idem i).map _

variable (σ : K × ℚ →ₐ[ℚ] EndQ A) (r : Cut A (σ (1, 0)))

/-- Transport to the cut, for a number field acting on a corner. -/
def Cut.light : K →ₐ[ℚ] EndQ r.obj :=
  let f : K →+* EndQ r.obj := {
    toFun := fun x => endAsHom.symm (tcomp r.q (tcomp (endAsHom (σ (x, 0))) r.i))
    map_one' := by
      rw [r.top, tcomp_assoc, r.bot, tcomp_id, r.bot, ← endAsHom_one]
      exact endAsHom.symm_apply_apply _
    map_zero' := by rw [show σ (0, 0) = 0 from map_zero σ]; simp
    map_add' x y := by
      rw [show (x+y, (0:ℚ)) = (x, 0)+(y, 0) by simp, map_add σ]; simp
    map_mul' x y := by
      apply endAsHom.injective
      rw [endAsHom_mul]
      simp only [LinearEquiv.apply_symm_apply, tcomp_assoc]
      rw [← tcomp_assoc r.i r.q, ← r.top, ← tcomp_assoc (endAsHom (σ (1, 0))),
        ← endAsHom_mul, ← map_mul, ← tcomp_assoc (endAsHom (σ (x, 0))),
        ← endAsHom_mul, ← map_mul]
      simp
  }
  f.toRatAlgHom

lemma Cut.voice_ray (i : E K) :
    voice A (split ((vivid A).comp σ) (projector i)) = voice r.obj (ray (r.light σ) i) := by
  let α := (vivid A).comp σ
  let β := (vivid r.obj).comp ((r.light σ).comp (AlgHom.fst ℚ K ℚ))
  have rat (x : K) : endAsHom (β (x, 0)) =
      tcomp (tint r.q) (tcomp (endAsHom (α (x, 0))) (tint r.i)) := by
    have : endAsHom (r.light σ x) = tcomp r.q (tcomp (endAsHom (σ (x, 0))) r.i) :=
      endAsHom.apply_symm_apply _
    change endAsHom (vivid _ (r.light σ x)) =
      tcomp _ (tcomp (endAsHom (vivid _ (σ (x, 0)))) _)
    rw [vivid_eq, vivid_eq, this, tint_comp, tint_comp]
  have complex (y : Split K) : endAsHom (split β (y.1, 0)) =
      tcomp (tint r.q) (tcomp (endAsHom (split α (y.1, 0))) (tint r.i)) := by
    induction y using split_induction with
    | zero =>
      rw [show ((0 : Split K).1, (0 : ℂ)) = 0 from rfl]
      simp
    | add x y ih ik =>
      rw [show ((x+y).1, (0:ℂ)) = (x.1, 0)+(y.1, 0) by simp]
      simp only [map_add, LinearMap.add_apply, ih, ik]
    | gen x q z =>
      change endAsHom (split β (z • (fun j : E K => j x), 0)) =
        tcomp _ (tcomp (endAsHom (split α (z • (fun j : E K => j x), 0))) _)
      rw [show (z • (fun j : E K => j x), (0:ℂ)) =
        z • ((fun j : E K => j x), ((0:ℚ) : ℂ)) by simp]
      simp only [map_smul, split_rat, LinearMap.smul_apply, rat]
  refine voice_swap ((proj_idem i).map (split α)) (ray_idem _ _)
    (tint r.q) (tcomp (endAsHom (split α (projector i))) (tint r.i)) ?_ (complex (projector i))
  have eqn : tcomp (tint r.i) (tint r.q) = endAsHom (α (1, 0)) := by
    rw [← tint_comp, ← r.top, ← vivid_eq]
    rfl
  rw [tcomp_assoc, eqn, ← endAsHom_mul, ← split_rat, ← map_mul]
  refine congrArg endAsHom (congrArg (split α) ?_)
  simp [projector]
  exact (mul_one _).symm

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Splinter
