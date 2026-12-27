module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rules
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! # Integration on the unit box

Unbundled. Intended especially for pullbacks by smooth cubes.
Includes Stokes (from the divergence theorem). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace Module MeasureTheory
open scoped Topology ContDiff ComplexOrder ComplexConjugate

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

variable {n m : ℕ}

section Box

def boxIntegral (a : (Room (Fin n → ℝ)).Form) : ℂ :=
  ∫ x in Icc 0 1, Blade.eval (List.ofFn (Pi.basisFun ℝ (Fin n))) (a x)

variable {a b : (Room (Fin n → ℝ)).Form}

theorem box_integrable (ha : ∀ x ∈ Icc 0 1, (Room (Fin n → ℝ)).Good a x)
    (vs : List (Fin n → ℝ)) :
    IntegrableOn (fun x => Blade.eval vs (a x)) (Icc 0 1) :=
  ContinuousOn.integrableOn_compact isCompact_Icc fun x hx =>
    ((ha x hx).eval vs).continuousAt.continuousWithinAt

theorem boxIntegral_interior (a : (Room (Fin n → ℝ)).Form) :
    boxIntegral a =
      ∫ x in interior (Icc 0 1), Blade.eval (List.ofFn (Pi.basisFun ℝ (Fin n))) (a x) := by
  rw [boxIntegral, ← pi_univ_Icc, interior_pi_set finite_univ]
  simp_rw [interior_Icc,pi_univ_Icc,volume_pi]
  exact setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc.symm

theorem boxIntegral_congr_interior (h : ∀ x ∈ interior (Icc 0 1), a x = b x) :
    boxIntegral a = boxIntegral b := by
  rw [boxIntegral_interior,boxIntegral_interior]
  exact setIntegral_congr_fun isOpen_interior.measurableSet fun x hx => congrArg _ (h x hx)

theorem boxIntegral_congr (h : ∀ x ∈ Icc 0 1, a x = b x) :
    boxIntegral a = boxIntegral b :=
  boxIntegral_congr_interior fun x hx => h x (interior_subset hx)

@[simp] theorem boxIntegral_zero (n : ℕ) : boxIntegral (n := n) 0 = 0 := by
  simp [boxIntegral]

theorem boxIntegral_add
    (ha : ∀ x ∈ Icc 0 1, (Room (Fin n → ℝ)).Good a x)
    (hb : ∀ x ∈ Icc 0 1, (Room (Fin n → ℝ)).Good b x) :
    boxIntegral (a+b) = boxIntegral a + boxIntegral b := by
  simp only [boxIntegral,Pi.add_apply,map_add]
  exact integral_add (box_integrable ha _) (box_integrable hb _)

theorem boxIntegral_smul (c : ℂ) (a : (Room (Fin n → ℝ)).Form) :
    boxIntegral (c • a) = c • boxIntegral a := by
  simp only [boxIntegral, Pi.smul_apply, map_smul, integral_smul]

theorem boxIntegral_bar (a : (Room (Fin n → ℝ)).Form) :
    boxIntegral ((Room _).bar a) = conj (boxIntegral a) := by
  unfold boxIntegral
  rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x => Blade.eval_bar _ (a x))

theorem boxIntegral_part (a : (Room (Fin n → ℝ)).Form) :
    boxIntegral ((Room _).part n a) = boxIntegral a := by
  unfold boxIntegral
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  erw [Stage.part_apply, Blade.eval_part, List.length_ofFn, _root_.ite_eq_left rfl]

theorem boxIntegral_eq_zero (h : ∀ x ∈ Icc 0 1, Blade.part n (a x) = 0) :
    boxIntegral a = 0 := by
  rw [← boxIntegral_part, ← boxIntegral_zero n]
  exact boxIntegral_congr h

theorem boxIntegral_const (c : Blade (Fin n → ℝ)) :
    boxIntegral (fun _ => c) = Blade.eval (List.ofFn (Pi.basisFun ℝ (Fin n))) c := by
  simp [boxIntegral,Measure.real, Real.volume_Icc_pi]

theorem boxIntegral_dim_zero (a : (Room (Fin 0 → ℝ)).Form) :
    boxIntegral a = Blade.scalar (a 0) := by
  refine (boxIntegral_congr (b := fun _ => a 0) (fun x _ => ?_)).trans ?_
  · rw [show x = 0 from Subsingleton.elim ..]
  · exact (boxIntegral_const (a 0)).trans (Blade.eval_nil _)

theorem boxIntegral_eq_roomInt (hs : ∀ x ∉ Icc 0 1, a x = 0) :
    boxIntegral a = Stage.roomInt (Pi.basisFun ..) a := by
  rw [boxIntegral,Stage.roomInt_tuple]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hs x hx,map_zero])

variable {f g : (Fin n → ℝ) → X}

theorem boxIntegral_pull_congr (M : Stage X) (c : M.Form)
    (h : EqOn f g (Icc 0 1)) :
    boxIntegral ((Room _).pull M f c) = boxIntegral ((Room _).pull M g c) :=
  boxIntegral_congr_interior fun _ hx =>
    (Room _).pull_congr M (h.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)) c

theorem boxIntegral_pull_dim_zero (M : Stage X) (c : M.Form) (f : (Fin 0 → ℝ) → X) :
    boxIntegral ((Room _).pull M f c) = Blade.scalar (c (f 0)) := by
  rw [boxIntegral_dim_zero,Stage.pull_apply,Blade.scalar_pull]

theorem update_mem_box (i : Fin n) {x : Fin n → ℝ} (hx : x ∈ Icc 0 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    update x i t ∈ Icc 0 1 := by
  constructor
  · intro j
    by_cases h : j = i
    · subst j; rw [update_self]; exact ht.1
    · rw [update_of_ne h]; exact hx.1 j
  · intro j
    by_cases h : j = i
    · subst j; rw [update_self]; exact ht.2
    · rw [update_of_ne h]; exact hx.2 j

theorem boxIntegral_pull_update (M : Stage X) (c : M.Form) (i : Fin n)
    (hf : ∀ x ∈ Icc 0 1, (Room _).SmoothAt M f x)
    (he : ∀ x ∈ Icc 0 1, f (update x i 0) = f x) :
    boxIntegral ((Room _).pull M f c) = 0 := by
  let u : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ :=
    { toFun := fun x => update x i 0
      map_add' := by intros; ext j; by_cases h : j = i <;> simp [h]
      map_smul' := by intros; ext j; by_cases h : j = i <;> simp [h] }
  rw [boxIntegral_pull_congr M c (g := fun x => f (u x)) (fun x hx => (he x hx).symm),boxIntegral]
  refine setIntegral_eq_zero_of_forall_eq_zero (fun x hx => ?_)
  have h : u x ∈ Icc 0 1 := update_mem_box i hx (left_mem_Icc.mpr zero_le_one)
  erw [← (Stage.smooth_linear u x).pull_pull (hf _ h),
    Stage.pull_apply,Stage.D_linear,Blade.eval_pull,List.map_ofFn, ← Blade.alt_apply]
  refine AlternatingMap.map_coord_zero _ i ?_
  change u (Pi.basisFun ℝ _ i) = 0
  ext j
  by_cases k : j = i <;> simp [u,k]

end Box

section Stokes

/-- Insert a coordinate. -/
abbrev boxFace (i : Fin (n+1)) (t : ℝ) : (Fin n → ℝ) → Fin (n+1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) i t

theorem boxFace_mapsTo (i : Fin (n+1)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    MapsTo (boxFace i t) (Icc 0 1) (Icc 0 1) := by
  rw [← pi_univ_Icc, ← pi_univ_Icc]
  intro x hx j hj
  clear hj
  change boxFace i t x j ∈ Icc 0 1
  induction j using i.succAboveCases
  · simpa [boxFace]
  · rename_i k
    simpa [boxFace] using hx k (mem_univ k)

theorem smooth_boxFace (i : Fin (n+1)) (t : ℝ) :
    (Room _).Smooth (Room _) (boxFace i t) := by
  intro x
  apply Stage.SmoothAt.pi
  intro j
  induction j using i.succAboveCases
  · simp only [boxFace,Fin.insertNth_apply_same]
    exact (Room _).smoothAt_const _
  · rename_i k
    simp only [boxFace,Fin.insertNth_apply_succAbove]
    exact (Room _).smoothAt_id.apply k

theorem dv_boxFace (i : Fin (n+1)) (t : ℝ) (x v : Fin n → ℝ) :
    (Room _).dv (boxFace i t) x v = boxFace i 0 v := by
  ext j
  rw [← (smooth_boxFace i t x).dv_apply]
  induction j using i.succAboveCases
  · simp only [boxFace, Fin.insertNth_apply_same]
    exact DFunLike.congr_fun ((Room _).dv_const t x) v
  · rename_i k
    simp only [boxFace,Fin.insertNth_apply_succAbove]
    rw [((Room (Fin n → ℝ)).smoothAt_id (x := x)).dv_apply,
      ← Stage.D_eq_dv,Stage.D_id]
    rfl

theorem boxFace_basis (i : Fin (n+1)) (k : Fin n) :
    boxFace i 0 (Pi.basisFun ℝ _ k) = Pi.basisFun ℝ _ (i.succAbove k) := by
  ext j
  induction j using i.succAboveCases
  · simp [boxFace]
  · rename_i l
    simp [boxFace, Pi.single_apply]

theorem boxIntegral_pull_face (a : (Room (Fin (n+1) → ℝ)).Form)
    (i : Fin (n+1)) (t : ℝ) :
    boxIntegral ((Room _).pull (Room _) (boxFace i t) a) =
      ∫ x in Icc 0 1, Blade.eval (List.ofFn (Pi.basisFun ℝ _ ∘ i.succAbove)) (a (boxFace i t x)) := by
  unfold boxIntegral
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  erw [Stage.pull_apply,Blade.eval_pull,List.map_ofFn]
  have e : (Room _).D (Room _) (boxFace i t) x ∘ Pi.basisFun ℝ _ =
      Pi.basisFun ℝ _ ∘ i.succAbove :=
    funext fun k => (dv_boxFace i t x _).trans (boxFace_basis i k)
  exact congrArg (fun f => Blade.eval (List.ofFn f) (a (boxFace i t x))) e

/-- Stokes on a unit box, in standard coordinate order. -/
theorem boxIntegral_d {a : (Room (Fin (n+1) → ℝ)).Form}
    (ha : ∀ x ∈ Icc 0 1, (Room (Fin (n+1) → ℝ)).Good a x) :
    boxIntegral ((Room _).d a) =
      ∑ i : Fin (n+1), (-1:ℂ)^i.val *
       (boxIntegral ((Room _).pull (Room _) (boxFace i 1) a) -
        boxIntegral ((Room _).pull (Room _) (boxFace i 0) a)) := by
  let g (i : Fin (n+1)) (x : Fin (n+1) → ℝ) :=
    Blade.eval (List.ofFn (Pi.basisFun ℝ _ ∘ i.succAbove)) (a x)
  let f (i : Fin (n+1)) (x : Fin (n+1) → ℝ) := (-1:ℂ)^i.val * g i x
  let f' (i : Fin (n+1)) (x : Fin (n+1) → ℝ) := ((-1:ℂ)^i.val) • fderiv ℝ (g i) x
  have hd x (hx : x ∈ Icc 0 1) i : HasFDerivAt (f i) (f' i x) x :=
    ((ha x hx).eval _).differentiableAt.hasFDerivAt.const_smul ((-1:ℂ)^i.val)
  have e : EqOn (fun x => Blade.eval (List.ofFn (Pi.basisFun ℝ (Fin (n+1)))) ((Room _).d a x))
      (fun x => ∑ i, f' i x (Pi.single i 1)) (Icc 0 1) := by
    intro x hx
    simpa only [Pi.basisFun_apply] using! (ha x hx).eval_d (Pi.basisFun ..)
  rw [boxIntegral,setIntegral_congr_fun measurableSet_Icc e]
  rw [integral_divergence_of_hasFDerivAt_off_countable' 0 1 zero_le_one f f' ∅ countable_empty]
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [boxIntegral_pull_face,boxIntegral_pull_face,integral_const_mul,integral_const_mul,mul_sub]
    rfl
  · exact fun i x hx => (hd x hx i).continuousAt.continuousWithinAt
  · exact fun x hx => hd x ⟨fun i => (hx.1 i (mem_univ i)).1.le,fun i => (hx.1 i (mem_univ i)).2.le⟩
  · exact (box_integrable (fun x h => (ha x h).d) _).congr_fun e measurableSet_Icc

theorem boxIntegral_pull_d (M : Stage X) {a : M.Form} {f : (Fin (n+1) → ℝ) → X}
    (hf : ∀ x ∈ Icc 0 1, (Room _).SmoothAt M f x)
    (ha : ∀ x ∈ Icc 0 1, M.Good a (f x)) :
    boxIntegral ((Room _).pull M f (M.d a)) =
      ∑ i : Fin (n+1), (-1:ℂ)^i.val *
       (boxIntegral ((Room _).pull M (f ∘ boxFace i 1) a) -
        boxIntegral ((Room _).pull M (f ∘ boxFace i 0) a)) := by
  rw [boxIntegral_congr (fun x hx => ((ha x hx).d_pull (hf x hx)).symm),
    boxIntegral_d (fun x hx => (ha x hx).pull (hf x hx))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e t (ht : t ∈ Icc 0 1) := boxIntegral_congr
    (fun x hx => (smooth_boxFace i t x).pull_pull (hf _ (boxFace_mapsTo i ht hx)) a)
  rw [e 1 (by simp),e 0 (by simp)]
  rfl

end Stokes

section Interval

theorem boxIntegral_dim_one (a : (Room (Fin 1 → ℝ)).Form) :
    boxIntegral a = ∫ t : ℝ in (0:ℝ)..1, Blade.eval [(1 : Fin 1 → ℝ)] (a (fun _ => t)) := by
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have he : MeasurePreserving e volume volume := (volume_preserving_funUnique ..).symm _
  have ep : e ⁻¹' Icc 0 1 = Icc 0 1 := by
    ext t
    exact ⟨fun h => ⟨h.1 0,h.2 0⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩
  have eb : List.ofFn (Pi.basisFun ℝ (Fin 1)) = [1] := by
    have : Pi.basisFun ℝ (Fin 1) 0 = 1 := by ext i; fin_cases i; simp
    rw [List.ofFn_succ,this]; simp
  rw [boxIntegral,eb, ← he.setIntegral_preimage_emb e.measurableEmbedding,ep,
    intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioc_ae_eq_Icc]
  rfl

theorem boxIntegral_proj (a : (Room ℝ).Form) :
    boxIntegral ((Room (Fin 1 → ℝ)).pull (Room ℝ) (fun x => x 0) a) =
      ∫ t in (0:ℝ)..1, Blade.eval [(1:ℝ)] (a t) := by
  change boxIntegral ((Room _).pull _ (LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ) a) = _
  rw [boxIntegral_dim_one]
  refine intervalIntegral.integral_congr fun t _ => ?_
  erw [Stage.pull_apply,Stage.D_linear,Blade.eval_pull]
  rfl

theorem boxIntegral_path (M : Stage X) (a : M.Form) {f : ℝ → X}
    (hf : ∀ x ∈ Icc 0 1, (Room ℝ).SmoothAt M f x) :
    boxIntegral ((Room (Fin 1 → ℝ)).pull M (fun x => f (x 0)) a) =
      ∫ t in (0:ℝ)..1, Blade.eval [(1:ℝ)] ((Room ℝ).pull M f a t) := by
  rw [← boxIntegral_proj]
  exact boxIntegral_congr fun x hx =>
    (((Room _).smoothAt_id.apply 0).pull_pull (hf _ ⟨hx.1 0,hx.2 0⟩) a).symm

end Interval

section Product

/-- Split first n coordinates and last m coordinates. -/
def boxSplit (n m : ℕ) : (Fin (n+m) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) × (Fin m → ℝ) where
  toFun x := (fun i => x (i.castAdd m),fun j => x (j.natAdd n))
  invFun p := Fin.append p.1 p.2
  left_inv x := by ext i; refine Fin.addCases ?_ ?_ i <;> simp
  right_inv p := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem boxSplit_apply (x : Fin (n+m) → ℝ) :
    boxSplit n m x = (fun i => x (i.castAdd m),fun j => x (j.natAdd n)) := rfl

theorem boxSplit_preimage (n m : ℕ) :
    boxSplit n m ⁻¹' (Icc 0 1 ×ˢ Icc 0 1) = Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    exact ⟨Fin.addCases a c,Fin.addCases b d⟩
  · exact fun h => ⟨⟨fun _ => h.1 _,fun _ => h.2 _⟩, ⟨fun _ => h.1 _,fun _ => h.2 _⟩⟩

theorem boxSplit_basis (n m : ℕ) :
    (Pi.basisFun ℝ _).map (boxSplit n m) =
      Axis.prodBasis (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) := by
  have ne (i : Fin n) (j : Fin m) : i.castAdd m ≠ j.natAdd n := by
    intro h
    have : i.val = n + j.val := congrArg Fin.val h
    omega
  ext i : 1
  rw [Basis.map_apply,boxSplit_apply]
  induction i using Fin.addCases
  · rw [Axis.prodBasis_castAdd]
    ext <;> simp [Pi.single_apply, Ne.symm (ne _ _)]
  · rw [Axis.prodBasis_natAdd]
    ext <;> simp [Pi.single_apply, ne]

theorem boxSplit_volume (n m : ℕ) :
    MeasurePreserving (boxSplit n m) volume (volume.prod volume) := by
  refine ⟨(boxSplit n m).toContinuousLinearEquiv.continuous.measurable,?_⟩
  have h := (Pi.basisFun ℝ _).map_addHaar (boxSplit n m).toContinuousLinearEquiv
  change Measure.map _ _ = ((Pi.basisFun ℝ _).map (boxSplit n m)).addHaar at h
  rw [boxSplit_basis, Axis.prodBasis, Basis.addHaar_reindex,Basis.prod_addHaar,
    Stage.addHaar_tuple,Stage.addHaar_tuple,Stage.addHaar_tuple] at h
  exact h

theorem boxIntegral_split (a : ((Room (Fin n → ℝ)).prod (Room (Fin m → ℝ))).Form) :
    boxIntegral ((Room _).pull ((Room _).prod (Room _)) (boxSplit n m) a) =
      ∫ p in Icc 0 1 ×ˢ Icc 0 1, Blade.eval
        (List.ofFn (Axis.prodBasis (Pi.basisFun ℝ _) (Pi.basisFun ℝ _))) (a p)
          ∂(volume.prod volume) := by
  rw [boxIntegral, ← (boxSplit_volume n m).setIntegral_preimage_emb
    (show MeasurableEmbedding (boxSplit n m) from
      (boxSplit n m).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding),
    boxSplit_preimage]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have d : (Room _).D ((Room _).prod (Room _)) (boxSplit n m) x = (boxSplit n m).toLinearMap :=
    Stage.D_linear (boxSplit n m).toLinearMap x
  dsimp only
  erw [Stage.pull_apply,d,Blade.eval_pull,List.map_ofFn, ← boxSplit_basis, Basis.coe_map]
  rfl

theorem boxIntegral_prod (a : (Room (Fin n → ℝ)).Form) (b : (Room (Fin m → ℝ)).Form) :
    boxIntegral ((Room _).pull ((Room _).prod (Room _)) (boxSplit n m)
      (((Room _).prod (Room _)).pull (Room _) Prod.fst a *
       ((Room _).prod (Room _)).pull (Room _) Prod.snd b)) = boxIntegral a * boxIntegral b := by
  rw [boxIntegral_split,Axis.ofFn_prodBasis,boxIntegral,boxIntegral, ← setIntegral_prod_mul]
  exact integral_congr_ae (Eventually.of_forall fun p =>
    Stage.eval_external (Room _) (Room _) a b p _ _)

theorem boxIntegral_pull_prod (M : Stage X) (N : Stage Y)
    (a : M.Form) (b : N.Form)
    {f : (Fin n → ℝ) → X} {g : (Fin m → ℝ) → Y}
    (hf : (Room _).Smooth M f) (hg : (Room _).Smooth N g) :
    boxIntegral ((Room _).pull (M.prod N)
      (fun x => (f (boxSplit n m x).1, g (boxSplit n m x).2))
      ((M.prod N).pull M Prod.fst a * (M.prod N).pull N Prod.snd b)) =
        boxIntegral ((Room _).pull M f a) * boxIntegral ((Room _).pull N g b) := by
  have h : (Room _).Smooth ((Room _).prod (Room _)) (boxSplit n m) :=
    Stage.smooth_linear (boxSplit n m).toLinearMap
  rw [← h.pull_pull (hf.prodMap hg),hf.pull_external hg,boxIntegral_prod]

end Product
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
