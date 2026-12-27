module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.QDG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ExtQ.ExtQ

/-!
# Extending rational Betti coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct ExtQ Function

namespace Dia

variable (S T : Dia TopCat.{0})
  (K : Type) [Field K] [CharZero K]

/-- Extend coefficients from Q to K. This is the coefficient comparison,
bijective for finite type. -/
def inflate : K ⊗[ℚ] (S.B ℚ) →ₗ[K] S.B K :=
  AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton K _ (S.extB (algebraMap ℚ K)).overQ)

@[simp] theorem inflate_tmul (a x) :
    S.inflate K (a ⊗ₜ x) = a • S.extB (algebraMap ℚ K) x := by
  rw [inflate, AlgebraTensorModule.lift_tmul]; rfl

@[simp] theorem inflate_emb (x) :
    S.inflate K (emb K x) = S.extB (algebraMap ℚ K) x := by
  exact (inflate_tmul ..).trans (one_smul ..)

variable {S T}

theorem inflate_linear (f : S.B ℚ →ₗ[ℚ] T.B ℚ) (g : S.B K →ₗ[K] T.B K)
    (h : ∀ x, T.extB (algebraMap ℚ K) (f x) = g (S.extB (algebraMap ℚ K) x)) (x) :
    T.inflate K (f.baseChange K x) = g (S.inflate K x) := by
  induction x with
  | add _ _ u v => simp only [map_add, u, v]
  | tmul a x => rw [LinearMap.baseChange_tmul, inflate_tmul, inflate_tmul, h, map_smul]

theorem inflate_B {i} (f : T.Hom S i) (x) :
    T.inflate K ((f.B ℚ).overQ.baseChange K x) =
      f.B K (S.inflate K x) :=
  inflate_linear K (f.B ℚ).overQ (f.B_linear K K).map (extB_B f _) x

theorem inflate_bilinear {U : Dia TopCat.{0}}
    (f : S.B ℚ →ₗ[ℚ] T.B ℚ →ₗ[ℚ] U.B ℚ) (g : S.B K →ₗ[K] T.B K →ₗ[K] U.B K)
    (h : ∀ x y, U.extB (algebraMap ℚ K) (f x y) =
      g (S.extB (algebraMap ℚ K) x) (T.extB (algebraMap ℚ K) y)) (x y) :
    U.inflate K (ext₂ K f x y) = g (S.inflate K x) (T.inflate K y) := by
  induction x using induction_emb with
  | add _ _ a b => simp only [map_add, LinearMap.add_apply, a,b]
  | smul _ _ a => simp only [map_smul, LinearMap.smul_apply, a]
  | emb x =>
    induction y using induction_emb with
    | add _ _ a b => simp only [map_add,a,b]
    | smul _ _ a => simp only [map_smul,a]
    | emb y => simp only [inflate_emb, ext₂_emb, h]

variable (S)

theorem inflate_part (i x) :
    S.inflate K (((S.B ℚ).partLinear ℚ i).baseChange K x) =
      (S.B K).part i (S.inflate K x) := by
  apply inflate_linear K _ ((S.B K).partLinear K i)
  intro
  simp [DG.Hom.part_apply]

variable {K} in
theorem inflate_changeV {L : Type} [Field L] [CharZero L] (σ : K →+* L) (x) :
    S.inflate L (changeV σ x) = S.extB σ (S.inflate K x) := by
  induction x with
  | add _ _ a b => simp only [map_add,a,b]
  | tmul a x =>
    rw [changeV_tmul,inflate_tmul,inflate_tmul,extB_smul,extB_extB]
    rw [Subsingleton.elim (σ.comp (algebraMap ℚ K)) (algebraMap ℚ L)]

theorem row_inflate (e : K →ₗ[ℚ] ℚ) (f : S.B ℚ →ₗ[ℚ] ℚ) (x) :
    e (BC.row f x) = f (S.coeff e.toAddMonoidHom (S.inflate K x)) := by
  induction x with
  | add _ _ a b => simp only [map_add,a,b]
  | tmul a x =>
    rw [BC.row_tmul,mul_comm,← Algebra.smul_def,map_smul,
      inflate_tmul, ← S.coeff_scale, extB, coeff_coeff, coeff_coeff]
    have h : e.toAddMonoidHom.comp ((AddMonoidHom.smul a).comp
        (algebraMap ℚ K).toAddMonoidHom) = AddMonoidHom.smul (e a) := by
      ext q : 1
      change e (a * algebraMap ℚ K q) = _ * _
      rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
    erw [h,coeff_scale,map_smul]
    exact mul_comm ..

private theorem zero_of_dual {V : Type} [AddCommGroup V] [Module ℚ V] {x : V}
    (h : ∀ e : V →ₗ[ℚ] ℚ, e x = 0) : x = 0 := by
  let b := Module.Free.chooseBasis ℚ V
  apply b.ext_elem
  intro i
  rw [map_zero]
  exact h (b.coord i)

theorem inflate_injective : Injective (S.inflate K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let F := S.B ℚ →ₗ[ℚ] ℚ
  have h : x ∈ (⨅ f : F, LinearMap.ker f).baseChange K := by
    rw [BC.bc_iInf,Submodule.mem_iInf]
    intro f
    rw [← BC.row_eq_zero]
    apply zero_of_dual
    intro e
    rw [row_inflate S, hx,map_zero,map_zero]
  have h0 : (⨅ f : F, LinearMap.ker f) = ⊥ := by
    apply bot_unique
    intro y hy
    rw [Submodule.mem_iInf] at hy
    exact zero_of_dual (fun f => hy f)
  rwa [h0,Submodule.baseChange_bot] at h

/-- Coefficient base change (degree-wise). -/
def inflateN (i : ℤ) : K ⊗[ℚ] ((S.B ℚ).slice i) →ₗ[K] (S.B K).slice i :=
  (S.B K).sliceProjLinear K i ∘ₗ S.inflate K ∘ₗ
    ((S.B ℚ).sliceIn ℚ i).baseChange K

theorem proj_inflate (i x) :
    (S.B K).sliceProj i (S.inflate K x) =
      S.inflateN K i (((S.B ℚ).sliceProjLinear ℚ i).baseChange K x) := by
  simp only [inflateN,LinearMap.comp_apply]
  rw [←LinearMap.comp_apply ((S.B ℚ).sliceIn ℚ i |>.baseChange K),
    ←LinearMap.baseChange_comp, DG.sliceIn_comp_proj, inflate_part]
  exact Subtype.ext (DG.deg_part ..).eq.symm

theorem inflateN_tmul (i a x) :
    S.inflateN K i (a ⊗ₜ[ℚ] x) = a • (S.extB (algebraMap ℚ K)).slice i x := by
  rw [inflateN,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.baseChange_tmul,inflate_tmul,map_smul]
  congr 1
  exact Subtype.ext ((S.extB _).deg (DG.mem_slice.mp x.2) |>.cast (add_zero _) |>.eq)

theorem coe_inflateN (i x) :
    (S.inflateN K i x : S.B K) =
      S.inflate K (((S.B ℚ).sliceIn ℚ i).baseChange K x) := by
  induction x with
  | add _ _ a b => simp [a,b]
  | tmul a x => rw [inflateN_tmul,LinearMap.baseChange_tmul,inflate_tmul]; rfl

theorem inflateN_injective (i) : Injective (S.inflateN K i) := by
  intro x y h
  have h' := congrArg Subtype.val h
  rw [coe_inflateN,coe_inflateN] at h'
  exact (BC.injective_bc K).mpr ((S.B ℚ).sliceIn_injective ..) (S.inflate_injective K h')

theorem inflateN_surjective_of (h : Surjective (S.inflate K)) (i) :
    Surjective (S.inflateN K i) := by
  intro y
  obtain ⟨x,hx⟩ := h y
  refine ⟨_, (S.proj_inflate K i x).symm.trans ?_⟩
  rw [hx]
  exact Subtype.ext (DG.mem_slice.mp y.2).eq

end Dia

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
