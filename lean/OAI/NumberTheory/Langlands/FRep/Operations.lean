module

public import OAI.NumberTheory.Langlands.FRep.Frobenius
public import OAI.NumberTheory.Langlands.FRep.FRepOp
import OAI.NumberTheory.Langlands.FRep.FRepHom

/-!
# Induction with sums, projection formula and duality
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H]
variable (X Y : FRep k H) (V : FRep k G) (f : H →* G) [f.range.FiniteIndex]

/-! ## Sums -/

theorem ind_zero : ((0 : FRep k H).ind f).Iso 0 := by
  have h := (0 : FRep k H).dim_ind_le f
  simpa using h

def indProd : ((X.prod Y).ind f).Equiv ((X.ind f).prod (Y.ind f)) :=
  (((X.fst Y).ind f).prod' ((X.snd Y).ind f)).ofBijective <| by
    constructor
    · intro x y h
      apply ind_ext
      intro g
      rw [Hom.prod'_apply, Hom.prod'_apply] at h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      have h₁ := congrArg (X.indEval f g) h₁
      have h₂ := congrArg (Y.indEval f g) h₂
      rw [indEval_ind, indEval_ind] at h₁ h₂
      exact Prod.ext h₁ h₂
    · rintro ⟨x, y⟩
      refine ⟨indMk (fun g => (X.indEval f g x, Y.indEval f g y)) ?_, ?_⟩
      · intro a g
        rw [indEval_mul, indEval_mul]
        rfl
      · rw [Hom.prod'_apply]
        congr 1 <;> exact ind_ext fun g => by rw [indEval_ind, indEval_mk]; rfl

theorem ind_prod : ((X.prod Y).ind f).Iso ((X.ind f).prod (Y.ind f)) := ⟨X.indProd Y f⟩

theorem indProd_apply (x : (X.prod Y).ind f) :
    X.indProd Y f x = (((X.fst Y).ind f) x, ((X.snd Y).ind f) x) := by
  unfold indProd
  rfl

variable {ι : Type} [Finite ι]

def indPi (A : ι → FRep k H) :
    ((pi A).ind f).Equiv (pi fun i => (A i).ind f) :=
  (piMk fun i => (proj A i).ind f).ofBijective <| by
    constructor
    · intro x y h
      apply ind_ext
      intro g
      funext i
      have h := congrArg ((A i).indEval f g) (congrFun h i)
      simpa only [piMk_apply, indEval_ind, proj_apply] using h
    · intro y
      refine ⟨indMk (fun g i => (A i).indEval f g (y i)) ?_, ?_⟩
      · exact fun a g => funext fun i => indEval_mul ..
      · exact funext fun i => ind_ext fun g => by
          rw [piMk_apply, indEval_ind, indEval_mk, proj_apply]

theorem ind_pi (A : ι → FRep k H) :
    ((pi A).ind f).Iso (pi fun i => (A i).ind f) := ⟨indPi f A⟩

@[simp]
theorem indEval_pi (A : ι → FRep k H) (x : (pi A).ind f) (i : ι) (g : G) :
    (A i).indEval f g (indPi f A x i) = (pi A).indEval f g x i :=
  indEval_ind f (proj A i) g x

theorem ind_copies (n : ℕ) : ((X.copies n).ind f).Iso ((X.ind f).copies n) :=
  ind_pi f _

/-! ## Projection formula -/

private def linMap :
    (V.linHom (X.ind f)).Hom (((V.comp f).linHom X).ind f) :=
  ((V.comp f).linHom X).indAdj _ _ <|
    Hom.mk' _ _ (LinearMap.llcomp k V _ _ (X.indEval f 1)) fun a y => LinearMap.ext fun v => by
      change X.indEval f 1 ((X.ind f).ρ (f a) ((linEval V (X.ind f) y) (V.ρ (f a)⁻¹ v))) =
        X.ρ a (X.indEval f 1 ((linEval V (X.ind f) y) (V.ρ (f a⁻¹) v)))
      rw [indEval_ρ, one_mul, indEval_apply, map_inv f]

private theorem linMap_eval (y : V →ₗ[k] X.ind f) (g : G) (v : V) :
    linEval _ _ (((V.comp f).linHom X).indEval f g (linMap X V f y)) v =
      X.indEval f g (y (V.ρ g⁻¹ v)) := by
  rw [linMap, indEval_adj]
  change X.indEval f 1 ((X.ind f).ρ g (y (V.ρ g⁻¹ v))) = _
  rw [indEval_ρ, one_mul]

private theorem linMap_bijective : Function.Bijective (linMap X V f) := by
  constructor
  · intro x y e
    apply LinearMap.ext
    intro v
    apply ind_ext
    intro g
    have h := (linMap_eval X V f x g (V.ρ g v)).symm
    rw [e, linMap_eval, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply] at h
    exact h
  · intro x
    let m (g : G) : V →ₗ[k] X :=
      linEval _ _ (((V.comp f).linHom X).indEval f g x) ∘ₗ V.ρ g
    have cov (v : V) (a : H) (g : G) : m (f a * g) v = X.ρ a (m g v) := by
      dsimp only [m, LinearMap.comp_apply]
      rw [indEval_mul]
      change X.ρ a (linEval (V.comp f) X _ (V.ρ (f a⁻¹) (V.ρ (f a * g) v))) = _
      rw [← Module.End.mul_apply, ← map_mul, map_inv f, inv_mul_cancel_left]
      rfl
    let y : V →ₗ[k] X.ind f := {
      toFun v := indMk (fun g => m g v) (cov v)
      map_add' _ _ := ind_ext fun _ => by rw [map_add, indEval_mk, indEval_mk, indEval_mk, map_add]
      map_smul' _ _ := ind_ext fun _ => by rw [map_smul, indEval_mk, indEval_mk, map_smul]; rfl
    }
    refine ⟨y, ind_ext fun g => LinearMap.ext fun v => (linMap_eval X V f y g v).trans ?_⟩
    dsimp only [y, LinearMap.coe_mk, AddHom.coe_mk, m, LinearMap.comp_apply]
    rw [indEval_mk, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rfl

theorem linHom_ind :
    (V.linHom (X.ind f)).Iso (((V.comp f).linHom X).ind f) :=
  ⟨(linMap X V f).ofBijective (linMap_bijective X V f)⟩

/-- Projection formula. -/
theorem tensor_ind :
    (V.tensor (X.ind f)).Iso (((V.comp f).tensor X).ind f) := by
  refine (Iso.tensor V.dual_dual.symm (.refl _)).trans ?_
  refine (dual_tensor_hom _ _).trans ?_
  refine (linHom_ind _ _ _).trans ?_
  rw [comp_dual]
  exact Iso.ind f ((dual_tensor_hom _ _).symm.trans (Iso.tensor (dual_dual _) (.refl _)))

theorem ind_tensor :
    ((X.ind f).tensor V).Iso ((X.tensor (V.comp f)).ind f) :=
  (tensor_comm _ _).trans ((tensor_ind _ _ _).trans (Iso.ind _ (tensor_comm _ _)))

theorem twist_ind (χ : G →* k) :
    ((X.ind f).twist χ).Iso ((X.twist (χ.comp f)).ind f) := by
  refine (tensor_line (X.ind f) χ).symm.trans ((ind_tensor X (line χ) f).trans ?_)
  rw [comp_line]
  exact Iso.ind f (tensor_line _ _)

theorem ind_comp : ((V.comp f).ind f).Iso (V.tensor ((1 : FRep k H).ind f)) :=
  (Iso.ind f (tensor_one _).symm).trans (tensor_ind _ _ _).symm

/-! ## Duality -/

variable {f}

private def dualMap (hf : Function.Injective f) :
    (X.ind f).dual.Hom (X.dual.ind f) :=
  X.dual.indAdj _ _ (Hom.mk' _ _ (X.indUnit hf).toLinearMap.dualMap fun a y =>
    LinearMap.ext fun x => by
      change (X.ind f).pair y ((X.ind f).ρ (f a)⁻¹ (X.indUnit hf x)) =
        (X.ind f).pair y (X.indUnit hf (X.ρ a⁻¹ x))
      rw [(X.indUnit hf).comm, ρ_comp, map_inv f])

private theorem dualMap_eval (hf : Function.Injective f)
    (y : (X.ind f).dual) (g : G) (x : X) :
    X.pair (X.dual.indEval f g (dualMap X hf y)) x =
      (X.ind f).pair y (X.indIn hf g⁻¹ x) := by
  rw [dualMap, indEval_adj]
  rfl

def dualInd (hf : Function.Injective f) : (X.ind f).dual.Equiv (X.dual.ind f) :=
  (dualMap X hf).ofBijective <| by
    have d : (X.ind f).dual.dim = (X.dual.ind f).dim := by simp [dim_ind _ hf]
    suffices h : Function.Injective (dualMap X hf).toLinearMap from
      ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp h⟩
    intro y z e
    change dualMap X hf y = dualMap X hf z at e
    change (X.ind f).pair y = (X.ind f).pair z
    apply X.indIn_ext hf
    intro g x
    rw [← inv_inv g, ← dualMap_eval, ← dualMap_eval, e]

theorem indEval_dual (hf : Function.Injective f)
    (y : (X.ind f).dual) (g : G) (x : X) :
    X.pair (X.dual.indEval f g (X.dualInd hf y)) x =
      (X.ind f).pair y (X.indIn hf g⁻¹ x) :=
  dualMap_eval X hf y g x

theorem dual_ind (hf : Function.Injective f) : (X.ind f).dual.Iso (X.dual.ind f) :=
  ⟨X.dualInd hf⟩

end OAI.NumberTheory.Langlands.FRep
