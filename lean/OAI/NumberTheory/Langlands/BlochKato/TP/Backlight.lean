module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Bright.Relight
public import OAI.NumberTheory.Langlands.BlochKato.CentralMultiplicity
public import OAI.NumberTheory.Langlands.URep.Pullback
public import OAI.NumberTheory.Langlands.URep.URepBasic
public import OAI.NumberTheory.Langlands.FRep.FRepDensity
public import OAI.NumberTheory.Langlands.FRep.Unitary
public import OAI.NumberTheory.Langlands.MotionRational

/-! # Bright irreducible unitary matrix from central multiplicity -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {K : Type} [Group K] [TopologicalSpace K]

lemma lit_of_simple (Y : UDual K) : Lit Y.ρ := by
  refine ⟨map_one _,map_mul _,Y.urep.continuous_ρ,fun g => (Y.urep.unitary g).1,?_⟩
  let a : Module.End ℂ Y.Space ≃ₗ[ℂ] Matrix (Fin Y.dim) (Fin Y.dim) ℂ :=
    Matrix.toEuclideanLin.symm
  have e : Set.range Y.ρ = a.toLinearMap '' Set.range Y.act := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun g => (a.apply_symm_apply _).symm)
  rw [e,← Submodule.map_span a.toLinearMap,
    show Submodule.span ℂ (Set.range Y.act) = ⊤ from Y.simple.span_range,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr a.surjective

variable [GalCompact K] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.HasLoc K] [PeriodRings] [LocalWDData]
    (H : HilbRep (TimeGroup K)) [CentralMultiplicity H]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {X : FRep (QpBar ℓ) (AbsGal ℚ)}

lemma copie (h : X.Geometric) (w : X.HasWeight ι (-1))
    (R : FRep ℂ (ZF K (.id ℚ))) (u : R.UNITARY)
    (c : R.char = (centralParam K (.id ℚ) ι X).char ∨
      R.char = (centralParam K (.id ℚ) ι X).dual.char) :
    ∃ F : (Fin (X.ordL ι ∅).toNat → ℂ) →ₗ[ℂ] R →ₗ[ℂ] H,
      Function.Injective F ∧
      ∀ a z x, F a (R.ρ z x) = H.ρ (ZF.subtype _ _ z) (F a x) := by
  let M := R.ρ.IntertwiningMap (H.resTime (KF K (.id ℚ))).rep
  obtain ⟨fd,e⟩ := CentralMultiplicity.mult (H := H) _ h w R u c
  let E : (Fin (X.ordL ι ∅).toNat → ℂ) ≃ₗ[ℂ] M :=
    LinearEquiv.ofFinrankEq _ _ (by simp [M,← e])
  let f : M →ₗ[ℂ] R →ₗ[ℂ] H := ⟨⟨fun x => x.toLinearMap,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have inj : Function.Injective f := by
    intro x y e
    ext v
    exact LinearMap.congr_fun e v
  exact ⟨f.comp E.toLinearMap,inj.comp E.injective,
    fun a => Representation.IntertwiningMap.isIntertwining _ _ (E a)⟩

open scoped InnerProductSpace

theorem backlight (h : X.Geometric) (w : X.HasWeight ι (-1))
    (Y : UDual K)
    (c : ∀ z : ZF K (.id ℚ),
      Y.char z.2 = (centralParam K (.id ℚ) ι X).dual.char z) :
    Bright H Y.ρ (X.ordL ι ∅).toNat := by
  let R := Y.urep.comp ((ContinuousMonoidHom.snd ..).comp (ZF.subtype K (.id ℚ)))
  have d : R.rep.char = (centralParam K (.id ℚ) ι X).dual.char :=
    R.char_rep.trans (funext c)
  obtain ⟨F,fi,fh⟩ := copie H h w R.rep R.rep_UNITARY (.inr d)
  have dc : R.rep.dual.char = (centralParam K (.id ℚ) ι X).char := by
    ext z; rw [FRep.char_dual,d,Param.char_dual,inv_inv]
  obtain ⟨G,gi,gh⟩ := copie H h w R.rep.dual R.rep_UNITARY.dual (.inl dc)

  let j : R.Space ≃ₗ⋆[ℂ] R.rep.dual :=
    (InnerProductSpace.toDual ℂ R.Space).toLinearEquiv.trans LinearMap.toContinuousLinearMap.symm
  let k : R.Space →ₗ[ℝ] R.rep.dual :=
    { toFun := j
      map_add' := map_add _
      map_smul' := by
        intro a x; change j _ = a • j _
        simp only [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal] }
  have eq z x : k (R.act z x) = R.rep.dual.ρ z (k x) := by
    apply LinearMap.ext
    exact fun y => R.inner_act z x y

  let b : (R.rep.dual →ₗ[ℂ] H) →ₗ[ℝ] R.Space →ₗ[ℝ] H :=
    ⟨⟨fun f => (f.restrictScalars ℝ).comp k,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have bi : Function.Injective b := by
    intro f g e; ext x
    obtain ⟨x,rfl⟩ := j.surjective x
    exact LinearMap.congr_fun e x
  refine (lit_of_simple Y).bright F fi ?_ (b.comp (G.restrictScalars ℝ)) (bi.comp gi) ?_ ?_
  · intro a z x
    obtain ⟨z,rfl⟩ := ZF.subtype_surjective K (.id ℚ) z
    exact fh a z x
  · intro a z x
    obtain ⟨z,rfl⟩ := ZF.subtype_surjective K (.id ℚ) z
    change G a (k (R.act z x)) = _; rw [eq,gh]; rfl
  · intro a x
    change G a (j (Complex.I • x)) = -(Complex.I • G a (j x))
    rw [map_smulₛₗ,Complex.conj_I,map_smul,neg_smul]

end OAI.NumberTheory.Langlands.BlochKato.TP
