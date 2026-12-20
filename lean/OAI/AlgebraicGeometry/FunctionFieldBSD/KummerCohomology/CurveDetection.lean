module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Curves
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Numerical
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Tate
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Finite

/-!
# Curve tests separate the divisor span on surfaces
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function


open Deep OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

variable {k : Type} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
  {X : Scheme.{0}}

section Curve
variable [Curves] (s : X ⟶ Sp k) [Smooth s] [IsProjective s] [ConnectedSpace X]
  (hd : Order.krullDim X = 1) (hℓ : (ℓ : k) ≠ 0)
include s hd hℓ


lemma curve_Q : Injective (toQ ℓ X 2) ∧
    ∃ e : HQ ℓ X 2 ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ], ∀ L : X.Pic,
      e (c1Q (.of_field s hℓ) L) = L.degree s := by
  obtain ⟨e,h⟩ := (Curves.adic s hd hℓ).2
  let b : HQ ℓ X 2 ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
    (e.baseChange _ _ _ _).trans (TensorProduct.AlgebraTensorModule.rid ..)
  have bc (x) : b (toQ ℓ X 2 x) = algebraMap ℤ_[ℓ] ℚ_[ℓ] (e x) := by
    change e x • (1 : ℚ_[ℓ]) = _
    rw [Algebra.smul_def, mul_one]
  refine ⟨fun x y eqn => e.injective (IsFractionRing.injective _ ℚ_[ℓ]
      (by rw [← bc, ← bc, eqn])),
    b, fun L => by rw [← toQ_c1Z, bc, h, map_intCast]⟩

public lemma curve_inj : Injective (toQ ℓ X 2) := (curve_Q s hd hℓ).1

public lemma curve_br (x : brZ ℓ X) : x = 0 := by
  obtain ⟨y,rfl⟩ := toBrZ_surjective (.of_field s hℓ) x
  obtain ⟨⟨L,hL⟩,e,he⟩ := Curves.adic s hd hℓ
  rw [show y = e y • c1Z (.of_field s hℓ) L from e.injective (by rw [map_smul, he, hL,
    Int.cast_one, smul_eq_mul, mul_one]), map_smul, toBrZ_c1, smul_zero]

end Curve


lemma separate {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (G : AddSubgroup V) (x : V) (hx : x ∈ Submodule.span F (G : Set V))
    (sep : ∀ a ∈ G, a ≠ 0 → ∃ f : V →ₗ[F] F, f x = 0 ∧ f a ≠ 0 ∧
      ∀ b ∈ G, ∃ n : ℤ, f b = n) :
    x = 0 := by
  suffices ∀ S : Submodule F V, x ∈ Submodule.span F (G ∩ (S : Set V) : Set V) → x = 0 from
    this ⊤ (by simpa)
  intro S
  induction S using (wellFounded_lt (α := Submodule F V)).induction with | h S ih =>
    intro h
    by_cases ne : ∃ a ∈ G, a ∈ S ∧ a ≠ 0
    swap
    · push Not at ne
      exact Submodule.mem_bot F |>.mp
        ((Submodule.span_le.mpr fun a ha => ne a ha.1 ha.2) h)
    obtain ⟨a,ha,sa,na⟩ := ne
    obtain ⟨f,fx,fa,fg⟩ := sep a ha na
    let T := S ⊓ LinearMap.ker f
    let U := Submodule.span F (G ∩ (T : Set V) : Set V)
    let p := f a • (LinearMap.id : V →ₗ[F] V) - f.smulRight a
    have px : p x = f a • x := by simp [p, fx]
    refine ih T (lt_of_le_not_ge (show T ≤ S from inf_le_left) fun k => fa (k sa).2)
      ((U.smul_mem_iff fa).mp ?_)
    rw [← px, ← Submodule.mem_comap]
    refine (Submodule.span_le.mpr ?_) h

    rintro b ⟨hb,sb⟩
    change f a • b - f b • a ∈ U
    refine Submodule.subset_span ⟨?_,S.sub_mem (S.smul_mem _ sb) (S.smul_mem _ sa),?_⟩
    · rw [(fg a ha).choose_spec, (fg b hb).choose_spec, Int.cast_smul_eq_zsmul,
        Int.cast_smul_eq_zsmul]
      exact G.sub_mem (G.zsmul_mem hb _) (G.zsmul_mem ha _)
    · apply LinearMap.mem_ker.mpr
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

@[expose] public def CurveKernel (X : SchFT k) (x : HQ ℓ X.X 2) : Prop :=
  ∀ (C : SchFT k) [IsIntegral C.X] [Smooth C.π] [IsProjective C.π],
    Order.krullDim C.X = 1 → ∀ f : C ⟶ X, pullQ ℓ 2 f.hom x = 0

public lemma curve_detect [Curves] [Numerical] [OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness] [FFAlg k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (X : SchFT k)
    [IsIntegral X.X] [Smooth X.π] [IsProjective X.π] (hd : Order.krullDim X.X = 2)
    (hℓ : (ℓ : k) ≠ 0) (x : HQ ℓ X.X 2) (hx : x ∈ spanQ (.of_field X.π hℓ))
    (hk : CurveKernel X x) : x = 0 := by
  have := (FiniteCoh.of_smooth X.π hℓ).finiteQ 2
  refine separate (c1Q (.of_field X.π hℓ)).range x hx ?_
  rintro _ ⟨L,rfl⟩ ne
  have t := mt (Numerical.torsion p X hd L) (by
    rintro ⟨n,hn,h⟩
    apply ne
    refine (smul_eq_zero.mp (show (n : ℚ_[ℓ]) • (_ : HQ ℓ X.X 2) = 0 from ?_)).resolve_left
      (Nat.cast_ne_zero.mpr hn.ne')
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, h, map_zero])
  push Not at t
  obtain ⟨C,_,_,_,d,f,nz⟩ := t
  obtain ⟨e,he⟩ := (curve_Q C.π d hℓ).2
  refine ⟨e.toLinearMap ∘ₗ pullQ ℓ 2 f.hom,
    by rw [LinearMap.comp_apply, hk C d f, map_zero],?_,?_⟩
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, pullQ_c1Q, he]
    exact Int.cast_ne_zero.mpr nz
  · rintro _ ⟨M,rfl⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, pullQ_c1Q, he]
    exact ⟨_,rfl⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
