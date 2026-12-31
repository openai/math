module

public import OAI.AlgebraicGeometry.Langlands.CFF.Net
public import OAI.NumberTheory.Langlands.AG.ValuativeBasic

/-! # Valued points along a perfected curve -/

@[expose] public section

noncomputable section
open CategoryTheory Set OAI.NumberTheory.Langlands.AG Space

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k] [IsAlgClosed k] {D : FunctionField k} {X : Space k}

variable {V : CommAlgCat.{0} k} [IsDomain V] [ValuationRing V]

omit [IsAlgClosed k] in
theorem valuative_inj (h : ValuativeUniqueness (toPt X))
    (L : CommAlgCat.{0} k) [Algebra V L] [IsScalarTower k V L] [IsFractionRing V L] :
    Function.Injective (X.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k V L))) := by
  let i : V ⟶ L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k V L)
  let e := IsLocalization.algEquiv (nonZeroDivisors V) L (FractionRing V)
  let a : L ⟶ fracAlg V := CommAlgCat.ofHom (e.toAlgHom.restrictScalars k)
  have hai : i ≫ a = toFrac V := by ext; exact e.commutes _
  intro x y he
  apply h x y _ rfl
  rw [← hai,X.map_comp, X.map_comp]
  exact congrArg _ he

theorem loc_inj (h : ValuativeUniqueness (toPt X)) (w : D.Places) :
    Function.Injective (X.map (D.locGen w)) := valuative_inj (V := D.Loc w) h D.Gen

theorem Net.ext_gen (h : ValuativeUniqueness (toPt X)) {x y : Net D X}
    (e : x.gen = y.gen) : x = y :=
  Net.ext e (funext fun w => loc_inj h w (by rw [x.eq_loc,y.eq_loc,e]))

variable {K : Type} [Field K] [Algebra k K] [Algebra V K] [IsScalarTower k V K]
  [IsFractionRing V K]
local notation "K'" => CommAlgCat.of k K

abbrev toGeneric (V : CommAlgCat.{0} k) (K : Type) [Field K] [Algebra k K]
    [Algebra V K] [IsScalarTower k V K] : V ⟶ CommAlgCat.of k K :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k V K)

local notation "j" => toGeneric V K

omit [IsAlgClosed k] [IsDomain V] [ValuationRing V] in
private theorem lift_of_range {B : CommAlgCat.{0} k} (f : B ⟶ K')
    (h : ∀ b, f b ∈ (j).hom.range) :
    ∃ g : B ⟶ V, g ≫ j = f := by
  let e := AlgEquiv.ofInjective (j).hom (IsFractionRing.injective V K)
  refine ⟨CommAlgCat.ofHom (e.symm.toAlgHom.comp (f.hom.codRestrict _ h)),?_⟩
  ext b
  exact congrArg Subtype.val (e.apply_symm_apply ⟨_,h b⟩)

theorem lift_generic (f : D.Gen ⟶ K') :
    (∃ g : D.Gen ⟶ V, g ≫ j = f) ∨
    (∃ (w : D.Places) (g : D.Loc w ⟶ V), g ≫ j = D.locGen w ≫ f ∧ IsLocalHom g.hom) := by
  let R : Subalgebra k D.Generic := (j).hom.range.comap f.hom
  by_cases ht : R = ⊤
  · exact .inl (lift_of_range _ fun a => show a ∈ R from ht.symm ▸ trivial)
  have hv (a : D.Generic) : a ∈ R ∨ a⁻¹ ∈ R := by
    change _ ∨ f.hom _ ∈ (j).hom.range
    rw [map_inv₀]
    exact (ValuationRing.iff_isInteger_or_isInteger V K).mp inferInstance (f a)
  let P : Place k D.Generic := ⟨R, ht, hv⟩
  let w := D.ordinaryPlace P
  have he (a : D.Generic) : a ∈ D.localRing w ↔ f a ∈ (j).hom.range := by
    change a ∈ (D.perfectPlace (D.ordinaryPlace P)).ring ↔ a ∈ P.ring
    rw [D.perfect_ordinary]
  obtain ⟨g,hg⟩ := lift_of_range (D.locGen w ≫ f) (fun a => (he _).mp a.property)
  refine .inr ⟨w,g,hg,⟨fun a ha => ?_⟩⟩
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp ha
  have e : (j (g a)) = f a :=
    congrArg (fun φ : D.Loc w ⟶ K' => φ a) hg
  have em : f a * j b = 1 := by rw [← e,← map_mul, hb,map_one]
  have hi : (a : D.Generic)⁻¹ ∈ D.localRing w := by
    rw [he]
    change f.hom _ ∈ (j).hom.range
    rw [map_inv₀]
    exact ⟨b,(inv_eq_of_mul_eq_one_right em).symm⟩
  have hn : (a : D.Generic) ≠ 0 := fun h =>
    ha.ne_zero (by rw [show a = 0 from Subtype.ext h,map_zero])
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,hi⟩,Subtype.ext (mul_inv_cancel₀ hn)⟩

theorem Net.valued (x : Net D X) (hs : ValuativeUniqueness (toPt X))
    (f : D.Gen ⟶ K') (y : X V)
    (h : X.map f x.gen = X.map j y) :
    (∃ g : D.Gen ⟶ V, g ≫ j = f ∧ X.map g x.gen = y) ∨
    (∃ (w : D.Places) (g : D.Loc w ⟶ V), g ≫ j = D.locGen w ≫ f ∧
      IsLocalHom g.hom ∧ X.map g (x.loc w) = y) := by
  have hinj : Function.Injective (X.map j) := valuative_inj (V := V) hs K'
  obtain ⟨g,e⟩|⟨w,g,e,hg⟩ := lift_generic (V := V) f
  · exact .inl ⟨g,e,hinj (by rw [← X.map_comp,e,h])⟩
  · exact .inr ⟨w,g,e,hg,hinj (by rw [← X.map_comp,e,X.map_comp,x.eq_loc,h])⟩

/-- Local points spread out. -/
def Spreads (D : FunctionField k) (X : Space k) :=
  ∀ (w : D.Places) (z : X (D.Loc w)),
    ∃ S : Set D.Places, S.Finite ∧ ∃ h : w ∉ S, ∃ y, X.map (D.regLoc h) y = z

theorem Spreads.net (h : Spreads D X) (hs : ValuativeUniqueness (toPt X))
    (hp : ValuativeExistence (toPt X)) (gen : X D.Gen) :
    ∃ x : Net D X, x.gen = gen := by
  have aux (w : D.Places) : ∃ z, X.map (D.locGen w) z = gen := by
    obtain ⟨z,hz,_⟩ := hp.exists_lift (V := D.Loc w) gen () rfl
    exact ⟨z,hz⟩
  choose loc eq using aux
  refine ⟨⟨gen,loc,eq,fun w => ?_⟩,rfl⟩
  obtain ⟨S,hs',hw,y,hy⟩ := h w (loc w)
  exact ⟨S,hs',hw,y,fun v hv => loc_inj hs v (by
    rw [← X.map_comp,D.regLoc_locGen,← D.regLoc_locGen hw,X.map_comp,hy,eq,eq])⟩

end OAI.AlgebraicGeometry.Langlands.CFF
