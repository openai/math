module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Frame

/-!
# Constructing homogeneous cochains from values in wires

In degree zero we can use any assignment of wires to place cells;
in degree one a wire depending on the relative color (at a level
visible to the global station).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Raw P2 P4 Common _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat FM

variable {C : Context} {S : Finset Nat.Primes} {F : Level}
variable {M : FRep (GalS ℚ S)} {v : Place ℚ} {D : Sheet C}
variable {A : ModuleCat.{0} ℤ}

attribute [local instance 1] AddCommGroup.toIntModule

section
variable {H T : Type} [Group H] [Group T] [TopologicalSpace H] [TopologicalSpace T]
  [IsTopologicalGroup H] (ι : T →ₜ* H) (φ : H →ₜ* GalS ℚ S) (n : ℕ)

private abbrev encode (p : (Fin (n+1) → H) → (A ⟶ M.ab.obj))
    (lc : IsLocallyConstant p)
    (inv : ∀ q h, p (fun i => q i * ι h) = p q) :
    A ⟶ ((M.obj.res (φ.comp ι)).ambient ι).X n :=
  ModuleCat.ofHom (show A →ₗ[ℤ] (M.obj.res (φ.comp ι)).Amb ι n from {
    toFun := fun a => ⟨⟨fun q => (M.spin (φ (q 0)⁻¹)).hom (p q a), by
      exact (((M.lc_spin.comp_continuous
        (φ.continuous.comp ((continuous_apply 0).inv))).prodMk lc).comp
          (fun x => (x.1.hom (x.2 a) : M.obj))).continuous⟩, by
      intro q h
      change (M.spin (φ (q 0 * ι h)⁻¹)).hom (p _ a) =
        (M.spin (φ (ι h⁻¹))).hom ((M.spin (φ (q 0)⁻¹)).hom (p q a))
      rw [inv, mul_inv_rev, map_mul, ← map_inv, FRep.spin_mul]; rfl⟩
    map_add' a b := Subtype.ext (ContinuousMap.ext fun q =>
      map_add (p q ≫ (M.spin (φ (q 0)⁻¹)).hom).hom a b)
    map_smul' k a := Subtype.ext (ContinuousMap.ext fun q =>
      LinearMap.map_smul (p q ≫ (M.spin (φ (q 0)⁻¹)).hom).hom k a) })
end

/-! ## Local zero -/

private def assign (p : Cell F v → (A ⟶ M.ab.obj)) : A ⟶ (RoomAt M v).X 0 :=
  encode v.loc (GalS.proj ℚ S) 0 (fun t => p (cell F v (t 0))) (by
    have k : IsLocallyConstant (cell F v) := by
      rw [show cell F v = (fun η => turn η (cell F v 1)) ∘ F.res from
        funext fun g => by simp [← cell_mul]]
      exact ((IsLocallyConstant.iff_continuous _).mpr F.continuous_res).comp _
    exact (k.comp p).comp_continuous
      (continuous_apply (A:=fun _ => G) (T:=fun _ => inferInstance) 0))
    (fun q h => congrArg p ((cell_eq F).mpr ⟨_, ⟨h,rfl⟩,rfl⟩).symm)

private lemma assign_glyph (p : Cell F v → (A ⟶ M.ab.obj)) (g) :
    assign p ≫ glyph M v 0 ![g] = p (cell F v g) := by
  refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
  change (shift M g).hom ((shift M g⁻¹).hom _) = _
  rw [shift_mul_apply,mul_inv_cancel,shift_one]; rfl

lemma assign_read (y : Cell F v → Thread D M.ab) :
    ∃ x : El ((RoomW D M v).X 0), Heard 0 x ∧
      ∀ g, read 0 ![g] x = y (cell F v g) := by
  obtain ⟨_,_,a,p,e⟩ := Supported.finite_family (W:=D.PW) (fun w => supported D.PW (y w))
  exact ⟨_,(supported _ a).map (assign p),fun g =>
    (read_make 0 (assign p) _ _).trans (by rw [assign_glyph,e])⟩

/-! ## Global -/

private lemma height (n : ℕ) (p : (Fin (n+1) → GalS ℚ S) → (A ⟶ M.ab.obj))
    (lc : IsLocallyConstant p)
    (inv : ∀ q h, p (fun i => q i * h) = p q) :
    ∃ f : A ⟶ (Glob M).X n, ∀ v q,
      (f ≫ (arLocAt M v).f n) ≫ glyph M v n q =
        p (fun i => GalS.proj ℚ S (q i)) := by
  refine ⟨encode (.id _) (.id _) n p lc inv, fun v q => ?_⟩
  refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
  change (shift M (q 0)).hom
    ((M.spin ((GalS.proj ℚ S (q 0))⁻¹)).hom _) = _
  rw [← map_inv, ← shift, shift_mul_apply,mul_inv_cancel,shift_one]; rfl

lemma isIso_place (v : Place ℚ) :
    IsIso ((arLocAt M v).f 0 ≫ glyph M v 0 ![1]) := by
  rw [isIso_iff_mono_and_epi]
  constructor
  · rw [ModuleCat.mono_iff_injective]
    intro f b e
    change (shift M 1).hom (f.val _) = (shift M 1).hom (b.val _) at e
    rw [shift_one] at e
    have : f.val ![1] = b.val ![1] := by
      rw [show ![1] = ⇑(GalS.proj ℚ S) ∘ ![1] from
        funext fun i => by fin_cases i; exact (map_one _).symm]
      exact e
    refine Subtype.ext (ContinuousMap.ext fun q => ?_)
    let g := q 0
    have t : (fun i => ![1] i * ContinuousMonoidHom.id _ g) = q :=
      funext fun i => by fin_cases i; exact one_mul g
    rw [← t,CRep.Amb.equivariance,CRep.Amb.equivariance,this]
  · obtain ⟨p,h⟩ := height (M:=M) 0 (fun _ => 𝟙 _) (.const _) (by intros; rfl)
    have k : p ≫ ((arLocAt M v).f 0 ≫ glyph M v 0 ![1]) = 𝟙 _ := by
      rw [← Category.assoc]
      exact h v _
    exact SplitEpi.epi ⟨p,k⟩

private lemma send_palette (see : Sees (.glob S) F)
    (p : F.G → (A ⟶ M.ab.obj)) :
    ∃ f : A ⟶ (Glob M).X 1, ∀ v g h,
      (f ≫ (arLocAt M v).f 1) ≫ glyph M v 1 ![g,h] =
        p (F.res (h*g⁻¹)) := by
  let π := GalS.proj ℚ S
  obtain ⟨k,ek⟩ := (Function.factorsThrough_iff _).mp
    (show Function.FactorsThrough F.res π from
      fun _ _ e => see.eq_of (Node.Agree.glob_iff.mpr e))
  have lc : IsLocallyConstant k :=
    (IsLocallyConstant.iff_continuous _).mpr
      ((π.continuous.isClosedMap.isQuotientMap π.continuous
        (GalRam.proj_surjective ℚ S)).continuous_iff.mpr (ek ▸ F.continuous_res))
  obtain ⟨f,e⟩ := height (M:=M) 1 (fun q => p (k (q 1 * (q 0)⁻¹)))
    ((lc.comp p).comp_continuous ((continuous_apply 1).mul (continuous_apply 0).inv))
    (by intros; simp)
  refine ⟨f,fun v g h => (e ..).trans ?_⟩
  rw [ek,Function.comp_apply,map_mul,map_inv]
  rfl

abbrev atRoom (D : Sheet C) (M : FRep (GalS ℚ S)) (v : Place ℚ) :=
  D.CW.map (arLocAt M v)

/-- Realize a relative-color assignment globally, with those values locally everywhere. -/
lemma relative_read (see : Sees (.glob S) F)
    (r : F.G → Thread D M.ab) :
    ∃ x : El ((D.CW.obj (Glob M)).X 1),
      ∀ v, Heard 1 (ap ((atRoom D M v).f 1) x) ∧
        ∀ g h, read 1 ![g,h] (ap ((atRoom D M v).f 1) x) = r (F.res (h*g⁻¹)) := by
  obtain ⟨_,_,a,p,e⟩ := Supported.finite_family (W:=D.PW) (fun w => supported D.PW (r w))
  obtain ⟨f,k⟩ := send_palette see p
  refine ⟨ap (D.PW.map f) a,fun v => ?_⟩
  have w : ap ((atRoom D M v).f 1) (ap (D.PW.map f) a) =
      ap (D.PW.map (f ≫ (arLocAt M v).f 1)) a := by
    rw [D.PW.map_comp,ap_comp]; rfl
  rw [w]
  exact ⟨(supported _ a).map _, fun g h => (read_make 1 _ a ![g,h]).trans (by rw [k,e])⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
