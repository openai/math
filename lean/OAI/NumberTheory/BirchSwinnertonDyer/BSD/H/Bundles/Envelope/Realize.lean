module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Scheme.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.SeedExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut

/-!
# Assembly: realization theorem
-/



noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.H.Bundles

namespace Envelope

open P2.H SharedCat Functor.LaxMonoidal Functor.Monoidal

private lemma criterion {A : Arith} {X : A.C} [Bundle X] (u : Cut X) (r : ℝ) :
    ↑r ≤ cutD X u ↔ ∃ V : Subobject X, V.fmap A.η = u ∧ r ≤ P2.H.deg (V : A.C) := by
  rw [cutD_apply, le_cutDegree]
  constructor
  · rintro ⟨h,h'⟩; exact ⟨sat u,h.liftCut_sat,h'⟩
  · rintro ⟨V,rfl,h⟩
    exact ⟨rational_liftCut _, h.trans (subdeg_le_cutDeg _)⟩

private lemma coe_ext {a b : WithBot ℝ} (h : ∀ r : ℝ, ↑r ≤ a ↔ ↑r ≤ b) : a = b := by
  apply le_antisymm
  · cases a
    · exact bot_le
    · exact (h _).mp le_rfl
  · cases b
    · exact bot_le
    · exact (h _).mpr le_rfl


variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive]
    {s : Scheme D F}
    [MonoidalCategory G] [SymmetricCategory G] [TensorExact G]
    [F.Braided]
    [Length.Complete G] [Length.Multiplicative G] [Linear ℚ G]

namespace Seed

variable [Fact s.Framed] (K : Seed s)

def cuts {X : K.C} (h : Bundle X) : Degree (Subobject (K.η.obj X)) :=
  @cutD K.over.arith X ⟨h⟩

variable {K} {X Y : K.C} {A B : Interval s}

lemma criterion' (h : Bundle X) (u : Subobject (K.η.obj X)) (r : ℝ) :
    ↑r ≤ K.cuts h u ↔ ∃ V : Subobject X, V.fmap K.η = u ∧ r ≤ K.deg V :=
  @criterion K.over.arith X ⟨h⟩ u r

lemma cuts_j (u : Subobject A.g) :
    K.cuts (K.bundle_j A) u = A.dg u :=
  coe_ext fun _ => (criterion' ..).trans (K.realized u _)

lemma cuts_iso (h : Bundle X) (i : K.j.obj A ≅ X) :
    A.dg.Iso (K.cuts h) (Subobject.pushOrderIso (K.η.map i.hom)) where
  size_eq x := size_push_of_mono (K.η.map i.hom) x
  deg_eq u := by
    change K.cuts h (u.push (K.η.map i.hom)) = A.dg u
    apply coe_ext
    intro r
    rw [criterion', ← K.realized]
    constructor
    · rintro ⟨V,e,hv⟩
      refine ⟨V.push i.inv,?_,by rwa [deg_push]⟩
      rw [Subobject.fmap_push,e, ← Subobject.push_comp, ← K.η.map_comp,
        Iso.hom_inv_id,K.η.map_id,Subobject.push_id]
    · rintro ⟨V,rfl,hv⟩
      exact ⟨V.push i.hom,Subobject.fmap_push ..,by rwa [deg_push]⟩

def prodIso (i : K.j.obj A ≅ X) (j : K.j.obj B ≅ Y) :
    K.j.obj (A ⊗ B) ≅ X ⊗ Y :=
  (μIso K.j A B).symm ≪≫ (i ⊗ᵢ j)

section
omit [Length.Multiplicative G] [Linear ℚ G]
lemma prod_map (i : K.j.obj A ≅ X) (j : K.j.obj B ≅ Y) :
    K.η.map (prodIso i j).hom = (K.η.map i.hom ⊗ₘ K.η.map j.hom) ≫ μ K.η _ _ := by
  symm
  rw [μ_natural]
  have w : i.hom ⊗ₘ j.hom = μ K.j A B ≫ (prodIso i j).hom :=
    (Iso.hom_inv_id_assoc (μIso K.j A B) _).symm
  rw [w,K.η.map_comp, ← Category.assoc, K.mul, Category.id_comp]

def cutTensor (u : Subobject (K.η.obj X)) (v : Subobject (K.η.obj Y)) :=
  imageSubobject ((u.arrow ⊗ₘ v.arrow) ≫ μ K.η X Y)

lemma tensor_eq (i : K.j.obj A ≅ X) (j : K.j.obj B ≅ Y)
    (u : Subobject (K.η.obj (K.j.obj A))) (v : Subobject (K.η.obj (K.j.obj B))) :
    (u.tensor v).push (K.η.map (prodIso i j).hom) =
      cutTensor (u.push (K.η.map i.hom)) (v.push (K.η.map j.hom)) := by
  rw [prod_map, Subobject.push_comp, Subobject.push_tensor, Subobject.tensor_def,
    ← Subobject.image_comp]
  rfl

end

lemma frame (hX : Bundle X) (hY : Bundle Y) :
    Frame (K.cuts hX) (K.cuts hY) (K.cuts (hX.tensor hY))
      (fun u => cutTensor u ⊤) (fun v => cutTensor ⊤ v) := by
  obtain ⟨A,⟨a⟩⟩ := hX.exists_iso
  obtain ⟨B,⟨b⟩⟩ := hY.exists_iso
  let i := a.symm
  let j := b.symm
  refine (A.frame B).iso (cuts_iso _ i) (cuts_iso _ j) (cuts_iso _ (prodIso i j)) ?_ ?_
  · intro x
    have e := tensor_eq i j x ⊤
    rw [show Subobject.push (K.η.map j.hom) ⊤ = ⊤ from
      map_top (Subobject.pushOrderIso _)] at e
    exact e
  · intro y
    have e := tensor_eq i j ⊤ y
    rw [show Subobject.push (K.η.map i.hom) ⊤ = ⊤ from
      map_top (Subobject.pushOrderIso _)] at e
    exact e

lemma compat (K : Seed s) : FrameCompat K.over.arith where
  frame X Y hX hY := frame (X := X) (Y := Y) hX.isZero_of_sub_torsion hY.isZero_of_sub_torsion

variable (K)

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

def sumIso (A B : Interval s) : K.j.obj A ⊞ K.j.obj B ≅ K.j.obj (A.add B) :=
  (biprod.uniqueUpToIso _ _ (isBinaryBilimitOfPreserves K.j (A.biBilimit B))).symm

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Interval

variable {U V : R} (x : D.Mark U) (y : D.Mark V)

def addIso :
    K.j.obj (of s x) ⊞ K.j.obj (of s y) ≅ K.j.obj (of s (D.add x y)) :=
  K.sumIso _ _ ≪≫ K.j.mapIso (strong_add_of x y).iso

section
omit [MonoidalCategory G] [SymmetricCategory G] [TensorExact G] [F.Braided]
  [Length.Complete G] [Length.Multiplicative G] [Linear ℚ G] [Fact s.Framed]

lemma add_inl : K.η.map (biprod.inl ≫ (K.addIso x y).hom) = F.map biprod.inl := by
  have w : biprod.inl ≫ (K.sumIso (of s x) (of s y)).hom =
      K.j.map (bi (of s x) (of s y)).inl := biprod.inl_desc _ _
  rw [addIso,Iso.trans_hom, ← Category.assoc,w,Functor.mapIso_hom, K.η.map_comp,
    η_j, η_j, generic_bi_inl, Strong.generic_iso]
  simp

lemma add_inr : K.η.map (biprod.inr ≫ (K.addIso x y).hom) = F.map biprod.inr := by
  have w : biprod.inr ≫ (K.sumIso (of s x) (of s y)).hom =
      K.j.map (bi (of s x) (of s y)).inr := biprod.inr_desc _ _
  rw [addIso,Iso.trans_hom, ← Category.assoc,w,Functor.mapIso_hom, K.η.map_comp,
    η_j, η_j, generic_bi_inr, Strong.generic_iso]
  simp

lemma lift_iff (f : F.obj U ⟶ F.obj V) :
    (∃ g : K.j.obj (of s x) ⟶ K.j.obj (of s y), K.η.map g = f) ↔
      s.degree x ⊤ ≤ s.degree (D.add x y) (graphCut F f) := by
  rw [← dg_add_of, ← dg_of]
  change _ ↔ Integral (of s x) (of s y) f
  constructor
  · rintro ⟨g,rfl⟩
    exact K.integral g
  · intro h
    let g : of s x ⟶ of s y := ⟨f,h⟩
    exact ⟨K.j.map g,K.η_j g⟩

lemma structural {x : D.Mark U} {y : D.Mark V} {i} (h : D.Structural x y i) :
    ∃ e : K.j.obj (of s x) ≅ K.j.obj (of s y), K.η.map e.hom = F.map i.hom :=
  ⟨K.j.mapIso (strong_of h).iso, K.η_j _⟩

end

def productIso :
    K.j.obj (of s x) ⊗ K.j.obj (of s y) ≅ K.j.obj (of s (D.mul x y)) :=
  μIso K.j _ _ ≪≫ K.j.mapIso (strong_mul_of x y).iso

def oneIso : 𝟙_ K.C ≅ K.j.obj (of s D.one) :=
  εIso K.j ≪≫ K.j.mapIso strong_one.iso

section
omit [Length.Multiplicative G] [Linear ℚ G]

lemma product :
    μ K.η _ _ ≫ K.η.map (K.productIso x y).hom = μ F U V := by
  rw [productIso,Iso.trans_hom,K.η.map_comp, ← Category.assoc,
    μIso_hom,K.mul,Category.id_comp]
  exact K.η_j _

lemma one : ε K.η ≫ K.η.map K.oneIso.hom = ε F := by
  rw [oneIso,Iso.trans_hom,K.η.map_comp, ← Category.assoc,
    εIso_hom,K.unit,Category.id_comp]
  exact K.η_j _

end

def interpret : s.Interpret where
  category := K.asFiberCat
  structureOver := K.over
  fiber x := FiberObj.data (K.j.obj (of s x))

lemma cut_symbol (u : Subobject (F.obj U)) :
    K.cuts (K.bundle_j (of s x)) u = s.degree x u :=
  (cuts_j (K := K) (A := of s x) u).trans (by rw [dg_of])

/- Bundle objects themselves come from symbol intervals (suffix of prefix). -/
section

omit [MonoidalCategory G] [SymmetricCategory G] [TensorExact G] [F.Braided]
  [Length.Complete G] [Length.Multiplicative G] [Linear ℚ G] [Fact s.Framed]

lemma pre_is_kernel {u : Subobject A.g} (h : A.dg.Rat u) :
    Nonempty (kernel (K.j.map (A.quo h)) ≅ K.j.obj (A.pre h)) := by
  have e : kerSet (A.quo h) = u := by
    change kernelSubobject u.proj = _
    rw [← Subobject.pull_bot, Subobject.pull_proj_bot]
  have aux : ∀ {v} (hv : A.dg.Rat v), v = u → (A.pre hv) = (A.pre h) := by
    rintro _ _ rfl
    rfl
  rw [← aux (rat_kerSet (A.quo h)) e]
  exact ⟨(PreservesKernel.iso K.j (A.quo h)).symm ≪≫ K.j.mapIso
    ((kernelIsKernel _).conePointUniqueUpToIso (incIsKernel _))⟩

omit [Length G] in
lemma quotient_ker {V W : G} (f : V ⟶ W) [Epi f] :
    ∃ e : (kernelSubobject f).quot ≅ W, (kernelSubobject f).proj ≫ e.hom = f := by
  let q := cokernel.desc _ f (kernelSubobject_arrow_comp _)
  have h : (kernelSubobject f).proj ≫ q = f := cokernel.π_desc ..
  have : Epi q := epi_of_epi_fac h
  have : Mono q := by
    rw [← Subobject.kernel_eq_bot_iff]
    apply Subobject.pull_injective (kernelSubobject f).proj
    rw [← Subobject.kernel_comp,h,Subobject.pull_proj_bot]
  have : IsIso q := isIso_of_mono_of_epi _
  exact ⟨asIso q, h⟩

lemma as_suffix (A : Interval s) :
    ∃ (u : Subobject (of s A.a).g) (h : (of s A.a).dg.Rat u)
      (v : Subobject ((of s A.a).pre h).g) (hv : ((of s A.a).pre h).dg.Rat v),
      Nonempty ((((of s A.a).pre h).suf hv) ≅ A) := by
  let u := Subobject.mk A.i
  have h : (of s A.a).dg.Rat u := by
    rw [dg_of, show u = A.lift ⊤ by rw [Band.lift_top,imageSubobject_mono]]
    exact A.top
  let B := (of s A.a).pre h
  let e : B.g ≅ A.m := Subobject.underlyingIso A.i
  have he : e.hom ≫ A.i = u.arrow := by
    rw [← cancel_epi e.inv,Iso.inv_hom_id_assoc]
    exact (Subobject.underlyingIso_arrow A.i).symm
  let v := kernelSubobject (e.hom ≫ A.q)
  have hv : B.dg.Rat v := by
    change ((of _ _).pre h).dg v ≠ ⊥
    rw [dg_pre,dg_of,show v.push u.arrow = A.lift ⊥ from ?_]
    · exact A.bot
    dsimp only [v]
    rw [Subobject.kernel_comp, ← he, Subobject.push_comp,
      Subobject.push_pull_of_epi,Band.lift,Subobject.pull_bot]
  refine ⟨u,h,v,hv, ?_⟩
  obtain ⟨e',he'⟩ := quotient_ker (e.hom ≫ A.q)
  have : IsIso B.q :=
    inferInstanceAs <| IsIso (pullback.fst u.arrow (𝟙 _))
  have eb : B.i = B.q ≫ u.arrow := by
    change pullback.snd u.arrow (𝟙 _) ≫ 𝟙 _ = pullback.fst u.arrow (𝟙 _) ≫ _
    rw [pullback.condition]
  have st : (B.suf hv).Strong A e' := by
    refine ⟨Iso.refl _, asIso B.q ≪≫ e,D.refl A.a, ?_, ?_⟩
    · change B.i ≫ F.map (𝟙 _) = (B.q ≫ e.hom) ≫ A.i
      rw [eb,F.map_id,Category.comp_id,Category.assoc,he]
    · change (B.q ≫ v.proj) ≫ e'.hom = (B.q ≫ e.hom) ≫ _
      rw [Category.assoc,he',Category.assoc]
  exact ⟨st.iso⟩

lemma exists_interval (X' : K.C) (b : Bundle X') :
    ∃ (V : R) (v : D.Mark V) (M : K.C) (i : M ⟶ K.j.obj (of s v)) (q : M ⟶ X'),
      Mono i ∧ Bundle (cokernel i) ∧ Epi q := by
  obtain ⟨A, ⟨e⟩⟩ := b.exists_iso
  obtain ⟨u,h,v,hv,⟨d⟩⟩ := as_suffix A
  let B := of s A.a
  let f := K.j.map (B.quo h)
  obtain ⟨c⟩ := K.pre_is_kernel h
  exact ⟨_,A.a,kernel f,kernel.ι f,
    c.hom ≫ K.j.map ((B.pre h).quo hv) ≫ K.j.map d.hom ≫ e.inv,
    inferInstance,(K.bundle_j _).sub (Abelian.factorThruCoimage _), inferInstance⟩

end

def model : s.Model where
  toInterpret := K.interpret
  frameCompat := K.compat
  bundle_obj x := ⟨K.bundle_j (of s x)⟩
  cutDegree_obj x u := K.cut_symbol x u
  addIso := K.addIso
  generic_inl := K.add_inl
  generic_inr := K.add_inr
  mulIso := K.productIso
  generic_mulIso := K.product
  oneIso := K.oneIso
  generic_oneIso := K.one
  structural := K.structural
  lift_iff := K.lift_iff
  exists_interval X' b := by
    obtain ⟨V,v,M,i,q,m,s,e⟩ := K.exists_interval X' b.isZero_of_sub_torsion
    exact ⟨V,v,M,i,q,m,⟨s⟩,e⟩

end Seed

public theorem exists_model (s : Scheme D F) (h : s.Framed) : Nonempty s.Model := by
  have : Fact s.Framed := ⟨h⟩
  obtain ⟨K⟩ := seed_exists s
  exact ⟨K.model⟩

end Envelope
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
