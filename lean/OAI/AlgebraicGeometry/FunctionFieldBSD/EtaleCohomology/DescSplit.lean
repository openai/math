module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescGlue

/-!
# Transferring horizontal sections across a Zariski-split map
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.LineDescent

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence LineBundle

variable {X Y Z W : Scheme.{0}} {f : Y ⟶ X} (D : Datum f)
variable (g : Z ⟶ Y)

def SplitAt (y : Y) : Prop :=
  ∃ (T : Scheme.{0}) (i : T ⟶ Z), IsOpenImmersion (i ≫ g) ∧ y ∈ Set.range (i ≫ g)

structure Horizontal where
  s : Z.Raw
  reg : (g.lineMap D.L).Reg s
  hor : ∀ {W : Scheme.{0}} (a b : W ⟶ Z)
    (h : (a ≫ g) ≫ f = (b ≫ g) ≫ f),
    a.rawMap s = d D h * b.rawMap s

variable {D g} (H : Horizontal D g)

def Good (y : Y) (t : Y.Raw) : Prop :=
  ∃ (T : Scheme.{0}) (i : T ⟶ Z), IsOpenImmersion (i ≫ g) ∧ y ∈ Set.range (i ≫ g) ∧
    (i ≫ g).rawMap t = i.rawMap H.s

variable {y : Y}

lemma good_exists (h : SplitAt g y) : ∃ t, Good H y t := by
  obtain ⟨T,i,hi,e⟩ := h
  obtain ⟨t,ht⟩ := (i ≫ g).rawMap_surjective (i.rawMap H.s)
  exact ⟨t,T,i,hi,e,ht⟩

lemma good_eventually {t} (h : Good H y t) : ∀ᶠ y' in nhds y, Good H y' t := by
  obtain ⟨T,i,hi,e,ht⟩ := h
  exact Filter.eventually_of_mem ((i ≫ g).opensRange.isOpen.mem_nhds e)
    (fun _ e' => ⟨T,i,hi,e',ht⟩)

lemma good_reg {t} (h : Good H y t) : D.L.RegAt y t := by
  obtain ⟨T,i,hi,⟨z,rfl⟩,ht⟩ := h
  rw [← regAt_pull_iff, ht, line_comp]
  exact H.reg.pull i z

lemma good_lift {t} (h : Good H y t) :
    ∃ V : Y.Opens, y ∈ V ∧ ∀ {W : Scheme.{0}} (a : W ⟶ Y), Set.range a ⊆ V →
      ∃ b : W ⟶ Z, b ≫ g = a ∧ b.rawMap H.s = a.rawMap t := by
  obtain ⟨T,i,hi,e,ht⟩ := h
  refine ⟨(i ≫ g).opensRange, e, fun a k => ?_⟩
  have hk : Set.range a ⊆ Set.range (i ≫ g) := by
    simpa only [Scheme.Hom.coe_opensRange] using k
  let b := IsOpenImmersion.lift (i ≫ g) a hk
  have hb : b ≫ (i ≫ g) = a := IsOpenImmersion.lift_fac _ _ _
  refine ⟨b ≫ i, (Category.assoc ..).trans hb, ?_⟩
  rw [raw_comp, ← ht, ← raw_comp, hb]

lemma good_hor (a b : W ⟶ Y) (h : a ≫ f = b ≫ f) (w : W)
    {t u} (ht : Good H (a w) t) (hu : Good H (b w) u) :
    a.rawMap t w = d D h w * b.rawMap u w := by
  obtain ⟨A,ha,la⟩ := good_lift H ht
  obtain ⟨B,hb,lb⟩ := good_lift H hu
  let V := a ⁻¹ᵁ A ⊓ b ⁻¹ᵁ B
  obtain ⟨i,ei,si⟩ := la (V.ι ≫ a) (by rintro _ ⟨z,rfl⟩; rw [Scheme.Hom.comp_apply]; exact z.2.1)
  obtain ⟨j,ej,sj⟩ := lb (V.ι ≫ b) (by rintro _ ⟨z,rfl⟩; rw [Scheme.Hom.comp_apply]; exact z.2.2)
  have k : (i ≫ g) ≫ f = (j ≫ g) ≫ f := by rw [ei,ej,Category.assoc,Category.assoc,h]
  have eq : V.ι.rawMap (a.rawMap t) = V.ι.rawMap (d D h * b.rawMap u) := by
    rw [map_mul, pull_d D _ h ei.symm ej.symm k, ← raw_comp, ← raw_comp,
      ← si, ← sj, H.hor i j k]
  let z : V := ⟨w,ha,hb⟩
  exact (V.ι.bijective_mapOs z).injective (congrFun eq z)

lemma good_eq {t u} (ht : Good H y t) (hu : Good H y u) : t y = u y := by
  simpa [d_id] using good_hor H (𝟙 Y) (𝟙 Y) rfl y ht hu

lemma local_of_split (U : X.Opens)
    (hs : ∀ y, f y ∈ U → SplitAt g y)
    (hu : ∀ z, f (g z) ∈ U → IsUnit (H.s z)) :
    ∃ A : Local D, A.U = U := by
  choose! t ht using fun y h => good_exists H (hs y h)
  let s : Y.Raw := fun y => t y y
  let e := unitize s
  have he (y) (hy : f y ∈ U) : e.val y = t y y := by
    apply unitize_apply (f := s)
    obtain ⟨T,i,hi,⟨z,rfl⟩,h⟩ := ht y hy
    change IsUnit (t _ ((i ≫ g) z))
    rw [← Scheme.Hom.isUnit_rawMap, h, Scheme.Hom.isUnit_rawMap]
    exact hu _ (by rwa [← Scheme.Hom.comp_apply])
  refine ⟨⟨U,e,?_,?_⟩,rfl⟩
  · intro y hy
    apply (good_reg H (ht y hy)).congr
    filter_upwards [(f ⁻¹ᵁ U).isOpen.mem_nhds hy, good_eventually H (ht y hy)] with z hz k
    rw [he z hz]
    exact good_eq H k (ht z hz)
  · intro W a b h w ha
    have hb : f (b w) ∈ U := by rwa [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
    rw [Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply, he _ ha, he _ hb]
    exact good_hor H a b h w (ht _ ha) (ht _ hb)

end OAI.AlgebraicGeometry.FunctionFieldBSD.LineDescent
