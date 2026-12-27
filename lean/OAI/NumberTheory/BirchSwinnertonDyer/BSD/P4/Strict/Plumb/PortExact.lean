module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES
public import Mathlib.Order.Filter.Finite

/-!
# Port formation is exact and commutes with limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

namespace Plumb

variable {ι : Type} {A : Type*} [Category* A]
variable {J : Type*} [Category* J]

set_option backward.isDefEq.respectTransparency false in
def isLimitParts {B : Type*} [Category* B] {D : J ⥤ B} (c : Cone D)
    (H : B ⥤ A) (K : ι → B ⥤ A)
    (p : ∀ v, H ⟶ K v)
    (mono : ∀ (b : B) (x : A) (f g : x ⟶ H.obj b),
      (∀ v, f ≫ (p v).app b = g ≫ (p v).app b) → f = g)
    (lift : ∀ (b : B) (x : A) (f : ∀ v, x ⟶ (K v).obj b),
      ∃ g : x ⟶ H.obj b, ∀ v, g ≫ (p v).app b = f v)
    (h : ∀ v, IsLimit ((K v).mapCone c)) :
    IsLimit (H.mapCone c) := by
  let t (v : ι) (s : Cone (D ⋙ H)) :=
    (Cone.postcompose (Functor.whiskerLeft D (p v))).obj s
  choose g hg using fun s : Cone (D ⋙ H) =>
    lift c.pt s.pt (fun v => (h v).lift (t v s))
  refine ⟨g, ?_, ?_⟩
  · intro s j
    apply mono
    intro v
    erw [Category.assoc, Functor.mapCone_π_app, (p v).naturality, ← Category.assoc, hg]
    exact (h v).fac (t v s) j
  · intro s m hm
    apply mono
    intro v
    rw [hg]
    refine (h v).uniq (t v s) (m ≫ (p v).app c.pt) (fun j => ?_)
    erw [Functor.mapCone_π_app, Category.assoc, ← (p v).naturality, ← Category.assoc]
    erw [← Functor.mapCone_π_app, hm]
    rfl

variable [Abelian A]

section Fiber
variable {B : Type*} [Category* B] {D : J ⥤ B} {X Y : B ⥤ CochainComplex A ℤ}

abbrev fiber (f : X ⟶ Y) : B ⥤ CochainComplex A ℤ where
  obj b := mappingFiber (f.app b)
  map g := mappingFiber.map _ _ _ _ (f.naturality g)
  map_id b := by simp
  map_comp g h := by simp [← mappingFiber.map_comp]

def isLimitFiber [HasLimitsOfShape J A] (c : Cone D) (f : X ⟶ Y)
    (hx : IsLimit (X.mapCone c)) (hy : IsLimit (Y.mapCone c)) :
    IsLimit ((fiber f).mapCone c) := by
  apply isLimitOfEval
  intro i
  let j := i - 1
  have h : j + 1 = i := by dsimp [j]; omega
  let H := fiber f ⋙ eval _ _ i
  let K : Bool → B ⥤ A
    | false => X ⋙ eval _ _ i
    | true => Y ⋙ eval _ _ j
  let p : ∀ b, H ⟶ K b
    | false => ⟨fun b => mappingFiber.fst (f.app b) _, fun _ _ g =>
        mappingFiber.map_f_fst _ _ _ _ (f.naturality g) _⟩
    | true => ⟨fun b => mappingFiber.snd (f.app b) _ _ h, fun _ _ g =>
        mappingFiber.map_f_snd _ _ _ _ (f.naturality g) _ _ h⟩
  refine isLimitParts c H K p ?_ ?_ ?_
  · intro b x a a' he
    exact mappingFiber.hom_ext (f.app b) _ h (he false) (he true)
  · intro b x a
    refine ⟨mappingFiber.liftX (f.app b) _ _ h (a false) (a true), ?_⟩
    rintro (_|_)
    · exact mappingFiber.liftX_fst ..
    · exact mappingFiber.liftX_snd ..
  · rintro (_|_)
    · exact isLimitOfPreserves (eval _ _ i) hx
    · exact isLimitOfPreserves (eval _ _ j) hy

end Fiber

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable [Finite ι]

def isLimit_port [HasLimitsOfShape J A] {T : J ⥤ Plumb ι A} (c : Cone T)
    (hg : IsLimit ((port A .G).mapCone c))
    (hb : IsLimit ((port A .B).mapCone c))
    (hl : ∀ v, IsLimit ((port A (.L v)).mapCone c)) (x : Port ι) :
    IsLimit ((port A x).mapCone c) := by
  let pp (v : ι) : port A .P ⟶ port A (.L v) :=
    ⟨fun X => X.proj v, fun _ _ _ => biproduct.map_π ..⟩
  let hp : IsLimit ((port A .P).mapCone c) :=
    isLimitParts c _ _ pp (fun _ _ _ _ => biproduct.hom_ext _ _)
      (fun _ _ f => ⟨biproduct.lift f, biproduct.lift_π f⟩) hl
  let arch : port (ι:=ι) A .G ⟶ port A .B := ⟨_, fun _ _ f => f.arch⟩
  let loc : port (ι:=ι) A .D ⟶ port A .P := ⟨_, fun _ _ f => f.loc⟩
  let hd : IsLimit ((port A .D).mapCone c) := isLimitFiber c arch hg hb
  cases x with
  | G => exact hg
  | B => exact hb
  | L v => exact hl v
  | P => exact hp
  | D => exact hd
  | C => exact isLimitFiber c loc hd hp


private lemma ses_biproduct {X Y Z : ι → A}
    {f : ∀ v, X v ⟶ Y v} {g : ∀ v, Y v ⟶ Z v} (h : ∀ v, IsSES (f v) (g v)) :
    IsSES (biproduct.map f) (biproduct.map g) := by
  have : ∀ v, Mono (f v) := fun v => (h v).mono
  have : ∀ v, Epi (g v) := fun v => (h v).epi
  refine ⟨.of_comp_eq_zero ?_ ?_, inferInstance, inferInstance⟩
  · apply biproduct.hom_ext
    intro v
    rw [Category.assoc, biproduct.map_π, biproduct.map_π_assoc,
      (h v).zero, comp_zero, zero_comp]
  intro B C a b ha hb
  let := Fintype.ofFinite ι
  rw [← Category.id_comp b, ← biproduct.total, Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_eq_zero
  intro v _
  rw [Category.assoc, ← Category.assoc]
  apply (h v).toExactPair.comp_eq_zero
  · rw [Category.assoc, ← biproduct.map_π, ← Category.assoc, ha, zero_comp]
  · rw [← biproduct.ι_map_assoc, hb, comp_zero]


variable {X Y Z : Plumb ι A} (f : X ⟶ Y)

lemma ses_port (g : Y ⟶ Z) (hg : IsSES f.G g.G) (hb : IsSES f.B g.B)
    (hl : ∀ v, IsSES (f.L v) (g.L v)) (x : Port ι) :
    IsSES ((port A x).map f) ((port A x).map g) := by
  have hd : IsSES f.D g.D := mappingFiber.isSES_map hg hb (h := f.arch) (h' := g.arch)
  have hp : IsSES f.P g.P := ses_biproduct hl
  cases x with
  | G => exact hg
  | B => exact hb
  | L v => exact hl v
  | P => exact hp
  | D => exact hd
  | C => exact mappingFiber.isSES_map hd hp (h := f.loc) (h' := g.loc)

lemma epi_port (hg : Epi f.G) (hb : Epi f.B) (hl : ∀ v, Epi (f.L v)) (x : Port ι) :
    Epi ((port A x).map f) := by
  cases x <;> infer_instance


variable (X) in
abbrev isoPH (i : ℤ) : X.P.homology i ≅ ⨁ fun v => (X.L v).homology i :=
  (homologyFunctor _ _ i).mapBiproduct _

@[reassoc]
lemma isoPH_π (X : Plumb ι A) (i : ℤ) (v : ι) :
    (X.isoPH i).hom ≫ biproduct.π _ v = homologyMap (X.proj v) i :=
  biproduct.lift_π _ _

@[reassoc]
lemma LP_isoPH (X : Plumb ι A) (v : ι) (i : ℤ) :
    X.LP v i ≫ (X.isoPH i).hom = biproduct.ι (fun w => (X.L w).homology i) v := by
  rw [← cancel_mono (X.isoPH i).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  symm
  exact biproduct.ι_desc _ _

@[reassoc]
lemma isoPH_natural (i : ℤ) :
    homologyMap f.P i ≫ (Y.isoPH i).hom =
      (X.isoPH i).hom ≫ biproduct.map (fun v => homologyMap (f.L v) i) := by
  apply biproduct.hom_ext; intro v
  rw [Category.assoc, isoPH_π, ← homologyMap_comp, biproduct.map_π, homologyMap_comp,
    Category.assoc, biproduct.map_π, isoPH_π_assoc]


lemma quasiIsoAt_P (i : ℤ) (hl : ∀ v, QuasiIsoAt (f.L v) i) :
    QuasiIsoAt f.P i := by
  rw [quasiIsoAt_iff_isIso_homologyMap, ← Category.comp_id (homologyMap _ _),
    ← (Y.isoPH i).hom_inv_id, ← Category.assoc, isoPH_natural, Category.assoc]
  let e := biproduct.mapIso (fun v => asIso (homologyMap (f.L v) i))
  exact inferInstanceAs <| IsIso ((X.isoPH i).hom ≫ e.hom ≫ (Y.isoPH i).inv)

lemma quasiIso_port (hg : QuasiIso f.G) (hb : QuasiIso f.B)
    (hl : ∀ v, QuasiIso (f.L v)) (x : Port ι) :
    QuasiIso ((port A x).map f) := by
  have : QuasiIso f.P := ⟨fun i => quasiIsoAt_P f i (fun _ => inferInstance)⟩
  cases x <;> infer_instance


end Plumb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
