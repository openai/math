module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GInv
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesUniversal


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2
open SharedCat

variable {P : Type*} [Category* P] [Preadditive P]

namespace TestAb

def corep (X : P) : TestAb P :=
  let F : P ⥤ AddCommGrpCat := {
    obj Y := .of (X ⟶ Y)
    map f := AddCommGrpCat.ofHom (Preadditive.rightComp X f)
    map_id _ := by ext g; exact Category.comp_id g
    map_comp _ _ := by ext g; exact (Category.assoc g _ _).symm }
  have h : F.Additive :=
    ⟨by intros; ext g; exact Preadditive.comp_add _ _ _ g _ _⟩
  ⟨F,h⟩

variable {X Y : P} {F G : TestAb P}

lemma corep_obj (X Y : P) : (corep X).obj.obj Y = .of (X ⟶ Y) := rfl

@[simp]
lemma corep_map {Z : P} (f : Y ⟶ Z) (g : X ⟶ Y) :
    (corep X).obj.map f g = g ≫ f := rfl

def send (x : F.obj.obj X) : corep X ⟶ F :=
  ⟨{ app Y := AddCommGrpCat.ofHom {
       toFun f := F.obj.map f x
       map_zero' := by simp
       map_add' := by simp }
     naturality _ _ g := by
       ext f
       exact ConcreteCategory.congr_hom (F.obj.map_comp f g) x }⟩

@[simp]
lemma send_app (x : F.obj.obj X) (f : X ⟶ Y) :
    (send (F := F) x).hom.app Y f = F.obj.map f x := rfl

lemma corep_ext {f g : corep X ⟶ F}
    (h : f.hom.app X (𝟙 X) = g.hom.app X (𝟙 X)) : f = g := by
  ext Y : 3
  apply AddCommGrpCat.ext
  intro y
  have p (s : corep X ⟶ F) : s.hom.app Y y = F.obj.map y (s.hom.app X (𝟙 X)) := by
    simpa only [ConcreteCategory.comp_apply, corep_map, Category.id_comp] using ConcreteCategory.congr_hom (s.hom.naturality y) (𝟙 X)
  rw [p, p, h]

@[simp]
lemma send_comp (x : F.obj.obj X) (f : F ⟶ G) :
    send x ≫ f = send (f.hom.app X x) := by
  apply corep_ext
  simp

@[simp]
lemma send_zero : send (F := F) (0 : F.obj.obj X) = 0 := by
  apply corep_ext
  simp

lemma send_add (x y : F.obj.obj X) :
    send (F := F) (x+y) = send x + send y := by
  apply corep_ext
  change F.obj.map (𝟙 X) (x+y) = F.obj.map (𝟙 X) x + F.obj.map (𝟙 X) y
  simp

@[simp]
lemma send_id : send (F := corep X) (X := X) (𝟙 X) = 𝟙 _ := by
  apply corep_ext
  simp
end TestAb

namespace Obj
open TestAb

variable {X Y : P} {F G : TestAb P} {K L : Obj P}

def give (x : K.obj.obj (corep X)) : (reps P).obj X ⟶ K :=
  ⟨{ app F := show F.obj.obj X ⟶ _ from AddCommGrpCat.ofHom {
        toFun y := K.obj.map (send (F := F) (X := X) y) x
        map_zero' := by simp
        map_add' := by simp [send_add] }
     naturality F G f := by
       ext y
       change K.obj.map (send (f.hom.app X y)) x = K.obj.map f (K.obj.map (send y) x)
       rw [← send_comp, Functor.map_comp]
       rfl }⟩

def take (f : (reps P).obj X ⟶ K) : K.obj.obj (corep X) :=
  f.hom.app _ (𝟙 X)

@[simp] lemma take_give (x : K.obj.obj (corep X)) :
    take (give x) = x := by
  change K.obj.map (send (X := X) (F := corep X) (𝟙 X)) x = x
  simp

@[simp] lemma give_take (f : (reps P).obj X ⟶ K) :
    give (take f) = f := by
  ext F : 3
  apply AddCommGrpCat.ext
  intro y
  change K.obj.map (send (F := F) (X := X) y) (f.hom.app _ (𝟙 X)) = f.hom.app _ y
  rw [← ConcreteCategory.comp_apply, ← f.hom.naturality, ConcreteCategory.comp_apply]
  apply congrArg (f.hom.app F)
  change F.obj.map (𝟙 X) y = _
  rw [F.obj.map_id]
  rfl

lemma reps_ext {f g : (reps P).obj X ⟶ K} (h : take f = take g) : f = g :=
  by rw [← give_take f, h, give_take]

lemma take_comp (f : (reps P).obj X ⟶ K) (g : K ⟶ L) :
    take (f ≫ g) = g.hom.app _ (take f) := rfl

@[simp] lemma take_map (f : X ⟶ Y) : take ((reps P).map f) = f :=
  Category.id_comp f

instance : (reps P).Faithful where
  map_injective {X Y f g} h := by
    have h' := congrArg take h
    rwa [take_map, take_map] at h'

instance : (reps P).Full where
  map_surjective f := ⟨take f, reps_ext (take_map _)⟩

instance reps_projective (X : P) : Projective ((reps P).obj X) where
  factors f e _ := by
    obtain ⟨x,hx⟩ := (AddCommGrpCat.epi_iff_surjective ((eval (corep X)).map e)).mp
      inferInstance (take f)
    exact ⟨give x, reps_ext (by rw [take_comp, take_give]; exact hx)⟩

lemma projective (h : (reps P).essImage K) : Projective K := by
  obtain ⟨X,⟨e⟩⟩ := h
  exact .of_iso e inferInstance

lemma splitEpi (h : (reps P).essImage K) (f : L ⟶ K) [Epi f] : IsSplitEpi f := by
  have := projective h
  obtain ⟨g,hg⟩ := Projective.factors (𝟙 K) f
  exact .mk' ⟨g,hg⟩

end Obj


variable {X Y Z : P}

lemma mono_reps_iff (f : X ⟶ Y) : Mono ((reps P).map f) ↔ IsSplitMono f := by
  constructor
  · intro h
    exact (isSplitMono_iff_test f).mpr fun F _ =>
      inferInstanceAs (Mono ((Obj.eval (AdditiveFunctor.of F)).map ((reps P).map f)))
  · intro h; infer_instance

lemma epi_reps_iff (f : X ⟶ Y) : Epi ((reps P).map f) ↔ IsSplitEpi f := by
  constructor
  · intro h
    exact (isSplitEpi_iff_test f).mpr fun F _ =>
      inferInstanceAs (Epi ((Obj.eval (AdditiveFunctor.of F)).map ((reps P).map f)))
  · intro h; infer_instance

lemma absExact_of_reps {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ExactPair ((reps P).map f) ((reps P).map g)) :
    AbsExact f g := by
  have z : f ≫ g = 0 := (reps P).map_injective (by simp [h.zero])
  exact (absExact_iff_test (ShortComplex.mk f g z)).mpr fun F _ =>
    (h.map (Obj.eval (AdditiveFunctor.of F))).exact

open SharedCat.Probe

namespace Obj

variable {K L M : Obj P}

private noncomputable def tester' (f : X ⟶ Y) : TestAb P :=
  AdditiveFunctor.of (tester f)

private noncomputable def projection (f : X ⟶ Y) : TestAb.corep X ⟶ tester' f :=
  TestAb.send (π f (𝟙 X))

private lemma projection_app (f : X ⟶ Y) (z : X ⟶ Z) :
    (projection f).hom.app _ z = π f z := by
  change (tester f).map z (π f (𝟙 X)) = _
  rw [map_π, Category.id_comp]

private instance (f : X ⟶ Y) : Epi (projection f) := by
  let U := AdditiveFunctor.forget P AddCommGrpCat
  have : Epi (U.map (projection f)) := by
    rw [NatTrans.epi_iff_epi_app]
    intro Z
    rw [AddCommGrpCat.epi_iff_surjective]
    intro z
    obtain ⟨a,rfl⟩ := surjective f z
    exact ⟨a,projection_app f a⟩
  exact U.epi_of_epi_map this

lemma hasGInv {f : X ⟶ Y} {i : K ⟶ (reps P).obj X}
    [K.obj.PreservesEpimorphisms] (h : ExactPair i ((reps P).map f)) :
    HasGInv f := by
  -- Test on the universal element of the kernel of f
  have he := h.map (eval (tester' f))
  obtain ⟨k,hk⟩ := (ShortComplex.ab_exact_iff he.sc).mp he.exact _ (map_id_z f)
  -- Lift it to the corepresentable test
  obtain ⟨l,hl⟩ := (AddCommGrpCat.epi_iff_surjective
    (K.obj.map (projection f))).mp inferInstance k
  let a : X ⟶ X := i.hom.app _ l
  have hp : π f a = π f (𝟙 X) := calc
    _ = (projection f).hom.app _ a := (projection_app f a).symm
    _ = i.hom.app _ (K.obj.map (projection f) l) :=
      ConcreteCategory.congr_hom (i.hom.naturality (projection f)).symm l
    _ = _ := by rw [hl]; exact hk
  have hz : a ≫ f = 0 :=
    ConcreteCategory.congr_hom ((h.map (eval (TestAb.corep X))).zero) l
  obtain ⟨b,hb⟩ := (zero_iff f (𝟙 X - a)).mp (by rw [map_sub,hp,sub_self])
  exact ⟨b,by rw [← Category.assoc,hb,Preadditive.sub_comp,hz,sub_zero,Category.id_comp]⟩

/-- A kernel between representatives, if exact in the test, is represented. -/
lemma repr_kernel [IsIdempotentComplete P]
    (l : (reps P).essImage L) (m : (reps P).essImage M)
    [K.obj.PreservesEpimorphisms]
    {i : K ⟶ L} [Mono i] {f : L ⟶ M} (h : ExactPair i f) :
    (reps P).essImage K := by
  obtain ⟨X,⟨a⟩⟩ := l
  obtain ⟨Y,⟨b⟩⟩ := m
  let g := (reps P).preimage (a.hom ≫ f ≫ b.inv)
  have h' : ExactPair (i ≫ a.inv) ((reps P).map g) :=
    h.of_iso (Iso.refl _) a.symm b.symm (by simp) (by simp [g])
  have hg := hasGInv h'
  have := hg.hasKernel
  exact ⟨kernel g, ⟨(hg.kernel.map (reps P)).isLimit.conePointUniqueUpToIso h'.isKernel⟩⟩

lemma splitMono (h : (reps P).essImage K) (k : (reps P).essImage L)
    (f : K ⟶ L) [Mono f] : IsSplitMono f := by
  obtain ⟨X,⟨a⟩⟩ := h
  obtain ⟨Y,⟨b⟩⟩ := k
  let g := (reps P).preimage (a.hom ≫ f ≫ b.inv)
  have : IsSplitMono g := by
    rw [← mono_reps_iff, (reps P).map_preimage]
    infer_instance
  have e : f = a.inv ≫ (reps P).map g ≫ b.hom := by simp [g]
  rw [e]
  infer_instance

instance [IsIdempotentComplete P] : (reps P).essImage.IsStableUnderRetracts where
  of_retract {K L} t h := by
    -- as in essImage_of_retract_obj in OAI.NumberTheory.BirchSwinnertonDyer.Constants
    obtain ⟨A,⟨a⟩⟩ := h
    let F := reps P
    let r : Retract K (F.obj A) := t.trans ⟨a.inv,a.hom,a.inv_hom_id⟩
    obtain ⟨p,hp⟩ := F.map_surjective (r.r ≫ r.i)
    obtain ⟨B,i,e,m₀,n₀⟩ := IsIdempotentComplete.idempotents_split A p
      (F.map_injective (by simp [hp]))
    have m : F.map i ≫ F.map e = 𝟙 _ := by rw [← F.map_comp,m₀,F.map_id]
    have n : F.map e ≫ F.map i = r.r ≫ r.i := by rw [← F.map_comp,n₀,hp]
    change F.essImage K
    refine ⟨B,⟨⟨F.map i ≫ r.r,r.i ≫ F.map e,?_,?_⟩⟩⟩
    · rw [Category.assoc, ← Category.assoc r.r, ← n, Category.assoc,m,Category.comp_id,m]
    · rw [Category.assoc, ← Category.assoc (F.map e), n]
      simp

end Obj
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
