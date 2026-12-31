module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lens.LensRoof

/-!
The structure ring object of an ambient category with affine tests.
Defined on all objects by test sections, represented by the affine
line. On tight objects small since seen on a finite probe cover,
giving affinization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function Opposite Limits
variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {D : Display k}

namespace Scene

variable (S : Scene D C) [IsSite D]
variable {X Y Z : D.Test} {A B : C} {P Q U V : Aff k}

/-- Algebra of functions on an arbitrary object, given by values on
all test points. This will specify the structure ring on all objects. -/
def Func (A : C) :
    Subalgebra k (∀ X, (S.obj X ⟶ A) → X.base.unop) where
  carrier := {z | ∀ {X Y} (u : S.obj X ⟶ S.obj Y) g,
    z X (u ≫ g) = coeff (S.read u) (z Y g)}
  algebraMap_mem' c _ _ u _ := (AlgHom.commutes (coeff (S.read u)) c).symm
  add_mem' := by
    intro a b ha hb X Y u g
    simp [ha u g,hb u g]
  mul_mem' := by
    intro a b ha hb X Y u g
    simp [ha u g,hb u g]

def atPt (f : S.obj X ⟶ A) : S.Func A →ₐ[k] X.base.unop where
  toFun a := a.val X f
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

lemma at_ext {a b : S.Func A} (h : ∀ {X} (f : S.obj X ⟶ A), S.atPt f a = S.atPt f b) :
    a = b :=
  Subtype.ext (funext fun _ => funext fun f => h f)

lemma at_comp (u : S.obj X ⟶ S.obj Y) (g : S.obj Y ⟶ A) (a : S.Func A) :
    S.atPt (u ≫ g) a = coeff (S.read u) (S.atPt g a) :=
  a.property u g

def comap (f : A ⟶ B) : S.Func B →ₐ[k] S.Func A where
  toFun a := ⟨fun _ g => S.atPt (g ≫ f) a,
    fun u g => by dsimp only; rw [Category.assoc,S.at_comp u]⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

lemma at_comap (g : S.obj X ⟶ A) (f : A ⟶ B) (b : S.Func B) :
    S.atPt g (S.comap f b) = S.atPt (g ≫ f) b := rfl

lemma comap_id (a : S.Func A) : S.comap (𝟙 _) a = a := by
  apply S.at_ext; intros; rw [at_comap,Category.comp_id]

lemma comap_comp {T : C} (f : A ⟶ B) (g : B ⟶ T) (a : S.Func T) :
    S.comap (f ≫ g) a = S.comap f (S.comap g a) := by
  apply S.at_ext; intros; rw [at_comap,at_comap,at_comap,Category.assoc]

def liftFunc (X : D.Test) : X.base.unop →ₐ[k] S.Func (S.obj X) where
  toFun x := ⟨fun _ g => coeff (S.read g) x, fun u g => by dsimp only; rw [S.read_comp]; rfl⟩
  map_zero' := S.at_ext (fun _ => map_zero (coeff _))
  map_one' := S.at_ext (fun _ => map_one (coeff _))
  map_add' _ _ := S.at_ext (fun _ => map_add (coeff _) _ _)
  map_mul' _ _ := S.at_ext (fun _ => map_mul (coeff _) _ _)
  commutes' _ := S.at_ext (fun _ => AlgHom.commutes (coeff _) _)

lemma at_lift (g : S.obj Y ⟶ S.obj X) (x : X.base.unop) :
    S.atPt g (S.liftFunc X x) = coeff (S.read g) x := rfl

lemma val_lift (x : X.base.unop) : S.atPt (𝟙 _) (S.liftFunc X x) = x := by
  rw [at_lift,read_id]; rfl

lemma lift_val (a : S.Func (S.obj X)) : S.liftFunc X (S.atPt (𝟙 _) a) = a := by
  apply S.at_ext
  intros
  rw [at_lift,← at_comp,Category.comp_id]

lemma lift_bij (X) : Bijective (S.liftFunc X) :=
  bijective_iff_has_inverse.mpr ⟨_, S.val_lift,S.lift_val⟩

lemma comap_lift (a : S.obj Y ⟶ S.obj X) (x : X.base.unop) :
    S.comap a (S.liftFunc X x) = S.liftFunc Y (coeff (S.read a) x) := by
  apply S.at_ext
  intros
  rw [at_comap,at_lift,at_lift,S.read_comp]
  rfl

/-- Maps to affine objects give algebras of functions. -/
def sendFunc (g : A ⟶ S.aff.obj Q) : Q.unop →ₐ[k] S.Func A :=
  (S.comap g).comp (S.liftFunc (S.low Q))

lemma at_send (g : A ⟶ S.aff.obj Q) (f : S.obj X ⟶ A) (x : Q.unop) :
    S.atPt f (S.sendFunc g x) = coeff (S.read (Y := S.low Q) (f ≫ g)) x := rfl

lemma send_pre (f : A ⟶ B) (g : B ⟶ S.aff.obj Q) :
    S.sendFunc (f ≫ g) = (S.comap f).comp (S.sendFunc g) :=
  AlgHom.ext fun x => S.comap_comp f g (S.liftFunc (S.low Q) x)

lemma read_emit (p : X.base ⟶ Q) : S.read (Y := S.low Q) (S.emit p) = p :=
  (S.read_map (S.send p)).trans (S.base_send p)

lemma emit_read (f : S.obj X ⟶ S.aff.obj Q) : S.emit (S.read (Y := S.low Q) f) = f := by
  obtain ⟨p,rfl⟩ := S.bij.2 f
  rw [read_emit]

lemma send_post (g : A ⟶ S.aff.obj Q) (q : Q ⟶ P) :
    S.sendFunc (g ≫ S.aff.map q) = (S.sendFunc g).comp (coeff q) := by
  ext x : 1
  apply S.at_ext
  intro X f
  erw [at_send,AlgHom.comp_apply,at_send,← Category.assoc,
    S.aff_map,S.read_comp (Y := S.low Q),S.read_emit]
  rfl

lemma send_id (Q) : S.sendFunc (𝟙 (S.aff.obj Q)) = S.liftFunc (S.low Q) :=
  AlgHom.ext fun _ => S.comap_id _

lemma send_bij : Bijective (S.sendFunc (A := A) (Q := Q)) := by
  constructor
  · intro f g h
    apply S.ext
    intro X u
    rw [← S.emit_read (u ≫ f),← S.emit_read (u ≫ g)]
    congr 1
    apply Quiver.Hom.unop_inj; ext x
    exact congrArg (fun a : Q.unop →ₐ[k] S.Func A => S.atPt u (a x)) h
  · intro v
    let d : ∀ {X}, (S.obj X ⟶ A) → (X.base ⟶ Q) :=
      fun f => (CommAlgCat.ofHom ((S.atPt f).comp v)).op
    have nat : ∀ {X Y : D.Test} (p : X ⟶ Y) f,
        S.emit (d (S.map p ≫ f)) = S.map p ≫ S.emit (d f) := by
      intro X Y p f
      rw [pre]
      congr 1
      apply Quiver.Hom.unop_inj; ext x
      change S.atPt _ (v x) = _
      rw [at_comp,S.read_map]
      rfl
    obtain ⟨g,hg⟩ := S.desc (fun f => S.emit (d f)) nat
    refine ⟨g,AlgHom.ext fun x => S.at_ext fun f => ?_⟩
    erw [at_send,hg,S.read_emit]
    rfl

lemma orth (f : A ⟶ B) (h : Bijective (S.comap f)) (Q) : Orth f (S.aff.obj Q) := by
  apply (Bijective.of_comp_iff' S.send_bij _).mp
  change Bijective (fun g => S.sendFunc (f ≫ g))
  simp only [send_pre]
  let e := AlgEquiv.ofBijective _ h
  exact ((AlgEquiv.refl : Q.unop ≃ₐ[k] Q.unop).arrowCongr e).bijective.comp S.send_bij

open Polynomial

abbrev line (k : Type) [Field k] := op (CommAlgCat.of k k[X])

def represent (g : A ⟶ S.aff.obj (line k)) : S.Func A :=
  S.sendFunc g Polynomial.X

lemma represent_bij : Bijective (S.represent (A := A)) := by
  have h : Bijective (fun f : k[X] →ₐ[k] S.Func A => f Polynomial.X) :=
    ⟨fun _ _ => Polynomial.algHom_ext, fun a => ⟨aeval a,aeval_X a⟩⟩
  exact h.comp S.send_bij

lemma represent_pre (f : A ⟶ B) (g : B ⟶ S.aff.obj (line k)) :
    S.represent (f ≫ g) = S.comap f (S.represent g) := by
  unfold represent; rw [send_pre]; rfl

lemma comap_test (u : S.obj X ⟶ A) (a : S.Func A) :
    S.comap u a = S.liftFunc X (S.atPt u a) := by
  apply S.at_ext
  intro Y v
  rw [at_comap,at_lift,at_comp]

lemma finite_detect (h : Tight A) :
    ∃ n : ℕ, ∃ Y : Fin n → D.Test, ∃ p : ∀ i, S.obj (Y i) ⟶ A,
      ∀ {a b : S.Func A}, (∀ i, S.atPt (p i) a = S.atPt (p i) b) → a = b := by
  obtain ⟨s,hs⟩ := h (S.probes A)
  let e := Fintype.equivFin s
  refine ⟨_,fun i => (e.symm i).val.1,fun i => (e.symm i).val.2, ?_⟩

  intro a b hab
  obtain ⟨f,rfl⟩ := S.represent_bij.2 a
  obtain ⟨g,rfl⟩ := S.represent_bij.2 b
  refine congrArg _ (hs (fun i hi => ?_))
  have w' : ∀ j : s, S.atPt j.val.2 (S.represent f) = S.atPt j.val.2 (S.represent g) := by
    intro j; obtain ⟨t,rfl⟩ := e.symm.surjective j; exact hab t
  have w : S.atPt i.2 (S.represent f) = S.atPt i.2 (S.represent g) := w' ⟨i,hi⟩
  apply S.represent_bij.1
  change S.represent (i.2 ≫ f) = S.represent (i.2 ≫ g)
  rw [represent_pre, represent_pre, comap_test, comap_test, w]

lemma affinize (h : Tight A) : ∃ Q, ∃ g : A ⟶ S.aff.obj Q, Bijective (S.comap g) := by
  obtain ⟨n,Y,p,hp⟩ := S.finite_detect h
  let d : S.Func A →ₐ[k] (∀ i, (Y i).base.unop) := AlgHom.pi (fun i => S.atPt (p i))
  let Q := op (CommAlgCat.of k d.range)
  let e : S.Func A ≃ₐ[k] Q.unop :=
    AlgEquiv.ofInjective d (fun _ _ h => hp fun i => congrFun h i)
  obtain ⟨g,hg⟩ := S.send_bij (Q := Q) |>.2 e.symm.toAlgHom
  refine ⟨Q,g,(Bijective.of_comp_iff _ (S.lift_bij (S.low Q))).mp ?_⟩
  change Bijective (S.sendFunc g)
  rw [hg]
  exact e.symm.bijective

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
