module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SingleCover
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-! ## Linear functors

Finite linear systems, via their natural linear forms.
For brevity we don't require the identity/composition axiom,
nor even semilinearity of the forward maps. -/

open CategoryTheory
set_option autoImplicit false

structure LinearFunctor (R : Type) [CommRing R] where
  point (T : Test R) : Type 1
  [add (T) : AddCommGroup (point T)]
  [module' (T : Test R) : Module T (point T)]
  map {S T} (i : S ⟶ T) : point S → point T
  map_zero {S T} (i : S ⟶ T) : map i 0 = 0

namespace LinearFunctor

attribute [local instance] Test.algebra

variable {R : Type} [CommRing R]

attribute [instance] add module'

instance : CoeFun (LinearFunctor R) (fun _ => Test R → Type 1) := ⟨point⟩

variable (F G : LinearFunctor R)
variable {S T : Test R}

/-- Module of natural linear forms. -/
def forms : Submodule R (∀ T : Test R, F T →ₗ[T] T) where
  carrier := {d | ∀ {S T} (i : S ⟶ T) (x : F S), d T (F.map i x) = i.φ (d S x)}
  zero_mem' := fun i _ => (_root_.map_zero i.φ).symm
  add_mem' := by
    intro d e hd he S T i x
    simp [hd i x,he i x]
  smul_mem' := by
    intro r d hd S T i x
    simp [hd i x]
    exact (map_smul i.alg r _).symm

abbrev Forms := ↥F.forms

def eval (T : Test R) : F T →ₗ[T] (F.Forms →ₗ[R] T) where
  toFun x := {
    toFun d := d.val T x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_add' _ _ := LinearMap.ext fun d => map_add (d.val T) _ _
  map_smul' _ _ := LinearMap.ext fun d => map_smul (d.val T) _ _

lemma eval_map (i : S ⟶ T) (x : F S) (d : F.Forms) :
    F.eval T (F.map i x) d = i.φ (F.eval S x d) := d.property i x

lemma eval_smul (t : T) (x : F T) (d : F.Forms) : F.eval T (t • x) d = t * F.eval T x d :=
  map_smul (d.val T) t x

lemma ext_forms {a b : F.Forms} (h : ∀ T x, F.eval T x a = F.eval T x b) : a = b :=
  Subtype.ext (funext fun T => LinearMap.ext (h T))

/-- Presented by a linear system on finitely many variables.
(The module needn't be finitely *presented*.) -/
structure LinearSystem : Prop where
  finite : Module.Finite R F.Forms
  bijective (T : Test R) : Function.Bijective (F.eval T)

structure Hom where
  app (T : Test R) : F T →ₗ[T] G T
  naturality {S T : Test R} (i : S ⟶ T) (x : F S) : app T (F.map i x) = G.map i (app S x)

variable {F G}

def Hom.pull (u : F.Hom G) : G.Forms →ₗ[R] F.Forms where
  toFun d := ⟨fun T => (d.val T).comp (u.app T), fun i x => by
    rw [LinearMap.comp_apply,u.naturality,d.property i]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Hom.eval_pull (u : F.Hom G) (x : F T) (d : G.Forms) :
    F.eval T x (u.pull d) = G.eval T (u.app T x) d := rfl

lemma Hom.pull_eq_zero (u : F.Hom G) (d : G.Forms) :
    u.pull d = 0 ↔ ∀ T x, G.eval T (u.app T x) d = 0 :=
  ⟨fun e T x => by rw [← u.eval_pull,e,_root_.map_zero],
    fun h => F.ext_forms fun T x => by rw [u.eval_pull,h,_root_.map_zero]⟩

def Separated (F : LinearFunctor R) : Prop :=
  ∀ T, Function.Injective (F.eval T)

lemma LinearSystem.separated (h : F.LinearSystem) : F.Separated :=
  fun T => (h.bijective T).injective

lemma Separated.of_embedding (h : G.Separated) (u : F.Hom G)
    (hi : ∀ T, Function.Injective (u.app T)) : F.Separated :=
  fun T _ _ e => hi T (h T <| LinearMap.ext fun d => DFunLike.congr_fun e (u.pull d))

/-! ### Representability by a submodule of forms -/

def restriction (D : Submodule R F.Forms) (T : Test R) (x : F T) : D →ₗ[R] T :=
  (F.eval T x).comp D.subtype

open TrivSqZeroExt in
private lemma all_aux (D : Submodule R F.Forms)
    (h : ∀ T, Function.Bijective (restriction D T))
    (N : Type) [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
    (e : N ≃ₗ[R] D) : D = ⊤ := by
  let U := Test.of (inlHom R N)
  let : Module R U := (Test.algebra U).toModule
  obtain ⟨u,hu⟩ := (h U).surjective {
    toFun d := inr (e.symm d)
    map_add' _ _ := by simp
    map_smul' r d := by rw [map_smul, ← inl_mul_inr]; rfl }
  refine top_unique fun a _ => ?_
  let b := e (TrivSqZeroExt.snd (F.eval U u a))
  suffices a = b.val from this.symm ▸ b.property
  refine F.ext_forms fun T x => ?_
  let f := (restriction D T x).comp e.toLinearMap
  let V := Test.of ((inlHom T T).comp T.ι)
  let j : T ⟶ V := ⟨inlHom T T,rfl⟩
  let i' : TrivSqZeroExt R N →+* TrivSqZeroExt T T := {
    toFun p := ⟨T.ι p.fst,f p.snd⟩
    map_zero' := by ext <;> simp
    map_one' := by ext <;> simp
    map_add' _ _ := by ext <;> simp
    map_mul' _ _ := by
      ext <;> simp [op_smul_eq_smul]
      rw [mul_comm (f _)]; rfl }

  let i : U ⟶ V := ⟨i', RingHom.ext fun r => TrivSqZeroExt.ext rfl (_root_.map_zero f)⟩
  let ε : V := inr (1 : T)
  let : Module V (F V) := F.module' V
  let : Module R V := (Test.algebra V).toModule
  have sm (d : F.Forms) :
      F.eval V (ε • F.map j x) d = inr (F.eval T x d) := by
    rw [eval_smul,eval_map]
    change inr (1:T) * inl (F.eval T x d) = _
    rw [mul_comm,inl_mul_inr,smul_eq_mul,mul_one]
  have eq : ε • F.map j x = F.map i u := by
    apply (h V).injective
    refine LinearMap.ext fun d => ?_
    change F.eval V _ d.val = F.eval V _ d.val
    rw [sm,eval_map,show F.eval U u d.val = inr (e.symm d) from DFunLike.congr_fun hu d]
    apply TrivSqZeroExt.ext
    · exact (_root_.map_zero T.ι).symm
    change restriction D T x d = restriction D T x (e (e.symm d))
    rw [e.apply_symm_apply]
  have w := sm a
  rw [eq,eval_map] at w
  exact congrArg TrivSqZeroExt.snd w.symm

/-- If a finite submodule of forms already works, these are all forms. -/
lemma of_restriction (D : Submodule R F.Forms) [Module.Finite R D]
    (h : ∀ T, Function.Bijective (restriction D T)) : F.LinearSystem := by
  have hall : D = ⊤ := by
    have := Module.Finite.small.{0} R D
    let N := Shrink.{0} D
    let : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
    let := Module.compHom N ((RingHom.id R).fromOpposite (fun _ _ => Commute.all ..))
    have : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
    exact all_aux D h N (Shrink.linearEquiv R D)
  subst D
  refine ⟨Module.Finite.of_surjective (⊤ : Submodule R F.Forms).subtype (fun d => ⟨⟨d,trivial⟩,rfl⟩), ?_⟩
  intro T
  constructor
  · exact fun _ _ e => (h T).injective (by unfold restriction; rw [e])
  · intro f
    obtain ⟨x,hx⟩ := (h T).surjective (f.comp (Submodule.subtype _))
    exact ⟨x,LinearMap.ext fun d => DFunLike.congr_fun hx ⟨d, Submodule.mem_top⟩⟩

/-- Subfunctor defined by linear equations. -/
theorem LinearSystem.cut (hg : G.LinearSystem)
    (u : F.Hom G)
    (hi : ∀ T, Function.Injective (u.app T))
    (h : ∀ T (y : G T),
      (∀ d, u.pull d = 0 → G.eval T y d = 0) → ∃ x, u.app T x = y) :
    F.LinearSystem := by
  have := hg.finite
  apply of_restriction u.pull.range
  intro T
  constructor
  · intro x x' hx
    exact hi T ((hg.bijective T).injective (LinearMap.ext fun d =>
      DFunLike.congr_fun hx (u.pull.rangeRestrict d)))
  · intro f
    obtain ⟨y,e⟩ := (hg.bijective T).surjective (f.comp u.pull.rangeRestrict)
    obtain ⟨x,rfl⟩ := h T y (fun d hd => by
      rw [e,LinearMap.comp_apply,show u.pull.rangeRestrict d = 0 from Subtype.ext hd,_root_.map_zero])
    refine ⟨x,LinearMap.ext ?_⟩
    rintro ⟨_,d,rfl⟩
    exact DFunLike.congr_fun e d

theorem LinearSystem.of_iso (hg : G.LinearSystem) (u : F.Hom G)
    (h : ∀ T, Function.Bijective (u.app T)) : F.LinearSystem :=
  hg.cut u (fun T => (h T).injective) (fun T _ _ => (h T).surjective _)

section Generators

variable {ι : Type*}

/-- Criterion via finitely many families of forms, represented by finite modules `P i`.
Assume the evaluation map to the product of their duals is bijective. -/
theorem of_forms [Finite ι] {P : ι → Type*} [∀ i, AddCommGroup (P i)]
    [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    (v : ∀ i, P i →ₗ[R] F.Forms)
    (h : ∀ T, Function.Bijective (fun x i => (F.eval T x).comp (v i))) :
    F.LinearSystem := by
  let D := ⨆ i, (v i).range
  have : Module.Finite R D := by
    rw [Module.Finite.iff_fg]
    exact Submodule.fg_iSup _ (fun _ => Module.Finite.iff_fg.mp inferInstance)
  let u (i) := (v i).codRestrict D (fun x => (le_iSup (fun i => (v i).range) i) ⟨x,rfl⟩)
  apply of_restriction D
  intro T
  constructor
  · exact fun _ _ e => (h T).injective <| funext fun i =>
      LinearMap.ext fun x => DFunLike.congr_fun e (u i x)
  · intro f
    obtain ⟨x,hx⟩ := (h T).surjective (fun i => f.comp (u i))
    refine ⟨x,LinearMap.ext ?_⟩

    rintro ⟨d,hd⟩
    induction hd using Submodule.iSup_induction' with
    | mem i a ha =>
      obtain ⟨b,rfl⟩ := ha
      exact DFunLike.congr_fun (congrFun hx i) b
    | zero => exact (_root_.map_zero _).trans (_root_.map_zero f).symm
    | add a b ha hb ea eb =>
      change _ = f (⟨a,ha⟩ + ⟨b,hb⟩)
      rw [map_add,← ea,← eb,← map_add]; rfl

lemma of_coordinates [Finite ι] (v : ι → F.Forms)
    (h : ∀ T, Function.Bijective (fun x i => F.eval T x (v i))) :
    F.LinearSystem := by
  let w i := LinearMap.toSpanSingleton R F.Forms (v i)
  have hw i : w i 1 = v i := one_smul ..
  apply of_forms w
  intro T
  constructor
  · intro x y e
    refine (h T).injective (funext fun i => ?_)
    rw [← hw]
    exact DFunLike.congr_fun (congrFun e i) 1
  · intro f
    obtain ⟨x,e⟩ := (h T).surjective (fun i => f i 1)
    refine ⟨x,funext fun i => LinearMap.ext_ring ?_⟩
    rw [LinearMap.comp_apply,hw]
    exact congrFun e i

end Generators

section Pi

variable {ι : Type} (G : ι → LinearFunctor R)

@[instance_reducible] def pi : LinearFunctor R where
  point T := ∀ i, G i T
  map j x i := (G i).map j (x i)
  map_zero j := funext fun i => (G i).map_zero j

def proj (i : ι) : (pi G).Hom (G i) :=
  ⟨fun _ => LinearMap.proj i, fun _ _ => rfl⟩

lemma linearSystem_pi [Finite ι] (h : ∀ i, (G i).LinearSystem) :
    (pi G).LinearSystem := by
  have h' (i) := (h i).finite
  apply of_forms (P := fun i => (G i).Forms) (fun i => (proj G i).pull)
  intro T
  change Function.Bijective (fun (x : ∀ i, G i T) i => (G i).eval T (x i))
  constructor
  · exact fun _ _ e => funext fun i => ((h i).bijective T).injective (congrFun e i)
  · intro f
    choose x hx using fun i => ((h i).bijective T).surjective (f i)
    exact ⟨x,funext hx⟩

variable {G}

def intoPi (u : ∀ i, F.Hom (G i)) : F.Hom (pi G) :=
  ⟨fun T => LinearMap.pi (fun i => (u i).app T),
    fun j x => funext fun i => (u i).naturality j x⟩

end Pi

variable {H : LinearFunctor R}

def Hom.then (u : F.Hom G) (v : G.Hom H) : F.Hom H where
  app T := (v.app T).comp (u.app T)
  naturality i x := by simp [naturality]

lemma test_equalizer (u : F.Hom G) {y : G T}
    (hy : ∀ d, u.pull d = 0 → G.eval T y d = 0)
    (hH : H.Separated) (i j : G.Hom H)
    (e : ∀ S x, i.app S (u.app S x) = j.app S (u.app S x)) :
    i.app T y = j.app T y := by
  refine hH T (LinearMap.ext fun d => ?_)
  rw [← i.eval_pull,← j.eval_pull, ← sub_eq_zero, ← map_sub]
  exact hy _ ((u.pull_eq_zero _).mpr fun S x => by
    rw [map_sub,i.eval_pull,j.eval_pull,e,sub_self])

end LinearFunctor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
