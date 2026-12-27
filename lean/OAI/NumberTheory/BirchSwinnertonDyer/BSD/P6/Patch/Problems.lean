module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.TestsBasic

/-!
# Primal and dual problems

They rise: finite coefficients determine their solutions on all modules,
via a finitely generated stage.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Topology Filter Common

abbrev Marks (B : Finset Tape) (ι : Type) := (G × ι) ⊕ (B × ι)

section
variable {ι M : Type} {B : Finset Tape}

def path (x : Marks B ι → M) (g : G) (i : ι) := x (.inl (g,i))

def token (x : Marks B ι → M) (q : B) (i : ι) := x (.inr (q,i))

def marks (z : G → ι → M) (v : B → ι → M) : Marks B ι → M :=
  Sum.elim (Function.uncurry z) (Function.uncurry v)

theorem marks_ext {x y : Marks B ι → M} (h : path x = path y) (hv : token x = token y) :
    x = y := by
  apply funext
  rintro (⟨g,i⟩|⟨q,i⟩)
  · exact congrFun (congrFun h g) i
  · exact congrFun (congrFun hv q) i

@[simp] theorem path_marks (z : G → ι → M) (v : B → ι → M) :
    path (marks z v) = z := rfl

@[simp] theorem token_marks (z : G → ι → M) (v : B → ι → M) :
    token (marks z v) = v := rfl

@[simp] theorem marks_path_token (x : Marks B ι → M) :
    marks (path x) (token x) = x :=
  marks_ext rfl rfl

def pathsEquiv : (Marks B ι → M) ≃ (G → ι → M) × (B → ι → M) where
  toFun x := (path x, token x)
  invFun y := marks y.1 y.2
  left_inv x := marks_path_token x
  right_inv _ := rfl

theorem comp_marks {N : Type} (f : M → N) (z : G → ι → M) (v : B → ι → M) :
    f ∘ marks z v = marks (fun g => f ∘ z g) (fun q => f ∘ v q) :=
  marks_ext rfl rfl

end

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

variable {p : Primes} {S S' : Finset Tape} {q : Tape}
variable {ρ : RepMat G ι R} {z y : G → ι → M} {v w : ι → M}

variable {B : Finset Tape}

def flatP (S : Finset Tape) (ρ : RepMat G ι R) : Problem R (G × ι) :=
  ⟨fun x => Primal S ρ (Function.curry x)⟩

def markP (S : Finset Tape) (ρ : RepMat G ι R) (B : Finset Tape) : Problem R (Marks B ι) :=
  ⟨fun x => Primal S ρ (path x) ∧ ∀ q : B, Spur ρ (path x) q (token x q)⟩

def markQ (p : Primes) (S : Finset Tape) (ρ : RepMat G ι R) (B : Finset Tape) :
    Problem R (Marks B ι) :=
  ⟨fun x => North p S ρ (path x) ∧ ∀ q : B, Spur ρ (path x) q (token x q)⟩

section BaseChange

variable {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
  {φ : R →+* A}

theorem flatP_compHom (hs : Function.Surjective φ) (x : G × ι → N) :
    letI := Module.compHom N φ
    (flatP S ρ).Good x ↔ (flatP S (pushM φ ρ)).Good x :=
  primal_compHom hs _

theorem markP_compHom (hs : Function.Surjective φ) (x : Marks B ι → N) :
    letI := Module.compHom N φ
    (markP S ρ B).Good x ↔ (markP S (pushM φ ρ) B).Good x :=
  and_congr (primal_compHom hs _) Iff.rfl

theorem markQ_compHom (hs : Function.Surjective φ) (x : Marks B ι → N) :
    letI := Module.compHom N φ
    (markQ p S ρ B).Good x ↔ (markQ p S (pushM φ ρ) B).Good x :=
  and_congr (north_compHom hs _) Iff.rfl

namespace Screen.Realizes

theorem flatP_map {D : Screen R (G × ι)}
    (h : D.Realizes (flatP S ρ)) (hs : Function.Surjective φ) :
    (D.map φ).Realizes (flatP S (pushM φ ρ)) := by
  intro V _ _ x
  let := Module.compHom V φ
  rw [← D.accepts_compHom, h, flatP_compHom hs]

theorem markP_map {D : Screen R (Marks B ι)}
    (h : D.Realizes (markP S ρ B)) (hs : Function.Surjective φ) :
    (D.map φ).Realizes (markP S (pushM φ ρ) B) := by
  intro V _ _ x
  let := Module.compHom V φ
  rw [← D.accepts_compHom, h, markP_compHom hs]

theorem markQ_map {D : Screen R (Marks B ι)}
    (h : D.Realizes (markQ p S ρ B)) (hs : Function.Surjective φ) :
    (D.map φ).Realizes (markQ p S (pushM φ ρ) B) := by
  intro V _ _ x
  let := Module.compHom V φ
  rw [← D.accepts_compHom, h, markQ_compHom hs]

end Screen.Realizes

end BaseChange

variable [TopologicalSpace R] [Tight R]

section
variable [Module.Finite R M]

/-- For finitely generated targets, test by any map to finite coefficients. -/
theorem Trail.of_tests
    (h : ∀ {N : Type} [AddCommGroup N] [Module R N] [Finite N] (f : M →ₗ[R] N),
      Trail ρ (fun g => f ∘ z g)) :
    Trail ρ z where
  law g k := by
    refine funext fun i => Tight.ext_finite R M fun f => ?_
    have e := (h f).law g k
    rw [← map_act] at e
    exact (congrFun e i).trans (map_add f _ _).symm
  thin i := ThinTest.thin fun _ _ _ _ f => ((h f).thin i).smallThin

theorem Peace.of_tests
    (h : ∀ {N : Type} [AddCommGroup N] [Module R N] [Finite N] (f : M →ₗ[R] N),
      Peace S ρ (fun g => f ∘ z g)) :
    Peace S ρ z :=
  ⟨.of_tests (fun f => (h f).toTrail),
    fun q hq g hg => funext fun i =>
      Tight.separate R M fun f => congrFun ((h f).quiet q hq g hg) i⟩

theorem Spur.of_tests
    (h : ∀ {N : Type} [AddCommGroup N] [Module R N] [Finite N] (f : M →ₗ[R] N),
      Spur ρ (fun g => f ∘ z g) q (f ∘ v)) :
    Spur ρ z q v := by
  intro g hg
  refine funext fun i => Tight.ext_finite R M fun f => ?_
  exact congrFun ((h f g hg).trans (map_post f ..).symm) i

theorem Primal.of_tests
    (h : ∀ {N : Type} [AddCommGroup N] [Module R N] [Finite N] (f : M →ₗ[R] N),
      Primal S ρ (fun g => f ∘ z g)) :
    Primal S ρ z :=
  ⟨.of_tests (fun f => (h f).toPeace),
    funext fun i => Tight.separate R M fun f => congrFun (h f).arch i⟩

theorem North.of_tests
    (h : ∀ {N : Type} [AddCommGroup N] [Module R N] [Finite N] (f : M →ₗ[R] N),
      North p S ρ (fun g => f ∘ z g)) :
    North p S ρ z :=
  ⟨.of_tests (fun f => (h f).toPeace),
    spur_zero_iff.mpr fun g hg => funext fun i =>
      Tight.separate R M fun f => congrFun ((h f).north g hg) i⟩

end

theorem rises_flatP : (flatP S ρ).Rises := by
  intro M _ _ x
  constructor
  · intro hx
    obtain ⟨D,hD,_,z,hz,e⟩ := Primal.stage hx Set.finite_empty
    exact ⟨D,hD,Function.uncurry z, congrArg Function.uncurry e, fun f => hz.map f⟩
  · rintro ⟨D,hD,y,rfl,hy⟩
    have := Module.Finite.iff_fg.mpr hD
    exact (Primal.of_tests (z := Function.curry y) (fun f => hy f)).map _

omit [TopologicalSpace R] [Tight R] in
private theorem tokens_lift {x : Marks B ι → M}
    (h : ∀ q : B, Spur ρ (path x) q (token x q))
    {D : Submodule R M} (hD : Set.range (x ∘ Sum.inr) ⊆ D)
    {z : G → ι → D} (e : (fun g => D.subtype ∘ z g) = path x) :
    ∃ v : B → ι → D, D.subtype ∘ marks z v = x ∧ ∀ q : B, Spur ρ z q (v q) := by
  refine ⟨fun q i => ⟨_, hD ⟨(q,i),rfl⟩⟩, marks_ext e rfl,
    fun q => .of_map D.subtype_injective ?_⟩
  rw [e]
  exact h q

theorem rises_markP : (markP S ρ B).Rises := by
  intro M _ _ x
  constructor
  · intro hx
    obtain ⟨D,hD,hv,z,hz,e⟩ := hx.1.stage (Set.finite_range (x ∘ Sum.inr))
    obtain ⟨v,e',h⟩ := tokens_lift hx.2 hv e
    exact ⟨D,hD,_,e',fun f => ⟨hz.map f,fun q => (h q).map f⟩⟩
  · rintro ⟨D,hD,y,rfl,hy⟩
    have := Module.Finite.iff_fg.mpr hD
    have h : (markP S ρ B).Good y :=
      ⟨.of_tests (fun f => (hy f).1), fun q => .of_tests (fun f => (hy f).2 q)⟩
    exact ⟨h.1.map _, fun q => (h.2 q).map _⟩

theorem rises_markQ : (markQ p S ρ B).Rises := by
  intro M _ _ x
  constructor
  · intro hx
    obtain ⟨D,hD,hv,z,hz,e⟩ := hx.1.stage (Set.finite_range (x ∘ Sum.inr))
    obtain ⟨v,e',h⟩ := tokens_lift hx.2 hv e
    exact ⟨D,hD,_,e',fun f => ⟨hz.map f,fun q => (h q).map f⟩⟩
  · rintro ⟨D,hD,y,rfl,hy⟩
    have := Module.Finite.iff_fg.mpr hD
    have h : (markQ p S ρ B).Good y :=
      ⟨.of_tests (fun f => (hy f).1), fun q => .of_tests (fun f => (hy f).2 q)⟩
    exact ⟨h.1.map _, fun q => (h.2 q).map _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
