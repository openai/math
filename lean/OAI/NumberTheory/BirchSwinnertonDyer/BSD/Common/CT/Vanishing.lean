module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT.Shadow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pics
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Vanishing by translation

On a group over a field, if a line bundle is multiplicative but has
no sections except zero, then its Čech cohomology for a probe vanishes.
Matrix coefficients of translation would produce sections.
The result works also fiberwise, by a criterion involving flatness.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT

open CategoryTheory

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  {X Y Z : Sch R} {f : R →+* S} {g : R →+* T} {h : R →+* U}

open scoped TensorProduct

variable {L M N : LineBundle X}

namespace Arr

/-- Tensoring with a fixed section on the right. -/
@[instance_reducible]
def mul (L : LineBundle X) (s : M.Section) : Arr L (L*M) where
  app x := (TensorProduct.mk _ _ _).flip (s.app x)
  naturality := by
    intro S T _ _ f g x y i w e a
    change ((L.map i w e).tensor (M.map i w e)) (LineMod.tmul a (s.app x)) = _
    rw [LineMod.Trans.tensor_tmul, s.naturality]
    rfl

theorem mul_bijective (L : LineBundle X) (s : M.Section) (x : X.pt f)
    (h : ∃ b : (M.fiber x).Frame, s.app x = b.val) :
    Function.Bijective ((mul L s).app x) := by
  obtain ⟨b,h⟩ := h
  apply Module.Invertible.bijective_of_surjective
  intro z
  induction z using LineMod.tensor_ind with
  | zero => exact ⟨_,map_zero _⟩
  | add a b ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨_,map_add _ a b⟩
  | tmul a v =>
    obtain ⟨r,rfl⟩ := b.spans v
    rw [← h]
    exact ⟨r • a, TensorProduct.smul_tmul r a _⟩

end Arr

theorem frame_of_param {x : X.pt (.id R)} (s : M.Section)
    (h : ∃ b : (M.fiber x).Frame, s.app x = b.val)
    {y : X.pt f} (e : X.map f (f.comp_id) x = y) :
    ∃ b : (M.fiber y).Frame, s.app y = b.val := by
  obtain ⟨b,h⟩ := h
  refine ⟨(M.map f (f.comp_id) e).frame b, ?_⟩
  rw [← s.naturality f (f.comp_id) e, h]
  rfl

/-- A natural scalar function linear in a covector comes from a
section; without nonzero sections, the result must be zero. -/
theorem ParamDual.zero (d : ParamDual L⁻¹) (h : Subsingleton L.Section)
    (p : Param (X.bc f)) (s : (((L⁻¹).bc f).pull p).Section) : d.fn f p s = 0 := by
  obtain ⟨u,hu⟩ := d.arr
  let b : ((L⁻¹)⁻¹).Section := {
    app := fun x => u.app x
    naturality := by
      intro S T _ _ f g x y i w e
      apply ((L⁻¹).map i w e).ext_pair
      intro a
      exact ((L⁻¹).pair_map i w e (u.app x) a).trans (u.naturality i w e a) }
  let e := (LineBundle.Iso.doubleDual L).sections
  have hz : b = 0 := e.symm.injective (h.allEq ..)
  rw [← hu]
  exact congrArg (fun z : ((L⁻¹)⁻¹).Section =>
    (L⁻¹).pair _ (z.app (f := f) (param_val p)) (s.app (f := .id S) .unit)) hz

@[instance_reducible]
def atSecond (X : Sch R) (p : Param Y) : X ⟶ X.prod Y :=
  Sch.prodLift (𝟙 X) (discard X ≫ p)

/-- An action-like morphism carrying a multiplicative structure on line L. -/
structure Motion (L : LineBundle X) where
  act : X.prod X ⟶ X
  iso : (L.pull act * (L⁻¹).pull (Sch.prodSnd ..)).Iso
    (L.pull (Sch.prodFst ..))

namespace Motion

@[instance_reducible]
def bc (a : Motion L) (f : R →+* S) : Motion (L.bc f) :=
  ⟨a.act.bc f, a.iso.bc f⟩

@[instance_reducible]
def atParam (a : Motion L) (p : Param X) : X ⟶ X :=
  atSecond X p ≫ a.act

@[instance_reducible]
def paramIso (a : Motion L) (p : Param X) :
    (L.pull (a.atParam p) * ((L⁻¹).pull p).pull (discard X)).Iso L :=
  a.iso.pull (atSecond X p)

@[instance_reducible]
def arr (a : Motion L) (p : Param X) (s : ((L⁻¹).pull p).Section) :
    Arr (L.pull (a.atParam p)) L :=
  (Arr.mul _ (s.pull (discard X))).thenDo (.iso (a.paramIso p))

theorem arr_add (a : Motion L) (p : Param X) (s t : ((L⁻¹).pull p).Section)
    (x : X.pt f) (u) :
    (a.arr p (s+t)).app x u = (a.arr p s).app x u + (a.arr p t).app x u := by
  let g := ((a.paramIso p).app x).toLinearMap.comp (TensorProduct.mk _ _ _ u)
  exact map_add g (s.app (f := f) .unit) (t.app (f := f) .unit)

theorem arr_smul (a : Motion L) (p : Param X) (s : ((L⁻¹).pull p).Section) (r : R)
    (x : X.pt f) (u) :
    (a.arr p (r • s)).app x u = f r • (a.arr p s).app x u := by
  let g := ((a.paramIso p).app x).toLinearMap.comp (TensorProduct.mk _ _ _ u)
  exact map_smul g (f r) (s.app (f := f) .unit)

variable {D : Decor X} {n : ℕ}

/-- Use multiplicativity: pull the cocycle by action with parameter p,
multiply also by a given covector at p so the result is again in L;
test with the functional. Thus we have a scalar function, linear
in that covector, natural because of lift independence. -/
def sectionOfTest (a : Motion L) (hp : D.Probe) (t : Test L D n)
    (α : C L D n) (h : δ α = 0) : ParamDual L⁻¹ where
  fn f p :=
    { toFun := fun s => t.shadow hp α f _ ((a.bc f).arr p s)
      map_add' := fun s t' => t.shadow_add hp α _ _ _ _ ((a.bc f).arr_add p s t')
      map_smul' := fun r s => t.shadow_smul hp α _ _ _ r ((a.bc f).arr_smul p s r) }
  bc f p s i := t.shadow_bc hp α h _ ((a.bc f).arr p s) i

theorem acyclic {K : Type} [Field K] {X : Sch K} {D : Decor X}
    {L : LineBundle X} (a : Motion L) (hp : D.Probe)
    (p : Param X) (id : a.atParam p = 𝟙 X) (h : Subsingleton L.Section) :
    Acyclic L D := by
  intro n α z
  let P := (L⁻¹).pull p
  let b : (P.fiber (f := .id K) .unit).Frame := Classical.ofNonempty
  obtain ⟨s,e⟩ := (bijective_eval P).surjective b.val
  refine mem_of_shadow hp α z (a.atParam p) id (a.arr p s) ?_ (fun t => ?_)
  · refine Arr.thenDo_isIso _ _ ?_ (Arr.iso_isIso _)
    intro S _ f x
    exact Arr.mul_bijective _ _ _ (frame_of_param s ⟨b,e⟩ (f := f) rfl)
  · exact (a.sectionOfTest hp t α z).zero h (f := .id K) p s

end Motion

open GS.Var

theorem exists_motion {G : GS R} {L : LineBundle G.space}
    (hl : G.Primitive L.cl) :
    ∃ a : Motion L, a.atParam (0 : G.Var (Sch.trivial R)).mor = 𝟙 _ := by
  let x := fst G G.space
  let y := snd G.space G
  have iso : Nonempty ((L.pull (x+y).mor * (L⁻¹).pull y.mor).Iso (L.pull x.mor)) := by
    rw [← LineBundle.cl_eq]
    change (x+y).pullCls L.cl + y.pullCls (-L.cl) = x.pullCls L.cl
    rw [hl, map_neg]
    abel
  exact ⟨⟨_,iso.some⟩, Sch.hom_ext fun f z => add_zero (show G.pt f from z)⟩

/-- Vanishing for a multiplicative bundle without nonzero sections, computed with any probe. -/
theorem acyclic_primitive {K : Type} [Field K] {G : GS K} {D : Decor G.space}
    {L : LineBundle G.space} (probe : D.Probe)
    (hl : G.Primitive L.cl) (nz : Subsingleton L.Section) :
    Acyclic L D := by
  obtain ⟨a,h⟩ := exists_motion hl
  exact a.acyclic probe _ h nz

/-- Entering differential in degree n (zero for n = 0). -/
def δin {D : Decor X} : (n : ℕ) → C L D n.pred →ₗ[R] C L D n
  | 0 => 0
  | _+1 => δ

theorem range_δin {D : Decor X} (n : ℕ) :
    (δin (L := L) (D := D) n).range = boundaries n := by
  cases n
  · exact LinearMap.range_zero
  · rfl

@[simp] theorem δ_δin {D : Decor X} (n : ℕ) (x : C L D n.pred) : δ (δin n x) = 0 := by
  cases n
  · exact map_zero _
  · exact δδ _

namespace Fiber

variable {D : Decor X} {n : ℕ}
  {A B E : Type} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup E] [Module R E]

def Exact (L : LineBundle X) (D : Decor X) (A : Type) [AddCommGroup A] [Module R A]
    (n : ℕ) : Prop :=
  ∀ x : A ⊗[R] C L D n,
    LinearMap.lTensor A δ x = 0 → ∃ y, (δin n).lTensor A y = x

theorem zero (x : A ⊗[R] C L D n.pred) :
    δ.lTensor A ((δin n).lTensor A x) = 0 := by
  induction x with
  | add _ _ h k => rw [map_add, map_add, h, k, zero_add]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    exact (congrArg (fun z => a ⊗ₜ[R] z) (δ_δin n b)).trans (TensorProduct.tmul_zero _ a)

theorem through (f : A →ₗ[R] B) {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (d : V →ₗ[R] W) (x : A ⊗[R] V) :
    d.lTensor B (f.rTensor V x) = f.rTensor W (d.lTensor A x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (f.rTensor W),
      LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

section

variable [∀ n, Module.Flat R (C L D n)]

theorem middle (f : A →ₗ[R] B) (g : B →ₗ[R] E)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (h : Function.Exact f g)
    (ha : Exact L D A n) (he : Exact L D E n) :
    Exact L D B n := by
  intro x hx
  obtain ⟨y,hy⟩ := he (g.rTensor _ x) (by rw [through,hx,map_zero])
  obtain ⟨y,rfl⟩ := LinearMap.rTensor_surjective _ hg y
  rw [through] at hy
  obtain ⟨z,hz⟩ := (Module.Flat.rTensor_exact _ h (x - (δin n).lTensor B y)).mp
    (by rw [map_sub, hy, sub_self])
  obtain ⟨z,rfl⟩ := ha z (by
    apply Module.Flat.rTensor_preserves_injective_linearMap f hf
    rw [← through,hz,map_zero,map_sub,hx,zero,sub_self])
  exact ⟨f.rTensor _ z + y, by rw [map_add,through,hz,sub_add_cancel]⟩

theorem left (f : A →ₗ[R] B) (hf : Function.Injective f)
    (hb : Exact L D B n)
    (he : ∀ k < n, Exact L D (B ⧸ f.range) k) :
    Exact L D A n := by
  intro x hx
  obtain ⟨y,hy⟩ := hb (f.rTensor _ x) (by rw [through,hx,map_zero])
  cases n with
  | zero =>
    refine ⟨0,Module.Flat.rTensor_preserves_injective_linearMap f hf ?_⟩
    rw [map_zero,map_zero,← hy]
    simp [δin,LinearMap.lTensor_zero]
  | succ n =>
    change B ⊗[R] C L D n at y
    change δ.lTensor B y = _ at hy
    have ex := Module.Flat.rTensor_exact (C L D (n+1)) f.exact_map_mkQ_range
    obtain ⟨z,hz⟩ := he n (by omega) (f.range.mkQ.rTensor _ y)
      (by rw [through,hy]; exact (ex _).mpr ⟨_,rfl⟩)
    obtain ⟨z,rfl⟩ := LinearMap.rTensor_surjective _ f.range.mkQ_surjective z
    rw [through] at hz
    obtain ⟨v,hv⟩ := (Module.Flat.rTensor_exact (C L D n)
      f.exact_map_mkQ_range (y - (δin n).lTensor B z)).mp (by rw [map_sub,hz,sub_self])
    refine ⟨v, Module.Flat.rTensor_preserves_injective_linearMap f hf ?_⟩
    change f.rTensor _ (δ.lTensor A v) = _
    rw [← through,hv,map_sub,hy,zero,sub_zero]

/-- Exactness after tensoring with any field implies exactness after
tensoring with any module. Induct on degree so we can pass to
submodules. Then it suffices to use prime filtrations and colimits. -/
theorem all_modules [IsNoetherianRing R]
    (fiber : ∀ (F : Type) [Field F] [Algebra R F] n, Exact L D F n)
    (n : ℕ) (A : Type) [AddCommGroup A] [Module R A] : Exact L D A n := by
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    have fin (B : Type) [AddCommGroup B] [Module R B] [Module.Finite R B] : Exact L D B n := by
      induction ‹Module.Finite R B› using
        IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
      | subsingleton => exact fun _ _ => ⟨0, Subsingleton.elim ..⟩
      | quotient N p e =>
        let R' := R ⧸ p.asIdeal
        let F := FractionRing R'
        let f := (IsScalarTower.toAlgHom R R' F).toLinearMap.comp e.toLinearMap
        exact left f ((IsFractionRing.injective R' F).comp e.injective)
          (fiber F n) (fun k h => ih k h _)
      | exact _ _ _ f g hf hg ex il ir =>
        exact middle f g hf hg ex il ir
    intro x hx
    obtain ⟨J,hJ,y,rfl⟩ := Submodule.exists_fg_le_eq_rTensor_subtype x
    have := Module.Finite.iff_fg.mpr hJ
    obtain ⟨z,rfl⟩ := fin J y (by
      apply Module.Flat.rTensor_preserves_injective_linearMap _ J.injective_subtype
      rw [← through,hx,map_zero])
    exact ⟨_,through J.subtype (δin n) z⟩

end

theorem exact_iff (probe : D.Probe) [Algebra R S] :
    (∀ n, Exact L D S n) ↔
      Acyclic (L.bc (algebraMap R S)) (D.bc (algebraMap R S)) := by
  let f := algebraMap R S
  have make (n : ℕ) :
      ∃ e : S ⊗[R] C L D n ≃ₗ[S] C (L.bc f) (D.bc f) n,
        ∀ s x, e (s ⊗ₜ x) = s • x.bc f := by
    obtain ⟨e,h⟩ := Form.base_change L (probe.representable n) S
    exact ⟨e, fun s x => by
      rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, smul_eq_mul, mul_one]
      exact congrArg (s • ·) (h x)⟩
  choose e he using make
  have de (n) (x) : e (n+1) (δ.lTensor S x) = δ (e n x) := by
    induction x with
    | add _ _ i j => simp only [map_add, i, j]
    | tmul =>
      rw [LinearMap.lTensor_tmul, he, he, map_smul]
      rfl
  have ie (n) (x) : e n ((δin n).lTensor S x) = δin n (e _ x) := by
    cases n with
    | zero => simp [δin,LinearMap.lTensor_zero]
    | succ n => exact de n x
  constructor
  · intro h n x hx
    obtain ⟨x,rfl⟩ := (e n).surjective x
    obtain ⟨y,rfl⟩ := h n x (by apply (e _).injective; rw [de,hx,map_zero])
    rw [ie,← range_δin]
    exact ⟨_,rfl⟩
  · intro h n x hx
    have := h (e n x) (by rw [← de,hx,map_zero])
    rw [← range_δin] at this
    obtain ⟨y,hy⟩ := this
    obtain ⟨y,rfl⟩ := (e _).surjective y
    exact ⟨y,(e n).injective ((ie _ _).trans hy)⟩

end Fiber

/-- Fiberwise exactness criterion for our Čech cochains. -/
theorem acyclic_of_fiber {D : Decor X} [IsNoetherianRing R]
    (probe : D.Probe) [∀ n, Module.Flat R (C L D n)]
    (h : ∀ (F : Type) [Field F] (i : R →+* F),
      Acyclic (L.bc i) (D.bc i)) : Acyclic L D :=
  (Fiber.exact_iff (S := R) (L := L) probe).mp (fun n =>
    Fiber.all_modules (fun F _ _ => (Fiber.exact_iff probe).mpr (h F _)) n R)

/-- Čech acyclicity on a fiberwise primitive family. The base is moved,
but the probe is pulled back from the original group. -/
theorem acyclic_primitive_family
    {K : Type} [Field K] {G : GS K} {D : Decor G.space}
    (probe : D.Probe) [IsNoetherianRing S] (f : K →+* S)
    (L : LineBundle (G.bc f).space)
    (h : ∀ (F : Type) [Field F] (i : S →+* F),
      ((G.bc f).bc i).Primitive (L.bc i).cl ∧ Subsingleton (L.bc i).Section) :
    Acyclic L (D.bc f) := by
  let := f.toAlgebra
  have flat (n : ℕ) : Module.Flat S (C L (D.bc f) n) := by
    obtain ⟨T,_,_,x,d,a⟩ := probe.representable n
    obtain ⟨y,e,_,b⟩ := a.bc S
    exact Form.flat L b
  apply acyclic_of_fiber (probe.bc f)
  intro F _ i
  exact acyclic_primitive ((probe.bc f).bc i) (h F i).1 (h F i).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT
