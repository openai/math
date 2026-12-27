module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct

/-!
# Matrix coefficients

Using affine tests, we can extend linear functionals along base
change. Thus we get scalar coefficients describing a pullback on
cohomology. The last section helps express scalar functions linear
in the fibers of a line.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT

open CategoryTheory

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  {X Y Z : Sch R} {f : R →+* S} {g : R →+* T} {h : R →+* U}

open scoped TensorProduct

variable {D : Decor X} {L : LineBundle X} {n : ℕ}

/-- A functional on cochains killing boundaries, extended to all base rings. -/
structure Test (L : LineBundle X) (D : Decor X) (n : ℕ) where
  app {S : Type} [CommRing S] (f : R →+* S) : C (L.bc f) (D.bc f) n →ₗ[S] S
  bc {S T : Type} [CommRing S] [CommRing T] (f : R →+* S) (i : S →+* T)
    (α : C (L.bc f) (D.bc f) n) :
    i (app f α) = app (i.comp f) (α.bc i)
  kill {S : Type} [CommRing S] (f : R →+* S) (α : C (L.bc f) (D.bc f) n)
    (h : α ∈ boundaries n) : app f α = 0

theorem bc_induction (p : D.Probe) (f : R →+* S)
    (motive : C (L.bc f) (D.bc f) n → Prop)
    (basic : ∀ a : C L D n, motive (a.bc f))
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (s : S) x, motive x → motive (s • x)) (x) : motive x := by
  let := f.toAlgebra
  obtain ⟨e,h⟩ := Form.base_change L (p.representable n) S
  obtain ⟨x,rfl⟩ := e.surjective x
  induction x with
  | add => rw [map_add]; apply add <;> assumption
  | tmul s a =>
    rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, h]
    exact smul _ _ (basic _)

theorem Test.exists_bc (p : D.Probe) (l : C L D n →ₗ[R] R)
    (hl : ∀ x, x ∈ boundaries n → l x = 0) :
    ∃ t : Test L D n, t.app (.id R) = l := by
  have make {S : Type} [CommRing S] (f : R →+* S) :
      ∃ t : C (L.bc f) (D.bc f) n →ₗ[S] S,
        ∀ x : C L D n, t (x.bc f) = f (l x) := by
    let := f.toAlgebra
    obtain ⟨e,h⟩ := Form.base_change L (p.representable n) S
    let m := (Algebra.linearMap R S).comp l
    refine ⟨(m.liftBaseChange S).comp e.symm.toLinearMap, fun x => ?_⟩
    change (m.liftBaseChange S) (e.symm (x.bc (algebraMap R S))) = _
    rw [← h, e.symm_apply_apply, LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  choose t ht using @make
  refine ⟨⟨t, ?_, ?_⟩, LinearMap.ext fun x => ht _ x⟩
  · intro S T _ _ f i α
    change _ = t (i.comp f) (Form.bcLinear _ _ i α)
    induction α using bc_induction p f with
    | basic a =>
      rw [ht]
      exact (ht (i.comp f) a).symm
    | add _ _ a b => rw [map_add, map_add, a, b, map_add, map_add]
    | smul _ _ a => rw [map_smul, smul_eq_mul, RingHom.map_mul, a, LinearMap.map_smulₛₗ,
        map_smul, smul_eq_mul]
  · intro S _ f α h
    cases n with
    | zero => rw [show α = 0 from h, map_zero]
    | succ n =>
      obtain ⟨b,rfl⟩ := h
      induction b using bc_induction p f with
      | basic a =>
        change t f ((δ a).bc f) = 0
        rw [ht, hl _ ⟨_,rfl⟩, map_zero]
      | add _ _ a _ => rwa [map_add, map_add, a, zero_add]
      | smul _ _ a => rw [map_smul, map_smul, a, smul_zero]

theorem mem_of_test {K : Type} [Field K] {X : Sch K} {D : Decor X}
    {L : LineBundle X} (p : D.Probe) (α : C L D n)
    (h : ∀ t : Test L D n, t.app (.id K) α = 0) : α ∈ boundaries n := by
  let P := boundaries (L := L) (D := D) n
  suffices P.mkQ α = 0 from (Submodule.Quotient.mk_eq_zero _).mp this
  let b := Module.Free.chooseBasis K (C L D n ⧸ P)
  apply b.repr.injective
  rw [map_zero]
  ext i
  obtain ⟨t,ht⟩ := Test.exists_bc p ((b.coord i).comp P.mkQ) (by
    intro x hx
    rw [LinearMap.comp_apply, show P.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx,
      map_zero])
  exact DFunLike.congr_fun ht.symm α |>.trans (h t)

namespace Test

def decorLift (p : D.Probe) (u : X ⟶ X) : D.Hom (D.pull u) :=
  (p.lift _ (fun x => p.full (u.app _ x))).some

/-- Matrix coefficient of pullback on a Čech cohomology group.
Pull cochains functorially after a (non-functorial) choice of a map of
decorations; independence comes from prism homotopy, not any
naturality of the chosen lift in families. -/
def shadow (t : Test L D n) (p : D.Probe) (α : C L D n)
    (f : R →+* S) (u : X.bc f ⟶ X.bc f)
    (φ : Arr ((L.bc f).pull u) (L.bc f)) : S :=
  t.app f (φ.forms (((α.bc f).pull u).pre ((decorLift (p.bc f) u).tuple _)))

theorem shadow_eq (t : Test L D n) (p : D.Probe) (α : C L D n) (h : δ α = 0)
    (u : X.bc f ⟶ X.bc f) (φ : Arr ((L.bc f).pull u) (L.bc f))
    (m : (D.bc f).Hom ((D.bc f).pull u)) :
    t.shadow p α f u φ = t.app f (φ.forms (((α.bc f).pull u).pre (m.tuple _))) := by
  rw [shadow, ← sub_eq_zero, ← map_sub, ← map_sub]
  apply t.kill
  apply φ.forms_mem
  refine pre_sub (n := n) m (decorLift (p.bc f) u) ((α.bc f).pull u) ?_
  change ((δ α).bc f).pull u = 0
  rw [h]
  rfl

theorem shadow_bc (t : Test L D n) (p : D.Probe) (α : C L D n) (h : δ α = 0)
    (u : X.bc f ⟶ X.bc f) (φ : Arr ((L.bc f).pull u) (L.bc f))
    (i : S →+* T) :
    i (t.shadow p α f u φ) = t.shadow p α (i.comp f) (u.bc i) (φ.bc i) := by
  rw [shadow_eq t p α h (f := i.comp f) _ _ ((decorLift (p.bc f) u).bc i)]
  exact t.bc f i _

theorem shadow_add (t : Test L D n) (p : D.Probe) (α : C L D n)
    (u : X.bc f ⟶ X.bc f) (φ ψ θ : Arr ((L.bc f).pull u) (L.bc f))
    (h : ∀ {U} [CommRing U] {g : S →+* U} (x : (X.bc f).pt g) (a),
      θ.app x a = φ.app x a + ψ.app x a) :
    t.shadow p α f u θ = t.shadow p α f u φ + t.shadow p α f u ψ := by
  unfold shadow
  rw [← map_add]
  exact congrArg _ (Form.ext fun x _ => h x _)

theorem shadow_smul (t : Test L D n) (p : D.Probe) (α : C L D n)
    (u : X.bc f ⟶ X.bc f) (φ θ : Arr ((L.bc f).pull u) (L.bc f))
    (s : S)
    (h : ∀ {U} [CommRing U] {g : S →+* U} (x : (X.bc f).pt g) (a),
      θ.app x a = g s • φ.app x a) :
    t.shadow p α f u θ = s • t.shadow p α f u φ := by
  unfold shadow
  rw [← map_smul]
  exact congrArg _ (Form.ext fun x _ => h x _)

end Test

/-- At an identity pullback, test for a coboundary (over a field). -/
theorem mem_of_shadow {K : Type} [Field K] {X : Sch K} {D : Decor X}
    {L : LineBundle X} (p : D.Probe) (α : C L D n) (h : δ α = 0)
    (u : X ⟶ X) (hu : u = 𝟙 X) (φ : Arr (L.pull u) L) (iso : φ.IsIso)
    (zero : ∀ t : Test L D n, t.shadow p α (.id K) u φ = 0) :
    α ∈ boundaries n := by
  subst u
  have k : (show Arr L L from φ).IsIso := iso
  apply Arr.IsIso.reflect k
  apply mem_of_test p
  intro t
  have hp := t.shadow_eq p α h (f := .id K) _ φ (Decor.refl D)
  exact hp.symm.trans (zero t)

@[instance_reducible]
def discard (X : Sch R) : X ⟶ Sch.trivial R :=
  ⟨fun _ _ => .unit, fun _ _ _ => rfl⟩

/-- A point used strictly as a parameter in families. -/
abbrev Param (X : Sch R) := Sch.trivial R ⟶ X

def param (x : X.pt f) : Param (X.bc f) where
  app i _ := X.map i rfl x
  naturality j w _ := by
    subst_vars; exact (X.map_map _ rfl j rfl x).symm

def param_val (p : Param X) : X.pt (.id R) := p.app _ .unit

theorem param_val_param (x : X.pt f) :
    param_val (param x) = x :=
  X.map_id x

theorem param_ext {p q : Param X} (e : param_val p = param_val q) : p = q := by
  ext S _ f _
  exact (p.naturality f (f.comp_id) .unit).trans <|
    (congrArg _ e).trans (q.naturality f (f.comp_id) .unit).symm

/-- A scalar function linear on P fibers, expressed by
parameters to make naturality transparent. -/
structure ParamDual (P : LineBundle X) where
  fn {S : Type} [CommRing S] (f : R →+* S) (p : Param (X.bc f)) :
    ((P.bc f).pull p).Section →ₗ[S] S
  bc {S T : Type} [CommRing S] [CommRing T] (f : R →+* S) (p : Param (X.bc f))
    (s : ((P.bc f).pull p).Section) (i : S →+* T) :
    i (fn f p s) = fn (i.comp f) (p.bc i) (s.bc i)

/-- Evaluation at the unique base point identifies sections over
a point with elements of the fiber. -/
theorem bijective_eval (L : LineBundle (Sch.trivial R)) :
    Function.Bijective (L.evalSection (f := .id R) .unit) := by
  constructor
  · intro s t h
    ext S _ f y
    rw [← s.naturality f (f.comp_id) (x := .unit) (y := y) rfl,
      ← t.naturality f (f.comp_id) (x := .unit) (y := y) rfl]
    exact congrArg _ h
  · intro a
    refine ⟨⟨fun {_} _ {f} _ => L.map f rfl rfl a, ?_⟩, L.map_id _ _⟩
    intro S T _ _ f g _ _ i w _
    subst g
    exact L.map_map f rfl rfl i rfl rfl a

theorem ParamDual.arr {P : LineBundle X} (d : ParamDual P) :
    ∃ u : Arr P 1, ∀ {S} [CommRing S] (f : R →+* S) (p : Param (X.bc f))
      (s : ((P.bc f).pull p).Section),
      u.app (f := f) (param_val (X := X.bc f) p) (s.app (f := .id S) .unit) = d.fn f p s := by
  have make {S} [CommRing S] (f : R →+* S) :
      ∃ w : ∀ x : X.pt f, P.fiber x →ₗ[S] S, ∀ (p : Param (X.bc f)) (s : ((P.bc f).pull p).Section),
        w (param_val p) (s.app (f := .id S) .unit) = d.fn f p s := by
    let e := Equiv.ofBijective (param_val (X := X.bc f))
      ⟨fun _ _ h => param_ext h, fun x => ⟨param x, param_val_param x⟩⟩
    let val (p : Param (X.bc f)) : P.fiber (f := f) (param_val (X := X.bc f) p) →ₗ[S] S :=
      (d.fn f p).comp (LinearEquiv.ofBijective _ (bijective_eval ((P.bc f).pull p))).symm.toLinearMap
    obtain ⟨w,hw⟩ := (Equiv.piCongrLeft' (fun x : X.pt f => P.fiber x →ₗ[S] S) e.symm).surjective val
    refine ⟨w, fun p s => ?_⟩
    rw [show w (param_val p) = val p from congrFun hw p]
    exact congrArg _ ((LinearEquiv.ofBijective _ (bijective_eval _)).symm_apply_apply s)
  choose w hw using @make
  refine ⟨⟨@w, ?_⟩, @hw⟩
  intro S T _ _ f g x y i he e a
  subst g
  obtain ⟨p,rfl⟩ : ∃ p : Param (X.bc f), param_val p = x := ⟨_, param_val_param x⟩
  obtain ⟨s,rfl⟩ := (bijective_eval ((P.bc f).pull p)).surjective a
  have hy : param_val (p.bc i) = y := (p.naturality i rfl .unit).trans e
  subst hy
  change i (w f (param_val p) (s.app (f := .id S) .unit)) = _
  rw [hw,d.bc, ← hw]
  exact congrArg _ (s.naturality i (i.comp_id) rfl).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT
