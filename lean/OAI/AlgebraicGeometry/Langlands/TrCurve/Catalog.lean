module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Trace

/-!
Finite coefficient objects with an action of Γ, and exact linear functors on them.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve

open Function

universe u v

variable {R Γ : Type*} [CommRing R] [Group Γ]

-- Two universe levels, for the objects and for their fibers.
set_option linter.checkUnivs false in
structure Catalog (R Γ : Type*) [CommRing R] [Group Γ] where
  Obj : Type u
  V : Obj → Type v
  [add : ∀ X, AddCommGroup (V X)]
  [modl : ∀ X, Module R (V X)]
  [fin : ∀ X, Finite (V X)]
  act : ∀ X, Γ →* Module.End R (V X)

attribute [instance] Catalog.add Catalog.modl Catalog.fin

variable (C : Catalog R Γ)

namespace Catalog

def Hom (X Y) : Submodule R (C.V X →ₗ[R] C.V Y) where
  carrier := {f | ∀ g x, f (C.act X g x) = C.act Y g (f x)}
  zero_mem' := by simp
  add_mem' := fun {f h} hf hh g x => by simp [hf g x, hh g x]
  smul_mem' := fun a {_} hf g x => by simp [hf g x]

def id (X) : C.Hom X X := ⟨LinearMap.id, fun _ _ => rfl⟩

def comp {X Y Z} (f : C.Hom Y Z) (g : C.Hom X Y) : C.Hom X Z :=
  ⟨f.val.comp g.val, fun γ x => (congrArg f.val (g.property γ x)).trans (f.property γ _)⟩

structure Rich : Prop where
  kernel : ∀ {X Y} (f : C.Hom X Y), ∃ (Z : C.Obj) (i : C.Hom Z X),
    Injective i.val ∧ Function.Exact i.val f.val
  power : ∀ X (n : ℕ), ∃ (Y : C.Obj) (p : Fin n → C.Hom Y X),
    Bijective (fun y i => (p i).val y)

end Catalog

/-- An exact linear functor with an endomorphism. -/
structure ExactOp where
  V : C.Obj → Type*
  [add : ∀ X, AddCommGroup (V X)]
  [modl : ∀ X, Module R (V X)]
  [fin : ∀ X, Finite (V X)]
  map : ∀ {X Y}, C.Hom X Y →ₗ[R] (V X →ₗ[R] V Y)
  op : ∀ X, Module.End R (V X)
  natural : ∀ {X Y} (f : C.Hom X Y) x, op Y (map f x) = map f (op X x)
  map_id : ∀ X, map (C.id X) = LinearMap.id
  map_comp : ∀ {X Y Z} (f : C.Hom Y Z) (g : C.Hom X Y),
    map (C.comp f g) = (map f).comp (map g)
  map_surj : ∀ {X Y} (f : C.Hom X Y), Surjective f.val → Surjective (map f)
  map_exact : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    Function.Exact f.val g.val → Function.Exact (map f) (map g)

attribute [instance] ExactOp.add ExactOp.modl ExactOp.fin

namespace Catalog

def ev {P} (e : C.V P) (X) : C.Hom P X →ₗ[R] C.V X :=
  (LinearMap.applyₗ (R := R) e).comp (C.Hom P X).subtype

theorem commutes {X Y} (f : C.Hom X Y) (γ) (x) :
    f.val (C.act X γ x) = C.act Y γ (f.val x) :=
  f.property _ _

/-- Coordinate inclusions for a power. -/
theorem inclusions {X Y} {n : ℕ} (p : Fin n → C.Hom Y X)
    (hp : Bijective (fun y i => (p i).val y)) :
    ∃ s : Fin n → C.Hom X Y, ∀ i j, C.comp (p j) (s i) = if j = i then C.id X else 0 := by
  let e : C.V Y ≃ₗ[R] (Fin n → C.V X) :=
    LinearEquiv.ofBijective (LinearMap.pi fun i => (p i).val) hp
  let s i := e.symm.toLinearMap.comp (LinearMap.single R (fun _ : Fin n => C.V X) i)
  have hs i j x : (p j).val (s i x) = if j = i then x else 0 := by
    change e (e.symm (Pi.single i x)) j = _
    simp [Pi.single_apply]
  have hm i : s i ∈ C.Hom X Y := by
    intro g x
    apply hp.1
    funext j
    dsimp only
    rw [hs, C.commutes, hs]
    split; rfl; exact (map_zero _).symm
  refine ⟨fun i => ⟨s i,hm i⟩, ?_⟩
  intro i j
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (p j).val (s i x) = _
  rw [hs]
  split <;> rfl

end Catalog

namespace ExactOp

variable {C} (E : ExactOp C)

def ev {P} (e : E.V P) (X) : C.Hom P X →ₗ[R] E.V X :=
  (LinearMap.applyₗ (R := R) e).comp E.map

/-- Lift finitely many values jointly. -/
private theorem joint {X Y} {n : ℕ} (p : Fin n → C.Hom Y X)
    (hp : Bijective (fun y i => (p i).val y)) (z : Fin n → E.V X) :
    ∃ y : E.V Y, ∀ i, E.map (p i) y = z i := by
  obtain ⟨s,hs⟩ := C.inclusions p hp
  refine ⟨∑ i, E.map (s i) (z i), fun j => ?_⟩
  rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [← LinearMap.comp_apply, ← E.map_comp, hs, ite_eq_left rfl, E.map_id]; rfl
  · intro i _ hij
    rw [← LinearMap.comp_apply, ← E.map_comp, hs, ite_eq_right hij.symm, map_zero]; rfl

variable {A}

/-- Images of a point-generator family span. -/
private theorem span (hC : C.Rich) {X} {a : C.V A}
    (ha : Surjective (C.ev a X)) (x : E.V X) :
    ∃ (n : ℕ) (z : Fin n → E.V A) (f : Fin n → C.Hom A X),
      ∑ i, E.map (f i) (z i) = x := by
  let n := Nat.card (C.V X)
  let u : Fin n ≃ C.V X := (Finite.equivFinOfCardEq rfl).symm
  choose f hf using fun i => ha (u i)
  obtain ⟨Y,p,hp⟩ := hC.power A n
  let q := ∑ i, C.comp (f i) (p i)
  have hs : Surjective q.val := by
    intro x
    obtain ⟨i,rfl⟩ := u.surjective x
    obtain ⟨y,hy⟩ := hp.2 (fun j => if j=i then a else 0)
    have hpj j : (p j).val y = _ := congrFun hy j
    refine ⟨y, ?_⟩
    change C.ev y X (∑ i, C.comp (f i) (p i)) = _
    rw [map_sum]
    change ∑ j, (f j).val ((p j).val y) = _
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [hpj, ite_eq_left rfl]
      exact hf i
    · intro j _ h
      rw [hpj, ite_eq_right h, map_zero]
  obtain ⟨y,hy⟩ := E.map_surj q hs x
  refine ⟨n, (fun i => E.map (p i) y), f, ?_⟩
  simpa [q, map_sum, E.map_comp, LinearMap.sum_apply] using hy

/-- One element representing E on all objects generated by A. -/
private theorem represent (hC : C.Rich) (A : C.Obj) :
    ∃ (P : C.Obj) (e : E.V P),
      (∃ (n : ℕ) (p : Fin n → C.Hom P A), Injective (fun y i => (p i).val y)) ∧
      Surjective (E.ev e A) ∧
      (∀ X, Injective (E.ev e X)) := by
  let Good X := (∃ (n : ℕ) (p : Fin n → C.Hom X A), Injective (fun y i => (p i).val y)) ∧
    ∃ e, Surjective (E.ev (P := X) e A)
  have hex : ∃ X, Good X := by
    let n := Nat.card (E.V A)
    let u : Fin n ≃ E.V A := (Finite.equivFinOfCardEq rfl).symm
    obtain ⟨Y,p,hp⟩ := hC.power A n
    obtain ⟨y,hy⟩ := E.joint p hp u
    refine ⟨Y, ⟨n,p,hp.1⟩, y, ?_⟩
    intro z
    obtain ⟨i,rfl⟩ := u.surjective z
    exact ⟨p i, hy i⟩
  obtain ⟨P, ⟨⟨n,p,hp⟩,e,he⟩, hmin⟩ :=
    (measure (fun X => Nat.card (C.V X))).wf.has_min {X | Good X} hex
  refine ⟨P,e,⟨n,p,hp⟩,he,fun X => ?_⟩
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨Y,i,hi,hk⟩ := hC.kernel f
  obtain ⟨y,hy⟩ := (E.map_exact i f hk e).mp hf
  have hg : Good Y := by
    refine ⟨⟨n, (fun j => C.comp (p j) i), hp.comp hi⟩, y, ?_⟩
    intro z
    obtain ⟨g,rfl⟩ := he z
    refine ⟨C.comp g i, ?_⟩
    change E.map (C.comp g i) y = E.map g e
    rw [E.map_comp, LinearMap.comp_apply, hy]
  have hc : Nat.card (C.V Y) = Nat.card (C.V P) :=
    le_antisymm (Nat.card_le_card_of_injective _ hi) (le_of_not_gt (hmin Y hg))
  apply Subtype.ext
  exact LinearMap.ext (fun t =>
    (hk t).mpr (((Nat.bijective_iff_injective_and_card _).mpr ⟨hi,hc⟩).2 t))

private theorem transport (hC : C.Rich) {a : C.V A} {P X} {e : E.V P}
    (he : Surjective (E.ev e A)) (ha : Surjective (C.ev a X)) :
    Surjective (E.ev e X) := by
  intro x
  obtain ⟨n, z, f, h⟩ := E.span hC ha x
  choose g hg using fun i => he (z i)
  refine ⟨∑ i, C.comp (f i) (g i), ?_⟩
  rw [map_sum, ← h]
  apply Finset.sum_congr rfl
  intro i _
  change E.map (C.comp _ _) e = _
  rw [E.map_comp]
  exact congrArg (E.map (f i)) (hg i)

/-- Transfer operator traces into the single object A. The output is expressed
in terms of pairs of rectangular operators; use trace cyclicity. -/
theorem coefficient (hC : C.Rich) (a : C.V A)
    (hgen : ∀ (P) (n : ℕ) (p : Fin n → C.Hom P A),
      Injective (fun y i => (p i).val y) → Surjective (C.ev a P)) :
    ∃ c : C.V A, ∀ X, Bijective (C.ev a X) → ∀ h : C.Hom X X,
      ∃ (n : ℕ) (α : Fin n → C.V X →ₗ[R] E.V X) (β : Fin n → E.V X →ₗ[R] C.V X),
        (E.map h).comp (E.op X) = (∑ i, (α i).comp (β i)) ∧
        ∀ g : C.Hom A X, (∑ i, (β i).comp (α i)) (g.val a) = h.val (g.val c) := by
  obtain ⟨P,e,⟨m,p,hp⟩,he,hinj⟩ := E.represent hC A
  obtain ⟨n,z,f,hfz⟩ := E.span hC (hgen P m p hp) (E.op P e)
  choose t ht using fun i => he (z i)
  let ci i := (t i).val ((f i).val a)
  refine ⟨∑ i, ci i, fun X hX h => ?_⟩
  let ca := LinearEquiv.ofBijective _ hX
  let ee := LinearEquiv.ofBijective _ ⟨hinj X, E.transport hC he hX.2⟩
  let α i := (E.map h).comp ((E.ev (z i) X).comp ca.symm.toLinearMap)
  let β i := (C.ev ((f i).val a) X).comp ee.symm.toLinearMap
  have ha i (g : C.Hom A X) : α i (g.val a) = E.map h (E.map g (z i)) :=
    congrArg (fun q => E.map h (E.map q (z i))) (ca.symm_apply_apply g)
  have hb i (g : C.Hom P X) : β i (E.map g e) = g.val ((f i).val a) :=
    congrArg (C.ev ((f i).val a) X) (ee.symm_apply_apply g)
  refine ⟨n, α, β, LinearMap.ext ?_, ?_⟩
  · intro y
    obtain ⟨g,rfl⟩ := ee.surjective y
    rw [LinearMap.sum_apply]
    change E.map h (E.op X (E.map g e)) = _
    rw [E.natural, ← hfz, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = α i (β i (E.map g e))
    rw [hb, ← LinearMap.comp_apply (E.map g), ← E.map_comp]
    exact (ha i (C.comp g (f i))).symm
  · intro g
    rw [LinearMap.sum_apply, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have ht' : E.map (t i) e = z i := ht i
    rw [LinearMap.comp_apply, ha, ← ht',
      ← LinearMap.comp_apply (E.map g), ← E.map_comp,
      ← LinearMap.comp_apply (E.map h), ← E.map_comp, hb]
    rfl

end ExactOp
end OAI.AlgebraicGeometry.Langlands.TrCurve
