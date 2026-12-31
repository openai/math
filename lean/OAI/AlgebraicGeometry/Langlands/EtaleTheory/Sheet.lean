module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Absolute
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
public import OAI.NumberTheory.Langlands.AG.SpaceOpen
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! # An affine two-chart coordinate system -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Polynomial

variable {U : Spc} {R K : Type} [CommRing R] [Field K]

structure Sheet (U : Spc) where
  A : Type
  [ring : CommRing A]
  u : spec A ⟶ U
  op : OpenImm u

attribute [instance] Sheet.ring

namespace Sheet

def base (s : Sheet U) (f : U ⟶ spec R) : R →+* s.A :=
  ringOfSpec (s.u ≫ f)

def eval (s : Sheet U) (f : U ⟶ spec R) (x : s.A) : R[X] →+* s.A :=
  eval₂RingHom (s.base f) x

lemma sp_base (s : Sheet U) (f : U ⟶ spec R) :
    sp (s.base f) = s.u ≫ f := sp_ringOfSpec _

instance mono (s : Sheet U) : Mono s.u := s.op.mono

def Through (s : Sheet U) (p : spec K ⟶ U) : Prop :=
  ∃ a, sp a ≫ s.u = p

lemma through_iff (s : Sheet U) (p : spec K ⟶ U) (z : (spec K).Pt) :
    s.Through p ↔ ptMap p z ∈ Set.range (ptMap s.u) := by
  constructor
  · rintro ⟨_,rfl⟩
    rw [ptMap_comp]
    exact ⟨_,rfl⟩
  · intro h
    obtain ⟨a,e⟩ := s.op.exists_lift p (by
      rintro _ ⟨y,rfl⟩
      have : y = z := (ptSpec _).injective (Subsingleton.elim ..)
      rwa [this])
    exact ⟨ringOfSpec a, by rwa [sp_ringOfSpec]⟩

lemma repr (y : U.Pt) :
    ∃ (K : Type) (_ : Field K) (p : spec K ⟶ U) (z : (spec K).Pt), ptMap p z = y := by
  induction y using Pt.inductionField with
  | point K x =>
    refine ⟨K,inferInstance,?_⟩
    change ∃ p : Spec (aff ↑(CommAlgCat.of ℤ K)) ⟶ U, ∃ z, ptMap p z = point x ⊥
    rw [aff_eq]
    exact ⟨ofPoint x,(ptSpec _).symm ⊥, by rw [ptMap_ofPoint,Homeomorph.apply_symm_apply]⟩

def Cover (s t : Sheet U) : Prop :=
  ∀ {K : Type} [Field K] (p : spec K ⟶ U), s.Through p ∨ t.Through p

lemma Cover.points {s t : Sheet U} (h : Cover s t) (z : U.Pt) :
    z ∈ Set.range (ptMap s.u) ∨ z ∈ Set.range (ptMap t.u) := by
  obtain ⟨_,_,p,y,rfl⟩ := repr z
  rw [← through_iff,← through_iff]
  exact h p

variable {s t w : Sheet U}

/-- Refinement of a sheet. -/
structure Link (s t : Sheet U) where
  hom : s.A →+* t.A
  eqn : sp hom ≫ s.u = t.u

namespace Link

lemma openImm (l : Link s t) : OpenImm (sp l.hom) :=
  .of_comp (g := s.u) (by rw [l.eqn]; exact t.op)

lemma base (l : Link s t) (f : U ⟶ spec R) :
    l.hom.comp (s.base f) = t.base f := by
  apply sp_injective'
  rw [sp_comp,sp_base,sp_base,← Category.assoc,l.eqn]

lemma field (l : Link s t) (a : t.A →+* K) :
    sp (a.comp l.hom) ≫ s.u = sp a ≫ t.u := by
  rw [sp_comp, Category.assoc,l.eqn]

lemma through (l : Link s t) {p : spec K ⟶ U} (h : t.Through p) : s.Through p := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,l.field a⟩

lemma exists_of_through
    (h : ∀ {K : Type} [Field K] (p : spec K ⟶ U), t.Through p → s.Through p) :
    Nonempty (Link s t) := by
  obtain ⟨a,e⟩ := s.op.exists_lift t.u (by
    intro z hz
    obtain ⟨_,_,p,y,rfl⟩ := repr z
    rw [← through_iff] at hz ⊢
    exact h p hz)
  exact ⟨⟨ringOfSpec a, by rwa [sp_ringOfSpec]⟩⟩

lemma comp (l : Link s t) (m : Link t w) (k : Link s w) :
    m.hom.comp l.hom = k.hom := by
  apply sp_injective'
  rw [← cancel_mono s.u, sp_comp, Category.assoc,l.eqn,m.eqn,k.eqn]

lemma inv (l : Link s t) (m : Link t s) (z) : m.hom (l.hom z) = z :=
  DFunLike.congr_fun (l.comp m ⟨RingHom.id _, rfl⟩) z

end Link

lemma unique {s : Sheet U} {a b : s.A →+* K}
    (h : sp a ≫ s.u = sp b ≫ s.u) : a = b :=
  sp_injective' ((cancel_mono _).mp h)

structure Biar (s t : Sheet U) (x : s.A) (y : t.A) : Prop where
  cover : Cover s t
  left {K : Type} [Field K] (a : s.A →+* K) :
    a x ≠ 0 → t.Through (sp a ≫ s.u)
  right {K : Type} [Field K] (b : t.A →+* K) :
    b y ≠ 0 → s.Through (sp b ≫ t.u)
  inv {K : Type} [Field K] (a : s.A →+* K) (b : t.A →+* K) :
    sp a ≫ s.u = sp b ≫ t.u → a x * b y = 1

variable {x : s.A} {y : t.A}

lemma Biar.swap (h : Biar s t x y) : Biar t s y x :=
  ⟨fun p => (h.cover p).symm, h.right,h.left,
   fun _ _ e => (mul_comm ..).trans (h.inv _ _ e.symm)⟩

/-- The other chart meets this one just on a basic open. -/
def Basic (s t : Sheet U) (x : s.A) : Prop :=
  ∀ {K : Type} [Field K] (a : s.A →+* K),
    t.Through (sp a ≫ s.u) ↔ a x ≠ 0

lemma Biar.basic (h : Biar s t x y) : Basic s t x := by
  intro _ _ a
  refine ⟨?_, h.left a⟩
  rintro ⟨_,e⟩
  exact left_ne_zero_of_mul_eq_one (h.inv _ _ e.symm)

lemma Basic.through_iff (g : Basic s t x) (h : Basic s w x)
    {p : spec K ⟶ U} (e : s.Through p) : t.Through p ↔ w.Through p := by
  obtain ⟨a,rfl⟩ := e
  rw [g a,h a]

lemma Basic.link (g : Basic s t x) (h : Basic s w x) (l : Link s w) :
    Nonempty (Link t w) :=
  Link.exists_of_through fun _ e => (g.through_iff h (l.through e)).mpr e

end Sheet
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
