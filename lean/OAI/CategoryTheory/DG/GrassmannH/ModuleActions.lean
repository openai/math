import OAI.CategoryTheory.DG.Grassmann.ModuleActions
import OAI.CategoryTheory.DG.GrassmannH.HomogeneousMaps

/-!
An invertible degree-zero class acts bijectively on module cohomology.
-/

/-! ## Acting in cohomology -/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG
open Function

abbrev GrassmannFiberH {A : DG.DGCat} (M : DGModule A) (a : A.Obj) := GrassmannH (M.C a)

namespace GrassmannH
open Grassmann (Symmetry transform coeff)

variable {X Y : Cochain}

lemma pure_zero_iff (x : GrassmannH X) :
    IsPure 0 x ↔ ∀ t, transform t x = x := by
  constructor
  · intro h t
    rw [← h.rest]
    exact Grassmann.transform_invariant h.1 rfl _
  · intro h
    rw [← Grassmann.invariant_monomial h]
    exact pure_spec (Grassmann.invariant_mem h)

lemma pure_iff_of_inj {f : GrassmannH X → GrassmannH Y} (hf : Injective f)
    (turn_f : ∀ t x, transform t (f x) = f (transform t x))
    (x : GrassmannH X) :
    IsPure 0 (f x) ↔ IsPure 0 x := by
  simp_rw [pure_zero_iff, turn_f, hf.eq_iff]

variable {A B C D : DG.DGCat} {a b c : A.Obj} {i j k : B.Obj}
  {M N : DGModule A} {r s : Degree}

def act (M : DGModule A) (x : GrassmannHomH A a b) (m : GrassmannFiberH M a) :
    GrassmannFiberH M b :=
  post (M.act a b) x m

lemma Represents.act {x : GrassmannHom A a b} {m : GrassmannFiber M a}
    {y : GrassmannHomH A a b} {n : GrassmannFiberH M a}
    (hx : Represents x y) (hm : Represents m n) :
    Represents (Grassmann.act M x m) (GrassmannH.act M y n) :=
  hx.bi hm (M.act a b)

@[fun_prop] lemma evenLinear_act_left (m : GrassmannFiberH M a) :
    EvenLinear (fun x : GrassmannHomH A a b => GrassmannH.act M x m) := evenLinear_post_left ..

lemma transform_act (x : GrassmannHomH A a b) (m : GrassmannFiberH M a) (t : Symmetry) :
    transform t (GrassmannH.act M x m) = GrassmannH.act M (transform t x) (transform t m) :=
  transform_post ..

lemma act_ident (m : GrassmannFiberH M a) :
    GrassmannH.act M (GrassmannH.ident A a) m = m := by
  apply ((represents_one (Morita.IndexedCategory.ofCategory A) a).act (represents_rep m)).unique
  rw [Grassmann.act_ident]
  exact represents_rep m

lemma act_mul (y : GrassmannHomH A b c) (x : GrassmannHomH A a b) (m : GrassmannFiberH M a) :
    GrassmannH.act M (y ⋄ₕ x) m = GrassmannH.act M y (GrassmannH.act M x m) := by
  apply (((represents_rep y).mul (A := Morita.IndexedCategory.ofCategory A) (represents_rep x)).act
      (represents_rep m)).unique
  rw [Grassmann.act_mul]
  exact (represents_rep y).act ((represents_rep x).act (represents_rep m))

lemma act_restrict (F : A ⟶ B) (R : DGModule B) (x : GrassmannHomH A a b) (m) :
    GrassmannH.act (DGModule.restrict F R) x m = GrassmannH.act R (GrassmannH.via F x) m := by
  apply ((represents_rep x).act (M := DGModule.restrict F R) (represents_rep m)).unique
  rw [Grassmann.act_restrict]
  exact ((represents_rep x).via F).act (represents_rep m)

def send (f : M ⟶ N) (a : A.Obj) (m : GrassmannFiberH M a) : GrassmannFiberH N a :=
  arrow ((DGModule.ev a).map f) m

lemma Represents.send {m : GrassmannFiber M a} {n : GrassmannFiberH M a} (h : Represents m n)
    (f : M ⟶ N) :
    Represents (Grassmann.send f a m) (GrassmannH.send f a n) :=
  h.map _

lemma send_act (f : M ⟶ N) (x : GrassmannHomH A a b) (m : GrassmannFiberH M a) :
    GrassmannH.send f b (GrassmannH.act M x m) = GrassmannH.act N x (GrassmannH.send f a m) := by
  apply (((represents_rep x).act (represents_rep m)).send f).unique
  rw [Grassmann.send_act]
  exact (represents_rep x).act ((represents_rep m).send f)

lemma send_over_act {F : A ⟶ B} {R : DGModule B} (f : M ⟶ DGModule.restrict F R)
    (x : GrassmannHomH A a b) (m : GrassmannFiberH M a) :
    GrassmannH.send f b (GrassmannH.act M x m) = GrassmannH.act R (GrassmannH.via F x)
      (GrassmannH.send f a m) := by
  rw [GrassmannH.send_act, GrassmannH.act_restrict]

def tensorHom (x : GrassmannHomH A a b) (y : GrassmannHomH B i j) :
    GrassmannHomH (A ⊗ B) (a, i) (b, j) :=
  GrassmannH.pair x y

lemma tensorHom_ident (a : A.Obj) (i : B.Obj) :
    GrassmannH.tensorHom (GrassmannH.ident A a) (GrassmannH.ident B i) = GrassmannH.ident (A ⊗ B)
      (a, i) :=
  pair_one (A := Morita.IndexedCategory.ofCategory A) (B := Morita.IndexedCategory.ofCategory B) a i

lemma tensorHom_mul (x : GrassmannHomH A b c) (y : GrassmannHomH B j k)
    (u : GrassmannHomH A a b) (v : GrassmannHomH B i j) :
    GrassmannH.tensorHom x y ⋄ₕ GrassmannH.tensorHom u v = GrassmannH.tensorHom (x ⋄ₕ u) (y ⋄ₕ v) :=
  mul_pair x y u v

lemma via_tensorHom (f : A ⟶ C) (g : B ⟶ D) (x : GrassmannHomH A a b) (y : GrassmannHomH B i j) :
    GrassmannH.via (f ⊗ₘ g) (GrassmannH.tensorHom x y) = GrassmannH.tensorHom (GrassmannH.via f x)
      (GrassmannH.via g y) :=
  arrow_tensorHom (Grassmann.viaHom f a b) (Grassmann.viaHom g i j) x y

lemma transform_tensorHom (t : Symmetry) (x : GrassmannHomH A a b) (y : GrassmannHomH B i j) :
    transform t (GrassmannH.tensorHom x y) = GrassmannH.tensorHom (transform t x) (transform t y) :=
  GrassmannH.transform_pair ..

section Portable

variable {I : Type} {S : Morita.IndexedCategory I} {u v w : I} {x : S.grassmannHom u v}

structure IsInvertibleClass (x : S.grassmannHom u v) : Prop where
  pure : IsPure 0 x
  inv : ∃ y : S.grassmannHom v u, x ⋄ₕ y = one S v ∧ y ⋄ₕ x = one S u

lemma IsInvertibleClass.post (h : IsInvertibleClass x) (w : I) :
    Bijective (fun z : S.grassmannHom w u => x ⋄ₕ z) := by
  obtain ⟨y, h₁, h₂⟩ := h.inv
  apply bijective_iff_has_inverse.mpr
  exact ⟨(y ⋄ₕ ·), fun _ => by dsimp only; rw [← GrassmannH.mul_assoc,h₂,one_mul],
    fun _ => by dsimp only; rw [← GrassmannH.mul_assoc,h₁,one_mul]⟩

lemma IsInvertibleClass.pre (h : IsInvertibleClass x) (w : I) :
    Bijective (fun z : S.grassmannHom v w => z ⋄ₕ x) := by
  obtain ⟨y, h₁, h₂⟩ := h.inv
  apply bijective_iff_has_inverse.mpr
  exact ⟨(· ⋄ₕ y), fun _ => by dsimp only; rw [GrassmannH.mul_assoc,h₁,mul_one],
    fun _ => by dsimp only; rw [GrassmannH.mul_assoc,h₂,mul_one]⟩

lemma invertibleClass_of_post (plain : IsPure 0 x)
    (h : ∀ w, Bijective (fun z : S.grassmannHom w u => x ⋄ₕ z)) :
    IsInvertibleClass x := by
  obtain ⟨y, r⟩ := (h v).surjective (one S v)
  dsimp only at r
  exact ⟨plain, y, r, (h u).injective (by rw [← GrassmannH.mul_assoc, r, one_mul, mul_one])⟩

lemma invertibleClass_of_pre (plain : IsPure 0 x)
    (h : ∀ w, Bijective (fun z : S.grassmannHom v w => z ⋄ₕ x)) :
    IsInvertibleClass x := by
  obtain ⟨y, r⟩ := (h u).surjective (one S u)
  dsimp only at r
  exact ⟨plain, y, (h v).injective (by rw [GrassmannH.mul_assoc, r, mul_one, one_mul]), r⟩

lemma transform_mul (t : Symmetry) (y : S.grassmannHom v w) (x : S.grassmannHom u v) :
    transform t (y ⋄ₕ x) = (transform t y) ⋄ₕ (transform t x) :=
  transform_post ..

lemma IsInvertibleClass.inverse (h : IsInvertibleClass x) :
    ∃ y : S.grassmannHom v u, IsInvertibleClass y ∧ x ⋄ₕ y = one S v ∧ y ⋄ₕ x = one S u := by
  obtain ⟨y, r, l⟩ := h.inv
  refine ⟨y, ⟨?_, x, l, r⟩, r, l⟩
  have hy : IsPure 0 (x ⋄ₕ y) := r.symm ▸ one_pure v
  exact (pure_iff_of_inj (h.post v).injective
    (fun t z => by rw [GrassmannH.transform_mul,(pure_zero_iff _).mp h.pure t]) y).mp hy

lemma invertibleClass_one (u : I) : IsInvertibleClass (one S u) :=
  ⟨one_pure _, one S u, one_mul _, one_mul _⟩

lemma IsInvertibleClass.mul {y : S.grassmannHom v w} (hy : IsInvertibleClass y)
    (hx : IsInvertibleClass x) :
    IsInvertibleClass (y ⋄ₕ x) := by
  refine invertibleClass_of_post (by simpa using hy.pure.mul hx.pure) fun z => ?_
  simp_rw [GrassmannH.mul_assoc]
  exact (hy.post z).comp (hx.post z)

lemma coeff_mul_of_pure {y : S.grassmannHom v w} (hy : IsPure 0 y) (x : S.grassmannHom u v) :
    coeff ∅ (y ⋄ₕ x) = coeff ∅ y ⋄ coeff ∅ x := by
  rw [GrassmannH.mul, show post _ y x = _ from
    ((congrArg (post _ · x) hy.rest.symm).trans (post_pure_left _ hy.1 x))]
  rfl

lemma IsInvertibleClass.toHIso (h : IsInvertibleClass x) :
    ∃ e : Morita.CohomologyIso S u v, e.val = coeff ∅ x := by
  obtain ⟨y, hy, r, l⟩ := h.inverse
  exact ⟨⟨_, h.pure.1, _, hy.pure.1, by
    rw [Morita.AreInverses, ← coeff_mul_of_pure h.pure y, ← coeff_mul_of_pure hy.pure x, r, l]
    exact ⟨coeff_pure_zero (S.one_degree _), coeff_pure_zero (S.one_degree _)⟩⟩, rfl⟩

lemma IsInvertibleClass.invH (h : IsInvertibleClass x) :
    Morita.IsInvertible (coeff ∅ x) := by
  obtain ⟨e, ee⟩ := h.toHIso
  rw [← ee]; exact ⟨_, e.inverse_laws⟩

lemma invertibleClass_pure_iff {p : S.cohomHom u v} (g : Morita.Homogeneous 0 p) :
    IsInvertibleClass (GrassmannH.pure p : S.grassmannHom u v) ↔ Morita.IsInvertible p := by
  refine ⟨fun h => coeff_pure_zero g ▸ h.invH, ?_⟩
  rintro ⟨q, r, l⟩
  refine invertibleClass_of_post (pure_spec g) (fun w => ?_)
  simp_rw [GrassmannH.mul, post_pure_left (S.compPair w u v) g]
  apply (map_bij _).mpr
  change Bijective (fun z : S.cohomHom w u => p ⋄ z)
  apply bijective_iff_has_inverse.mpr
  exact ⟨(q ⋄ ·),fun _ => by dsimp only; rw [← Morita.cohomComp_assoc,l,Morita.id_cohomComp],
    fun _ => by dsimp only; rw [← Morita.cohomComp_assoc,r,Morita.id_cohomComp]⟩

lemma invertibleClass_of_isomorphism (e : Morita.CohomologyIso S u v) :
    IsInvertibleClass (GrassmannH.pure e.val : S.grassmannHom u v) :=
  (invertibleClass_pure_iff e.degree).mpr ⟨_, e.inverse_laws⟩

end Portable

lemma IsInvertibleClass.via {x : GrassmannHomH A a b} (hx : IsInvertibleClass x) (F : A ⟶ B) :
    IsInvertibleClass (GrassmannH.via F x) := by
  obtain ⟨y, r, l⟩ := hx.inv
  exact ⟨hx.pure.via _, GrassmannH.via F y,
    by rw [← GrassmannH.via_mul, r]; exact GrassmannH.via_ident ..,
    by rw [← GrassmannH.via_mul, l]; exact GrassmannH.via_ident ..⟩

lemma IsInvertibleClass.act_bij {x : GrassmannHomH A a b} (hx : IsInvertibleClass x)
    (M : DGModule A) :
    Bijective (GrassmannH.act M x) := by
  obtain ⟨y, r, l⟩ := hx.inv
  apply bijective_iff_has_inverse.mpr
  exact ⟨GrassmannH.act M y,fun _ => by rw [← GrassmannH.act_mul,l]; exact GrassmannH.act_ident _,
    fun _ => by rw [← GrassmannH.act_mul,r]; exact GrassmannH.act_ident _⟩

lemma IsInvertibleClass.tensorHom {x : GrassmannHomH A a b} {y : GrassmannHomH B i j}
    (hx : IsInvertibleClass x) (hy : IsInvertibleClass y) :
    IsInvertibleClass (GrassmannH.tensorHom x y) := by
  obtain ⟨x', rx, lx⟩ := hx.inv
  obtain ⟨y', ry, ly⟩ := hy.inv
  refine ⟨?_, GrassmannH.tensorHom x' y', ?_, ?_⟩
  · unfold GrassmannH.tensorHom
    simpa using hx.pure.pair hy.pure
  · rw [tensorHom_mul, rx, ry]
    exact tensorHom_ident ..
  · rw [tensorHom_mul, lx, ly]
    exact tensorHom_ident ..

end GrassmannH

end

end OAI.CategoryTheory.DG
