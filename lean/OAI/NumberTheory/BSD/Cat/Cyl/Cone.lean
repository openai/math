module
public import OAI.NumberTheory.BSD.Cat.Gen.Core
import OAI.NumberTheory.BSD.Cat.SeedBounded
import OAI.NumberTheory.BSD.Cat.LinkCut

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun
open Obj

variable {C D : Stage} {X Y : C.Obj}

/-- A cut in F(X) whose intersection with the image of every cut on
X has length proportional to the length of that cut. -/
@[expose] public def UniformCut (F : AddFun C D) (c : ℝ) (k : (F.obj X).Cut) : Prop :=
  ∀ U : X.Cut, len (F.cut U ⊓ k) = len U * c

variable {F : AddFun C D} {c : ℝ}

namespace UniformCut

public theorem length {k : (F.obj X).Cut} (hk : F.UniformCut c k) :
    len k = X.vol * c := by
  simpa only [F.cut_top, top_inf_eq] using! hk ⊤

theorem eq [D.Strict] {k l : (F.obj X).Cut}
    (hk : F.UniformCut c k) (hl : F.UniformCut c l) (h : k ≤ l) : k = l :=
  eq_of_len_eq h (hk.length.trans hl.length.symm)

variable [F.Exact] {f : X ⟶ₒ Y}

public theorem comap {k : (F.obj Y).Cut}
    (hk : F.UniformCut c k) (hf : Function.Injective f) :
    F.UniformCut c ((F.map f).comap k) := by
  intro U
  rw [← Hom.len_map_of_injective (F.map_injective hf), Hom.map_inf_comap,
    ← F.cut_map, hk _, Hom.len_map_of_injective hf]

public theorem map {k : (F.obj X).Cut}
    (hk : F.UniformCut c k) (hf : Function.Surjective f) :
    F.UniformCut c ((F.map f).map k) := by
  intro U
  rw [inf_comm, ← Hom.map_inf_comap, inf_comm, ← F.cut_comap, Hom.len_map, gap_eq]
  conv => rhs; rw [← Hom.map_comap_of_surjective hf U, Hom.len_map, gap_eq, sub_mul]
  rw [hk _, ← F.cut_ker, inf_right_comm, ← F.cut_inf, hk _]

end UniformCut

/-- Natural family of uniform cuts. -/
public structure Cone (F : AddFun C D) (c : ℝ) where
  cut (X : C.Obj) : (F.obj X).Cut
  natural {X Y : C.Obj} (f : X ⟶ₒ Y) : (F.map f).map (cut X) ≤ cut Y
  uniform (X : C.Obj) : F.UniformCut c (cut X)

namespace Cone

variable [F.Exact] [D.Strict] (k : F.Cone c) {f : X ⟶ₒ Y}

public theorem comap (hf : Function.Injective f) :
    (F.map f).comap (k.cut Y) = k.cut X :=
  ((k.uniform X).eq ((k.uniform Y).comap hf) (Hom.map_le.mp (k.natural f))).symm

public theorem map (hf : Function.Surjective f) :
    (F.map f).map (k.cut X) = k.cut Y :=
  ((k.uniform X).map hf).eq (k.uniform Y) (k.natural f)

end Cone

open scoped AddSeed
variable {S : AddSeed} {M : S.Model C}

namespace LiftCone

/-- Subquotient presentation -/
structure Pres (M : S.Model C) (X : C.Obj) where
  x : S.Obj
  A : C.Obj
  i : A ⟶ₒ M.obj x
  f : A ⟶ₒ X
  mono : Function.Injective i
  epi : Function.Surjective f

def self (x : S.Obj) : Pres M (M.obj x) :=
  ⟨x,M.obj x,(M.obj x).id,(M.obj x).id,Function.injective_id,Function.surjective_id⟩

/-- A comparison of presentations of source and target along an arrow. -/
def Refines (p : Pres M X) (q : Pres M Y) (g : X ⟶ₒ Y) : Prop :=
  ∃ (w : p.x ⟶ₚ q.x) (a : p.A ⟶ₒ q.A),
    q.i ∘ₒ a = M.map w ∘ₒ p.i ∧ q.f ∘ₒ a = g ∘ₒ p.f

theorem joint (p : Pres M X) (q : Pres M Y) (g : X ⟶ₒ Y) :
    ∃ t : Pres M Y, Refines p t g ∧ Refines q t Y.id := by
  let i := (M.prodIso p.x q.x).symm.hom ∘ₒ
    (p.i ∘ₒ p.A.fst q.A).prod (q.i ∘ₒ p.A.snd q.A)
  have hi : Function.Injective i :=
    fun _ _ e =>
      let e' := (M.prodIso p.x q.x).symm.injective e
      Prod.ext (p.mono (congrArg Prod.fst e')) (q.mono (congrArg Prod.snd e'))
  let f := (g ∘ₒ p.f ∘ₒ p.A.fst q.A) + (q.f ∘ₒ p.A.snd q.A)
  have hf (z : q.A) : f (p.A.inr q.A z) = q.f z := by simp [f]
  have he : Function.Surjective f := by
    intro y
    obtain ⟨z,rfl⟩ := q.epi y
    exact ⟨_,hf z⟩
  refine ⟨⟨_,_,i,f,hi,he⟩, ⟨S.inl _ _,p.A.inl q.A,?_,?_⟩,
    ⟨S.inr _ _,p.A.inr q.A,?_,Hom.ext hf⟩⟩
  · ext; simp [i,M.prodIso_symm_apply]
  · ext; simp [f]
  · ext; simp [i,M.prodIso_symm_apply]

variable (K : ∀ x, (F.obj (M.obj x)).Cut)
variable (h : ∀ {x y : S.Obj} (w : x ⟶ₚ y), (F.map (M.map w)).map (K x) ≤ K y)

def lift (p : Pres M X) : (F.obj X).Cut :=
  (F.map p.f).map ((F.map p.i).comap (K p.x))

theorem lift_self (x) : lift K (self x) = K x := by
  unfold lift self
  simp only [F.map_id, Hom.id_comap, Hom.id_map]

include h in
theorem lift_le {p : Pres M X} {q : Pres M Y} {g : X ⟶ₒ Y} (r : Refines p q g) :
    (F.map g).map (lift K p) ≤ lift K q := by
  obtain ⟨w,a,hi,hf⟩ := r
  unfold lift
  rw [← Hom.comp_map, ← F.map_comp, ← hf, F.map_comp, Hom.comp_map]
  apply Hom.map_mono
  apply ((F.map a).gc _ _).mpr
  rw [← Hom.comp_comap, ← F.map_comp, hi, F.map_comp, Hom.comp_comap]
  exact (F.map p.i).comap_mono (Hom.map_le.mp (h w))

variable [F.Exact] (hu : ∀ x, F.UniformCut c (K x))
include hu

theorem uniform (p : Pres M X) : F.UniformCut c (lift K p) :=
  ((hu p.x).comap p.mono).map p.epi

variable [D.Strict]
include h

theorem natural (p : Pres M X) (q : Pres M Y) (g : X ⟶ₒ Y) :
    (F.map g).map (lift K p) ≤ lift K q := by
  obtain ⟨t,hp,hq⟩ := joint p q g
  have e := lift_le K h hq
  rw [F.map_id, Hom.id_map] at e
  rw [(uniform K hu q).eq (uniform K hu t) e]
  exact lift_le K h hp

end LiftCone

open LiftCone in
public theorem Cone.extend [F.Exact] [D.Strict] (hg : M.Generates)
    (K : ∀ x, (F.obj (M.obj x)).Cut)
    (h : ∀ {x y : S.Obj} (w : x ⟶ₚ y), (F.map (M.map w)).map (K x) ≤ K y)
    (hu : ∀ x, F.UniformCut c (K x)) :
    ∃ k : F.Cone c, ∀ x, k.cut (M.obj x) = K x := by
  have ex (X : C.Obj) : Nonempty (Pres M X) := by
    obtain ⟨x,A,i,f,hi,hf⟩ := hg.span X
    exact ⟨⟨x,A,i,f,hi,hf⟩⟩
  let p (X : C.Obj) := Classical.choice (ex X)
  refine ⟨⟨fun X => lift K (p X), fun g => LiftCone.natural K h hu _ _ g,
    fun X => LiftCone.uniform K hu (p X)⟩, fun x => ?_⟩
  have e := LiftCone.natural K h hu (p _) (self x) (M.obj x).id
  rw [F.map_id, Hom.id_map, lift_self] at e
  exact (LiftCone.uniform K hu (p _)).eq (hu x) e

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
