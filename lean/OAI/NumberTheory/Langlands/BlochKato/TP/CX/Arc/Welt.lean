module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DCBasic

/-!
# Cocycles with a primitive after cap restriction (TP END)

The primitive-witness calculus we use in lieu of two-lowerings PP lifting.
A class killed after restriction admits a welt representative: cocycle
together with a chosen primitive on restriction. If moreover the class
dies downstairs we can take the **difference** of two primitives there,
a section measuring the miss. Through a cap-reflected global inclusion,
lifting this section kills the class. Using concentration in degree zero
and comparing across many quotient maps gives a wipe criterion below.
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open scoped DC

structure Welt (R : Type) [Ring R] where
  body : DC R
  cap : DC R
  cut : body ⟶d cap

namespace Welt

variable {R : Type} [Ring R]

@[ext (iff := false)]
structure Map (A B : Welt R) where
  body : A.body ⟶d B.body
  cap : A.cap ⟶d B.cap
  comm (x) : B.cut.f (body.f x) = cap.f (A.cut.f x)

variable {A B C D : Welt R}

def Map.comp (g : Map B C) (f : Map A B) : Map A C where
  body := g.body.comp f.body
  cap := g.cap.comp f.cap
  comm x := by simp [Map.comm]

abbrev H (A : Welt R) := (A.body.H 1 : Type)

abbrev Map.H (f : Map A B) : A.H →ₗ[R] B.H := f.body.H 1

/-- Residues with a chosen cap primitive. -/
def Z (A : Welt R) : Submodule R (A.body.cycles 1 × A.cap.part 0) where
  carrier := {p | A.cut.f p.1 = A.cap.d p.2}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq] at *
    simp [hp, hq]
  smul_mem' c p hp := by
    simp only [Set.mem_ofPred_eq] at *
    simp [hp]

def cls (A : Welt R) : A.Z →ₗ[R] A.H :=
  (A.body.mkH 1).comp ((LinearMap.fst ..).comp A.Z.subtype)

private theorem pre {X : DC R} {z : X.cycles 1} (h : X.mkH 1 z = 0) :
    ∃ y : X.part 0, X.d y = z := by
  rw [X.mkH_eq_zero, DC.mem_boundaries] at h
  obtain ⟨y,hy⟩ := h
  refine ⟨⟨X.p 0 y,X.pp_self ..⟩, ?_⟩
  exact (X.dp 0 y).trans (hy ▸ z.2.1)

theorem surjective (h : A.cap.Van 1) : Surjective A.cls := by
  intro x
  obtain ⟨z,rfl⟩ := A.body.mkH_surjective _ x
  obtain ⟨y,hy⟩ := pre (z := A.cut.cycles 1 z) (h.elim ..)
  exact ⟨⟨(z,y),hy.symm⟩,rfl⟩

def Map.push (f : Map A B) : A.Z →ₗ[R] B.Z :=
  ((f.body.cycles 1).prodMap (f.cap.part 0)).restrict <| by
    intro x hx
    change A.cut.f x.1 = _ at hx
    change B.cut.f (f.body.f x.1) = B.cap.d (f.cap.f x.2)
    rw [f.comm, hx, f.cap.d_f]

theorem Map.push_cls (f : Map A B) (z) :
    B.cls (f.push z) = f.H (A.cls z) :=
  (f.body.H_mkH 1 z.val.1).symm

theorem Map.push_comp (g : Map B C) (f : Map A B) (z) :
    g.push (f.push z) = (g.comp f).push z := rfl

abbrev Sec (A : Welt R) := (A.cap.cycles 0 : Type)
abbrev Map.sec (f : Map A B) : A.Sec →ₗ[R] B.Sec := f.cap.cycles 0

def Measures (z : A.Z) (s : A.Sec) : Prop :=
  ∃ y : A.body.part 0, A.body.d y = z.val.1 ∧ A.cut.f y - z.val.2 = s

theorem measure (z : A.Z) (h : A.cls z = 0) : ∃ s, Measures z s := by
  obtain ⟨y,hy⟩ := pre (z := z.val.1) h
  refine ⟨⟨_,?_⟩,y,hy,rfl⟩
  refine DC.mem_cycles.mpr ⟨?_, ?_⟩
  · rw [map_sub, A.cut.homog y.2, show A.cap.p 0 z.val.2 = _ from z.val.2.2]
  · rw [map_sub, A.cut.d_f, hy]
    exact sub_eq_zero.mpr z.2

theorem Measures.push {z : A.Z} {s : A.Sec} (h : Measures z s) (f : Map A B) :
    Measures (f.push z) (f.sec s) := by
  obtain ⟨y,e,g⟩ := h
  refine ⟨f.body.part 0 y, ?_, ?_⟩
  · exact (f.body.d_f y).trans (congrArg _ e)
  · change B.cut.f (f.body.f y) - f.cap.f z.val.2 = f.cap.f s
    rw [f.comm, ← map_sub, g]

theorem Measures.scale {z : A.Z} {s : A.Sec} (h : Measures z s) (n : ℕ) :
    Measures (n • z) (n • s) := by
  obtain ⟨y,e,g⟩ := h
  refine ⟨n • y, ?_, ?_⟩
  · change A.body.d (n • y.val) = _
    rw [map_nsmul, e]
    rfl
  · change A.cut.f (n • y.val) - n • z.val.2.val = n • s.val
    rw [map_nsmul, ← smul_sub, g]

theorem Measures.unique {z : A.Z} {s t : A.Sec} (hs : Measures z s) (ht : Measures z t)
    (ha : Subsingleton (A.body.cycles 0)) : s = t := by
  obtain ⟨y,e,g⟩ := hs
  obtain ⟨y',e',g'⟩ := ht
  have hm : (y:A.body) - y' ∈ A.body.cycles 0 :=
    ⟨(y-y').2, LinearMap.mem_ker.mpr (by rw [map_sub,e,e',sub_self])⟩
  have hz : (y:A.body) - y' = 0 := congrArg Subtype.val (ha.elim ⟨_,hm⟩ 0)
  have : y = y' := Subtype.ext (sub_eq_zero.mp hz)
  subst y'
  exact Subtype.ext (g.symm.trans g')

structure Map.Pull (f : Map A B) : Prop where
  mono : Injective f.body.f
  pull (x : B.body) : B.cut.f x ∈ f.cap.f.range → x ∈ f.body.f.range


theorem Measures.pull {f : Map A B} {z : A.Z} {s : B.Sec} (h : Measures (f.push z) s)
    (hf : f.Pull) (hs : (s:B.cap) ∈ f.cap.f.range) : A.cls z = 0 := by
  obtain ⟨y,e,g⟩ := h
  obtain ⟨w,hw⟩ := hf.pull y <| by
    rw [sub_eq_iff_eq_add.mp g]
    exact f.cap.f.range.add_mem hs ⟨_, rfl⟩
  change A.body.mkH 1 z.val.1 = 0
  rw [A.body.mkH_eq_zero, DC.mem_boundaries]
  refine ⟨w,hf.mono ?_⟩
  rw [← f.body.d_f,hw]
  exact e

/--
END leg wipe criterion at a finite stage.

A negatively-modified class (body A) restores along f to the low cutoff B and
along g to the queried cutoff C; both restore to the ordinary O. There's a
family of second probes via auxiliary legs. If the class dies in B and under
each probe, then, given a divisibility criterion on the low **costalk
sections**, it dies in C up to a scalar.
-/
theorem wipe {ι : Type} {T U : ι → Welt R} {O : Welt R}
    (f : Map A B) (g : Map A C) (b : Map B O) (c : Map C O)
    (j : ∀ i, Map A (T i)) (l : ∀ i, Map (T i) (U i)) (s : ∀ i, Map O (U i))
    (n : ℕ)
    (square : b.comp f = c.comp g)
    (probe : ∀ i, (s i).comp (b.comp f) = (l i).comp (j i))
    (hot : A.cap.Van 1)
    (cold : ∀ i, Subsingleton ((U i).body.cycles 0))
    (pull : c.Pull)
    (divide : ∀ r : B.Sec, (∀ i, (s i).sec (b.sec r) ∈ (l i).sec.range) →
      n • (b.sec r).val ∈ c.cap.f.range)
    (x : A.H) (hx : f.H x = 0) (hy : ∀ i, (j i).H x = 0) :
    n • g.H x = 0 := by
  obtain ⟨z,rfl⟩ := surjective hot x
  obtain ⟨r,hr⟩ := measure (f.push z) ((f.push_cls _).trans hx)
  have hr' := hr.push b
  have leg := divide r <| by
    intro i
    obtain ⟨u,hu⟩ := measure ((j i).push z) (((j i).push_cls _).trans (hy i))
    refine ⟨u,(hu.push (l i)).unique ?_ (cold i)⟩
    rw [Map.push_comp, ← probe, ← Map.push_comp, ← Map.push_comp]
    exact hr'.push _
  rw [← g.push_cls, ← map_nsmul]
  rw [Map.push_comp,square,← Map.push_comp] at hr'
  have hm := hr'.scale n
  rw [← map_nsmul] at hm
  exact hm.pull pull leg

/-- Shared cocycle and cap witnesses as used in the finite-level V test. -/
def Across (f : Map A C) (g : Map B C) (x : A.H) (y : B.H) : Prop :=
  ∃ z w, A.cls z = x ∧ B.cls w = y ∧ f.push z = g.push w

theorem across_diag (f : Map A C) (g : Map B C) (h : Map D A) (k : Map D B)
    (square : f.comp h = g.comp k) (hot : D.cap.Van 1) (x : D.H) :
    Across f g (h.H x) (k.H x) := by
  obtain ⟨z,rfl⟩ := surjective hot x
  exact ⟨_, _, h.push_cls z, k.push_cls z, by rw [Map.push_comp, Map.push_comp,square]⟩

theorem across_sum {ι : Type} [Fintype ι]
    {f : Map A C} {g : Map B C} {x : ι → A.H} {y : ι → B.H} (h : ∀ i, Across f g (x i) (y i)) :
    Across f g (∑ i, x i) (∑ i, y i) := by
  choose z w hx hy he using h
  exact ⟨∑ i, z i, ∑ i, w i, by simp [map_sum, hx], by simp [map_sum, hy], by simp [map_sum, he]⟩

end Welt

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
