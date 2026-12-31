module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.Fiber

/-! # Filtered quasi-isomorphism gives filtered homotopy equivalence -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx

variable {K : Type} [Field K] (A B : FCx K)

def Z (i) := (A.d i).ker

def Acyclic : Prop :=
  (∀ x, A.d 0 x = 0 → x = 0) ∧
  ∀ i p x, x ∈ (A.flag (i+1)).F p → A.d (i+1) x = 0 →
    ∃ t ∈ (A.flag i).F p, A.d i t = x

lemma nullStep (e : A.Acyclic) :
    ∃ h : A.Step A, ∀ i x, h.prev i x + h.h i (A.d i x) = x := by
  choose p mp rp using fun i => (A.flag i).project (A.Z i)
  let q i := (A.Z i).subtype ∘ₗ p i
  have pq i x (hx : A.d i x = 0) : q i x = x := congrArg Subtype.val (rp i ⟨x, hx⟩)
  let b i := LinearMap.codRestrict (A.Z (i+1)) (A.d i) (A.d_d i)
  choose s ms rs using fun i =>
    (A.flag i).splitting ((A.flag (i+1)).sub _) (b i) (fun _ _ h => A.d_flag i h)
      (fun n y h => by
        obtain ⟨t,ht,r⟩ := e.2 i n y.val h y.2
        exact ⟨t,ht,Subtype.ext r⟩)
  let h : A.Step A :=
    ⟨fun i => (LinearMap.id - q i) ∘ₗ s i ∘ₗ p (i+1),
     fun i n x hx =>
       let m := ms i (mp (i+1) hx)
       ((A.flag i).F n).sub_mem m (mp i m)⟩
  have dh i x : A.d i (h.h i x) = q (i+1) x := by
    change A.d i (s i (p _ x) - q i _) = _
    rw [map_sub, show A.d i (q i _) = 0 from (p i _).2, sub_zero]
    exact congrArg Subtype.val (rs i _)
  have prev i x : h.prev i x = q i x := by
    cases i with
    | zero => exact (e.1 _ (p 0 _).2).symm
    | succ i => exact dh ..
  refine ⟨h, fun i x => ?_⟩
  let y := s i (p (i+1) (A.d i x))
  have d : A.d i y = A.d i x :=
    (congrArg Subtype.val (rs i _)).trans (pq _ _ (A.d_d ..))
  have eq := pq i (x-y) (by rw [map_sub, d, sub_self])
  rw [map_sub] at eq
  rw [prev]
  change q i x + (y - q i y) = x
  rw [← add_sub_assoc, ← sub_add_eq_add_sub ..]
  rw [eq, sub_add_cancel]

def shiftX : GMod K where
  V i := A.cx.shift.X i
  module
    | 0 => inferInstanceAs (Module K PUnit)
    | i+1 => (A.X.module i)

def shiftD : (i : ℕ) → A.shiftX i →ₗ[K] A.X i
  | 0 => 0
  | i+1 => -A.d i

def shiftF : (i : ℕ) → FinFil K (A.shiftX i)
  | 0 => FinFil.trivial _ _
  | i+1 => A.flag i

variable {A B}

def cone (f : A.Hom B) : FCx K where
  X := {V := fun i => A.X i × B.shiftX i}
  flag i := (A.flag i).prod (B.shiftF i)
  d i := (A.d i ∘ₗ LinearMap.fst ..).prod
    ((B.shiftD i ∘ₗ LinearMap.snd ..) + f.f i ∘ₗ LinearMap.fst ..)
  d_d i z := Prod.ext (A.d_d ..) (by
    change -(B.d _ (B.shiftD i z.2 + f.f i z.1)) + f.f _ (A.d _ z.1) = 0
    have h : B.d _ (B.shiftD i z.2) = 0 := by
      cases i with
      | zero => exact map_zero _
      | succ i => change B.d _ (-(B.d i _)) = 0; erw [map_neg, B.d_d, neg_zero]
    rw [map_add, h, zero_add, f.comm, neg_add_cancel])
  d_flag i p z hz := ⟨A.d_flag i hz.1, ((B.flag i).F p).add_mem
    (by cases i with
        | zero => exact Submodule.zero_mem _
        | succ i => exact Submodule.neg_mem _ (B.d_flag i hz.2))
    (f.flag i hz.1)⟩

variable {f : A.Hom B}

lemma cones (k : f.Good) : (cone f).Acyclic := by
  constructor
  · intro z hz
    let x : A.cx.X 0 := z.1
    have hx : A.cx.d 0 x = 0 := congrArg Prod.fst hz
    have hf : f.cx.f 0 x = 0 := (zero_add _).symm.trans (congrArg Prod.snd hz)
    refine Prod.ext (A.cx.eq_zero_of_cls (hx := hx) ?_) (Subsingleton.elim (α := PUnit) _ _)
    apply (k.cx 0).1
    erw [map_zero, Cx.Hom.H_cls]
    exact (B.cx.cls_congr hf).trans B.cx.cls_zero
  intro i p z hz hd
  let D := (f.fil p).fiber
  let x : D.X (i+1) := (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
  have hx : D.d (i+1) x = 0 :=
    Prod.ext (Subtype.ext (congrArg Prod.fst hd)) (Subtype.ext (congrArg Prod.snd hd))
  obtain ⟨y, hy⟩ := D.exact_of_cls (((f.fil p).qi_fiber.mp (k p)) _ |>.allEq (D.cls _ hx) 0)
  have h1 := congrArg Subtype.val (congrArg Prod.fst hy)
  have h2 := congrArg Subtype.val (congrArg Prod.snd hy)
  cases i with
  | zero => exact ⟨(y.1.val, 0), ⟨y.1.2, Submodule.zero_mem _⟩, Prod.ext h1 h2⟩
  | succ i => exact ⟨(y.1.val, y.2.val), ⟨y.1.2, y.2.2⟩, Prod.ext h1 h2⟩

public lemma Hom.Good.he (k : f.Good) : f.HE := by
  let C := cone f
  obtain ⟨h, eh⟩ := C.nullStep (cones k)
  have r i (y : B.X i) :
      C.d i (h.h i (0,y)) + -h.h (i+1) (0,B.d i y) = (0,y) := by
    let t : C.X (i+1+1) := (0,B.d i y)
    have hd : C.d (i+1) (0,y) = -t :=
      Prod.ext (by change A.d _ 0 = -0; simp)
        (by change -(B.d i y) + f.f _ 0 = -(B.d i y); simp)
    have t := eh (i+1) (0,y)
    rw [hd, map_neg] at t
    exact t
  let g : B.Hom A := {
    f i := LinearMap.fst .. ∘ₗ h.h i ∘ₗ LinearMap.inr ..
    flag i p y hy := (h.flag i (x := (0,y)) ⟨Submodule.zero_mem _, hy⟩).1
    comm i y := add_neg_eq_zero.mp (congrArg Prod.fst (r i y))
  }
  let u : A.Step A :=
    ⟨fun i => LinearMap.fst .. ∘ₗ h.h i ∘ₗ LinearMap.inl ..,
     fun i _ x hx => (h.flag i (x := (x,0)) ⟨hx, Submodule.zero_mem _⟩).1⟩
  let v : B.Step B :=
    ⟨fun i => -(LinearMap.snd .. ∘ₗ h.h (i+1) ∘ₗ LinearMap.inr ..),
     fun i p y hy => ((B.flag i).F p).neg_mem
       (h.flag (i+1) (x := (0,y)) ⟨Submodule.zero_mem _, hy⟩).2⟩
  refine ⟨g,u,v,?_,?_⟩
  · intro i x
    have t := eh i (x,0)
    let a : C.X (i+1) := (A.d i x,0)
    let b : C.X (i+1) := (0,f.f i x)
    have hd : C.d i (x,0) = a + b :=
      Prod.ext (add_zero _).symm
        (by change B.shiftD i 0 + f.f _ x = 0 + f.f _ x; rw [map_zero])
    have ep : u.prev i x = (h.prev i (x,0)).1 := by cases i <;> rfl
    rw [hd, map_add, ← add_assoc] at t
    rw [ep]
    exact eq_sub_of_add_eq (congrArg Prod.fst t)
  · intro i y
    have ep : v.prev i y = B.shiftD i (h.h i (0,y)).2 := by
      cases i with
      | zero => rfl
      | succ i => exact map_neg (B.d _) _
    rw [ep]
    apply eq_sub_of_add_eq
    rw [add_right_comm]
    exact congrArg Prod.snd (r i y)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx
