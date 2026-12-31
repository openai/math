module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FTensor

/-! # Filtered cohomology of a filtered complex -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx

variable {K : Type} [Field K] (A B C : FCx K) {i j n : ℕ}

def lin : LinCx K where
  cx := A.cx
  mul r := {
    f i := ((r • LinearMap.id) : A.X i →ₗ[K] A.X i).toAddMonoidHom
    comm i x := by change A.X i at x; exact (A.d i).map_smul r x
  }
  add_mul r s := by ext i x; change A.X i at x; exact add_smul r s (x : A.X i)
  one_mul := by ext i x; change A.X i at x; exact one_smul K (x : A.X i)
  mul_mul r s := by ext i x; change A.X i at x; exact mul_smul r s (x : A.X i)

def H : GMod K := A.lin.H

def cl (x : A.X i) (hx : A.d i x = 0) : A.H i := A.cx.cls x hx

def cycles (i) := (A.d i).ker

def quotient (i) : A.cycles i →ₗ[K] A.H i where
  toFun x := A.cl x.val x.2
  map_add' x y := map_add (A.cx.π i) ⟨_,x.2⟩ ⟨_,y.2⟩
  map_smul' _ _ := rfl

lemma surj (i) : Function.Surjective (A.quotient i) := by
  intro y
  change A.cx.H i at y
  induction y using Cx.induction with
  | cls x hx => exact ⟨⟨x,hx⟩,rfl⟩

def flagH (i) : FinFil K (A.H i) :=
  ((A.flag i).sub (A.cycles i)).image (A.quotient i) (A.surj i)

lemma flagH_range (p) (x : A.H i) :
    x ∈ (A.flagH i).F p ↔ ∃ y, (A.incl p).H i y = x := by
  constructor
  · rintro ⟨⟨z,hz⟩,h,rfl⟩
    exact ⟨(A.fil p).cls ⟨z,h⟩ (Subtype.ext hz), rfl⟩
  · rintro ⟨y,rfl⟩
    induction y using Cx.induction with
    | cls z hz => exact ⟨⟨z.val, congrArg Subtype.val hz⟩, z.2, rfl⟩

def page : FCx K where
  X := A.H
  flag := A.flagH
  d _ := 0
  d_d _ _ := rfl
  d_flag _ := fun _ _ _ => Submodule.zero_mem _

variable {A B C}

def Hom.lin (f : A.Hom B) : A.lin.Hom B.lin :=
  ⟨f.cx, fun _ => by ext i x; change A.X i at x; exact (f.f i).map_smul _ _⟩

def Hom.H (f : A.Hom B) (i) : A.H i →ₗ[K] B.H i := f.lin.H i

lemma Hom.mapsH (f : A.Hom B) (i) : (A.flagH i).Maps (B.flagH i) (f.H i) := by
  rintro p _ ⟨⟨x,hx⟩,k,rfl⟩
  exact ⟨⟨f.f i x,f.cx.cocycle hx⟩, f.flag i k, rfl⟩

lemma Hom.Good.lifts {f : A.Hom B} (hf : f.Good)
    {p} {x} (hx : x ∈ (B.flagH i).F p) :
    ∃ y ∈ (A.flagH i).F p, f.H i y = x := by
  obtain ⟨z,rfl⟩ := (B.flagH_range p x).mp hx
  obtain ⟨t,rfl⟩ := (hf p i).2 z
  refine ⟨(A.incl p).H i t, (A.flagH_range ..).mpr ⟨t,rfl⟩, ?_⟩
  induction t using Cx.induction with
  | cls => rfl

def Pair.lin (r : A.Pair B C) : A.lin.Pair B.lin C.lin where
  p := {
    cup e := bi (fun x y => r.pair e x y)
      (fun x z y => DFunLike.congr_fun (map_add _ x z) y)
      (fun _ => map_add _)
    d_cup := r.d_pair
  }
  left k := by
    intro i j n e x y
    exact (DFunLike.congr_fun ((r.pair e).map_smul k x) y).symm
  right k := by
    intro i j n e x y
    exact ((r.pair e x).map_smul k y).symm

def Pair.H (r : A.Pair B C) : A.H.Bilin B.H C.H := r.lin.H

lemma retract (A : FCx K) :
    ∃ f : A.Hom A.page, ∀ (i) (x : A.cycles i), f.f i x.val = A.quotient i x := by
  choose r m e using fun i => (A.flag i).project (A.cycles i)
  refine ⟨⟨fun i => A.quotient i ∘ₗ r i, fun i _ _ h => ⟨_,m i h,rfl⟩, ?_⟩,
    fun i x => congrArg (A.quotient i) (e i x)⟩
  intro i x
  let t : A.cycles (i+1) := ⟨_, A.d_d i x⟩
  change 0 = A.quotient _ (r _ t.val)
  rw [e]
  exact (A.cx.cls_d x).symm

def Silent (A : FCx K) : Prop := ∀ i x, A.d i x = 0

def Silent.to (h : A.Silent) (i) : A.X i →ₗ[K] A.H i :=
  A.quotient i ∘ₗ LinearMap.codRestrict _ LinearMap.id (h i)

lemma Silent.iso (h : A.Silent) (i) : Function.Bijective (h.to i) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change A.cx.cls x (h i x) = 0 at hx
    cases i with
    | zero => exact A.cx.eq_zero_of_cls hx
    | succ i =>
      obtain ⟨z,rfl⟩ := A.cx.exact_of_cls hx
      exact h i z
  · intro y
    obtain ⟨z,rfl⟩ := A.surj i y
    exact ⟨z.val, rfl⟩

lemma Silent.tensor (a : A.Silent) (b : B.Silent) : (A.tensor B).Silent := by
  intro i z
  induction z using inductionT <;> simp [d_pureT, a _ _, b _ _, *]

lemma silent (A : FCx K) : A.page.Silent := fun _ _ => rfl

lemma retract_qi {f : A.Hom A.page}
    (e : ∀ (i) (x : A.cycles i), f.f i x.val = A.quotient i x) :
    f.cx.QI := by
  intro i
  have h : f.H i = A.silent.to i := by
    ext y
    obtain ⟨z,rfl⟩ := A.surj i y
    exact A.page.cx.cls_congr (e i z)
  change Function.Bijective (f.H i)
  rw [h]
  exact A.silent.iso i

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx
