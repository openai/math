module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FPage
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FKunneth

/-! Künneth via tensor product complex. Reuse the filtered complexes API at trivial filtration. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Single

open EtaleTheory

variable {K : Type} [Field K] {A B C : LinCx K}

lemma trivia {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]
    (f : X →ₗ[K] Y) : (FinFil.trivial K X).Maps (FinFil.trivial K Y) f := by
  intro p x h
  cases p with
  | zero => exact (FinFil.trivial K Y).all _
  | succ _ =>
    simp only [FinFil.trivial,Nat.succ_ne_zero,↓reduceIte,Submodule.mem_bot] at h ⊢
    rw [h,map_zero]

def pad (A : LinCx K) : FCx K where
  X := A.term
  flag _ := .trivial _ _
  d := A.d
  d_d := A.cx.d_d
  d_flag _ := trivia _

def route (f : A.Hom B) : (pad A).Hom (pad B) where
  f := f.term
  flag _ := trivia _
  comm := f.f.comm

def meet (r : A.Pair B C) : (pad A).Pair (pad B) (pad C) where
  pair := r.term
  d_pair := r.p.d_cup
  flag := by
    intro n i j e a b x y hx hy
    change x ∈ (FinFil.trivial K _).F a at hx
    change y ∈ (FinFil.trivial K _).F b at hy
    cases a with
    | succ _ =>
      simp [FinFil.trivial] at hx
      erw [hx,map_zero,LinearMap.zero_apply]; exact Submodule.zero_mem _
    | zero =>
      cases b with
      | zero => exact FinFil.all ..
      | succ _ =>
        simp [FinFil.trivial] at hy
        rw [hy,map_zero]; exact Submodule.zero_mem _

section
variable {M N L : FCx K}

lemma pureKunneth :
    GMod.Kunneth (M.purePair N).H := by
  refine FCx.Pair.kunneth _ ?_
  have h : (M.purePair N).desc = (M.tensor N).id :=
    FCx.eq_tensor fun e x y => (M.purePair N).desc_pure e x y
  rw [h]
  intro p
  apply Cx.Hom.qi_of_bijective
  exact fun _ => Function.bijective_id

lemma pure_eq (r : M.Pair N L) {i j n} (e : i+j=n) (x y) :
    r.desc.H n ((M.purePair N).H e x y) = r.H e x y := by
  change M.cx.H i at x
  change N.cx.H j at y
  induction x using Cx.induction with
  | cls x hx =>
    induction y using Cx.induction with
    | cls y hy =>
      exact L.cx.cls_congr (r.desc_pure e x y)

lemma desc_iff (r : M.Pair N L) :
    GMod.Kunneth r.H ↔ r.desc.cx.QI := by
  apply forall_congr'
  intro n
  have hr : GMod.lift (n := n) (fun {_ _} e => r.H e) =
      (r.desc.H n).comp (GMod.lift (fun {_ _} e => (M.purePair N).H e)) := by
    refine LinearMap.ext fun x => ?_
    induction x using GMod.tensor_induction with
    | zero => simp
    | add _ _ h k => rw [map_add,map_add,h,k]
    | tmul => rw [LinearMap.comp_apply,GMod.lift_tmul,GMod.lift_tmul,pure_eq]
  rw [hr]
  exact (Function.Bijective.of_comp_iff _ (pureKunneth n))

end

lemma meet_iff (r : A.Pair B C) : GMod.Kunneth r.H ↔ (meet r).desc.cx.QI := by
  have e : (meet r).lin = r := rfl
  rw [← desc_iff, FCx.Pair.H, e]
  rfl

end OAI.AlgebraicGeometry.Langlands.Betti.Single
