module

public import OAI.NumberTheory.Langlands.DG.Vec.Read
public import OAI.NumberTheory.Langlands.DG.Boundary
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Vec

open CategoryTheory Limits

variable {X Y Z : vec.Obj}

private theorem split_raw (X : vec.Obj) :
    ∃ s : X →ₗ[ℚ] X, ∀ x, X.d (s (X.d x)) = X.d x := by
  obtain ⟨g,eg⟩ := X.d.rangeRestrict.exists_rightInverse_of_surjective
    X.d.range_rangeRestrict
  obtain ⟨p,ep⟩ := X.d.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨g.comp p,fun x => ?_⟩
  have e : p (X.d x) = X.d.rangeRestrict x := LinearMap.congr_fun ep (X.d.rangeRestrict x)
  rw [LinearMap.comp_apply,e]
  exact congrArg Subtype.val (LinearMap.congr_fun eg (X.d.rangeRestrict x))

private theorem split (X : vec.Obj) :
    ∃ s : X →ₗ[ℚ] X, OfDeg (-1) s ∧ ∀ x, X.d (s (X.d x)) = X.d x := by
  obtain ⟨g,eg⟩ := split_raw X
  let s := Gr.lift (fun n => X.project (-1+n) ∘ₗ g ∘ₗ (X.piece n).subtype)
  have e {n x} (d : Deg n x) : s x = X.project (-1+n) (g x) := Gr.lift_apply _ d
  refine ⟨s, fun {_ _} d => by rw [e d]; exact Gr.project_deg .., fun x => ?_⟩
  induction x using Gr.induction with
  | add _ _ p q => rw [map_add,map_add,map_add,p,q]
  | pure n x d =>
    rw [e d.d, X.d_project, eg, show -1+(n+1)+1=n+1 by omega, Gr.project_eq d.d]

theorem chain_null (f : Chain X Y) (h : ∀ n, f.homology n = 0) :
    vec.π (cycle f) = 0 := by
  obtain ⟨s,ds,es⟩ := split X
  obtain ⟨t,dt,et⟩ := split Y
  let q := LinearMap.id - X.d.comp s - s.comp X.d
  have qx x : q x = x - X.d (s x) - s (X.d x) := rfl
  have dq x : X.d (q x) = 0 := by rw [qx,map_sub,map_sub,X.dd,es,sub_zero,sub_self]
  have qd x : q (X.d x) = 0 := by rw [qx,X.dd,map_zero,es,sub_zero,sub_self]
  have dg {n x} (d : Deg n x) : Deg n (q x) := by
    rw [qx]
    exact (d.sub (by convert (ds d).d using 1; omega)).sub (by convert ds d.d using 1; omega)
  have e x : Y.d (t (f (q x))) = f (q x) := by
    induction x using Gr.induction with
    | add _ _ p r => rw [map_add,map_add,map_add,map_add,p,r]
    | pure n x d =>
      obtain ⟨u,_,du⟩ := (Y.π_eq_zero_iff n (f.cycles n ⟨q x,dg d,dq x⟩)).mp
        (by rw [← Chain.homology_π,h]; rfl)
      change _ = f (q x) at du
      rw [← du,et]
  let u := f.val ∘ₗ s + t ∘ₗ f.val ∘ₗ q
  have du : OfDeg (-1) u := fun {_ _} d => (f.deg (ds d)).add (dt (f.deg (dg d)))
  have ux x : u x = f (s x) + t (f (q x)) := rfl

  refine ((vec.hom X Y).π_eq_zero_iff 0 (cycle f)).mpr
    ⟨lift u _ du,lift_deg ..,ext (fun x => ?_)⟩
  rw [act_d (lift_deg ..),act_lift,act_cycle,sign_neg,sign_one,neg_smul,one_smul,
      sub_neg_eq_add,ux,ux,map_add,f.d,e,qd,map_zero,map_zero,add_zero,← map_add,← map_add,qx]
  exact congrArg _ (by abel)

theorem zero (f : X ⟶ Y) (h : ∀ n, H n f = 0) : f = 0 := by
  obtain ⟨f,rfl⟩ := vec.π_surjective f
  exact chain_null (chain f) h

theorem hom_ext {f g : X ⟶ Y} (e : ∀ n, H n f = H n g) : f = g :=
  sub_eq_zero.mp (zero _ (fun n => by rw [map_sub,e,sub_self]))

private theorem projZ (X : vec.Obj) (n) :
    ∃ r : X →ₗ[ℚ] X.H n, ∀ z : X.cycles n, r z.1 = X.π n z := by
  obtain ⟨g,e⟩ := (X.cycles n).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact ⟨X.π n ∘ₗ g,fun z => congrArg (X.π n) (LinearMap.congr_fun e z)⟩

theorem full (m : ∀ n, X.H n →ₗ[ℚ] Y.H n) :
    ∃ f : X ⟶ Y, ∀ n, H n f = m n := by
  choose r er using projZ X
  choose s es using fun n => (Y.π n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hsur Y n))
  let l := Gr.lift (fun n => (Y.cycles n).subtype ∘ₗ s n ∘ₗ m n ∘ₗ r n ∘ₗ (X.piece n).subtype)
  have lx {n x} (d : Deg n x) : l x = (s n (m n (r n x))).1 := Gr.lift_apply _ d
  have dl {n x} (d : Deg n x) : Deg n (l x) := by rw [lx d]; exact (s n _).2.1
  have dg x : Y.d (l x) = l (X.d x) := by
    induction x using Gr.induction with
    | add _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]
    | pure n x h =>
      rw [lx h,lx h.d,(s n _).2.2]

      have e : r (n+1) (X.d x) = 0 :=
        (er _ ⟨_,h.d,X.dd _⟩).trans ((X.π_eq_zero_iff _ _).mpr ⟨x,by simpa, rfl⟩)
      rw [e,map_zero,map_zero]; rfl
  let g : Chain X Y := ⟨l,dl,dg⟩
  refine ⟨vec.π (cycle g),fun n => LinearMap.ext fun x => ?_⟩
  obtain ⟨z,rfl⟩ := hsur X n x
  have e : g.cycles n z = s n (m n (X.π n z)) :=
    Subtype.ext ((lx z.2.1).trans (by rw [er n z]))
  rw [H_cycle,Chain.homology_π,e]
  exact LinearMap.congr_fun (es n) _

end Vec
end OAI.NumberTheory.Langlands.DG
