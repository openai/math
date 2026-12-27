module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.VerticalData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Exterior

/-!
# Vertical calculus from scheme analytification

The `VerticalData` via fiberwise smooth forms. Also the slice operation.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace QP

variable (X) (r : R →+* ℂ)

/-- Slice of a field on one analytic fiber. -/
def slice : X.Raw →ₐ[ℂ] (X.space.scene r).Form :=
  AlgHom.pi fun x => Pi.evalAlgHom ℂ (fun x : X.space.All => Blade (X.space.Tangent x.pt)) ⟨r,x⟩

lemma slice_apply (α : X.Raw) (x) : X.slice r α x = α ⟨r,x⟩ := rfl

lemma slice_surjective : Function.Surjective (X.slice r) := by
  classical
  intro α
  let a := Function.update (β := fun s : R →+* ℂ => (X.space.scene s).Form) (fun _ => 0) r α
  exact ⟨fun x => a x.r x.pt, show a r = α from Function.update_self ..⟩

lemma slice_part (n : ℤ) (α : X.Raw) :
    X.slice r (X.part n α) = (X.space.scene r).part n (X.slice r α) := rfl

lemma slice_odd (α : X.Raw) :
    X.slice r (X.odd α) = (X.space.scene r).odd (X.slice r α) := rfl

lemma slice_fn (f : X.space.All → ℂ) :
    X.slice r (X.fn f) = (X.space.scene r).fn (fun x => f ⟨r,x⟩) := rfl

variable {X} in
lemma slice_raw (u : X ⟶ Y) (β : Y.Raw) :
    X.slice r (u.raw β) =
      (X.space.scene r).pull (Y.space.scene r) (u.hom.app r) (Y.slice r β) := by
  funext x
  rw [Stage.pull_apply, u.hom.D_app]
  rfl

lemma slice_rawBC (a : R →+* S) (s : S →+* ℂ) (α : X.Raw) :
    (X.bc a).slice s (X.rawBC a α) = X.slice (s.comp a) α := rfl

lemma thread_match (x : X.space.pt r) (α β : X.Raw) :
    X.Match (X.thread ⟨r,x⟩) α β ↔ (X.space.scene r).Agree x (X.slice r α) (X.slice r β) :=
  Iff.rfl

lemma holAt_of_algAt {f : X.space.All → ℂ} {x : X.space.pt r}
    (h : Sch.AlgAt f ⟨r,x⟩) :
    HolAt (X.space.scene r) (Salon ℂ) (fun y => f ⟨r,y⟩) x := by
  obtain ⟨c, a, hx, he⟩ := h
  have le : X.thread ⟨r,x⟩ ≤ 𝓝 ⟨r,x⟩ := X.thread_le .alg ⟨r,x⟩
  exact (c.holAt_coord hx a).congr (he.symm.filter_mono le)

namespace Actual

def diff : X.Raw →ₗ[ℂ] X.Raw :=
  LinearMap.pi fun x =>
    (LinearMap.proj x.pt).comp ((X.space.scene x.r).d.comp (X.slice x.r).toLinearMap)

lemma slice_diff (α : X.Raw) :
    X.slice r (diff X α) = (X.space.scene r).d (X.slice r α) := rfl

def model : X.VerticalData where
  d := diff X
  FiberReg f x := HolAt (X.space.scene x.r) (Salon ℂ) (fun y => f ⟨_,y⟩) x.pt
  Fresh α x := (X.space.scene x.r).Good (X.slice x.r α) x.pt
  d_part n α := funext fun x =>
    congrFun ((X.space.scene x.r).d_part n (X.slice x.r α)) x.pt
  d_one := funext fun x => congrFun (X.space.scene x.r).d_one x.pt
  d_congr {x _ _} h := (X.space.scene x.r).d_congr ((X.thread_match _ _ _ _).mp h)
  d_d h := h.d_d
  d_mul h k := h.d_mul k
  fresh_congr h e := h.congr e.symm
  fresh_zero _ := (X.space.scene _).good_zero
  fresh_add h k := h.add k
  fresh_mul h k := h.mul k
  fresh_d h := h.d
  fresh_fn h := h.smooth.good_fn
  reg_congr h e := h.congr e.symm
  reg_eventually h := h.eventually
  reg_ne h e := h.continuousAt.eventually_ne e
  reg_algAt := X.holAt_of_algAt _
  reg_const _ _ := (X.space.scene _).holAt_const _
  reg_add h k := h.add k
  reg_mul h k := h.mul k
  reg_neg h := h.neg
  reg_inv h e := h.inv e

/- Seal it: here for better reduction behavior even at private-module level. -/
structure Pack where
  unwrap : X.VerticalData
  eq : unwrap = model X

noncomputable opaque pack : Pack X := ⟨_, rfl⟩

def packModel := (pack X).unwrap
lemma packModel_eq : packModel X = model X := (pack X).eq

lemma d_bc (a : R →+* S) (α : X.Raw) :
    (packModel (X.bc a)).d (X.rawBC a α) = X.rawBC a ((packModel X).d α) := by
  rw [packModel_eq, packModel_eq]
  rfl

variable {X} (u : X ⟶ Y) {x : X.space.All}

lemma d_raw {α : Y.Raw} (h : (packModel Y).Fresh α (u.hom.allApp x)) :
    (packModel X).d (u.raw α) x = u.raw ((packModel Y).d α) x := by
  rw [packModel_eq] at h
  rw [packModel_eq, packModel_eq]
  change X.slice x.r (diff X (u.raw α)) x.pt = X.slice x.r (u.raw (diff Y α)) x.pt
  rw [slice_diff, slice_raw, slice_raw, slice_diff]
  exact Stage.Good.d_pull h (u.hom.hol_app _ _).smooth

lemma reg_comp {f : Y.space.All → ℂ} (h : (packModel Y).FiberReg f (u.hom.allApp x)) :
    (packModel X).FiberReg (f ∘ u.hom.allApp) x := by
  rw [packModel_eq] at h ⊢
  exact (u.hom.hol_app x.r x.pt).trans h

end Actual
end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
