module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Beam

/-!
# Quasi-isomorphism criterion in the direction of valuations
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Beam.Hom

open Riemann CategoryTheory

variable {Ω : Type} [Field Ω] {R : Subring Ω} {A B : Beam R} (f : A.Hom B)

structure ValQI : Prop where
  inj (D : Patch R) (_ : FG R D.val) (V : ValuationSubring Ω) (_ : D.val ≤ V.toSubring)
    (j x) : (f.app D).H j x = 0 →
    ∃ E : Patch R, E.val ≤ V.toSubring ∧ FG R E.val ∧ ∃ h, (A.r (D := D) (E := E) h).H j x = 0
  surj (D : Patch R) (_ : FG R D.val) (V : ValuationSubring Ω) (_ : D.val ≤ V.toSubring)
    (j) (y : (B.c D).H j) :
    ∃ E : Patch R, E.val ≤ V.toSubring ∧ FG R E.val ∧
      ∃ h x, (f.app E).H j x = (B.r h).H j y

variable {f} (v : f.ValQI)
include v

lemma clear {s n j} (x : ((A.simplex s).c (n+1)).H j)
    (hx : ((f.simplex s).hom (n+1)).H j x = 0) :
    ∃ t, ∃ h : s ≤ t, ((A.next h).hom (n+1)).H j x = 0 := by
  obtain ⟨t,h,p⟩ := tile_test R (fun w D h ↦ (A.r h).H j (A.read x w) = 0)
    (fun _ _ d eq _ e ↦ by rw [← A.r_rH d e,eq,map_zero])
    (fun w V m ↦ v.inj _ (tile_fg R w) V m j (A.read x w)
      (by rw [← f.read_simplex,hx,read_zero]))
  refine ⟨t,h,A.read_bijective.1 ?_⟩
  funext w
  rw [read_next,read_zero]
  exact p w

lemma lift {s n j} (y : ((B.simplex s).c (n+1)).H j) :
    ∃ t, ∃ h : s ≤ t, ∃ x,
      ((f.simplex t).hom (n+1)).H j x = ((B.next h).hom (n+1)).H j y := by
  obtain ⟨t,h,p⟩ := tile_test R
    (fun w D d ↦ ∃ x, (f.app D).H j x = (B.r d).H j (B.read y w))
    (by
      rintro w D d ⟨x,hx⟩ E e
      refine ⟨(A.r e).H j x,(Cx.comm_H (f.comm e) j x).symm.trans ?_⟩
      rw [hx,r_rH])
    (fun w V m ↦ v.surj _ (tile_fg R w) V m j (B.read y w))
  choose x hx using p
  obtain ⟨a,rfl⟩ := A.read_bijective.2 x
  refine ⟨t,h,a,B.read_bijective.1 ?_⟩
  funext w
  rw [f.read_simplex,read_next]
  exact hx w

lemma ValQI.col (n) : (f.lim.hom (n+1)).QI := by
  intro j
  have a := (A.stream.colim (n+1)).H j
  have b := (B.stream.colim (n+1)).H j
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨s,x,rfl⟩ := a.rep z
    obtain ⟨t,e,p⟩ := b.kill _ ((Cx.comm_H (f.lim_ι _ _) _ x).symm.trans hz)
    let y := ((A.stream.r e).hom (n+1)).H j x
    have hy : ((f.simplex t).hom (n+1)).H j y = 0 :=
      Eq.trans (Cx.comm_H (fun _ _ ↦ funext (fun _ ↦ (f.comm ..).symm)) j x) p
    obtain ⟨u,h,q⟩ := clear v y hy
    change ((A.stream.r (homOfLE h)).hom _).H j y = 0 at q
    rw [← a.w e,← a.w (homOfLE h),q,map_zero]
  · intro z
    obtain ⟨s,y,rfl⟩ := b.rep z
    obtain ⟨t,h,x,p⟩ := lift v y
    exact ⟨_,(Cx.comm_H (f.lim_ι _ _) _ x).trans
      ((congrArg _ p).trans (b.w (homOfLE h) y))⟩

lemma ValQI.total : f.lim.total.QI := f.lim.total_qi v.col

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Beam.Hom

