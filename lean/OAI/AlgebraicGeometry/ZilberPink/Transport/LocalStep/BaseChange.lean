module

import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ScalarChange
public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Plane

/-!
# Split cage base change
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Grid VolumeComparison
open Adapter PeriodCalibration
open Filter Real Equiv
open scoped _root_.Topology Matrix.Norms.L2Operator Alphabet UpperHalfPlane

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
    {G : Type} [Group G] {F : MarkedSystems.Torsor P.A G}

variable {A R : Type} [CommRing A] [CommRing R]

structure Split (P : Plane E) (A : Type) [CommRing A] where
  cage : PuncturedLineData A
  k : E →+* A
  s : A
  holes {R : Type} [CommRing R] (a : A →+* R) (z : R) :
    IsUnit (P.value (a.comp k) (a s) z) ↔ ∀ i ∈ cage.holes, IsUnit (z - a i)

namespace Split

open Jet
open scoped TensorProduct

variable (d : Split P A)

def base : P.A →+* d.cage.B := P.pt _ _ _ ((d.holes _ _).mpr d.cage.w_clear)

local instance : Algebra P.A d.cage.B := d.base.toAlgebra

lemma base_k (e) : d.base (P.k e) = algebraMap _ _ (d.k e) := P.pt_k ..
lemma base_s : d.base P.s = algebraMap _ _ d.s := P.pt_s ..
lemma base_w : d.base P.w = d.cage.w := P.pt_w ..

def up (F : MarkedSystems.Torsor P.A G) : MarkedSystems.Torsor d.cage.B G := F.baseChange d.cage.B

def inc (F : MarkedSystems.Torsor P.A G) : F →+* d.up F :=
  Algebra.TensorProduct.includeRight.toRingHom

lemma square (t) : d.inc F (algebraMap P.A F t) = algebraMap d.cage.B _ (d.base t) := by
  exact Algebra.TensorProduct.includeRight.commutes t

lemma inc_w : d.inc F (w F) = coord d.cage (d.up F) := by rw [w,square,base_w]; rfl
lemma action (g : G) (t) :
    (d.up F).act g (d.inc F t) = d.inc F (F.act g t) :=
  F.baseAct_tmul d.cage.B g 1 t

abbrev light (F : MarkedSystems.Torsor P.A G) := origin d.cage (d.up F)

lemma ext (p q : d.up F →+* R)
    (left : p.comp (d.light F) = q.comp (d.light F))
    (right : p.comp (d.inc F) = q.comp (d.inc F)) : p = q := by
  have be : p.comp (algebraMap d.cage.B _) = q.comp (algebraMap d.cage.B _) :=
    d.cage.hom_ext (RingHom.congr_fun left) (by
      have := RingHom.congr_fun right (w F)
      rw [RingHom.comp_apply,RingHom.comp_apply,inc_w] at this
      exact this)
  exact Algebra.TensorProduct.ringHom_ext be right

def Ready (a : A →+* R) (x : F →+* R) : Prop :=
  Plane.Lit (a.comp d.k) (a d.s) (x (w F)) x

lemma exists_lift (a : A →+* R) (x : F →+* R) (h : d.Ready a x) :
    ∃ p : d.up F →+* R, p.comp (d.light F) = a ∧ p.comp (d.inc F) = x := by
  let r := x.comp (algebraMap P.A F)
  have v := P.value_map r
  rw [show r.comp P.k = a.comp d.k from RingHom.ext h.1, show r P.s = a d.s from h.2] at v
  let b := d.cage.ptHom a _ ((d.holes _ _).mp v)
  have e : b.comp d.base = r :=
    P.ext (fun i => by rw [RingHom.comp_apply,base_k,PuncturedLineData.ptHom_base]; exact (h.1 i).symm)
      (by rw [RingHom.comp_apply,base_s,PuncturedLineData.ptHom_base]; exact h.2.symm)
      (by rw [RingHom.comp_apply,base_w,PuncturedLineData.ptHom_w])
  let := r.toAlgebra
  let b' : d.cage.B →ₐ[P.A] R := { b with commutes' := RingHom.congr_fun e }
  let x' : F →ₐ[P.A] R := { x with commutes' := fun _ => rfl }
  refine ⟨(Algebra.TensorProduct.lift b' x' fun _ _ => Commute.all ..).toRingHom,?_,?_⟩
  · ext i
    change (Algebra.TensorProduct.lift b' x' (fun _ _ => Commute.all ..) (algebraMap A d.cage.B i ⊗ₜ 1)) = _
    rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
    exact d.cage.ptHom_base a _ ((d.holes _ _).mp v) i
  · exact congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeRight' b' x' (fun _ _ => Commute.all ..))

lemma inc_k (i) : d.inc F (algebraMap P.A _ (P.k i)) = d.light F (d.k i) := by
  rw [square,base_k]; rfl
lemma inc_s : d.inc F (algebraMap P.A _ P.s) = d.light F d.s := by
  rw [square,base_s]; rfl

lemma isReady (p : d.up F →+* R) :
    d.Ready (p.comp (d.light F)) (p.comp (d.inc F)) :=
  ⟨fun i => congrArg p (d.inc_k i),congrArg p d.inc_s,rfl⟩

lemma stable (S : Subring R) (p : d.up F →+* R)
    (left : ∀ a, p (d.light F a) ∈ S) (right : ∀ t, p (d.inc F t) ∈ S) (t) : p t ∈ S := by
  let a := (p.comp (d.light F)).codRestrict S left
  let x := (p.comp (d.inc F)).codRestrict S right
  obtain ⟨q,l,r⟩ := d.exists_lift a x
    ⟨fun i => Subtype.ext ((d.isReady p).1 i),Subtype.ext (d.isReady p).2,rfl⟩
  have e : S.subtype.comp q = p :=
    d.ext _ _ (by rw [RingHom.comp_assoc,l]; rfl) (by rw [RingHom.comp_assoc,r]; rfl)
  rw [← e]
  exact (q t).property

lemma push_inc (p : d.up F →+* R) (g) :
    ((d.up F).push g p).comp (d.inc F) = F.push g (p.comp (d.inc F)) :=
  RingHom.ext fun t => congrArg p (d.action g⁻¹ t)

lemma push_light (p : d.up F →+* R) (g) :
    ((d.up F).push g p).comp (d.light F) = p.comp (d.light F) := by
  ext
  simp [light,origin]

set_option maxHeartbeats 1200000 in
open PowerSeries in
lemma slide_inc (p : d.up F →+* R) (s : R) :
    (Jet.slide d.cage (d.up F) p s).comp (d.inc F) = jet (p.comp (d.inc F)) s := by
  have e : Plane.slide (p.comp (d.inc F)) =
      (Jet.slide d.cage (d.up F) p 1).comp (d.inc F) := by
    refine Plane.Lit.identify (d.isReady p) ?_ (fun _ => Jet.constant_slide ..)
    constructor
    · intro i
      rw [RingHom.comp_apply,inc_k]
      exact Jet.slide_origin ..
    · rw [RingHom.comp_apply,inc_s]
      exact Jet.slide_origin ..
    · change Jet.slide _ _ _ _ (d.inc F (w F)) = _
      rw [RingHom.comp_apply,inc_w,slide_coord,map_one,one_mul]
  rw [jet,e,slide_rescale]; rfl

end Split

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
