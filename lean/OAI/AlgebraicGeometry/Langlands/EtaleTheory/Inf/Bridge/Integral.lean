module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Beam.DK
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Colimit

/-!
# Integral beam
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

open Riemann Deck CategoryTheory

/-! ## Augmented rows -/

@[instance_reducible]
def plus (A : CoAb) : Cx where
  X := A.X
  d := A.alt
  d_d := A.alt_alt

lemma aug_qi (A : CoAb) (h : ∀ i, Subsingleton ((plus A).H i)) :
    A.aug.QI := by
  apply Cx.qi_augment
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have : A.alt 0 x = 0 := (A.alt_zero x).trans hx
    exact (plus A).eq_zero_of_cls (hx := this) ((h 0).elim ..)
  · intro x hx
    obtain ⟨y,g⟩ := (plus A).exact_of_cls (hx := hx) ((h 1).elim ..)
    exact ⟨y,(A.alt_zero y).symm.trans g⟩
  · intro i x hx
    exact (plus A).exact_of_cls (hx := hx) ((h (i+2)).elim ..)

abbrev row (A : CoCx) (j) := plus (A.row j)

def rowMap {A B : CoCx} (f : A.Hom B) (j) : (row A j).Hom (row B j) where
  f n := (f.hom n).f j
  comm := (A.row j).alt_naturality (B.row j) _ (fun _ ↦ f.comm _ j)

lemma rowColim {I : Type 1} [SmallCategory I] [IsFiltered I] (S : Stream I) (j) :
    CColim (fun e ↦ rowMap (S.r e) j) (fun i ↦ rowMap (S.ι i) j) :=
  fun n ↦ S.colim n j

/-! ## Integral -/

namespace Integral

variable {Ω : Type} [Field Ω] (R : Subring Ω)

abbrev O (D : Patch R) := Ab.of (ULift.{1} (↥D.val))

@[instance_reducible]
def Z : Beam R where
  c D := Cx.one (O R D)
  r h := Cx.oneMap (.mk' (fun x ↦ ⟨⟨_,h x.down.property⟩⟩) (fun _ _ ↦ rfl))
  r_id _ j := by cases j <;> intros <;> rfl
  r_r _ _ j := by cases j <;> intros <;> rfl

variable (s : Cut Ω)

abbrev simplex := (Z R).simplex s
abbrev z0 := row (simplex R s) 0

def val {n : ℕ} (w : Word s n) : (z0 R s).X n →+ Ω :=
  .mk' (fun x ↦ (x w).down.val) (fun _ _ ↦ rfl)

def exportRow : (z0 R s).Hom ((fan R s).cech R) where
  f _ := .mk' (fun x ↦ ⟨fun w ↦ val R s w x,fun w ↦ (x w).down.property⟩) (fun _ _ ↦ rfl)
  comm n x := by
    refine Subtype.ext (funext (fun w ↦ ?_))
    change diff (fun u ↦ val R s u x) w = val R s w (((simplex R s).row 0).alt n x)
    rw [diff_at,CoAb.alt_apply,map_sum]
    simp only [map_zsmul]
    rfl


lemma exportQI : (exportRow R s).QI :=
  Cx.Hom.qi_of_bijective _ fun _ ↦
    ⟨fun _ _ h ↦ funext (fun w ↦ ULift.ext _ _
      (Subtype.ext (congrFun (congrArg Subtype.val h) w))),
     fun x ↦ ⟨fun w ↦ ⟨⟨_,x.property w⟩⟩,rfl⟩⟩

lemma exportComm {s t : Cut Ω} (e : s ⟶ t) (n x) :
    (exportRow R t).H n ((rowMap ((Z R).stream.r e) 0).H n x) =
      (restrict_sub e.le).move R n ((exportRow R s).H n x) := by
  apply Cx.comm_H
  intros; rfl

def pureMap (n) : (z0 R s).H n →+ Riemann.H R n :=
  (fan_cover R s).germ.comp ((exportRow R s).H n)

lemma pureColim (n) :
    Colim (fun e ↦ (rowMap ((Z R).stream.r e) 0).H n) (fun s ↦ pureMap R s n) where
  toSystem := ((rowColim (Z R).stream 0).H n).toSystem
  w {s t} e x :=
    (congrArg (fan_cover R t).germ (exportComm R e n x)).trans
      ((restrict_sub e.le).germ _ _ _)
  rep z := by
    classical
    obtain ⟨A,h,x,rfl⟩ := H.represent z
    obtain ⟨s,f,p⟩ := (fan_refine R h).exists
    obtain ⟨y,hy⟩ := (exportQI R s n).2 (p.move R n x)
    exact ⟨s,y,(congrArg (fan_cover R s).germ hy).trans (p.germ ..)⟩
  kill {s} x hx := by
    classical
    obtain ⟨A,h,f,q,e⟩ := (fan_cover R s).kill (x := (exportRow R s).H n x) hx
    obtain ⟨t,d,g,p⟩ := ((Filter.eventually_ge_atTop s).and (fan_refine R h)).exists
    refine ⟨t,homOfLE d,(exportQI R t n).1 ?_⟩
    rw [exportComm,map_zero,(restrict_sub d).same (q.trans p),q.trans_move p,e,map_zero]

lemma pure_equiv (n) :
    Nonempty ((row (Z R).Ωlim 0).H n ≃+ Riemann.H R n) := by
  have h := (rowColim (Z R).stream 0).H n
  have p := pureColim R n
  exact ⟨AddEquiv.ofBijective _ (h.unique p _ (h.lift_apply _ (fun _ _ f ↦ p.w f)))⟩


def times (m : ℕ) : (Z R).Hom (Z R) where
  app _ := {
    f _ := .mk' (fun x ↦ m • x) (fun _ _ ↦ smul_add ..)
    comm _ _ := map_nsmul .. }
  comm _ _ _ := map_nsmul ..

lemma times_lim (m j n x) :
    (rowMap (times R m).lim j).f n x = m • x := by
  obtain ⟨s,y,rfl⟩ := ((Z R).stream.colim n j).rep x
  refine ((times R m).lim_ι s n j y).trans ?_
  rw [← map_nsmul]
  apply congrArg
  funext w
  rfl

lemma times_H (m j n z) :
    (rowMap (times R m).lim j).H n z = m • z := by
  induction z using Cx.induction with
  | cls x hx =>
    rw [← natCast_zsmul, ← Cx.cls_zsmul]
    exact Cx.cls_congr _ ((times_lim ..).trans (natCast_zsmul ..).symm)

variable {R} {m : ℕ}

lemma times_qi
    (h : ∀ n, Function.Bijective (fun x : Riemann.H R n ↦ m • x)) (j) :
    (rowMap (times R m).lim j).QI := by
  intro n
  cases j with
  | zero =>
    obtain ⟨e⟩ := pure_equiv R n
    constructor
    · intro x y g
      apply e.injective; apply (h n).1
      change m • e x = m • e y
      rw [← map_nsmul,← map_nsmul]
      rw [times_H,times_H] at g
      rw [g]
    · intro y
      obtain ⟨z,g⟩ := (h n).2 (e y)
      obtain ⟨x,rfl⟩ := e.surjective z
      refine ⟨x,e.injective ?_⟩
      rw [times_H,map_nsmul]; exact g
  | succ j =>
    let X := row (Z R).Ωlim (j+1)
    have : Subsingleton (X.X n) := by
      refine ⟨fun x y ↦ sub_eq_zero.mp ?_⟩
      obtain ⟨s,z,g⟩ := ((Z R).stream.colim n (j+1)).rep (x-y)
      have z0 : z = 0 := funext (fun _ ↦ rfl)
      rw [← g,z0,map_zero]
    have := X.subsingleton n
    exact ⟨fun _ _ _ ↦ this.elim ..,fun _ ↦ ⟨0,this.elim ..⟩⟩

lemma cokernel_zero {A B C : Cx} {f : A.Hom B} {g : B.Hom C} (h : Cx.SES f g)
    (q : f.QI) (n) : Subsingleton (C.H n) := by
  suffices ∀ x : C.H n, x = 0 from ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro x
  have : h.δ n x = 0 := (q _).1 (((h.exact_left n _).mpr ⟨x,rfl⟩).trans (map_zero _).symm)
  obtain ⟨y,rfl⟩ := (h.exact_right n _).mp this
  exact (h.exact_middle n _).mpr ((q n).2 y)

lemma modulo {A : Beam R} (q : (Z R).Hom A)
    (ses : ∀ D, Cx.SES ((times R m).app D) (q.app D))
    (h : ∀ n, Function.Bijective (fun x : Riemann.H R n ↦ m • x)) :
    A.dk.QI := by
  refine Cx.Hom.QI.comp ?_ (Cx.Hom.qi_of_bijective _ A.first_bijective)
  refine CoCx.aug_qi _ (fun j ↦ aug_qi _ ?_)
  have h' : Cx.SES (rowMap (times R m).lim j) (rowMap q.lim j) :=
    fun n ↦ Beam.lim_ses _ _ ses n j
  exact cokernel_zero h' (times_qi h j)

end Integral
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge
