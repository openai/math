module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP.TensorCoherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Day

/-!
# Seen tensor coherences
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4
open P2 Log SharedCat



variable {α β I J K I' J' K' : Type}
variable {R : Realization} [R.World] {b : Budget α} {d : Budget β}
variable {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J}
  {C : α → AxBlock ℝ K} {D : α → AxBlock ℝ I'}
  {E : α → AxBlock ℝ J'} {G : α → AxBlock ℝ K'}
variable (ab : ∀ i, Forked (A i).s (B i).s (D i).s)
  (bc : ∀ i, Forked (B i).s (C i).s (E i).s)
  (dc : ∀ i, Forked (D i).s (C i).s (G i).s)
  (ae : ∀ i, Forked (A i).s (E i).s (G i).s)


def House.assoc :
    VecAssoc (tensor (R:=R) (b:=b) ab) (tensor bc) (tensor dc) (tensor ae) :=
  ⟨VP.assoc _ _ _ _, VP.vec_assoc _ _ _ _⟩

def House.lunit :
    VecLeft (tensor (R:=R) (b:=b) ab) (grow id (.refl b) (fun i => (ab i).right)) :=
  ⟨VP.lunit _, VP.vec_lunit _⟩

def Sonde.assoc (s : Sonde R b G) :
    VecAssoc ((s.withBlock D).tensor ab) ((s.withBlock E).tensor bc)
      (s.tensor dc) (s.tensor ae) :=
  ⟨Kronecker.biAssoc _ _ _ _, Kronecker.vec_assoc _ _ _ _⟩

def Sonde.lunit (s : Sonde R b D) :
    VecLeft (s.tensor ab) (s.grow b id (fun i => (ab i).right)) :=
  ⟨Kronecker.biLUnit _ _, Kronecker.vec_lunit _ _⟩

namespace Seen

def unit (R : Realization) [R.World] (b : Budget α) (A : α → AxBlock ℝ I) :
    Seen R b A :=
  fun _ => vunit _

def assoc :
    (tensor (R:=R) (b:=b) ab).Assoc (tensor bc) (tensor dc) (tensor ae) where
  app x y z := Pi.isoMk fun s =>
    (s.assoc ab bc dc ae).toAssoc.day.app (x _) (y _) (z _)
  naturality f g h := funext fun s =>
    (s.assoc ab bc dc ae).toAssoc.day.naturality (f _) (g _) (h _)

def lunit :
    (tensor ab).left (unit R b A) ≅ grow id (fun i => (ab i).right) :=
  NatIso.ofComponents
    (fun y => Pi.isoMk fun s => (s.lunit ab).day.iso.app (y _))
    (fun g => funext fun s => (s.lunit ab).day.iso.hom.naturality (g _))

end Seen

namespace Rig

def unit (R : Realization) [R.World] (b : Budget α) (A : α → AxBlock ℝ I) :
    Rig (saw R b A) (Seen.unit R b A) where
  rep := vunit _
  iso := Pi.isoMk fun s => (Vec.pushIso (Obj.change s.change)).symm

lemma unit_represented : (unit R b A).Represented :=
  ⟨vunit _, ⟨Iso.refl _⟩⟩

private lemma push_iso {P Q : Type*} [Category* P] [Category* Q]
    [HasVectors P] [HasVectors Q] (F : P ⥤ Q) [Vec.Push F] :
    (Vec.push F Vec.one).ap (Vec.pushIso F).inv = Vec.one := by
  apply Vec.ext
  simp [Vec.hom_ap, Vec.hom_push]

lemma flash_unit (s : Sonde R b A) :
    (unit R b A).flash s Vec.one = Vec.one :=
  push_iso _


variable {x : Seen R b A} {y : Seen R b B} {z : Seen R b C}
variable {u : Rig (saw R b A) x} {v : Rig (saw R b B) y} {w : Rig (saw R b C) z}

abbrev times (u : Rig (saw R b A) x) (v : Rig (saw R b B) y) :=
  u.tensor (tensorSquare ab) v

lemma lIso_unit_pull (r : β → α) (le : (b.comp r).Le d) :
    ((unit R b A).pull r le).LIso (unit R d (fun i => A (r i))) (.refl _) := by
  refine LIso.of_iso (Vec.pushIso (Obj.change (House.pull A r le))).symm ?_
  refine ap_eq_of_flash _ _ (Vec.span_one.push (Obj.change (House.pull A r le))) unit_represented ?_
  rintro s _ ⟨_, rfl, rfl⟩
  refine (Vec.ap_id _).trans ((flash_pull (unit ..) r le s _).trans ((flash_unit _).trans ?_))
  exact ((congrArg ((unit ..).flash s) (push_iso _)).trans (flash_unit _)).symm

lemma lIso_lunit (hv : v.Represented) :
    ((unit R b A).times ab v).LIso
      (v.push (growSquare id (.refl b) (fun i => (ab i).right)))
      ((Seen.lunit ab).app y) := by
  refine LIso.of_iso ((House.lunit ab).day.iso.app v.rep) ?_
  refine ap_eq_of_flash _ _ (Vec.span_one.prod hv.spanned (House.tensor ab).day) (hv.push _) ?_
  rintro s _ ⟨_, rfl, p, -, rfl⟩
  let h := flash_tensor (unit ..) v ab s Vec.one p
  rw [flash_unit] at h
  refine (congrArg (Vec.ap _) h).trans (((s.lunit ab).day.agree _).trans ?_)

  symm
  let v' := v.push (growSquare id (.refl b) (fun i => (ab i).right))
  refine (congrArg (v'.flash s) ((House.lunit ab).day.agree p)).trans ?_
  exact v.flash_grow id (.refl b) (fun i => (ab i).right) s p


lemma lIso_assoc (hu : u.Represented) (hv : v.Represented) (hw : w.Represented) :
    ((u.times ab v).times dc w).LIso
      (u.times ae (v.times bc w)) ((Seen.assoc ab bc dc ae).app x y z) := by
  refine LIso.of_iso ((House.assoc ab bc dc ae).day.app u.rep v.rep w.rep) ?_
  refine ap_eq_of_flash _ _
    ((hu.spanned.prod hv.spanned (House.tensor ab).day).prod hw.spanned (House.tensor dc).day)
    (hu.tensor _ (hv.tensor _ hw)) ?_
  rintro s _ ⟨_, ⟨p, -, q, -, rfl⟩, r, -, rfl⟩
  have l := flash_tensor (u.times ab v) w dc s (Vec.prod (House.tensor ab).day p q) r
  have k := flash_tensor u (v.times bc w) ae s p (Vec.prod (House.tensor bc).day q r)
  unfold times at l k
  rewrite [flash_tensor u v] at l
  rewrite [flash_tensor v w] at k
  refine (congrArg (Vec.ap _) l).trans (((s.assoc ab bc dc ae).day.agree ..).trans ?_)
  symm
  exact (congrArg ((u.times ae (v.times bc w)).flash s)
    ((House.assoc ab bc dc ae).day.agree ..)).trans k

end Rig
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
