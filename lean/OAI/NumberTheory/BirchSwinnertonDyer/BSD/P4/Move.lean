module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Coast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShoreBetti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.SpinRemoval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Control
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Ctrl.Tame

/-! # Calm star moves -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound


open Wide P3.Stars

namespace Ribbon

variable {C : Context}
variable {X Y Z : Ribbon}

namespace Valid

variable (hx : X.Valid C) (hy : Y.Valid C)

abbrev calm (A : Primary) : Calm C.R :=
  (hx.shore A).calm

variable {A B D : Primary}

def coeffT (f : A ⟶ B) : (hx.calm A).toTide ⟶ (hx.calm B).toTide where
  app q := arrow C (X.prim A q) (X.prim B q) f.hom.matrix
  comm {q r} e := (primary_le_link hx e A).naturality (primary_le_link hx e B)
    (primary_has hx f.hom q) (primary_has hx f.hom r) .rfl

end Valid

/-- Fixed-center structural map on star systems. -/
structure Steer (X Y : Ribbon) : Prop where
  star : X.star ≤ Y.star
  base : X.base ≤ Y.base
  root : X.star.root = Y.star.root

namespace Steer
lemma restrict (h : X.Steer Y) (x) : (X.tag x).Restrict (Y.tag x) :=
  ⟨h.star,h.root,rfl,h.base⟩
lemma can (h : X.Steer Y) (q) : X.star.CanSwitch Y.star q q :=
  Aster.canSwitch_same h.root le_rfl
lemma link (h : X.Steer Y) (hx : X.Valid C) (hy : Y.Valid C) (A q) :
    Link C (X.prim A q) (Y.prim A q) :=
  (h.restrict _).link (hx.tag _) (hy.tag _)
lemma refl (X : Ribbon) : X.Steer X := ⟨le_rfl,le_rfl,rfl⟩
lemma trans (h : X.Steer Y) (k : Y.Steer Z) : X.Steer Z :=
  ⟨h.star.trans k.star,h.base.trans k.base,h.root.trans k.root⟩
end Steer

variable {A B D : Primary}

namespace Valid
variable (hx : X.Valid C) (hy : Y.Valid C)

def steerT (h : X.Steer Y) (A : Primary) :
    (hx.calm A).toTide ⟶ (hy.calm A).toTide where
  app q := res C (X.prim A q) (Y.prim A q)
  comm {q r} e := (primary_le_link hx e A).comm (h.link hx hy A r) (h.link hx hy A q)
    (primary_le_link hy e A)

theorem coeff_free (f : A ⟶ B) (q) : ((hx.coeffT f).app q).Fits 1 :=
  primary_arrow_fits hx f.hom q

theorem steer_free (h : X.Steer Y) (A : Primary) (q) : ((hx.steerT hy h A).app q).Fits 1 :=
  (h.restrict _).fits (hx.tag _) (hy.tag _)

end Valid

namespace Ctrl
variable {I : Type} {u : I → ℝ} {X Y : I → Ribbon} (hx : Ctrl C u X) (hy : Ctrl C u Y)

theorem still_coeff (f : A ⟶ B) :
    Calm.Still u (fun i => (hx.valid i).shore A) (fun i => (hx.valid i).shore B)
      (fun i => (hx.valid i).coeffT f) 0 where
  source := hx.shore_tame A
  target := hx.shore_tame B
  small := .zero ..
  flat i q := by rw [Pi.zero_apply, Fee.shift_zero]; exact (hx.valid i).coeff_free f q
  steady := by
    intro J w r e q mq
    obtain ⟨_,⟨l,k⟩,b⟩ := (((boost_poly w).and e.boost).and mq.boost).exists
    exact ((hx.reindex r k).primary_arrow_tame f.hom b).mono l

theorem still_steer (h : ∀ i, (X i).Steer (Y i)) (A : Primary) :
    Calm.Still u (fun i => (hx.valid i).shore A) (fun i => (hy.valid i).shore A)
      (fun i => (hx.valid i).steerT (hy.valid i) (h i) A) 0 where
  source := hx.shore_tame A
  target := hy.shore_tame A
  small := .zero ..
  flat i q := by
    rw [Pi.zero_apply, Fee.shift_zero]
    exact (hx.valid i).steer_free (hy.valid i) (h i) A q
  steady := by
    intro J w r e q mq
    obtain ⟨_,⟨l,k⟩,b⟩ := (((boost_poly w).and e.boost).and mq.boost).exists
    exact ((hx.reindex r k).primary_tame (hy.reindex r k) (fun i => (h _).star)
      (fun i => (h _).base) b b (fun i => (h _).can _) A).mono l

end Ctrl

namespace Valid
variable (hx : X.Valid C) (hy : Y.Valid C) (hz : Z.Valid C)

def coeff (f : A ⟶ B) : hx.calm A ⟶ hx.calm B :=
  Calm.ofSingle (hx.coeffT f) ⟨0, (Ctrl.const _ hx).still_coeff f⟩

def steer (h : X.Steer Y) (A : Primary) : hx.calm A ⟶ hy.calm A :=
  Calm.ofSingle (hx.steerT hy h A) ⟨0,(Ctrl.const _ hx).still_steer
    (Ctrl.const _ hy) (fun _ => h) A⟩

lemma coeff_app (f : A ⟶ B) (q) : (hx.coeff f).app q =
    arrow C (X.prim A q) (X.prim B q) f.hom.matrix := rfl

lemma steer_app (h : X.Steer Y) (A : Primary) (q) : (hx.steer hy h A).app q =
    res C (X.prim A q) (Y.prim A q) := rfl

lemma coeff_betti (f : A ⟶ B) : (hx.coeff f).betti =
    (arrow C (X.betti A.obj) (X.betti B.obj) f.hom.matrix).localMap (.infinite ()) := by
  rw [← cancel_epi ((hx.calm A).port.beta 0), Calm.beta_betti]
  exact bettiOut_hom hx f.hom 0

lemma steer_betti (h : X.Steer Y) (A : Primary) : (hx.steer hy h A).betti =
    (res C (X.betti A.obj) (Y.betti A.obj)).localMap (.infinite ()) := by
  rw [← cancel_epi ((hx.calm A).port.beta 0), Calm.beta_betti]
  exact bettiOut_naturality (h.link hx hy A 0) (h.link hx hy _ _)

lemma fits_coeff (f : A ⟶ B) : Calm.Fits (hx.coeff f) 0 := by
  intro q; rw [Fee.shift_zero]; exact hx.coeff_free f q

lemma fits_steer (h : X.Steer Y) (A : Primary) : Calm.Fits (hx.steer hy h A) 0 := by
  intro q; rw [Fee.shift_zero]; exact hx.steer_free hy h A q

@[simp] lemma coeff_id (A : Primary) : hx.coeff (𝟙 A) = 𝟙 _ :=
  Calm.ext_app 0 (Has.arrow_id (hx.tag _))

lemma coeff_comp (f : A ⟶ B) (g : B ⟶ D) :
    hx.coeff (f ≫ g) = hx.coeff f ≫ hx.coeff g :=
  Calm.ext_app 0 <| ((primary_has hx f.hom 0).comp (primary_has hx g.hom 0)).symm

lemma coeff_add (f g : A ⟶ B) : hx.coeff (f+g) = hx.coeff f + hx.coeff g :=
  Calm.ext_app 0 <| (primary_has hx f.hom 0).arrow_add (primary_has hx g.hom 0)

/-- Coefficient functor. -/
@[instance_reducible] def anchorage : Primary ⥤ Calm C.R where
  obj := hx.calm
  map := hx.coeff
  map_id := hx.coeff_id
  map_comp := hx.coeff_comp

instance : hx.anchorage.Additive where
  map_add := hx.coeff_add _ _

@[simp] lemma steer_refl (A : Primary) : hx.steer hx (.refl X) A = 𝟙 _ :=
  Calm.ext_app 0 <| res_self (hx.tag _)

@[reassoc] lemma steer_steer (h : X.Steer Y) (k : Y.Steer Z) (A : Primary) :
    hx.steer hy h A ≫ hy.steer hz k A = hx.steer hz (h.trans k) A :=
  Calm.ext_app 0 <| (h.link hx hy A 0).comp (k.link hy hz A 0)

@[reassoc] lemma steer_coeff (h : X.Steer Y) (f : A ⟶ B) :
    hx.steer hy h A ≫ hy.coeff f = hx.coeff f ≫ hx.steer hy h B :=
  Calm.ext_app 0 <| (h.link hx hy A 0).naturality (h.link hx hy B 0)
    (primary_has hx f.hom 0) (primary_has hy f.hom 0) .rfl

end Valid
namespace Ctrl

variable {I : Type} {u : I → ℝ} {X Y : I → Ribbon} (hx : Ctrl C u X) (hy : Ctrl C u Y)

theorem good_coeff (f : A ⟶ B) :
    Calm.Good u (fun i => (hx.valid i).coeff f) 0 :=
  hx.still_coeff f

theorem good_steer (h : ∀ i, (X i).Steer (Y i)) (A : Primary) :
    Calm.Good u (fun i => (hx.valid i).steer (hy.valid i) (h i) A) 0 :=
  hx.still_steer hy h A

end Ctrl
end Ribbon

namespace Branch

open Ribbon

/-- Removal pays a fee at the branch place. -/
def float (b : Branch) (X Y : Ribbon) : Pole (Place ℚ) :=
  Finsupp.single b.place (b.cost X Y)

lemma float_nonneg (b : Branch) (X Y : Ribbon) : 0 ≤ b.float X Y :=
  Finsupp.single_nonneg.mpr (b.cost_nonneg ..)

variable {C : Context} {X Y Z W : Ribbon} {b c : Branch}

namespace Run
variable (h : b.Run C X Y)

def pruneT (A : Primary) : (h.src.calm A).toTide ⟶ (h.tgt.calm A).toTide where
  app q := remove C (X.prim A q) (Y.prim A q) b
  comm e := (h.ride.primary le_rfl le_rfl le_rfl
    (Aster.canSwitch_same rfl e) A).symm

theorem prune_flat (A : Primary) : Calm.Flat (h.pruneT A) (b.float X Y) :=
  fun _ => ((h.tag _).toFits.remove (h.src.tag _) (h.tgt.tag _))

end Run

namespace Ctrl

variable {I : Type} {u : I → ℝ} {X Y : I → Ribbon} {b : I → Branch}
variable (h : Ctrl u b X) (hx : Ribbon.Ctrl C u X) (hy : Ribbon.Ctrl C u Y)
include h hx hy

private theorem viaTame (r : ∀ i, (b i).Fits (X i) (Y i)) :
    MapTame C.tame Place.sizeR u (fun i => remove C (X i) (Y i) (b i)) := by
  exact h.remove_tame hx hy r

theorem still_prune (s : ∀ i, (b i).Run C (X i) (Y i)) (A : Primary) :
    Calm.Still u (fun i => (hx.valid i).shore A) (fun i => (hy.valid i).shore A)
      (fun i => (s i).pruneT A) (fun i => (b i).float (X i) (Y i)) where
  source := hx.shore_tame A
  target := hy.shore_tame A
  small := .single h.place.moderate
    (h.cost hx.toGeo hy.toGeo (fun i => (s i).toFits)).moderate
  flat i := (s i).prune_flat A
  steady := by
    intro J w r e q mq
    obtain ⟨_,⟨l,k⟩,t⟩ := (((boost_poly w).and e.boost).and mq.boost).exists
    exact (viaTame ((h.reindex r k).of_width (Y := fun i => (X (r i)).prim A (q i)) fun _ => rfl)
      ((hx.reindex r k).prim A t) ((hy.reindex r k).prim A t)
      (fun _ => ((s _).tag _).toFits)).mono l

end Ctrl
namespace Run
variable (h : b.Run C X Y)

def prune (A : Primary) : h.src.calm A ⟶ h.tgt.calm A :=
  Calm.ofSingle (h.pruneT A) ⟨b.float X Y, (Ctrl.const _ X h.valid).still_prune
    (.const _ h.src) (.const _ h.tgt) (fun _ => h) A⟩

lemma fits_prune (A : Primary) : Calm.Fits (h.prune A) (b.float X Y) :=
  h.prune_flat A

lemma prune_app (A : Primary) (q) :
    (h.prune A).app q = remove C (X.prim A q) (Y.prim A q) b := rfl

lemma prune_betti (A : Primary) : (h.prune A).betti =
    (remove C (X.betti A.obj) (Y.betti A.obj) b).localMap (.infinite ()) := by
  rw [← cancel_epi ((h.src.calm A).port.beta 0), Calm.beta_betti]
  exact h.bettiOut A 0

@[reassoc] lemma prune_coeff {A B : Primary} (f : A ⟶ B) :
    h.prune A ≫ h.tgt.coeff f = h.src.coeff f ≫ h.prune B :=
  Calm.ext_app 0 (h.hom f.hom 0)

end Run

namespace Applies
variable (h : b.Applies X Y)

include h in lemma steer : Y.Steer X :=
  ⟨h.restrict.star,h.restrict.base,h.restrict.root⟩

@[reassoc] lemma steer_prune (hx : X.Valid C) (hy : Y.Valid C) (A : Primary) :
    hy.steer hx h.steer A ≫ (h.run hx hy).prune A = 𝟙 _ :=
  Calm.ext_app 0 ((h.tag _).retract (hx.tag _) (hy.tag _))

end Applies

@[reassoc] lemma Ride.prune_steer (h : b.Ride C X Y Z W)
    (xz : X.Steer Z) (yw : Y.Steer W) (A : Primary) :
    h.first.prune A ≫ h.first.tgt.steer h.last.tgt yw A =
      h.first.src.steer h.last.src xz A ≫ h.last.prune A :=
  Calm.ext_app 0 (h.primary xz.star yw.star yw.base (yw.can 0) A)

@[reassoc] lemma prune_comm (xy : b.Run C X Y) (yw : c.Run C Y W)
    (xz : c.Run C X Z) (zw : b.Run C Z W) (A : Primary) :
    xy.prune A ≫ yw.prune A = xz.prune A ≫ zw.prune A :=
  Calm.ext_app 0 <| Square.comm
    ⟨xy.toFits.tag _,xz.toFits.tag _,yw.toFits.tag _,zw.toFits.tag _⟩
    (xy.src.tag _) (xy.tgt.tag _) (zw.src.tag _) (zw.tgt.tag _)

namespace Ctrl

variable {I : Type} {u : I → ℝ} {X Y : I → Ribbon} {b : I → Branch}
variable (h : Ctrl u b X) (hx : Ribbon.Ctrl C u X) (hy : Ribbon.Ctrl C u Y)
include h hx hy

theorem good_prune (s : ∀ i, (b i).Run C (X i) (Y i)) (A : Primary) :
    Calm.Good u (fun i => (s i).prune A) (fun i => (b i).float (X i) (Y i)) :=
  h.still_prune hx hy s A

end Ctrl

end Branch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
