module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor

/-!
# Scalar systems

A scalar system on a layout assigns sections (projectives over a
ring, with tameness in families). It has increase maps, which are
split mono, and an external product for disjoint supports, which is
an isomorphism onto the sections for the boxplus twist. Sections
at the base twist are identified with the free object of rank one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log.Support
variable {A R : Type*} [Ring R] {ι : Type}
variable (M : Support A R)

theorem cross {s t z : Set A} (x : Forked s t z) :
    Cross (M s) (M t) (M z) :=
  ⟨M.mono x.left, M.mono x.right, M.commute x.disjoint⟩

abbrev tensor {L : Plot R} {b : Budget ι} {s t z : ι → Set A}
    (x : ∀ i, Forked (s i) (t i) (z i)) :=
  VP.tensor (L := L) (b := b) (fun i => M.cross (x i))

abbrev vpOne (L : Plot R) (b : Budget ι) (s : ι → Set A) : VP L b (fun i => M (s i)) :=
  VP.free L _ (fun _ => 1) (Budget.Fits.const b 1)

end BSD.Log.Support

namespace BSD.P2
open CategoryTheory Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P}
variable {G H : Layout A P S r} {L : Plot R} {M : Support A R}
variable {ι : Type} {b : Budget ι}

variable (G L M) in
structure Scalar extends ScalarOps G L M where
  laws : toScalarOps.Laws
  lift_mul : ∀ {ι : Type} {b : Budget ι} {s t z : ι → Set A}
    (x : ∀ i, Forked (s i) (t i) (z i)) {D E F}
    (d : G.Fits b s D) (e : G.Fits b t E) (f : G.Fits b z F)
    (h : ∀ i, (D i).boxplus r (E i) ≤ F i),
    VP.LiftWith
      ((M.tensor x).obj (toVPBundle.obj d) (toVPBundle.obj e))
      (toVPBundle.obj f)
      (fun i => rawMul (d.good i) (e.good i) ((d.on i).disjoint (e.on i) (x i)) (f.good i) (h i))
      (fun g => (∀ i, (D i).boxplus r (E i) = F i) → IsIso g)
  lift_unit : ∀ {ι : Type} {b : Budget ι} {s D}
    (d : G.Fits b s D) (h : ∀ i, Twist.base r ≤ D i),
    VP.LiftWith (M.vpOne L b s) (toVPBundle.obj d)
      (fun i => rawUnit (d.good i) (h i))
      (fun g => (∀ i, Twist.base r = D i) → IsIso g)

namespace Scalar

variable (W : Scalar G L M)

@[instance_reducible]
def restrict (h : H ≤ G) : Scalar H L M where
  toScalarOps := W.toScalarOps.restrict h
  laws := W.laws.restrict h
  lift_mul x _ _ _ d e f := W.lift_mul x (h.fits d) (h.fits e) (h.fits f)
  lift_unit d := W.lift_unit (h.fits d)

section
variable {s t z : ι → Set A} {D E F : ι → Twist A P S}

section

variable (x : ∀ i, Forked (s i) (t i) (z i))
variable (d : G.Fits b s D) (e : G.Fits b t E) (f : G.Fits b z F)
variable (h : ∀ i, (D i).boxplus r (E i) ≤ F i)

include h in
def mul : (M.tensor x).obj (W.obj d) (W.obj e) ⟶ W.obj f :=
  (W.lift_mul x d e f h).hom

lemma raw_mul (i : ι) :
    (W.mul x d e f h).raw i =
      W.rawMul (d.good i) (e.good i) ((d.on i).disjoint (e.on i) (x i)) (f.good i) (h i) :=
  rfl

lemma evalOver_mul (i : ι) :
    (VP.evalOver i).map (W.mul x d e f h) =
      W.hereMul (x i) (d.on i) (e.on i) (f.on i) (h i) :=
  rfl

lemma isIso_mul (tight : ∀ i, (D i).boxplus r (E i) = F i) :
    IsIso (W.mul x d e f h) :=
  (W.lift_mul x d e f h).prop tight

instance (c : G.Fits b z (fun i => (D i).boxplus r (E i))) :
    IsIso (W.mul x d e c (fun _ => le_rfl)) :=
  W.isIso_mul _ _ _ _ _ (fun _ => rfl)

end

variable (d : G.Fits b s D) (h : ∀ i, Twist.base r ≤ D i)

include h in
def unit : M.vpOne L b s ⟶ W.obj d :=
  (W.lift_unit d h).hom

lemma raw_unit (i : ι) :
    (W.unit d h).raw i = W.rawUnit (d.good i) (h i) := rfl

lemma evalOver_unit (i : ι) :
    (VP.evalOver i).map (W.unit d h) = W.hereUnit (d.on i) (h i) := rfl

lemma isIso_unit (tight : ∀ i, Twist.base r = D i) : IsIso (W.unit d h) :=
  (W.lift_unit d h).prop tight

instance (c : G.Fits b s (fun _ => .base r)) : IsIso (W.unit c (fun _ => le_rfl)) :=
  W.isIso_unit _ _ (fun _ => rfl)

end

section

variable {s t z : Set A} {D E F : Twist A P S}

instance (x : Forked s t z) (d : G.On s D) (e : G.On t E) (c : G.On z (D.boxplus r E)) :
    IsIso (W.hereMul x d e c le_rfl) := by
  change IsIso ((VP.evalOver ()).map
    (W.mul (fun _ => x) d.spot e.spot c.spot (fun _ => le_rfl)))
  infer_instance

instance (c : G.On s (.base r)) : IsIso (W.hereUnit c le_rfl) := by
  change IsIso ((VP.evalOver ()).map (W.unit c.spot (fun _ => le_rfl)))
  infer_instance

instance (d : G.Good D) (e : G.Good E) (hd : Disjoint (D.live r) (E.live r))
    (c : G.Good (D.boxplus r E)) :
    IsIso (W.rawMul d e hd c le_rfl) := by
  let x := Forked.union hd
  change IsIso ((RawOver.forget _).map (W.hereMul x (G.on_self d) (G.on_self e)
    ((G.on_self d).boxplus (G.on_self e) x) le_rfl))
  infer_instance

instance (c : G.Good (.base r)) : IsIso (W.rawUnit c le_rfl) := by
  change IsIso ((RawOver.forget _).map (W.hereUnit (G.on_self c) le_rfl))
  infer_instance

end
end Scalar

section

namespace ScalarCore.Eqv

variable {W V U : ScalarCore G L M}
variable {s t z : Set A} {D E F : Twist A P S}

lemma hereApp_refl (d : G.On s D) : (refl W).hereApp d = 𝟙 _ := rfl

lemma hereApp_trans (g : W.Eqv V) (k : V.Eqv U) (d : G.On s D) :
    (g.trans k).hereApp d = g.hereApp d ≫ k.hereApp d := rfl

@[reassoc (attr := simp)]
lemma hereApp_symm_self (g : W.Eqv V) (d : G.On s D) :
    g.symm.hereApp d ≫ g.hereApp d = 𝟙 _ := by
  apply Proj.Hom.raw_ext
  rw [Proj.Hom.raw_comp, Proj.Hom.raw_id, raw_hereApp, raw_hereApp]
  exact IsIso.inv_hom_id _

end ScalarCore.Eqv
end

namespace Scalar

variable (W : Scalar G L M)

/-- A natural equivalence respecting external products. -/
structure Eqv (V : Scalar G L M) extends ScalarCore.Eqv W.toScalarCore V.toScalarCore where
  app_unit : ∀ {s D} (d : G.On s D) (h : Twist.base r ≤ D),
    W.hereUnit d h ≫ toEqv.hereApp d = V.hereUnit d h
  app_mul : ∀ {s t z} (x : Forked s t z) {D E F}
    (d : G.On s D) (e : G.On t E) (f : G.On z F) (h : D.boxplus r E ≤ F),
    W.hereMul x d e f h ≫ toEqv.hereApp f =
      (M.kron x).map (toEqv.hereApp d) (toEqv.hereApp e) ≫ V.hereMul x d e f h

namespace Eqv

attribute [reassoc] app_unit app_mul

@[instance_reducible]
def refl : W.Eqv W where
  toEqv := .refl _
  app_unit _ _ := by rw [ScalarCore.Eqv.hereApp_refl, Category.comp_id]
  app_mul _ _ _ _ _ _ _ _ := by
    simp only [ScalarCore.Eqv.hereApp_refl, Category.comp_id, Kronecker.map_id, Category.id_comp]

variable {W} {V U : Scalar G L M}

@[ext] lemma ext {g k : W.Eqv V} (h : g.toEqv = k.toEqv) : g = k := by
  cases g; cases k; congr

@[instance_reducible]
def trans (g : W.Eqv V) (k : V.Eqv U) : W.Eqv U where
  toEqv := g.toEqv.trans k.toEqv
  app_unit _ _ := by rw [ScalarCore.Eqv.hereApp_trans, g.app_unit_assoc, k.app_unit]
  app_mul _ _ _ _ _ _ _ _ := by
    simp only [ScalarCore.Eqv.hereApp_trans]
    rw [g.app_mul_assoc, k.app_mul, Kronecker.map_comp, Category.assoc]

@[instance_reducible]
def symm (g : W.Eqv V) : V.Eqv W where
  toEqv := g.toEqv.symm
  app_unit d _ := by
    rw [← cancel_mono (g.hereApp d), Category.assoc, ScalarCore.Eqv.hereApp_symm_self,
      Category.comp_id, g.app_unit]
  app_mul _ _ _ _ _ _ f _ := by
    rw [← cancel_mono (g.hereApp f), Category.assoc, ScalarCore.Eqv.hereApp_symm_self,
      Category.comp_id, Category.assoc, g.app_mul, ← Category.assoc, ← Kronecker.map_comp]
    rw [ScalarCore.Eqv.hereApp_symm_self, ScalarCore.Eqv.hereApp_symm_self,
      Kronecker.map_id, Category.id_comp]

@[instance_reducible]
def restrict (g : W.Eqv V) (h : H ≤ G) : (W.restrict h).Eqv (V.restrict h) where
  toEqv := g.toEqv.restrict h
  app_unit d := g.app_unit (d.inc h)
  app_mul x _ _ _ d e f := g.app_mul x (d.inc h) (e.inc h) (f.inc h)

end Eqv
end Scalar
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
