module
public import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
import OAI.NumberTheory.Transcendence.Geo.ModSh.PushTop
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Finite direct sums and right distribution
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {ι : Type} [Finite ι]
variable (M : X.Mod) (P : ι → X.Mod)

/-- Distribute tensor product over finite direct sums. -/
def tensorPi : (M.tensor (pi P)).Equiv (pi fun i => M.tensor (P i)) :=
  Equiv.ofBijective (Hom.pi fun i => (Hom.id M).tensor (proj P i)) (by
    classical
    let := Fintype.ofFinite ι
    intro x
    let e := TensorProduct.piRight (X.𝒪 x) (X.𝒪 x) (M x) (fun i => P i x)
    have eq : (Hom.pi fun i => (Hom.id M).tensor (proj P i)) x = e.toLinearMap := by
      ext; rfl
    rw [eq]; exact e.bijective)

lemma tensorPi_tmul (x : X) (m : M x) (p : pi P x) (i : ι) :
    M.tensorPi P x (m ⊗ₜ[X.𝒪 x] p) i = m ⊗ₜ[X.𝒪 x] p i := rfl

def twistPi (L : X.Line) : ((pi P).twist L).Equiv (pi fun i => (P i).twist L) :=
  Equiv.ofBijective (Hom.pi fun i => (proj P i).twist L) (fun _ => bijective_id)

lemma twistPi_apply (L : X.Line) (x : X) (p : pi P x) :
    twistPi P L x p = p := rfl

section Free
variable (X ι)

def freePi : (X.𝒪.free ι).Equiv (pi fun _ : ι => X.𝒪.self) :=
  Equiv.ofBijective (Hom.pi fun i => (homRegOn_lapply i).hom)
    fun x => (Finsupp.linearEquivFunOnFinite (X.𝒪 x) (X.𝒪 x) ι).bijective

lemma freePi_apply (x : X) (p : X.𝒪.free ι x) (i : ι) :
    freePi X ι x p i = p i := rfl

end Free

def tensorFree (M : X.Mod) (ι : Type) [Finite ι] :
    (M.tensor (X.𝒪.free ι)).Equiv (pi fun _ : ι => M) :=
  ((Equiv.refl M).tensor (freePi X ι)).trans <|
    (M.tensorPi _).trans (Equiv.piCongrRight fun _ => tensorRid M)

lemma tensorFree_tmul (x : X) (m : M x) (p : X.𝒪.free ι x) (i : ι) :
    M.tensorFree ι x (m ⊗ₜ[X.𝒪 x] p) i = p i • m := rfl

-- See isBC_piMap in QC.CompareResolution.
lemma isBC_unit_piMap (f : Y ⟶ X) :
    (Map.piMap fun i => (P i).unit f).IsBC :=
  fun y => IsBC.pi fun i => (P i).isBC_unit f y

def pbPi (f : Y ⟶ X) :
    ((pi P).pb f).Equiv (pi fun i => (P i).pb f) :=
  (isBC_unit_piMap P f).pbEquiv

lemma pbPi_unit (f : Y ⟶ X) (y : Y) (p : pi P (f y)) :
    pbPi P f y ((pi P).unit f y p) = fun i => (P i).unit f y (p i) :=
  (isBC_unit_piMap P f).pbEquiv_unit y p

lemma isPush_piMap {P : ι → X.Mod} {Q : ι → Y.Mod} {f : Y ⟶ X}
    {u : ∀ i, Map f.map𝒪 (P i) (Q i)} (hu : ∀ i, (u i).IsPush) :
    (Map.piMap u).IsPush :=
  Map.isPush_iff_app.mpr fun V =>
    (piSec Q _).symm.bijective.comp <|
      (Bijective.piMap fun i => (hu i).bijective_app V).comp (piSec P V).bijective

def fwdPi (f : X ⟶ Y) :
    (pi fun i => (P i).fwd f).Equiv ((pi P).fwd f) :=
  (isPush_piMap fun i => (P i).isPush_counit f).fwdEquiv

lemma counit_fwdPi (f : X ⟶ Y) (x : X) (p : ∀ i, (P i).fwd f (f x)) :
    (pi P).counit f x (fwdPi P f (f x) p) = fun i => (P i).counit f x (p i) :=
  (isPush_piMap fun i => (P i).isPush_counit f).counit_fwdEquiv x p

variable (ι)

def pbFree (f : Y ⟶ X) : ((X.𝒪.free ι).pb f).Equiv (Y.𝒪.free ι) :=
  ((freePi X ι).pb f).trans <| (pbPi _ f).trans <|
    (Equiv.piCongrRight fun _ => pbSelf f).trans (freePi Y ι).symm

lemma pbFree_unit (f : Y ⟶ X) (y : Y) (p : X.𝒪.free ι (f y)) (i : ι) :
    pbFree ι f y ((X.𝒪.free ι).unit f y p) i = f.map𝒪 y (p i) := by
  change freePi Y ι y
    ((freePi Y ι y).symm ((Equiv.piCongrRight (fun _ : ι => pbSelf f)) y <|
      pbPi _ f y <| (freePi X ι).toHom.pb f y <| (X.𝒪.free ι).unit f y p)) i = _
  rw [LinearEquiv.apply_symm_apply, Hom.pb_unit, pbPi_unit]
  exact pbSelf_unit f y (p i)

end OAI.NumberTheory.Transcendence.ModSh
