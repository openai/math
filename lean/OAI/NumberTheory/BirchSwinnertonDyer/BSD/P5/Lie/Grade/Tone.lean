module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Choir
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn.Activation


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
open _root_.CategoryTheory CategoryTheory Module Common P4 Log Lambda
open scoped _root_.Matrix ComplexConjugate

variable {C : Context} (P : Pool C)
local notation "T" => Primary.tate
local notation "U" => Raw.unit C.R.A

public structure Calibrated (k : (U).rational ≅ (P.D T).rational) : Prop where
  arch : k.hom.toReal = P.cCol T (fun _ => (2 * Real.pi * Complex.I)⁻¹)
  fin p : k.hom.toFinite p = (P.jetD T p).col (note p)

open P6 P6.SampleFrames P6.SampleSeed
open Hodge

attribute [local instance] HighOn.enabled

lemma note_eq (p) : note p = -(tate.bp 0 p ()) := by
  apply Hodge.D.ext
  apply Periods.col_injective
  funext ⟨⟩
  rw [col_note]
  change _ = -tate.cp 0 p () ()
  rw [cp_tate, pow_one]

local instance : Subsingleton tate.coeff.ι := inferInstanceAs (Subsingleton Unit)

lemma mono_arch (v : Voice (panel P tate 0).frame) :
    (v.mono ()).hom.toReal = P.cCol T ((tate.bc 0).col ()) :=
  v.arch ()

lemma mono_fin (v : Voice (panel P tate 0).frame) (p) :
    (v.mono ()).hom.toFinite p = (P.jetD T p).col (tate.bp 0 p ()) :=
  v.fin p ()

def opposite {𝓐 : Type*} [Category* 𝓐] [Preadditive 𝓐] {X Y : 𝓐}
    (e : X ≅ Y) : X ≅ Y where
  hom := -e.hom
  inv := -e.inv
  hom_inv_id := by simp
  inv_hom_id := by simp

def lead : Voice (panel P tate 0).frame := Classical.choice (tate_zero P)

public def tone : (U).rational ≅ (P.D T).rational :=
  opposite ((lead P).mono ())

public lemma tone_ok : Calibrated P (tone P) := by
  refine ⟨?_, fun p => ?_⟩
  · refine ((Raw.baseChange C.R.W.archAQ).map_neg).trans ?_
    refine (congrArg Neg.neg (mono_arch P (lead P))).trans ?_
    have h : -(tate.bc 0).col () = fun _ => (2 * Real.pi * Complex.I)⁻¹ := by
      funext ⟨⟩
      rw [Pi.neg_apply, bc_tate, pow_one, framePeriod, inv_neg, neg_neg]
    exact (map_neg (P.cColLinear T) ((tate.bc 0).col ())).symm.trans (congrArg (P.cCol T) h)
  · refine ((Raw.baseChange (C.R.af p)).map_neg).trans ?_
    rw [note_eq]
    exact (congrArg Neg.neg (mono_fin P (lead P) p)).trans (map_neg (P.jetD T p).colLinear _).symm

variable (C)

public lemma tone_hom : C.R.W.plotAQ.Shows (.basic 0) (fun P => C.R.paletteAQ.live P.supp)
    (fun P : Pool C => (tone P).hom) :=
  (col_joint C tate 0 lead ()).neg

public lemma tone_inv : C.R.W.plotAQ.Shows (.basic 0) (fun P => C.R.paletteAQ.live P.supp)
    (fun P : Pool C => (tone P).inv) :=
  (row_joint C tate 0 lead ()).neg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
