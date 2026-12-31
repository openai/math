module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Balance
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Ribbon.FoldSlot

/-!
`Balanced.layers`: the A meter doesn't lose through B-grade,
because B grading acts on passive slots. Verify all arrows lift
compatibly (pair-up preserved by tensor functor), then apply
`Meter.layers`, using exact meter on slot amplification.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open CategoryTheory.Langlands

open scoped Ac

open Var Recording Booster Mount

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} {w : Ctx Noise}
variable {σ I L R : Type} [Finite I] {X : σ → C} {A : Room I N}

def slotInc (P : A.PairLayers L) (π : Equiv.Perm I) (b : I → L) :=
  tAllMap (fun i => (P i (π i)).inc (b i)) ≫ₐ (A.pairUp π).inv

def slotRead (P : A.PairLayers L) (π : Equiv.Perm I) (b : I → L) :=
  tAllMap (fun i => (P i (π i)).read (b i))

-- These are polymorphic, slotInc and slotRead used in C also.

namespace Roots

def foldSlot (S : Stage M N C) (A : Room I N) :
    IsoA (A.via S.amp).slot (S.amp A.slot) :=
  ((foldAll S A.left).tensor (foldAll S A.right)).trans (S.amp.mul ..)

/-- Structurality assumptions, automatic. -/
structure Portable (S : Stage M N C) (P : A.PairLayers L) : Prop where
  inc (π : Equiv.Perm I) (b : I → L) :
    Fits S.amp.toAF (foldAll S (fun i => (P i (π i)).source (b i))).hom (foldSlot S A).hom
      (slotInc (A.viaPairs P S.amp) π b) (slotInc P π b)
  read (π : Equiv.Perm I) (b : I → L) :
    Fits S.amp.toAF (foldAll S (fun i => (P i (π i)).source (b i))).hom
      (foldAll S (fun i => (P i (π i)).obj (b i))).hom
      (slotRead (A.viaPairs P S.amp) π b) (slotRead P π b)

theorem portable (S : Stage M N C) (P : A.PairLayers L) : Portable S P where
  inc π b :=
    (Ribbon.enters S.amp (a := A.left) (b := A.right ∘ π) (fun i => (P i (π i)).inc (b i))).seq
      (Ribbon.inv S.amp (Ribbon.pairUp S.amp A π))
  read π b := Ribbon.fits_map S.amp (fun i => (P i (π i)).read (b i))

variable (r : Roots S w X) (p : σ → Equiv.Perm I) (P : A.PairLayers L)
    (l : Record.Label σ I L R)

def before (z : R) :
    Roots S w (fun a : Record.Fiber l z => Record.source X p (A.viaPairs P S.amp) a.1) :=
  r.boost (fun a : Record.Fiber l z => a.1.1)
    (fun a => tAll fun i => (P i (p a.1.1 i)).source (a.1.2 i))
    (fun _ => foldAll S _)

lemma Valid.before [TensorExact C] (hr : r.Valid) (z) : (r.before p P l z).Valid :=
  hr.boost ..

variable [Finite σ] [Finite L]

lemma inc_fits (hp : Portable S P) (z : R) :
    Fits (office S w) (r.before p P l z).map (mount r.map (foldSlot S A))
      ((Record.layers X p (A.viaPairs P S.amp) l).inc z)
      ((Record.layers r.tail p P l).inc z) :=
  Fits.desc (F := office S w) (i := (r.before p P l z).enter)
    (fun a => Booster.fits (r.incl a.1.1) (hp.inc (p a.1.1) a.1.2))

lemma read_fits (hp : Portable S P) (z : R) :
    Fits (office S w) (r.before p P l z).map (r.after p P l z).map
      ((Record.layers X p (A.viaPairs P S.amp) l).read z)
      ((Record.layers r.tail p P l).read z) :=
  Fits.map (F := office S w) (i := (r.before p P l z).enter) (i' := (r.after p P l z).enter)
    (fun a => Booster.fits (Fits.refl (F := office S w) (r.enter a.1.1)) (hp.read (p a.1.1) a.1.2))

end Roots

variable [Finite σ] [Finite L] [LinearOrder R] [Fintype R]
  [TensorExact C] [Measured C]

open Roots

theorem Balanced.layers (h : Balanced S) {r : Roots S w X} (hr : r.Valid)
    (p : σ → Equiv.Perm I) (P : A.PairLayers L)
    (l : Record.Label σ I L R) {U} (hu : r.Regular U) :
    let V (z) := (Record.layers X p (A.viaPairs P S.amp) l).cut z (U.tensor ⊤)
    (∀ z, (r.after p P l z).Regular (V z)) ∧
      r.trace U * len C (A.via S.amp).slot ≤ ∑ z, (r.after p P l z).trace (V z) := by
  have hp := portable S P
  have ha (z) := hr.after p P l z
  obtain ⟨hv,e⟩ := h.amp_meter (foldSlot S A) hr hu
  intro V
  obtain ⟨g,k⟩ := Meter.layers (P := Record.layers X p (A.viaPairs P S.amp) l)
    (h.amp_level (foldSlot S A) hr)
    (fun z => h.roots_level (Valid.before r p P l hr z))
    (fun z => h.roots_level (ha z))
    (fun z => h.flow (Booster.monic hr.monic_map) (r.inc_fits p P l hp z))
    (fun z => h.flow (ha z).monic_map (r.read_fits p P l hp z)) hv
  exact ⟨g, e.ge.trans (k.trans_eq <| Finset.sum_congr rfl fun z _ => ((ha z).trace_eq _).symm)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
