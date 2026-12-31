module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Bow
public import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Passive warrant for a wire
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open Filter LatticeModifications PIT Supply Cuisine Galley
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U}

structure WireInk (z : Bow x) (a : Batch z.M.N) (X : x.Spool) where
  annual (i : I) : Mor (X.1 i) (z.M.value a i)
  iso_ae : ∀ᶠ i in U.f, (annual i).IsIso

namespace WireInk

variable {z : Bow x} {a b : Batch z.M.N} {X Y : x.Spool} (θ : WireInk z a X)

abbrev ink (i : I) : Mor (((x.B i).F (X.1 i))) (glow z.v.lamp a i) :=
  (x.B i).F.map (θ.annual i)

theorem ink_iso : ∀ᶠ i in U.f, (θ.ink i).IsIso :=
  θ.iso_ae.mono fun i h => (x.B i).F.map_isIso h

include θ in
theorem ok : x.deck.ok (glow z.v.lamp a) := by
  obtain ⟨b,h⟩ := (U.ranked_ok ..).mp (x.deck.ok_rep (x.Ws.F X))
  exact (U.ranked_ok ..).mpr ⟨b,(θ.ink_iso.and h).mono fun i t =>
    ((len (x.salt i).W.C).iso t.1.iso).symm.le.trans t.2⟩

def iso : IsoA (x.Ws.F X) (meal U z.v.lamp a) :=
  (x.deck.map_isIso (x.Ws.F X) (x.deck.obj _ θ.ok) θ.ink_iso).iso.trans
    (x.deck.totalIso _ θ.ok).symm

def cut (p : Sb (meal U z.v.lamp a)) : Sb (x.Ws.F X) :=
  θ.iso.hom.pull p

theorem iso_through :
    θ.iso.hom ≫ₐ (x.deck.totalIso _ θ.ok).hom =
      x.deck.map (x.Ws.F X) (x.deck.obj _ θ.ok) θ.ink := by
  erw [iso, IsoA.trans_hom, Mor.seq_assoc, IsoA.symm_hom, IsoA.inv_hom, Mor.seq_aid]
  rfl

variable (η : WireInk z b Y)

def roll (t : Tape z.M a b) : x.Ws.arr X Y :=
  θ.iso.hom ≫ₐ mealMap U z.v.lamp t ≫ₐ η.iso.inv

theorem rolled (t : Tape z.M a b) (f : Bench.Thread.Arr X Y)
    (agree : ∀ᶠ i in U.f, θ.ink i ≫ₐ t.fire i = f i ≫ₐ η.ink i) :
    θ.roll η t = x.cast X Y f := by
  apply η.iso.hom_isIso.cancel_right.mp
  apply (x.deck.totalIso _ η.ok).hom_isIso.cancel_right.mp
  erw [roll, Mor.seq_assoc θ.iso.hom, Mor.seq_assoc _ η.iso.inv, IsoA.inv_hom, Mor.seq_aid, Mor.seq_assoc,
    mealMap, x.deck.totalMap_hom _ _ θ.ok η.ok, ← Mor.seq_assoc, iso_through, Mor.seq_assoc _ _ (x.deck.totalIso _ η.ok).hom,
    iso_through, Brine.cast, ← x.deck.map_seq, ← x.deck.map_seq]
  exact x.deck.map_congr_ae _ _ agree

/-- Wire ink by literal year values. -/
def spun (h : X.1 = z.M.value a) : WireInk z a X where
  annual i := (IsoA.ofEq (congrFun h i)).hom
  iso_ae := .of_forall fun _ => (IsoA.ofEq _).hom_isIso

/-- Transform a wire by yearwise equivalences. -/
def soak (f : ∀ i, IsoA (Y.1 i) (X.1 i)) : WireInk z a Y where
  annual i := (f i).hom ≫ₐ θ.annual i
  iso_ae := θ.iso_ae.mono fun i hi => (f i).hom_isIso.seq hi
