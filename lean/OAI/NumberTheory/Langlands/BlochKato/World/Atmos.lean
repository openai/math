module

public import OAI.NumberTheory.Langlands.BlochKato.MarkerBridge.Decal.YardAmbient
public import OAI.NumberTheory.Langlands.BlochKato.World
public import OAI.NumberTheory.Langlands.BoothUnit
public import OAI.NumberTheory.Langlands.SquareHeat
public import OAI.NumberTheory.Langlands.PrimeBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
import OAI.NumberTheory.Langlands.Mark.Register
/-!
# Outer references with the ambient arithmetic sensor heat
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet Mark EN Lab MarkerBridge

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
variable {s : Stock E.R} (W : World C k B E r s)

/-- Flag in the outer hub read backwards from the external lattice. -/
def Inverts (x : Score2 W.Ext) (y : Score2 W.mega.hub.Cut) : Prop :=
  ∀ t, y.ge t = W.mega.repCut (W.fresh.emb (OrderDual.ofDual (x.gt (-t))))

theorem Inverts.unique {x} {y y'} (h : W.Inverts x y) (h' : W.Inverts x y') : y = y' := by
  ext t
  rw [h t, h' t]

def atmosphereScale (p : Nat.Primes) : PosReal := ⟨(logPrime p)⁻¹, inv_pos.mpr (logPrime_pos _)⟩

attribute [local instance] World.good
variable [HaveMarker] [LMS.CompletionTheory.{0}]
variable (H : Heat W.Ext) (p : Nat.Primes)

/-- Exterior centered references, metric scaled in bad node units. -/
abbrev Air := W.marker.Yard (W.spec p) (atmosphereScale p)

def Reads (x : Score2 W.Ext) (z : W.Air p) : Prop :=
  ∃ y, W.Inverts x y ∧ z.ref.pt = (W.spec p).app (W.mega.hubRow.ofScore y)

theorem Reads.pt {x} {z} (h : W.Reads p x z) {y} (hy : W.Inverts x y) :
    z.ref.pt = (W.spec p).app (W.mega.hubRow.ofScore y) := by
  obtain ⟨t,ht,e⟩ := h; rwa [hy.unique W ht]

theorem Reads.unique {x} {z w} (h : W.Reads p x z) (h' : W.Reads p x w) : z = w := by
  obtain ⟨t,ht,e⟩ := h
  exact Yard.ext (Mega.Cell.ext (e.trans (h'.pt W p ht).symm))

def atmosphere : Ambient (W.Air p) where
  tensor := Yard.tensor
  line z t := Classical.epsilon (W.Reads p (H.line z (t * logPrime p)).val)

abbrev outer : Geo finiteKit := (W.atmosphere H p).stab

structure AtmosphereOK : Prop where
  reads (z) (hz : IsReg z) (t) :
    W.Reads p (H.line z (t * logPrime p)).val ((W.atmosphere H p).line z t)
  law : (W.atmosphere H p).Law

variable {G : Geo finiteKit}

/-- Compatibility of a sensor chart, tested on the lines. -/
def DecalOK (i : W.marker.Decal (W.mega.m.place (E.prime p)) G) : Prop :=
  ∀ {A : Lab finiteKit} (q : Mark.Place A) t, W.Reads p (H.line q.wires t).val
    (i.seat (W.spec p) (atmosphereScale p) q (anchor G A t))

abbrev breath (i : W.marker.Decal (W.mega.m.place (E.prime p)) G) :
    Ambient.Weave (W.atmosphere H p).tensor G (atmosphereScale p) :=
  i.weave ..

variable {W H p} {i : W.marker.Decal (W.mega.m.place (E.prime p)) G}
variable (h : W.DecalOK H p i)
include h

theorem DecalOK.reads (z) (hz : IsReg z) (t) :
    W.Reads p (H.line z (t * logPrime p)).val ((W.atmosphere H p).line z t) := by
  obtain ⟨_,q,rfl⟩ := hz.exists_place
  exact Classical.epsilon_spec ⟨_,h q (t * logPrime p)⟩

theorem DecalOK.aligned : (W.breath H p i).Aligned (W.atmosphere H p) := by
  intro A q t
  rw [show t / atmosphereScale p = t * logPrime p from div_inv_eq_mul ..]
  exact (h.reads _ ⟨q.finite,q.marker⟩ t).unique W p (h q _)

theorem DecalOK.atmosphereOK : W.AtmosphereOK H p := by
  refine ⟨h.reads,?_⟩
  let M := i.ambient (W.spec p) (atmosphereScale p)
  have a : M.Law := i.law ..
  have e {z} (hz : IsReg z) : (W.atmosphere H p).line z = M.line z := by
    obtain ⟨_,q,rfl⟩ := hz.exists_place
    funext t
    exact (h.aligned q t).trans (i.line ..).symm
  exact
    { a with
      line_on := by intro z t hz; rw [e hz]; exact a.line_on t hz
      line_zero := by intro z hz; rw [e hz]; exact a.line_zero hz
      dist_line := by intro z x y hz; rw [e hz]; exact a.dist_line x y hz
      line_tensor := by
        intro z z' x hz hz' d; rw [e hz,e hz',e (hz.union hz')]; exact a.line_tensor x hz hz' d
      control := by intro z z' c x y hz hz'; rw [e hz,e hz']; exact a.control c hz hz' }

end OAI.NumberTheory.Langlands.BlochKato.World
