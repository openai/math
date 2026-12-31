module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Beam
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Stop
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Route

/-!
## Test square at four widths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP Filter
open scoped NNReal

structure Quad where
  d : Holes
  h : Holes
  s : Holes
  w : Holes
  dh : h ≤ d
  ds : s ≤ d
  hw : w ≤ h
  sw : w ≤ s

def Route.frozen (ρ : Route) (w : VPlace) (t : ℝ≥0) : Quad :=
  ⟨ρ.cold, ρ.hot t, ρ.stake w t, ρ.wide w t,
   ρ.hot_le_cold, ρ.stake_le_cold, ρ.wide_le_hot, ρ.wide_le_stake⟩

def Route.thawed (ρ : Route) (w : VPlace) (t : ℝ≥0) : Quad :=
  ⟨ρ.day, ρ.hot t, ρ.sunStake w t, ρ.wide w t,
   ρ.hot_le_day, ρ.sunStake_le_day, ρ.wide_le_hot, ρ.wide_le_sunStake⟩

namespace Quad

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {X Y : Quad} {N M : Node K R}
variable (u : Tuner) (z : ℕ)

def slot (X : Quad) (N : Node K R) : Stop R where
  D := N.slot X.d
  H := N.slot X.h
  S := N.slot X.s
  W := N.slot X.w
  dh := (N.up X.dh).slot
  ds := (N.up X.ds).slot
  hw := (N.up X.hw).slot
  sw := (N.up X.sw).slot

def cap (X : Quad) (N : Node K R) (u : Tuner) (z : ℕ) : Stop R where
  D := N.cap X.d u z
  H := N.cap X.h u z
  S := N.cap X.s u z
  W := N.cap X.w u z
  dh := (N.up X.dh).cap u z
  ds := (N.up X.ds).cap u z
  hw := (N.up X.hw).cap u z
  sw := (N.up X.sw).cap u z

def eval (X : Quad) (N : Node K R) (u : Tuner) (z : ℕ) :
    Stop.Map (X.slot N) (X.cap N u z) where
  d := N.eval X.d u z
  h := N.eval X.h u z
  s := N.eval X.s u z
  w := N.eval X.w u z

lemma eval_nat : (X.eval N u z).Nat where
  dh _ _ := ((N.up X.dh).on_slot ..).symm
  ds _ _ := ((N.up X.ds).on_slot ..).symm
  hw _ _ := ((N.up X.hw).on_slot ..).symm
  sw _ _ := ((N.up X.sw).on_slot ..).symm

structure Map (X Y : Quad) (N M : Node K R) where
  d : Beam N X.d M Y.d
  h : Beam N X.h M Y.h
  s : Beam N X.s M Y.s
  w : Beam N X.w M Y.w

variable (f : Map X Y N M)

structure Fits (f : Map X Y N M) : Prop where
  dh : f.d.Fits f.h
  ds : f.d.Fits f.s
  hw : f.h.Fits f.w
  sw : f.s.Fits f.w


def Map.slot (f : Map X Y N M) : Stop.Map (X.slot N) (Y.slot M) where
  d := f.d.slot
  h := f.h.slot
  s := f.s.slot
  w := f.w.slot

def Map.cap (f : Map X Y N M) (u : Tuner) (z : ℕ) :
    Stop.Map (X.cap N u z) (Y.cap M u z) where
  d := f.d.cap u z
  h := f.h.cap u z
  s := f.s.cap u z
  w := f.w.cap u z

variable {f}

lemma Fits.slot (hf : Fits f) : (f.slot).Nat where
  dh n x := congrArg (fun a => ((a.slot).f n).f x) (hf.dh X.dh Y.dh).symm
  ds n x := congrArg (fun a => ((a.slot).f n).f x) (hf.ds X.ds Y.ds).symm
  hw n x := congrArg (fun a => ((a.slot).f n).f x) (hf.hw X.hw Y.hw).symm
  sw n x := congrArg (fun a => ((a.slot).f n).f x) (hf.sw X.sw Y.sw).symm

lemma Fits.cap (hf : Fits f) : (f.cap u z).Nat where
  dh n x := congrArg (fun a => ((a.cap u z).f n).f x) (hf.dh X.dh Y.dh).symm
  ds n x := congrArg (fun a => ((a.cap u z).f n).f x) (hf.ds X.ds Y.ds).symm
  hw n x := congrArg (fun a => ((a.cap u z).f n).f x) (hf.hw X.hw Y.hw).symm
  sw n x := congrArg (fun a => ((a.cap u z).f n).f x) (hf.sw X.sw Y.sw).symm

def diag (X : Quad) (a : ∀ d, Beam N d M d) : Map X X N M where
  d := a _
  h := a _
  s := a _
  w := a _

lemma fits_diag (X : Quad) (a : ∀ d, Beam N d M d)
    (h : ∀ d d', (a d).Fits (a d')) : Fits (diag X a) where
  dh := h _ _
  ds := h _ _
  hw := h _ _
  sw := h _ _

section
variable (ρ : Route) (w : VPlace) {t t' : ℝ≥0} (le : t ≤ t')
variable (a : ∀ d, Beam N d M d)

/-- Change width on output side. -/
def widen (le : t ≤ t') (a : ∀ d, Beam N d M d) :
    Map (ρ.frozen w t) (ρ.frozen w t') N M where
  d := a _
  h := (M.up (ρ.hot_anti le)).comp (a _)
  s := (M.up (ρ.stake_anti le)).comp (a _)
  w := (M.up (ρ.wide_anti le)).comp (a _)

def thaw (t : ℝ≥0) (a : ∀ d, Beam N d M d) :
    Map (ρ.frozen w t) (ρ.thawed w t) N M where
  d := (M.up ρ.day_le_cold).comp (a _)
  h := a _
  s := (M.up ρ.sunStake_le_stake).comp (a _)
  w := a _

variable (ha : ∀ d d', (a d).Fits (a d'))
include ha

private lemma postLeft {d e d'} (p : e ≤ d) :
    ((M.up p).comp (a d)).Fits (a d') := by
  intro h k
  rw [← Beam.comp_assoc, Node.up_trans]
  exact ha _ _ h (k.trans p)

private lemma postRight {d d' e'} (q : e' ≤ d') :
    (a d).Fits ((M.up q).comp (a d')) := by
  intro h k
  rw [Beam.comp_assoc, ← ha d d' h h, ← Beam.comp_assoc, Node.up_trans]

private lemma postBoth {d e d' e'} (p : e ≤ d) (q : e' ≤ d') :
    ((M.up p).comp (a d)).Fits ((M.up q).comp (a d')) :=
  fun h => (Beam.fits_up M p q).comp (ha d d') h h

lemma fits_widen : Fits (widen ρ w le a) where
  dh := postRight a ha _
  ds := postRight a ha _
  hw := postBoth a ha _ _
  sw := postBoth a ha _ _

lemma fits_thaw : Fits (thaw ρ w t a) where
  dh := postLeft a ha _
  ds := postBoth a ha _ _
  hw := ha _ _
  sw := postLeft a ha _

end
end Quad
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
