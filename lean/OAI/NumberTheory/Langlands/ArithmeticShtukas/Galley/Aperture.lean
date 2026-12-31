module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Bow
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face

/-!
# Apertures

Low interface for probes displaying the section prices of a bare scene (a
'dock'). The layout is not used in specifying an aperture: it can be held
fixed as roles or storage permissions change. Any aperture that opens in the
dock allows positive sensing of grains.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {σ : Type}

/-- The fixed-window scene on a given face and layout. -/
structure Dock (z : Bow x) (F : Face) (L : Layout S) where
  screen : Screen (z.lot F L) (fun _ : Idle => True) (Lab.orthant F)
  mode : Seal.Mode

namespace Dock

variable (b : Dock z F L)

abbrev scene := b.screen.scene
abbrev sec := b.screen.sec b.mode
abbrev D := b.sec.C
abbrev price := b.sec.P.price
abbrev gen := b.screen.gen b.mode

def cell (y : z.Y F L) (V : x.Spool) : b.D.Obj :=
  b.gen.obj (z.name F L ⟨y, V⟩)

def send {y y' : z.Y F L} {V V' : x.Spool}
    (f : z.Arrow F L ⟨y, V⟩ ⟨y', V'⟩) : b.cell y V ⟶ b.cell y' V' :=
  b.gen.map (z.write F L f)

end Dock

structure Aperture (z : Bow x) (F : Face) (d : σ → ℕ) where
  stencil : Lab.Stencil σ F
  stamp : Batch z.M.N
  reel : Reel z.M (Line ℚ d)

namespace Aperture

variable {d : σ → ℕ} (a : Aperture z F d) (b : Dock z F L)

def Passive : Prop :=
  ∀ {t u} (f : t ⟶ u), ∀ᶠ i in U.f,
    ∀ j k, ∃ g, (z.M.bench i).F.map g = (((a.reel.map f).val i ()).at j k).arr

/-- Width of a tick in ambient coordinates. -/
def label [Finite σ] (t : Line ℚ d) : Col → ℚ :=
  F.extend (a.stencil.label t.level)

variable [Fintype σ]

def Sees {r} (y : z.Lad F r) (t : Line ℚ d) :=
  F.White (y.width + a.label t)

@[instance_reducible]
def rig (L : Layout S) : Rig (z.lot F L) (fun _ : Idle => True) (Line ℚ d) where
  stamp := a.stamp
  reel := a.reel
  live c t := F.White (c.1.1.width + a.label t)

structure Opens : Prop where
  fits : (a.rig L).Fits
  paints : b.screen.Paints b.mode a.stencil (a.rig L).roll 1
  cover : a.stencil.Covers (Lab.orthant F)
  passive : a.Passive

theorem Opens.high {a : Aperture z F d} {b : Dock z F L} (h : a.Opens b)
    (y : z.Y F L) : ∀ᶠ t in probeHigh d, a.Sees y t :=
  h.paints.1 (z.name F L ⟨y, tUnit _⟩)

end Aperture

namespace Brine

def Short (x : Brine K S U) (v : ∀ i, (x.B i).N) : Prop :=
  ∃ c, ∀ᶠ i in U.f, (x.B i).rank (v i) ≤ c

theorem short_iff (v : ∀ i, (x.B i).N) :
    x.Short v ↔ x.deck.ok (fun i => (x.B i).F (v i)) := by
  have h (i) : (x.B i).rank (v i) =
      len _ ((x.salt i).Ws.F (v i)) := ((x.salt i).Ws.len_eq _).symm
  simp only [Short, h]
  rfl

open Classical in
def wind (x : Brine K S U) (v : ∀ i, (x.B i).N) : x.Spool :=
  if h : x.Short v then ⟨v, h⟩ else 0

theorem wind_pos (x : Brine K S U) {v} (h : x.Short v) :
    x.wind v = ⟨v, h⟩ := dite_eq_left h

end Brine

namespace Aperture

variable {d : σ → ℕ} (a : Aperture z F d) {r : Set ℕ}

def box (y : z.Lad F r) (V : x.Spool) (t : Line ℚ d) :=
  (a.stamp.mul (z.grain y V).box).mul (a.reel.packet t)

def page (y : z.Lad F r) (t : Line ℚ d) :=
  x.wind (z.M.value (a.box y (tUnit _) t))

theorem Opens.short [Fintype σ] {a : Aperture z F d} {b : Dock z F L} (h : a.Opens b)
    {y : z.Y F L} (V : x.Spool) {t} (e : a.Sees y t) :
    x.Short (z.M.value (a.box y V t)) :=
  (Brine.short_iff _).mpr (h.fits (z.name F L ⟨y, V⟩) t e)

/-- Prepend a word. -/
@[instance_reducible] def shift (v : z.Lad F r) : Aperture z F d where
  stencil := { a.stencil with origin := F.pack v.width + a.stencil.origin }
  stamp := a.stamp
  reel := {
    packet t := (z.grain v (tUnit _)).box.mul (a.reel.packet t)
    map f := MX.wl (z.grain v (tUnit _)).box (a.reel.map f)
  }

theorem label_shift [Finite σ] (v : z.Lad F r) (t) :
    (a.shift v).label t = v.width + a.label t := by
  change F.extend (F.pack v.width + a.stencil.origin + a.stencil.mat _) = _
  rw [add_assoc, map_add, v.has.supports.extend_pack]
  rfl

theorem sees_shift [Fintype σ] {s q : Set ℕ} (y : z.Lad F s)
    (v : z.Lad F r) (e : Disjoint s r) (j : s ⊆ q) (k : r ⊆ q) (t) :
    (a.shift v).Sees y t ↔ a.Sees (y.plus v e j k) t := by
  unfold Sees
  rw [label_shift, ← add_assoc]
  rfl

end Aperture

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

