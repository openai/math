module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Parallax
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Feed.Loaded.Flood

/-!
# Wider scope at the mixer

At an outfit in the mixer geometry, the two shutters
admit slight widening. Eligibility was "hub width ≥ gate + 1"
and now "hub width > gate".

These larger unary windows are exactly the ones for which
we'll invoke exchange (matching the aperture conditions
in the geometric trade). Here:

 * Set up the viewer, "claimant" at the front, "maker" at the back.
 * Verify lighting.
 * Receipt to Negative.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Pair Illum Emission Supply DG Aero
open Cuisine.Tide Exchange.Borealis

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool}

set_option backward.isDefEq.lazyProjDelta false

namespace Air.Fitment

variable {x : Swatch g} {i : A.Pad} (f : Fitment e x i)

abbrev bay (σ : Bay x.shape) : (A.obj x i).Scope := ⟨fun w _ => σ.Wide w⟩

variable {σ : Bay x.shape} {c : ℚ}
    (h : σ.bound < c) (k : f.pin.val = σ.hub)
include h k

lemma le : f.scope c ≤ bay σ := by
  intro _ _ a
  refine ⟨a.live, a.live, ?_⟩
  rw [← k]
  exact h.trans_le (Rat.cast_le.mpr a.sel)

lemma bay_open : (bay (i := i) σ).Open where
  some := by
    obtain ⟨w, d, a⟩ := (opens (i := i) (c := c) f.pin).some
    exact ⟨_, _, f.le h k w d a⟩
  add a b :=
    ⟨x.shape.plainHead_valid.live_add a.live b,
      a.sel.2.trans_le (Rat.cast_le.mpr (le_add_of_nonneg_right (Face.White.nonneg b _)))⟩

abbrev viewer : Bare e x.shape i.data A.mode σ.Wide :=
  ⟨f.star, f.mount, f.bay_open h k⟩

end Air.Fitment

namespace Mixer
open Air

variable (m : Mixer g K)

abbrev viewport : Strait (couple m.b m.w) :=
  ⟨m.b.hub.2, m.b.twin.hub.2, m.pass.hi * (1 : ℚ)⟩

variable {m} {i : A.Pad} {o : Outfit e (m.scope A i) m.w} (r : o.Racket m.b m.a)

omit [Serre.Available] [Db.Law] in
lemma window : m.viewport.bound < ((m.scope A i).lo : ℝ) := by
  change (_ : ℝ) * ((1 : ℚ) : ℝ) < _
  rw [Rat.cast_one, mul_one]
  exact Rat.cast_lt.mpr (lt_add_one _)

abbrev claimant (r : o.Racket m.b m.a) :=
  o.front.viewer (σ := m.viewport.left) (window (i := i)) r.pinX

abbrev maker (r : o.Racket m.b m.a) :=
  o.back.viewer (σ := m.viewport.right) (window (i := i)) r.pinY

lemma widerX : o.front.scope (m.scope A i).lo ≤ (claimant r).scope :=
  o.front.le window r.pinX

lemma widerY : o.back.scope (m.scope A i).lo ≤ (maker r).scope :=
  o.back.le window r.pinY

variable {M : Type}

abbrev receipt (α : A.Ration i M) (rate : PIT.Qty → M → ℝ) :
    Deal (claimant r).hall (maker r).hall M :=
  auction α (fun w _ _ => rate w)
    (claimant r).mount (claimant r).lens (claimant r).isOpen
    (maker r).mount (maker r).lens (maker r).isOpen

variable [CoreLaw] [GridAPI]
    {Y X : Galaxy g K} {Yf : A.Feed Y} {Xf : A.Feed X}
    {s : Droit} {Ω : M} {br : A.Broker m.b m.a M}
    (p : br.Boarding Yf Xf s Ω)
include p

lemma litX (z) : Deal.Lit A.bank (claimant r).hall (m.claim Xf i o.jx z) :=
  let cl := claimant r
  p.x.lit p.drift r.license.front p.full.right cl.finder cl.mount cl.lens cl.isOpen _

lemma litY : Deal.Lit A.bank (maker r).hall (m.make Yf i o.jy) :=
  let mk := maker r
  p.y.lit p.drift r.license.back p.full.left mk.finder mk.mount mk.lens mk.isOpen _

lemma from_receipt [GeneralizedBooleanAlgebra M] {α z c} (rate)
    (play : (receipt r α rate).Plays A.bank)
    (seen : (receipt r α rate).color A.bank Ω (m.claim Xf i o.jx z) (m.make Yf i o.jy) = c) :
    m.Negative o α Ω Yf Xf z c :=
  ⟨_, _, (claimant r).isOpen, (maker r).isOpen, (fun w _ _ => rate w),
    widerX r, widerY r, play, litX r p z, litY r p, seen⟩

end Mixer
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
