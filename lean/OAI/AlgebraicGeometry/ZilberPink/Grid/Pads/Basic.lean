module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.OrderData
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Nested

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice Filter

class BandLaw (M : World) [Arith M] : Prop extends BandMaps M, NestData M, SortData M

theorem BandLaw.event : ∀ᵂ M, BandLaw M := by
  eventually M =>
  refine' { toBandMaps := ‡BandMaps.event, toNestData := ‡NestData.event, toSortData := ‡SortData.event, .. }

structure Model [M : World] [Arith M] [BandRules M] (k : ★ ℝ) (a : ★ Arena) (t : Temp)
    extends RegisterModel (sLog k) a t where
  huge_k : Huge k
  fit : Fit a

variable [M : World] [Arith M] [BandRules M] [BandLaw M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} (b : Model k a t)
variable {i : Ix} [Finite i.E]

variable {x y : Roll a t i}
open Wire.Register

include b

omit [BandLaw M] in
theorem Model.huge_unit : Huge (t.unit (sLog k)) := b.good.huge b.huge

theorem live (hx : x.Viable) (K : Band) : Live (sLog k) t (x.band K) := by
  have lim : Limited (x.D x) := by
    rw [D_self b.fit hx,← Band.card_cast]
    exact ((Limited.natCast _).mul b.good.limited).mul (limited_log (by norm_num))
  have p : Free (sLog k) (.id _) (x.band K) (x.band K) :=
    .of_le ((FeeKit.fee_id ..).trans_le (band_D_le b.fit hx hx K)) (lim.div_huge b.huge)
  obtain ⟨e,h,g⟩ := mirror_neg b.fit hx K
  refine ⟨band_caps b.fit x K,p,.of_le ?_ p⟩
  exact (by simpa [g] using (RelabelKit.fee_play h (x.band K)).le)

omit [BandLaw M] in
theorem same_band {A : Wire} {r s : A.Register a} {X Y : b.Obj A}
    (hr : b.Rep r X) (hs : b.Rep s Y)
    (p : r.D s ≤ s.D s + 1 ∧ s.D r ≤ s.D s + 1) : X = Y := by
  have e : zoom (t.unit (sLog k)) (s.D s + 1) = 0 := by
    rw [map_add, ← hs.gap hs,gap_self,zoom_small b.huge_unit Limited.one,add_zero]
  apply le_antisymm <;> apply gap_zero.mp <;> apply le_antisymm _ (gap_nonneg ..)
  · rw [hr.gap hs,← e]
    exact zoom_mono b.huge_unit.nonneg p.1
  · rw [hs.gap hr,← e]
    exact zoom_mono b.huge_unit.nonneg p.2

/-- As in FullBand.Defs: object witnessed by a roll. Here keep exact bands on all K. -/
@[ext]
structure Orb (i : Ix) where
  band (K : Band) : b.Obj (K.wire i)
  witness : ∃ x : Roll a t i, x.Viable ∧ ∀ K, b.Rep (x.band K) (band K)

variable {b} in
def Sounds (x : Roll a t i) (X : Orb b i) := x.Viable ∧ ∀ K, b.Rep (x.band K) (X.band K)

def orb {x : Roll a t i} (hx : x.Viable) : Orb b i where
  band K := b.obj (x.band K)
  witness := ⟨x,hx,fun K => b.rep_obj (live b hx K)⟩

theorem sound (hx : x.Viable) : Sounds x (orb b hx) :=
  ⟨hx,fun K => b.rep_obj (live b hx K)⟩

variable {b} {X Y : Orb b i}

def Orb.raw (X : Orb b i) := X.witness.choose

section
omit [BandLaw M] [Finite i.E]

theorem Orb.sounds (X : Orb b i) : Sounds X.raw X := X.witness.choose_spec

theorem Sounds.viable (h : Sounds x X) : x.Viable := h.1

theorem Sounds.band (h : Sounds x X) (K : Band) : b.Rep (x.band K) (X.band K) := h.2 K

theorem Sounds.uniq (h : Sounds x X) (p : Sounds x Y) : X = Y :=
  Orb.ext (funext fun K => (h.band K).uniq (p.band K))

end

omit [Finite i.E] in
theorem restrict_band {J K : Band} (le : K ≤ J) (X : Orb b i) :
    restrict K (X.band J) = X.band K := by
  have h (B : Band) : ∀ᶠ L in atTop, B ≤ L ∧ restrict B (X.band L) = X.band B := by
    filter_upwards [eventually_ge_atTop B,eventually_atTop.2 (nest b.fit X.raw B)] with L hl p
    exact ⟨hl,same_band b ((X.sounds.band L).crop hl) (X.sounds.band B) p⟩
  obtain ⟨L,⟨jl,p⟩,_,q⟩ := ((h J).and (h K)).exists
  rw [← p,restrict_trans jl le,q]

omit [Finite i.E] in
theorem Sounds.near (hx : Sounds x X) (hy : Sounds y X) : x.Near (sLog k) y := by
  obtain ⟨K,_,p⟩ := approx b.fit hx.viable hy.viable
  apply tiny_div_of_le (PadModel.rd_nonneg b.fit x y) p
  rw [add_div]
  exact Tiny.add ((hx.band K).near (hy.band K)) (Limited.one.div_huge b.huge.sqrt)

theorem Sounds.band_eq (hx : Sounds x X) (hy : Sounds y Y) (h : x.Near (sLog k) y)
    {K : Band} (bd : K.Bounded (sLog k)) : X.band K = Y.band K := by
  refine ((hx.band K).of_near (bd.narrow i) (hy.band K).caps ?_).uniq (hy.band K)
  exact tiny_div_of_le (Wire.Register.rd_nonneg ..) (band_rd_le b.fit ..) h

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
