module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
open OAI.NumberTheory.Transcendence.PeriodBounds

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DiskLaw.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Robust.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

open Nonstandard ValuedLattice Filter
section

open StateSpace Topology LimitStates FullBand.CalibrationTest OAI.NumberTheory.Transcendence.Schanuel.CAT

private theorem proxy_side {a : Arena} [a.FlagInterpolation] [a.Fold] {I : Type} [Finite I]
    {t : Therm} {x : StateSpace a t I} {p q s}
    (hp : x.Proxy p) (hq : x.Proxy q) (hs : x.Proxy s) :
    ∀ᶠ n in atTop, Arena.D (p n) (q n) ≤ Arena.D (s n) (s n) + 1 := by
  have h := (hp.tendsto_D hq le_rfl).sub (hs.tendsto_D hs le_rfl)
  rw [sub_self] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with n hn
  simpa using! (sub_le_iff_le_add'.mp hn)

class BeltData (M : World) [Arith M] : Prop where

  center {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {u : Belt a t i} (tight : u.Tight) (h : ∀ w, (u w).Viable) :
    u.hub.Viable ∧ ∀ J, ∃ K : Band, J ≤ K ∧ ∃ v : (K.wire i).Rim a,
      (∀ w, v w = (u w).band K) ∧
      let y := u.hub.band K
      v.hub.D y ≤ y.D y + 1 ∧ y.D v.hub ≤ y.D y + 1

theorem BeltData.event : ∀ᵂ M, BeltData M := by
  eventually M =>
  constructor
  all_goals transfer
  all_goals rintro a ⟨_,⟨_⟩⟩ t i

  intro u tight h
  let B : Batch Unit := ⟨⟨pure (),fun _ => 0,fun _ => le_rfl⟩,fun _ => a⟩
  let : B.VanishingBatch :=
    { flare := fun _ => inferInstanceAs a.FlagInterpolation
      fold := fun _ => inferInstanceAs a.Fold
      weight := tendsto_const_nhds }
  let I := i.α × Bool
  have nice : (disk B t I).Nice (i := ()) u := ⟨u.continuous,tight⟩
  have prox := (FullBand.diskWorks B t I).proxy nice
  rw [disk_ring] at prox
  rw [show (fun n => (disk B t I).listen (i:=()) u (radial n)) = _ from
    funext fun n => disk_listen (B:=B) (i:=()) u (radial n)] at prox
  refine ⟨⟨prox.localized,wClosed_Maxwell u (fun w => (h w).2)⟩,fun J => ?_⟩
  have can := Proxy.canonical prox.localized
  obtain ⟨n,r,p,q⟩ := (J.eventually_radius.and
    ((proxy_side prox can can).and (proxy_side can prox can))).exists
  exact ⟨Region.radius n,r,onRibbon (B:=B) (i:=()) u (radial n),fun _ => rfl,p,q⟩

export BeltData (
  center)

end

variable [M : World] [Arith M] [BandRules M] [BandLaw M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : Model k a t}
variable {i : Ix} [Finite i.E]

theorem sound_hub [BeltData M] {u : Belt a t i} (tight : u.Tight) (X : CircleFactor → Orb b i)
    (hx : ∀ w, Sounds (u w) (X w)) :
    ∃ X₀ : Orb b i, Sounds u.hub X₀ ∧ ∃ᶠ K in atTop, b.Centers (fun w => (X w).band K) (X₀.band K) := by
  obtain ⟨h,f⟩ := center b.fit tight fun w => (hx w).viable
  refine ⟨_,sound b h, frequently_atTop.2 (fun J => ?_)⟩
  obtain ⟨K,le,v,g,r⟩ := f J
  have e (w) : b.Rep (v w) ((X w).band K) := g w ▸ (hx w).band K
  refine ⟨K,le,?_⟩
  rw [← same_band b (b.rep_obj (live_hub fun w => (e w).live)) ((sound b h).band K) r]
  exact .mk e

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
