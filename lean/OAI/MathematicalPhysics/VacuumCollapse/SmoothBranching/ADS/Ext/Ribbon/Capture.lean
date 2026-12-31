module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Gig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice

/-!
# Capture optical response profiles

Check the capture criterion `Crop` on readings for `Gig` profiles.
In particular an illuminated probe at lease width (plus tip,
admissible) gives an actual gig probe, by controlling variation of
the actual position at this width. Momentum variation is cheaper,
handled by the knot wage. And for invariance under twin steps
use posed frame equivariance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL ZoomCalc WZ Pass Credit
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Venue} (w : e.Wings)
local notation "G" => e.gear (Subtype.val (Prod.fst w))
local notation "F" => e.wing w
local notation "T" => e.y.aim e.j 135000

abbrev tileClock (p : Pos) : Clock Tone.Tick := fun _ => clk w p

/-- Sample at tile clock on pose, with frame-sent momentum. -/
def sample (Y : Report OH) (ξ : KnotFrame.Y) : Fiber :=
  fun X p => Y p.1 X (tileClock w p) (actual F p, (station w p).send ξ)

variable {w} {r : Tray} {s : Spool} {a : Addr e.y} {l l' : Lease} {k : Rate e.y}

theorem Hum.widen {v x f} (h : Hum l k v x f) (hw : l.Widens l') : Hum l' k v x f := by
  refine ⟨fun t => ?_, fun hx => h.mute (fun hx' => hx (hw.air _ hx'))⟩
  rcases h.morph t with h0 | ⟨j, hj, hm⟩
  · exact .inl h0
  refine .inr ⟨j, ?_, hm⟩
  rcases hj with h0 | ⟨i, hi, hi'⟩
  · exact .inl h0
  · exact .inr ⟨i, hw.keys hi, hi'⟩

variable [ArcTheory] [ChartTheory] [KnotFrame.Theory]

namespace Booth
variable (h : Booth r w s)
include h

omit [KnotFrame.Theory] in
/-- Use sharp variation in actual spacetime coordinates for the
gig width test, starting from a pose-probe with this width. -/
theorem probe
    (hl' : l'.Good e.y e.j) (wide : l.Widens l')
    (S : l.S + Gig.tip e.y ≤ l'.S) (u : l.u + Gig.tip e.y ≤ l'.u)
    {X : K → Dials} {p} (fx : Flight T X) (hp : Probe F l'.S l'.u p) (d : Day w s (p 0)) :
    (Gig.mk w.1 a).Probe l (fun t => (p t).1) X (fun t => tileClock w (p t))
      (fun t => actual F (p t)) :=
  have path := h.toLoomBase.flight_actual hl'.range hp (h.on d)
  ⟨hp.arc.fst, fx.arc, path.arc,
   fun _ ht => (hp.v ht).mono S, fx.mapsTo, (path.mono S).mapsTo,
   w.2, _, _, hp.arc.snd.fst, hp.arc.snd.snd,
   fun _ ht => (hp.lam ht).mono u,
   fun _ ht => (hp.mono wide.S wide.u).a ht,
   fun _ ht => ⟨h.on (h.near_lit hl'.range (hp.near ht) d), rfl, rfl⟩⟩

open Rotate (Iso)

/-- Capture a silk sample with room for the tip. Then
`Crop.weft` under air condition. -/
theorem crop {a : Addr e.y} {l k q Y} (sy : (Gig.mk w.1 a).Silk l k q Y)
    (jump : ∀ {v v' u n}, e.group.Jump v v' u n →
      let i := Iso.az u n
      ∀ θ t z, z ∈ zone → Y v' θ t (i.pos z.1, i.m *ᵥ z.2) = Y v θ t z)
    {l' : Lease} (hl' : l'.Good e.y e.j) (wide : l.Widens l')
    (S : l.S + Gig.tip e.y ≤ l'.S) (u : l.u + Gig.tip e.y ≤ l'.u)
    {ξ : KnotFrame.Y} (price : Price 0 ξ)
    (zone : ∀ p : Pos, Noon w s p → ExactPrice 0 ((station w p).send ξ)) :
    Crop w s l' k (sample w Y ξ) := by
  let z (p : Pos) := (actual F p, (station w p).send ξ)
  have hz (p) (d : Noon w s p) : z p ∈ Credit.zone := zone p d
  refine
    { twin := ?_
      dials := fun d => sy.tone _ _ _ (hz _ d)
      lifts := ?_
      arc := ?_
      song := fun d => Hum.widen (sy.song _ _ _ (hz _ d)) wide }
  · intro p r' X t d
    obtain ⟨_, _, j⟩ := h.toLoom.act t (day_of_noon d)
    dsimp only [sample]
    rw [j.actual, j.frame.send ξ]
    refine (jump j.jump X _ _ (hz p d)).trans ?_
    rcases j.clk with i | plain
    · have m : CartInt (tileClock w r' - tileClock w p) := fun _ => i
      simpa using sy.tile _ _ _ (hz p d) (tileClock w p) _ m
    · exact (sy.untiled plain _ _ _ _ (hz p d)).trans (sy.untiled plain _ _ _ _ (hz p d)).symm
  · have lz : LiftsOn z {p | Day w s p} :=
      (actual_day h.toLoom).lifts.pair (h.send ξ).lifts
    let D := {x : Dials × Pos | Lit w s 0.031 0.611 x.2}
    have d x (hx : x ∈ D) : Noon w s x.2 := Lit.mono hx (by norm_num) (by norm_num)
    have path : LiftsOn (fun x : Dials × Pos => (x.2.1, x.1, tileClock w x.2, z x.2)) D :=
      .pair (.fst (.snd .id)) (.pair (.fst .id) (.pair
        (.pi fun _ => h.clk_lifts.comp (.snd .id) (Set.mapsTo_univ ..))
        (lz.comp (.snd .id) (fun _ hx => day_of_noon (d _ hx)))))
    exact sy.well.lifts.comp path fun _ hx => ⟨trivial, trivial, trivial, hz _ (d _ hx)⟩
  · intro X p fx hp noon
    have d := day_of_noon noon
    have path := h.send_flight price hl'.range hp d
    have b : e.y.aim e.j 130000 ≤ l'.S - KnotFrame.fee (G).b := by
      show _ ≤ _ - 10 ^ 4 * e.y.charge
      exact le_trans (by yearprice []) (sub_le_sub_right hl'.S_lo _)
    exact sy.arc (h.probe hl' wide S u fx hp d) path.arc (zone _ noon) (path.mono b).mapsTo

end Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon
