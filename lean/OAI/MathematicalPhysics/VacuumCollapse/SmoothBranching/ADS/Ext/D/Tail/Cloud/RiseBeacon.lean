module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud.PbMesh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.GalleryClear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Knot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Guest geometry of the wake

The guest participates in both wakes (extension and renewal in ADS
dann). It has its own depth scale; here, criteria for it to fit with
the varying widths on the wakes.

* The guest multipliers are good for the Cloud.
* Guest geometry responds on Cloud probes.
* The guest ruling earns a Wish. Since both wakes will be truncated
  at little depth it's important that a move can't go even shallower
  there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc G Silo Silo.Passport Geo

variable [Request] [Design] [Forecast] [Zoom]

/-- Fit of the widths when seeing the guest. -/
structure Gambit (c : Cloud) (i : Issue) (v : ℝ) : Prop where
  same : c.b = i.ann
  valid : c.Valid v
  margin : c.Margin v (Depth.D0 i.y.x) (airGap i)
  stride (p d) : c.sees p d → Depth.W i.y.x ≤ d →
    0.6 * Depth.W i.y.x ≤ c.t d ∧ 1.01 * Depth.W i.y.x ≤ c.rx d

variable {c : Cloud} {i : Issue} {v : ℝ}

/-! ## Multiplier criterion -/

private theorem area {x} (hx : x ∈ i.area) : Price (Depth.W i.y.x) (i.h.level x) := by
  have a := hx.2 1 zero_lt_one
  rw [map_one] at a
  have b : ExactPrice (Depth.W i.y.x) i.y.nextDial.W := ExactPrice.mon _
  exact (show Price (Depth.W i.y.x) ((4+1)*i.y.nextDial.W) by ezprice [b]).of_abs_le (a.trans (le_abs_self _))

private theorem toll {t : Toll} {u} (h : t.Valid i.y.year u) :
    0 ≤ t.wide ∧ t.wide ≤ airGap i / 10 ∧ t.wide + 2*t.η ≤ airGap i := by
  unfold Toll.wide
  have m : (0 : ℝ) ≤ c 60 := Nat.cast_nonneg _
  have b := mul_le_mul_of_nonneg_right h.fee_max m
  refine ⟨mul_nonneg h.fee_nonneg m, b.trans ?_, (add_le_add_left b _).trans ?_⟩ <;>
    xpay i.y.pos [h.η]

private theorem guest_cool (g : c.Gambit i v)
    {f} (hf : G.Wax i f) :
    c.Cool (fun z => f z.2) where
  axial _ _ _ _ _ _ := rfl
  wx p d hp _ _ _ := by
    intro q hq maps
    let r := fun t => (q t).2
    have booth {t} (ht : t ∈ delta) : r t ∈ c.booth p d := (maps ht).2
    have seen {t} (ht : t ∈ delta) : c.sees (r t) d := g.valid.row hp (booth_row (booth ht))
    by_cases e : Depth.W i.y.x ≤ d
    · rw [g.same]
      apply hf.arc r
      refine ⟨hq.snd, fun t ht => g.same ▸ (seen ht).1, ?_⟩
      intro t ht j
      have a : High ((c.stool p d).fee j) (r t j - r 0 j) := by
        simpa only [sub_sub_sub_cancel_right] using (booth ht j).sub (booth zero_mem_delta j)
      obtain ⟨tang,rad⟩ := g.stride p d hp e
      refine a.mono ?_
      fin_cases j
      · exact tang
      · exact tang
      · exact rad
      · exact tang.trans (g.valid.cheap hp _)
    · refine (Arc.const 0).congr (fun t ht => Eq.symm ?_)
      by_contra hn
      have a : Price (Depth.W i.y.x) (c.b.level (c.b.pocketChart (r t))) := by
        rw [g.same] at hn ⊢
        exact area (hf.support hn)
      exact e (g.valid.fee_le (seen ht) a)

namespace Gambit
variable (g : c.Gambit i v)
include g

theorem wax {f} (hf : G.Wax i f) :
    c.tape 0 (fun _ z => f z.2) :=
  ⟨fun _ => LiftsOn.id.snd.post hf.uniform.lifts, guest_cool g hf⟩

variable {t : Toll} {u σ : ℝ}

theorem clear (ht : t.Valid i.y.year u) (le : σ ≤ t.η) :
    ClearG i (Passport.plus t c.rays) t σ := by
  rintro q ⟨hq,hb⟩ ⟨k,hk,ha⟩
  dsimp only
  rw [←g.same]
  refine g.valid.probe g.margin ?_ (hq.resolve_left hb) hk ?_
  · exact le_trans (by gcongr) (toll ht).2.2
  · rw [g.same]; exact area ha

/-! ## Sweeps of the guest -/

open Geo.Echo Silo.Passport.LongBand G.Head
variable [Pen.Press] [Camera] [Flute] [Heads] [CameraLaw] [E.Size] [Maker]
variable [Office] [Company] [Geo.Echo] [Jump]

theorem wish (hi : i.Credible) (ht : t.Valid i.y.year u)
    (j) (made : Made (Office.geo i j)) {m : DSL.Move} (hm : m.Legal t.wide)
    {R} (go : ∀ x ∈ c.Z, ∀ y, Step i x y → y ∈ R) :
    c.Wish (rideOp (fun _ => Office.geo i j) m) R := by
  obtain ⟨a,ha⟩ := CameraLaw.album (photo i) (hi.ready.picture 0)
  rw [Company.geo, Issue.chord, roll_east hi a] at made ⊢
  have s := spun ha j
  have e : (skein a j).fee = Depth.D0 i.y.x := fee i

  refine g.valid.wish_short s g.same.symm (fun _ => (skein a j).holds)
    (fun _ => made) ?_ ?_ (toll ht).1 (toll ht).2.1 hm ?_
  · rw [e]
    exact g.margin
  · intro _ x _ h
    rw [e,g.same]
    exact area (pad ha j h)
  · intro p q leg
    rw [g.same]
    exact fun hp => go _ hp _ (swoop hi ha (leg.swoop s (skein a j).holds))
end Gambit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud
