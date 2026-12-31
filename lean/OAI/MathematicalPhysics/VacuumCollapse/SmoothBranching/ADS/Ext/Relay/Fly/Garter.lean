module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.GlideGarterBuckle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEmber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.ShuttleContract

/-!
# Putting on the glider garter

Final timing and assembly; see `Buckle` for the quantitative part.
We use the bare geodesic protocol (`Running`) for the finer lens
measurements; `Ember` gives shot quality in our path before breeze.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Garter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith
open ZoomCalc T.Glide Stage Silo DSL Lens

/-! ## Timing -/

variable [Request] [Design] [Forecast] [Block]

section
variable [Zoom] [Desk] [Calendar]

def W : ℝ := Calendar.dw * s 650

lemma nn : 0 ≤ W := mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _)

lemma swell {y : Slip} (g : Capital y) : 10^100 * W < y.dialPrices.Δ := by
  have k : (1 : ℝ) ≤ c 60 := by exact_mod_cast c_pos (q := 60) (by decide)
  have e : 10^100 * W < y.year.η := g.η
  have pos : 0 < y.year.η := by rarith [nn, e]
  rarith [pos, e, g.Δ, k*pos]

private theorem small {q : ℚ} (hq : Slot.Valid q) (q' : q < 650) :
    Calendar.dw * ↑(s q) ≤ W :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    ((Slot.lt_step _).le.trans (s_step hq (by decide) q'))) Calendar.dw_nonneg

variable [Bell] [AlmanacTables]

lemma margins {u : Stagebill} {k} {t} (s : Audit u)
    (r : Roomy t u.i u.b.slip u.w k Role.fly.rank) :
    100 * u.b.slip.dialPrices.Δ ≤ t.cap ∧ t.wide ≤ t.cap := by
  have g := s.means (.inl r)
  have live : t.fee = t.η := g.fee.resolve_right (fun x => (by decide : ¬ 6 ≤ Role.fly.rank) x.1)
  have w : 0 ≤ Calendar.dw * ↑(SmoothBranching.ADS.s 650) := nn
  have nz : 0 < t.cap := by rarith [live, w, g.η, g.cap_fee]
  have a := (s.margin r).2.resolve_left nz.ne'
  have b := swell s.capital
  have we : t.wide ≤ u.b.slip.year.η * c 60 :=
    mul_le_mul_of_nonneg_right (live.le.trans g.η_bound) (Nat.cast_nonneg _)
  exact ⟨by rarith [a, b, nn], by rarith [we, s.capital.Δ, b, nn, a]⟩

end

variable [T.Ridge] [Loop] [Cap] [Aperture] [Vista] [T.Bridge.Outlook] [Bell] [Geod.RoundTheory]

section
open scoped KArith
variable [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province}

lemma duration (g : p.Depot) (m : Model) : range p.hall m ≤ 2 := by
  obtain ⟨_, e⟩ := g.echo
  cases m <;> dsimp only [range]
  · karith [e.regular.offR.2]
  · karith [e.regular.offL.2]
  · have t := K.real_strictMono.monotone Real.pi_le_four
    rw [map_ofNat] at t
    change K.pi ≤ 4 at t
    karith [t]

lemma tiny {y : Slip} (g : p.Depot) (h : Capital y) :
    Tiny (allowance p.hall) (y.dialPrices.Δ / 1000) := by
  unfold allowance
  refine ⟨inv_pos.mpr (pow_pos g.d_pos _), ?_⟩
  rw [← g.pow_d]
  have goal : Calendar.dw * ↑(s 610) ≤ y.dialPrices.Δ / 1000 :=
    (small (by decide) (by decide)).trans (by rarith [swell h, nn])
  exact (g.mag.exactPrice _).low.inv.mono (neg_le_neg goal)

end

/-! ## Contract -/

variable [Margin] [Rider] [Spindle] [FlightTheory]
variable [Cinema] [PiecerAll] [Show] [Fit]

theorem fasten [Province.Trust] [Cash] [Lining] [Shuttle] [Running] [Ember]
    [ArcTheory] [GenericTheory] [PreciseTheory] : Garter := by
  constructor
  intro _ _ _ _ p u a t hp hu role g
  have color := g.plays
  rw [Take.plays, role, Fit.eq, Show.colors] at color
  have loaded : Loaded a u := ⟨g.eq, role, color⟩
  have valid : Take.Valid a p := ⟨g.plays, u.i, u.w, by rw [g.eq]; exact hu⟩
  have room := g.roomy
  rw [role] at room

  have spindle := Shuttle.pencils hp hu loaded
  have solo := Lining.runs hp hu role g
  obtain ⟨P, scene⟩ := Lining.scene hp
  have dressed := Ember.dressed hp hu g.pays
  have audit := Cash.audit hp hu
  have cap : Capital a.b.slip := by rw [g.eq]; exact audit.capital
  have hall : a.b.hall = p.hall := by rw [g.eq]; exact hu.hall
  have limits : 100 * D a ≤ t.cap ∧ t.wide ≤ t.cap := by
    rw [D, g.eq]
    rw [g.eq] at room
    exact margins audit room

  refine Hem.bound (h := (a.costume t).h) (P := P a) {
    cut := spindle.cut
    dialed := spindle.dialed
    nn := le_trans (by rarith [nn]) (swell cap).le
    scale := ExactPrice.mon _
    lap := by rw [hall]; exact duration hp.depot _
    tiny := by rw [hall]; exact tiny hp.depot cap
    cap := limits.1
    wide := limits.2
    toIlluminated := scene.lit valid role
    wired := ?_
    solo e v := (dressed.calm v).shot e
    marker := ?_
  }
  · intro X q v z c b e
    exact Running.protocol hp hu loaded room
      ⟨b.labels.1, fun _ hu => (b.labels.2 _ hu).mono b.thin⟩
      ⟨b.ratio.1, fun _ hu => (b.ratio.2 _ hu).mono b.thin⟩
      b.quiet b.engaged
  · rintro e v w ⟨b, hb, l⟩
    have k := K.real_strictMono hb
    rw [map_zero] at k
    exact ((solo.fit.broad e).groom v).check (.inl (.inl ⟨_, k.trans_le l⟩))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Garter.fasten

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Garter
