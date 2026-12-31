module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Encore

/-!
# Ground payments

Width accounting. Ground sheets that shine yield the required payments at
the low chamber. The Era Show itself will be tested at high.
Here we don't yet address that test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

namespace Tune

variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  (g : Tune l a) (t : Terrain l fun _ => a) (j : ℚ)

lemma rate_eq_price (q) : Quest.rate (g.site t) j q = (g.dial j).price t q := by
  rw [price_eq_fee]
  rfl

lemma fee_eq_budget : Quest.fee (g.site t) j = fun q => Almanac.budget ((g.dial j).price t q) := by
  funext q Ω
  rw [Quest.fee, rate_eq_price, mul_comm, Worth.mass, inf_idem]

variable {g t j} {D : Daylight S}
namespace Outlook

variable (h : g.Outlook D t)
include h

lemma continuous_price (j : ℚ) : Continuous ((g.dial j).price t) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  unfold ContinuousAt
  rw [funext (price_eq_fee t g j)]
  exact S.clock.tendsto_fee (fun i => (h.order.domain.pos.trans (h.speed i)).ne')
    (fun _ _ => tendsto_const_nhds)
    (fun i _ => (show Continuous (fun q : PIT.Qty => (q i : ℝ)) from
        Rat.continuous_coe_real.comp (continuous_apply i)).continuousAt)

lemma continuous_budget (j : ℚ) (Ω : Plaque S) :
    Continuous (fun q => Almanac.budget ((g.dial j).price t q) Ω) :=
  (h.continuous_price j).mul continuous_const

lemma snow (pair : g.pair.Good) (pos : 0 < j)
    {q} (w : (g.strait j).Wide q) : Quest.Snow (g.site t) j q :=
  let x := (strait_wide_iff pair j q).mp w
  Quest.snow_of_clear h.good (h.opens pos).clear pos x.1 x.2.1.le x.2.2.le

end Outlook
end Tune

namespace Episode.Ground

variable {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}]
  {I J : Type} {V : UFrame J} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  [Serre.Available.{0}]
variable {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {v : Vox R o.p C} {H : Fleet R o.p}

variable {u : Hut s o l} {x : Tape u.plate v} {sx : x.Slot H}
  {D : Daylight S} {g : Tune l a} {e : Episode l a V} {i : J}
  (b : e.Ground D g i)
  {j : ℚ} (shines : b.Shines sx j) (pos : 0 < j)
include shines pos

lemma good :
    Recipe.Good ((e.bill u i).station frame g.pair.face) (b.sheet sx j)
      (g.strait j).Wide (fun q => Almanac.budget ((g.dial j).price (e.T i) q)) := by
  rw [← Tune.fee_eq_budget]
  exact Quest.Merit.good_on shines (wide := (g.strait j).Wide) fun _ _ =>
    b.outlook.snow b.pair pos

lemma live : Live ((e.bill u i).station frame g.pair.face) (b.sheet sx j)
    (g.strait j).Wide :=
  ⟨_, b.good shines pos, fun Ω => (b.outlook.continuous_budget j Ω).continuousOn⟩

variable [VelocityKit.{0}] {w : Gears}
  [StageKit] [Vacuum.VacuumKit] [CableKit]

lemma paid
    (warm : u.plate.Warm ⟨S.clock.totalDim, w⟩)
    (c : u.plate.Cafe ⟨S.clock.totalDim, w⟩)
    (shows : e.Singing u i g j (ink (e.artist u i g) (b.sheet sx j))) :
    b.Paid sx j where
  playing := b.playing warm sx
  shines := shines
  pay := {
    ready := b.ready warm c
    good := b.good shines pos
    live := b.live shines pos
    shows := shows }

end Episode.Ground
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
