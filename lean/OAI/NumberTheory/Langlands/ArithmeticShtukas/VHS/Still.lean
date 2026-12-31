module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub.Breezy
import all OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub.Breezy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Cordial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.Sounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj.Pace

/-!
# Lag appointments with static colors

The moods in the vertical argument, viewed on log frames, have a particularly
simple weather record. Everything here at any scope.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open LatticeModifications Supply

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  (b : Spark g)


open Filter Topology Nub Gig

abbrev duty : Schedule g.clock :=
  ⟨fun _ => false, b.colors, 0, 0⟩

variable {p : Nat.Primes} (l : g.setup.Scope p)

/-- Climate at the limiting tags. -/
abbrev still := g.plain l (g.lids p) b.colors

variable (hs : b.Short)
include hs

lemma range (p : Nat.Primes) (a) : g.d.Range g.clock (Real.log p) (b.colors a) :=
  (hs.short a).range.mono (Lists.half_le_log p.property.one_lt)

lemma still_fits (f) : (still b l).Fits f :=
  Config.plain_fits (g.lids_standard l _) (fun a _ => range b hs p a)

variable {s : Stage g.d.N}

lemma coast_fits (f) (y : s.Packet) (k : s.Packet → ℤ) (z : Cyc.Pt p) :
    (g.coast l y k z b.colors).Fits f :=
  Config.plain_fits (g.bay_standard y k z) (fun a _ => range b hs p a)

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {y : s.Packet} {k : J → s.Packet → ℤ} {z : J → Cyc.Pt p}

lemma breezy (f) : Breezy g p V f (fun _ => b.colors) :=
  fun _ _ => ⟨_, tendsto_const_nhds, range b hs p _⟩

lemma climate (h : Distant V y k z) (f) :
    Terrain.Climate V f (fun j => g.coast l y (k j) (z j) b.colors) (still b l) :=
  h.climate l (fun a _ => range b hs p a) (fun _ _ => tendsto_const_nhds)

/-- Compatible with reindexing any ages or extending stage reels:
we ask for no deck bounds and no upper bound on the angle refinement.
Thus `degree` and weather can be set up once for both log and stage. -/
lemma cordial {r : U.Branch V} (h : DeepOver r y k z) (d) (f) :
    Cordial d f (fun _ => duty b) r (fun j => g.coast l y (k j) (z j) b.colors) 1 where
  season := h.all.season l (breezy b hs f)
  after _ _ := h.after l (breezy b hs f) _
  quotients := by
    refine ⟨fun _ _ => zero_lt_one, fun a _ => ?_⟩
    have hp : 0 < (duty b).pixel a :=
      mul_pos (g.clock.vol_pos _) (Finset.prod_pos fun _ _ => pow_pos (g.clock.speed_pos _ _) _)
    change Tendsto (fun _ => (duty b).pixel a / (duty b).pixel a) _ _
    rw [div_self hp.ne']
    exact tendsto_const_nhds

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open Filter Topology LatticeModifications Nub

/-!
To issue a common appointment across two eras we also use an auxiliary
mission, with a constant choice of angle data (no matter the year). In
general the log shots are conveniently parameterized as follows; they
include those coming from a branch to a fixed station endpoint index set.
-/

/-- Angle data of a disk mission at all years, with a single argument
axis and lag formulas (year dependence can still be encoded *in* that
axis). The choice of ultrafilter depends on the year. -/
structure Screening (p : Nat.Primes) (H I : Type) where
  J : Type
  over : I → UFrame J
  lag : J → H → ℤ
  spot : J → Cyc.Pt p

namespace Screening

variable {p : Nat.Primes} {H I : Type} (w : Screening p H I)

abbrev Log := Σ _ : I, w.J

abbrev during (U : UFrame I) : UFrame w.Log := U.bind w.over

abbrev branch (U : UFrame I) : U.Branch (w.during U) := .left U w.over

abbrev Active (U : UFrame I) (y : H) :=
  ∀ᶠ i in U.f, Sound (w.over i) y w.lag w.spot

lemma Active.overLog {w : Screening p H I} {U : UFrame I} {y} (h : w.Active U y) :
    SoundOver (w.branch U) y (fun j => w.lag j.2) (fun j => w.spot j.2) := by
  refine h.mono fun i hi => ?_
  have t : Tendsto (fun j : w.Log => j.2) ((w.branch U).over i).f (w.over i).f := fun _ hz => hz
  exact hi.reindex t


variable {I' N : Type} {U : UFrame I} {V : UFrame N}

abbrev repeatAt (f : I' → I) : Screening p H I' :=
  ⟨w.J, w.over ∘ f, w.lag, w.spot⟩

lemma Active.repeatAt {w : Screening p H I} {y} (h : w.Active U y)
    {U' : UFrame I'} {f} (hf : Tendsto f U'.f U.f) : (w.repeatAt f).Active U' y :=
  hf.eventually h

abbrev sweep (r : U.Branch V) (k : N → H → ℤ) (z : N → Cyc.Pt p) : Screening p H I :=
  ⟨N, r.over, k, z⟩

lemma sweep_active {r : U.Branch V} {y : H} {k} {z : N → Cyc.Pt p} (h : SoundOver r y k z) :
    (sweep r k z).Active U y := h

/-- Repeating the actual coordinates through a full mission. Log bridge
used when invoking appointment issuance. -/
lemma sweep_traces {r : U.Branch V} {k : N → H → ℤ} {z : N → Cyc.Pt p}
    {L : Type} {D : UFrame L} (c : V.Branch D) :
    Gig.Traces ((sweep r k z).branch U) (r.trans c) (fun l => ⟨r.base (c.base l), c.base l⟩) :=
  (show Gig.Traces ((sweep r k z).branch U) r (fun n => ⟨r.base n, n⟩)
    from (Gig.Traces.inverse r).traces).trans (Gig.Traces.extend r c)

abbrev unit : UFrame Unit := ⟨pure ()⟩

abbrev sprout (U : UFrame I) : unit.Branch U where
  base _ := ()
  over _ := U
  back _ := .of_forall fun _ => rfl
  eventually_iff := Iff.rfl

/-- A screening usable independently of an episode's own years. We can
pick one just from lag trajectories towards a fixed packet: only the
angle mission will be used, not the actual charge lift via this path. -/
theorem blind (p : Nat.Primes) [Finite H] (y : H) :
    ∃ w : Screening p H Unit, w.Active unit y := by
  let r := VTraj.after p y unit (fun _ => ⟨1, zero_lt_one⟩)
  exact ⟨sweep r VTraj.lag VTraj.z,
    .of_forall (fun i => (VTraj.pace p y unit _ i).sound y)⟩

lemma Active.blindly {w : Screening p H Unit} {y} (h : w.Active unit y) (U : UFrame I) :
    (w.repeatAt fun _ => ()).Active U y :=
  .of_forall (fun _ => h)

end Screening

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
