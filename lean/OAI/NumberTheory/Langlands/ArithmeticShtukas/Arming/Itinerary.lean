module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.BronzeLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Gold
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Equity
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Drum
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bonus.Resizes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Task.Priced
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Margin
import OAI.NumberTheory.Langlands.BenchFare

/-!
# Era arming: base pay at the era palette

An itinerary fixes one florist's node, both bonuses to compare and
the joint tariff. With rigging it determines bronze stations in both
orientations. We show that standing bonuses have offers on all
supported drums. Their real discrepancy is coherent with width
resize and satisfies a bound uniform in width.

When the itinerary is sufficiently armed in both orientations,
these facts yield rigidity of pay by the bronze law. Here and in
the arming modules we work at the era stations; in particular the
X and Y plans are the era-native layouts (on X, shrinking first).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arming

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Emission Tempest VHS Mountain Sleeve

private lemma lodge {R : Store} (r : R.Routes) :
    ∃ a, R.act a (plan.Y.seed.eval r.place) ≤ plan.X.seed.eval r.place := by
  let k := plan_sound.x.seed.natEmbedding
  let e := k.trans (Function.Embedding.subtype _)
  refine ⟨r.route e, ?_⟩
  rw [Room.eval_place, Room.eval_place, r.act]
  apply r.mono
  rintro x ⟨n, -, rfl⟩
  exact (k n).2

open Set in
private lemma rigidity {X : Type*} {a b : X → ℂ} {m : X → ℝ}
    (bound : ∀ l : ℂ →L[ℝ] ℝ, ∃ k ≥ 0, ∀ x, |l (a x - b x)| ≤ k * m x)
    (improve : ∀ l : ℂ →L[ℝ] ℝ,
      (∀ x, |l (a x - b x)| ≤ 1 * m x) → ∃ q < 1, ∀ x, |l (a x - b x)| ≤ q * m x) :
    a = b := by
  funext x
  rw [← sub_eq_zero]
  suffices ∀ l : ℂ →L[ℝ] ℝ, l (a x - b x) = 0 from
    Complex.ext (this Complex.reCLM) (this Complex.imCLM)
  intro l
  by_contra ne
  have pos := abs_pos.mpr ne
  obtain ⟨k, nk, hk⟩ := bound l
  have pm : 0 < m x := pos_of_mul_pos_right (pos.trans_le (hk x)) nk
  let S := {k | ∀ x, |l (a x - b x)| ≤ k * m x}
  have pp : ∀ k ∈ S, 0 < k := fun _ h => pos_of_mul_pos_left (pos.trans_le (h x)) pm.le
  have bb : BddBelow S := ⟨0, fun k h => (pp k h).le⟩
  have cl : IsClosed S := by
    unfold S
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.mul continuous_const)
  let r := sInf S
  have hr : r ∈ S := cl.csInf_mem ⟨_, hk⟩ bb
  have hp := pp r hr
  have iff (z w) : |(r⁻¹ • l) z| ≤ w ↔ |l z| ≤ r * w := by
    rw [smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
  obtain ⟨q, hq, better⟩ := improve (r⁻¹ • l) fun y => by rw [iff, one_mul]; exact hr y
  have cut : r * q ∈ S := fun y => by rw [mul_assoc, ← iff]; exact better y
  exact (mul_lt_of_lt_one_right hp hq).not_ge (csInf_le bb cut)

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend]
  [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {S : Finset Nat.Primes}
  {h : Stage g.d.N} {hs : h.size < g.d.N}
  {c : Cumulus W S h hs}
  {I : Type} {U : UFrame I}

structure Itinerary (c : Cumulus W S h hs) (U : UFrame I) where
  B : Pool c
  C : Pool c
  b : Spark g
  i : Node (W.G S (h.next hs)) U
  P : Pact W S (h.next hs)
  ν : Multiplier

structure StandingPay (c : Cumulus W S h hs) (B : Pool c) : Prop where
  pays : B.Pays
  replays : B.Replays c.U c.replay
  resizes : B.Resizes c.drawer .direct

namespace Itinerary

variable (d : Itinerary c U)

structure Standing : Prop where
  capsule : c.Capsule
  moorage : Moorage d.b c.d
  sound : c.v.Sound
  short : d.b.Short
  stem : Stem d.b _ d.i
  B : StandingPay c d.B
  C : StandingPay c d.C
  equity : c.Equity d.B d.C

variable (r : Sweep.Rigging)
variable (ι : Bool)

abbrev pad := d.i.stop d.b.union
abbrev axis := side d.b ι

abbrev drum (ζ : PIT.Qty) : Jewel.Drum c where
  b := d.b
  ι := ι
  B := d.B
  C := d.C
  ν := d.ν
  ζ := ζ
  z := (beam (d.axis (!ι))).slice UpperHalfPlane.I
  zone := (beam_pos _).slice _

abbrev pay (f : ℂ →L[ℝ] ℝ) (w : Multiplier) :=
  d.B.spread d.C f (fun _ => w) (fun _ => d.ν) (d.axis ι) d.b.union d.pad

abbrev crew (_d : Itinerary c U) (w : Multiplier) :=
  vc (W := W) c.d (fun _ : I => w)

abbrev bronze (f : ℂ →L[ℝ] ℝ) :
    Bronze W.bg.N.op ((W.G S (h.next hs)).script.theme I) (fun _ => c.d.s.D)
      U (Worth.Mask g.setup) where
  x := c.diary I
  p := (d.crew mold).p
  s := sequence g
  m := d.i.data
  t := xy d.b ι
  cfg := plan.cfg (d.crew mold)
  o := d.P.temp d.b ι
  r := r
  attend τ := τ.Priced g.setup
  g w := d.P.vb d.b c.d ι U (fun _ => w) d.i.data
  baseFee := d.pay ι f
  feeY := d.pay (!ι) f

private lemma pairs (f) : (d.bronze r ι f).Pairs (d.bronze r (!ι) f) :=
  ⟨rfl, rfl, rfl⟩

lemma slots (f) : ∃ ν, (d.bronze r ι f).baseX.Slots (d.bronze r ι f).cfg.A ν := by
  choose ν fits using fun i => lodge ((d.crew mold).streets i)
  exact ⟨ν, {
    valid := plan_edge.src.layouts (c := d.crew mold)
    smaller w := {
      toGrowth := plan_edge.growth (c := d.crew w)
      back := Filter.Eventually.of_forall fun _ => Set.Subset.rfl
    }
    fits _ := Filter.Eventually.of_forall fits
  }⟩

namespace Standing

variable {d} (s : d.Standing)
include s

lemma offer {ζ : PIT.Qty} (su : (d.axis (!ι)).face.supports ζ) :
    (d.drum ι ζ).Offer :=
  let short := side_short _ (!ι) s.short
  let sub := sub_union d.b (!ι)
  { capsule := s.capsule
    moorage := s.moorage
    short := s.short
    supported := su
    sound := s.sound
    reg := s.B.pays short sub
    reg' := s.C.pays short sub
    replays := s.B.replays
    replays' := s.C.replays
    accord _ rh _ _ hi hj := s.equity rh d.ν short sub hi hj }

variable [Emission.BareLaw] [Price.InitialAPI]

private lemma bound (f) :
    ∃ k ≥ 0, ∀ w, (d.bronze r ι f).Bound w k := by
  have short := side_short _ ι s.short
  have sub := sub_union d.b ι
  have works := Stem.works ι s.stem
  have sl := (beam_pos (d.axis ι)).slice UpperHalfPlane.I
  have law := (bareLaw W.bg.N.op .direct).toBasicLaw
  obtain ⟨k, hk, h⟩ := Bonus.spread_bound law s.sound short
    (s.B.pays short sub) (s.C.pays short sub) f sl
  refine ⟨k, hk, fun w X => ?_⟩
  have h' := h (fun _ => w) (fun _ => d.ν) works X
  have eq := (EraStock.Sound.bench law s.sound short (fun _ => w) works).fare_eq sl
  erw [eq] at h'
  exact h'

lemma rates (f) : (d.bronze r ι f).baseX.Rates (d.bronze r ι f).baseFee := by
  have short := side_short _ ι s.short
  have sub := sub_union d.b ι
  have works := Stem.works ι s.stem
  -- Use `have` to avoid costly unification at a partially inferred pad.
  exact {
    charge w := by
      have h := Bonus.spread_charge (s.B.pays short sub) (s.C.pays short sub) f
        (fun _ => w) (fun _ => d.ν) works
      exact h
    bounded := (s.bound r ι f).imp fun _ h => h.2
    widens le X := by
      have h := Bonus.spread_resize s.B.resizes s.C.resizes f
        (WidthRatio.const le) (fun _ => d.ν) short works
      have hx := congrFun h X
      exact hx
  }

end Standing

variable [Emission.BareLaw] [Price.InitialAPI]
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]

variable {d}

lemma settle [U.CI] (law : BronzeLaw) (s : d.Standing)
    (active : ∀ ι f, (d.bronze r ι f).Active) (w : Multiplier) :
    d.B.read (fun _ => w) (fun _ => d.ν) d.b d.b.union d.pad =
      d.C.read (fun _ => w) (fun _ => d.ν) d.b d.b.union d.pad := by
  let price := ((d.bronze r false 0).baseX.dial w).price UpperHalfPlane.I
  apply rigidity (m := price.mass)
  · exact fun f => (s.bound r false f).imp fun _ h => ⟨h.1, h.2 w⟩
  · exact fun f => law (active false f) (active true f) (d.pairs ..) (d.pairs ..) w

end Itinerary
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arming
