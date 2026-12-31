module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Varprobe
public import OAI.NumberTheory.Langlands.LatticeModifications.Shake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Mounted
import OAI.NumberTheory.Langlands.LatticeModifications.Tender
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandTurn

/-!
# Trial verdicts even for post-lag offsets

`eligible_frozen`: recovers an eligible pre-motion
when the pre-motion is chosen **on** the lag timeline.
`varprobe`: the post-lag sites and measurements, exact offsets.
`after`: verdicts there. Here besides rank-trial success and
eligibility (just on that lag timeline), use jitter credential.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open ArithmeticIntersections

open LatticeModifications Supply AssayRun
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {s : Stage g.d.N} {I : Type}

open Hall
variable (W : Pallas g) {S : Finset Nat.Primes} {k : Sweep I s.Packet} {U : UFrame I}
variable (S) (τ : Fold W.T s.Axis)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) {e : Excursion g W.T.K s k.Times}
    (hd : e.d.p ∉ g.S₀)

lemma fitting_after (he : e.Eligible S (k.during U) (x.reindex Sigma.fst)) (hk : k.Escapes U) :
    Terrain.Fitting (k.during U) x.shape (varprobe W S τ x e hd).site := by
  apply Config.plainLag_fitting
  · exact hk.mono fun _ hi => hi.eventually_nonneg.mono fun _ hj _ => hj _
  · intro a ha
    obtain ⟨t,ht,hr⟩ := he.all a ha
    exact ⟨t,hr,ht⟩

lemma shake (he : e.OK S (k.during U)) {δ : I → ℝ} (pos : ∀ i, 0 < δ i) :
    ∀ᶠ j in (k.during U).f,
      Terrain.Shake x.shape ((direct W S τ x (frozen e) hd k).site j)
        ((varprobe W S τ x e hd).site j) (δ j.1) := by
  refine (fiber_hue he).mono fun i hi => ?_
  have a : ∀ᶠ j in (k.frame i).f, ∀ c ∈ x.shape,
      dist (e.hue ⟨i,j⟩ (x.colors i c)) ((frozen e).hue i (x.colors i c)) < δ i :=
    (eventually_all_finset _).mpr fun _ _ => Metric.tendsto_nhds.mp (hi _) _ (pos i)
  exact a.mono fun _ hj => ⟨rfl, fun _ _ => rfl, fun c hc => (dist_comm _ _).trans_lt (hj c hc)⟩

theorem mounted_after [ScopeAPI W.T]
    (he : e.Eligible S (k.during U) (x.reindex Sigma.fst)) :
    ∀ᶠ j in (k.during U).f,
      Mounted W (x.reindex Sigma.fst) e hd j (k.turns j.1 j.2)
        ((varprobe W S τ x e hd).site j) :=
  let k' : Sweep k.Times s.Packet :=
    ⟨k.J, fun j => k.frame j.1, fun j => k.turns j.1⟩
  (mounted W S τ _ e hd k' he).mono fun j hj => hj j.2

variable {W S τ x}
  [VelocityKit.{0}] [W.T.SecantLaws] [RankQuotients.{0}]
  {hS : g.S₀ ⊆ S} {L : Loupe I}
  {p : I → (W.bg.script g.setup (W.gsys S s)).Plan}

theorem after
    (v : Success W S hS τ x p L)
    (he : e.Eligible S (k.during L.frame) (x.reindex Sigma.fst)) (hk : k.Escapes L.frame)
    (inc : (W.o e.d hd).Income (W.scope e.d hd))
    (jit : (W.o e.d hd).Shakes (W.scope e.d hd)) :
    ∃ t, LagRun L x.shape (varprobe W S τ x e hd) t p := by
  have fit := fitting_after W S τ x hd he hk
  obtain ⟨t, tf, cl⟩ := fit.limit
  refine ⟨t, v.calibrated, cl, tf, fit.fits,
    fun A sub s => ⟨varprobe_works W S τ x hd he.ok hk, ?_⟩⟩
  intro cut take
  obtain ⟨t',run⟩ := v.run (eligible_frozen he) k hk
  have cert := (run.verdict A sub s).verdict (takes_frozen W S τ x hd he.ok take)
  refine ofPrize inc cert.calibrated cl tf sub s ?_
  have on := cert.calibrated.on sub
  refine (Terrain.pass_iff _ (cl.valid on) _).mp ?_
  refine (jit run.climate on ?_ cut).mp ((Terrain.pass_iff _ cert.valid _).mpr cert.prize)
  exact fun ε pos => shake W S τ x hd he.ok (δ := ε ∘ L.zoom) (fun _ => pos _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial
