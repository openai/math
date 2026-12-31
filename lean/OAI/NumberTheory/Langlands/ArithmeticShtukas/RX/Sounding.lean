module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Stereo
import OAI.NumberTheory.Langlands.Porthole.TagMetric

/-!
# Vertical feedback via the Stage forecast

Fixed-duration live-read distance comparisons over the pieces
(`Sounding`) suffice for trajectory tuning. Horizontality gives
preservation on parent axes even for a given piece alone. Then
short/long laws compare across durations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open scoped Ac
open FundamentalCurve LatticeModifications Filter _root_.Topology Display Showroom WireSys Low Diagonal

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {L : T.Lock} {p : Nat.Primes}

variable {k : Fieldkit B} {d : Place.Actual k.bg p}
variable {F : WireSys B.R.N}
variable {J : Type} [Finite J]
variable (c : Tuner L p F d.R d.emb)
variable {I : Type} (U : UFrame I) (n : I → Mark p)

local notation "P" => L.prod (Option J)

variable {K : Type} [Finite K]
variable (y : J) (e : Option K ↪ Option J) (merge : Option J → Option K)
variable (res : (L.prod (Option J)).Spec (L.prod (Option K)))

local notation "H" => L.prod (Option K)
local notation "inc" => L.reindex e

variable {S : Store.{0}} {W : ChartBook S} {M : PackOn W B.R.N}
variable {A AH : Stock B.R.N.op S} (g : Console M.op (L.prod (Option J)).op A)
variable (j : Console M.op (L.prod (Option K)).op AH)
variable {Z : Cloud} {G : TFun B.R.N.op Z.N} (w : Weather A AH Z G)
variable {X : B.R.N}

/-- Weather distance at blank cuts. -/
def bar (u : ℝ) (x z : (P).pred X) : ℝ :=
  dist (w.cut u (blank g x)) (w.cut u (blank g z)) / u

structure Sounding (c : Tuner L p F d.R d.emb)
    (y : J) (U : UFrame I) (n : I → Mark p) (ls : I → J → ℤ)
    (pick : I → Pickup d.toPodium P)
    (u : ℝ) : Prop where
  positive : 0 < u
  spec : EvSpec U.f pick
  hits : Hits c y U n ls pick
  read {X : B.R.N} (x z : (P).pred X) :
    Tendsto (fun i => separation (d := d) (G := P) (n i) (pick i) x z) U.f (𝓝 (bar g w u x z))

section

omit [GenericKit] [T.ProductLaws]

local notation "pairing" => g.tie j res.op (Emb.op inc)

omit [Wires.ExtensionKit] in
theorem bare_enter (x : (H).pred X) :
    (pairing).inc.sb (blank j x) = blank g (inc x) :=
  Amplifier.liftEmb_base j.full g.amp (inc).op ((H).toOp X x)

omit [Wires.ExtensionKit] in
theorem bare_exit (x : (P).pred X) :
    (pairing).res.sb (blank g x) = blank j (res.sp x) :=
  Amplifier.liftSpec_base g.full j.amp res.op ((P).toOp X x)

omit [Wires.ExtensionKit] in
private theorem db (x z : (P).pred X) :
    dist (blank g x) (blank g z) = dist x z := by
  rw [blank, blank, Emb.dist_app]
  exact (P).dist_toOp ..

theorem bar_horizontal (laws : w.Laws (pairing)) {u} (hu : 0 < u) (x z : (H).pred X) :
    bar g w u (inc x) (inc z) = dist x z := by
  rw [bar, ← bare_enter e res g j, ← bare_enter e res g j,
    ← laws.horizontal hu, ← laws.horizontal hu]
  exact (((Z.R.port hu).pull G).dist_tag ..).symm.trans
    ((Emb.dist_app (w.hor hu) (blank j x) (blank j z)).trans (db j x z))

theorem bar_long [A.Sound] (hw : w.Long) (x z : (P).pred X) :
    Tendsto (fun u => bar g w u x z) atTop (𝓝 (dist x z)) := by
  have : dist x z = @dist (Sb (A.F X.op)) _ (blank g x) (blank g z) := by
    rw [← db g]
    exact (A.port.dist_tag ..).trans (by rw [Stock.Sound.unit, div_one]; rfl)
  rw [this]
  exact hw ..

theorem bar_short (laws : w.Laws (pairing)) (x : (P).pred X) :
    Tendsto (fun u => bar g w u x (inc (res.sp x))) (𝓝[>] 0) (𝓝 0) := by
  have h := laws.short (blank g x)
  erw [bare_exit, bare_enter] at h
  exact h

end

omit [Wires.ExtensionKit] [GenericKit] in
private theorem piece_tendsto {I O : Type} {V : UFrame O} {U : UFrame I} (b : V.Branch U)
    {f : I → ℝ} {a : O → ℝ} {z}
    (h : Tendsto a V.f (𝓝 z)) (hf : ∀ᶠ o in V.f, Tendsto f (b.over o).f (𝓝 (a o))) :
    Tendsto f U.f (𝓝 z) := by
  intro s hs
  change ∀ᶠ i in U.f, f i ∈ s
  apply b.eventually_iff.mpr
  filter_upwards [h.eventually (eventually_eventually_nhds.mpr hs), hf] with _ hi hj
  exact hj.eventually hi

variable {c U n y g w}
variable {O : Type} {V : UFrame O} {ls : I → J → ℤ}
variable {pick : I → Pickup d.toPodium (L.prod (Option J))}

theorem stereo_weather [A.Sound] (hw : w.Long)
    (b : V.Branch U) {duration : O → ℝ}
    (hl : Tendsto duration V.f atTop)
    (good : ∀ᶠ o in V.f, Sounding g w c y (b.over o) n ls pick (duration o)) :
    Stereo c y U n ls pick := by
  constructor
  · constructor
    · constructor
      · exact fun X => b.eventually_iff.2 (good.mono fun _ h => h.spec.top X)
      · exact fun X => b.eventually_iff.2 (good.mono fun _ h => h.spec.bot X)
      · intro _ _ a _ _ l
        exact b.eventually_iff.2 (good.mono fun _ h => h.spec.inc a l)
      · intro Y _ x
        exact b.eventually_iff.2 (good.mono fun _ h => h.spec.cyl Y x)
      · exact fun x => b.eventually_iff.2 (good.mono fun _ h => h.spec.rank x)
    · intro _ x z
      exact piece_tendsto b ((bar_long g w hw x z).comp hl) (good.mono fun _ h => h.read x z)
  · constructor
    · intro i hi _ x
      exact b.eventually_iff.2 (good.mono fun _ h => h.hits.quiet i hi x)
    · exact fun x => b.eventually_iff.2 (good.mono fun _ h => h.hits.loud x)

theorem crossfade_weather (laws : w.Laws (g.tie j res.op (inc).op))
    (b : V.Branch U) {duration : O → ℝ}
    (hs : Tendsto duration V.f (𝓝[>] 0))
    (good : ∀ᶠ o in V.f, Sounding g w c y (b.over o) n ls pick (duration o)) :
    Crossfade c y e res U n ls pick b where
  pieces := by
    filter_upwards [good] with o h
    refine ⟨⟨h.spec, ?_⟩,h.hits⟩
    intro _ x z
    rw [← bar_horizontal e res g j w laws h.positive x z]
    exact h.read ..
  tie x := piece_tendsto b ((bar_short e res g j w laws x).comp hs)
    (good.mono fun _ h => h.read x _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
