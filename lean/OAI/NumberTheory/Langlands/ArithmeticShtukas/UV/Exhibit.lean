module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.ReadyPress.Issue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Duet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Stand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Display
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Plane

/-!
# Issue all high promo receipts at an appointment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open _root_.Filter Supply Stereo Cuisine Tide Emission PIT Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable {I J : Type} {W : I → WireSys B.N}
variable {U : UFrame I} {V : UFrame J} {b : U.Branch V}
variable [Serre.Available.{0}]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
variable (r : Mission.Run W o l (fun _ => a))
variable (K : Career s U W) (L : Career s V (fun _ => o.sys))
variable (k : Calendar K.years b L.years) (c : Tracks W (fun _ : J => o.sys))
variable (T : J → Terrain l (fun _ => a))
variable {shape : Script}
variable (D : Daylight S) (ask : Terrain l (fun _ => a) → shape.Request)
variable (d : Oasis.Dial l a) (ρ : ℝ)
variable (t : Terrain l (fun _ => a))
variable {w : J → ℝ} (movies : L.Film w)

omit [GenericKit] [VelocityKit] in
lemma Channel.gilt {K : Career s U W} {Y : J → WireSys B.N} {L : Career s V Y}
    {k : Calendar K.years b L.years} {c : Tracks W Y} {D : Face}
    (h : Channel K L k c D) :
    Gilt (scene K L k D) := by
  obtain ⟨_,_,_,h₁,h₂,_⟩ := h.deep
  refine ⟨.of_forall fun i => (h₁.age.choose_spec.lamp i).toGood,
    .of_forall fun i => (h₂.age.choose_spec.lamp i).toGood, ?_⟩
  filter_upwards [h.step.via] with i hi
  intro ok
  obtain ⟨_, _, t⟩ := hi ok
  exact t.closed

structure Exhibit : Prop where
  stand : Stand D ask d ρ L movies T t
  left : ReadyPress r K L k c T (origin d ρ) d.pair.x (level d).left
  right : ReadyPress r K L k c T (origin d ρ) d.pair.y (level d).right
  channel : Channel K L k c d.pair.face
  nav : Navigation channel.plug
  escrow : Escrow d.pair.face b c r T
  src : K.f = d.pair.face
  tgt : L.f = d.pair.face
  cont : ∀ z : Plaque S, ContinuousOn (fun q => Almanac.budget (d.price t q) z) {q | (level d).Wide q}

/-- Era XY claim cleared to receive invoicing promotions at width `level d`. -/
structure Deal (fee : Qty → ℝ) (R : Recipe U (gloss K) (Plaque S)) : Prop where
  good : R.Good K.st (level d).Wide (fun q => Almanac.budget (fee q))
  live : Live K.st R (level d).Wide
  resonance : ∃ μ, K.Resonates ⟨o,l,a,r,d.b⟩ (level d).Wide μ (plaque K R)


namespace Exhibit

variable {r K L k c T D ask d ρ t movies}
variable [Solver] (lamp : StepLamp s) (beacon : Beacon s)
variable (h : Exhibit r K L k c T D ask d ρ t movies)
include h

include lamp beacon in
theorem display {fee : Qty → ℝ} {Claim : Recipe U (gloss K) (Plaque S) → Prop} (deal : ∀ R, Claim R → Deal r K d fee R) :
    Display D ask d ρ K r t fee Claim := by
  obtain ⟨Q',R',a⟩ := h.stand
  have plane {Q R} (p : Bundle d ρ K r Q) (g : Deal r K d fee R) :
      Plane (m := K.m) (n := L.m) k (origin d ρ) (level d) Q Q' R R' := by
    refine ⟨h.left.axis lamp a.left p.left, h.right.axis lamp a.right p.right, h.channel.gilt,
      h.channel.plug, h.nav, ?_, ?_⟩
    · exact ⟨_, (by rw [← h.src]; exact g.good)⟩
    · obtain ⟨_,rs⟩ := g.resonance
      exact duet beacon h.channel h.src h.tgt h.escrow rs a.engages g.live
        ⟨_, a.good, h.cont⟩

  constructor
  · obtain ⟨x,px⟩ := h.left.produces lamp a.left
    obtain ⟨y,py⟩ := h.right.produces lamp a.right
    exact ⟨⟨x,y⟩,px,py⟩
  · exact fun p => (h.left.axis lamp a.left p.left).tiled a.left.tiled
  · exact fun p => (h.right.axis lamp a.right p.right).tiled a.right.tiled
  · exact fun p g => (plane p (deal _ g)).base a.base
  · intro Q R p g fc z n e sync
    exact (plane p (deal R g)).quota
      (by rw [← h.src]; exact (deal R g).good)
      (by rw [← h.tgt]; exact a.good)
      (a.quota _ _ _ e sync)

end Exhibit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
