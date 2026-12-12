module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.AllRealizations
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.ArcBounds
public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridFamily

/-! Plug a rig into a radio. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.GridFamily

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid Availability

section
variable [M : World] [Arith M] [BandRules M]
variable {S : Scale} {c : ℕ} (R : GridFamily S c)

abbrev ear (g : S.Good) (q : R.P.GridSite) : OrientationData S.k q.β q.thermalData.arena c :=
  ⟨R.mast q,R.generic g q⟩

abbrev rig [AutWorld M] (p : LinkedProtocols S) (L : R.P.Link) :
    LinkedMeasurements S (c+3) OrientationData.margin :=
  ⟨p,R.P,L,fun q => (R.ear p.good q).meter⟩
end

lemma warm : ∀ᵂ M, ∀ {S : Scale} (s : GridParameters S), OrientationData.ComesFromEngine s.arena := by
  eventually M =>
  intro S s
  transfer
  exact ⟨_,rfl⟩

lemma moored : ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Scale} {c : ℕ}
    (R : GridFamily S c) (p : LinkedProtocols S) (L : R.P.Link),
    1 ≤ c → (R.rig p L).SpecializationsAgree := by
  eventually M =>
  intro _ _ S c R p L bc i _ _ _ X F D q a m K w band g bg
  have := p.good.breeze_giant
  have := p.good.giant

  have sk : Holds S.Soft S.k := by
    rw [holds_self,abs_of_pos p.good.k.pos]
    exact p.good.dust_gap.jump.poly
  exact ‡OrientationData.interpolate (R.ear p.good q) (‡warm _) bc w band
    (p.pool q.p) a.good (a.reel ..) a.horizontal (BoundLE.subpower.trans .poly)
    sk (a.sound.P q.p) (w.gauge.cx.relax (BoundLE.costPoly.trans p.good.soft))
    (by rw [SmallDisc.view_origin]; rfl)
    (p.good.risk q.d.window)
    (F := (R.rig p L).ripple q X F)
    (fun _ h => by rw [LinkedMeasurements.ripple,dite_eq_left h]) bg

lemma same_chime : ∀ᵂ M, ∀ [BandRules M] {S : Scale} {c : ℕ} (R : GridFamily S c)
    (s : GridParameters S) (K : Band) {i : Ix} (x : Scale.Sm i),
    Protocol.chimeAt (R.W s) K x = OrientationData.chime (R.master s).W K x := by
  eventually M =>
  intro _ S c R s K i x
  dsimp only [Protocol.chimeAt,W,P,OrientationData.chime]
  transfer +merge
  rfl

lemma seed [Tangent.Current] : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {S : Scale} {c : ℕ} (R : GridFamily S c) (p : LinkedProtocols S) (L : R.P.Link),
    let r := R.rig p L
    ∀ {i : Type} [Fintype i] [DecidableEq i] [FrameIx i] {x : S.PhaseSection (ixOf i)}
    {D : S.Pick → GL i (★ℝ)} {m : ℕ}, S.Powered x →
    (∀ z, Scale.pairHeight (x z) ≤ m) →
    (∀ p, Both (Cost S.k m) (D p)) →
    (∀ z, S.PolarizedFrame (x z) 0 (D z.p)) →
    ∀ (K : Band), K.Holds S.ρ (OrientationData.margin m) →
    Protocol.Seed R.W K x (r.mixer.signals (r.silk x D) (r.run x) K) := by
  eventually M =>
  intro _ _ S c R p L r i _ _ _ x D m y ht g a K w
  have o (t : R.P.Tick) :=
    ‡OrientationData.smooth (I := i) (R.ear p.good t.seat)
      (‡warm _) (‡Scale.regular_powered y t.visitor) (a _) (ht _) (g _) K w
  have same : Protocol.high K = K.high 0 := by transfer; rfl
  refine ⟨ixOf_finite i,y,fun t => ?_,fun t => by
    rw [Protocol.budget,same]; exact (o t).2.le⟩
  rw [Protocol.chime,‡same_chime]
  exact (o t).1

lemma resonant [Tangent.Current] : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {S : Scale} {c : ℕ} (R : GridFamily S c) (p : LinkedProtocols S) (L : R.P.Link),
    Protocol.Spreads R.W L → (R.rig p L).AllRealized := by
  eventually M =>
  intro _ _ S c R p L h i _ _ _ x D y adm ht g s
  obtain ⟨n,a⟩ := adm
  obtain ⟨j,f⟩ := ht
  let m := max j n
  refine MeasurementSystem.heard s (OrientationData.margin m) ?_
  intro J w
  refine h w.valid ?_
  intro K v e _ yK
  have d := yK (‡seed R p L y
    (fun z => (f z).trans (Nat.cast_le.mpr (le_max_left _ _)))
    (fun z => (a z).relax (.cost (Nat.cast_le.mpr (le_max_right _ _))))
    g K (Band.holds_sup p.good.k.log.nonneg w.2 e))
  refine (d.restrict e).congr fun t => ?_
  rw [MeasurementSystem.signals,restrict_untwist (s.path t) e]
  rw [BandSelector.window _ v e (s.good t)]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.Transport.GridFamily
