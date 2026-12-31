module
public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.FoundryPaid
public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.FoundrySolar
public import OAI.NumberTheory.Langlands.BlochKato.SR.Mint.ReissueGuard

/-!
# Bounds on gross and residual earnings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Foundry

open Analysis.Langlands

open _root_.MeasureTheory _root_.Filter TimeGroup Section Fam
open scoped _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {L : Bool → Lottery}
  {S : Foundry F L} {f g : Age G} {M N : F.Model}

namespace Valid

variable (h : S.Valid)
include h

variable [F.Sound] [OrdinaryAPI] [PaintAPI] [Scope.RoomAPI]

lemma localEdit (hm : On f M) : S.mint.LocalEdit f (S.spot M) :=
  let ⟨_,p,e⟩ := h.present hm.age hm.toModifies
  (S.earns_iff.mp p).1.localEdit.congr e

variable [BasicAPI] [AxisAPI] [RRAPI] [Scope.SunAPI] [Scope.MeasAPI]
  [Radar.BlendAPI] [Slate.API]

/-- Raw upper. -/
lemma fits (hf : Paper B.score f) (hm : On f M) :
    S.mint.Fits f (S.spot M) (S.net f M) :=
  (h.reissue hm hf.compact).fits h.keeps hf (h.localEdit hm)

/-- Mint.upper. -/
lemma upper (hf : Paper B.score f) {m r} (p : S.mint.Earn f m r) :
    S.mint.Fits f m r :=
  let ⟨_,_,a,t,u,le⟩ := h.earn_sequence hf p
  Mint.Fits.limit h.keeps hf (S.earns_iff.mp p).1.tight t u
    (fun i => (h.fits hf (a i)).mono (le i))

omit [BasicAPI] [AxisAPI] [Scope.RoomAPI] [Scope.MeasAPI] [Radar.BlendAPI] [Slate.API] in
lemma tracks_solar (hf : Paper B.score f)
    {u : ℕ → Score2 F.Generic} (a : ∀ i, F.Trial (u i)) {z}
    (t : Tendsto u atTop (𝓝 z)) :
    S.mint.Tracks f atTop
      (fun i => S.spot (F.free.paint (B.rel f) (u i))) (S.mint.solar f z) :=
  (Mint.Tracks.solar h.keeps hf t).congr
    (.of_forall fun i => (h.spot_solar hf.nonneg (a i)).mono fun _ => Eq.symm)

omit [Scope.MeasAPI] [Radar.BlendAPI] in
/-- Add a solar update to one grade; result still concave. -/
private lemma jensen
    (w : TimeGroup G → ℝ) (wc : Continuous w) (d : Concave S.mint.X)
    (D : F.Model → Concave S.mint.X)
    (re : ∀ {f M}, Paper B.score f → On f M →
      (D M).dom = d.dom ∧ ∀ x ∈ d.dom, D M x = d x + S.mint.update w (S.spot M) x) :
    S.mint.Jensen w d := by
  intro f hf z _ x hx y hy t ht ht'
  obtain ⟨u,a,tu,-⟩ := F.trialFacts.approx z
  let M i := F.free.paint (B.rel f) (u i)
  have onM i : On f (M i) := h.sunlight hf.nonneg (a i)
  have v := h.keeps.update_limit (h.tracks_solar hf a tu) hf
    (h.keeps.solar_backed hf z).localEdit (fun i => h.localEdit (onM i)) wc
  refine le_of_tendsto_of_tendsto'
    ((((v x).const_add _).const_mul _).add (((v y).const_add _).const_mul _))
    ((v _).const_add _) (fun i => ?_)
  obtain ⟨e,g⟩ := re hf (onM i)
  rw [← g x hx, ← g y hy, ← g _ (d.concave.1 hx hy ht ht')]
  exact (D (M i)).concave.2 (e.symm ▸ hx) (e.symm ▸ hy) ht ht'

lemma jensen_h : S.mint.Jensen (fun _ => 1) S.mint.d.h :=
  h.jensen _ continuous_const _ (fun M => (S.update M).d.h)
    (fun hf hm =>
      let t := h.reissue hm hf.compact
      ⟨t.hdom, fun _ => t.h⟩)

lemma jensen_v : S.mint.Jensen Age.u S.mint.d.v :=
  h.jensen _ Age.continuous_u _ (fun M => (S.update M).d.v)
    (fun hf hm =>
      let t := h.reissue hm hf.compact
      ⟨t.vdom, fun _ => t.v⟩)

/-- Joint graph approximation. -/
lemma trials {x} (hx : x ∈ S.mint.d.dom) (f) :
    ∃ u : ℕ → Score2 F.Generic, (∀ i, F.Trial (u i)) ∧ Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun i => S.mint.fare f (u i)) atTop (𝓝 (S.mint.fare f x)) := by
  have d := S.base.projection
  change x ∈ S.base.pair.dom at hx
  obtain ⟨u,a,en⟩ := F.trialFacts.approach (d.dom ▸ hx)
  have ht := (d.tendsto_iff en.lim en.mem.1 (en.event.mono fun _ => And.left)).mpr
    (en.values false)
  have vt := (d.tendsto_iff en.lim en.mem.2 (en.event.mono fun _ => And.right)).mpr
    (en.values true)
  have z : Paper B.score 0 := .zero
  have wt := (h.pull (h.free z.nonneg) z.compact).response.tendsto en
  refine ⟨u,a,en.lim, ((ht.const_mul _).add (vt.const_mul _)).sub
    (tendsto_const_nhds.inner wt)⟩

variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

/-- Mint.solar. -/
lemma solar (hf : Paper B.score f) {x} (hx : x ∈ S.mint.d.dom) :
    S.mint.Earn f (S.mint.solar f x) (S.mint.χ + S.mint.fare f x) := by
  obtain ⟨u,a,t,w⟩ := h.trials hx f
  refine h.earn_limit hf (h.keeps.solar_backed hf x)
    (fun i => h.sunlight hf.nonneg (a i)) (h.tracks_solar hf a t)
    (w.const_add _) (fun i => ?_)
  have g := h.solar_gain (h.free hf.nonneg) hf.compact hf (a i)
  have e : S.spot F.free = 0 := funext h.loc_free
  rw [h.price_free,e,h.keeps.update_zero,add_zero] at g
  rw [net, ← Mint.torque_zero, S.mint.torque_ae f (h.spot_solar hf.nonneg (a i))
    (.of_forall fun _ => rfl), h.keeps.torque_solar hf hf]
  exact le_sub_iff_add_le.mpr g

end Valid
end OAI.NumberTheory.Langlands.BlochKato.SR.Foundry
