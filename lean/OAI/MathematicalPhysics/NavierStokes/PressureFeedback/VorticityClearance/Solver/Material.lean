module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Solver.FramesForClearanceGraph
import OAI.Analysis.AsymptoticField.MovingDomain.KernelSeparationPaths
import OAI.Analysis.AsymptoticField.Tropical.Matrix


open OAI.Analysis.AsymptoticField SpatialIntegral
open Tropical
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Solver

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Set Filter Topology
open Geo (fb scale)
open VorticityClearance renaming rate → ρ
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

-- Common solver hypotheses
wvariable Booking Hotel Accepted
variable [HarmonicTransfer.FarApart]

namespace Graph

/-! ## Geometry -/

/-- A small perturbation of incumbent placement. -/
structure Lens (l : Stock) (G : Film) : Prop where
  fresh : l.folio.Fresh G
  vol (σ) : ∀ p ∈ lodge.S, ‖(MovingDomain.frame (G σ) p).det‖ = 1
  pos (σ h) : MovingDomain.LineExtensionBound (l.day h) (G σ - old σ) ((ρ 490)⁻¹ / depthProfile h.t)
  bar (σ h) : MovingDomain.LineExtensionBound (l.day h)
    (fb (G σ) (depthProfile h.t) - fb (old σ) (depthProfile h.t)) (ρ 490)⁻¹

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Repinning.Base] [Accepted] [HarmonicTransfer.FarApart] in
private lemma base : Lens low old where
  fresh := low.studio.fresh
  vol := low.studio.vol
  pos _ _ := by rw [sub_self]; exact (LineExtensionBound.zero _).mono (by trop [])
  bar _ _ := by rw [sub_self]; exact (LineExtensionBound.zero _).mono (by trop [])

namespace Lens

variable [Geo.SectorTheory] [Geo.CollarTheory]
variable {l : Stock} {G : Film} (g : Lens l G) (σ : Pitch)
include g

open scoped MatRules

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base]
  [Accepted] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma reg : RegularOn (G σ) lodge.S :=
  (l.folio.rules g.fresh).reg σ

section Point
variable {p : ST} (hp : p ∈ lodge.S)
include hp

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base]
  [Accepted] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma close : ‖G σ p - old σ p‖ ≤ (ρ 490)⁻¹ / depthProfile p.1 :=
  (g.pos σ ⟨p.1, hp.1⟩).bound (l.ok.day_mem hp)

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base]
  [Accepted] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma drift : ‖fb (G σ) (depthProfile p.1) p - fb (old σ) (depthProfile p.1) p‖ ≤ (ρ 490)⁻¹ :=
  (g.bar σ ⟨p.1, hp.1⟩).bound (l.ok.day_mem hp)

omit [Hotel] [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma size : ‖fb (G σ) (depthProfile p.1) p‖ ≤ ρ 364 := by
  have b : ‖fb (old σ) (depthProfile p.1) p‖ ≤ ρ 364 :=
    (album_quotes.bar ⟨p.1, hp.1⟩ σ).bound (albumLeaf.ok.day_mem hp)
  trop [g.drift σ hp, b]

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base]
  [Accepted] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma fb_vol : ‖(fb (G σ) (depthProfile p.1) p).det‖ = 1 := by
  rw [Geo.fb, Geo.det_bar]
  exact g.vol σ p hp

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base]
  [Accepted] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma unit : IsUnit (fb (G σ) (depthProfile p.1) p).det :=
  isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [g.fb_vol σ hp]; exact one_ne_zero))

omit [Hotel] [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma inv : ‖(fb (G σ) (depthProfile p.1) p)⁻¹‖ ≤ ρ 365 := by
  trop [g.size σ hp, g.fb_vol σ hp]

omit [Hotel] [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma full : ‖(MovingDomain.frame (G σ) p)⁻¹‖ ≤ ρ 366 * depthProfile p.1 :=
  (Geo.norm_inv_of_bar (Booking.one p.1) (g.inv σ hp)).trans (by trop [])

end Point

/-! ## Chords

Read perturbations at pairs, along a sharp time slit.
For close pairs integrate the difference derivative in old positions,
using a collar in the old geometry. Far pairs: two position errors.
-/

section Pairs

private abbrev radius (t : 𝓡) := (ρ 300)⁻¹ / (ρ 366 * depthProfile t)
private abbrev tiny := (ρ 480)⁻¹

variable {t} (ht : t ∈ J)
include ht

omit g [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base]
  [Accepted] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] in
private theorem oldChange : IsChange lodge.W (MovingDomain.freeze (old σ) t) := by
  simpa [MovingDomain.fibre, ht] using (low.studio.travel σ).slice t

omit g [Hotel] [Geo.SectorTheory] in
private theorem margin : Geo.Margin (MovingDomain.freeze (old σ) t '' lodge.W) (radius t) := by
  refine Geo.CollarTheory.physical (A := 1) (by positivity) (by trop []) (by simp)
    (oldChange σ ht) ?_ ?_
  · change Geo.AMargin (yard 8) _ _
    rw [← Accepted.warrant.width]
    exact fun a ha b hb => Accepted.warrant.thick a ha (by simpa [Metric.mem_ball,
      dist_eq_norm] using hb)
  · intro x hx
    rw [one_mul]
    exact base.full σ (p := (t, x)) ⟨ht, hx⟩

variable {w : 𝓡} (hw : w ∈ RP.D.width t)
include hw

omit [Hotel] in
private theorem chords {x y} (hx : x ∈ lodge.W) (hy : y ∈ lodge.W) :
    Fare (fun s => (G σ (t + s * w, x) - G σ (t + s * w, y)) -
      (old σ (t + s * w, x) - old σ (t + s * w, y))) (tiny * ‖old σ (t, x) - old σ (t, y)‖) := by
  let h : Hour := ⟨t, ht⟩
  let v (p : ST) : ST := (t + p.1 * w, p.2)
  have hv : MapsTo v (MovingDomain.slit ×ˢ lodge.W) lodge.S :=
    fun p hp => ⟨l.ok.clock.mem ht (l.ok.clock.same_slit ht hw hp.1), hp.2⟩
  let f := G σ - old σ
  have f₀ := (g.reg σ).sub (base.reg σ)
  let U := MovingDomain.freeze (old σ) t
  suffices Fare (fun s => (f ∘ v) (s, x) - (f ∘ v) (s, y))
      (tiny * ‖U x - U y‖) from this.congr fun _ _ => sub_sub_sub_comm ..
  have day {z} (hz : z ∈ lodge.W) : (t, z) ∈ (l.day h).dom := l.ok.day_mem ⟨ht, hz⟩
  rcases lt_or_ge ‖U x - U y‖ (radius t) with near | far
  · refine Geo.SectorTheory.pair (oldChange σ ht) (f₀.comp (by unfold v; fun_prop) hv)
      (by positivity) ?_ hx hy (margin σ ht _ ⟨_, hx, rfl⟩) near
    intro z hz
    let c := (fb (old σ) (depthProfile t) (t, z))⁻¹
    have i : ‖c‖ ≤ ρ 365 := base.inv σ (p := (t, z)) ⟨ht, hz⟩
    have j := (g.bar σ h).time_fare (l.dayOK _) (day hz) hw
    refine ((j.matMul (.const _ c)).mono (by trop [i])).congr ?_
    intro s hs
    have nh := space_open.mem_nhds (hv (show (s, z) ∈ MovingDomain.slit ×ˢ lodge.W from ⟨hs, hz⟩))
    change MovingDomain.frame (fun p => G σ p - old σ p)
      (v (s, z)) * (MovingDomain.frame (old σ) (t, z))⁻¹ =
      (fb (G σ) (depthProfile t) (v (s, z)) - fb (old σ) (depthProfile t) (v (s, z))) * c
    rw [MovingDomain.frame_sub ((g.reg σ).regAt nh) ((base.reg σ).regAt nh)]
    simp only [c, Geo.fb, sub_mul, Geo.bar_ratio]
  · exact (((g.pos σ h).time_fare (l.dayOK _) (day hx) hw).sub_same
      ((g.pos σ h).time_fare (l.dayOK _) (day hy) hw)).mono (by
        dsimp only [h, radius] at far ⊢
        trop [far])

omit [Hotel] in
private theorem pairs {x y} (hx : x ∈ lodge.W) (hy : y ∈ lodge.W) :
    MovingDomain.Keel (fun s => G σ (t + s * w, x) - G σ (t + s * w, y)) :=
  (l.studio.pairs σ t ht x hx y hy w hw).perturb_rel
    (by simpa using g.chords σ ht hw hx hy) (show tiny < 1 by tfast)

omit hw [Hotel] in
theorem gap {x y} (hx : x ∈ lodge.W) (hy : y ∈ lodge.W) :
    ‖G σ (t, x) - G σ (t, y)‖ = ‖old σ (t, x) - old σ (t, y)‖ := by
  have j := (g.chords σ ht (l.ok.clock.zero ht) hx hy).bound MovingDomain.zero_mem_slit
  simp only [zero_mul, add_zero] at j
  trop [j]

end Pairs

omit [Hotel] in
private lemma travel : MovingDomain.Travel lodge.S (G σ) where
  op := (l.studio.travel σ).op
  reg := g.reg σ
  det p hp := norm_ne_zero_iff.mp (by rw [g.vol _ _ hp]; exact one_ne_zero)
  inj t x hx y hy he := by
    apply (l.studio.travel σ).inj t hx hy
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    change ‖old σ (t, x) - old σ (t, y)‖ = _
    exact (g.gap σ hx.1 hx.2 hy.2).symm.trans (norm_eq_zero.mpr (sub_eq_zero.mpr he))

/-! ## Aperture -/

omit [Hotel] [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma ratio (τ : Pitch) {t x y}
    (hx : (t, x) ∈ lodge.S) (hy : (t, y) ∈ lodge.S)
    (h : ‖fb (old σ) (depthProfile t) (t, x) * (fb (old τ) (depthProfile t) (t, y))⁻¹‖ ≤ 1) :
    ‖fb (G σ) (depthProfile t) (t, x) * (fb (G τ) (depthProfile t) (t, y))⁻¹‖ ≤ 1 := by
  rw [← sub_add_cancel (_ * _)
    (fb (old σ) (depthProfile t) (t, x) * (fb (old τ) (depthProfile t) (t, y))⁻¹)]
  trop [h, g.size σ hx, g.drift σ hx, g.drift τ hy, g.inv τ hy, base.inv τ hy,
    MatRules.inv_sub _ _ (g.unit τ hy) (base.unit τ hy)]

section Rig

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base]
  [Accepted] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma moved {t x y} (ex : (t, x) ∈ lodge.S) (ey : (t, y) ∈ lodge.S)
    {A} (ha : (ρ 490)⁻¹ / depthProfile t ≤ A) {w z}
    (bound : ‖old w (t, x) - old z (t, y)‖ ≤ A) :
    ‖G w (t, x) - G z (t, y)‖ ≤ A := by
  rw [← sub_add_sub_cancel (G w (t, x)) (old w (t, x)),
    ← sub_add_sub_cancel (old w (t, x)) (old z (t, y)), ← neg_sub (G z (t, y))]
  trop [ha, bound, g.close w ex, g.close z ey]

omit [Hotel] [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma fee {t} (ht : t ∈ J) {x y} {σ₀ σ₁ : Pitch}
    (hx : x ∈ lodge.W) (hy : y ∈ lodge.W)
    (hs : y - x ∈ step l.Z)
    (he : turned ((RP.banner.theta y + σ₁) - (RP.banner.theta x + σ₀))) :
    ‖G σ₁ (t, y) - G σ₀ (t, x)‖ ≤ (ρ 390 * depthProfile t)⁻¹ ∧
      ‖MovingDomain.frame (G σ₁) (t, y) * (MovingDomain.frame (G σ₀) (t, x))⁻¹‖ ≤ 1 := by
  have ex : (t, x) ∈ lodge.S := ⟨ht, hx⟩
  have ey : (t, y) ∈ lodge.S := ⟨ht, hy⟩
  have hb : y - x ∈ step (waxX * depthProfile t ^ 3) :=
    ⟨hs.1, hs.2.trans_le (by trop [])⟩
  obtain ⟨h₁, h₂⟩ := Accepted.legacy.move ht hx hy hb he
  constructor
  · exact g.moved ey ex (by trop []) h₁
  · rw [← Geo.bar_ratio (depthProfile t)] at h₂ ⊢
    exact g.ratio σ₁ σ₀ ey ex h₂

omit [Hotel] in
private lemma rose {t} (ht : t ∈ J) :
    Rose RP.banner l.Z (depthProfile t) (still G t) True where
  deep := Booking.one t
  pose τ := by
    rw [Accepted.warrant.width]
    simpa [MovingDomain.fibre, ht] using (g.travel τ).slice t
  horizontal τ := by
    rw [Accepted.warrant.width]
    intro x hx i hi
    have v := Geo.box_horizontal (depth_pos t) hi
    have j := Geo.bar_mulVec_box (depth_pos t)
      (g.size τ (p := (t, x)) ⟨ht, hx⟩) v
    change ‖(MovingDomain.frame (G τ) (t, x)).col i‖ ≤ _
    simp only [asymptoticUnitVec, Matrix.mulVec_single_one] at j
    exact j.trans (by trop [])
  inverse τ := by
    rw [Accepted.warrant.width]
    intro x hx
    change ‖(MovingDomain.frame (G τ) (t, x))⁻¹‖ ≤ _
    exact (g.full τ (p := (t, x)) ⟨ht, hx⟩).trans (by trop [])
  fee := by
    intro x y σ₀ σ₁
    rw [Accepted.warrant.width]
    exact fun hx hy hs _ he => g.fee ht hx hy hs he

omit [Hotel] in
private lemma rigged {t} (ht : t ∈ J) : Rigged RP.banner lodge.W l.Z (still G t) := by
  left
  intro x hx
  refine ⟨lodge.W, _, still G t, hx, subset_rfl, (l.record.ok.width t ht).move,
    fun _ _ _ => rfl, g.rose ht, fun _ _ hy hn => (hn hy).elim, ?_⟩
  intro i w z he
  have ex : (t, x) ∈ lodge.S := ⟨ht, hx⟩
  exact g.moved ex ex (by trop [Accepted.warrant.long i])
    (Accepted.legacy.oscillation _ ht _ hx i w z he)

end Rig

omit [Hotel] in
lemma studio : lodge.Studio G l.Z where
  record := l.record
  fresh := g.fresh
  travel τ := g.travel τ
  bound τ p hp := by trop [g.close τ hp, l.studio.bound τ p hp]
  vol := g.vol
  pairs τ t ht _ hx _ hy _ hw := g.pairs τ ht hw hx hy
  rigorous _ ht := g.rigged ht

end Lens

/-! ## Two shifts against old data -/

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base] [Accepted] in
/-- Mean value estimate through the day. Integrate the spatial derivative
(normalized frame), acting on the offset in scaled coordinates; the segment
transports Loans. -/
lemma mean {m n : Folio} {u : Film} (nu : Nudge m n u)
    {h : Hour} {σ : Pitch} {a b : ℝ}
    (hu : MovingDomain.LineExtensionBound (n.day h)
      (fun p => (scale (depthProfile h.t))⁻¹ *ᵥ u σ p) a)
    {f : Vec} (h₀ : RegularOn f lodge.S)
    (F : MovingDomain.LineExtensionBound (m.day h) (fb f (depthProfile h.t)) b) :
    MovingDomain.LineExtensionBound (n.day h) (fun p => f (turn (u σ) p) - f p) (b * a) := by
  let v (p : ST) : ST := (0, u σ p)
  let along p (s : 𝓡) := p + s • v p
  have carry {s} (hs : s ∈ uIcc (0 : 𝓡) 1) :
      MovingDomain.Carries (n.day h).sheet (m.day h).sheet (along · s) := by
    refine ((Folio.carries nu.grows h).shift_day (g := fun p => s • u σ p) (r := toll)
      m.ok h.time ?_ (by tfast)).congr ?_
    · have j := (LineExtensionBound.const _ s).smul (nu.price h σ)
      exact (j.mono (mul_le_of_le_one_left (by positivity)
        (by simpa using dc_norm_step hs))).congr fun _ _ =>
          (cap_linear _ _).map_smul _ _
    · exact fun p _ => Prod.ext (by simp [along, v]) rfl
  let G p s := fb f (depthProfile h.t) (along p s) *ᵥ ((scale (depthProfile h.t))⁻¹ *ᵥ u σ p)
  refine (LineExtensionBound.avg (f := G) ?_
    (fun s hs => ((carry hs).pull F).mulVec hu)).congr ?_
  · let D := (n.day h).dom ×ˢ uIcc (0 : 𝓡) 1
    have ui : NearlyInternalOn (fun q => u σ q.1) D :=
      ((n.rules nu.fresh).reg σ).ni.comp NearlyInternalOn.id.fst fun _ h => h.1.1
    have vi : NearlyInternalOn (fun q => v q.1) D := (NearlyInternalOn.const 0).prod ui
    exact (F.ni.comp (NearlyInternalOn.id.fst.add (NearlyInternalOn.id.snd.smul vi))
      (fun _ h => (carry h.2).maps h.1)).mulVec ((NearlyInternalOn.const _).mulVec ui)
  · intro p hp
    dsimp only
    rw [show turn (u σ) p = p + v p from Prod.ext (by simp [turn, v]) rfl]
    refine (intervalIntegral_dirDerivWithin_segment h₀.ni h₀.diff
      (fun _ hs => ((carry hs).maps hp).1)).symm.trans
      (intervalIntegral_congr fun s hs => ?_)
    have hy := space_open.mem_nhds ((carry hs).maps hp).1
    dsimp only [G, fb]
    rw [Matrix.mulVec_mulVec, Geo.bar_unscale, MovingDomain.frame_mulVec (h₀.regAt hy)]
    exact dirDerivWithin_of_mem_nhds hy _

end Graph

open Graph

namespace Playing

variable {l : Stock} {x : Pose} (k : Playing l x) (σ : Pitch)
include k

section

variable (h : Hour) {a b : ℝ} (w : Tariff l x a) {f : Vec}
variable (hf : RegularOn f lodge.S)
  (F : MovingDomain.LineExtensionBound (albumLeaf.day h) (fb f (depthProfile h.t)) b)
include w hf F

lemma viaB :
    MovingDomain.LineExtensionBound (l.day h) (f ∘ x.B σ - f) (b * (a / depthProfile h.t)) :=
  mean k.up (scaled_displacement (w.b.day h σ)) hf F

lemma acrossBM :
    MovingDomain.LineExtensionBound (l.day h) (f ∘ x.B σ - f ∘ x.M σ) (b * (a / depthProfile h.t)) :=
  have m := mean k.across.nudge (scaled_displacement (w.m.day h σ)) hf
    ((Folio.carries (album_grows l) h).pull F)
  ((k.viaB σ h w hf F).sub_same m).congr fun _ _ => (sub_sub_sub_cancel_right ..).symm

end

lemma lens : Lens l x.G where
  fresh := k.freshG
  vol τ _ hp := k.uprightG.norm τ hp
  pos τ h :=
    (k.viaB τ h k.fee (l.studio.travel τ).reg (album_quotes.bar h τ)).mono (by trop [])
  bar := k.fb_close

lemma travelG [Geo.SectorTheory] [Geo.CollarTheory] : MovingDomain.Travel lodge.S (x.G σ) :=
  k.lens.travel σ

/-! ## Material reparametrization -/

wvariable YardLaws

omit [YardLaws] in
lemma mapsM : MapsTo (x.M σ) lodge.S lodge.S := k.across.nudge.maps σ

lemma mapsN : MapsTo (x.N σ) lodge.S lodge.S := k.across.reversed.nudge.maps σ

lemma NM {p} (hp : p ∈ lodge.S) : x.N σ (x.M σ p) = p :=
  (k.across.invOn σ).1 hp

lemma MN {p} (hp : p ∈ lodge.S) : x.M σ (x.N σ p) = p :=
  (k.across.invOn σ).2 hp

lemma surjM : SurjOn (x.M σ) lodge.S lodge.S :=
  fun _ hp => ⟨_, k.mapsN σ hp, k.MN σ hp⟩

lemma travelM : MovingDomain.Travel lodge.S (x.material σ) where
  op := ground
  reg := k.regM σ
  det _ hp := (k.uprightM.pos σ hp).ne'
  inj t _ hp _ hq e :=
    congrArg Prod.snd ((k.across.invOn σ).1.injOn (x₁ := (t, _)) (x₂ := (t, _)) hp hq
      (Prod.ext rfl e))

variable [Geo.SectorTheory] [Geo.CollarTheory]

lemma travelY : MovingDomain.Travel lodge.S (x.Y σ) :=
  have n : MovingDomain.Travel lodge.S (fun p => (x.N σ p).2) :=
    ((k.travelM σ).inverse (Z := fun p => (x.N σ p).2)
      (fun _ hp => congrArg Prod.snd (k.NM σ hp))).mono ground (k.surjM σ)
  (k.travelG σ).comp n (k.mapsN σ)

omit [Geo.SectorTheory] [Geo.CollarTheory] in
lemma freshY : l.folio.Fresh x.Y := k.across.reversed.nudge.pull k.freshG

/-! ## Response at a stage point -/

section Point

variable {p : ST} (hp : p ∈ lodge.S)
include hp

lemma atYM : RegularAt (x.Y σ) (x.M σ p) :=
  (k.travelY σ).regAt (k.mapsM σ hp)

omit [Geo.SectorTheory] [Geo.CollarTheory] in
lemma alongYM : x.Y σ ∘ x.M σ =ᶠ[𝓝 p] x.G σ :=
  (k.onStage σ).eventuallyEq_of_mem (space_open.mem_nhds hp)

lemma jacYM : jac x.Y σ (x.M σ p) * jac x.material σ p = jac x.G σ p :=
  (MovingDomain.frame_comp (Y := x.material σ) (k.atYM σ hp) (k.atM σ hp)).symm.trans
    (MovingDomain.frame_congr (k.alongYM σ hp))

lemma response {u w}
    (hu : u = x.F σ p *ᵥ (vert *ᵥ w) + jac x.Y σ (x.M σ p) *ᵥ (horiz *ᵥ w)) :
    x.R σ p *ᵥ u = w := by
  have j := k.jacYM σ hp
  rw [k.jacG σ hp, k.jacM σ hp] at j
  exact Graph.respond j (by rw [k.detF σ hp]; exact isUnit_one) hu

lemma mismatch :
    x.R σ p *ᵥ (velocity x.Y σ (x.M σ p) - x.oval σ p) = x.w σ p := by
  have j : velocity x.Y σ (x.M σ p) +
      jac x.Y σ (x.M σ p) *ᵥ velocity x.material σ p = velocity x.G σ p :=
    (MovingDomain.dot_comp (Y := x.material σ) (k.atYM σ hp) (k.atM σ hp)).symm.trans
      (MovingDomain.dot_congr (k.alongYM σ hp))
  rw [k.dotMaterial σ hp, Matrix.mulVec_neg, k.dotG σ hp, k.dotB_eq σ hp, ← sub_eq_add_neg] at j
  apply k.response σ hp
  rw [sub_eq_iff_eq_add.mp j, add_assoc, add_sub_cancel_left]

lemma positiveY : 0 < jacdet x.Y σ p := by
  obtain ⟨q, hq, rfl⟩ := k.surjM σ hp
  apply pos_of_mul_pos_left _ (k.uprightM.pos σ hq).le
  rw [jacdet, jacdet, ← Matrix.det_mul, k.jacYM σ hq]
  exact k.uprightG.pos σ hq

end Point

/-! ## Prices on material labels -/

variable (h : Hour)

omit [Geo.SectorTheory] [Geo.CollarTheory] in
lemma throughM {f : Vec} {a} (hf : MovingDomain.LineExtensionBound (l.day h) (f ∘ x.M σ) a) :
    MovingDomain.LineExtensionBound (l.day h) f a :=
  ((k.across.reversed.nudge.carries h σ).pull hf).congr fun _ hp =>
    congrArg f (k.MN σ hp.1).symm

lemma mismatch_price {a} (w : Tariff l x a) :
    MovingDomain.LineExtensionBound (l.day h)
      (velocity x.Y σ ∘ x.M σ - x.oval σ) (ρ 366 * (a / depthProfile h.t)) :=
  ((k.Ti_paid σ h).loan.mulVec (scaled_displacement (w.w.day h σ))).congr fun _ hp =>
    k.recover σ h hp.1 (k.mismatch σ hp.1)

lemma speedY : MovingDomain.LineExtensionBound (l.day h) (velocity x.Y σ) (ρ 351) :=
  k.throughM σ h (((k.mismatch_price σ h k.fee).carry (k.oval_day σ h)).mono (by trop []))

omit [Geo.SectorTheory] [Geo.CollarTheory] in
lemma posY : MovingDomain.LineExtensionBound (l.day h) (x.Y σ) (ρ 351) :=
  (k.across.reversed.nudge.carries h σ).pull (k.posG σ h)

end Playing

wvariable YardLaws
variable [Geo.SectorTheory] [Geo.CollarTheory]

/-! ## The bill on the final small ball

At M compare the readings at B with the readings at M of the old
incumbent data; for velocities also pay for the mismatch. Use N
to pull that difference.
-/

open Wake

private def slice (t : 𝓡) (M : ST → ST) (y) := (M (t, y)).2

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base]
  [Accepted] [YardLaws] [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma shift {h : Hour} {u : Vec} {a}
    (f : MovingDomain.LineExtensionBound (low.day h) u a)
    (m : MapsTo (turn u) lodge.S lodge.S) : Shift (slice h.t (turn u)) a where
  reg := by
    have j := f.reg (low.daySheet h)
    exact RegularOn.id.add (j.comp (f := fun y => (h.t, y)) (by fun_prop)
      (fun _ hy => low.ok.day_mem ⟨h.time, hy⟩))
  maps y hy := (m (x := (h.t, y)) ⟨h.time, hy⟩).2
  jet y hy := by
    rw [show slice h.t (turn u) - id = fun y => u (h.t, y) by funext z; simp [slice, turn]]
    have j := f.slice (low.dayOK h) h.time
    exact (j.cjet_slice (low.dayOK h) h.time (low.ok.day_mem ⟨h.time, hy⟩)).mono_set
      fun _ hv => (cap_le (H := waxX) (Z := slim) (by positivity) (by tfast)).mpr hv

namespace Playing

variable {x : Pose} (k : Playing low x) (w : Tariff low x sparse') (wet : Wet x)
variable (σ : Pitch)
include k w

section
variable (h : Hour)

omit [Geo.SectorTheory] [Geo.CollarTheory] in
lemma change_price : MovingDomain.LineExtensionBound (low.day h)
    (x.Y σ - old σ) (Wake.fee / depthProfile h.t) :=
  k.throughM σ h
    (((k.acrossBM σ h w (low.studio.travel σ).reg (album_quotes.bar h σ)).mono
      (by trop [])).congr fun _ hp => congrArg (· - _) (k.onStage σ hp.1))

lemma velocity_price : MovingDomain.LineExtensionBound (low.day h)
    (velocity x.Y σ - velocity old σ) (Wake.fee / depthProfile h.t) :=
  k.throughM σ h
    ((((k.mismatch_price σ h w).add (k.acrossBM σ h w
      ((low.studio.travel σ).reg.timeDot space_open)
      (album_quotes.rate h σ))).mono (by trop [])).congr
      fun _ _ => (sub_add_sub_cancel ..).symm)

omit k [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base]
  [Accepted] [YardLaws] [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma bPrice : MovingDomain.LineExtensionBound (low.day h)
    (x.b σ) (Wake.fee / depthProfile h.t ^ 3) :=
  (((w.r.day h σ).height.smul (LineExtensionBound.const _
    (asymptoticUnitVec 2 : AsymptoticVector3))).mono
    (by rw [norm_asymptoticUnitVec]; trop [])).congr fun _ _ => vert_mulVec _

omit [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma undoPrice : MovingDomain.LineExtensionBound (low.day h) (undo (x.m σ)) Wake.fee :=
  k.throughM σ h (((w.m.day h σ).full.neg.mono (by tfast)).congr
    (fun _ hp => k.across.left σ hp.1))

end

include wet

omit [Geo.SectorTheory] [Geo.CollarTheory] in
private lemma fly {t} (ht : t ∈ J) :
    Fly (old σ) (x.Y σ) t (slice t (x.M σ)) (slice t (x.N σ)) (slice t (x.B σ)) where
  material := shift ((w.m.day ⟨t, ht⟩ σ).full.mono (by tfast)) (k.mapsM σ)
  inv := by
    constructor
    · exact fun y hy => congrArg Prod.snd (k.NM σ (p := (t, y)) ⟨ht, hy⟩)
    · exact fun y hy => congrArg Prod.snd (k.MN σ (p := (t, y)) ⟨ht, hy⟩)
  undo := shift (k.undoPrice w σ ⟨t, ht⟩) (k.mapsN σ)
  before := shift (bPrice w σ ⟨t, ht⟩) (k.up.maps σ)
  horizontal y hy := by simp [slice, Pose.M, turn, k.across.level σ (t, y) ⟨ht, hy⟩]
  vertical y _ i hi := by simp [slice, Pose.B, turn, Pose.b, vert_mulVec, asymptoticUnitVec, hi]
  position y hy := k.onStage σ (show (t, y) ∈ lodge.S from ⟨ht, hy⟩)
  entry := by
    rintro rfl y hy
    obtain ⟨m, b, z⟩ := wet σ y hy
    simp only [slice, Pose.M, Pose.B, turn, add_sub_cancel_left]
    refine ⟨m, b, ?_⟩
    have hp : (start, y) ∈ lodge.S := ⟨ht, hy⟩
    have i := ((low.folio.rules k.fee.m.fresh).reg σ).regAt (space_open.mem_nhds hp)
    change ‖dirDerivWithin univ (asymptoticUnitVec 2)
      (MovingDomain.freeze (x.material σ) start) y‖ ≤ _
    rw [MovingDomain.dirDerivWithin_freeze (k.atM σ hp)]
    change ‖dirDerivWithin univ _ (fun p => p.2 + x.m σ p) _‖ ≤ _
    rw [dirDerivWithin_shift i]
    change ‖asymptoticUnitVec 2 + zed (x.m σ) (start, y)‖ ≤ _
    have e : ‖(asymptoticUnitVec 2 : AsymptoticVector3)‖ = 1 := norm_asymptoticUnitVec _
    trop [z, e]

lemma bill : Wake.Bill (old σ) (x.Y σ) where
  change := ofDay (k.change_price w σ)
  velocity := ofDay (k.velocity_price w σ)
  stage _ ht := ⟨_, _, _, k.fly w wet σ ht⟩
  filed := (low.folio.rules k.freshY).filed σ

end Playing
end PressureFeedback.VorticityClearance.Solver

end

end OAI.MathematicalPhysics.NavierStokes
