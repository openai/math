module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Tube -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Calculus of amplitude packages

Beyond elementary operations on `Pack`, see:
* `Good.wave`: modulation transfers amplitudes to the carrier frequency cap.
* `Pilot` estimates: the normalized conjugated wave operator `Q` is leading
  transport `T` + a lower-order term (`q_sub_t`).
* `Good.expand_zero`: the corresponding estimate for off-diagonal forcing
  (no eikonal cancellation).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB

open scoped Accelerate FastAdditive

set_option autoImplicit false

open scoped Dominance Price

open Wave Filter
open scoped Topology
open scoped EstAuto -- internal

variable {K R : Scale}
variable {E F G ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {σ c : ℝ} {l : ℋ Lot}

/-- Vanishes before the seam, within the slab. -/
@[expose] def Lot.Ret (l : Lot) (a : X 4 → F) : Prop :=
  ∀ x ∈ l.all, x 0 < l.s → a x = 0

namespace Pack
open scoped Sat.Tactic

variable {d T : ℋ (Set E)} {a b : ℋ (E → F)}

theorem mk_of_open
    (hop : Ev (IsOpen (d \ T)))
    (ht : ∀ x : ℋ E, Ev (x ∈ d) → Ev (x ∈ T) → K.Tame x σ c a)
    (hs : ∀ x : ℋ E, Ev (x ∈ d) → Ev (x ∉ T) → Ev (a x = 0)) :
    Pack K d T σ c a := /-impl-/ by
  have h : Ev (∀ x ∈ d, x ∉ T → a x = 0) :=
    Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr (hs x hx)
  have loc (x : ℋ E) (hx : Ev (x ∈ d)) (ht : Ev (x ∉ T)) : Ev (a =ᶠ[𝓝 x] 0) := by
    evt [h, hx, ht, hop]
    exact (hop.eventually_mem ⟨hx, ht⟩).mono fun y hy => h y hy.1 hy.2
  refine ⟨fun x hx => ?_, loc⟩
  by_cases hu : Ev (x ∈ T)
  · exact ht x hx hu
  · exact .of_zero (loc x hx (Ev.not_iff.mpr hu))

theorem sat [Countable ι] {X : ℋ (Type*)} (D S : ℋ (X → Set E)) (u : ℋ (X → E → F)) :
    Sat (fun x : ℋ X => Pack K (D x) (S x) σ c (u x)) := /-impl-/ by
  sati

theorem zero : Pack K d T σ c (0 : ℋ (E → F)) := /-impl-/ by
  exact ⟨fun _ _ => .zero, fun _ _ _ => Ev.all (.refl ..)⟩

variable (ha : Pack K d T σ c a)
include ha

theorem smooth : Ev (COn ⊤ a d) := /-impl-/ by
  exact Ev.forall_imp.mpr fun x hx => (ha.tame x hx).smooth

theorem support : Ev (∀ x ∈ d, x ∉ T → a x = 0) := /-impl-/ by
  exact Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr fun ht =>
    (ha.localize x hx ht).mono fun h => h.eq_of_nhds

theorem band : (View.of K d).Band 0 σ c a := /-impl-/ by
  apply View.Band.of_sym
  intro x hx
  simp only [View.of, one_mul]
  exact (ha.tame x hx).sym

theorem of_null (hn : (View.of K d).Null a) (τ k : ℝ) : Pack K d T τ k a := /-impl-/ by
  refine ⟨fun x hx => ⟨(ha.tame x hx).smooth, ?_⟩, ha.localize⟩
  have he := View.sym_iff_jet (d := View.of K d) (f := a) (k := ⊤) (x := τ) (b := k)
  simp only [View.of, one_mul] at he
  exact he.mpr ⟨hn.uc, fun w _ => (hn w.length _).jet w le_rfl⟩ x hx

theorem congr (ho : Ev (IsOpen d)) (h : Ev (Set.EqOn a b d)) :
    Pack K d T σ c b := /-impl-/ by
  have he (x : ℋ E) (hx : Ev (x ∈ d)) : Ev (b =ᶠ[𝓝 x] a) := by
    evt [ho, h, hx]
    exact (ho.eventually_mem hx).mono fun _ hy => (h hy).symm
  exact ⟨fun x hx => (ha.tame x hx).congr (he x hx), fun x hx ht =>
    ((he x hx).and (ha.localize x hx ht)).mono fun h => h.1.trans h.2⟩

theorem mono {τ k : ℝ} (hτ : σ ≤ τ) (hk : c ≤ k) :
    Pack K d T τ k a := /-impl-/ by
  exact ⟨fun x hx => (ha.tame x hx).weaken hτ hk, ha.localize⟩

theorem weaken {k : ℝ} (hk : c ≤ k) : Pack K d T σ k a := /-impl-/ by
  exact ha.mono le_rfl hk

theorem add (hb : Pack K d T σ c b) :
    Pack K d T σ c (a + b) := /-impl-/ by
  refine ⟨fun x hx => (ha.tame x hx).add (hb.tame x hx), fun x hx ht => ?_⟩
  evt [ha.localize x hx ht, hb.localize x hx ht] with ha hb
  simpa only [add_zero] using ha.add hb

theorem neg : Pack K d T σ c (-a) := /-impl-/ by
  refine ⟨fun x hx => (ha.tame x hx).neg, fun x hx ht => ?_⟩
  evt [ha.localize x hx ht] with ha
  simpa only [neg_zero] using ha.neg

theorem sub (hb : Pack K d T σ c b) :
    Pack K d T σ c (a - b) := /-impl-/ by
  simp only [sub_eq_add_neg]
  exact ha.add hb.neg

theorem pd (i : ι) : Pack K d T σ (c+σ) (pd i a) := /-impl-/ by
  refine ⟨fun x hx => (ha.tame x hx).pd i, fun x hx ht => ?_⟩
  evt [ha.localize x hx ht] with ha
  exact (pd_congr_ev i ha).trans (Eventually.of_forall fun y => pd_const i 0)

theorem clm (L : F →L[ℝ] G) : Pack K d T σ c (fun x => L (a x)) := /-impl-/ by
  refine ⟨fun x hx => (ha.tame x hx).clm L, fun x hx ht => ?_⟩
  evt [ha.localize x hx ht] with ha
  exact ha.mono fun _ hy => (congrArg L hy).trans (map_zero _)

theorem smul {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    {z : ℋ (E → 𝕜)} {k : ℝ}
    (hz : ∀ x : ℋ E, Ev (x ∈ d) → Ev (x ∈ T) → K.Tame x σ k z) :
    Pack K d T σ (k+c) (fun x => z x • a x) := /-impl-/ by
  have loc (x : ℋ E) (hx : Ev (x ∈ d)) (ht : Ev (x ∉ T)) :
      Ev ((fun y => z y • a y) =ᶠ[𝓝 x] 0) := by
    evt [ha.localize x hx ht] with ha
    exact ha.mono fun y hy => (congrArg (z y • ·) hy).trans (smul_zero _)
  refine ⟨fun x hx => ?_, loc⟩
  by_cases ht : Ev (x ∈ T)
  · exact (hz x hx ht).smul (ha.tame x hx)
  · exact .of_zero (loc x hx (Ev.not_iff.mpr ht))

theorem const_smul {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    {z : ℋ 𝕜} {k : ℝ} (hz : K.Bd k z) :
    Pack K d T σ (k+c) (z • a) := /-impl-/ by
  exact ha.smul (z := fun _ => z) fun _ _ _ => .const hz

end Pack

theorem Pack.null {d T : ℋ (Set E)} {a : ℋ (E → F)}
    (h : ∀ c, Pack K d T σ c a) : (View.of K d).Null a := /-impl-/ by
  exact (View.null_iff_band 0 σ).mpr fun c => (h c).band

theorem Good.mono (h : Good R K l σ) {τ : ℝ} (hτ : σ ≤ τ) : Good R K l τ := /-impl-/ by
  exact {h with nonneg := h.nonneg.trans hτ, band := h.band.widen hτ}

theorem Pilot.mono [Fintype ι] {P : ℋ (LinearEq ι)}
    (h : Pilot R K l σ P) {τ : ℝ} (hτ : σ ≤ τ) :
    Pilot R K l τ P := /-impl-/ by
  exact ⟨h.toGood.mono hτ, h.wp, fun x hx => (h.tame x hx).cap hτ, h.low⟩

theorem tame_slice {a : ℋ (X 4 → F)} {s : ℋ ℝ} {y : ℋ (X 3)}
    (ha : K.Tame (X.cons s y) σ c a) :
    K.Tame y σ c (slice a s) := /-impl-/ by
  let L := (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  exact ha.comp (Ev.all (CAt.clm ((CAt.const s).prodMk contDiffAt_id) L))
    (((Gauge.Drift.const s).prodMk (.kid y)).clm L)

namespace Good

variable (h : Good R K l σ) {τ : ℝ}
include h

theorem amp {a : ℋ (X 4 → F)}
    (ht : ∀ x : ℋ (X 4), Ev (x ∈ l.tube) → K.Tame x τ c a)
    (hs : ∀ x : ℋ (X 4), Ev (x ∈ l.all) → Ev (x ∉ l.tube) → Ev (a x = 0)) :
    Amp K l τ c a := /-impl-/ by
  exact Pack.mk_of_open h.open_diff (fun x _ => ht x) hs

theorem seed {a : ℋ (X 3 → F)}
    (ht : ∀ y : ℋ (X 3), Ev (y ∈ l.D) → K.Tame y τ c a)
    (hs : ∀ y : ℋ (X 3), Ev (y ∉ l.D) → Ev (a y = 0)) :
    Seed K l τ c a := /-impl-/ by
  exact Pack.mk_of_open (h.compact.mono fun hc => isOpen_univ.sdiff hc.isClosed)
    (fun y _ => ht y) (fun y _ => hs y)

theorem slice {a : ℋ (X 4 → F)} (ha : Amp K l τ c a) :
    Seed K l τ c (slice a l.s) := /-impl-/ by
  have hm (y : ℋ (X 3)) : Ev (X.cons l.s y ∈ l.all) := h.seam
  apply h.seed
  · exact fun y _ => tame_slice (ha.tame _ (hm y))
  · intro y hy
    evt [hy, h.seam_tube, ha.support, hm y] with hy ht hs hm
    exact hs _ hm ((ht y).not.mpr hy)

end Good

variable [Fintype ι]

namespace Good
variable (h : Good R K l σ)
include h

theorem carrier {x : ℋ (X 4)} (hx : Seam.Core l.b x)
    {M : ℋ ℝ} {m : ℝ} (hm : K.Bd m M) (hσ : σ ≤ m) :
    K.Tame x m 0 (carrier l.φ M) := /-impl-/ by
  exact Scale.Tame.carrier ((h.valid hx).mono fun hv => hv.smooth)
    (fun i => (((h.tame_cov hx).apply i).cap hσ).sym) hm

theorem wave {a : ℋ (X 4 → ι → ℂ)} (ha : Amp K l σ c a)
    {M : ℋ ℝ} {m : ℝ} (hm : K.Bd m M) (hσ : σ ≤ m) :
    Amp K l m c (wave l.φ M a) := /-impl-/ by
  have e := (ha.mono hσ le_rfl).smul (z := WKB.carrier l.φ M)
    (fun _ _ ht => h.carrier (h.core_tube ht) hm hσ)
  rw [zero_add] at e
  exact e

end Good

section
open scoped Est
variable {x : ℋ (X 4)} {P : ℋ (LinearEq ι)} {a : ℋ (X 4 → ι → F)}
    {k : ℝ} {τ : ℋ ℝ}

theorem tame_ell (hp : K.Tame x σ k P) (ht : K.Bd k τ) :
    K.Tame x σ k (fun y => ell τ (P y).p) := /-impl-/ by
  dsimp only [ell, Coeff.p, WP.c, WP.d]
  est

theorem tame_op (hσ : 0 ≤ σ) (hp : K.Tame x σ k P) (ht : K.Bd k τ)
    (ha : K.Tame x σ c a) : K.Tame x σ (c+2*σ+k) (op τ P a) := /-impl-/ by
  unfold op
  exact (((Scale.Tame.const ht).smul ((ha.pd 0).pd 0)).mono (by price)).sub
    ((ha.acc hp).mono (by price))

theorem Good.tame_trans (h : Good R K l σ) (hx : Seam.Core l.b x)
    (hp : K.Tame x σ k P) (ht : K.Bd k τ)
    (ha : K.Tame x σ c a) : K.Tame x σ (c+σ+k) (trans τ P l.φ a) := /-impl-/ by
  unfold trans
  dsimp only [Mat.mv, Coeff.low]
  have := h.nonneg
  est [tame_ell hp ht, h.tame_cov hx, h.tame_hess hx]

theorem Good.tame_eik (h : Good R K l σ) (hx : Seam.Core l.b x)
    (hp : K.Tame x σ k P) (ht : K.Bd k τ) :
    K.Tame x σ k (eik τ P l.φ) := /-impl-/ by
  unfold eik Mat.bil
  est [tame_ell hp ht, h.tame_cov hx]

end

theorem imag_mag {M : ℋ ℝ} {m : ℝ} (hm : K.Mag m M) :
    K.Mag m (Complex.I * M) := /-impl-/ by
  constructor <;> dominance only [hm]

theorem Q_vanish {P : LinearEq ι} {φ : X 4 → ℝ} {M : ℝ} {a : X 4 → ι → ℂ} {x : X 4}
    (ha : a =ᶠ[𝓝 x] 0) : Q P φ M a x = 0 := /-impl-/ by
  rw [Q, T, trans_vanish _ _ _ ha, ← op_one, op_vanish _ _ ha, smul_zero, add_zero]

theorem expand_vanish {τ : ℝ} {P : LinearEq ι} {φ : X 4 → ℝ} {M : ℝ}
    {a : X 4 → ι → ℂ} {x : X 4}
    (ha : a =ᶠ[𝓝 x] 0) : expand τ P φ M a x = 0 := /-impl-/ by
  have hz : a x = 0 := ha.eq_of_nhds
  rw [expand, trans_vanish _ _ _ ha, op_vanish _ _ ha, hz, smul_zero,
    smul_zero, add_zero, add_zero]

omit [Fintype ι] in
theorem wave_vanish {φ : X 4 → ℝ} {M : ℝ} {a : X 4 → ι → ℂ} {x : X 4}
    (ha : a =ᶠ[𝓝 x] 0) : wave φ M a =ᶠ[𝓝 x] 0 := /-impl-/ by
  filter_upwards [ha] with y hy
  rw [wave, hy, Pi.zero_apply, smul_zero]

namespace Good
variable (h : Good R K l σ)
include h

theorem zone {x : ℋ (X 4)} (hx : Seam.Core l.b x) : Ev (x ∈ l.b.zone) := /-impl-/ by
  obtain ⟨ht, _, ha, hx⟩ := hx
  evt [ht, hx, h.radius] with ht hx hr
  exact ⟨ht, by price⟩

theorem tame_expand {x : ℋ (X 4)} (hx : Seam.Core l.b x)
    {τ : ℋ ℝ} {P : ℋ (LinearEq ι)} {a : ℋ (X 4 → ι → ℂ)} {k : ℝ}
    (hp : K.Tame x σ k P) (ht : K.Bd k τ) (ha : K.Tame x σ c a)
    {M : ℋ ℝ} {m : ℝ} (hm : K.Mag m M) (hσ : σ ≤ m) :
    K.Tame x σ (c+m+k) (expand τ P l.φ M a) := /-impl-/ by
  have hi := imag_mag hm
  unfold expand
  refine Scale.Tame.add (.add ?_ ((h.tame_trans hx hp ht ha).mono (by price))) ?_
  · exact (((Scale.Tame.const hi.bd).mul (h.tame_eik hx hp ht).ofReal).smul ha).mono (by price)
  · exact ((Scale.Tame.const hi.lo.inv).smul (tame_op h.nonneg hp ht ha)).mono (by price)

/-- Off-diagonal forcing, in normalized amplitude units. -/
theorem expand_zero {P : ℋ (LinearEq ι)} {a : ℋ (X 4 → ι → ℂ)} {k : ℝ}
    (hp : ∀ x : ℋ (X 4), Ev (x ∈ l.tube) → K.Tame x σ k P)
    (ha : Amp K l σ c a) {M : ℋ ℝ} {m : ℝ} (hm : K.Mag m M) (hσ : σ ≤ m) :
    Amp K l σ (c+m+k) (expand 0 P l.φ M a) := /-impl-/ by
  apply h.amp
  · intro x hx
    have hc := h.core_tube hx
    exact h.tame_expand hc (hp x hx) .zero (ha.tame x hc.1) hm hσ
  · intro x hx ht
    exact (ha.localize x hx ht).mono fun h => expand_vanish h

omit [Fintype ι] in
theorem ell_core {x : ℋ (X 4)} (hx : Seam.Core l.b x) {P : ℋ (LinearEq ι)}
    (hp : Ev ((P x).p = wpOf (l.b.g x))) :
    Ev (ell 1 (P x).p = ((l.b.g x).inv 0 0)⁻¹ • (l.b.g x).inv) := /-impl-/ by
  evt [hp, h.zone hx, h.temporal] with hp hz ht
  have hg := (ht x hz).eventually_temporal.self_of_nhds
  rw [hp, ell_one _ hg.wpOf_good.1, hg.ell_wpOf]

end Good

namespace Pilot

variable {P : ℋ (LinearEq ι)} (h : Pilot R K l σ P)
include h

theorem eik {x : ℋ (X 4)} (hx : Seam.Core l.b x) :
    Ev (eik 1 P l.φ x = 0) := /-impl-/ by
  have hel := h.ell_core hx (P := P) ((h.wp.and (h.zone hx)).mono fun h => h.1 _ h.2)
  evt [hel, h.valid hx] with hel hv
  have he : (l.b.g x).inv.bil (cov l.φ x) (cov l.φ x) = 0 := hv.null
  rw [WKB.eik, hel, Mat.smul_bil, he, smul_zero]

theorem single {a : ℋ (X 4 → ι → F)} (ha : Amp K l σ c a) :
    Amp K l σ (c+2*σ) (Twin.single P a) := /-impl-/ by
  simp only [← op_one]
  apply h.toGood.amp
  · intro x hx
    have hc := h.core_tube hx
    exact (tame_op h.nonneg (h.tame x (h.zone hc)) (K.const_bd 1)
      (ha.tame x hc.1)).mono (by price)
  · intro x hx ht
    exact (ha.localize x hx ht).mono fun h => op_vanish _ _ h

theorem t_amp {a : ℋ (X 4 → ι → F)} (ha : Amp K l σ c a) :
    Amp K l σ (c+σ) (T P l.φ a) := /-impl-/ by
  apply h.toGood.amp
  · intro x hx
    have hc := h.core_tube hx
    exact (h.tame_trans hc (h.tame x (h.zone hc)) (K.const_bd 1)
      (ha.tame x hc.1)).mono (by price)
  · intro x hx ht
    exact (ha.localize x hx ht).mono fun h => trans_vanish _ _ _ h

variable {a : ℋ (X 4 → ι → ℂ)} (ha : Amp K l σ c a) {M : ℋ ℝ}
include ha

/-- The lower-order operator `Q − T` gives a gain of `m − 2σ` on the amplitude. -/
theorem q_sub_t {m : ℝ} (hm : K.Mag m M) :
    Amp K l σ (c+2*σ-m) (Q P l.φ M a - T P l.φ a) := /-impl-/ by
  have hz := (h.single ha).const_smul (imag_mag hm).lo.inv
  change Amp K l σ (c+2*σ-m)
    (T P l.φ a + (Complex.I * M)⁻¹ • Twin.single P a - T P l.φ a)
  simp only [add_sub_cancel_left]
  exact hz.weaken (by price)

theorem q_amp {m : ℝ} (hm : K.Mag m M) (hσ : σ ≤ m) :
    Amp K l σ (c+σ) (Q P l.φ M a) := /-impl-/ by
  have hz := h.q_sub_t ha hm
  have hv := (hz.weaken (by price : c+2*σ-m ≤ c+σ)).add (h.t_amp ha)
  simp only [sub_add_cancel] at hv
  exact hv

theorem single_wave (hm : Ev (M ≠ 0)) :
    Ev (∀ x ∈ l.all, Twin.single P (wave l.φ M a) x =
        (carrier l.φ M x * (Complex.I * M)) • Q P l.φ M a x) := /-impl-/ by
  refine Ev.forall_imp.mpr fun x hx => ?_
  by_cases ht : Ev (x ∈ l.tube)
  · have hc := h.core_tube ht
    evt [hm, (ha.tame x hx).smooth, h.eik hc, h.valid hc] with hm ha he hv
    exact WKB.single_wave _ (hv.smooth.lower le_top) (ha.lower le_top) he hm
  · evt [ha.localize x hx (Ev.not_iff.mpr ht)] with ha
    rw [← op_one, op_vanish _ _ (wave_vanish ha), Q_vanish ha, smul_zero]

omit ha in
theorem emit {m : ℝ} (hm : K.Mag m M) (hσ : σ ≤ m)
    {u : ℋ (X 4 → ι → ℂ)} (ha : Amp K l σ c a)
    (he : (slab K l).Null a)
    (hu : Ev (∀ x ∈ l.all, u x =
      (carrier l.φ M x * (Complex.I * M)) • a x)) :
    (slab K l).Null u := /-impl-/ by
  refine Pack.null (T := l.tube) (σ := m) fun k => ?_
  have hlow := (ha.of_null he σ (k-m)).const_smul (imag_mag hm).bd
  have hw := h.wave hlow hm.bd hσ
  refine (hw.weaken (by price)).congr h.open_all ?_
  evt [hu]
  intro x hx
  rw [hu x hx, wave, Pi.smul_apply, smul_smul]

/-- If `Q a` is null the modulated wave is a homogeneous solution up to null. -/
theorem null_single_wave {m : ℝ} (hm : K.Mag m M) (hσ : σ ≤ m)
    (he : (slab K l).Null (Q P l.φ M a)) :
    (slab K l).Null (Twin.single P (wave l.φ M a)) := /-impl-/ by
  exact h.emit hm hσ (h.q_amp ha hm hσ) he (h.single_wave ha hm.lo.ne_zero)

end Pilot

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB
