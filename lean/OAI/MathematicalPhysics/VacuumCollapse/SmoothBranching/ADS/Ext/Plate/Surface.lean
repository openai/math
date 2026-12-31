module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Flow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import Mathlib.Tactic.ScopedNS

/-!
# Energy shell proof

Implementation of `ShellTheory` and `PeelTheory`.

We solve for the energy by fixed point on a disc. A step with
slope frozen on the nominal graph will do; the iteration will
also be used in rendering. Transversality gives comparison even
at points throughout a much bigger tube.

`top_arc` proves analyticity by an implicit principle: it's enough
to be able to test the Hamiltonian on small analytic perturbations
of the nominal graph. Near the end, `error_shell` gives the reduction
from the evolution of a full Hamiltonian to the evolution of its energy
graph.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc Ultra Set

section
variable [Zoom] {w d : ℝ} {τ σ : K} {z : Pt K} {N : Fn K} {H : FullFn K}

theorem cancel_price_left (h : ExactPrice 0 σ) : Price d (σ * τ) ↔ Price d τ := by
  constructor
  · intro hp
    simpa only [← mul_assoc, inv_mul_cancel₀ h.ne_zero, one_mul, neg_zero, zero_add]
      using h.inv.price.mul hp
  · intro hp
    simpa using h.price.mul hp

theorem cancel_price_div (h : ExactPrice 0 σ) : Price d (τ / σ) ↔ Price d τ := by
  rw [div_eq_mul_inv, mul_comm]
  exact cancel_price_left (by simpa using h.inv)

theorem exact_of_high_sub (h : ExactPrice d σ) (g : High d (τ - σ)) : ExactPrice d τ := by
  simpa only [add_sub_cancel] using h.add g

theorem hang_single : hang 0 1 = (0, Pi.single 0 1) := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i using Fin.cases <;> simp [hang_zero,hang_succ]

/-! ## Probe in τ -/

@[expose] def probe (H : FullFn K) (z : Pt K) (τ : K) : K := H (hang z τ)

theorem probe_deriv [ArcTheory] (hf : HolAt H (hang z τ)) :
    HasDifZ (probe H z) τ 1 (dτ H (hang z τ)) := by
  unfold dτ OpticK.dp
  rw [← hang_single]
  have hh : HasDifZ (hang z) τ 1 (hang 0 1) :=
    ((HasDifZ.const (x:=τ) (v:=1) z).pair HasDifZ.id).linear hangLin
  exact hh.comp hf

namespace Shell

theorem nominal (h : Shell w N H) (hz : z ∈ band) : shell N z ∈ fullBand :=
  shell_mem_fullBand hz (h.paid_N _ hz)

theorem lifts_probe (h : Shell w N H) (hz : z ∈ band) :
    LiftsOn (probe H z) OpticK.clock :=
  h.lifts.comp (((LiftsOn.const z).pair .id).linear hangLin)
    (fun _ ht => hang_mem_fullBand hz ht)

theorem hol_probe (h : Shell w N H) (hz : z ∈ band) :
    Hol (probe H z) (disc w (-N z)) :=
  (h.hol _ (h.nominal hz)).comp (((Hol.const z).pair .id).linear hangLin)
    (fun _ ht => hang_mem_disc mem_disc_self ht)

theorem room (h : Shell w N H) (hz : z ∈ band) : disc w (-N z) ⊆ OpticK.clock :=
  OpticK.Clock.disc_subset (h.paid_N _ hz).neg h.pos.le

private theorem four (h : Shell w N H) : w ≤ 4*w := by linarith only [h.pos]
private theorem ten (h : Shell w N H) : 4*w < 10*w := by linarith only [h.pos]

private def step (N : Fn K) (H : FullFn K) (z : Pt K) (τ : K) :=
  τ - probe H z τ * (dτ H (shell N z))⁻¹

variable [ArcTheory]

theorem deriv_probe (h : Shell w N H) (hz : z ∈ band) (ht : Price 0 τ) :
    HasDifZ (probe H z) τ 1 (dτ H (hang z τ)) :=
  probe_deriv ⟨w,h.hol _ (hang_mem_fullBand hz ht)⟩

theorem slope_disc (h : Shell w N H) (hz : z ∈ band) (ht : τ ∈ disc (4*w) (-N z)) :
    Price w (dτ H (hang z τ) - dτ H (shell N z)) := by
  have hs := h.hol_probe hz
  have hl := hs.hol_difZ_const (.disc ..) (1 : K)
  have hp x (hx : x ∈ disc w (-N z)) :=
    hs.price_difZ_disc (fun _ hy => h.price _ (hang_mem_fullBand hz (h.room hz hy))) hx
      (Price.one : Price 0 (1 : K))
  have h1 := disc_anti h.four ht
  have hD := hl.price_sub_disc hp h1 mem_disc_self (mem_disc.mp ht).price
  rw [(h.deriv_probe hz (h.room hz h1)).difZ,
    (h.deriv_probe hz (h.room hz mem_disc_self)).difZ] at hD
  exact hD.mono (by linarith)

private theorem lip (h : Shell w N H) (hz : z ∈ band) :
    PriceLip w (step N H z) (disc (4*w) (-N z)) := by
  have hs : Hol (step N H z) (disc (4*w) (-N z)) :=
    .sub .id (((h.hol_probe hz).mono (disc_anti h.four)).mul (.const _))
  have hd := h.slope _ hz
  intro x hx y hy p hp
  rw [add_comm]
  refine hs.price_sub_of_difZ (fun t ht v hv => ?_) hx hy hp
  have h0 : HasDifZ (step N H z) t 1
      ((dτ H (shell N z) - dτ H (hang z t)) / dτ H (shell N z)) := by
    have ht' := h.deriv_probe hz (h.room hz (disc_anti h.four ht))
    refine (HasDifZ.id.sub (ht'.mul (HasDifZ.const (dτ H (shell N z))⁻¹))).congr_value ?_
    rw [sub_div, div_self hd.ne_zero, mul_zero, add_zero, div_eq_mul_inv]
  rw [(hs.at_disc ht).difZ_eq_smul, h0.difZ]
  simpa using hv.smul ((cancel_price_div hd).mpr (h.slope_disc hz ht).sub_symm)

omit [ArcTheory] in
private theorem step_sub (N : Fn K) (H : FullFn K) (z : Pt K) (t : K) :
    step N H z t - t = -(H (hang z t) / dτ H (shell N z)) := by
  rw [step,probe,div_eq_mul_inv]
  abel

omit [ArcTheory] in
private theorem step_price (h : Shell w N H) (hz : z ∈ band) :
    Price d (step N H z τ - τ) ↔ Price d (H (hang z τ)) := by
  rw [step_sub,price_neg_iff,cancel_price_div (h.slope _ hz)]

omit [ArcTheory] in
private theorem step_fixed (h : Shell w N H) (hz : z ∈ band) :
    step N H z τ = τ ↔ H (hang z τ) = 0 := by
  rw [← sub_eq_zero,step_sub,neg_eq_zero,div_eq_zero_iff]
  exact or_iff_left (h.slope _ hz).ne_zero

variable [GenericTheory]

private theorem weak (h : Shell w N H) (hz : z ∈ band) :
    WeakDisc (4*w) (step N H z) (-N z) := by
  have hl := (h.lifts_probe hz).mono ((disc_anti h.four).trans (h.room hz))
  refine .of_priceLip (.sub .id (hl.mul (.const _))) (h.lip hz) h.pos ?_
  exact ((h.step_price hz).mpr (h.residual _ hz)).high h.ten

private theorem identifies (h : Shell w N H) (hz : z ∈ band) :
    -(top N H z) = fixedZ (step N H z) (disc (4*w) (-N z)) := by
  have hw := h.weak hz
  rw [top_on hz, onBand, neg_neg]
  refine selectZero_eq _ _
    ⟨h.room hz (disc_anti h.four hw.mem),(h.step_fixed hz).mp hw.fixed⟩
    fun t ht hne => lt_of_not_ge fun ge => hne ?_
  exact (hw.eq ((mem_disc.mp hw.mem).of_abs_le ge) ((h.step_fixed hz).mpr ht.2)).symm

theorem zero_top (h : Shell w N H) (hz : z ∈ band) : H (shell (top N H) z) = 0 := by
  rw [shell,h.identifies hz]
  exact (h.step_fixed hz).mp (h.weak hz).fixed

theorem disc_price_iff (h : Shell w N H) (hz : z ∈ band) (ht : τ ∈ disc (4*w) (-N z)) :
    Price d (τ + top N H z) ↔ Price d (H (hang z τ)) := by
  have e := ((h.weak hz).price_fixed_iff (p:=d) ht).trans (h.step_price hz)
  rw [← h.identifies hz] at e
  simpa only [show -top N H z - τ = -(τ + top N H z) by abel, price_neg_iff] using e

theorem slope_top (h : Shell w N H) (hz : z ∈ band) :
    ExactPrice 0 (dτ H (shell (top N H) z)) := by
  rw [shell,h.identifies hz]
  exact exact_of_high_sub (h.slope _ hz) ((h.slope_disc hz (h.weak hz).mem).high h.pos)

theorem near_top (h : Shell w N H) (hz : z ∈ band) : Price (10*w) (top N H z - N z) := by
  rw [sub_eq_add_neg,add_comm]
  exact (h.disc_price_iff hz mem_disc_self).mpr (h.residual _ hz)

theorem paid_top (h : Shell w N H) : Paid 0 (top N H) := by
  intro z hz
  simpa only [sub_add_cancel] using
    ((h.near_top hz).mono (by linarith only [h.pos])).add (h.paid_N _ hz)

theorem full_top (h : Shell w N H) (hz : z ∈ band) :
    shell (top N H) z ∈ fullBand :=
  shell_mem_fullBand hz (h.paid_top _ hz)

/-! ## Transverse comparison -/

omit [ArcTheory] [GenericTheory] in
private theorem connected (τ : K) : (disc 0 τ).OrdConnected where
  out' x hx y hy z hz := disc_subset hx <|
    ((mem_disc.mp hy).sub_trans (mem_disc.mp hx).sub_symm).of_abs_le (by
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]
      exact (sub_le_sub_right hz.2 x).trans (le_abs_self _))

theorem transverse_price_iff [IntegrationTheory] (h : Shell w N H) (hz : z ∈ band)
    (htr : Transverse N H z) (ht : High 0 (τ + N z)) :
    Price d (τ + top N H z) ↔ Price d (H (hang z τ)) := by
  have sub : uIcc (-top N H z) τ ⊆ disc 0 (-N z) := by
    rw [h.identifies hz]
    exact (connected _).uIcc_subset (disc_anti (by linarith only [h.pos]) (h.weak hz).mem)
      (by rwa [mem_disc, sub_neg_eq_add])
  have hc := sub.trans (OpticK.Clock.disc_subset (h.paid_N _ hz).neg le_rfl)
  obtain ⟨x,hx,e⟩ := OpticK.intermediate ((h.lifts_probe hz).mono hc)
    (fun x hx => h.deriv_probe hz (hc hx))
  have ez : probe H z (-top N H z) = 0 := h.zero_top hz
  rw [ez, sub_zero, sub_neg_eq_add] at e
  have hx' := sub hx
  rw [mem_disc,sub_neg_eq_add] at hx'
  change _ ↔ Price d (probe H z τ)
  rw [e,cancel_price_left (exact_of_high_sub (h.slope _ hz) (htr x hx'))]

end Shell

/-! ## Analytic dependence -/

variable [ArcTheory] [GenericTheory]

/-- Arc test for the selected graph. Only requires tests along
small arc corrections to the nominal approximation. -/
theorem top_arc {N : K → Fn K} {H : K → FullFn K} {z : K → Pt K}
    (hs : ∀ t ∈ delta, Shell w (N t) (H t)) (hz : ∀ t ∈ delta, z t ∈ band)
    (hn : Arc (fun t => N t (z t)))
    (hh : ∀ c, Arc c → (∀ t ∈ delta, Price (10*w) (c t)) →
      Arc (fun t => H t (hang (z t) (-N t (z t) + c t)))) :
    Arc (fun t => top (N t) (H t) (z t)) := by
  let x t := -top (N t) (H t) (z t)
  let m t := -N t (z t)
  let c t := m t + (x 0 - m 0)
  have near t (ht : t ∈ delta) : Price (10*w) (x t - m t) := by
    dsimp [x,m]
    rw [neg_sub_neg]
    exact ((hs _ ht).near_top (hz _ ht)).sub_symm
  have pc {t y} (hy : y ∈ disc (10*w) (c t)) : Price (10*w) (y - m t) :=
    (mem_disc.mp hy).price.sub_trans (by simpa [c] using near 0 High.zero)
  have iff_ {t y e} (ht : t ∈ delta) (hy : y ∈ disc (10*w) (c t)) :
      Price e (y - x t) ↔ Price e (H t (hang (z t) y)) := by
    simp only [x,sub_neg_eq_add]
    exact (hs _ ht).disc_price_iff (hz _ ht) ((pc hy).high (hs _ ht).ten)
  suffices ha : Arc x from ha.neg.congr (fun _ _ => neg_neg _)
  refine arc_implicit (10*w) (10*w) (fun t y => H t (hang (z t) y)) (c:=c)
    (hn.neg.add (.const _)) (by simp [c])
    (fun _ ht => (hs _ ht).zero_top (hz _ ht)) ?_ ?_ ?_
  · intro y hy hym
    exact (hh _ (hy.sub hn.neg) (fun _ ht => pc (hym _ ht))).congr (fun t _ =>
      congrArg (fun u => H t (hang (z t) u)) (add_sub_cancel ..))
  · exact fun _ ht _ hy => (iff_ ht hy).mp ((pc hy).sub_trans (near _ ht).sub_symm)
  · exact fun _ ht _ hy _ _ hp => ((iff_ ht hy).mpr hp).sub_symm

theorem hol_top_family
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {x : A} {N : A → Fn K} {H : A → FullFn K} {z : A → Pt K}
    (hs : ∀ y ∈ disc w x, Shell w (N y) (H y))
    (hz : z x ∈ band) (hm : MapsTo z (disc w x) (disc w (z x))) (hz' : Hol z (disc w x))
    (hn : Hol (fun y => N y (z y)) (disc w x))
    (hh : Hol (Function.uncurry H) (disc w (x,shell (N x) (z x)))) :
    Hol (fun y => top (N y) (H y) (z y)) (disc (10*w) x) := by
  have hw := (hs x mem_disc_self).pos
  have hw' : w < 10*w := by linarith only [hw]
  have land {y} (hy : y ∈ disc w x) :=
    disc_subset_band hz hw.le (hm hy)
  intro g hg hg'
  have gx {t} (ht : t ∈ delta) := disc_anti hw'.le (hg' ht)
  have hNa := hn hg (fun _ => gx)
  refine top_arc (fun _ ht => hs _ (gx ht)) (fun _ ht => land (gx ht)) hNa ?_
  intro c hc pc
  refine hh (hg.pair (((hz' hg (fun _ => gx)).pair (hNa.neg.add hc)).linear hangLin)) ?_
  rw [disc_prod]
  intro t ht
  refine ⟨gx ht,hang_mem_disc (hm (gx ht)) ?_⟩
  have hd := hn.high_sub_disc (fun _ hy => (hs _ hy).paid_N _ (land hy)) (gx ht) mem_disc_self
    (mem_disc.mp (hg' ht))
  apply mem_disc.mpr
  rw [add_sub_right_comm, neg_sub_neg]
  exact (hd.sub_symm.mono (by linarith only [hw])).add ((pc _ ht).high hw')

theorem Shell.hol_top (h : Shell w N H) (hz : z ∈ band) :
    Hol (top N H) (disc (10*w) z) :=
  hol_top_family (z:=fun z => z) (fun _ _ => h) hz (fun _ hy => hy) Hol.id (h.hol_N _ hz)
    ((h.hol _ (h.nominal hz)).comp Hol.id.snd (fun _ hx => by
      rw [disc_prod] at hx; exact hx.2))

/-! ## Rendering -/

omit [ArcTheory] [GenericTheory] in
theorem reads_basis {n : ℕ} (i : Fin n) :
    Reads (Pi.single i 1 : Fin n → K) (Pi.single i 1) := by
  intro j
  simp only [Pi.single_apply]
  split
  · exact .one
  · exact .zero

variable [TransferTheory] [FilterTheory]

theorem Shell.render_top (h : Shell w N H)
    {n : Hy (Fn ℝ)} {r : Hy (FullFn ℝ)} {s : Hy ℝ} {x : Hy (Pt ℝ)}
    (hz : z ∈ band) (hx : Reads z x) (hn : Reads (N z) (n x)) (hr : ModelsOn H r fullBand)
    (hs : Reads σ s) (hσ : ExactPrice d σ) (hd : w ≤ d) :
    Reads (top N H z) (topR s n r x) := by
  have hmodel := hr.mono (disc_subset_fullBand (h.nominal hz) h.pos.le)
  have slopeRead : Reads (dτ H (shell N z))
      (Render.difZ s r (hangR x (-n x)) (0,Pi.single 0 1)) :=
    hmodel.render_difZ (h.hol _ (h.nominal hz)) hs hσ (h.pos.trans_le hd) hd
      (reads_hang hx hn.neg) (Reads.zero.pair (reads_basis 0))
  rw [← neg_neg (top N H z),h.identifies hz]
  unfold topR
  refine Reads.neg ((h.weak hz).render ?_ mem_disc_self hn.neg)
  intro τ hτ u hu
  have hrτ := hr (hang_mem_fullBand hz (h.room hz (disc_anti h.four hτ))) (reads_hang hx hu)
  rw [step, probe, ← div_eq_mul_inv]
  exact hu.sub (hrτ.div slopeRead (h.slope _ hz).ne_zero)

theorem lifts_top_family
    {A R : Type} [Reps A R] {U : Set A} {N : A → Fn K} {H : A → FullFn K} {z : A → Pt K}
    (hs : ∀ y ∈ U, Shell w (N y) (H y))
    (hz : MapsTo z U band)
    (lz : LiftsOn z U) (ln : LiftsOn (fun y => N y (z y)) U)
    (lh : LiftsOn (Function.uncurry H) (U ×ˢ fullBand)) :
    LiftsOn (fun y => top (N y) (H y) (z y)) U := by
  refine ⟨fun x => topR (stepR w) (fun _ => ln.model x)
    (fun p => lh.model (x,p)) (lz.model x), ?_⟩
  intro y hy x hx
  exact (hs _ hy).render_top (hz hy) (lz.models hy hx) (ln.models hy hx)
    (fun _ hp _ hp' => lh.models ⟨hy,hp⟩ (hx.pair hp')) (.mon w) (.mon w) le_rfl

theorem Shell.lifts_top (h : Shell w N H) : LiftsOn (top N H) band :=
  lifts_top_family (fun _ _ => h) (fun _ hy => hy) LiftsOn.id h.lifts_N
    (h.lifts.comp LiftsOn.id.snd (fun _ hx => hx.2))

end

/-! ## From the Euler equation to homogeneity on the band -/

section
variable [Zoom] {E : Fn K} {z : Pt K}

theorem positive_exact_connected : OrdConnected {x : K | 0 < x ∧ ExactPrice 0 x} where
  out' _ hx _ hy _ ht :=
    ⟨hx.1.trans_le ht.1,
      hy.2.price.of_le (hx.1.le.trans ht.1) ht.2,
      hx.2.low.of_abs_le ((abs_of_pos hx.1).le.trans (ht.1.trans (le_abs_self _)))⟩

theorem ray_eq [ArcTheory] [IntegrationTheory]
    (hl : LiftsOn E band) (hr : ∀ x ∈ band, HolAt E x)
    (he : ∀ x ∈ band, difZ E x (0,x.2) = E x)
    (hz : z ∈ band) {r : K} (hp : 0 < r) (hpr : ExactPrice 0 r) :
    E (zoom r z) = r * E z := by
  have hs := positive_exact_connected.uIcc_subset (x:=1) (y:=r) ⟨zero_lt_one, .one⟩ ⟨hp,hpr⟩
  have hm {t} (ht : t ∈ uIcc 1 r) : zoom t z ∈ band := zoom_mem_band hz (hs ht).2
  have hn t (ht : t ∈ uIcc 1 r) := (hs ht).1.ne'
  have hf : LiftsOn (fun t => E (zoom t z)) (uIcc 1 r) :=
    hl.comp ((LiftsOn.const z.1).pair (LiftsOn.id.smul (.const z.2))) (fun _ ht => hm ht)
  have ee : E (zoom r z) / r = E (zoom 1 z) / 1 := by
    refine OpticK.equal_end (hf.div .id hn) ?_
    intro t ht
    have hd : HasDifZ (fun t => zoom t z) t 1 (0,z.2) :=
      (HasDifZ.const z.1).pair ((HasDifZ.id.smul (.const z.2)).congr_value (by simp))
    have h := hr _ (hm ht)
    refine ((hd.comp h).div .id (hn t ht)).congr_value ?_
    rw [mul_one,mul_comm,← smul_eq_mul, ← h.difZ_dir_smul]
    simp only [Prod.smul_mk,smul_zero]
    rw [show t • z.2 = (zoom t z).2 from rfl, he _ (hm ht),sub_self,zero_div]
  rw [zoom_one,div_one, div_eq_iff hp.ne',mul_comm] at ee
  exact ee

theorem band_extension [ArcTheory] [IntegrationTheory]
    (hl : LiftsOn E band) (hr : ∀ x ∈ band, HolAt E x)
    (he : ∀ x ∈ band, difZ E x (0,x.2) = E x)
    (hz : z ∈ band) :
    len z * E (snapUnit z) = E z := by
  have hz' := band_subset_slit hz
  rw [← ray_eq hl hr he (snapUnit_mem_band hz') (len_pos hz') (exactPrice_len hz),
      zoom_snapUnit hz']

/-! ## Factoring the differential -/

theorem hang_affine (y : Pt K) (τ σ : K) :
    hang y (τ+σ) = hang y τ + σ • hang 0 1 := by
  change hangLin (y,τ+σ) = hangLin (y,τ) + σ • hangLin (0,1)
  rw [← map_smul,← map_add]
  simp

theorem dif_of_shell [ArcTheory] {H : FullFn K}
    (hE : HolAt E z) (hH : HolAt H (shell E z))
    (he : ∀ᶠ x in nhdsZ z, H (shell E x) = 0)
    (v : Full K) :
    difZ H (shell E z) v =
      dτ H (shell E z) * (v.2 0 + difZ E z (drop v)) := by
  have hd := ((hasDifZ_shell hE (drop v)).comp hH).difZ
  rw [difZ_congr he,difZ_const] at hd
  have hv : v = hang (drop v) (-difZ E z (drop v)) +
      (v.2 0 + difZ E z (drop v)) • hang 0 1 := by
    rw [← hang_affine,add_comm (v.2 0), neg_add_cancel_left,hang_drop]
  nth_rw 1 [hv]
  rw [hH.difZ_dir_add,← hd,zero_add,hH.difZ_dir_smul,smul_eq_mul,mul_comm,hang_single]
  rfl

variable {N : Fn K} {H : FullFn K} {w : ℝ}
variable [ArcTheory] [GenericTheory]

theorem Shell.holAt_top (h : Shell w N H) (hz : z ∈ band) :
    HolAt (top N H) z := ⟨_,h.hol_top hz⟩

theorem Shell.factor (h : Shell w N H) (hz : z ∈ band) (v : Full K) :
    difZ H (shell (top N H) z) v =
      dτ H (shell (top N H) z) * (v.2 0 + difZ (top N H) z (drop v)) :=
  dif_of_shell (h.holAt_top hz) ⟨_,h.hol _ (h.full_top hz)⟩
    (Filter.mem_of_superset (wideZ_band.near hz) (fun _ => h.zero_top)) v

theorem Shell.euler_top (h : Shell w N H) (hc : Central H) (hz : z ∈ band) :
    difZ (top N H) z (0,z.2) = top N H z := by
  have e := hc _ (h.full_top hz) (h.zero_top hz)
  rw [h.factor hz,mul_eq_zero,or_iff_right (h.slope_top hz).ne_zero] at e
  have hh : OpticK.euler (shell (top N H) z) = hang (0,z.2) (-top N H z) := rfl
  rwa [hh,hang_zero,drop_hang,neg_add_eq_zero,eq_comm] at e

variable [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem Shell.conic_top (h : Shell w N H) (hc : Central H) : Conic (top N H) := by
  refine Degree.conic ((degree_rehang 1 (top N H)).congr (fun z hz => ?_))
  rw [rehang,pow_one]
  by_cases hb : z ∈ band
  · exact band_extension h.lifts_top (fun _ => h.holAt_top) (fun _ => h.euler_top hc) hb
  rw [top_off hb,top_on (snapUnit_mem_band hz)]
  rfl

/-! ## Assembly -/

private theorem laws (h : Shell w N H) : TopLaws w N H where
  zero := h.zero_top
  slope := h.slope_top
  near _ := h.near_top
  paid := h.paid_top
  hol := h.hol_top
  lifts := h.lifts_top
  price_iff hz ht := h.disc_price_iff hz (by
    rw [mem_disc,sub_neg_eq_add]
    exact ht.high (by linarith only [h.pos]))
  transverse_iff := h.transverse_price_iff
  conic := h.conic_top
  renders hn hr hs hσ hd _ hz _ hx := h.render_top hz hx (hn hz hx) hr hs hσ hd

omit [IntegrationTheory] in
private theorem group {N : K → Fn K} {H : K → FullFn K}
    (h : ShellGroup w N H) : TopGroupLaws w N H where
  hol {x} hx :=
    hol_top_family (z:=Prod.snd) (N:=fun y : K × Pt K => N y.1) (H:=fun y => H y.1)
      (fun _ _ => h.at_v _) hx (fun _ hy => by rw [disc_prod] at hy; exact hy.2)
      Hol.id.snd (h.hol_N x hx)
      ((h.hol (x.1,_) ((h.at_v x.1).nominal hx)).comp (Hol.id.fst.fst.pair Hol.id.snd) (by
        intro y hy
        rw [disc_prod,disc_prod] at hy
        rw [disc_prod]
        exact ⟨hy.1.1,hy.2⟩))
  lifts :=
    lifts_top_family (z:=Prod.snd) (N:=fun y : K × Pt K => N y.1) (H:=fun y => H y.1)
      (fun _ _ => h.at_v _) (fun _ hy => hy) LiftsOn.id.snd h.lifts_N
      (h.lifts.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hy => hy.2))
end

theorem provideShell [ArcTheory] [GenericTheory] [IntegrationTheory]
    [TransferTheory] [FilterTheory] : ShellTheory :=
  ⟨laws,group⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Plate.provideShell

/-! ## Drift and time evolution of shells -/

section
variable [Zoom] [ArcTheory] {E : Fn K} {z : Pt K}

theorem dif_over_shell (hE : HolAt E z) (v : Full K) :
    difZ (over E) (shell E z) v = v.2 0 + difZ E z (drop v) := by
  have hh : HolAt E (drop (shell E z)) := by rwa [drop_shell]
  rw [dif_over hh,drop_shell]

theorem holAt_over_shell (hE : HolAt E z) : HolAt (over E) (shell E z) :=
  holAt_over (by rwa [drop_shell])

theorem dif_shell_char (hE : HolAt E z) :
    difZ (shell E) z (charVec E z) = OpticK.X (over E) (shell E z) := by
  let v := OpticK.X (over E) (shell E z)
  have he : drop v = charVec E z := by
    unfold v
    rw [drop_X_over (by rwa [drop_shell]),drop_shell]
  have hτ : v.2 0 = -difZ E z (drop v) := by
    rw [← add_eq_zero_iff_eq_neg, ← dif_over_shell hE]
    exact OpticK.br_self (holAt_over_shell hE)
  rw [← he,(hasDifZ_shell hE _).difZ,← hτ,hang_drop]

theorem drift_shell {J : FullFn K} (hE : HolAt E z) (hJ : HolAt J (shell E z)) :
    drift E (J ∘ shell E) z = OpticK.br (over E) J (shell E z) := by
  unfold drift Function.comp
  rw [hJ.difZ_comp (holAt_shell hE),dif_shell_char hE,OpticK.br]

end

section
variable [Zoom] [ArcTheory] {E G : Family K} {H J : K → FullFn K}
variable {s : K} {z : Pt K}

theorem error_shell
    (hE : HolAt (Function.uncurry E) (s,z))
    (hH : HolAt (Function.uncurry H) (s, shell (E s) z))
    (zero : ∀ᶠ x in nhdsZ (s,z), H x.1 (shell (E x.1) x.2) = 0)
    (hJ : HolAt (J s) (shell (E s) z))
    (hg : ∀ᶠ y in nhdsZ z, G s y = J s (shell (E s) y)) :
    error4 H J s (shell (E s) z) =
      dτ (H s) (shell (E s) z) * error E G s z := by
  let u := shell (E s) z
  have hc : HolAt (fun t => E t z) s :=
    hE.comp (f:=fun t => (t,z)) (HolAt.id.pair (.const z))
  have he : HolAt (E s) z := hE.comp ((HolAt.const s).pair .id)
  have hh : HolAt (H s) u := hH.comp ((HolAt.const s).pair .id)
  obtain ⟨p,hp⟩ := zero
  rw [disc_prod] at hp
  have factor := dif_of_shell he hh (by
    exact ⟨p, fun y hy => @hp (s,y) ⟨mem_disc_self,hy⟩⟩)
  have dsH : ds H s u = dτ (H s) u * ds E s z := by
    have df : HasDifZ (fun t => shell (E t) z) s 1 (hang 0 (-ds E s z)) :=
      ((HasDifZ.const z).pair (hc.hasDifZ 1).neg).linear hangLin
    have e := (((HasDifZ.id.pair df).comp hH).congr
      (g:=fun _ => 0) ⟨p,fun t ht => @hp (t,z) ⟨ht,mem_disc_self⟩⟩).difZ
    rw [difZ_const, OpticK.difZ_split hH] at e
    change 0 = ds H s u + difZ (H s) u _ at e
    rw [factor, drop_hang, hang_zero, difZ_dir_zero, add_zero, mul_neg, ← sub_eq_add_neg] at e
    exact sub_eq_zero.mp e.symm
  have brH : OpticK.br (J s) (H s) u =
      -(dτ (H s) u * drift (E s) (G s) z) := by
    have eq : drift (E s) (G s) z = drift (E s) (J s ∘ shell (E s)) z := difZ_congr hg _
    rw [eq, drift_shell he hJ, OpticK.br_skew (holAt_over_shell he) hJ,
      mul_neg,neg_neg,OpticK.br,OpticK.br,factor,dif_over_shell he]
  unfold error4 error
  rw [dsH, brH, mul_sub, sub_eq_add_neg]

end

/-! ## Peeling reduction -/

section
variable [Zoom] {w m : ℝ} {s : K} {z : Pt K}

theorem strip_thick {x} (hx : x ∈ strip) (hw : 0 ≤ w) : disc w x ⊆ strip := by
  rw [disc_prod]
  exact fun _ hy => ⟨OpticK.Clock.disc_subset hx.1 hw hy.1,disc_subset_band hx.2 hw hy.2⟩

theorem strips_thick {x} (hx : x ∈ strips) (hw : 0 ≤ w) : disc w x ⊆ strips := by
  rw [disc_prod]
  exact fun _ hy => strip_thick hx hw hy.2

theorem conic_limitTo (E : Fn K) (J : FullFn K) : Conic (limitTo E J) := by
  have e : limitTo E J = rehang 1 (J ∘ shell E) := by
    funext y
    rw [rehang,pow_one,limitTo]
    rfl
  rw [e]
  rw [← degree_one]
  exact degree_rehang 1 _

section
variable {N : Family K} {H J : K → FullFn K}

theorem Peels.constant (h : Peels w m N H J) :
    PeelsGroup w m (fun _ => N) (fun _ => H) (fun _ => J) where
  at_v _ := h
  hol_N x hx := (h.hol_N x.2 hx).comp Hol.id.snd (fun _ hy => by rw [disc_prod] at hy; exact hy.2)
  lifts_N := h.lifts_N.comp LiftsOn.id.snd (fun _ hy => hy)
  hol_H x hx := (h.hol_H x.2 hx).comp Hol.id.snd (fun _ hy => by rw [disc_prod] at hy; exact hy.2)
  lifts_H := h.lifts_H.comp LiftsOn.id.snd (fun _ hy => hy)
  hol_J x hx := (h.hol_J x.2 hx).comp Hol.id.snd (fun _ hy => by rw [disc_prod] at hy; exact hy.2)
  lifts_J := h.lifts_J.comp LiftsOn.id.snd (fun _ hy => hy)

theorem Peels.holAt_J (h : Peels w m N H J) (hs : Price 0 s) {u : Full K} (hu : u ∈ fullBand) :
    HolAt (J s) u :=
  ⟨w,(h.hol_J (s,u) ⟨hs,hu⟩).comp ((Hol.const s).pair .id) (fun _ hy => by
    rw [disc_prod]; exact ⟨mem_disc_self,hy⟩)⟩
end

variable [ArcTheory] [GenericTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]

theorem Peels.on_band {N : Family K} {H J : K → FullFn K} (h : Peels w m N H J)
    (hs : Price 0 s) (hz : z ∈ band) :
    generator N H J s z = J s (Plate.shell (energy N H s) z) := by
  have hS := h.shell s hs
  let f := Plate.shell (energy N H s)
  have hm {x} (hx : x ∈ band) : f x ∈ fullBand := hS.full_top hx
  have hf {x} (hx : x ∈ band) : HolAt f x := holAt_shell (hS.holAt_top hx)
  have lf : LiftsOn f band := (LiftsOn.id.pair hS.lifts_top.neg).linear hangLin
  refine band_extension (E:=fun x => J s (f x))
    (h.lifts_J.comp ((LiftsOn.const s).pair lf) (fun _ hx => ⟨hs,hm hx⟩))
    (fun _ hx => (h.holAt_J hs (hm hx)).comp (hf hx)) ?_ hz
  intro x hx
  have fe : difZ f x (0,x.2) = OpticK.euler (f x) := by
    refine (hasDifZ_shell (hS.holAt_top hx) _).difZ.trans ?_
    rw [hS.euler_top (h.euler_H s hs) hx]
    rfl
  rw [(h.holAt_J hs (hm hx)).difZ_comp (hf hx),fe,h.euler_J s hs _ (hm hx)]

namespace PeelsGroup

variable {N : K → Family K} {H J : K → K → FullFn K}
private abbrev Params := K × K × Pt K

theorem energies (h : PeelsGroup w m N H J) :
    Streams (10*w) 0 (fun v => energy (N v) (H v)) where
  conic v t ht := ((h.at_v v).shell t ht).conic_top ((h.at_v v).euler_H t ht)
  paid v t ht := ((h.at_v v).shell t ht).paid_top
  lifts :=
    lifts_top_family
      (N:=fun x : Params => N x.1 x.2.1) (H:=fun x : Params => H x.1 x.2.1)
      (fun x hx => (h.at_v x.1).shell x.2.1 hx.1) (fun _ hx => hx.2)
      LiftsOn.id.snd.snd h.lifts_N
      (h.lifts_H.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair LiftsOn.id.snd))
        (fun _ hy => ⟨hy.1.1,hy.2⟩))
  hol x hx := by
    have hk := (h.at_v x.1).shell x.2.1 hx.1
    refine hol_top_family (z:=fun x : Params => x.2.2)
      (N:=fun x : Params => N x.1 x.2.1) (H:=fun x : Params => H x.1 x.2.1)
      (fun y hy => (h.at_v y.1).shell _ (strips_thick hx hk.pos.le hy).1)
      hx.2 (fun _ hy => by rw [disc_prod,disc_prod] at hy; exact hy.2.2)
      Hol.id.snd.snd (h.hol_N x hx) ?_
    refine (h.hol_H (x.1,x.2.1,_) ⟨hx.1,hk.nominal hx.2⟩).comp
      (Hol.id.fst.fst.pair (Hol.id.fst.snd.fst.pair Hol.id.snd)) ?_
    intro y hy
    rw [disc_prod,disc_prod,disc_prod] at hy
    rw [disc_prod,disc_prod]
    exact ⟨hy.1.1,hy.1.2.1,hy.2⟩

theorem streams (h : PeelsGroup w m N H J) :
    Streams (100*w) 0 (fun v => energy (N v) (H v)) ∧
    Streams (100*w) m (fun v => generator (N v) (H v) (J v)) := by
  let E v := energy (N v) (H v)
  let P (x : Params) := (x.1,x.2.1,shell (E x.1 x.2.1) x.2.2)
  have hw := ((h.at_v 0).shell 0 Price.zero).pos
  have hw10 : 0 ≤ 10*w := by positivity
  have hw100 : 10*w ≤ 100*w := by linarith only [hw]
  have hE : Streams (10*w) 0 E := h.energies
  have hm : MapsTo P strips strips4 :=
    fun x hx => ⟨hx.1, ((h.at_v x.1).shell _ hx.1).full_top hx.2⟩
  have he : EqOn (unpack J ∘ P) (unpack (fun v => generator (N v) (H v) (J v))) strips :=
    fun x hx => ((h.at_v x.1).on_band hx.1 hx.2).symm
  refine ⟨hE.mono hw100 le_rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ => conic_limitTo _ _
  · intro x hx
    have hehol := hE.hol x hx
    have hep y (hy : y ∈ disc (10*w) x) : Price 0 (unpack E y) :=
      let hs := strips_thick hx hw10 hy
      hE.paid _ _ hs.1 _ hs.2
    have ph : Hol P (disc (10*w) x) :=
      Hol.id.fst.pair (Hol.id.snd.fst.pair ((Hol.id.snd.snd.pair hehol.neg).linear hangLin))
    refine ((h.hol_J _ (hm hx)).comp (ph.mono (disc_anti hw100)) ?_).congr
      (fun _ hy => he (strips_thick hx hw10 (disc_anti hw100 hy)))
    intro y hy
    have hd := hehol.neg.high_sub_disc (fun y hy => (hep y hy).neg)
      (disc_anti hw100 hy) mem_disc_self (mem_disc.mp hy)
    have hy' : y ∈ disc w x := disc_anti (by linarith only [hw]) hy
    rw [disc_prod,disc_prod] at hy' ⊢
    exact ⟨hy'.1,hy'.2.1,hang_mem_disc hy'.2.2 (hd.mono (by linarith only [hw]))⟩
  · have pl : LiftsOn P strips :=
      LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
        ((LiftsOn.id.snd.snd.pair hE.lifts.neg).linear hangLin))
    exact (h.lifts_J.comp pl hm).congr he
  · intro v s hs z hz
    rw [(h.at_v v).on_band hs hz]
    exact (h.at_v v).price s hs _ (((h.at_v v).shell _ hs).full_top hz)

end PeelsGroup

theorem Peels.reduction {N : Family K} {H J : K → FullFn K}
    (h : Peels w m N H J) : Reduced w m N H J := by
  have hs := h.constant.streams
  have he : Stream (100*w) 0 (energy N H) := hs.1.at_v 0
  refine ⟨he, hs.2.at_v 0,h.on_band,?_⟩
  intro s z d ht hz
  have hk := h.shell s ht
  have hm := hk.full_top hz
  have hb : NearZ (s,z) strip := ⟨0,strip_thick ⟨ht,hz⟩ le_rfl⟩
  rw [error_shell
      ⟨_,he.hol (s,z) ⟨ht,hz⟩⟩
      ⟨_,h.hol_H _ ⟨ht,hm⟩⟩
      (Filter.mem_of_superset hb fun _ hx => (h.shell _ hx.1).zero_top hx.2)
      (h.holAt_J ht hm)
      (Filter.mem_of_superset (wideZ_band.near hz)
        (fun _ hy => h.on_band ht hy))]
  exact (cancel_price_left (hk.slope_top hz)).symm

end

theorem providePeel [ArcTheory] [GenericTheory] [IntegrationTheory]
    [TransferTheory] [FilterTheory] : PeelTheory :=
  ⟨Peels.reduction, PeelsGroup.streams⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Plate.providePeel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
