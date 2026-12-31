module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Quilt.REndDistance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cellar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon.Whirls
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoAfter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoKeel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Moored
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylBright
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Shipping the chamber through diagonalisation

We transfer quite a bit of data (including the witness for the lower
attachment and the two precisely comparable stationary ends), but
there's no need to express the sewing procedure itself within the
transfer gate.

The final assembly uses both pre-completion data and properties
established after diagonalisation such as the comparison with the Fill.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Quilt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
open scoped DiagGate

open Ultra Align Ell Seed Canvas
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ax Seed.Chamber Ell.Chart
open G (Outer)

variable [Request] [Design]

section
variable [Moment]

def Tagged (A : ℝ) (f : Piece) (x : V 4) : Prop :=
  ContDiffAt ℝ (S 210) f x ∧ jnorm (S 210) f x ≤ A

def tolerance : ℝ := (S 210 : ℝ)⁻¹

def span : ℝ := d ^ (-(S 440 : ℝ))

structure Lamps (B J : Lantern) : Prop where
  lit : B.Good
  kerr : J.Good
  ref : Lantern.Reference holeSpin J
  mass : |B.mass - J.mass| ≤ fee₂
  native (o p) : Lantern.here p →
    Tagged fee₂ (B.ef o - J.ef o) p ∧ Tagged fee₁ (J.ef o - schw) p
  compact (o z) : Lantern.there z →
    Tagged fee₂ (B.compact o - J.compact o) z ∧ Tagged fee₁ (J.compact o - schwEnd) z

structure Parcel [Respond] (cask outer : Piece) (μ : ℝ)
    (shed : Piece) (f : HarborClock) (B J : Lantern) : Prop where
  cellar : Cellar.OK cask shed
  clock : f.Good
  mass : f.mass = μ
  barrel : T.Barrel.Loaded cask
  whirl : ∃ s, Sky.Photon.World tolerance s cask
  overlap (p) : srad p ∈ Set.Icc 4.32 4.35 →
    Coord.pullback f.screw shed p = corePhysical outer p
  lamps : Lamps B J
  exact_mass : f.mass = B.mass
  shedVac (p) : srad p ∈ Set.Ioo 3.2 4.35 → Vacuum (-3 * m ^ 2) shed p
  shedJet (p) : srad p ∈ Set.Ioo 3.2 4.34 → Tagged fee₂ (shed - Kerr.bl holeSpin) p
  outerVac (p) : 4.32 < srad p → m * srad p < 0.3 →
    Vacuum (-3 * m ^ 2) (corePhysical outer) p
  far (p) : srad p ∈ Set.Ioo 4.32 span →
    Tagged dew (corePhysical outer - B.g) p

end

variable [Respond]

class Roll [Scene] [Cask] [Outer] : Prop where
  packed : Ev (∃ shed f B J, Parcel Cask.g Outer.g Outer.mass shed f B J)

@[diag_gate]
lemma gate [Blocks] [∀ [Track], Cask] [∀ [Track], Outer] [∀ [Track], Roll] :
    DiagGate (fun [Diag] => @Roll _ _ _ _ Cask.diag Outer.diag) :=
  ⟨_, fun [_] => Roll.packed, fun h => @Roll.mk _ _ _ _ Cask.diag Outer.diag h⟩

variable [Scene] [Sparse]
section
omit [Respond]

lemma tagged {A : Hy ℝ} {f : Hy Piece} {p : Hy (V 4)}
    (h : Ev (Tagged A f p)) {b : Budget} :
    AllJetAt b A f p :=
  let j : JetAt b (S 210) A f p :=
    ⟨h.mono (·.1), .of_le (.of_forall (jnorm_nonneg ..)) (h.mono (·.2))⟩
  fun k => j.of_le (Sparse.infinite (by decide) (by decide) k)

lemma tolerance_tiny : tolerance ≺ 1 := by unfold tolerance; price []

lemma lights {B J : Hy Lantern} (e : Ev (Lamps B J)) : Lights B J where
  good := e.mono (·.lit)
  ref_good := e.mono (·.kerr)
  ref := e.mono (·.ref)
  near := {
    mass := .of_abs_le (e.mono fun h => h.mass.trans (le_abs_self _))
    ef := fun o _ h => tagged ((e.and h).mono fun ⟨l, h⟩ => (l.native o _ h).1)
    compact := fun o _ h => tagged ((e.and h).mono fun ⟨l, h⟩ => (l.compact o _ h).1)
  }
  model := {
    ef := fun o _ h => tagged ((e.and h).mono fun ⟨l, h⟩ => (l.native o _ h).2)
    compact := fun o _ h => tagged ((e.and h).mono fun ⟨l, h⟩ => (l.compact o _ h).2)
  }

lemma spin_tiny : holeSpin ≺ 1 := spin_bound.trans_strict fee₁_tiny

end

variable {cask shed outer : Hy Piece}
variable {f : Hy HarborClock} {μ : Hy ℝ} {B J : Hy Lantern}

/-! ## Away from the ring: enough accuracy for Wick -/

lemma away [Kerr.BLTheory] (e : Ev (Cellar.OK cask shed))
    {p : Hy (V 4)} (hp : Ev (srad p ∈ Set.Ioo 2.69 3.26)) (hd : 1 ≲ gap p) :
    AllJetAt .base fee₂ (cask - Kerr.bl holeSpin) p := by
  have gd : Ev (tolerance ≤ gap p) := by
    price [hd, tolerance_tiny, show Ev (0 ≤ gap p) from .of_forall (by intro; unfold gap; positivity)]
  have wages : Ev (h ^ 2 * d ^ (-(S 350 : ℝ)) ≤ fee₂) := by unfold fee₂; price []
  have hs : Ev (|holeSpin| < 1) := by price [spin_tiny]
  apply tagged
  filter_upwards [gd, e, wages, hp, hs] with _ gd c w hp hs
  have hp := Set.Ioo_subset_Icc_self hp
  refine ⟨?_, (c.away p hp gd).trans w⟩
  have k := Kerr.metric_bl (p := p) hs
    (lt_of_le_of_lt (Kerr.rplus_le _) (lt_of_lt_of_le (by norm_num) hp.1))
  exact ((c.vacuum p hp).cd.sub (k.1.of_le le_top)).of_le (WithTop.coe_le_coe.mpr le_top)

lemma wicks [Kerr.BLTheory] [WickTheory] (e : Ev (Cellar.OK cask shed))
    (hf : Ev f.Good) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) 0.01, ∃ g w b : Hy Piece,
      Extensions δ holeSpin (-3 * m ^ 2) fee₂ f b g w ∧
      Ev (∀ p, srad p ∈ Set.Icc 2.69 2.75 → cask p = b p) := by
  obtain ⟨F, H, hF⟩ := (ev_exists.mp (e.mono (·.lower))).imp fun _ => ev_exists.mp
  have sky : ClearSky h holeSpin (-3 * m ^ 2) fee₂ F H := by
    refine ⟨.of_forall h_pos, tiny_h, .of_forall holeSpin_pos, spin_tiny,
      .of_forall fee₂_pos, fee₂_tiny, ?_, hF.mono (·.1), ?_⟩
    · unfold fee₂
      price []
    intro p hp
    have hp' : Ev (srad p ∈ Set.Ioo 2.69 3.26) :=
      hp.mono fun h => ⟨h.1, h.2.trans (by norm_num)⟩
    have hd : 1 ≲ gap p := (one_bound (by norm_num : (0 : ℝ) < 0.2)).trans
      (.of_le (.of_forall (by intro; norm_num)) (hp.mono fun h => by
        have : rad (sp p) < 2.78 := h.2
        exact le_trans (le_trans (by linarith only [this]) (neg_le_abs _))
          (le_add_of_nonneg_right (abs_nonneg _))))
    apply (away e hp' hd 3).congr
    filter_upwards [hp, hF] with _ hp e
    filter_upwards [continuous_srad.continuousAt.eventually
      (isOpen_Ioo.mem_nhds hp)] with q hq
    simp only [Pi.sub_apply, e.2 q (Set.Ioo_subset_Icc_self hq)]
  obtain ⟨δ, hd, g, w, r⟩ := WickTheory.extend sky (tight hf)
  exact ⟨δ, hd, g, w, _, r, hF.mono fun h p hp => h.2 p ⟨hp.1, hp.2.trans (by norm_num)⟩⟩

lemma ring (e : Ev (Parcel cask outer μ shed f B J)) :
    ∃ R : Hy ℝ, 1 ≲ R ∧ ∀ {p : Hy (V 4)}, srad p - 3 ≺ 1 →
      ‖cask p - Kerr.bl 0 p‖ ≺ 1 ∧ JetAt .base 1 R cask p := by
  obtain ⟨s, hs⟩ := ev_exists.mp (e.mono (·.whirl))
  obtain ⟨r, hr⟩ := ev_exists.mp (hs.mono (·.bounded))
  refine ⟨max r 1,
    .of_le (.of_forall zero_le_one) (.of_forall (le_max_right ..)), fun {p} hp => ?_⟩
  have hb : Ev (p ∈ Sky.Photon.Band) := tiny_ev hp (by norm_num)
  constructor
  · exact (Bound.of_le (.of_forall (norm_nonneg _)) ((hb.and hs).mono fun ⟨h, s⟩ =>
      s.close h)).trans_strict tolerance_tiny
  · exact ⟨(hb.and hs).mono fun ⟨h, s⟩ => (s.cd h).of_le (by decide),
      .of_le (.of_forall (jnorm_nonneg ..)) ((hb.and hr).mono fun ⟨h, r⟩ =>
        (r p h).trans (le_max_left ..))⟩

variable [Kerr.BLTheory] [WickTheory]

lemma voyage (e : Ev (Parcel cask outer μ shed f B J)) :
    ∃ δ, ∃ g w : Hy Piece, Voyage δ ⟨f, g, cask, shed, outer⟩ B J w := by
  have hf := e.mono (·.clock)
  have hc := e.mono (·.cellar)
  obtain ⟨δ, hd, g, w, b, r, hb⟩ := wicks hc hf
  let k : Hy Kit := ⟨f, g, cask, shed, outer⟩
  have a : Ev (k.Active (2 - 2 * δ)) := by
    have ha : Ev (f.a ≠ 0) := by
      price [(tight hf).ratio, fee₂_tiny]
    have hm : Ev (m * 4.4 < 0.3) := by price [tiny_m]
    filter_upwards [e, mass_rough hf, ha, hm, r.actual, hb] with _ e mass ha hm t hb
    refine ⟨⟨hm, ha, mass.2, ?_, e.cellar.upper, e.overlap⟩, fun p hp h =>
      t.vacuum p ⟨hp, h.le⟩, fun p hp => e.cellar.vacuum p (Set.Ioo_subset_Icc_self hp),
      e.shedVac, e.outerVac⟩
    intro p hp
    change g p = Coord.pullback f.cap cask p
    have hs : srad (f.cap p) ∈ Set.Icc 2.69 2.75 := by simpa only [HarborClock.srad_cap]
    rw [t.glue p ⟨le_trans (by norm_num) hp.1, hp.2⟩]
    simp only [Coord.pullback, hb _ hs]
  have L := lights (e.mono (·.lamps))
  refine ⟨δ, g, w, ⟨L, hd.1, r.model, r.spin⟩, ?_, a, hf, hd.2, fun {_} => r.error _,
    fun {_} => away hc, ?_, ring e⟩
  · refine ⟨a.mono (·.toJoined), mass_rough hf, e.mono (·.exact_mass), L.good, ?_⟩
    intro p hl hu
    exact tagged ((e.and (hl.and (below_high hu))).mono fun ⟨e, h⟩ => e.far p h)
  · intro p hp
    exact tagged ((e.and hp).mono fun ⟨e, h⟩ => e.shedJet p h)

/-! ## Producing the portraits -/

variable [Cask] [WGeo.Yard] [Wave.Puffer]

section
variable [Outer] [Wave.Trace] [Canvas.API] [Gauge.API] [EndAPI] [BlendAPI]
variable [CurvatureAPI] [Map.Delay.API] [Wave.TraceAPI] [LabLaunchAPI]
variable [T.Barrel.Rule] [Roll] [G.OuterAfterAPI]

lemma produce : Nonempty Panorama := by
  obtain ⟨shed, h⟩ := ev_exists.mp Roll.packed
  obtain ⟨f, h⟩ := ev_exists.mp h
  obtain ⟨B, h⟩ := ev_exists.mp h
  obtain ⟨J, h⟩ := ev_exists.mp h
  have s : Scenes := ⟨G.OuterAfterAPI.aligned,
    fun _ => G.OuterAfterAPI.twist_close, G.OuterAfterAPI.delay, h.mono (·.barrel)⟩
  obtain ⟨_, _, _, v⟩ := voyage h
  exact panorama_exists s ⟨v, h.mono (·.mass), .of_forall rfl, .of_forall rfl⟩

@[instance_reducible] def unpack : Panorama := Classical.choice produce

end

omit [Sparse] [Respond] [Kerr.BLTheory] [WickTheory]

variable [Panorama]

@[instance_reducible] def portraits : Portraits := Panorama.image

lemma portraitAPI : @PortraitAPI _ _ _ portraits := Panorama.backdrop

lemma bridgeAPI : @PortraitBridgeAPI _ _ _ portraits _ _ := Panorama.gauges

lemma chamberAPI : @PortraitChamberAPI _ _ _ portraits := Panorama.chamber

lemma caskAPI : @PortraitCaskAPI _ _ _ portraits _ := Panorama.cask

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Quilt.unpack
  SmoothBranching.ADS.Ext.Quilt.portraits
  SmoothBranching.ADS.Ext.Quilt.portraitAPI
  SmoothBranching.ADS.Ext.Quilt.bridgeAPI
  SmoothBranching.ADS.Ext.Quilt.chamberAPI
  SmoothBranching.ADS.Ext.Quilt.caskAPI

end

/-! ## Packing in a block -/

open Ultra Align Ell ZoomCalc AxK Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Request] [Design] [Block]

lemma thin_d : d ≺[thin] 1 := by
  simpa only [stepR_eq, Block.zoom_eps, Real.rpow_one, Real.rpow_zero] using
    stepR_thin_strict_iff.mpr (show (0 : ℝ) < 1 from zero_lt_one)

lemma tag {a b : Hy ℝ} {f : Hy Piece} {x : Hy (V 4)}
    (r : AllJetAt thin a f x) (s : a ≺[thin] b) (p : Ev (0 ≤ b)) :
    Ev (Tagged b f x) :=
  let u := r (ADS.s 210)
  u.cd.and (by price [s, p, u.bound])

lemma stepFee : d ^ (2 * T.hVal) ≺[thin] fee₂ := by
  unfold T.hVal fee₂
  price [thin_d]

lemma fee₁_pos [UIdx] : 0 < fee₁ :=
  mul_pos h_pos (Real.rpow_pos_of_pos d_pos _)

lemma tag_iter [TransferTheory] {f : KV 4 → KMat 4 4} {g : Hy Piece}
    {u : KV 4} {x : Hy (V 4)} {q : ℝ} {a : Hy ℝ}
    (m : DrawsAt f g u) (hx : Reads u x)
    (t : ∀ i ≤ s 210, ∀ v, Price 0 v → Price q (iterZ i f u v))
    (h : d ^ q ≺[thin] a) (p : Ev (0 ≤ a)) :
    Ev (Tagged a g x) := by
  obtain ⟨_, n, m, b⟩ := m
  have k (i : Fin (s 210 + 1)) : Ev (‖iteratedFDeriv ℝ i g x‖ ≤ a) := by
    have r := (m.price_iter_iff b n hx).mpr (t i (Nat.lt_succ_iff.mp i.isLt))
    simp only [stepR_eq, Block.zoom_eps] at r
    price [r, h, p]
  have j : Ev (∀ i : Fin (s 210 + 1), ‖iteratedFDeriv ℝ i g x‖ ≤ a) := eventually_all.mpr k
  filter_upwards [j, (b.jet n.mem hx (s 210)).cd] with _ j c
  exact ⟨c, jnorm_le_iff.mpr fun i hi => j ⟨i, Nat.lt_succ_iff.mpr hi⟩⟩

lemma lamps {B J : Hy Lantern}
    (b : Ev (B.Good ∧ J.Good ∧ Lantern.Reference holeSpin J))
    (l : Lantern.Near thin (h ^ 2) B J)
    (k : Lantern.NearModel thin holeSpin J) :
    Ev (Lamps B J) := by
  have fh : h ^ 2 ≺[thin] fee₂ := by unfold fee₂; price [thin_d]
  have fs : holeSpin ≺[thin] fee₁ := by
    unfold holeSpin photonWidth ridgeRatio fee₁
    price [thin_d]
  have p : Ev (0 ≤ fee₁) := .of_forall fee₁_pos.le
  have q : Ev (0 ≤ fee₂) := .of_forall fee₂_pos.le
  have m : Ev (|B.mass - J.mass| ≤ fee₂) := by price [l.mass, fh, q]
  have n : Ev (∀ o x, Lantern.here x →
      Tagged fee₂ (B.ef o - J.ef o) x ∧ Tagged fee₁ (J.ef o - schw) x) :=
    eventually_all.mpr fun o => ev_forall.mpr fun x => ev_imp.mpr fun h =>
      (tag (l.ef o x h) fh q).and (tag (k.ef o x h) fs p)
  have a : Ev (∀ o x, Lantern.there x →
      Tagged fee₂ (B.compact o - J.compact o) x ∧ Tagged fee₁ (J.compact o - schwEnd) x) :=
    eventually_all.mpr fun o => ev_forall.mpr fun x => ev_imp.mpr fun h =>
      (tag (l.compact o x h) fh q).and (tag (k.compact o x h) fs p)
  filter_upwards [b, m, n, a] with _ b m n a
  exact ⟨b.1, b.2.1, b.2.2, m, n, a⟩

/-! Periodicity trick for obtaining **all-time** conclusions from model bounds. -/

lemma extend_time [UIdx] {l r period a : ℝ} {f : Piece}
    (hp : 0 < period)
    (he : ∀ p, Ax.srad p ∈ Set.Ioo l r → f (Ax.shiftT period p) = f p)
    (ht : ∀ p, Ax.srad p ∈ Set.Ioo l r → p 0 ∈ Set.Ico 0 period → Tagged a f p)
    (p : V 4) (h : Ax.srad p ∈ Set.Ioo l r) : Tagged a f p := by
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico hp (p 0) 0
  rw [zero_add] at hn
  have eq : f =ᶠ[𝓝 p] f ∘ move (n • period) := by
    filter_upwards [Ax.continuous_srad.continuousAt.eventually
      (isOpen_Ioo.mem_nhds h)] with q hq
    have P : Function.Periodic (fun t => f (Ax.shiftT t q)) period := by
      intro t
      simpa only [add_comm t, Ax.shiftT_add] using
        he (Ax.shiftT t q) (by rwa [Ax.srad_shiftT])
    simpa only [zero_add, Ax.shiftT_zero, Function.comp_apply, ← shiftT_eq_move]
      using (P.zsmul n 0).symm
  have b := ht (move (n • period) p) (by rwa [srad_move]) hn
  refine ⟨?_, ?_⟩
  · exact (b.1.comp p ((smooth_move _).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top))).congr_of_eventuallyEq eq
  · rw [jnorm_congr eq]
    exact le_trans (jnorm_comp_add_right ..).le b.2

lemma moderate_point {p : Hy (V 4)} {a b : Hy ℝ}
    (ha : Moderate a) (hb : Moderate b) (ht : Ev (p 0 ∈ Set.Ico 0 a))
    (hr : Ev (Ax.srad p < b)) : ∃ u : KV 4, Reads u p := by
  refine Moderate.exists_norm_value ((ha.add hb).of_bound (.of_le
    (.of_forall (norm_nonneg _)) ?_))
  filter_upwards [ht, hr] with _ ht hr
  rw [← tx_sp p, norm_tx, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact max_le (ht.2.le.trans (le_add_of_nonneg_right ((rad_nonneg _).trans hr.le)))
    ((norm_le_rad _).trans (hr.le.trans (le_add_of_nonneg_left (ht.1.trans ht.2.le))))

lemma radius {u : KV 4} {p : Hy (V 4)} (h : Reads u p) :
    Reads (srad u) (Ax.srad p) :=
  Reads.sqrt (Reads.sum fun i _ => (h.apply i.succ).mul (h.apply i.succ))

open OfScientific in
lemma decimal {n : ℕ} {b : Bool} {e : ℕ} :
    Reads (ofScientific n b e : K) (fun [UIdx] => (ofScientific n b e : ℝ)) := by
  have h := Reads.real (ofScientific n b e : ℚ)
  rw [map_ratCast] at h
  simpa only [Rat.cast_ofScientific] using h

lemma small {a : K} (h : High 0 a) : |a| ≤ 0.001 := by
  have r := (Reads.rep a).high_iff.mp h
  simp only [stepR_eq, Real.rpow_zero] at r
  exact (Reads.rep a).abs.le decimal (by price [r])

lemma near_radius [AxK.Theory] {u v : KV 4} (g : High 0 (v - u)) :
    |srad v - srad u| ≤ 0.001 :=
  small (let ⟨_, g, h⟩ := g; ⟨_, g, price_srad_sub h⟩)

open Harbor G Screen

lemma gap_bound : Aurora.gap ≤ 0.001 := by
  refine (T.mon_reads _).le decimal ?_
  unfold Aurora.width T.sVal T.hVal
  price []

open Canvas

/-! ### Extracting the upper comparison -/

lemma outer_def [Outer] [UIdx] : Outer.core = corePhysical Outer.g := by
  funext p
  simp only [Outer.core, corePhysical, phys, factor, one_mul, dilate]
  rw [show rad (sp (m • p)) = _ from srad_smul m_pos p]

lemma span_mod : Moderate span :=
  (T.mon_reads (-(s 440 : ℝ))).moderate

lemma access [AxK.Theory] {p : Hy (V 4)} {u : KV 4} (hx : Reads u p)
    (h : Ev (Ax.srad p ∈ Set.Ioo 4.32 span)) :
    NearZ u Keel.reach ∧ NearZ u Iris.endDom := by
  have hl : 4.32 ≤ srad u := decimal.le (radius hx) (h.mono fun e => e.1.le)
  have hr : srad u + 1 ≤ mon (-(s 445 : ℝ)) := by
    apply ((radius hx).add Reads.one).le (T.mon_reads _)
    have hu : Ev (Ax.srad p < d ^ (-(s 440 : ℝ))) := h.mono (·.2)
    price [hu]
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · intro v hv
    obtain ⟨a, b⟩ := abs_le.mp (near_radius hv)
    exact ⟨by linarith only [gap_bound, hl, a], by linarith only [hr, b]⟩
  · intro v hv
    have a := (abs_le.mp (near_radius hv)).1
    show 4.2 ≤ srad v
    linarith only [hl, a]

section
variable [Outer] [Aurora] [Beacon] [Wave.Seat] [Keel] [OuterBeforeAPI]

lemma outer_pos : Ev (0 < Outer.period / m) := by
  filter_upwards [OuterBeforeAPI.closes, OuterBeforeAPI.short_range] with _ c s
  rw [c.2.2.2]
  exact div_pos (mul_pos (lt_of_lt_of_le (by norm_num) c.2.1)
    (lt_of_lt_of_le (by norm_num) s.1)) m_pos

lemma outer_moderate : Moderate (Outer.period / m) := by
  have r := ((OuterBeforeAPI.beats.mul OuterBeforeAPI.short).div
    (T.mon_reads (s 800)) (mon_pos _).ne')
  refine (r.congr ?_).moderate
  filter_upwards [OuterBeforeAPI.closes] with _ c
  rw [c.2.2.2]
  rfl

lemma outerVac [Canvas.API] :
    Ev (∀ p, 4.32 < Ax.srad p → m * Ax.srad p < 0.3 →
      Seed.Chamber.Vacuum (-3 * m ^ 2) (corePhysical Outer.g) p) := by
  have b : Ev (Outer.sill ≤ 4.32) := by
    have t := (T.mon_reads Aurora.width).ev_lt (b := 0.01) decimal
      (gap_bound.trans_lt (by norm_num))
    filter_upwards [t] with _ h
    unfold Outer.sill Outer.clearance
    linarith only [h]
  filter_upwards [b, OuterBeforeAPI.solution] with _ b g
  intro p hp hu
  have r : rad (sp (m • p)) = _ := srad_smul m_pos p
  exact Kit.vacuum_of_solution hu (g _ (by
    rw [r]
    exact mul_le_mul_of_nonneg_left (b.trans hp.le) m_pos.le)
    (by rw [r]; exact hu.le.trans (by linarith [Real.two_le_pi])))

lemma far [AxK.Theory] [TransferTheory] [Iris] [Iris.Mass] [Moored]
    {B : Hy Lantern} (model : ModelsOn Iris.star B.g Iris.endDom)
    (tame : TameZ B.g Iris.endDom) (good : Ev B.Good) :
    Ev (∀ p, Ax.srad p ∈ Set.Ioo 4.32 span →
      Tagged dew (corePhysical Outer.g - B.g) p) := by
  have m : ModelsOn Beacon.pilot.g B.g Iris.endDom := by
    intro u hu
    rw [Moored.far _ hu]
    exact model hu
  have q : Ev (∀ p, Ax.srad p ∈ Set.Ioo 4.32 span →
      p 0 ∈ Set.Ico 0 (Outer.period / ADS.m) →
      Tagged dew (corePhysical Outer.g - B.g) p) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun h => ev_imp.mpr fun ht => ?_
    simp only [← outer_def]
    obtain ⟨u, hx⟩ := moderate_point outer_moderate span_mod ht (h.mono (·.2))
    obtain ⟨r, j⟩ := access hx h
    exact tag_iter
      ((OuterBeforeAPI.core_models.drawsAt OuterBeforeAPI.core_tame r)
        |>.sub (m.drawsAt tame j)) hx (OuterBeforeAPI.near u r.mem)
      (by unfold dew; price [thin_d])
      (.of_forall (Real.rpow_pos_of_pos d_pos _).le)
  filter_upwards [good, q, outer_pos, OuterBeforeAPI.period] with _ g q pos period
  refine extend_time pos ?_ q
  intro p hp
  have ht := (g.toric p (le_trans (by norm_num) hp.1.le)).time
  rw [Pi.sub_apply, Pi.sub_apply, ht, shiftT_eq_move]
  have h : shift Outer.period Outer.g = Outer.g := funext period
  have z := core_shift Outer.g Outer.period
  rw [h] at z
  exact congrArg (· - B.g p) (congrFun z.symm p)

end

/-! ### Estimates on the upper overlap of the chamber -/

lemma kerr_draws [KerrK.Theory] [AxK.Theory] {u : KV 4} (h : 3.2 ≤ srad u) :
    DrawsAt Harbor.kerr (Kerr.bl holeSpin) u := by
  have r : Reads spinRef holeSpin := by
    unfold spinRef holeSpin
    refine (((Reads.natCast 3).sqrt).mul T.sZ_reads).div (Reads.natCast 2) ?_
    norm_num
  have s : |spinRef| ≤ 0.1 := r.abs.le decimal (by
    unfold holeSpin photonWidth ridgeRatio
    price [])
  have n : NearZ (spinRef, u) KerrK.outer := by
    refine ⟨0, ?_⟩
    rintro ⟨a, v⟩ (g : High 0 _)
    have t : |a - spinRef| ≤ 0.001 := small g.fst
    have hr := (abs_le.mp (near_radius (u := u) (v := v) g.snd)).1
    show |a| < 1 ∧ KerrK.rplus a < srad v
    exact ⟨abs_lt.mpr ⟨by linarith only [(abs_le.mp t).1, (abs_le.mp s).1],
      by linarith only [(abs_le.mp t).2, (abs_le.mp s).2]⟩,
      lt_of_le_of_lt (KerrK.rplus_le _) (by linarith only [hr, h])⟩
  exact (KerrK.model_bl.drawsAt KerrK.tame_bl n).comp
    (f := fun v => (spinRef, v)) (g := fun v => (holeSpin, v)) (a := u)
    ((DrawsAt.const r).pair .id)

lemma unit_dot {u : KV 4} (h : 0 < srad u) : sdir u ⬝ᵥ sdir u = 1 := by
  have r : srad u ^ 2 = ksp u ⬝ᵥ ksp u :=
    K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [sdir, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← r,
    ← mul_assoc, ← mul_inv, ← sq, inv_mul_cancel₀ (pow_ne_zero _ h.ne')]

section
variable [Bell] [AlmanacTables] [Morn] [Shed] [Shed.Start]

lemma height_lt {n : KV 3} (h : n ⬝ᵥ n = 1) :
    standard.height n < 0.1 := by
  have t : Reads standard.s photonWidth := by
    have r : standard.s = T.sZ := T.sZ_reads.of_eq
    rw [r]
    exact T.sZ_reads
  have u : 0 ≤ standard.s := Reads.zero.le t (.of_forall photonWidth_pos.le)
  have a : standard.s ≤ 0.1 := t.le decimal (by
    unfold photonWidth ridgeRatio
    price [])
  have b := (Shed.Start.safe.height_size n h).2
  have p : 0 ≤ standard.pow (s 270) := by
    rw [show standard.pow (s 270) = _ from (T.mon_reads _).of_eq]
    exact (mon_pos _).le
  apply b.trans_lt
  nlinarith only [mul_nonneg p u, a]

lemma bay_real : Ev (∀ x, Ax.srad x ∈ Set.Ioo 3.2 4.35 → x ∈ Shed.bay) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun h => ?_
  let z : Hy (V 3) := (Ax.srad x)⁻¹ • sp x
  have r : Ev (rad z = 1) := h.mono fun h => by
    have hp : 0 < rad (sp x) := lt_trans (by norm_num) h.1
    change rad ((rad (sp x))⁻¹ • sp x) = 1
    rw [rad_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  obtain ⟨n, e⟩ : ∃ n : KV 3, Reads n z :=
    Moderate.exists_norm_value ((Moderate.const 1).of_bound (.of_le
      (.of_forall (norm_nonneg _)) (r.mono fun r => (norm_le_rad _).trans r.le)))
  have v : n ⬝ᵥ n = 1 := by
    have d : Reads (n ⬝ᵥ n) (z ⬝ᵥ z) := Reads.sum fun i _ => (e.apply i).mul (e.apply i)
    exact d.eq Reads.one (r.mono fun r => by rw [← rad_sq, r, one_pow])
  have nd : n ∈ heightDom := by
    show High 0 _
    rw [v, sub_self]
    exact .zero
  have b : Reads (standard.height n) (Morn.heightR z) :=
    Shed.Start.safe.height_model nd e
  have g : Ev (d ^ Harbor.width < 0.002) :=
    (T.mon_reads Harbor.width).ev_lt decimal (gap_bound.trans_lt (by norm_num))
  filter_upwards [h, g, b.ev_lt decimal (height_lt v)] with _ h g b
  refine ⟨lt_trans (by norm_num) h.1, ?_, h.2.le.trans (by norm_num)⟩
  linarith only [h.1, g, b]

lemma bayK [AxK.Theory] {u : KV 4} (h : srad u ∈ Set.Icc 3.2 4.34) :
    NearZ u standard.bay := by
  refine ⟨0, ?_⟩
  intro v hv
  obtain ⟨a, b⟩ := abs_le.mp (near_radius hv)
  have p : 0 < srad v := by linarith only [h.1, a]
  refine ⟨p, ?_, by linarith only [h.2, b]⟩
  have g : standard.gap ≤ 0.001 := by
    rw [show standard.gap = _ from (T.mon_reads Harbor.width).of_eq]
    exact gap_bound
  linarith only [height_lt (unit_dot p), h.1, a, g]

lemma from_shed [KerrK.Theory] [AxK.Theory] [TransferTheory]
    {u : KV 4} {p : Hy (V 4)} (hx : Reads u p)
    (h : Ev (Ax.srad p ∈ Set.Ioo 3.2 4.34)) :
    Ev (Tagged fee₂ (Shed.g - Kerr.bl holeSpin) p) := by
  have r : srad u ∈ Set.Icc 3.2 4.34 :=
    ⟨decimal.le (radius hx) (h.mono fun h => h.1.le),
      (radius hx).le decimal (h.mono fun h => h.2.le)⟩
  exact tag_iter
    ((Shed.Start.safe.model.drawsAt Shed.Start.safe.tame (bayK r)).sub (kerr_draws r.1))
    hx (Shed.Start.far u ⟨r.1, r.2.trans (by norm_num)⟩)
    stepFee (.of_forall fee₂_pos.le)

lemma from_shed_all [KerrK.Theory] [AxK.Theory] [TransferTheory] [Kerr.BLTheory]
    [Outer] [Aurora] [Beacon] [Wave.Seat] [Keel] [OuterBeforeAPI] [Shed.Exit] :
    Ev (∀ p, Ax.srad p ∈ Set.Ioo 3.2 4.34 →
      Tagged fee₂ (Shed.g - Kerr.bl holeSpin) p) := by
  have r : Ev (|Shed.clock.a - 1| ≤ d ^ (S 510 : ℝ)) :=
    Shed.Start.raw.mono fun e => e.clock_good.ratio
  have rp : Ev (0 < Shed.clock.a) := by price [r]
  have rm : Moderate Shed.clock.a :=
    (Moderate.const 1).of_bound (by price [r])
  have e : Ev (period = Shed.clock.a * (Outer.period / m)) :=
    Shed.Exit.time.mono fun h => h.symm.trans (mul_div_assoc ..)
  have hp : Ev (0 < period) := by
    filter_upwards [e, rp, outer_pos] with _ e r h
    exact e.symm ▸ mul_pos r h
  have hm : Moderate period :=
    (rm.mul outer_moderate).of_bound
      (.of_abs_le (e.mono fun e => (congrArg abs e).le))
  have q : Ev (∀ p, Ax.srad p ∈ Set.Ioo 3.2 4.34 → p 0 ∈ Set.Ico 0 period →
      Tagged fee₂ (Shed.g - Kerr.bl holeSpin) p) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun h => ev_imp.mpr fun ht => ?_
    obtain ⟨_, hx⟩ := moderate_point hm (Moderate.const 4.34) ht (h.mono (·.2))
    exact from_shed hx h
  filter_upwards [q, hp, bay_real, Shed.Start.raw] with _ q hp bay s
  refine extend_time hp ?_ q
  intro p h
  rw [Pi.sub_apply, Pi.sub_apply, (Kerr.toric_bl _ p).time,
    s.periodic p (bay p ⟨h.1, h.2.trans (by norm_num)⟩)]

end

variable [KerrK.Theory] [AxK.Theory] [TransferTheory] [Kerr.BLTheory] [Canvas.API]
variable [Outer] [Aurora] [Beacon] [Wave.Seat] [Keel] [OuterBeforeAPI]
variable [Iris] [Iris.Mass] [Moored] [Bright]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Shed.Start] [Shed.Exit]
variable [Cask] [Respond] [Cellar] [T.Barrel.Seal] [Sky.Photon.WhirlsAPI]

lemma pack : Roll := by
  obtain ⟨B, J, g, m, t, l, k⟩ := Bright.lights
  have n := lamps (g.mono fun e => ⟨e.1, e.2.1, e.2.2.1⟩) l k
  have w := Sky.Photon.WhirlsAPI.whirls (s 210 : ℝ)⁻¹
    (inv_pos.mpr (Nat.cast_pos.mpr (s_pos (by decide))))
  constructor
  filter_upwards [n, far m t (g.mono (·.1)), outerVac, from_shed_all, bay_real,
    Shed.Start.raw, Cellar.ok, T.Barrel.Seal.loaded, w, Shed.Exit.mass,
    OuterBeforeAPI.mass, Moored.mass, g, Shed.Exit.overlap] with
    _ n a o x b r c t w i j k g y
  obtain ⟨_, _, w⟩ := w
  refine ⟨_, _, _, _, c, r.clock_good, i, t, ⟨_, w.world⟩, y, n,
    ((i.trans j).trans k).trans g.2.2.2.symm, ?_, x, o, a⟩
  intro p h
  exact ⟨(r.metric p (b p h)).1, r.lorentz p (b p h), r.ricci p (b p h)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Quilt.pack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Quilt
