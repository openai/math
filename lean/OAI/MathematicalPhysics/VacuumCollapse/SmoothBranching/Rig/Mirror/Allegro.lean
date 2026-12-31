module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Mirror.Workspace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Mirror.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMFlightEnvelope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.AccessTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith

/-!
# Assembly through strong placement

Xl, Ag: go from a host with tunable pin, through a repetition,
then a strong placement, to a station with a calibrated program and
room for a second placement. We have surgery as a separate input;
the whole construction is by contradiction using `StrongLaw` against
the continuation barriers from surgery.

* Supply the basis for strong placement. In particular, signal the
  two sides of a pin tuning test, also after repetition.
* Control **every** possible leaf (even without vacuum). The
  placement budget here can use as large a window and as small a
  pitch as necessary **after** choosing the repetition number. Use
  the flight comparison and the pin estimate, activate armor and
  pass the payload to the program challenge.
* `allegro`: get a jointly ranked success.

Includes common side arguments for both placements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Mirror

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Ultra.UPar

open Cal Cyl Set Filter Geometry Ultra
open scoped Matrix.Norms.Elementwise Topology FastInstances FastInstances.Elementwise

/-! ## Preliminaries -/

section

variable {m : Brief} {J : ℕ}

namespace High

variable (h : High m J)
include h

lemma mono {I} (hj : J ≤ I) : High m I :=
  ⟨h.order.trans hj, h.length.trans hj⟩

lemma many : 12 ≤ J := (by decide : 12 ≤ 1000000001).trans h.length

lemma covers : m.order ≤ J :=
  (Nat.le_add_right _ _).trans h.order

lemma base : m.φ.j ≤ J :=
  (Nat.le_add_right _ _).trans h.covers

lemma geometry [SiteCore] (hm : m.Valid) : m.φ.θ.G + 5 ≤ J :=
  le_trans (by upar at hm.farm.turf.tower) h.base

end High

lemma U_le_j (φ : Farm) : φ.zone.U ≤ φ.j := Nat.mul_le_mul_right _ (by decide)

lemma Leaf.zero {φ : Farm} {b r} {k : Kit} {s : Shell}
    (h : Leaf φ J b r k s) : s.g 0 = s.f 0 := h.isCd.at_zero.trans h.isCd_f.at_zero.symm

lemma Leaf.coated {b r} {k : Kit} {s : Shell} (h : Leaf m.φ J b r k s)
    (high : High m J) (hc : s.dirty ⊆ {z | height z < m.φ.rho}) : Coated m.φ s :=
  ⟨h.echo, h.echo_f, h.isCd.of_le (Nat.cast_le.mpr high.base),
   h.isCd_f.of_le (Nat.cast_le.mpr high.base), hc⟩

end

/-- Window and pitch filter. -/
def scales : Filter (ℝ × ℝ) := atTop ×ˢ 𝓝[>] 0

instance : scales.IsCountablyGenerated := by unfold scales; infer_instance

lemma scales_curry {P : ℝ → ℝ → Prop} (h : ∀ᶠ z in scales, P z.1 z.2) :
    ∀ᶠ W in atTop, ∀ᶠ b in 𝓝[>] (0 : ℝ), P W b :=
  h.curry

lemma loose_width : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ J : ℕ, 1000000001 ≤ J →
    Ioc 0 (b ^ J) ⊆ Ioc 0 (b ^ 1000000001) ∩ Ioc 0 b := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds zero_lt_one)] with b hb h1 J hj r hr
  change 0 < b at hb
  exact ⟨⟨hr.1, hr.2.trans (pow_le_pow_of_le_one hb.le h1 hj)⟩,
         ⟨hr.1, hr.2.trans (pow_le_of_le_one hb.le h1 (by omega))⟩⟩

section

variable {r b : Hy ℝ}

lemma zero_near (h : Near (𝓝[>] 0) b) : Near (𝓝 0) b :=
  h.tendsto.mono_right nhdsWithin_le_nhds

lemma small_near (h : Near (𝓝[>] 0) b) (hr : Ev (r ∈ Ioc 0 b)) :
    Near (𝓝[>] 0) r :=
  tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero' (hr.mono fun h => h.1.le) (hr.mono fun h => h.2) (zero_near h),
      hr.mono fun h => h.1⟩

/-- Excluding pin tangency on faces. -/
lemma exclude {φ : Farm} {e : Bichar.Phase} {s₀ : Shell} {s t : Hy Shell}
    {d : Pin.Device} {x δ : Hy ℝ} {c : ℝ}
    (hp : Flight.PinPrecision φ s₀ e s t δ)
    (hz : φ.zone.Proper)
    (hd : φ.pinned = true → d.Centered s₀.e s₀.P (Pin.cage φ.K) e)
    (hc : 0 < c)
    (hx : Ev (φ.pinned = true → |x| = 1 → c ≤ |d.read s.e s.P / δ|)) :
    Ev (|x| = 1 → ¬∃ e, Tangency φ.zone t.p t.g e) := by
  refine ev_imp.mpr fun he => ev_not.mpr fun ht => ?_
  cases hb : φ.pinned
  · obtain ⟨_, _, h⟩ := ht.exists
    exact clear_of_unpinned hz hb ⟨_, h.toUp⟩
  have habs := (hp hb ht d (hd hb)).tendsto.abs
  rw [abs_zero] at habs
  obtain ⟨i, hu, hi, hv⟩ := ((habs.eventually (gt_mem_nhds hc)).and (hx.and he)).exists
  exact hu.not_ge (hi hb hv)

end

/-! ## The signal in background families -/

structure Center (φ : Farm) (p : ℕ) (d : Pin.Device) (g : Fabric) (e : Bichar.Phase) :
    Prop where
  tangent : φ.pinned = true → Tangency φ.zone p g e
  device : φ.pinned = true → d.Centered (ge g) (shift p) (Pin.cage φ.K) e

lemma Center.unpinned {φ p d g e} (hb : φ.pinned = false) : Center φ p d g e := by
  constructor <;> simp [hb]

structure Sound (φ : Farm) (p : ℕ) (d : Pin.Device) (g : Fabric) : Prop where
  minus : (φ.pinned = true → d.read (ge g) (shift p) < 0) → Clear φ.zone p g
  plus : (φ.pinned = true → 0 < d.read (ge g) (shift p)) → PlusAccess φ.zone φ.anchor p g
  zero : (φ.pinned = true → d.read (ge g) (shift p) = 0) → ∃ e, Center φ p d g e

section

variable [SiteCore] [SiteBridge] [Pin.SignAPI] [AccessAPI]
  {φ : Farm} {r : ℝ} {s : Shell} {d : Pin.Device} {e : Bichar.Phase}

lemma Center.sound (h : Center φ s.p d s.g e) (hs : Heart φ r s)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {g : ι → Fabric}
    (ho : ∀ᶠ i in l, Output φ.zone s.p (g i))
    (ht : TendsCOn φ.zone.U l g s.g X) :
    ∀ᶠ i in l, Sound φ s.p d (g i) := by
  have hz := hs.header.farm.proper
  have hsg := hs.dwells.stage
  cases hb : φ.pinned
  · filter_upwards [hsg.local_walk hz φ.anchor hb ho ht] with i hi
    exact ⟨fun _ => clear_of_unpinned hz hb,
      fun _ => (PlusAccess.iff_walk hb).mpr (hi.mp (hs.access.walk hb)),
      fun _ => ⟨0, .unpinned hb⟩⟩
  have hf := (hsg.persists hz ho ht).mono fun _ h => h.floor
  filter_upwards [hsg.floor.signed hz (h.tangent hb) (h.device hb) hf
      (fun x hx => (ht x hx).of_le (by exact_mod_cast hz.two_le_U)),
    hsg.stays_centered hz (h.tangent hb) (h.device hb) ho ht,
    hsg.local_access hz φ.anchor (hs.ranked hb).active ho ht] with i hd hc ha
  constructor
  · rintro hneg ⟨e, he⟩
    exact hd.neg (hneg hb) ⟨e, he.toTrapped⟩
  · intro hpos
    have he : ∃ e, Split φ.zone s.p (g i) e := (split_iff_read_pos hd).mpr (hpos hb)
    exact (PlusAccess.iff_pins hb).mpr ⟨he, (ha (.inl he)).mp (hs.access.pins hb)⟩
  · exact fun h0 => ⟨_, fun b => hd.zero (h0 b), fun b => hc _ (hd.zero (h0 b))⟩

end

/-! ## Linear crossing after repetition -/

structure Crossing (φ : Farm) (p : ℕ) (d : Pin.Device) (g : ℝ → Fabric)
    (e : Bichar.Phase) : Prop where
  center : Center φ p d (g 0) e
  secant : ∃ u, Secant φ.zone.U g u
  pos : φ.pinned = true → 0 < deriv (fun t => d.read (ge (g t)) (shift p)) 0

namespace Crossing

variable {φ : Farm} {p : ℕ} {d : Pin.Device} {e : Bichar.Phase}
  {g : ℝ → Fabric} (h : Crossing φ p d g e)
include h

lemma neg (hb : φ.pinned = true) : e.2 ⬝ᵥ d.dir < 0 := by
  rw [← (h.center.device hb).state_eq]
  exact (h.center.device hb).sign

lemma rep [AccessAPI] (hz : φ.zone.Proper) (hs : Stage φ.zone p (g 0))
    (ho : ∀ᶠ t in 𝓝 0, Output φ.zone p (g t)) {n : ℕ} (hn : 0 < n) :
    ∃ d', Crossing φ (p * n) d' g e := by
  obtain ⟨hs', he⟩ := hs.repeat_stage hz h.center.tangent hn
  cases hb : φ.pinned
  · exact ⟨d, .unpinned hb, h.secant, by simp [hb]⟩
  obtain ⟨d', hd', -⟩ := hs'.axis_device hz (he hb)
  refine ⟨d', ⟨he, fun _ => hd'⟩, h.secant, fun _ => ?_⟩
  obtain ⟨u, hu⟩ := h.secant
  have hneg : e.2 ⬝ᵥ d'.dir < 0 := by
    rw [← hd'.state_eq]
    exact hd'.sign
  by_contra! hn'
  have hnon := mul_nonneg_of_nonpos_of_nonpos hneg.le hn'
  apply hnon.not_gt
  rw [hs.deriv_repeat hz (h.center.tangent hb) hn rfl
    (ho.mono fun _ ht => ⟨ht.echo, ht.high⟩) hu (h.center.device hb) hd']
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos (h.neg hb) (h.pos hb))

lemma slope :
    ∃ c, 0 < c ∧ ∀ᶠ t in 𝓝[≠] 0, φ.pinned = true → c ≤ d.read (ge (g t)) (shift p) / t := by
  cases hb : φ.pinned
  · exact ⟨1, zero_lt_one, by simp⟩
  simp only [true_implies]
  obtain ⟨c, hc, hlt⟩ := exists_between (h.pos hb)
  have ht := (differentiableAt_of_deriv_ne_zero (h.pos hb).ne').hasDerivAt.tendsto_slope_zero
  simp only [zero_add, (h.center.device hb).read_zero, sub_zero, smul_eq_mul,
    ← div_eq_inv_mul] at ht
  exact ⟨c, hc, ht.eventually (le_mem_nhds hlt)⟩

lemma test (hs : ∀ᶠ t in 𝓝 0, Sound φ p d (g t)) :
    ∃ c, 0 < c ∧ ∀ᶠ δ in 𝓝[>] 0, ∀ x,
      Pref φ p x (g (δ * x)) ∧
      (φ.pinned = true → |x| = 1 → c ≤ |d.read (ge (g (δ * x))) (shift p) / δ|) := by
  obtain ⟨c, hc, hl⟩ := h.slope
  refine ⟨c, hc, ?_⟩
  have hp : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_id'.mpr (nhdsGT_le_nhdsNE 0)
  have hm : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [neg_zero] using (hp.mono_right nhdsWithin_le_nhds).neg
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact (neg_neg_of_pos hδ).ne
  have hu := hl.and (hs.filter_mono nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, hp.eventually hu, hm.eventually hu] with
    δ (hδ : 0 < δ) ⟨hp, hp'⟩ ⟨hm, hm'⟩ x
  rw [div_neg] at hm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro rfl
    rw [mul_neg_one]
    exact hm'.minus fun b => by
      simpa using (div_lt_iff₀ hδ).mp (neg_pos.mp (hc.trans_le (hm b)))
  · rintro rfl
    rw [mul_one]
    exact hp'.plus fun b => (div_pos_iff_of_pos_right hδ).mp (hc.trans_le (hp b))
  · intro b hx
    rcases (abs_eq zero_le_one).mp hx with rfl|rfl
    · rw [mul_one]
      exact (hp b).trans (le_abs_self _)
    · rw [mul_neg_one]
      exact (hm b).trans (neg_le_abs _)

end Crossing

/-! ## Basis for the strong placement -/

lemma cut_lt {a b : ℝ} (ha : 0 < a := by norm_num) (hb : a < b := by norm_num) :
    cut a < cut b := cut_strictMonoOn ha (ha.trans hb) hb

namespace Forte

variable [SiteCore]

/-- A clean pin disk with clock and geometry. -/
structure Dais (f : Forte) (m : Brief) (δ : ℝ) : Prop where
  d : 0 < f.d
  high : High m f.I
  basis : f.basis.Good f.I m.θ.S
  header : ∀ x ∈ f.basis.K, Header m.φ 0.2019 (f.bg x)
  extra : Dance.Extra m.θ.S mid f.g f.Y
  heart : Heart m.φ 0.2019 (f.bg 0)
  crossing : ∃ d e, Crossing m.φ f.p d f.g e
  spread : Sector.Spread m.φ.rho m.φ.ok (f.bg 0).sheet (f.bg 0).fi δ
  radius : δ ∈ Ioo 0 m.φ.rho
  fit : f.w ∈ Ioo 0 (δ / 10)
  short : ∀ {r s}, Header m.φ r s → Short 0.1 (4 * f.w) (met s.f)

section

variable {φ : Farm} {s : Shell}

private lemma axial [HeaderFace] (hs : Header φ 0.2019 s) (t : ℝ) :
    IsRound (met s.g (ofI (tx t 0))) (tx 1 0) 0.0001 := by
  obtain ⟨E, h⟩ := hs.front.round _ (Inset.of (x := tx t 0) (w := φ.rho)
    (by simpa [height] using hs.farm.rho_pos.le))
  exact ⟨E, { h with
    spatial := fun v hv => (h.spatial v hv).trans (by norm_num)
    dual := fun v hv => (h.dual v hv).trans (by norm_num) }⟩

omit [SiteCore] in
private lemma inside_axis (t : ℝ) : tx t 0 ∈ inside :=
  inside_117 (by norm_num)

private lemma round [HeaderFace] (hs : Header φ 0.2019 s) (t : ℝ) :
    IsRound (s.i (tx t 0)) (tx 1 0) 0.0001 := by
  have hf : frame .i (tx t 0) = 1 := Matrix.ext_of_mulVec_single fun _ => by
    rw [inside_frame (inside_axis _), sp_tx, smul_zero, sub_zero, tx_sp, Matrix.one_mulVec]
  rw [Shell.i, gi, back, hf, pull_one]
  exact axial hs t

private lemma center [HeaderFace] (hs : Header φ 0.2019 s) (t : ℝ) (ht : t < 0) :
    met s.g (tx t 0) 0 0 < 0 := by
  have h := axial hs (-Real.log (-t))
  rw [inside_place (inside_axis _), tx_zero, sp_tx, smul_zero, qTime, neg_neg,
    Real.exp_log (neg_pos.mpr ht), neg_neg] at h
  exact h.vertical

private lemma clear [Flight.EnvelopeAPI] (hf : φ.Valid) {C} {g : Fabric}
    (h : Flight.Envelope φ 0.2019 g C) :
    Dance.Clear φ.θ.S mid C φ.rho g := by
  have hm : mid ∈ Icc (cut 0.182) (cut 0.2019) :=
    ⟨(cut_lt (b := 0.201)).le.trans (left_lt_add_div_two.mpr cut_lt).le,
     (add_div_two_lt_right.mpr cut_lt).le⟩
  have start {i x p} (hx : Dance.Start φ.rho i x p) : Flight.TubeStart φ i x p :=
    .central hf hx.1 hx.2.1 hx.2.2
  exact ⟨fun hx => h.cone hm le_rfl (start hx),
    fun hx hy => h.unique hm le_rfl (start hx) (start hy)⟩

private lemma spread [HeaderFace] [Sector.API] (hs : Header φ 0.2019 s) :
    ∃ δ ∈ Ioo 0 φ.rho, Sector.Spread φ.rho φ.ok s.sheet s.fi δ := by
  obtain ⟨δ, hp, h⟩ := hs.front.sectors.exists_spread hs.farm.sector.width
    hs.farm.sector hs.arena_f hs.front.wide_f
  obtain ⟨a, ha, hlt⟩ := exists_between (lt_min hp hs.farm.rho_pos)
  exact ⟨a, ⟨ha, (lt_min_iff.mp hlt).2⟩, h.mono (lt_min_iff.mp hlt).1.le⟩

private lemma width [Flight.EnvelopeAPI] (φ : Farm) {δ : ℝ} (hp : 0 < δ) :
    ∃ w ∈ Ioo 0 (δ / 10), ∀ {r s}, Header φ r s → Short 0.1 (4 * w) (met s.f) := by
  obtain ⟨a, ha, hs⟩ := Flight.uniform_short φ (ε := 0.1) (by norm_num)
  obtain ⟨w, hw, hlt⟩ := exists_between (show 0 < min (δ / 10) (a / 4) by positivity)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hlt
  have sub : cavity (4 * w) ⊆ cavity a := fun _ h =>
    ⟨h.1, h.2.trans (mul_lt_mul_of_pos_right (by linarith only [h₂]) (abs_pos.mpr h.1.ne))⟩
  exact ⟨w, ⟨hw, h₁⟩, fun ht x hx p q hg hy => hs ht x (sub hx) p q hg (sub hy)⟩

end

omit [SiteCore] in
private lemma strong_clean {φ : Farm} {p : ℕ} {g : ℝ → Fabric}
    (he : ∀ᶠ t in 𝓝 0, Echo p (g t) ∧ IsCd φ.j (g t))
    (ht : TendsCOn φ.j (𝓝 0) g (g 0) X) :
    StrongShell φ (𝓝 0) (fun t => ⟨p, g t, g t⟩) ⟨p, g 0, g 0⟩ :=
  ⟨.of_forall fun _ => rfl,
   he.mono fun _ h => ⟨h.1, h.1, h.2, h.2, by rw [Shell.dirty_empty rfl]; exact empty_subset _⟩,
   ht, ht⟩

lemma dais [HeaderWorld] [HeaderFace] [HeaderStrong] [ClockAPI]
    [Sector.API] [Flight.EnvelopeAPI] {m : Brief} {h I : ℕ}
    (host : Host m.φ h) (high : High m I) (top : I + 1 ≤ h) :
    ∃ (f : Forte), f.I = I ∧ ∃ δ, f.Dais m δ := by
  obtain ⟨s, D, e, u, hs, he, ht, hD, h0, hu, hv⟩ := host
  have ha := hs.header
  let g := fun t => (u t).val
  let t := fun x => Shell.mk s.p (g x) (g x)
  have ts : t 0 = s := Shell.ext rfl h0 (h0.trans he)
  have hh : I ≤ h := Nat.le_of_succ_le top
  have hj := high.base.trans hh
  have hg : StrongShell m.φ (𝓝 0) t (t 0) :=
    strong_clean (.of_forall fun x => ⟨(u x).echo, (u x).isCd.of_le (Nat.cast_le.mpr hj)⟩)
      (fun x hx => (Cyc.tends hu.continuousAt x hx).of_le (Nat.cast_le.mpr hj))
  have heart := show Heart m.φ 0.2019 (t 0) from ts.symm ▸ hs
  have ha' := heart.header
  obtain ⟨d, hd, sub⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (((ha'.strong hg).and hv).and (hu.eventually (by decide)))
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at sub
  let K := Icc (-d) d
  have k : 0 ∈ K := ⟨neg_nonpos.mpr hd.le, hd.le⟩
  have tracks : Tracks h K g :=
    fun _ hx => Cyc.tends (sub hx).2.continuousAt.continuousWithinAt
  have header (x) (hx : x ∈ K) := (sub hx).1.1
  obtain ⟨Y, hY, clock⟩ := ClockAPI.build isCompact_Icc
    ((by decide : 2 ≤ 12).trans high.many) ha.p_pos (tracks.of_le top)
    (fun _ hx => ⟨(header _ hx).echo, (header _ hx).base.good⟩)
    (fun _ hx => center (header _ hx))
  obtain ⟨δ, hδ, spread⟩ := spread ha'
  obtain ⟨w, hw, short⟩ := width m.φ hδ.1
  let f : Forte := ⟨s.p, d, g, Y, I, 1, 1, w⟩
  refine ⟨f, rfl, δ, hd, high, ?_, header, ?_, heart, ⟨D, e, ?_⟩, spread, hδ, hw, short⟩
  · have hall : f.hall.Good :=
      ⟨ha.p_pos, le_of_lt cut_lt, cut_lt, le_of_lt cut_lt⟩
    refine ⟨hall, isCompact_Icc, tracks.of_le hh, hY, fun _ hx => (sub hx).1.2.1,
      fun _ hx => (header _ hx).ma, fun _ hx => (clock _ hx).1, ?_⟩
    intro ε hε
    obtain ⟨ρ, hρ, h⟩ := Flight.uniform_short m.φ hε
    exact ⟨ρ, hρ, fun _ hx => h (header _ hx)⟩
  · obtain ⟨C, hc, env⟩ := ha'.strong_envelope hg
    refine ⟨?_, round (s := t 0) ha', (clock _ k).2, C, hc, m.φ.rho, ha.farm.rho_pos,
      env.mono fun _ h => clear ha.farm h⟩
    have hk : 6 ≤ h := (by decide : 6 ≤ 12).trans (high.many.trans hh)
    exact ⟨_, inferInstance, inferInstance, inferInstance, u, Cyc.val, hu, .rfl,
      fun _ hx => (Cyc.joint _ hx).of_le (by exact_mod_cast hk)⟩
  · change Crossing m.φ s.p D g e
    refine ⟨?_, ⟨_, Secant.of_cyc (hu.differentiableAt one_ne_zero).hasDerivAt
      ((U_le_j _).trans hj)⟩, ?_⟩
    · rw [show g 0 = s.g from h0]
      exact ⟨ht, hD⟩
    · intro hb
      have hh' : HasDerivAt (fun x => D.read (ge (g x)) (shift s.p)) 1 0 :=
        (hasDerivAt_id' 0).congr_of_eventuallyEq (hv.mono fun _ h => h.2 hb)
      rw [hh'.deriv]
      exact zero_lt_one

/-! ## Preparation at fixed repetition -/

variable (f : Forte) (m : Brief) (δ : ℝ) (n : ℕ)

def run (x : ℝ) : Shell := (f.bg x).rep n

/-- Armor uses the center after repetition. -/
def pad (b : ℝ) : Pad := ⟨⟨f.run n 0, δ, b⟩, f.w⟩

namespace Dais

variable {f m δ} (h : f.Dais m δ)
include h

lemma narrow : f.w < m.φ.rho :=
  h.fit.2.trans (by linarith only [h.radius.1, h.radius.2])

lemma small : f.w < 0.001 :=
  h.narrow.trans h.heart.header.farm.rho_lt

lemma pos : 0 < f.p := h.basis.hall.pos

lemma env : f.basis.K ∈ 𝓝 0 :=
  Icc_mem_nhds (neg_neg_of_pos h.d) h.d

lemma tends : TendsCOn m.φ.j (𝓝 0) f.g (f.g 0) X := by
  have ht := h.basis.g.of_le h.high.base 0 (mem_of_mem_nhds h.env)
  rw [nhdsWithin_eq_nhds.mpr h.env] at ht
  exact ht

lemma strong : StrongShell m.φ (𝓝 0) (f.run n) (f.run n 0) := by
  refine strong_clean (p := f.p * n) ?_ h.tends
  filter_upwards [h.env] with x hx
  have ht := h.header x hx
  have he : Echo f.p (f.g x) := ht.echo
  refine ⟨?_, ht.isCd⟩
  rw [Nat.mul_comm]
  exact he.mul n

lemma output [SiteBridge] :
    ∀ᶠ x in 𝓝 0,
      Output m.φ.zone f.p (f.g x) ∧ Output m.φ.zone (f.p * n) (f.g x) := by
  filter_upwards [h.env] with x hx
  have ho : Output m.φ.zone f.p (f.g x) :=
    (Dwells.of_reg (h.header x hx) (h.basis.reg x hx)).output
  exact ⟨ho, (Nat.mul_comm f.p n).symm ▸ ⟨ho.echo.mul n, ho.high, ho.vac⟩⟩

lemma base [HeaderWorld] : Header m.φ 0.2005 (f.bg 0) :=
  h.heart.header.mono (by norm_num) (by norm_num)

variable [SiteBridge] {n}

lemma seed (hn : 0 < n) : Heart m.φ 0.2005 (f.run n 0) :=
  (h.heart.rep hn).mono (by norm_num) (by norm_num)

lemma pad_good [Armor.API] (hn : 0 < n) :
    ∀ᶠ b in 𝓝[>] 0, (f.pad δ n b).Good m.φ := by
  filter_upwards [Armor.activate (h.seed hn).header h.radius,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < f.w / 10 by
      linarith only [h.fit.1]))] with b ha hb
  have hs : 10 * b < f.w := by linarith only [hb]
  exact ⟨h.heart.header.farm, ha, h.fit.2, hs, h.short⟩

end Dais

def step (b : ℝ) : ℝ := b ^ 950000

omit [SiteCore] in
lemma step_tends : Tendsto step (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using! ht.pow 950000
  · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    exact pow_pos hb _

lemma Dais.signal [SiteBridge] [AccessAPI] [Pin.SignAPI] {f : Forte} {m : Brief} {δ : ℝ} {n : ℕ}
    (h : f.Dais m δ) (hn : 0 < n) :
    ∃ d e, Center m.φ (f.p * n) d (f.g 0) e ∧
      ∃ c, 0 < c ∧ ∀ᶠ b in 𝓝[>] 0, ∀ x,
        Pref m.φ (f.p * n) x (f.g (step b * x)) ∧
        (m.φ.pinned = true → |x| = 1 →
          c ≤ |d.read (ge (f.g (step b * x))) (shift (f.p * n : ℕ)) / step b|) := by
  obtain ⟨_, e, hc⟩ := h.crossing
  obtain ⟨d, hd⟩ := hc.rep h.heart.header.farm.proper h.heart.dwells.stage
    ((h.output n).mono fun _ h => h.1) hn
  obtain ⟨c, hp, ht⟩ := hd.test (hd.center.sound (h.seed hn)
    ((h.output n).mono fun _ h => h.2)
    (fun x hx => (h.tends x hx).of_le (Nat.cast_le.mpr (U_le_j _))))
  exact ⟨d, e, hd.center, c, hp, step_tends.eventually ht⟩

/-! ## Every leaf -/

/-- Summary of a single background visit. This includes visits with
the ramp turned down. -/
structure Visit (b x : ℝ) (k : Kit) : Prop where
  bound : |x| ≤ 1
  period : k.period = f.p * n
  cap : k.cap = cut 0.201
  bg : k.g = f.g (step b * x)
  same : k.f = k.g
  tube : ∀ i, k.has i →
    (k.vertex i).x ∈ domI ∧ height (toI (k.vertex i).x) < f.w

/-- Uniform control for the leaf over this visit, using the larger
header (so we retain a margin for probes). -/
structure Hold (I : ℕ) (L W b r x : ℝ) (k : Kit) (s : Shell) (H : Optic.Phases) : Prop where
  header : Header m.φ 0.2005 s
  strict : |x| = 1 → ¬∃ e, Tangency m.φ.zone (f.p * n) s.g e
  guard : (f.pad δ n b).a.Guard m.φ s
  buried : Buried s (slotSet k) (pit b / 16)
  payload : f.Payload I L W b r k s H

structure StageReady (I : ℕ) (L W b : ℝ) : Prop where
  good : (f.pad δ n b).Good m.φ
  pref : ∀ x, Pref m.φ (f.p * n) x (f.g (step b * x))
  hold : ∀ r ∈ Ioc 0 b, ∀ x k, f.Visit n b x k →
    ∀ s H, StrongLeaf m.φ I W b r k s H → f.Hold m δ n I L W b r x k s H

variable {f m δ n} {I : ℕ} {L : ℝ}

omit [SiteCore] in
lemma Visit.slots {b x k} (h : f.Visit n b x k) : ∀ y ∈ slotSet k, height y < f.w := by
  rintro _ ⟨i, hi, rfl⟩
  exact (h.tube i hi).2

omit [SiteCore] in
lemma screen {s₀ s b} (h : Flight.Ballist s₀ s b) : Armor.Screen s₀.fi s.fi b :=
  ⟨fun _ hz => h.metric _ (hz.trans (by norm_num)), h.ray⟩

namespace Dais

variable [SiteBridge] [HeaderWorld] [Flight.PayloadAPI] [Flight.RecutAPI] [Armor.API]

private lemma hold_ev (h : f.Dais m δ) (hm : m.Valid) (high : High m I)
    (hn : 0 < n) (hL : 1 ≤ L)
    {W b r x : Hy ℝ} {k : Hy Kit} {t : Hy Shell} {H : Hy Optic.Phases}
    {d : Pin.Device} {e : Bichar.Phase} {c : ℝ}
    (he : Center m.φ (f.p * n) d (f.g 0) e) (hc : 0 < c)
    (hx : Ev (m.φ.pinned = true → |x| = 1 →
      c ≤ |d.read (ge (f.g (step b * x))) (shift (f.p * n : ℕ)) / step b|))
    (hW : Near atTop W) (hb : Near (𝓝[>] 0) b) (hr : Ev (r ∈ Ioc 0 b))
    (hv : Ev (f.Visit n b x k)) (ht : Ev (StrongLeaf m.φ I W b r k t H)) :
    Ev (f.Hold m δ n I L W b r x k t H) := by
  let s₀ := f.run n 0
  let s : Hy Shell := f.run n (step b * x)
  have hs₀ : Header m.φ 0.2005 s₀ := (h.seed hn).header
  have hs : Near (𝓝[>] 0) (step b) := step_tends.comp hb.tendsto
  have hs' : Ev (|step b * x| ≤ step b) := by
    filter_upwards [hv, hs.ev self_mem_nhdsWithin] with i hv (hp : 0 < step b)
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le hv.bound
  have hz : Near (𝓝 0) (step b * x) := by
    have ht' := (zero_near hs).tendsto.neg
    rw [neg_zero] at ht'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht' (zero_near hs)
      (hs'.mono fun h => (abs_le.mp h).1) (hs'.mono fun h => (abs_le.mp h).2)
  have hd : Flight.OnDisk s₀ s b :=
    ⟨f.g, h.extra.disk, rfl, hs'.mono fun h => ⟨_, h, rfl⟩⟩
  have hg : StrongShell m.φ uf (@s) s₀ := (h.strong n).reindex hz
  have good := hb.ev (h.pad_good hn)
  have htube : Ev (∀ i, k.has i → Inset 0.01 (k.vertex i).x) :=
    hv.mono fun v i hi => ⟨(v.tube i hi).1,
      (v.tube i hi).2.le.trans (h.small.le.trans (by norm_num))⟩
  have buried : Ev (Buried t (slotSet k) (pit b / 16)) := by
    filter_upwards [hb.ev strong_buried, htube, ht] with j bury htube ht
    exact bury _ _ (fun i hi => (htube i hi).mono (by norm_num)) ht.power.eq ht.zero
  have per : Ev (t.p = f.p * n) := by
    filter_upwards [ht, hv] with j ht hv
    exact ht.period.trans hv.period
  have clean : Ev (t.dirty ⊆ {z | height z < m.φ.rho}) := by
    filter_upwards [buried, good, hv] with j bur g v
    exact g.clean (g.buried_loose bur) v.slots
  have trial : Flight.Trial m.φ 0.2005 s₀ e s t b r W k :=
    ⟨hs₀, he.tangent, hg, per,
     (ht.and clean).mono (fun h => h.1.coated high h.2),
     ht.mono (fun h => h.ma),
     hv.mono (fun v => ⟨v.period, v.bg, v.same.trans v.bg⟩),
     htube.mono (fun h _ hi => h _ hi.1),
     ⟨cut 0.201, cut_lt, hv.mono (fun v => v.cap.ge)⟩,
     hb, small_near hb hr, hW⟩
  have hj : (1 : WithTop ℕ∞) ≤ m.φ.j := by
    have : 1 ≤ m.φ.j := by upar at hm.farm.turf.tower
    exact_mod_cast this
  obtain ⟨htends, hw⟩ := leaf_tends ((by decide : 1 ≤ 12).trans high.many)
    (zero_near hb) (zero_near trial.r_small)
    (ht.mono fun h => h.toLeaf) (g := s.g) (hv.mono fun v => v.bg)
    (hg.coated.mono fun _ h => h.isCd.of_le hj) (hs₀.isCd.of_le hj)
    (fun x hx => (hg.tends x hx).of_le hj)
  have trial' : Flight.PowerTrial m.φ 0.2005 s₀ e s t b r W k :=
    ⟨trial, rfl, .of_forall rfl, htends, hw,
     ht.mono fun h => ⟨I, high.geometry hm, _, _, h.power⟩⟩
  have payload := trial'.strong
  obtain ⟨_, limit⟩ := payload.limit
  have strict := exclude payload.pin hm.farm.proper he.device hc hx
  have ballist := payload.ballist hd
  have guard := Armor.start limit h.radius h.spread hb (ballist.mono fun h => screen h)
  have recut := Flight.Recut.pack hn h.base limit hL
  filter_upwards [limit.header, strict, per, guard, buried, ht, good, hb.ev accurate,
    hr, ballist, recut] with i header strict per guard buried ht good acc hr ballist recut
  have ha := acc _ _ _ _ _ ht.toLeaf ⟨hr.1.le, hr.2⟩
  rw [per] at strict
  exact ⟨header, strict, guard, buried, ht.power,
    ends_lower ht.phases ((by decide : 8 ≤ 12).trans high.many),
    good.dirty (good.buried_loose buried),
    ha.2, fun _ _ => ha.1 _, (Flight.ballist_rep _ _ n _).mp ballist, recut⟩

lemma ready [AccessAPI] [Pin.SignAPI] (h : f.Dais m δ)
    (hm : m.Valid) (high : High m I) (hn : 0 < n) (hL : 1 ≤ L) :
    ∀ᶠ W in atTop, ∀ᶠ b in 𝓝[>] 0, f.StageReady m δ n I L W b := by
  obtain ⟨d, e, he, c, hc, hd⟩ := h.signal hn
  refine scales_curry (eventually_iff_near.mpr fun z hz => ?_)
  let W : Hy ℝ := z.1
  let b : Hy ℝ := z.2
  have hW : Near atTop W := tendsto_fst.comp hz.tendsto
  have hb : Near (𝓝[>] 0) b := tendsto_snd.comp hz.tendsto
  have hold : Ev (∀ r ∈ Ioc 0 b, ∀ x k, f.Visit n b x k →
      ∀ s H, StrongLeaf m.φ I W b r k s H → f.Hold m δ n I L W b r x k s H) := by
    simp only [ev_forall, ev_imp]
    intro r hr x k hv s H ht
    exact h.hold_ev hm high hn hL he hc ((hb.ev hd).mono fun h => (h _).2)
      hW hb hr hv ht
  filter_upwards [hb.ev (h.pad_good hn), hb.ev hd, hold] with i good pref hold
  exact ⟨good, fun x => (pref x).1, hold⟩

end Dais

/-! ## Appeal to the challenge -/

def panel (f : Forte) (m : Brief) (n : ℕ) (b : ℝ) (a : KitFamily Param) : Panel Param :=
  ⟨Strong.cube, (· 0), f.p * n, 0.200, 0.2005, .base, f.won m b a⟩

variable {p : Profile} {W b r B : ℝ} {a : KitFamily Param}

omit [SiteCore] in
lemma Order.visit (h : f.Order m n p B b r a) {x} (hx : x ∈ Strong.cube) :
    f.Visit n b (x 0) (a.d x) :=
  let ha := h.cube.symm ▸ hx
  let hi := h.request.inside x ha
  ⟨hx 0, hi.period, hi.cap, h.bg x hx, (h.request.strong x ha).fake, h.tube x hx⟩

omit [SiteCore] in
lemma Visit.turning {x k} (h : f.Visit n b x k) (y) : f.Visit n b x (turn k y) :=
  ⟨h.bound, h.period, h.cap, h.bg, h.same, h.tube⟩

namespace StageReady

variable (h : f.StageReady m δ n I L W b)
include h

lemma reserve (hr : r ∈ Ioc 0 b) {x k s H q Y} (hv : f.Visit n b x k)
    (ht : StrongLeaf m.φ I W b r k s H)
    (hq : Board m b f.w (slotSet k) Y s q) :
    (f.pad δ n b).Ready m s (slotSet k) Y q := by
  have hs := h.hold _ hr _ _ hv _ _ ht
  refine Pad.prepare h.good hs.header hs.guard hs.buried ?_ hq
  rw [Shell.P, ht.period]
  exact slot_periodic fun i hi => (hv.tube i hi).1

lemma surgery_ready (hp : 0 < f.p * n)
    (ha : f.Order m n p B b r a) (hr : r ∈ Ioc 0 b) :
    (f.panel m n b a).Ready m a
      (fun x y s => ∃ H, StrongLeaf m.φ I W b r (turn (a.d x) y) s H) where
  compact := Strong.cube_compact
  subset := ha.cube.ge
  cont := (continuous_apply 0).continuousOn
  pos := hp
  period _ hx := (ha.visit hx).period
  rad := by norm_num [panel]
  plus := by norm_num [panel]
  kind _ hx := by
    rw [(ha.visit hx).cap]
    exact .inl ⟨⟨cut_pos _, cut_lt_one (by norm_num [panel])⟩, cut_pos _, cut_lt_one (by norm_num)⟩
  cap _ hx := by rw [(ha.visit hx).cap]; exact le_of_lt (cut_lt (a := 0.200))
  pref _ hx := by rw [(ha.visit hx).bg]; exact h.pref _
  header := by
    rintro x hx y - s ⟨H, ht⟩
    exact (h.hold _ hr _ _ ((ha.visit hx).turning y) _ _ ht).header
  strict := by
    rintro x hx he y - s ⟨H, ht⟩
    exact (h.hold _ hr _ _ ((ha.visit hx).turning y) _ _ ht).strict he
  assets := by
    rintro x hx s ⟨H, ht⟩ q ⟨hm, Y, hq⟩
    rw [turn_one] at ht
    exact (h.reserve hr (ha.visit hx) ht hq).assets hm

lemma trouble [HeaderWorld] [Damping.TransferAPI] [AccessAPI] [SiteBridge]
    {l J k} (high : High m J) (surg : Surgeon m l J) (hk : k ≤ l) (hi : J ≤ I)
    (hn : ¬Room m l I) (hp : 0 < f.p * n)
    (ha : f.Order m n p B b r a) (hr : r ∈ Ioc 0 b)
    (ready : Placement.HasStrong I 1000000 k m.θ.S (· + Probe.toll) W b r (ramp a)) :
    ∃ d, f.Trouble m n L W b r a d := by
  obtain ⟨H, hH, pass⟩ := Panel.strong high surg hr.1 hi hk (h.surgery_ready hp ha hr) ready
  rcases pass with ⟨x, hx, s, medal, ht, hc, -, Y, hq⟩|⟨d, hd, ht⟩
  · exact (hn ⟨s, medal, hc, _, _, _, h.reserve hr (ha.visit hx) ht hq⟩).elim
  have hj := (high.mono hi).many
  have hmap : MapsTo d.σ d.T a.K := hd.maps.mono_right ha.cube.ge
  refine ⟨d, hd, I, hj, H ∘ d.σ, fun t hy =>
    (h.hold _ hr _ _ (ha.visit (hd.maps hy)) _ _ (ht t hy)).payload,
    fun t hy i hi v hv u z => ?_⟩
  rw [ha.request.steady.slots _ (hmap hy)] at hi
  have hg := hH i hi u _ (hmap hy) v hv z
  have hc := (hd.cont t hy).tendsto_nhdsWithin hmap
  exact (hg.reindex (hc.prodMap tendsto_id)).of_le (by exact_mod_cast (show 8 ≤ I + 1 by omega))

end StageReady

lemma Dais.reset (h : f.Dais m δ) (ρ ε : ℝ) : Forte.Dais { f with ρ, ε } m δ :=
  ⟨h.d, h.high, h.basis, h.header, h.extra, h.heart, h.crossing,
    h.spread, h.radius, h.fit, h.short⟩

end Forte

theorem allegro [SiteCore] [HeaderWorld] [HeaderFace] [HeaderStrong] [ClockAPI]
    [Sector.API] [Flight.EnvelopeAPI] [SiteBridge] [AccessAPI] [Pin.SignAPI]
    [Armor.API] [Flight.PayloadAPI] [Flight.RecutAPI] [Damping.TransferAPI] [StrongLaw]
    {m : Brief} {h J I Is : ℕ}
    (hm : m.Valid) (high : High m J) (hi : J ≤ I)
    (strong : Supply m h I Is) (host : Host m.φ h) (surgeon : Surgeon m h J) :
    Room m h I := by
  by_contra hn
  have high' := high.mono hi
  obtain ⟨f₀, eq, δ, dais⟩ := Forte.dais host (high'.mono strong.le) strong.top
  subst Is
  obtain ⟨k, hk, supply⟩ := strong.placement
  obtain ⟨ρ, hρ, ε, hε, pay⟩ := supply.strong f₀.basis dais.basis
  let f := { f₀ with ρ, ε }
  have hd : f.Dais m δ := dais.reset ρ ε
  refine StrongLaw.exclude m f hm ⟨hd.basis, hd.high.covers, hd.header, hd.extra, hd.d,
    hρ, hε, ⟨hd.fit.1, hd.narrow⟩, ?_⟩
  intro n hp p profile B hB L hL
  obtain ⟨W, hw, ready⟩ := ((eventually_ge_atTop L).and
    (hd.ready hm high' hp (hB.trans hL))).exists
  have paid := pay n hp p profile B hB W ((hB.trans hL).trans hw)
  have small : ∀ᶠ b in 𝓝[>] (0 : ℝ), |b| ^ 950000 ≤ f.d := by
    filter_upwards [self_mem_nhdsWithin,
      (Forte.step_tends.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds hd.d)]
      with b (hb : 0 < b) hz
    rw [abs_of_pos hb]
    exact hz
  refine ⟨W, hw, (paid.and_eventually (small.and (loose_width.and ready))).mono ?_⟩
  rintro b ⟨⟨r, hr, place⟩, small, loose, ready⟩
  obtain ⟨hu, hv⟩ := loose I high'.length hr
  exact ⟨small, r, hu, fun a ha =>
    ready.trouble high surgeon hk hi hn (Nat.mul_pos hd.pos hp) ha hv
      (place (ramp a) (strong_ramp ha.request))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Mirror
