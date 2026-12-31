module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Angles.GraftAtlas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferNorm

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Width and rendering the mounted field

When passing from era to era, we need raw recipes for storage
which can be used at any future zoom. In particular we view
the annular stamps in Cartesian coordinates. Here we justify
the viewer for this change of coordinates.

The viewer is `mountReal`. We have to handle repeated covering of
the same Cartesian point. Use an approximate minimizer for the two
angular coordinates. Every point obtained at the zoom comes from
a pair well within the search box, so the minimum defect reads zero.
The chosen pair thus gives some preimage; the ambiguity doesn't
matter because we mount only fields that respect the deck relation.
One last ingredient is a stencil for the Jacobian, used in converting
the momentum. We need the viewer only for patches supported through
`Near`, so stay well within the spatial annulus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Angles

set_option autoImplicit false

@[expose] public section
noncomputable section
open Set Filter
open scoped Matrix

section
open ZoomCalc Ultra T.Glide

variable [Zoom] {b : Spine K} {w : ℝ}

lemma reduce_angle (x : K) : ∃ y, T.Glide.Turn y ∧ |x+y| < 4 := by
  obtain ⟨z, hz, hl, hu⟩ := IntK.exists_floor ((x+K.pi)/(2*K.pi))
  have hp := mul_pos (show (0:K) < 2 by norm_num) K.pi_pos
  refine ⟨-z * (2*K.pi), ?_, ?_⟩
  · rw [T.Glide.Turn, mul_div_cancel_right₀ _ hp.ne']
    exact hz.neg
  have hp4 : K.pi < 4 := by simpa only [map_ofNat, K.pi] using K.real_strictMono Real.pi_lt_four
  rw [le_div_iff₀ hp] at hl
  rw [div_lt_iff₀ hp] at hu
  rw [abs_lt]
  constructor <;> linarith only [hp4, hl, hu]

private def pose {R : Type} (t p : R) (y : R × R) : Fin 4 → R := ![t, y.1, p, y.2]

private lemma plane (h : b.Regular w) {x} (hx : x ∈ b.tube) :
    ∃ y : K × K, |y.1| < 4 ∧ |y.2| < 4 ∧ b.chart (pose (x 0) (b.pitch x) y) = x := by
  obtain ⟨q, hq, rfl⟩ := h.onto hx
  obtain ⟨t, ht, ht'⟩ := reduce_angle (q 1)
  obtain ⟨s, hs, hs'⟩ := reduce_angle (q 3)
  refine ⟨(q 1+t, q 3+s), ht', hs', ?_⟩
  rw [h.time hq, h.pitch_chart hq,
    show pose _ _ _ = q + ![0, t, 0, s] by ext i; fin_cases i <;> simp [pose]]
  exact h.deck_chart hq ⟨rfl, ht, rfl, hs⟩

omit [Zoom] in
private lemma seek_spec (s : ℝ) (f : ℝ × ℝ → ℝ) (h : ∀ y, 0 ≤ f y) :
    ‖seek s f‖ ≤ 4 ∧ ∀ y, ‖y‖ ≤ 4 → f (seek s f) ≤ f y + Real.exp (-(s⁻¹ ^ 2)) := by
  let S := f '' {y | ‖y‖ ≤ 4}
  have hS : BddBelow S := ⟨0, by rintro _ ⟨_, _, rfl⟩; apply h⟩
  have hne : S.Nonempty := ⟨f 0, 0, by norm_num, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, lt⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right _ (Real.exp_pos (-(s⁻¹ ^ 2))))
  simp only [seek]
  split_ifs with hg
  · exact hg.choose_spec
  · exact (hg ⟨y, hy, fun x hx => le_trans lt.le
      (add_le_add_left (csInf_le hS ⟨x, hx, rfl⟩) _)⟩).elim

private lemma flat_penalty {s : Hy ℝ} {σ : K} {d} (hs : Reads σ s) (he : ExactPrice d σ)
    (hd : 0 < d) : Flat (Real.exp (-(s⁻¹ ^ 2))) := by
  have h2 : High 0 (σ ^ 2) := by
    simpa only [sq, add_zero] using (he.price.high hd).mul (he.price.high hd)
  have h := (hs.pow 2).flatGlue
  rw [K.flatGlue_small h2] at h
  apply reads_zero_iff.mp
  exact h.congr (((hs.pow 2).ev_pos (sq_pos_of_ne_zero he.ne_zero)).mono fun hpos =>
    by rw [expNegInvGlue, ite_eq_right hpos.not_ge, inv_pow])

structure Film (b : Spine K) (m : Hy (Spine ℝ)) : Prop where
  pitch : ModelsOn b.pitch m.pitch univ
  chart : ModelsOn b.chart m.chart b.band
  wide : Reads b.wide m.wide
  p₀ : Reads b.p₀ m.p₀

theorem exists_film (h : b.Regular w) : ∃ m, Film b m := by
  obtain ⟨p, hp⟩ := h.pitch_lifts
  obtain ⟨c, hc⟩ := h.chart_reg.lifts
  exact ⟨{ (default : Spine ℝ) with
    pitch := p, chart := c, wide := rep b.wide, p₀ := rep b.p₀ }, hp, hc, .rep _, .rep _⟩

private def choosePoint (m : Spine ℝ) (s : ℝ) (x : Fin 4 → ℝ) :=
  let pos := pose (x 0) (m.pitch x)
  pos (seek s fun y => ‖m.chart (pos y)-x‖)

variable {m : Hy (Spine ℝ)} {s : Hy ℝ} {σ : K} {d : ℝ}
  (h : b.Regular w) (hf : Film b m) (hs : Reads σ s) (he : ExactPrice d σ) (hd : 0 < d)
include h hf hs he hd

private lemma point {x} (hx : x ∈ b.tube) {X : Hy (Fin 4 → ℝ)} (hr : Reads x X) :
    ∃ q ∈ b.band, b.chart q = x ∧ Reads q (choosePoint m s X) := by
  let pos := pose (x 0) (b.pitch x)
  let raw : Hy (ℝ × ℝ → Fin 4 → ℝ) := pose (X 0) (m.pitch X)
  let score : Hy (ℝ × ℝ → ℝ) := fun y => ‖m.chart (raw y)-X‖
  have hrp {y : K × K} {Y : Hy (ℝ × ℝ)} (hy : Reads y Y) : Reads (pos y) (raw Y) := by
    intro i
    fin_cases i
    · exact hr.apply 0
    · exact hy.1
    · exact hf.pitch (mem_univ _) hr
    · exact hy.2
  have iff0 {y : K × K} {Y : Hy (ℝ × ℝ)} (hy : Reads y Y) :
      Flat (score Y) ↔ b.chart (pos y) = x :=
    (hf.chart (show pos y ∈ b.band from hx) (hrp hy)).flat_norm_sub_iff hr
  obtain ⟨a, ha1, ha2, hac⟩ := plane h hx
  have hb : Ev (‖rep a‖ ≤ 4) := by
    have h1 := (show Reads a.1 (rep a).1 from (Reads.rep a).1).abs.ev_lt (.ofNat 4) ha1
    have h2 := (show Reads a.2 (rep a).2 from (Reads.rep a).2).abs.ev_lt (.ofNat 4) ha2
    exact (h1.and h2).mono fun h' => by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le h'.1.le h'.2.le
  have pen := ((iff0 (.rep a)).mpr hac).add (flat_penalty hs he hd)
  let out : Hy (ℝ × ℝ) := seek s score
  have mo : Moderate ‖out‖ := (Moderate.const 4).of_bound
    (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (seek_spec s score (fun _ => norm_nonneg _)).1))
  obtain ⟨y, hy⟩ := mo.exists_norm_value (A := K × K)
  refine ⟨pos y, hx, (iff0 hy).mp ?_, hrp hy⟩
  exact pen.of_bound (.of_le (.of_forall (norm_nonneg _))
    (hb.mono fun hb => (seek_spec s score (fun _ => norm_nonneg _)).2 _ hb))

/-- Support of an annular field over the inner pitch interval. -/
def Packed (b : Spine K) (f : Fn K) : Prop :=
  Decks f ∧ ∀ z ∈ slit, f z ≠ 0 → b.Near (z.1 2)

variable {f : Fn K}

omit hf hs he hd in
lemma mount_support [ArcTheory] (hp : Packed b f) {z : Pt K} (hz : z ∈ slit)
    (hn : mount b f z ≠ 0) : b.Near (b.pitch z.1) := by
  obtain ⟨u, hu, rfl⟩ := qchart_onto h (by_contradiction
    (fun e => hn (mount_empty h e f)) : z.1 ∈ b.tube)
  have hs := (qchart_slit h hu).mp hz
  rw [mount_chart h hp.1 hu hs] at hn
  simpa only [qchart, h.pitch_chart hu] using hp.2 _ hs hn

private def stencil (m : Spine ℝ) (s : ℝ) (q : Fin 4 → ℝ) :=
  Matrix.of fun i j => Render.difZ s (fun x => m.chart x i) q (Pi.single j 1)

private def cart (m : Spine ℝ) (s : ℝ) (z : Pt ℝ) : Pt ℝ :=
  let q := choosePoint m s z.1
  (q, fun i => ((stencil m s q)ᵀ *ᵥ Fin.cons 0 z.2) i.succ)

variable [TransferTheory] [FilterTheory] (hw : w ≤ d)
include hw

private lemma read_cart {z : Pt K} {Z : Hy (Pt ℝ)} (hr : Reads z Z)
    (hz : |b.pitch z.1 - b.p₀| ≤ b.wide/2) :
    ∃ y, y.1 ∈ b.band ∧ qchart b y = z ∧ Reads y (cart m s Z) := by
  obtain ⟨q, hq, hx, hQ⟩ := point h hf hs he hd ((h.half_margin hz).1 : z.1 ∈ b.tube) hr.1
  rw [← hx, h.pitch_chart hq] at hz
  have hdisc : disc w q ⊆ b.band := (disc_anti h.width).trans (h.room_band hz)
  have hj : Reads (T.Glide.jac b.chart q) (stencil m s (choosePoint m s Z.1)) := by
    intro i j
    have him : ModelsOn (fun x => b.chart x i) (fun x => m.chart x i) (disc w q) :=
      fun _ hp _ r => (hf.chart (hdisc hp) r).apply i
    refine him.render_difZ ((h.chart_reg.hol _ hq).apply i) hs he hd hw hQ ?_
    intro k
    simp only [Pi.single_apply]
    split
    · exact Reads.one
    · exact Reads.zero
  exact ⟨(q, collect b q z.2), hq, by rw [qchart_collect h hq, hx],
    hQ, spReads ((rt hj).mulVec (readKa hr.2))⟩

theorem view [ArcTheory] (hp : Packed b f) {r : Hy (Fn ℝ)} (hm : ModelsOn f r slit) :
    ModelsOn (mount b f) (mountReal m s r) slit := by
  intro z hz Z hr
  have h1 := ((hf.pitch (mem_univ _) hr.1).sub hf.p₀).abs
  have h2 := hf.wide.div (.ofNat 2) (by norm_num)
  have test : Ev (|m.pitch Z.1 - m.p₀| ≤ m.wide/2 ∨ ¬|m.pitch Z.1 - m.p₀| ≤ m.wide/2) :=
    .of_forall (em _)
  rcases ev_or.mp test with test | test
  · obtain ⟨y, hy, rfl, hcart⟩ := read_cart h hf hs he hd hw hr (h1.le h2 test)
    have hys := (qchart_slit h hy).mp hz
    rw [mount_chart h hp.1 hy hys]
    apply (hm hys hcart).congr
    exact test.mono fun ht => by simp only [mountReal, ite_eq_left ht]; rfl
  · have hz0 : mount b f z = 0 := by
      by_contra hn
      have hn' := mount_support h hp hz hn
      have bad := h2.le h1 (test.mono fun ht => le_of_not_ge ht)
      exact bad.not_gt (lt_of_lt_of_le hn' (by linarith only [h.near.pos, h.near_small]))
    rw [hz0]
    exact Reads.zero.congr (test.mono fun ht => by simp only [mountReal, ite_eq_right ht])

end

open scoped RealArith
open ZoomCalc Ultra T.Glide

/-! ## Width of the mounted field

Use conicity (any degree k) to apply the chart even though price-zero
momentum band need not go to price-zero momentum band.
-/

variable [Zoom] {b : Spine K} {w : ℝ} (h : b.Regular w)

include h

local notation "W" => (1000*w)

/-- Dichotomy on an entire disc of the position space:
inactive, or can work in a single branch. -/
lemma branch (x : KV 4) :
    (∀ y ∈ disc W x, ¬ b.Near (b.pitch y)) ∨ ∃ q : KV 4,
      let A := b.unchart (q 1, q 3)
      Hol A (disc W x) ∧
      ∀ y ∈ disc W x, A y ∈ b.band ∧ b.chart (A y) = y ∧
        A y ∈ disc (W-w) (A x) := by
  refine or_iff_not_imp_left.mpr ?_
  intro he
  push Not at he
  obtain ⟨z, hz, hn⟩ := he
  have hw : w ≤ W := by rarith [h.width]
  obtain ⟨q, hq, rfl⟩ := h.onto (show z ∈ b.tube from h.near_wide hn)
  rw [← disc_eq hz]
  refine ⟨q, (h.hol_unchart hq).mono (disc_anti hw), ?_⟩
  have sub := (disc_anti hw).trans (h.room_tube (h.near_half hn))
  have hx : x ∈ disc W (b.chart q) := by rw [disc_eq hz]; simp
  intro y hy
  obtain ⟨hy1, hy2, hy3⟩ := h.invert_close hq (sub hy) hw hy
  exact ⟨hy1, hy2, (disc_eq (h.invert_close hq (sub hx) hw hx).2.2).symm ▸ hy3⟩

variable [ArcTheory] {z : Pt K}

/-- Renormalize annular momentum coming from Cartesian band. -/
theorem renormalize (hz : z.1 ∈ b.band) (hp : qchart b z ∈ band) :
    ∃ r : K, 0 < r ∧ Price (-w) r ∧ Price 0 r⁻¹ ∧ zoom r z ∈ band := by
  have hs : z.2 ≠ 0 := (qchart_slit h hz).mp (band_subset_slit hp)
  have hsend : ExactPrice 0 (send b z.1 z.2) := hp
  obtain ⟨e, he⟩ := exists_exact hs
  have hp0 := collect_price h hz hsend.price
  rw [collect_send h hz] at hp0
  have hp1 := (send_price h hz he.price).le hsend.low
  refine ⟨mon (-e), mon_pos _, (Price.mon _).mono (by rarith [hp1]),
    (ExactPrice.mon _).inv.price.mono (by rarith [hp0.le he.low]), mem_band.mpr ?_⟩
  exact neg_add_cancel e ▸ (ExactPrice.mon (-e)).smul he

/-- Lift to a chart and renormalize along any active Cartesian disc. -/
private lemma chartDisc (hz : z ∈ band)
    (hn : ¬ ∀ y ∈ disc W z.1, ¬ b.Near (b.pitch y)) :
    ∃ r : K, 0 < r ∧ ∃ φ, Hol φ (disc W z) ∧ φ z ∈ band ∧
      ∀ u ∈ disc W z, (φ u).1 ∈ b.band ∧ qchart b (φ u) = zoom r u ∧
        φ u ∈ disc w (φ z) := by
  obtain ⟨q, ha, hb⟩ := (branch h z.1).resolve_left hn
  let A := b.unchart (q 1, q 3)
  let p (u : Pt K) := collect b (A u.1) u.2
  have ha0 := ha.comp (show Hol Prod.fst (disc W z) from Hol.id.fst)
    (by rw [disc_prod]; exact fun _ e => e.1)
  have hw : w ≤ W-w := by rarith [h.width]
  have hx := (hb z.1 (by simp))
  have sub (u) (e : u ∈ disc W z) : (A u.1, u.2) ∈ disc (W-w) (A z.1, z.2) := by
    rw [disc_prod] at e ⊢
    exact ⟨(hb u.1 e.1).2.2, disc_anti (by rarith [h.width]) e.2⟩
  have hp :=
    (collect_hol h hx.1 z.2).comp (ha0.pair Hol.id.snd) (fun u e => disc_anti hw (sub u e))
  obtain ⟨r, hr, hrp, -, hrz⟩ := renormalize h (z := (A z.1, p z)) hx.1
    (by dsimp only [p, A]; rw [qchart_collect h hx.1, hx.2.1]; exact hz)
  change Hol p (disc W z) at hp
  refine ⟨r, hr, fun u => zoom r (A u.1, p u), ha0.pair ((Hol.const r).smul hp), hrz, ?_⟩
  intro u e
  have es := sub u e
  rw [disc_prod] at e
  obtain ⟨hu, eq, ec⟩ := hb _ e.1
  refine ⟨hu, ?_, ?_⟩
  · rw [qchart_zoom]; dsimp only [p, A]; rw [qchart_collect h hu, eq]
  · rw [disc_prod]
    refine ⟨disc_anti hw ec, mem_disc.mpr ?_⟩
    change High w (r • p u - r • p z)
    rw [← smul_sub]
    exact (hrp.smul_high (mem_disc.mp (collect_close h hx.1
      (mem_band.mp hz).price hw es))).mono (by rarith [h.width])

variable {k : ℕ} {f : Fn K}

lemma mount_degree (hp : Packed b f)
    (hc : ∀ ⦃z⦄, z ∈ slit → ∀ {r}, 0 < r → f (zoom r z) = r ^ k * f z) :
    ∀ ⦃z⦄, z ∈ slit → ∀ {r}, 0 < r → mount b f (zoom r z) = r^k * mount b f z := by
  intro z hs r hr
  by_cases hz : z.1 ∈ b.tube
  · obtain ⟨u, hu, rfl⟩ := qchart_onto h hz
    have us := (qchart_slit h hu).mp hs
    rw [← qchart_zoom, mount_chart h hp.1 hu us,
      mount_chart h hp.1 (z := zoom r u) hu (zoom_slit us hr), hc us hr]
  · rw [mount_empty h (z := zoom r z) hz, mount_empty h hz, mul_zero]

/-- A degree-k price on Cartesian band from the same price on annular band,
by transporting back to band. -/
lemma price_from_chart {e : ℝ}
    (hc : ∀ ⦃z⦄, z ∈ slit → ∀ {r}, 0 < r → f (zoom r z) = r ^ k * f z)
    (hz : z.1 ∈ b.band)
    (hp : qchart b z ∈ band)
    (bound : ∀ u, u.1 ∈ b.band → u ∈ band → Price e (f (qchart b u))) :
    Price e (f (qchart b z)) := by
  obtain ⟨r, hr, -, hrp, hs⟩ := renormalize h hz hp
  have hpow : Price 0 (r^k)⁻¹ := by simpa using hrp.pow k
  have h0 := bound (zoom r z) hz hs
  rw [qchart_zoom, hc (band_subset_slit hp) hr] at h0
  simpa only [zero_add, inv_mul_cancel_left₀ (pow_ne_zero k hr.ne')] using hpow.mul h0

lemma mount_paid {e : ℝ} (hp : Packed b f)
    (hc : ∀ ⦃z⦄, z ∈ slit → ∀ {r}, 0 < r → f (zoom r z) = r ^ k * f z)
    (he : Paid e f) : Paid e (mount b f) := by
  intro z hs
  by_cases hz : z.1 ∈ b.tube
  · obtain ⟨u, hu, rfl⟩ := qchart_onto h hz
    exact price_from_chart h (mount_degree h hp hc) hu hs fun x hx xb => by
      rw [mount_chart h hp.1 hx (band_subset_slit xb)]
      exact he _ xb
  · rw [mount_empty h hz]
    exact Price.zero

variable {F : Family K}

/-- Holomorphic width through the slit band for the installed family. -/
lemma mount_hol
    (hp : ∀ s : K, Price 0 s → Packed b (F s))
    (hc : ∀ s : K, Price 0 s →
      ∀ ⦃z⦄, z ∈ slit → ∀ {r}, 0 < r → F s (zoom r z) = r ^ k * F s z)
    (hf : ∀ x ∈ strip, Hol (Function.uncurry F) (disc w x)) :
    ∀ x ∈ strip, Hol (Function.uncurry (mountPath b F)) (disc W x) := by
  rintro ⟨s, z⟩ ⟨hs, hz⟩
  change Price 0 s at hs
  change z ∈ band at hz
  rw [disc_prod]
  have hw : w ≤ W := by rarith [h.width]
  have hw0 := h.width.trans hw
  have p0 {t} (e : t ∈ disc W s) : Price 0 t := by
    simpa using ((mem_disc.mp e).price.mono hw0).add hs
  have sub := disc_subset_band hz hw0
  by_cases hn : ∀ y ∈ disc W z.1, ¬ b.Near (b.pitch y)
  · apply (Hol.const 0).congr
    rintro ⟨t, u⟩ ⟨ht, hu⟩
    dsimp only at ht hu
    symm
    by_contra e
    have hnear := mount_support h (hp t (p0 ht)) (band_subset_slit (sub hu)) e
    rw [disc_prod] at hu
    exact hn _ hu.1 hnear
  obtain ⟨r, hr, φ, hφ, hφz, ha⟩ := chartDisc h hz hn
  have hφ' := hφ.comp (show Hol Prod.snd (disc W s ×ˢ disc W z) from Hol.id.snd)
    (fun _ e => e.2)
  have hi := (Hol.const ((r^k)⁻¹)).mul ((hf (s, φ z) ⟨hs, hφz⟩).comp (Hol.id.fst.pair hφ')
    (by rw [disc_prod w]; exact fun x e => ⟨disc_anti hw e.1, (ha x.2 e.2).2.2⟩))
  apply hi.congr
  rintro ⟨t, u⟩ ⟨ht, hu⟩
  have eu := band_subset_slit (sub hu)
  obtain ⟨hy, he, _⟩ := ha u hu
  have hys := (qchart_slit h hy).mp (he.symm ▸ zoom_slit eu hr)
  have hpt := hp _ (p0 ht)
  change _ * F t (φ u) = mount b (F t) u
  rw [← mount_chart h hpt.1 hy hys, he,
    mount_degree h hpt (hc _ (p0 ht)) eu hr, inv_mul_cancel_left₀ (pow_ne_zero _ hr.ne')]

lemma mount_lift [TransferTheory] [FilterTheory]
    (hp : ∀ s : K, Price 0 s → Packed b (F s))
    (hf : LiftsOn (Function.uncurry F) {x | Price 0 x.1 ∧ x.2 ∈ slit}) :
    LiftsOn (Function.uncurry (mountPath b F)) strip := by
  obtain ⟨m, hm⟩ := exists_film h
  obtain ⟨f, hf⟩ := hf
  obtain ⟨d, hd⟩ := exists_gt w
  refine ⟨fun x => mountReal m (rep (mon d)) (fun z => f (x.1, z)) x.2,
    fun x hx X hX => ?_⟩
  have hxm : ModelsOn (F x.1) (fun z => f (X.1, z)) slit :=
    fun z hz _ r => hf (show Price 0 (x.1, z).1 ∧ _ from ⟨hx.1, hz⟩) (hX.1.pair r)
  exact view h hm (.rep _) (.mon d) (h.width.trans_lt hd) hd.le (hp _ hx.1) hxm
    (band_subset_slit hx.2) hX.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Angles
