module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.VerticalEntry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerDelivery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Piece.WallBoundaryBuilderFillAPI

/-!
# Delivery and the folded leg

ADj2, ADl. At a planned center:

* A robust lower scene gives the podium part of the delivery.
  Retain the exact data and marking of the shoe. As a special case,
  this supplies the success of regular trials.
* For a valid singular leg, we also deliver a roof upon trade.
  The coupon gives folded data in unit labels; we turn these into a
  horizontal trial. The section of the horizon is within the radius
  where the two coordinates agree. We send on the same desk. Thus on the
  entry of this folded propagation, we really have the coupon's prescription
  all the way to the wall; agreement with the shoe held away from the core.
  This gives the roof with last-cut measurement.

No perturbative joins are needed here; below the port we have the freedom
offered by the podium and above it the nominal solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Vertical

set_option autoImplicit false

noncomputable section

section

open Set Filter ADS.Tangent ADS.Star Delivery
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-! ## Delivering a podium -/

section

variable {E : Experiment} {ts : List E.Test} {r : Scale} {O o : Offset} {k : ℕ} {b : ℝ}

lemma podium_meets {f : Shoe} (hp : Podium r O k E b ts f o) :
    Shared r O k (fun X o' => E.Hit r O X o' k ts) := by
  obtain ⟨N, hn, he, h⟩ := hp.robust 0 one_pos
  refine ⟨o, hp.fits, N, hn, he, fun u hu => ?_⟩
  obtain ⟨⟨_, X, _, _, _, hx, hl, _⟩, hall⟩ := h u hu
  obtain ⟨hc, ht⟩ := hall X hl.mg hx
  exact ⟨X, hx, hc, ht⟩

lemma secure [LowerAPI] {X : Universe} {μ z} (h : LowerScene E ts r O o k b X μ z) :
    ∃ f : Shoe, Podium r O k E b ts f o ∧ f.Lower X μ := by
  obtain ⟨f, hf, hl, hr⟩ := LowerAPI.secure h
  refine ⟨f, ⟨hf, h.fits, fun j ε hε => ?_⟩, hl⟩
  obtain ⟨N, hn, hx, hu⟩ := hr j ε hε
  exact ⟨N, hn, ⟨_, hx, h.fixed⟩, hu⟩

end

open Ultra ScaleClock SweepTime SetDesk Sky

variable [Request] [Design]

/-- Exact data and marking of the planned disk. -/
structure PortAt [Moment] (D : Desk) (c : Data) (f : Shoe) : Prop where
  valid : f.Valid
  ring (θ) : f.ring θ = D.β (0, θ)
  data : EqOn f.data (diskData c) (interior disk)

lemma PortAt.small [Moment] {D : Desk} {c : Data} {f : Shoe} (h : PortAt D c f)
    {z} (hz : rad z < 1/5) : f.data.scale m⁻¹ z = c z := by
  have hi : z ∈ interior disk := mem_interior_disk.mpr (hz.trans (by norm_num))
  rw [Data.scale_congr ((h.data hi).trans (diskData_small _ hz)), Data.scale_scale_inv _ m_pos.ne']

section

variable [Scene] [SetDesk] [SendBill] [ScaleClock] [SweepTime] [Send] [CoreScaleAPI]
variable [LowerAPI] [SecondAPI] [Canvas.API] [Static.API] [InsertAPI] [Wall.FullAPI]
  [Piece.BasicAPI] [Piece.ConsumeAPI] [SurfaceAPI] [CopyStressAPI] [Wall.CausalAPI]
  [TerminalAPI] [Lor.PathCalc] [Ray.API]

lemma port {s : AFSeed} {b : Box} (hs : s.Static) (hb : s.Quiet b)
    (ts : List s.experiment.Test) :
    ∃ (D : Hy Desk) (c : Hy Data) (f : Hy Shoe), Plan s D c ∧
      Ev (PortAt D c f ∧ Podium R O Request.k s.experiment (b.catchBound + 3) ts f D.o) := by
  obtain ⟨D, c, hp, hr⟩ := make_plan hs hb
  have h := hp.scene hr (CoreScaleAPI.timing.mono And.left) (CoreScaleAPI.timing.mono And.right)
    hb ts
  have hu : Ev (∃ f : Shoe, PortAt D c f ∧
      Podium R O Request.k s.experiment (b.catchBound + 3) ts f D.o) := h.mono (by
    rintro i ⟨_, _, hscene, he, hd⟩
    obtain ⟨f, hf, hl⟩ := secure hscene
    exact ⟨f, ⟨hf.valid, fun θ => (hl.mark θ).symm.trans (he θ), hl.data.symm.trans hd⟩, hf⟩)
  obtain ⟨f, hu⟩ := ev_exists.mp hu
  exact ⟨D, c, (@f), hp, hu⟩

public theorem regularTrial : RegularTrial where
  meets := by
    rintro _ ⟨s, ⟨hs, b, hb⟩, rfl⟩ ts
    obtain ⟨_, _, _, _, h⟩ := port hs hb ts
    exact h.mono fun hi => podium_meets hi.2

end

section

variable [Scene] [SetDesk] [ScaleClock] [CoreScaleAPI]

lemma port_tends {s : AFSeed} {D : Hy Desk} {c : Hy Data} {f : Hy Shoe}
    (hp : Plan s D c) (hf : Ev (PortAt D c f)) {z} (hz : rad z ≤ 0.14) :
    TendsCAt ∞ uf (fun i => (@f i).data.scale (@R _ i).m⁻¹) s.d z := by
  refine (hp.tracks z).tends.congr ?_ .rfl
  have hz' : rad z < 1/5 := hz.trans_lt (by norm_num)
  filter_upwards [tendsto_fst.eventually hf, tendsto_fst.eventually CoreScaleAPI.timing,
    tendsto_snd.eventually (continuous_rad.continuousAt.eventually (gt_mem_nhds hz'))]
    with y hy ht hr
  let : UIdx := y.1
  rw [ht.1]
  exact (hy.small hr).symm

end

/-! ## The folded trial -/

def folded (l : Leg) (δ : ℝ) (S : Set cyl) : Trial :=
  ⟨.fold, l.box, l.d, l.sec, δ, S⟩

-- The target extends beyond the last cut enough to include its moving counterpart.

def target (l : Leg) (k n : ℕ) : Set cyl :=
  {q | q.1 ∈ Icc (-(k : ℝ)) (l.box.last q.2.val + tol n)}

structure Target (l : Leg) (k n : ℕ) : Prop where
  tol_le : tol n ≤ tol k
  compact : IsCompact (target l k n)
  subset : target l k n ⊆ (l.box.wave .future).dom

omit [Request] [Design] in
lemma target_compact (l : Leg) (k n : ℕ)
    (h : Continuous (fun θ : sph 2 => l.box.last θ.val)) :
    IsCompact (target l k n) := by
  have hc := h.add_const (tol n)
  obtain ⟨θ, _, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  refine (isCompact_Icc (a := -(k : ℝ)) (b := l.box.last θ.val + tol n) |>.prod
    (isCompact_univ (X := sph 2))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst (hc.comp continuous_snd))
  · exact fun q hq => ⟨⟨hq.1, hq.2.trans (hm (mem_univ q.2))⟩, mem_univ _⟩

omit [Request] [Design] in
lemma choose_target [Box.NewsAPI] {q : ℕ} {l : Leg} (hl : l.Valid q)
    (hq : 100 ≤ q) (k : ℕ) : ∃ n, Target l k n := by
  have h := Box.NewsAPI.fold_calibration hl.box (k := 0) (by rw [zero_add]; exact_mod_cast hq)
    (by decide)
  have hc := h.cd_last.continuous
  let d (θ : sph 2) := l.box.final θ.val - l.box.last θ.val
  have hd : Continuous d := h.cd_final.continuous.sub hc
  obtain ⟨θ, _, hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hd.continuousOn
  have hp : 0 < d θ := sub_pos.mpr (h.last_between (sph.incl_ne_zero θ)).2
  obtain ⟨n, hn⟩ : ∃ n, tol n < min (tol k) (d θ) :=
    (tendsto_tol.eventually (gt_mem_nhds (lt_min (tol_pos k) hp))).exists
  obtain ⟨ht, ht'⟩ := lt_min_iff.mp hn
  exact ⟨n, ht.le, target_compact l k n hc, fun p hx =>
    hx.2.trans_lt (lt_sub_iff_add_lt'.mp (ht'.trans_le (hm (mem_univ p.2))))⟩

-- Blend is exact: on a collar the two inputs agree throughout (by the coupon).

def inletSample (σ : V 3 → ℝ) (v c : Data) : Sample :=
  ⟨(fun x => if rad x < 0.13 then v x else c x), fun θ => σ θ.val⟩

section

variable {l : Leg} {q : ℕ} {δ : ℝ}

lemma inlet_outer [Moment] {D : Desk} {f : Shoe} {σ : V 3 → ℝ} {v c : Data}
    (hf : PortAt D c f) (hc : Coupon q δ m f σ v) {x} (hx : 0.126 < rad x) :
    (inletSample σ v c).d x = c x := by
  dsimp only [inletSample]
  split_ifs with hy
  · have hy' : rad x < 1 := hy.trans (by norm_num)
    exact (hc.outer x ⟨hx, hy'⟩).trans (hf.small (hy.trans (by norm_num)))
  · rfl

variable [Scene]
variable {f : Hy Shoe} {σ : Hy (V 3 → ℝ)} {v : Hy Data}
  (t : Trade q l δ m f σ v)
include t

lemma folded_valid (hl : l.Valid q) {k n} (hs : Target l k n) :
    (folded l δ (target l k n)).Valid q := by
  have hr := hl.seed.1.radius.trans_le hl.radius
  refine ⟨hr, ?_, (by intro h; cases h), (by intro h; cases h), fun _ => hl.box, fun _ => t.pos,
    fun _ θ => lt_trans (by norm_num) (t.lower θ), fun _ θ => (hl.sec θ).2.le,
    fun _ => t.margin, hs.compact, hs.subset⟩
  exact fun x hx => (hl.outer (le_trans (by norm_num) (hr.le.trans hx))).trans
    (hl.seed.1.tail x (hl.radius.trans hx))

lemma tracks_inner {x} (hx : l.sec (sph.toSph x) - δ < rad x) (hy : rad x < 0.13) :
    TracksAt q v l.d x := by
  refine ⟨t.tends x ⟨hx.le, hy.le.trans (by norm_num)⟩, ?_⟩
  have hxp : 0 < rad x := lt_trans (by norm_num) ((t.lower _).trans hx)
  have hx₀ : x ≠ 0 := by rintro rfl; rw [rad_zero] at hxp; exact lt_irrefl _ hxp
  have hr : Tendsto (fun z => rad z.2) (uf ×ˢ 𝓝 x) (𝓝 (rad x)) :=
    continuous_rad.continuousAt.tendsto.comp tendsto_snd
  have hy' : rad x < 1 := hy.trans (by norm_num)
  filter_upwards [tendsto_fst.eventually t.coupon,
      (((t.section_tends x hx₀).tendsto.sub_const δ).eventually_lt hr hx),
      hr.eventually (gt_mem_nhds hy')] with z hc hl hu
  exact hc.inner _ ⟨hl.le, hu⟩

variable [SetDesk] [SecondAPI] {D : Hy Desk} {c : Hy Data}

lemma folded_ac (hl : l.Valid q) (S : Set cyl) (hp : Plan l.seed D c)
    (hf : Ev (PortAt D c f)) :
    (folded l δ S).AC q (inletSample σ v c) (orient .future old) := by
  constructor
  · intro x hx
    change TracksAt q (inletSample σ v c).d l.d x
    rcases lt_or_ge (rad x) 0.13 with hy | hy
    · refine (tracks_inner t (hx.2 rfl) hy).congr ?_ .rfl
      filter_upwards [tendsto_snd.eventually
        (continuous_rad.continuousAt.eventually (gt_mem_nhds hy))] with z hz
      exact (ite_eq_left hz).symm
    · have hy' : 0.126 < rad x := lt_of_lt_of_le (by norm_num) hy
      have hn : ∀ᶠ z in 𝓝 x, 0.126 < rad z :=
        continuous_rad.continuousAt.eventually (lt_mem_nhds hy')
      refine ((hp.tracks x).of_le (WithTop.coe_le_coe.mpr le_top)).congr ?_ ?_
      · filter_upwards [tendsto_fst.eventually t.coupon, tendsto_fst.eventually hf,
          tendsto_snd.eventually hn] with z hc he hz
        let : UIdx := z.1
        exact (inlet_outer he hc hz).symm
      · exact hn.mono fun _ hz => (hl.outer hz.le).symm
  · intro _ x hx
    refine (t.section_tends x hx).congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually t.coupon,
      tendsto_snd.eventually (eventually_ne_nhds hx)] with z hc hz
    let : UIdx := z.1
    change σ z.2 = σ (sph.incl (sph.toSph z.2))
    rw [sph.incl_toSph hz, hc.radial]
  · filter_upwards [hp.prior (1.5 * l.box.R), hf, t.coupon] with i ha he hc x hx
    have hy : 1.25 * l.seed.R ≤ rad x :=
      (mul_le_mul_of_nonneg_left hl.radius (by norm_num : (0 : ℝ) ≤ 1.25)).trans hx.1
    have hy' : 0.126 < rad x := by linarith only [hy, hl.seed.1.radius]
    exact (inlet_outer he hc hy').trans (ha .future x ⟨hy, hx.2.le⟩)

end

/-! ## The disk under a trade -/

section

variable [Moment]
variable {D : Desk} {c : Data} {f : Shoe} {σ : V 3 → ℝ} {v : Data}
  {q : ℕ} {δ : ℝ} {l : Leg} {S : Set cyl}

lemma widen_eq {z} (hz : rad (widen z) ≤ 1/5) : widen z = z :=
  widen.injective (widen_small hz)

-- Changing back to disk labels for the prescription of actual entry data.

lemma disk_coupon (hf : PortAt D c f) (hc : Coupon q δ m f σ v) :
    EqOn (diskData (inletSample σ v c).d) (v.scale m) (interior disk) := by
  intro z hz
  rcases lt_or_ge (rad z) 0.13 with hy | hy
  · rw [diskData_small _ (hy.trans (by norm_num))]
    exact Data.scale_congr (ite_eq_left hy) _
  · have hy' : 0.126 < rad z := lt_of_lt_of_le (by norm_num) hy
    have hw : 0.126 < rad (widen z) := by
      by_contra! h
      rw [widen_eq (h.trans (by norm_num))] at h
      exact hy'.not_ge h
    rw [Data.scale_congr (hc.outer z ⟨hy', mem_interior_disk.mp hz⟩),
      Data.scale_inv_scale _ m_pos.ne', hf.data hz]
    exact Data.pullback_congr (Data.scale_congr (inlet_outer hf hc hw) _)

def Agrees (l : Leg) (D : Desk) (c : Data) : Prop :=
  ∀ x, rad x ∈ Ico (1.25 * l.seed.R) wr → c x = base (orient .future D.y) x

variable {e : Entry} {k : ℕ∞ω}
variable (h : (folded l δ S).Lands k (inletSample σ v c) (orient .future D.y) e)
include h

lemma folded_ok (hl : l.Valid q) (ha : Agrees l D c) :
    e.Ok k (inletSample σ v c).d := by
  refine h.ok.congr fun x hx => ?_
  rw [Trial.plug]
  split
  · rfl
  · rename_i hm
    have hr : 1.3 * l.box.R < rad x := lt_of_not_ge hm
    have hy : 1.25 * l.seed.R ≤ rad x := by linarith only [hr, hl.radius, hl.seed.1.radius]
    have hy' : 0.13 ≤ rad x := by linarith only [hy, hl.seed.1.radius]
    exact ((ite_eq_right hy'.not_gt).trans (ha x ⟨hy, hx⟩)).symm

lemma folded_miss : 0 ∉ e.floor := by
  have hw : widen 0 = 0 := widen_small (by rw [rad_zero]; norm_num)
  rw [Entry.floor, mem_preimage, hw]
  exact h.miss rfl

omit h in
lemma sec_pos (hp : 0 < δ) (hc : Coupon q δ m f σ v) (z) : 0 < σ z := by
  linarith only [hp, hc.lower z]

lemma folded_floor (hp : 0 < δ) (hc : Coupon q δ m f σ v) {z} (hz : z ∈ Roof.shell σ) :
    e.floor ∈ 𝓝[disk] z := by
  have hm : MapsTo widen disk entryDisk := fun _ => widen_disk.mpr
  apply widen.continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin hm
  apply h.cover rfl _ (hm hz.1)
  change σ (sph.incl (sph.toSph (widen z))) ≤ rad (widen z)
  rcases le_total (rad (widen z)) (1/5) with hy | hy
  · have hr := (sec_pos hp hc z).trans_le hz.2
    have hn : z ≠ 0 := by rintro rfl; rw [rad_zero] at hr; exact lt_irrefl _ hr
    rw [widen_eq hy, sph.incl_toSph hn, hc.radial]
    exact hz.2
  · exact (hc.upper _).le.trans (le_trans (by norm_num) hy)

lemma folded_data [Piece.BasicAPI] (hl : l.Valid q) (ha : Agrees l D c)
    (hf : PortAt D c f) (hp : 0 < δ) (hc : Coupon q δ m f σ v)
    (z) (hz : z ∈ interior disk) (hr : σ z ≤ rad z) :
    e.p.W.g.data e.label =ᶠ[𝓝 z] v.scale m := by
  have hw := folded_floor h hp hc ⟨interior_subset hz, hr⟩
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hz)] at hw
  filter_upwards [hw, isOpen_interior.mem_nhds hz] with _ he hi
  exact ((folded_ok h hl ha).label_data he hi).trans (disk_coupon hf hc hi)

end

/-! ## Filling -/

section

omit [Request] [Design]

def finalPiece (P : Piece) (D : Desk) : Piece :=
  { P with W := P.W.remark D.β }

variable {D : Desk} {r : cyl → ℝ} {P : Piece} {k : ℕ∞ω}

lemma final_ok (hw : IsWarp D.β r) (h : P.Ok k) : (finalPiece P D).Ok k :=
  ⟨h.low, h.around.remark hw, h.compact, h.temporal, h.entry, h.compact_entry, h.down⟩

lemma final_foot (hw : IsWarp D.β r) {B e} (h : P.Foot k B e) :
    (finalPiece P D).Foot k B e :=
  ⟨h.toSection.remark hw, h.entry, h.above⟩

lemma rad_shell (x : cyl) : rad (Ray.shell x) = |x.1| := by
  rw [Ray.shell, rad_smul, abs_neg, rad_eq_one.mpr x.2.2, mul_one]

end

section
variable [Moment]

lemma label_shell (e : Entry) {x : cyl} (hx : |x.1| < 1/5) :
    e.label ∘ Ray.shell =ᶠ[𝓝 x] e.e ∘ Ray.shell := by
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact congrArg e.e (widen_small (by rw [rad_shell]; exact hy.le))

variable [Piece.BasicAPI] [Piece.FillAPI] [CopyStressAPI]
variable {D : Desk} {c : Data} {f : Shoe} {σ : V 3 → ℝ} {v : Data}

lemma roof {K j q k n : ℕ} (hj : 30 ≤ j) (hK : K ≤ j)
    {l : Leg} (hl : l.Valid q) (past : Box) (ht : Target l k n)
    {δ : ℝ} (hp : 0 < δ) (hc : Coupon q δ m f σ v)
    (hf : PortAt D c f) (ha : Agrees l D c)
    {e : Entry}
    (h : Receipt (folded l δ (target l k n)) (j + 20) n (inletSample σ v c) D e)
    (warp : ∃ r, IsWarp D.β r)
    (ho : Continuous (D.o .future))
    (start : ∀ θ, f.base θ ≤ D.o .future θ - m * k) :
    ∃ A : Roof, A.Valid j f σ (v.scale m) ∧ Score K k (l.seat past) m f D.o A := by
  obtain ⟨_, hw⟩ := warp
  obtain ⟨τ, hs, hd, htau⟩ := h.sheet rfl
  let P := finalPiece e.p D
  have hland : Ray.Land P.W P.K (j + 20 : ℕ) (e.label ∘ Ray.shell)
      (fun θ => -σ θ.val) id τ := by
    refine hs.remark.congr fun θ => label_shell _ ?_
    change |-σ θ.val| < 1/5
    rw [abs_neg, abs_of_pos (sec_pos hp hc _)]
    exact (hc.upper _).trans (by norm_num)
  have he := h.lands.ok
  have hj' : (j : ℕ∞ω) ≤ (j + 20 : ℕ) := by exact_mod_cast Nat.le_add_right _ _
  have face : ∀ z ∈ e.floor, P.W.Ω (e.label z) = 0 ↔ z ∉ interior disk := by
    intro z hz
    rw [mem_interior_disk, not_lt]
    have hle := mem_disk.mp (he.floor_subset hz)
    exact (he.label_face hz).trans ⟨Eq.ge, le_antisymm hle⟩
  have mark (θ : sph 2) : P.W.mark (e.label θ.val) = f.ring θ := by
    rw [hf.ring]
    exact congrArg D.β (he.label_rim θ)
  obtain ⟨A, hA, hτ, _, hg, hm⟩ := Piece.FillAPI.fill hj hf.valid (final_ok hw he.ok)
    (final_foot hw (he.label_foot (WithTop.coe_le_coe.mpr le_top)))
    he.floor_subset (folded_miss h.lands) (fun _ => folded_floor h.lands hp hc) face mark
    (folded_data h.lands hl ha hf hp hc)
    (fun z => ⟨sec_pos hp hc z, (hc.upper _).trans (by norm_num)⟩) hc.radial
    hland (hd.of_le hj')
  -- The observation window goes through the deadline.
  refine ⟨A, hA, start, ?_⟩
  rw [hτ]
  have hk' : K ≤ j + 20 := by omega
  refine ⟨htau.mono hk' ht.tol_le, fun p hlow hu => ?_⟩
  have hlt := htau.dist_lt p.2
  rw [Real.dist_eq, abs_lt] at hlt
  have hy : p ∈ target l k n := ⟨hlow, hu.trans (sub_lt_iff_lt_add'.mp hlt.2).le⟩
  have hj'' : (16 : ℕ∞ω) ≤ j := by exact_mod_cast le_trans (by decide : 16 ≤ 30) hj
  exact ⟨ht.subset hy, (h.pulse.copy ho hj'' hj' hA.good hg hm p hy).mono hk' ht.tol_le⟩

end

/-! ## Assembling an exchange -/

section

variable [Scene] [SetDesk] [SendBill] [ScaleClock] [SweepTime] [Send]

lemma desk_start {D : Hy Desk} (hd : ready D) {c : Hy Data} {f : Hy Shoe}
    (hf : Ev (PortAt D c f)) (k : ℕ) :
    Ev (∀ θ, f.base θ ≤ D.o .future θ - m * k) := by
  have hm : Ev (m * k < 1/2) :=
    (small_m.mul_const (k : ℝ)).eventually (gt_mem_nhds (by rw [zero_mul]; norm_num))
  filter_upwards [hf, Send.center hd 3, Send.fits hd 3, hm] with i hi hc hfit hmul θ
  have h : (f.base θ, θ) ∈ range f.ring := by rw [hi.valid.ring_eq]; rfl
  obtain ⟨φ, hφ⟩ := h
  have he := hc φ
  rw [← hi.ring, hφ, abs_lt] at he
  have ht := (hfit.timing .future).dist_lt θ
  rw [Real.dist_eq, abs_lt, Pol.sign_future] at ht
  linarith only [he.2, ht.1, hmul, Real.two_le_pi, show tol 3 = 1/4 by norm_num [tol]]

variable [CoreScaleAPI] [Box.NewsAPI] [SecondAPI] [Piece.BasicAPI] [Piece.FillAPI]
  [CopyStressAPI]

lemma exchange {K j q : ℕ} (hj : 30 ≤ j) (hK : K ≤ j)
    (hd : SendBill.bill (j + 20) ≤ q) (hq : 100 ≤ q)
    {l : Leg} (hl : l.Valid q)
    {D : Hy Desk} {c : Hy Data} {f : Hy Shoe}
    (hp : Plan l.seed D c) (hf : Ev (PortAt D c f))
    {past : Box} {ts : List l.seed.experiment.Test}
    (hb : Ev (Podium R O Request.k l.seed.experiment (l.seat past).bound ts f D.o)) :
    Exchange K j q Request.k R O l past ts f D.o := by
  refine ⟨fun _ => port_tends hp hf, hb, ?_⟩
  intro δ σ v t
  have hm := CoreScaleAPI.timing.mono And.left
  have t' : Trade q l δ m f σ v := { t with
    coupon := by filter_upwards [hm, t.coupon] with i hi hc; rwa [← hi] }
  let k := Request.k + 1
  obtain ⟨n, ht⟩ := choose_target hl hq k
  have flight := Send.fly (by omega) hd (folded_valid t' hl ht)
    (folded_ac t' hl _ hp hf) hp.ready n
  filter_upwards [flight, t'.coupon, hf, hp.agree, Send.warp hp.ready,
      Send.fits hp.ready 0, desk_start hp.ready hf k, hm]
    with i h hc he ha hw hfit hst hm
  obtain ⟨_, hr⟩ := h
  rw [hm]
  exact roof hj hK hl past ht t.pos hc he (ha .future) hr hw
    (hfit.smooth .future).continuous hst

end

@[expose, instance_reducible]
public def slack [SendBill] : DeliverySlack where
  degree _ j := SendBill.bill (j + 20)

variable [Scene] [SetDesk] [SendBill] [ScaleClock] [SweepTime] [Send] [CoreScaleAPI]
variable [LowerAPI] [SecondAPI] [Canvas.API] [Static.API] [InsertAPI] [Wall.FullAPI]
  [Piece.BasicAPI] [Piece.ConsumeAPI] [SurfaceAPI] [CopyStressAPI] [Wall.CausalAPI]
  [TerminalAPI] [Lor.PathCalc] [Ray.API]
variable [Box.NewsAPI] [Piece.FillAPI]

attribute [local instance] slack

public theorem delivery : @DeliveryAPI slack _ _ _ where
  pos := by
    filter_upwards [CoreScaleAPI.timing] with i hi
    rw [hi.1]
    exact m_pos
  small := small_m.congr' (CoreScaleAPI.timing.mono fun h => h.1.symm)
  deliver := by
    intro K j q hK hj hd hq l hl past hp ts
    obtain ⟨D, _, f, h, hf⟩ := port hl.seed.1 hp ts
    exact ⟨f, D.o, exchange (by omega) (by omega) hd (by omega) hl h
      (hf.mono And.left) (hf.mono And.right)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Direct.Vertical.slack
  SmoothBranching.ADS.Direct.Vertical.delivery
  SmoothBranching.ADS.Direct.Vertical.regularTrial

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Vertical
