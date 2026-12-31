module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight.Comparison
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpinChange

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMFlightResize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT

/-!
# Inertia in fixed-period placement

This completes the comparisons of `PayloadAPI`. Motion of the
red ray is small: compare two red trajectories using physical flight
tests at a *common launch*, then apply nondegeneracy of the return
to solve for the displacement. For weak placement, this gives
inertia even at lens-width precision; for strong placement on a
disk it gives high precision against the original seed. In the
latter case we recover also the screen comparison at red.

Cf. Xl–Xm of Smooth branching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cal Geometry Cyl Bichar Ultra _root_.Set _root_.Filter
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Accuracy bookkeeping -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ε b : Hy ℝ} {c : E} {x y : Hy E}

/-- Two values close at scale `ε`, with given shadow. -/
structure Sync (ε : Hy ℝ) (c : E) (x y : Hy E) : Prop where
  left : Near (𝓝 c) x
  right : Near (𝓝 c) y
  tiny : Near (𝓝 0) (ε⁻¹ • (x - y))

namespace Sync

lemma same (h : Near (𝓝 c) x) : Sync ε c x x :=
  ⟨h, h, by simp only [sub_self, smul_zero]; exact .const _⟩

lemma const (e : E) : Sync ε e e e := same (.const _)

lemma trans {z : Hy E} (h : Sync ε c x y) (hz : Sync ε c y z) : Sync ε c x z :=
  ⟨h.left, hz.right, by
    simpa only [← smul_add, sub_add_sub_cancel, add_zero] using h.tiny.add hz.tiny⟩

lemma congr {x' y' : Hy E} (h : Sync ε c x y) (hx : Ev (x = x')) (hy : Ev (y = y')) :
    Sync ε c x' y' :=
  ⟨h.left.congr hx, h.right.congr hy, h.tiny.congr (by
    filter_upwards [hx, hy] with i hx hy; rw [hx, hy])⟩

lemma prod {d : F} {u v : Hy F} (h : Sync ε c x y) (k : Sync ε d u v) :
    Sync ε (c, d) (x, u) (y, v) :=
  ⟨h.left.prodMk k.left, h.right.prodMk k.right, h.tiny.prodMk k.tiny⟩

lemma tends {f : Hy (E → F)} {g : E → F} (h : Sync ε c x y) (hc : TendsCAt 1 uf @f g c) :
    Sync ε (g c) (f x) (f y) := by
  refine ⟨hc.near h.left, hc.near h.right, ?_⟩
  have := hc.tendsto_smul_sub h.right.tendsto h.left.tendsto (c := fun _ => ε⁻¹) h.tiny.tendsto
  rw [map_zero] at this
  exact this

lemma map {g : E → F} (h : Sync ε c x y) (hc : ContDiffAt ℝ 1 g c) :
    Sync ε (g c) (g x) (g y) :=
  h.tends (f := g) hc.tendsCAt

/-- Residual test. Invert the map `id - f`, which has nonsingular
limiting derivative despite the projectivization in the application. -/
lemma solve_fixed [FiniteDimensional ℝ E] {f : Hy (E → E)} {g : E → E}
    (h : Sync ε c x (f x))
    (hc : TendsCAt 1 uf @f g c) (hi : ∀ v, fderiv ℝ g c v = v → v = 0)
    (hy : Near (𝓝 c) y) (he : Ev (f y = y)) :
    Sync ε c x y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ _
  have hd := contDiffAt_id.tendsCAt.sub hc
  obtain ⟨k, k₀, hk, hkf, hc₀, -⟩ := hd.exists_inverse le_rfl (by
    rw [fderiv_fun_sub differentiableAt_id (hc.contDiffAt.differentiableAt one_ne_zero), fderiv_id]
    refine ⟨(LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.toLinearMap
      (.id ℝ E - fderiv ℝ g c)) ?_).toContinuousLinearEquiv, rfl⟩
    rw [injective_iff_map_eq_zero]
    exact fun v hv => hi v (sub_eq_zero.mp hv).symm)
  have him : Sync ε (c - g c) (x - f x) (y - f y) :=
    ⟨hd.near h.left, hd.near hy, h.tiny.congr (he.mono fun eq => by rw [eq, sub_self, sub_zero])⟩
  have := (him.tends hk).congr (h.left.index_pair.ev hkf) (hy.index_pair.ev hkf)
  erw [hc₀.self_of_nhds] at this
  exact this

lemma of_dist (hε : Near (𝓝[>] 0) ε) (hb : Near (𝓝 0) b)
    (hy : Near (𝓝 c) y) (hd : Ev (dist x y ≤ ε * b)) :
    Sync ε c x y := by
  have hs := hε.of_within.mul hb
  rw [zero_mul] at hs
  refine ⟨near_via hy hs hd, hy, near_via (.const _) hb ?_⟩
  filter_upwards [hd, hε.mem_of_within] with i hd h
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (le_of_lt h),
    inv_mul_le_iff₀ h, ← dist_eq_norm]
  exact hd

lemma smaller (h : Sync ε c x y) (hp : Ev (0 < ε)) : Ev (dist x y < ε) := by
  filter_upwards [h.tiny.norm.ev_lt (.const 1) (by simp), hp] with i hd he
  rwa [norm_smul, norm_inv, Real.norm_of_nonneg he.le, inv_mul_lt_iff₀ he, mul_one,
    ← dist_eq_norm] at hd

end Sync

lemma pow_small {m : ℕ} (hb : Near (𝓝[>] 0) b) (hm : 0 < m) :
    Near (𝓝[>] 0) (b ^ m) := by
  have h := hb.of_within.pow m
  rw [zero_pow hm.ne'] at h
  exact h.within (hb.mem_of_within.mono fun h => pow_pos (show 0 < b from h) m)

lemma sync_pow {m n : ℕ} (hb : Near (𝓝[>] 0) b) (hm : 0 < m) (hn : m < n)
    (hy : Near (𝓝 c) y) (hd : Ev (dist x y ≤ b ^ n)) : Sync (b ^ m) c x y :=
  .of_dist (pow_small hb hm) (pow_small hb (Nat.sub_pos_of_lt hn)).of_within hy
    (hd.mono fun h => by rw [← pow_add, Nat.add_sub_of_le hn.le]; exact h)

end

/-! ## Red inertia from common-launch precision -/

def ribbon : Set (V 4) := {z | rad (sp z) ∈ Ioo 0.0995 0.104}
def inner : Set (V 4) := {z | rad (sp z) < 0.117}

lemma open_ribbon : IsOpen ribbon :=
  isOpen_Ioo.preimage (continuous_rad.comp continuous_sp)

lemma open_inner : IsOpen inner :=
  isOpen_Iio.preimage (continuous_rad.comp continuous_sp)

lemma ribbon_inner : ribbon ⊆ inner :=
  fun _ h => h.2.trans (by norm_num)

lemma inner_inside : inner ⊆ inside := fun _ h => inside_117 (le_of_lt h)

lemma inner_lane : inner ⊆ lane :=
  fun _ h => lt_trans (show rad (sp _) < 0.117 from h) (by norm_num)

section

variable [SiteCore] {φ : Farm} {R : ℝ} {s : Shell} (hs : Header φ R s)
include hs

lemma ribbon_band : ribbon ⊆ {z | rad (sp z) ∈ Ioo φ.rho 0.14} :=
  fun _ h => ⟨(hs.farm.rho_lt.trans (by norm_num)).trans h.1, h.2.trans (by norm_num)⟩

lemma ribbon_clean : ∀ z ∈ ribbon, s.fi =ᶠ[𝓝 z] s.i :=
  fun _ hz => (Shell.notMem_dirty.mp fun hd =>
    (ribbon_band hs hz).1.not_gt (hs.clean hd)).symm

variable [HeaderFace]

lemma periodic_red : Function.Periodic s.red s.P := by
  intro τ
  unfold Shell.red
  rw [hs.periodic_src]
  exact congrArg (fun h : Sheet => h.phase τ (s.src τ)) hs.setting.periodic.sheet

lemma ribbon_red (τ : ℝ) : tx τ (s.red τ).1 ∈ ribbon := by
  rw [ribbon, mem_ofPred, sp_tx, Shell.red, hs.setting.valid.rad_phase]
  exact hs.front.band _ _

lemma red_through (τ : ℝ) : Through s.i ribbon 0 (s.red 0) τ := by
  refine ⟨hs.lives_red .., fun u _ => ?_⟩
  change tx u (pRay s.i 0 (s.red 0) u).1 ∈ ribbon
  rw [hs.pRay_red]
  exact ribbon_red hs u

lemma fake_red (τ : ℝ) : pRay s.fi 0 (s.red 0) τ = s.red τ :=
  (congrArg normed ((red_through hs τ).congr (ribbon_clean hs)).2).trans (hs.pRay_red ..)

end

/-- Fold any time back onto the seed fundamental interval. -/
lemma fold_time {P : ℝ} (hp : 0 < P) (τ : Hy ℝ) :
    ∃ (n : Hy ℤ) (v : Hy ℝ) (u : ℝ), Near (𝓝 u) v ∧ Ev (τ = v + (n : ℤ) * P) := by
  obtain ⟨n, hn⟩ := ev_exists.mp (.of_forall (existsUnique_sub_zsmul_mem_Ico hp τ 0).exists)
  obtain ⟨u, -, h⟩ := isCompact_Icc.exists_near
    (x := τ - n • P) (hn.mono fun e => Ico_subset_Icc_self e)
  exact ⟨n, _, u, h, .of_forall (by intro; rw [zsmul_eq_mul, sub_add_cancel])⟩

section

variable [SiteCore] {φ : Farm} {R : ℝ} {s₀ : Shell} {s t : Hy Shell}

structure Tether (φ : Farm) (R : ℝ) (s₀ : Shell) (s : Hy Shell) : Prop where
  header : Ev (Header φ R s)
  same : Ev (s.P = s₀.P)
  near : Near (𝓝 (s₀.red 0)) (s.red 0)

lemma tether {c ci ce : Hy Corr} (h : HeaderLimit φ R s c ci ce s₀) :
    Tether φ R s₀ s :=
  ⟨h.header, h.same_P, (h.red 0 trivial).near (.const 0)⟩

variable [HeaderFace]

lemma Tether.periodic (h : Tether φ R s₀ s) :
    Ev (Function.Periodic s.red s₀.P) := by
  filter_upwards [h.header, h.same] with i hi he
  rw [← he]
  exact periodic_red hi

lemma Tether.seam (h : Tether φ R s₀ s) : Ev (s.red s₀.P = s.red 0) :=
  h.periodic.mono fun h => by simpa using h 0

/-- Given common-launch precision on red, read displacement by
testing at the known periodic orbit in this reference system. -/
lemma inertia [Frame.ReadingAPI] (h₀ : Header φ R s₀)
    (hs : Tether φ R s₀ s) (ht : Tether φ R s₀ t)
    (hc : ∀ u : ℝ, TendsCAt 1 uf (fun _ => inputs (pRay s.i))
      (inputs (pRay s₀.i)) (0, s₀.red 0, u))
    {ε : Hy ℝ}
    (ha : ∀ (u : ℝ) (v : Hy ℝ), Near (𝓝 u) v →
      Sync ε (s₀.red u) (t.red v) (pRay s.i 0 (t.red 0) v)) :
    ∀ (u : ℝ) (v : Hy ℝ), Near (𝓝 u) v → Sync ε (s₀.red u) (t.red v) (s.red v) := by
  have hi : Sync ε (s₀.red 0) (t.red 0) (s.red 0) := by
    have ha' := (ha _ _ (.const s₀.P)).congr ht.seam (Ev.of_forall rfl)
    rw [show s₀.red s₀.P = _ from by simpa using periodic_red h₀ 0] at ha'
    refine Sync.solve_fixed (f := fun e => pRay s.i 0 e s₀.P)
      (g := fun e => pRay s₀.i 0 e s₀.P) ha' ?_ ?_ hs.near ?_
    · have hin : ContDiffAt ℝ 1 (fun e => ((0 : ℝ), e, s₀.P)) (s₀.red 0) :=
        contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
      have := hin.tendsCAt.andThen (hc s₀.P)
      exact this
    · exact fun _ hv => h₀.frame_red.facts.hyperbolic hv
    · filter_upwards [hs.header, hs.seam] with i hi he using (hi.pRay_red ..).trans he
  intro u v hv
  apply (ha u v hv).trans
  have h := ((Sync.const (0 : ℝ)).prod (hi.prod (.same hv))).tends (hc u)
  rw [inputs, h₀.pRay_red] at h
  exact h.congr (.of_forall rfl) (hs.header.mono fun hi => hi.pRay_red 0 v)

end

/-! ## Comparing chamber rays at common launch -/

def stretch (a : RayData) : RayData :=
  (qTime a.1, resize a.1 a.2.1, qTime a.2.2)

lemma cd_resize : ContDiff ℝ 1 (fun z : ℝ × Phase => resize z.1 z.2) :=
  (contDiff_fst.neg.exp.smul contDiff_snd.fst).prodMk
    (contDiff_fst.exp.smul contDiff_snd.snd)

lemma cd_stretch : ContDiff ℝ 1 stretch :=
  (qTime_cd.comp contDiff_fst).prodMk
    ((cd_resize.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk
      (qTime_cd.comp contDiff_snd.snd))

section

variable [ChangeAPI] {W : Set (V 4)} {g : Fabric} {a : RayData}

lemma stretch_through (h : a ∈ throughSet (gi g) W) (hw : W ⊆ inside)
    (hg : Live g) : stretch a ∈ throughSet (met g) (ofI '' W) :=
  (through_resize hg hw).mpr h

lemma unstretch (hw : W ⊆ inside) (hg : Live g)
    (h : a ∈ throughSet (gi g) W) :
    resize (-a.2.2) (inputs (ray (met g)) (stretch a)) =
      inputs (ray (gi g)) a :=
  (congrArg (resize (-a.2.2)) (ray_resize hg hw h)).trans (resize_neg_cancel _ _)

variable {p : Hy RayData} {l r : Hy Fabric} {ε : Hy ℝ}

lemma resize_sync
    (hp : Near (𝓝 a) p) (hw : W ⊆ inside) (ha : a ∈ throughSet (gi g) W)
    (hg : Live g) (hl : Ev (Live l)) (hr : Ev (Live r))
    (hl' : Ev (p ∈ throughSet (gi l) W)) (hr' : Ev (p ∈ throughSet (gi r) W))
    (h : Sync ε (inputs (ray (met g)) (stretch a))
      (inputs (ray (met l)) (stretch p)) (inputs (ray (met r)) (stretch p))) :
    Sync ε (inputs (pRay (gi g)) a)
      (inputs (pRay (gi l)) p) (inputs (pRay (gi r)) p) := by
  have hb : Sync ε (inputs (ray (gi g)) a)
      (inputs (ray (gi l)) p) (inputs (ray (gi r)) p) := by
    have := ((Sync.same hp.snd.snd.neg).prod h).map cd_resize.contDiffAt
    rw [unstretch hw hg ha] at this
    apply this.congr
    · filter_upwards [hl, hl'] with i h h' using unstretch hw h h'
    · filter_upwards [hr, hr'] with i h h' using unstretch hw h h'
  have := hb.map (cd_normed (Through.lives ha).finish.2)
  exact this

end

lemma ev_through {G : Hy Met} {g : Met} {W : Set (V 4)}
    (h : Lite uf @G g W) {a : RayData} {p : Hy RayData}
    (ha : a ∈ throughSet g W) (hp : Near (𝓝 a) p) :
    Ev (p ∈ throughSet G W) :=
  hp.index_pair.ev (h.eventually_through ha)

section

variable [SiteCore] [HeaderFace] [HeaderWorld] [HeaderWeak] [ChangeAPI]
  {φ : Farm} {R : ℝ} {s₀ : Shell} {e₀ : Phase} {s t : Hy Shell}
  {b r L : Hy ℝ} {d : Hy Kit}
  (h : LensTrial φ R s₀ e₀ s t b r L d)
include h

/-- Weak-placement accuracy at a near-standard flight through
the ribbon, where we have definite clearance from the lens vertices. -/
lemma lens_precision {a : RayData} {p : Hy RayData}
    (ha : a ∈ throughSet s₀.i ribbon) (hp : Near (𝓝 a) p) :
    Sync r (inputs (pRay s₀.i) a)
      (inputs (pRay t.i) p) (inputs (pRay s.i) p) := by
  have hs := h.seed.strongLimit h.bg
  have ht := h.limit
  have hs' := hs.weak_i.toLite.mono open_ribbon (ribbon_band h.seed)
  have ht' := ht.weak_i.toLite.mono open_ribbon (ribbon_band h.seed)
  have hw := ribbon_inner.trans inner_inside
  refine resize_sync (l := t.g) (r := s.g) hp hw ha h.seed.live
    (ht.header.mono fun h => h.live) (hs.header.mono fun h => h.live)
    (ev_through ht' ha hp) (ev_through hs' ha hp) ?_
  obtain ⟨U, hu⟩ := h.area
  have hb := stretch_through ha hw h.seed.live
  have hc := hp.map_nhds cd_stretch.continuous.continuousAt
  have hb' : stretch a ∈ throughSet (met s₀.g) (U ∩ off 0.01) :=
    Through.mono hb (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hu.stage_i (hz.2.le.trans (by norm_num)),
        ofI_off (lt_trans (by norm_num) hz.1)⟩)
  have htest := hu.test_off h.bg_actual.toLite hb' hc
  have hbX : stretch a ∈ throughSet (met s₀.g) X :=
    Through.mono hb' fun _ h => hu.sub h.1
  have hn := (h.bg_actual.flow _ hbX).near hc
  apply Sync.of_dist h.r_small h.b_small.of_within hn
  filter_upwards [h.clear, htest] with i h hi using h _ hi

lemma lens_red [Frame.ReadingAPI] (τ : Hy ℝ) :
    Near (𝓝 0) (r⁻¹ • (t.red τ - s.red τ)) := by
  have h₀ := h.seed
  have hs := h₀.strongLimit h.bg
  have ht := tether h.limit
  have hi (u : ℝ) (v : Hy ℝ) (hv : Near (𝓝 u) v) :
      Sync r (s₀.red u) (t.red v) (s.red v) := by
    refine inertia h₀ (tether hs) ht ?_ ?_ u v hv
    · intro u
      have := hs.weak_i.proj (0, s₀.red 0, u)
        ((red_through h₀ u).mono (ribbon_band h₀))
      exact this
    · intro u v hv
      have := lens_precision h (a := (0, s₀.red 0, u)) (red_through h₀ u)
        ((Near.const 0).prodMk (ht.near.prodMk hv))
      rw [inputs, h₀.pRay_red] at this
      exact this.congr (ht.header.mono fun h => h.pRay_red 0 v) (.of_forall rfl)
  obtain ⟨n, v, u, hv, e⟩ := fold_time h₀.P_pos τ
  refine (hi u v hv).tiny.congr ?_
  filter_upwards [e, ht.periodic, (tether hs).periodic] with i e ht hs
  rw [e, ht.int_mul n, hs.int_mul n]

end

/-! ## Strong placement with disk motion -/

def film (g : Met) (a : RayData) : Phase × Mat 4 4 :=
  (inputs (ray g) a, inputs (Spin.par g) a)

/-- High precision on near-standard physical windows. -/
structure Photo (ε : Hy ℝ) (g : Met) (g' : Hy Met) : Prop where
  metric {z : V 4} {x y : Hy (V 4)} : z ∈ X → Sync ε z x y →
    Sync ε (g z) (g' x) (g y)
  take {a : RayData} {p q : Hy RayData} :
    a ∈ throughSet g (ofI '' inner) → Sync ε a p q →
    Sync ε (film g a) (film g' p) (film g q)

/-- The motion in a fixed smooth disk is read with first-order precision. -/
lemma disk_photo {s₀ : Shell} {s : Hy Shell} {b : Hy ℝ}
    (hd : OnDisk s₀ s b) (hs : Cyl.Good s₀.g)
    {m : ℕ} (hb : Near (𝓝[>] 0) b) (hm : 0 < m) (hm' : m < 950000) :
    Photo (b ^ m) (met s₀.g) (met s.g) := by
  obtain ⟨g, ⟨E, _, _, _, z, f, hz, hf, hc⟩, he, hd⟩ := hd
  obtain ⟨x, hd⟩ := ev_exists.mp hd
  have hx : Sync (b ^ m) 0 x 0 :=
    sync_pow hb hm hm' (.const _) (hd.mono fun h => (Real.dist_eq ..).le.trans <| by
      rw [sub_zero]; exact h.1)
  let G := fun z => met (f z)
  have he₀ : met s₀.g = G (z 0) :=
    congrArg met (he.symm.trans hf.self_of_nhds)
  have he' : Ev (G (z x) = met s.g) := by
    filter_upwards [hd, hx.left.ev hf] with i hi he
    exact congrArg met (he.symm.trans hi.2)
  have hG (w : V 4) (hw : w ∈ X) : FamilyAt 2 G (z 0, w) := by
    have hd : ContDiffAt ℝ 2 (fun y => G y.1 y.2) (z 0, w) :=
      EAlg.mat.contDiff.contDiffAt.comp _ ((hc w hw).of_le (by decide))
    have hs := hs w hw
    rw [he₀] at hs
    exact ⟨hd, hd.continuousAt.tendsto.eventually_sliced hs
      (.of_forall fun _ => met_symm _ _)⟩
  rw [he₀]
  constructor
  · intro w _ _ hw hy
    have := ((hx.map hz).prod hy).map ((hG w hw).cd.of_le (by decide))
    exact this.congr (he'.mono fun h => congrFun h _) (.of_forall rfl)
  · intro a p q ha hp
    have ha' : Through (G (z 0)) X a.1 a.2.1 a.2.2 :=
      Through.mono ha (by rintro _ ⟨w, -, rfl⟩; exact ofI_ne w)
    have hal : Along (G (z 0)) a.1 a.2.1 a.2.2 (fun w => FamilyAt 2 G (z 0, w)) :=
      fun _ hu => hG _ (ha'.mem _ hu)
    have hc := (Lives.cd_param ha'.lives le_rfl (by decide) hal).prodMk
      (Spin.cd_par_param ha'.lives le_rfl (by decide) hal)
    change ContDiffAt ℝ 1 (fun y => film (G y.1) y.2) (z 0, a) at hc
    have := ((hx.map hz).prod hp).map hc
    exact this.congr (he'.mono fun h => congrArg (film · p) h) (.of_forall rfl)

section
open Spin _root_.Matrix

lemma carried_col {g : Met} {s t : ℝ} {e : Phase} (h : Lives g s e t) (v : V 4) :
    Optic.carried g s e t (fun u => par g s e u *ᵥ v) := by
  intro u hu
  have := par_mulVec_deriv (h.sub hu) v
  rw [coeff, parCoeff_mulVec] at this
  exact this

lemma film_test {J Ph : ℕ} {B b r : ℝ} {d : Kit} {G F : Fabric} {H : Optic.Phases}
    (h : Optic.Power J Ph B b r d G F H) {a : RayData}
    (ha : Test d B (met d.g) a) :
    dist (film (met F) a) (film (met d.g) a) ≤ b ^ 1000000 := by
  obtain ⟨ht, hd⟩ := h.fake_ray _ _ _ ha.freq ha.through
  rw [Prod.dist_eq]
  refine max_le hd ?_
  rw [dist_eq_norm, Matrix.norm_le_iff (dist_nonneg.trans hd)]
  intro i j
  have hl := h.parallel _ _ _ ha.freq ha.through _ _
    (carried_col ht.lives (Pi.single j 1))
    (carried_col (Through.lives ha.through) (Pi.single j 1))
    (by rw [par_self, par_self])
  rw [par_self, one_mulVec, mulVec_single_one, mulVec_single_one,
    Pi.norm_single, norm_one, mul_one, dist_eq_norm] at hl
  exact (norm_le_pi_norm _ i).trans hl

end

section

variable [SiteCore] {φ : Farm} {R : ℝ} {s₀ : Shell} {e₀ : Phase} {s t : Hy Shell}
  {b r L : Hy ℝ} {d : Hy Kit}

/-- High precision by comparing first at common physical launch,
then using the disk motion comparison. -/
lemma power_photo (h : PowerTrial φ R s₀ e₀ s t b r L d)
    (hd : OnDisk s₀ s b) {m : ℕ} (hm : 0 < m) (hm' : m < 950000) :
    Photo (b ^ m) (met s₀.g) (met t.f) := by
  have disk := disk_photo hd h.seed.base.good h.b_small hm hm'
  have hm'' : m < 1000000 := hm'.trans (by decide)
  constructor
  · intro _ x _ hz hs
    have hc := disk.metric hz hs
    refine .trans (sync_pow h.b_small hm hm'' hc.left ?_) hc
    filter_upwards [hs.left.open isOpen_X hz, h.metric] with i hx hm using hm x hx
  · intro a p _ ha hs
    have hc := disk.take ha hs
    refine .trans (sync_pow h.b_small hm hm'' hc.left ?_) hc
    obtain ⟨U, hu⟩ := h.area
    have ha' : a ∈ throughSet (met s₀.g) U :=
      Through.mono ha (by
        rintro _ ⟨z, hz, rfl⟩
        exact hu.stage_i (le_trans (le_of_lt (show rad (sp z) < 0.117 from hz)) (by norm_num)))
    have htest := hu.test h.bg_actual.toLite ha' hs.left
    filter_upwards [htest, h.power, h.kit] with i ha hp hk
    obtain ⟨_, _, _, _, hp⟩ := hp
    rw [← hk.2.1] at ha ⊢
    exact film_test hp ha

end

/-! ## From the physical comparisons -/

section

variable [SiteCore]

/-- Interface between physical comparisons and chamber motion.
Here `s₀` is the disk seed and `t` is the shell after placement.
The exponent for `ε` can be chosen according to the estimate we need. -/
structure Snap (φ : Farm) (R : ℝ) (s₀ : Shell) (t : Hy Shell) (ε : Hy ℝ) : Prop where
  seed : Header φ R s₀
  clean : s₀.g = s₀.f
  echo : Ev (Echo s₀.p t.f)
  link : Tether φ R s₀ t
  lite : Lite uf (fun _ => t.fi) s₀.i lane
  photo : Photo ε (met s₀.g) (met t.f)

namespace Snap

variable {φ : Farm} {R : ℝ} {s₀ : Shell} {t : Hy Shell} {ε : Hy ℝ}
  (h : Snap φ R s₀ t ε)
include h

lemma inner_through {a : RayData} {p : Hy RayData}
    (ha : a ∈ throughSet s₀.i inner) (hp : Near (𝓝 a) p) :
    Ev (p ∈ throughSet t.fi inner) :=
  ev_through (h.lite.mono open_inner inner_lane) ha hp

lemma metric {z : V 4} {x y : Hy (V 4)} (hs : Sync ε z x y) :
    Sync ε (s₀.i z) (t.fi x) (s₀.i y) := by
  have hh := hs.map ((contDiff_frame .i).of_le (by decide)).contDiffAt
  have hg := h.photo.metric (ofI_ne z)
    (hs.map (contDiff_ofI.of_le (by decide)).contDiffAt)
  have := (hg.prod hh).map (contDiffAt_fst.pull contDiffAt_snd)
  exact this

variable [HeaderWorld] [ChangeAPI]

lemma inner_precision {a : RayData} {p : Hy RayData}
    (ha : a ∈ throughSet s₀.i inner) (hp : Near (𝓝 a) p) :
    Sync ε (inputs (pRay s₀.i) a) (inputs (pRay t.fi) p) (inputs (pRay s₀.i) p) := by
  refine resize_sync (l := t.f) (r := s₀.g) hp inner_inside ha h.seed.live
    (h.link.header.mono fun h => h.live_f) (.of_forall h.seed.live)
    (h.inner_through ha hp) (hp.ev (Through.eventually ha open_inner)) ?_
  have := (h.photo.take (stretch_through ha inner_inside h.seed.live)
    ((Sync.same hp).map cd_stretch.contDiffAt)).map contDiffAt_fst
  exact this

variable [HeaderFace] [Frame.ReadingAPI]

lemma red {u : ℝ} {v : Hy ℝ} (hv : Near (𝓝 u) v) :
    Sync ε (s₀.red u) (t.red v) (s₀.red v) := by
  refine inertia (s := s₀) h.seed ⟨.of_forall h.seed, .of_forall rfl, .const _⟩ h.link
    (fun u => (h.seed.lives_red 0 u).p_cd1.tendsCAt) ?_ u v hv
  intro u v hv
  have := h.inner_precision ((red_through h.seed u).mono ribbon_inner)
    ((Near.const 0).prodMk (h.link.near.prodMk hv))
  rw [inputs, h.seed.pRay_red] at this
  exact this.congr (h.link.header.mono fun h => fake_red h v) (.of_forall rfl)

lemma red_metric {u : ℝ} {v : Hy ℝ} (hv : Near (𝓝 u) v) :
    Sync ε (redMetric s₀ u) (redMetric t v) (redMetric s₀ v) := by
  have hx := (h.red hv).map contDiffAt_fst
  have := h.metric (((Sync.same hv).prod hx).map (txCLE 3).contDiff.contDiffAt)
  exact this.congr
    (h.link.header.mono fun h => (ribbon_clean h _ (ribbon_red h v)).self_of_nhds)
    (.of_forall rfl)

end Snap

end

/-! ## Screen transport -/

section
open Spin _root_.Matrix

lemma sent_inside {z : V 4} (hz : z ∈ inside) (G : Mat 4 4) (p : V 3)
    {e : Pair} (he : ∀ i, e i 0 = 0) :
    sent G p ((atlas .i).frame z) e = e := by
  funext i
  change Spin.proj G p (Cyl.frame .i z *ᵥ e i) = _
  have : Cyl.frame .i z *ᵥ e i = e i := by
    rw [inside_frame hz, he, zero_smul, sub_zero, ← he i, tx_sp]
  rw [this]
  exact proj_eq G p (he i)

lemma Photo.moved {ε : Hy ℝ} {g : Met} {g' : Hy Met}
    (h : Photo ε g g') {a : RayData} {p q : Hy RayData}
    (ha : a ∈ throughSet g (ofI '' inner)) (hp : Sync ε a p q)
    {e : Pair} {u v : Hy Pair} (he : Sync ε e u v) :
    Sync ε (inputs (Spin.moved g) a e) (inputs (Spin.moved g') p u)
      (inputs (Spin.moved g) q v) := by
  have hh := h.take ha hp
  have hu := hp.map contDiffAt_snd.snd
  have hz := (hu.prod (hh.map contDiffAt_fst.fst)).map (txCLE 3).contDiff.contDiffAt
  have hz0 : event g a.1 a.2.1 a.2.2 ∈ X := by
    obtain ⟨z, _, he⟩ := Through.mem ha _ right_mem_uIcc
    exact he.symm.trans_ne (ofI_ne z)
  have hq := (h.metric hz0 hz).prod ((hh.map contDiffAt_fst.snd).prod
    ((hh.map contDiffAt_snd).prod he))
  have hl := (Through.lives ha).finish
  have hb : Spin.Beam (g (event g a.1 a.2.1 a.2.2)) (film g a).1.2 :=
    ⟨hl.1.sliced, hl.2⟩
  have := hq.map (hb.cd_sent _ _)
  exact this

variable [CurvatureAPI] [ConformalAPI] [ChangeAPI]

/-- In the inner chamber the conformal change maps a screen vector
to itself. Thus screen motion computed in either coordinate system
is identical as a pair of vectors. -/
lemma moved_resize {g : Fabric} {a : RayData} (hg : Live g)
    (ha : a ∈ throughSet (gi g) inside) {e : Pair}
    (he : ∀ i, Spin.Trans a.2.1.2 (e i)) :
    inputs (moved (met g)) (stretch a) e = inputs (moved (gi g)) a e := by
  have hs := Through.start ha
  have ht := Through.mem ha _ right_mem_uIcc
  have he' : ∀ i, moved (gi g) a.1 a.2.1 a.2.2 e i 0 = 0 :=
    fun i => (move_trans (Through.lives ha) (he i)).time
  have hh := Through.moved_map ha (fun _ hz => inside_at hg hz) he
  dsimp only [event] at hh
  rw [inside_time hs, inside_time ht, tx_zero, tx_zero, inside_phase hg hs,
    sent_inside hs _ _ (fun i => (he i).time),
    sent_inside ht _ _ he'] at hh
  exact hh

variable [SiteCore] [HeaderFace] [HeaderWorld] {φ : Farm} {R : ℝ}

lemma moved_red {s : Shell} (h : Header φ R s) {e : Pair} (he : redScreen s e)
    (v : ℝ) :
    inputs (moved (met s.f)) (stretch (0, s.red 0, v)) e = carryRed s v e := by
  have ha := red_through h v
  have hb := (ha.congr (ribbon_clean h)).1
  have hei := moved_resize (a := (0, s.red 0, v)) h.live_f
    (hb.mono (ribbon_inner.trans inner_inside)) he.trans
  exact hei.trans (congrFun (moved_congr ha (ribbon_clean h)) e)

lemma Snap.moved [Frame.ReadingAPI] {ε : Hy ℝ} {s₀ : Shell} {t : Hy Shell}
    (h : Snap φ R s₀ t ε) (hp : Ev (0 < ε))
    {e : Pair} {x y : Hy Pair} (he : Sync ε e x y)
    (hx : Ev (redScreen t x)) (hy : Ev (redScreen s₀ y))
    {u : ℝ} {v : Hy ℝ} (hv : Near (𝓝 u) v) :
    Ev (dist (carryRed t v x) (carryRed s₀ v y) ≤ ε) := by
  have ha : (0, s₀.red 0, u) ∈ throughSet s₀.i inner :=
    (red_through h.seed _).mono ribbon_inner
  have hs := (Sync.const (0 : ℝ)).prod ((h.red (.const 0)).prod (.same hv))
  have hh := h.photo.moved (stretch_through ha inner_inside h.seed.live)
    (hs.map cd_stretch.contDiffAt) he
  filter_upwards [hh.smaller hp, h.link.header, hx, hy] with i hi ht hx hy
  rw [h.clean, moved_red ht hx, moved_red h.seed hy] at hi
  exact hi.le

end

open Spin in
lemma shadow_screen {G : Mat 4 4} {p : V 3} (hp : p ≠ 0)
    {e : Hy Pair} (he : Ev (Screen G p e)) :
    ∃ d : Pair, Near (𝓝 d) e := by
  obtain ⟨b, hb⟩ : ∃ b, Screen G p b := ev_const.mp (he.mono fun h => ⟨_, h⟩)
  have (i : Fin 2) : ∃ x, Near (𝓝 x) (e i) := by
    have hn : Ev (‖coord G b (e i)‖ ≤ 1) := he.mono fun h => by
      apply le_of_sq_le_sq _ zero_le_one
      rw [hb.norm_coord_sq hp (h.trans i), h.gram, ite_eq_left rfl, one_pow]
    obtain ⟨z, hz⟩ := exists_near_of_norm_le hn
    have := ((Near.const b).prodMk hz).map_nhds (contDiff_vec (m := 0)).continuous.continuousAt
    exact ⟨_, this.congr (he.mono fun h => hb.vec_coord hp (h.trans i))⟩
  choose x hx using this
  exact ⟨x, near_pi.mpr hx⟩

/-! ## Uniform versions -/

/-- A bounded-window ray has a limiting flight in the slightly larger
inner domain. -/
lemma flight_shadow {g : Met} (hr : ∀ z ∈ lane, Regular g z)
    {u v : Hy ℝ} {τ : ℝ} {e : Hy Phase}
    (hu : Near (𝓝 τ) u) (hv : Ev (|v - u| ≤ 1))
    (he : Ev (rad e.2 = 1))
    (hf : Ev (Through g (shell 0 0.112) u e v)) :
    ∃ a : RayData, a ∈ throughSet g inner ∧ Near (𝓝 a) (u, e, v) := by
  obtain ⟨p, hp, hep⟩ := (isCompact_rad_eq _).exists_near (x := e.2) he
  obtain ⟨x, -, hex⟩ := (isCompact_rad_le 0.112).exists_near (x := e.1)
    (hf.mono fun h => by simpa only [mem_ofPred, sp_tx] using h.start.2)
  obtain ⟨w, hw⟩ := exists_near_of_norm_le (x := v - u) hv
  have hw : Near (𝓝 (w + τ)) v := (hw.add hu).congr (.of_forall (sub_add_cancel _ _))
  obtain ⟨c, hc, hu'⟩ := hu.bounded
  obtain ⟨d, hd, hv'⟩ := hw.bounded
  let I := Icc (-(c + d)) (c + d)
  let K := (txCLE 3) '' (I ×ˢ {x | rad x ≤ 0.112})
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_rad_le _)).image (txCLE 3).continuous
  have hk : K ⊆ inner := by
    rintro _ ⟨⟨a, b⟩, hb, rfl⟩
    change rad (sp (tx a b)) < _
    rw [sp_tx]
    exact lt_of_le_of_lt hb.2 (by norm_num)
  have hf' : Ev (Through g K u e v) := by
    filter_upwards [hf, hu', hv'] with i h hu hv
    have hI : uIcc u v ⊆ I := uIcc_subset_Icc
      (abs_le.mp (le_trans hu.le (le_add_of_nonneg_right hd.le)))
      (abs_le.mp (le_trans hv.le (le_add_of_nonneg_left hc.le)))
    refine ⟨h.lives, fun t ht => ⟨⟨t, _⟩, ⟨hI ht, ?_⟩, rfl⟩⟩
    simpa only [mem_ofPred, sp_tx] using (h.mem _ ht).2
  have hn : Near (𝓝 (x, p)) e := hex.prodMk hep
  have hl := (lite_self open_lane hr).through_upper (Ki := fun _ => K) hK
    (hk.trans inner_lane) (fun _ hz => tendsto_snd (hK.isClosed.isOpen_compl.mem_nhds hz))
    hu.tendsto hn.tendsto hw.tendsto
    (rad_pos_iff.mp (show 0 < rad p by rw [show rad p = 1 from hp]; exact zero_lt_one))
    hf'.frequently
  exact ⟨_, hl.mono hk, hu.prodMk (hn.prodMk hw)⟩

lemma periodic_redMetric [SiteCore] [HeaderFace] {φ : Farm} {R : ℝ} {s : Shell}
    (hs : Header φ R s) : Function.Periodic (redMetric s) s.P := by
  intro τ
  unfold redMetric
  rw [periodic_red hs]
  have h : Bichar.shift s.P s.i = s.i := by
    have hh : Bichar.shift (((1 : ℤ) : ℝ) * s.P) s.i = s.i := shift_chamber hs.echo .i 1
    simpa only [Int.cast_one, one_mul] using hh
  simpa only [Bichar.shift, ← tx_add, add_zero] using congrFun h (tx τ (s.red τ).1)

namespace Snap

variable [SiteCore] {φ : Farm} {R : ℝ} {s₀ : Shell} {t : Hy Shell}
  {ε : Hy ℝ} (h : Snap φ R s₀ t ε) (hp : Ev (0 < ε))
include h hp

lemma uniform_physical :
    Ev (∀ x ∈ X, dist (met t.f x) (met s₀.f x) < ε) := by
  rw [← h.clean, ev_forall]
  intro x
  rw [ev_imp]
  intro hx
  obtain ⟨n, hn⟩ := ev_exists.mp (hx.mono fun h' =>
    exists_dy_mem_band h' 0 (Int.natCast_pos.mpr h.seed.p_pos))
  obtain ⟨z, hz, hy⟩ := (isCompact_band ..).exists_near
    (x := dy (n * s₀.p) x) hn
  have hh := h.photo.metric hz.1 (.same hy)
  filter_upwards [hh.smaller hp, h.echo] with i hi ht
  rwa [met, met, ht.int_mul, h.seed.echo.int_mul] at hi

omit h hp in
lemma i_shift (hs : Header φ R s₀) (n : ℤ) :
    Bichar.shift (n * s₀.P) s₀.i = s₀.i :=
  shift_chamber hs.echo .i n

omit hp in
lemma fi_shift (n : Hy ℤ) : Ev (Bichar.shift (n * s₀.P) t.fi = t.fi) :=
  h.echo.mono fun he => shift_chamber he .i n

omit hp in
lemma clean_i : s₀.i = s₀.fi := congrArg gi h.clean

lemma uniform_metric :
    Ev (∀ x, rad (sp x) ≤ 0.14 → dist (t.fi x) (s₀.fi x) < ε) := by
  rw [← h.clean_i, ev_forall]
  intro x
  rw [ev_imp]
  intro hx
  obtain ⟨n, v, _, hv, e⟩ := fold_time h.seed.P_pos (x 0)
  obtain ⟨_, -, hz⟩ := (isCompact_rad_le _).exists_near (x := sp x) hx
  have hy := (hv.prodMk hz).map_nhds (txCLE 3).continuous.continuousAt
  have hh := h.metric (.same hy)
  filter_upwards [e, hh.smaller hp, h.fi_shift n] with i e hh ht
  suffices dist ((Bichar.shift (n * s₀.P) t.fi) (tx v (sp x)))
      ((Bichar.shift (n * s₀.P) s₀.i) (tx v (sp x))) < ε by
    simpa only [Bichar.shift, ← tx_add, add_zero, ← e, tx_sp] using this
  rw [ht, i_shift h.seed]
  exact hh

variable [HeaderWorld] [ChangeAPI]

lemma uniform_ray :
    Ev (∀ τ e u, rad e.2 = 1 → |u - τ| ≤ 1 →
      Through s₀.fi (shell 0 0.112) τ e u →
      Lives t.fi τ e u ∧ dist (pRay t.fi τ e u) (pRay s₀.fi τ e u) < ε) := by
  rw [← h.clean_i, ev_forall]
  intro τ
  rw [ev_forall]; intro e
  rw [ev_forall]; intro u
  rw [ev_imp, ev_imp, ev_imp]; intro he hu hf
  obtain ⟨n, v, _, hv, ev⟩ := fold_time h.seed.P_pos τ
  let w : Hy ℝ := u - n * s₀.P
  have ew : Ev (u = w + n * s₀.P) := .of_forall (sub_add_cancel _ _).symm
  refine (flight_shadow (regular_i h.seed) (v := w) hv ?_ he ?_).elim ?_
  · filter_upwards [hu, ev, ew] with i hu ev ew
    rwa [ev, ew, add_sub_add_right_eq_sub] at hu
  · filter_upwards [hf, ev, ew] with i hf ev ew
    rw [ev, ew] at hf
    rw [← i_shift h.seed n]
    exact (through_shift _ (by simp [shell, sp_add])).mpr hf
  · rintro a ⟨ha, hs⟩
    filter_upwards [ev, ew, h.fi_shift n, h.inner_through ha hs,
      (h.inner_precision ha hs).smaller hp] with i ev ew ht hf hd
    rw [ev, ew, ← lives_shift, ← pRay_shift, ← pRay_shift, i_shift h.seed, ht]
    exact ⟨Through.lives hf, hd⟩

variable [HeaderFace] [Frame.ReadingAPI]

lemma uniform_red :
    Ev (∀ τ, dist (t.red τ) (s₀.red τ) ≤ ε ∧
      dist (redMetric t τ) (redMetric s₀ τ) ≤ ε) := by
  rw [ev_forall]; intro τ
  obtain ⟨n, v, _, hv, e⟩ := fold_time h.seed.P_pos τ
  filter_upwards [e, (h.red hv).smaller hp, (h.red_metric hv).smaller hp,
    h.link.header, h.link.same] with i e hr hm ht he
  rw [e, (periodic_red h.seed).int_mul n, (periodic_redMetric h.seed).int_mul n, ← he,
    (periodic_red ht).int_mul n, (periodic_redMetric ht).int_mul n]
  exact ⟨hr.le, hm.le⟩

end Snap

/-! ## Package -/

section

variable [SiteCore] [HeaderFace] [HeaderWorld] [HeaderWeak]
  {φ : Farm} {R : ℝ} {s₀ : Shell} {e₀ : Phase} {s t : Hy Shell}
  {b r L : Hy ℝ} {d : Hy Kit}

lemma power_snap (h : PowerTrial φ R s₀ e₀ s t b r L d) (hd : OnDisk s₀ s b)
    (m : ℕ) (hm : m ∈ Ioo 0 950000) :
    Snap φ R s₀ t (b ^ m) := by
  obtain ⟨_, hh⟩ := h.limit
  refine ⟨h.seed, h.clean₀, ?_, tether hh, ?_, power_photo h hd hm.1 hm.2⟩
  · filter_upwards [hh.header, h.same] with i hi he; rw [← he]; exact hi.echo_f
  · rw [show s₀.i = s₀.fi from congrArg gi h.clean₀]
    exact hh.weak_fi.toLite

variable [Frame.ReadingAPI] [ChangeAPI] [CurvatureAPI] [ConformalAPI]

lemma ballist (h : PowerTrial φ R s₀ e₀ s t b r L d) (hd : OnDisk s₀ s b) :
    Ev (Ballist s₀ t b) := by
  have snap := power_snap h hd 900000 ⟨by decide, by decide⟩
  have pos (j : ℕ) : Ev (0 < b ^ j) :=
    h.b_small.mem_of_within.mono fun h => pow_pos h j
  have red := (power_snap h hd 7000 ⟨by decide, by decide⟩).uniform_red (pos _)
  have moved : Ev (∀ y x, redScreen s₀ y → redScreen t x → dist x y ≤ b ^ 6900 →
      ∀ v ∈ Icc 0 t.P, dist (carryRed t v x) (carryRed s₀ v y) ≤ b ^ 6500) := by
    rw [ev_forall]; intro y
    rw [ev_forall]; intro x
    rw [ev_imp, ev_imp, ev_imp, ev_forall]
    intro hy hx hxy v
    rw [ev_imp]
    intro hv
    obtain ⟨e, he⟩ := shadow_screen (h.seed.lives_red 0 0).start.2 hy
    have hv' : Ev (v ∈ Icc 0 s₀.P) := by
      filter_upwards [snap.link.same, hv] with i hs hv; rwa [← hs]
    obtain ⟨_, -, hv⟩ := isCompact_Icc.exists_near hv'
    exact (power_snap h hd 6500 ⟨by decide, by decide⟩).moved (pos _)
      (sync_pow h.b_small (by decide) (n := 6900) (by decide) he hxy) hx hy hv
  filter_upwards [snap.uniform_physical (pos _), snap.uniform_metric (pos _),
    snap.uniform_ray (pos _), red, moved] with i hp hm hr hw hh
  exact ⟨hp, hm, hr, fun τ => (hw τ).1, fun τ => (hw τ).2, hh⟩

end

public theorem makePayloadAPI [SiteCore] [HeaderFace] [HeaderWorld] [HeaderWeak]
    [Pin.RootsAPI] [Pin.DeviceAPI] [Frame.ReadingAPI] [ChangeAPI]
    [CurvatureAPI] [ConformalAPI] :
    PayloadAPI where
  strong h := ⟨h.limit, h.pin, ballist h⟩
  weak h := ⟨h.limit, h.lite_i, h.tends_i, h.pin, lens_red h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Flight.makePayloadAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight
