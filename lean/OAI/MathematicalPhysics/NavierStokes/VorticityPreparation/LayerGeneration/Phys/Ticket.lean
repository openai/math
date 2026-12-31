module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Entrance
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Cube
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.PurifyLaw


open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric Filter _root_.MeasureTheory
open scoped ContDiff Topology FastVector Analysis.Calculus.JetBounds.FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys
open scoped Mint
open Chamber Purify Purify.Executive Bleaching

section launch
/-! ## Launch

Separate the two site banks at start, read memory into the appropriate
passenger, and estimate the complex stack at the initial slice.
-/

variable {d : Rigging} {p : TierBudgets} {x y : R3}

lemma spec_remote (hd : d.OK)
    {t} (ht : t ∈ Icc start release) (hy : ‖y‖ ≤ d.p.tierBudget 45000) :
    d.sfire t y ≤ 0 := by
  by_contra! h
  obtain ⟨x, hx⟩ := hd.chartSpec.fire_label h
  have hb := ball_subset_perBox d.L (mem_ball_zero_iff.mpr
    (show ‖y‖ < d.L / 2 by payfund [hd.length_lower, hy]))
  obtain ⟨hx', e⟩ := (hd.chartSpec.fits.labelAt_of_mem
    ⟨ht.1, ht.2.trans hd.rf⟩ hb).mp hx
  have a := (abs_le.mp (hd.stored t ht x hx')).1
  rw [← e] at a
  linarith only [a, show ‖y‖ + d.p.tierBudget 36000 < d.p.storage by payfund [hy]]

lemma hb_pos (p : TierBudgets) (b : Store) : 0 < p.hb b := by
  cases b <;> payfund []

lemma box_cube {L} (hy : y ∈ perBox L) : y ∈ cube 0 L := by
  intro i
  simpa [neg_div] using Ico_subset_Icc_self (hy i)

lemma site_near (hx : x ∈ p.sites .data) (hy : y ∈ cube x (p.pitch .data)) :
    ‖y‖ ≤ p.tierBudget 45000 := by
  have h := norm_sub_of_mem_cube (p.cube_sites_subset _ x hx hy)
  rw [TierBudgets.depot, sub_zero] at h
  exact h.trans (by payfund [])

namespace Tour
variable {k : ℕ} (w : Tour d k)

/-- Data sites in normalized coordinates (active cell set at the start). -/
def pad := initialSites d.p d.port w.K
/-- Cartesian screen with scale `h`. -/
def mat := cart d.p w.z.h

lemma pitch : w.z.h = d.h := w.license.pitch
lemma mat_label (x) : w.mat.label x = d.h • x := congrArg (· • x) w.pitch

lemma site_pad (hx : x ∈ w.D.enabled .data) (hy : y ∈ cube x (d.p.pitch .data)) :
    ‖y‖ ≤ d.p.tierBudget 45000 ∧ y ∈ w.mat.label '' w.pad := by
  have hh : 0 < d.h := by payfund [w.ok.pitch]
  rw [w.license.data] at hx
  refine ⟨site_near hx.1 hy, d.h⁻¹ • y, ?_, by rw [mat_label, smul_inv_smul₀ hh.ne']⟩
  obtain ⟨z, hz, dz⟩ := hx.2
  refine mem_thickening_iff.mpr ⟨z, hz, (dist_triangle _ (d.h⁻¹ • x) z).trans_lt ?_⟩
  change dist (d.h⁻¹ • x) z ≤ _ at dz
  rw [dist_eq_norm, ← smul_sub, norm_smul]
  payfund [dz, norm_sub_of_mem_cube hy, w.ok.pitch]

/-- Above an enabled site. -/
def site (b : Store) (y : R3) :=
  ∃ x ∈ w.D.enabled b, y ∈ cube x (d.p.pitch b)

lemma sites (h : y ∈ w.D.inside d.p) : w.site .data y ∨ w.site .spectator y := by
  obtain ⟨b, x, hx, hy⟩ := h
  have hs : w.site b y := by
    refine ⟨x, hx, mem_cube_iff.mpr (fun i => ?_)⟩
    linarith [hy i, abs_nonneg (y i - x i)]
  cases b
  · exact .inl hs
  · exact .inr hs

variable {u : ℝ}

lemma price_site (hu : |u| ≤ 1) {b : Store} (hy : w.site b y) :
    Price (w.s.pt u).m y (d.p.Tb b ^ 130 * d.p.strength b)
      (d.p.Tb b ^ 130 * d.p.strength b / d.p.hb b) := by
  obtain ⟨x, hx, hy⟩ := hy
  obtain ⟨hm, hw⟩ := max_le_iff.mp ((w.input hu).read.size b x hx y hy)
  exact ⟨hm, (le_div_iff₀' (hb_pos d.p b)).mpr hw⟩

variable {K : Type} [RCLike K] {z : K}

lemma root_price (hz : ‖z‖ ≤ 1) {A B} (h : ∀ u : ℝ, |u| ≤ 1 → Price (w.s.pt u).m y A B) :
    Price (w.root z).f y (3 * A) (3 * B) :=
  Price.tint hz (h _ (by norm_num)) (h _ (by norm_num))
    (w.seed_real_band (by norm_num)).diff (w.seed_real_band (by norm_num)).diff

lemma root_site (hz : ‖z‖ ≤ 1) {b : Store} (hy : w.site b y) :
    Price (w.root z).f y (3 * (d.p.Tb b ^ 130 * d.p.strength b))
      (3 * (d.p.Tb b ^ 130 * d.p.strength b / d.p.hb b)) :=
  w.root_price hz fun _ hu => w.price_site hu hy

/-- Error scale for the negligible off-site tails. -/
abbrev mist (d : Rigging) := (d.p.bond 19500)⁻¹

lemma root_off (hz : ‖z‖ ≤ 1) (hy : y ∈ perBox d.L) (hx : y ∉ w.D.inside d.p) :
    Price (w.root z).new y (mist d) (mist d) ∧ Price (w.root z).main y (mist d) (mist d) := by
  have price (u : ℝ) (hu : |u| ≤ 1) : Price (w.s.pt u).m y (d.p.bond 20000)⁻¹ (d.p.bond 20000)⁻¹ :=
    max_le_iff.mp ((w.input hu).read.quiet y (box_cube hy) hx)
  obtain ⟨hn, hm⟩ := (w.root_good hz).small (w.root_price hz price)
  refine ⟨hn.relax ?_ ?_, hm.relax ?_ ?_⟩ <;> payfund []

lemma spec_cut (h : w.site .spectator y) :
    Flap.iris d =ᶠ[𝓝 y] 1 := by
  obtain ⟨x, hx, hy⟩ := h
  rw [w.license.spectator] at hx
  exact (Flap.iris_exact w.ok).2 (w.license.ripple.samples.hot x hx y hy)

include w
lemma near_keep (h : ‖y‖ ≤ d.p.tierBudget 45000) :
    Flap.iris d =ᶠ[𝓝 y] 0 :=
  (Flap.iris_exact w.ok).1
    ((spec_remote w.ok ⟨le_rfl, before⟩ h).trans (by norm_num))

lemma data_keep (h : w.site .data y) :
    Flap.iris d =ᶠ[𝓝 y] 0 ∧ y ∈ w.mat.label '' w.pad := by
  obtain ⟨x, hx, hy⟩ := h
  exact (w.site_pad hx hy).imp_left (w.near_keep ·)

lemma spectator_off (hz : ‖z‖ ≤ 1) (hy : y ∈ perBox d.L) (hx : ¬ w.site .spectator y) :
    Price (w.root z).new y (mist d) (mist d) := by
  by_cases h : y ∈ w.D.inside d.p
  · have hg := (w.data_keep ((w.sites h).resolve_right hx)).1
    exact (Price.zero.congr ((w.root z).keep hg).1).relax (by pay []) (by pay [])
  · exact (w.root_off hz hy h).1

lemma data_off (hz : ‖z‖ ≤ 1) (hy : y ∈ perBox d.L) (hx : ¬ w.site .data y) :
    Price (w.root z).main y (mist d) (mist d) := by
  by_cases h : y ∈ w.D.inside d.p
  · have hg := w.spec_cut ((w.sites h).resolve_left hx)
    exact (Price.zero.congr ((w.root z).cut hg).2).relax (by pay []) (by pay [])
  · exact (w.root_off hz hy h).2

lemma origin (hz : ‖z‖ ≤ 1) : Origin d (w.pre z).S := by
  constructor
  · intro x
    rw [Cargo.Box, Gale.initS, Gale.wS]
    refine (w.root_good hz).new.price (by tierfee) (fun y hy => ?_) x
    by_cases h : w.site .spectator y
    · exact ((w.root_site hz h).congr ((w.root z).cut (w.spec_cut h)).1).relax
        (by payfund []) (by payfund [])
    · exact (w.spectator_off hz hy h).relax (by payfund []) (by payfund [])
  · intro x hx
    rw [Cargo.Box, Gale.initS, Gale.wS]
    exact Price.zero.congr ((w.root z).keep ((Flap.iris_exact w.ok).1 hx)).1

/-- The initial spectator field reads spectator samples with the promised suppression. -/
lemma read (hu : |u| ≤ 1) : w.r.Reads d (w.root u).new := by
  have eq : (w.root u).f = (w.s.pt u).m := w.seed_real u
  have on (x) (hx : x ∈ w.D.enabled .spectator) : EqOn (w.root u).new (w.s.pt u).m
      (Ripple.siteCube d x) := by
    rw [← eq]
    exact fun _ hy => ((w.root u).cut (w.spec_cut ⟨x, hx, hy⟩)).1.eq_of_nhds
  constructor
  · exact ((w.root_good hu).new.slice (mem_univ 0)).smooth.continuous
  · intro x hx y hy
    rw [← w.license.spectator] at hx
    rw [on x hx hy]
    exact (w.price_site hu (b := .spectator) ⟨x, hx, hy⟩).1
  · intro x hx
    rw [← w.license.spectator] at hx
    unfold Ripple.siteCube
    rw [setIntegral_congr_fun (measurableSet_cube ..) (on x hx),
      ← w.license.sample (w.s.pt u).f]
    exact (w.input hu).read.mean _ x hx
  · intro y hy off
    refine (w.spectator_off hu hy ?_).1.trans (by payfund [])
    rintro ⟨x, hx, h⟩
    rw [w.license.spectator] at hx; exact off x hx h

omit w
end Tour

/-- Scalar frame `x ↦ h x`. -/
def flat (d : Rigging) : R3 → R3 := fun x => d.h • x

lemma Tour.mat_flat {k} (w : Tour d k) : w.mat.label = flat d := funext w.mat_label

lemma flat_jac (d : Rigging) (x : R3) : fderiv ℝ (flat d) x = d.h • (1 : Mat 3 3) :=
  (d.h • (1 : Mat 3 3)).fderiv

variable {K : Type} [RCLike K]

lemma flat_transp (d : Rigging) (x : R3) (v : V 3 K) :
    ofRealMat K (transp (fderiv ℝ (flat d) x)) v = d.h • v := by
  rw [flat_jac, transp_smul, transp_one, ofRealMat_smul, ofRealMat_one]
  rfl

lemma flat_w (d : Rigging) (x : R3) (v : V 3 K) :
    ofRealMat K (fderiv ℝ (flat d) x).inverse v = d.h⁻¹ • v := by
  rw [flat_jac, mat_inverse_smul, mat_inverse_one, ofRealMat_smul, ofRealMat_one]
  rfl

namespace Tour
variable {k : ℕ} (w : Tour d k) {z : K}

/-- Initial charge (cheaper than that accepted to play a loading card). -/
abbrev initial (p : TierBudgets) := p.E ^ (1.2 : ℝ)

lemma root_tray (hz : ‖z‖ ≤ 1) (x : R3) :
    Tray d (w.pre z).A start x (initial d.p) := by
  unfold Tray Cargo.Box initial
  rw [Gale.initA, w.pre_anchor hz]
  refine (w.root_good hz).main.price (by tierfee) (fun y hy => ?_) x
  by_cases h : w.site .data y
  · exact ((w.root_site hz h).congr ((w.root z).keep (w.data_keep h).1).2).relax
      (by payfund [w.ok.pitch]) (by payfund [w.ok.pitch])
  · exact (w.data_off hz hy h).relax (by payfund [w.ok.pitch]) (by payfund [w.ok.pitch])

lemma root_active (hz : ‖z‖ ≤ 1) :
    Active d (w.pre z).A start w.pad w.mat.label (initial d.p) (Taper.err d.p 0) where
  m x _ := by
    rw [w.mat_flat, flat_transp, norm_smul]
    payfund [(w.root_tray hz (flat d x)).1, w.ok.pitch]
  w x _ := by
    rw [w.mat_flat, flat_w, norm_smul]
    payfund [(w.root_tray hz (flat d x)).2, w.ok.pitch]
  tail x hx hoff := by
    rw [Cargo.Box, Gale.initA, w.pre_anchor hz]
    have he : mist d ≤ Taper.err d.p 0 := le_trans (by payfund []) Taper.err_floor
    exact (w.data_off hz hx (fun h => hoff (w.data_keep h).2)).relax he he

lemma root_ready [Stock d.p k K] [Chamber.ViscousTheory] (hz : ‖z‖ ≤ 1) :
    w.Ready z start := by
  have g := (w.pre_good hz).mono ⟨le_rfl, before⟩
  have low : ∀ t ∈ Icc start start, (w.pre z).Low t := by
    simp only [Icc_self, mem_singleton_iff, forall_eq]
    refine Gale.lowOfStack ⟨fun x => (w.root_tray hz x).relax
      (by payfund [w.ok.pitch]) (by payfund [w.ok.pitch]),
      fun x => ((w.origin hz).box x).relax (by payfund []) (by payfund []), ?_⟩
    intro x
    change (w.pre z).P.Box ..
    rw [Cargo.Box, Gale.initP, Gale.wP, show (w.pre z).pilot = 0 from rfl, curl_op.zero]
    simp
  exact ⟨g.openOfLow low, low⟩

/-- Under the sample hypothesis, the active flow reads the data at loading. -/
lemma loaded {u : ℝ} (hu : |u| ≤ 1) {f}
    (h : w.D.sample .data (w.s.pt u).f = dataSample d.p d.port f) :
    Loaded d.p d.port w.K f (w.mat.pair w.z Motion.refl (w.pre u).A.m start) := by
  refine ⟨d.L, w.D, _, _, by payfund [w.ok.length_lower], (w.input hu).read,
    by rw [w.license.spectator]; exact w.license.ripple.samples.sub, w.license.data, h, ?_⟩
  intro x hx
  change d.h * _ ≤ _ at hx
  have hk := w.near_keep (y := flat d x) (by
    rw [flat, norm_smul]; payfund [hx, w.ok.pitch])
  have eq : (w.pre u).A.m start (flat d x) = (w.s.pt u).m (flat d x) := by
    rw [Gale.initA, ← w.seed_real]
    exact ((w.root u).keep hk).2.eq_of_nhds
  change (w.s.pt u).m (flat d x) = (d.p.a * d.h ^ 2) •
    ((d.p.a * w.z.h ^ 3)⁻¹ •
      transp (fderiv ℝ w.mat.label x) ((w.pre u).A.m start (w.mat.label x)))
  rw [w.pitch, w.mat_flat, eq, ← ofRealMat_real (transp _), flat_transp, smul_smul, smul_smul]
  have hh : 0 < d.h := by payfund [w.ok.pitch]
  have ha : 0 < d.p.a := by payfund []
  rw [show d.p.a * d.h ^ 2 * (d.p.a * d.h ^ 3)⁻¹ * d.h = 1 by field_simp, one_smul]

end Tour
end launch

/-! ## Active cell frame changes and recovery -/

namespace Bleaching

variable {K : Type} [RCLike K] {d : Rigging}

lemma act_cost (B : Mat 3 3) (v : V 3 K) :
    ‖ofRealMat K B v‖ ≤ ‖B‖ * ‖v‖ := by
  simpa using (ofRealMat K B).le_opNorm v

lemma pull_cost (B : Mat 3 3) (v : V 3 K) :
    ‖ofRealMat K (transp B) v‖ ≤ ‖B‖ * ‖v‖ := by
  simpa using act_cost (transp B) v

/-- Covector frame change when the old Jacobian is invertible. -/
lemma pull_change (A B : Mat 3 3) (h : A.det ≠ 0) (v : V 3 K) :
    ‖ofRealMat K (transp B) v‖ ≤ ‖A.inverse * B‖ * ‖ofRealMat K (transp A) v‖ := by
  refine le_trans ?_ (pull_cost _ _)
  rw [← mul_apply_eq_comp, ← ofRealMat_mul, ← transp_mul, ← mul_assoc,
    mat_mul_inverse h, one_mul]

lemma push_change (A B : Mat 3 3) (h : A.det ≠ 0) (v : V 3 K) :
    ‖ofRealMat K B v‖ ≤ ‖B * A‖ * ‖ofRealMat K A.inverse v‖ := by
  refine le_trans ?_ (act_cost _ _)
  rw [← mul_apply_eq_comp, ← ofRealMat_mul, mul_assoc, mat_mul_inverse h, mul_one]

namespace Active

variable {t M N ε : ℝ} {A : Set R3} {f : R3 → R3}

lemma relax {g : Cargo K} {ε'} (h : Active d g t A f M ε) (hd : d.OK)
    (hm : M ≤ N) (he : ε ≤ ε') :
    Active d g t A f N ε' where
  m x hx := (h.m x hx).trans (mul_le_mul_of_nonneg_left hm (by payfund [hd.pitch]))
  w x hx := (h.w x hx).trans (mul_le_mul_of_nonneg_left hm (by payfund []))
  tail x hx h' := (h.tail x hx h').relax he he

/-- Change to the frame of a Cartesian stroke. -/
lemma handoff {g : Cargo K} {r : Slot d} (hr : r.Good) (hn : r.c.o ≠ .finish)
    (h : Active d g r.a A f M ε)
    (hh : Handoff d.p f A (r.place r.a) r.A)
    (hd : ∀ x ∈ A, (fderiv ℝ f x).det ≠ 0)
    (he : ε ≤ (d.p.bond 10000)⁻¹)
    (hm : 1 ≤ M) :
    Active d g r.a r.A (r.place r.a) (d.p.tierBudget 210000 * M) ε := by
  have move (y : R3) (hy : r.place r.a y ∈ f '' A) :
      ∃ x ∈ A, f x = r.place r.a y ∧
        ‖(fderiv ℝ f x).inverse * fderiv ℝ (r.place r.a) y‖ ≤ d.p.tierBudget 210000 ∧
        ‖(fderiv ℝ (r.place r.a) y).inverse * fderiv ℝ f x‖ ≤ d.p.tierBudget 210000 := by
    obtain ⟨x, hx, e⟩ := hy
    obtain ⟨z, _, ez, g⟩ := hh x hx
    obtain rfl := hr.inj hn _ (e.symm.trans ez)
    exact ⟨x, hx, e, g⟩
  constructor
  · intro y hy
    by_cases h0 : r.place r.a y ∈ f '' A
    · obtain ⟨x, hx, e, q, _⟩ := move y h0
      rw [← e]
      apply (pull_change _ _ (hd x hx) _).trans
      payfund [q, h.m x hx, hm, hr.ok.pitch]
    · have hs := hr.inside hy
      apply (pull_cost ..).trans
      payfund [he, (h.tail _ (hr.place_mem r.a hs) h0).1, (hr.jac hr.left hs).1, hr.ok.pitch, hm]
  · intro y hy
    by_cases h0 : r.place r.a y ∈ f '' A
    · obtain ⟨x, hx, e, _, q⟩ := move y h0
      rw [← e]
      apply (push_change _ _ (hd x hx) _).trans
      payfund [q, h.w x hx, hm]
    · have hs := hr.inside hy
      apply (act_cost ..).trans
      payfund [he, (h.tail _ (hr.place_mem r.a hs) h0).2, (hr.jac hr.left hs).2, hm]
  · intro y hy off
    apply h.tail y hy
    rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, e, _⟩ := hh x hx
    exact off ⟨z, hz, e.symm⟩

/-- Insert real observed bounds, retaining the existing tail estimate. -/
lemma pair {g : Cargo ℝ} {S : Screen} {s : Setting d.p} {F : Motion}
    (hd : d.OK) (hs : s.h = d.h)
    (hc : curl (g.m t) = g.w t)
    (h : Active d g t A (S.place F t) M ε)
    (hp : PairBound (S.pair s F g.m t) A N) :
    Active d g t A (S.place F t) N ε where
  m x hx := by
    have v := hp false x hx
    simp only [Pair.get, Screen.pair, Screen.D, hs, norm_smul] at v
    rw [ofRealMat_real]
    payfund [v, hd.pitch]
  w x hx := by
    have v := hp true x hx
    simp only [Pair.get, Screen.pair, Screen.D, hc, norm_smul] at v
    rw [ofRealMat_real]
    payfund [v]
  tail := h.tail

lemma match_trace {g : Cargo ℝ} {c : Cargo ℂ} {M'}
    (hm : c.m t = Chamber.complexify (g.m t))
    (hw : c.w t = Chamber.complexify (g.w t))
    (h : Active d g t A f M ε)
    (hc : Active d c t A f M' ε) : Active d c t A f M ε where
  m x hx := by simpa [hm, Chamber.complexify] using h.m x hx
  w x hx := by simpa [hw, Chamber.complexify] using h.w x hx
  tail := hc.tail

/-- Restored price for entrance on a non-loading card. -/
abbrev cool (p : TierBudgets) := p.D ^ (-0.071 : ℝ)

lemma restore {c : ℂ → Cargo ℂ} {i j : ℕ} {z : ℂ}
    (hd : d.OK) (lt : i < j)
    (hm : HP (Taper.disk i) (fun z => (c z).m t))
    (hw : HP (Taper.disk i) (fun z => (c z).w t))
    (hc : ∀ z ∈ Taper.disk i, Active d (c z) t A f (d.p.E ^ 8) ε)
    (hr : ∀ u : ℝ, (u : ℂ) ∈ Taper.disk i → Active d (c u) t A f (warmup d.p) ε)
    (hz : z ∈ Taper.disk j) :
    Active d (c z) t A f (cool d.p) ε where
  m x hx := by
    let B := ofRealMat ℂ (transp (fderiv ℝ f x))
    refine (Taper.restore (p := d.p) lt (B.differentiable.comp_differentiableOn (hm (f x)))
      (fun y hy => ((hc y hy).m x hx).trans ?_) (fun u hu => (hr u hu).m x hx) hz).trans ?_
    all_goals unfold warmup; payfund [hd.pitch]
  w x hx := by
    let B := ofRealMat ℂ (fderiv ℝ f x).inverse
    refine (Taper.restore (p := d.p) lt (B.differentiable.comp_differentiableOn (hw (f x)))
      (fun y hy => ((hc y hy).w x hx).trans ?_) (fun u hu => (hr u hu).w x hx) hz).trans ?_
    all_goals unfold warmup; payfund []
  tail := (hc z (Taper.diskMono lt.le hz)).tail

variable {k : ℕ} {w : Tour d k}

lemma by_pair [KernelTheory] [Chamber.ViscousTheory] {u : ℝ} {S : Screen} {F : Motion}
    (hr : w.Ready u t)
    (h : Active d (w.pre u).A t A (S.place F t) M ε)
    (hp : PairBound (S.pair w.z F (w.pre u).A.m t) A (warmup d.p)) :
    Active d (w.pre u).A t A (S.place F t) (warmup d.p) ε :=
  pair w.ok w.pitch (hr.actEq.1.curl_eq _ ⟨hr.le, le_rfl⟩) h hp

/-- Recover smallness on a thinner disk, from the real chord estimate. -/
lemma recover [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory] {i j}
    (lt : i < j)
    (real : ∀ u : ℝ, |u| ≤ 1 → w.Ready u t)
    (disk : ∀ z ∈ Taper.disk i, w.Ready z t)
    (hr : ∀ u : ℝ, |u| ≤ 1 → Active d (w.pre u).A t A f (warmup d.p) ε)
    (hc : ∀ z ∈ Taper.disk i, Active d (w.pre z).A t A f (d.p.E ^ 8) ε) :
    ∀ z ∈ Taper.disk j, Active d (w.pre z).A t A f (cool d.p) ε := by
  have ht := right_mem_Icc.mpr (real 0 (by norm_num)).le
  have hol := ((w.pre_holo _ _).out Taper.isOpen_disk Taper.nonempty disk).1
  refine fun z hz => restore w.ok lt (hol.m _ ht) (hol.w _ ht) hc (fun u hu => ?_) hz
  have hy : |u| ≤ 1 := by simpa using Taper.bounded hu
  have tr := ((w.pre_trace u t).eq (real u hy).toOpen).1
  exact match_trace (tr.m _ ht) (tr.w _ ht) (hr u hy) (hc _ hu)

end Active
end Bleaching

/-!
## Paid tickets

Real estimates throughout the chord; complex estimates for a
tapering disk. Histories are defined in advance. `Paid` tracks their
continuation status *and* estimates, at card boundaries. These are
also the only points in the purification where one spends
analyticity radius.
-/

namespace Tour

variable {p : TierBudgets} {K : Type} [RCLike K]
  {d : Rigging} {k : ℕ} (w : Tour d k)

/-- Cell price ceiling between cards (improved at the initial card for loading). -/
def limit (p : TierBudgets) (t : ℝ) : ℝ :=
  if t = start then initial p else p.E ^ 3

lemma limit_range (p : TierBudgets) (t : ℝ) :
    1 ≤ limit p t ∧ limit p t ≤ p.E ^ 3 := by
  unfold limit
  split <;> constructor <;> payfund []

/-- Invariant for one point, through end time `t` with `i` units spent.
`ready`: successful viscous continuation, below the ceiling for the coarse stack test;
`vault`: sharper stroke estimates persist for the entire interval covered by strokes;
`active`: cell bounds in the frame given by `f`, small outside the image of `C`. -/
structure Ticket (z : K) (i : ℕ) (t : ℝ) (C : Set R3) (f : R3 → R3) : Prop where
  ready : w.Ready z t
  vault : t ≠ start → (w.pre z).Vault t
  active : Active d (w.pre z).A t C f (limit d.p t) (Taper.err d.p i)

/-- Protocol invariant for the whole family (real chord and complex taper). -/
structure Paid (i : ℕ) (t : ℝ) (C : Set R3) (f : R3 → R3) : Prop where
  det : ∀ x ∈ C, (fderiv ℝ f x).det ≠ 0
  chord : ∀ u : ℝ, |u| ≤ 1 → w.Ticket u i t C f
  disk : ∀ z ∈ Taper.disk i, w.Ticket z i t C f

/-- Properties of the final stroke. -/
structure Slip (r : Slot d) (C : Set R3) : Prop where
  good : r.Good
  split_time : r.a = split d.p
  release_time : r.b = release
  finish : r.c.o = .finish
  park : r.F r.b = id
  screen : r.S = hatch d.port
  seat : Seat w.z d.port w.K C r.A r.B

/-- Successful through launch; we retain the last slot for some estimates. -/
structure Harbor (z : K) : Prop where
  norm : ‖z‖ ≤ 1
  entrance : split d.p ≠ start → (w.pre z).Vault (split d.p)
  before : w.Ready z (split d.p)
  clear : w.Clear z
  vault : (w.post z).Vault release
  endgame : ∃ r C, w.Slip r C ∧
    ∀ t ∈ r.c.I, r.Leave (w.post z).stack (w.post z).f.v t

/-- Last disk. -/
abbrev halo (p : TierBudgets) := Taper.disk (points p)

/-- Final invariant. -/
structure Released : Prop where
  chord {u : ℝ} : |u| ≤ 1 → w.Harbor u
  disk {z : ℂ} : z ∈ halo d.p → w.Harbor z

/-- Our player of the purification protocol. -/
def party : Party Param where
  body u := (w.pre (u : ℝ)).A.m
  post u := (w.post (u : ℝ)).A.m
  Paid := w.Paid
  Released := w.Released

/-- Error tendered to bleaching. -/
def dust (p : TierBudgets) (i : ℕ) := p.tierBudget 270000 * Taper.err p i

/-- Context to apply bleaching on a card. -/
def slot (S : Screen) (c : Card) (A B : Set R3) : Slot d :=
  ⟨w.z, S, c, A, B, dust d.p c.i⟩

variable {i : ℕ}

lemma dust_floor (hi : i ≤ points p) : Floor p (dust p i) := by
  constructor <;> unfold dust <;>
    payfund [Taper.err_floor (p := p) (i := i), Taper.err_cap hi]

lemma err_dust : Taper.err p i ≤ dust p i := by
  unfold dust; payfund [Taper.err_pos (p := p) (i := i)]

lemma dust_step {j : ℕ} (h : i < j) : p.tierBudget 255000 * dust p i ≤ Taper.err p j := by
  unfold dust
  payfund [Taper.err_step (p := p) h, Taper.err_pos (p := p) (i := i)]

variable {S : Screen} {c : Card} {A B C : Set R3}

lemma good_slot (hc : c.Valid w.z S d.n.booth d.pur)
    (hw : Warm w.z S A B) (hn : c.o ≠ .finish → S = w.mat)
    (hs : c.o = .finish → c.F c.a = id) :
    (w.slot S c A B).Good where
  ok := w.ok
  legal := w.license.legal
  pitch := w.pitch
  card := hc
  warm := hw
  floor := dust_floor (hc.lt.le.trans hc.limit)
  velocity _ ht := (hc.vel ht).trans (w.ok.early_H _ (ht.2.trans hc.end_le)).symm
  cart := hn
  last := hs

lemma first_ticket [Stock d.p k K] [Chamber.ViscousTheory]
    {z : K} (hz : ‖z‖ ≤ 1) : w.Ticket z 0 start w.pad w.mat.label :=
  ⟨w.root_ready hz, by simp, by rw [limit, ite_eq_left rfl]; exact w.root_active hz⟩

lemma first_paid [Stock d.p k ℝ] [Stock d.p k ℂ] [Chamber.ViscousTheory] :
    w.Paid 0 start w.pad w.mat.label where
  det x _ := by
    rw [w.mat_flat, flat_jac, mat_det_smul, mat_det_one, mul_one]
    exact pow_ne_zero _ (show 0 < d.h by payfund [w.ok.pitch]).ne'
  chord _ hu := w.first_ticket hu
  disk _ hz := w.first_ticket (Taper.bounded hz)

/-- Use the real law. -/
lemma observe [Stock d.p k ℝ] [KernelTheory] [Chamber.ViscousTheory]
    {r : Slot d} {a n i} {g : Gale ℝ d.L start a} {u : ℝ}
    (hu : |u| ≤ 1) (hf : g.f = w.feed u) (h : g.Stroke r n i) :
    Observation (r.c.rig r.S d.L g.A.m) r.z r.c.o r.c.loading ∧
    (r.c.o ≠ .finish →
      PairBound (r.S.pair r.z r.F g.A.m r.b) (r.S.dom \ r.B) (cold d.p)) :=
  w.real.project rfl h.slot h.enter (h.full (Stock.law (k := k)))
    (by rw [hf]; exact w.shine hu h.slot.sub)
    (by rw [hf]; exact w.visc_real hu)

lemma prior {z : K} {i t C f} (h : w.Ticket z i t C f) :
    t = start ∨ ∀ s ∈ Icc start t,
      Storage d (w.pre z).S (w.feed z).v s :=
  or_iff_not_imp_left.mpr (fun hn s hs => (h.vault hn s hs).storage)

/-! ## Cartesian strokes -/

/-- Paid at the left; proposed new slot consistent with previous frame and,
unless it is for loading, offering recovery via real estimates. -/
structure Scene (r : Slot d) (C : Set R3) (f : R3 → R3) : Prop where
  good : r.Good
  cart : r.c.o ≠ .finish
  dust : r.ε = dust d.p r.c.i
  paid : w.Paid r.c.i r.a C f
  hand : Handoff d.p f C (r.place r.a) r.A
  warm : r.c.loading = false → ∀ u : ℝ, |u| ≤ 1 →
    PairBound (r.S.pair w.z r.F (w.pre u).A.m r.a) r.A (warmup d.p)

namespace Scene
variable {w} {r : Slot d} {f : R3 → R3} (s : w.Scene r C f)
include s

/-- Cell bound for the incoming active passenger on the new sites. -/
abbrev In (w : Tour d k) (r : Slot d) (z : K) (M : ℝ) :=
  Active d (w.pre z).A r.a r.A (r.place r.a) M r.ε

variable {z : K} {u : ℝ}

lemma fee (h : w.Ticket z r.c.i r.a C f) :
    In w r z (d.p.tierBudget 210000 * limit d.p r.a) :=
  have hi := s.good.card.lt.le.trans s.good.card.limit
  (Active.handoff s.good s.cart h.active s.hand s.paid.det
    ((Taper.err_cap hi).trans (by payfund [])) (limit_range ..).1).relax
    w.ok le_rfl (by rw [s.dust]; exact err_dust)

lemma load (h : w.Ticket z r.c.i r.a C f) (hb : r.c.loading = true) :
    In w r z (charge d.p r.c) :=
  (s.fee h).relax w.ok (by
    rw [charge, ite_eq_left hb, limit, ite_eq_left (s.good.card.first hb).1]
    payfund []) le_rfl

section recovery
variable [KernelTheory] [Chamber.ViscousTheory]

lemma warm_in (hb : r.c.loading = false) (hu : |u| ≤ 1) : In w r u (warmup d.p) :=
  Active.by_pair (s.paid.chord u hu).ready (s.fee (s.paid.chord u hu)) (s.warm hb u hu)

lemma chord (hu : |u| ≤ 1) : In w r u (charge d.p r.c) := by
  by_cases h : r.c.loading = true
  · exact s.load (s.paid.chord _ hu) h
  · exact (s.warm_in (by simpa using h) hu).relax w.ok
      (by rw [charge, ite_eq_right h, warmup]; payfund []) le_rfl

lemma disk [Chamber.HolTheory] {z : ℂ} (hz : z ∈ Taper.disk r.c.j) :
    In w r z (charge d.p r.c) := by
  have lt := s.good.card.lt
  by_cases h : r.c.loading = true
  · exact s.load (s.paid.disk _ (Taper.diskMono lt.le hz)) h
  · refine (Active.recover lt (fun u hu => (s.paid.chord u hu).ready)
      (fun z hz => (s.paid.disk z hz).ready) (fun u => s.warm_in (by simpa using h))
      (fun z hz => (s.fee (s.paid.disk z hz)).relax w.ok ?_ le_rfl) z hz).relax w.ok
      (by rw [charge, ite_eq_right h]; payfund []) le_rfl
    payfund [limit_range d.p r.a]
end recovery

variable [Stock d.p k K]

/-- Set up bleaching with recovered input bound. -/
lemma stroke (hz : ‖z‖ ≤ 1) (h : w.Ticket z r.c.i r.a C f) (ha : In w r z (charge d.p r.c)) :
    (w.pre z).Stroke r (tier k 290) 260400 where
  slot := s.good
  len := s.good.lt.le
  stage := h.ready.le
  none _ := rfl
  gale := (w.pre_good hz).mono (s.good.sub s.good.right)
  fee := by decide
  mantle := w.mantle hz s.good.sub
  enter := ⟨ha, w.origin hz, w.prior h, fun e => (s.cart e).elim⟩
  prior t ht := h.ready.low t (Ico_subset_Icc_self ht)

variable [KernelTheory] [Chamber.ViscousTheory]

lemma reply (hz : ‖z‖ ≤ 1) (h : w.Ticket z r.c.i r.a C f) (ha : In w r z (charge d.p r.c)) :
    w.Ticket z r.c.j r.b r.B (r.place r.b) :=
  have g := s.stroke hz h ha
  have l := Stock.law (p := d.p) (k := k) (K := K)
  ⟨g.sharp l, fun _ => g.vault l h.vault, (g.endLeave l).active.relax w.ok (by
    rw [limit, ite_eq_right (h.ready.le.trans_lt s.good.lt).ne', temp]
    split
    · exact le_rfl
    payfund []) (by rw [s.dust]; exact dust_step s.good.card.lt)⟩

lemma next [Stock d.p k ℝ] [Stock d.p k ℂ] [Chamber.HolTheory] :
    w.Paid r.c.j r.b r.B (r.place r.b) where
  det _ hx := s.good.det_ne _ (s.good.warm.inside hx)
  chord _ hu := s.reply hu (s.paid.chord _ hu) (s.chord hu)
  disk _ hz := s.reply (Taper.bounded hz)
    (s.paid.disk _ (Taper.diskMono s.good.card.lt.le hz)) (s.disk hz)
end Scene

/-- Play a Cartesian card and supply all the executive's tests. -/
lemma cartesian [Stock d.p k ℝ] [Stock d.p k ℂ]
    [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
    {f : R3 → R3}
    (hc : c.Valid w.z w.mat d.n.booth d.pur)
    (_ : c.z ≤ split d.p)
    (hn : c.o ≠ .finish)
    (hw : Warm w.z w.mat A B)
    (hp : w.Paid c.i c.a C f)
    (hh : Handoff d.p f C (w.mat.place c.F c.a) A)
    (ha : c.loading = false → ∀ i,
      PairBound (w.mat.pair w.z c.F (w.party.body i) c.a) A (warmup d.p)) :
    w.party.Reply w.z d.n.booth c B :=
  have s : w.Scene (w.slot w.mat c A B) C f :=
    ⟨w.good_slot hc hw (fun _ => rfl) (fun e => (hn e).elim), hn, rfl, hp, hh,
      fun hb u hu => ha hb ⟨u, hu⟩⟩
  let h := fun i : Param => w.observe i.property rfl
    (s.stroke i.property (hp.chord i i.property) (s.chord i.property))
  ⟨s.next, fun i => (h i).1, fun i => (h i).2 hn⟩

end Tour
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
