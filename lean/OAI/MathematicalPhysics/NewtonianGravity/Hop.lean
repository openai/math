module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.SliceDefs

import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.Triple.Scale.TripleScale

import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic

/-!
# Reduced passages and sections: basic API

* Algebra of `Hop` and `FlowsAlong`, including reflections and relation to passages
  between ordinary states.
* `CutAt.of_ord`, `SliceAt.of_ord`, `SliceFamilyAt.of_ord` for sections consisting
  of ordinary states.

See `SliceDefs` for the physical meaning and the definitions.
Further APIs in `Slice`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter Symp Triple
open scoped ContDiff FastNormed Topology

variable {d : ℕ}

section
variable {m : M} {h : ℝ} {x y z : RPt d} {δ ε : Pair}

theorem Hop.pass (hxy : Hop m h x y δ) :
    Pass m h x (mapR (azimuth d δ.2) y) δ.1 :=
  hxy

theorem hop_zero_iff {t : ℝ} : Hop m h x y (t, 0) ↔ Pass m h x y t := by
  simp only [Hop, azimuth_zero, mapR_one]

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.Triple.Pass.hop {t : ℝ} (hxy : Pass m h x y t) :
    Hop m h x y (t, 0) :=
  hop_zero_iff.mpr hxy

private lemma azimuth_map_map (hd : d = 2 ∨ d = 3) (a b : ℝ) (y : RPt d) :
    mapR (azimuth d a) (mapR (azimuth d b) y) = mapR (azimuth d (a + b)) y := by
  rw [azimuth_add hd]
  exact mapR_mapR _ _ _

private lemma hop_map_iff {d' : ℕ} {R : V d →L[ℝ] V d'}
    (hm : m.Pos) (hR : ∀ x, ‖R x‖ = ‖x‖) {θ : ℝ}
    (hθ : ∀ x, R (azimuth d δ.2 x) = azimuth d' θ (R x)) :
    Hop m h (mapR R x) (mapR R y) (δ.1, θ) ↔ Hop m h x y δ := by
  have heq : R.comp (azimuth d δ.2) = (azimuth d' θ).comp R := ContinuousLinearMap.ext hθ
  change Pass m h _ (mapR (azimuth d' θ) _) δ.1 ↔ _
  rw [mapR_mapR, ← heq, ← mapR_mapR]
  exact pass_map_iff hm hR

namespace Hop

theorem good_left (hxy : Hop m h x y δ) : (sys m d).Good h x :=
  hxy.pass.good_left

theorem refl (hx : (sys m d).Good h x) (_hm : m.Pos) : Hop m h x x 0 :=
  (Pass.refl hx).hop

theorem good_right (hxy : Hop m h x y δ) (hm : m.Pos) (hd : d = 2 ∨ d = 3) :
    (sys m d).Good h y :=
  (good_mapR hm (isRot_azimuth hd _).norm_map).mp hxy.pass.good_right

theorem trans (hxy : Hop m h x y δ) (hyz : Hop m h y z ε)
    (hm : m.Pos) (hd : d = 2 ∨ d = 3) :
    Hop m h x z (δ + ε) := by
  have h := (pass_map_iff hm (isRot_azimuth hd δ.2).norm_map).mpr hyz.pass
  rw [azimuth_map_map hd] at h
  exact hxy.pass.trans h hm

theorem symm (hxy : Hop m h x y δ) (hm : m.Pos) (hd : d = 2 ∨ d = 3) :
    Hop m h y x (-δ) := by
  have h := (pass_map_iff hm (isRot_azimuth hd (-δ.2)).norm_map).mpr hxy.pass.symm
  rw [azimuth_map_map hd, neg_add_cancel, azimuth_zero, mapR_one] at h
  exact h

theorem vertical (hxy : Hop m h x y δ) (hm : m.Pos) (hd : d = 2 ∨ d = 3) {j : ℝ} :
    regJ x = j • north d ↔ regJ y = j • north d := by
  have back {u v : RPt d} {η : Pair} (huv : Hop m h u v η) (hv : regJ v = j • north d) :
      regJ u = j • north d := by
    rw [← huv.pass.angular hm, regJ_mapR, hv, map_smul, wedgeMap_azimuth_north hd]
  exact ⟨back (hxy.symm hm hd), back hxy⟩

/-- Time reversal; preserves the time increment. -/
theorem rev (hxy : Hop m h x y δ) (hm : m.Pos) (hd : d = 2 ∨ d = 3) :
    Hop m h (revR d y) (revR d x) (δ.1, -δ.2) := by
  have h := (pass_rev_iff hm).mpr (hxy.symm hm hd).pass
  rw [revR_mapR, Prod.fst_neg, neg_neg] at h
  exact h

theorem meridian (hxy : Hop m h x y δ) (hm : m.Pos) (_hd : d = 2 ∨ d = 3) :
    Hop m h (mapR (flipAxis d 1) x) (mapR (flipAxis d 1) y) (δ.1, -δ.2) :=
  (hop_map_iff hm (isOrth_flipAxis d 1) (flipAxis_azimuth_one _)).mpr hxy

theorem equator (hxy : Hop m h x y δ) (hm : m.Pos) (_hd : d = 2 ∨ d = 3) :
    Hop m h (mapR (flipAxis d 2) x) (mapR (flipAxis d 2) y) δ :=
  (hop_map_iff hm (isOrth_flipAxis d 2) (flipAxis_azimuth_two _)).mpr hxy

theorem rotate_left (hxy : Hop m h x y δ) (hm : m.Pos) (hd : d = 2 ∨ d = 3) (a : ℝ) :
    Hop m h (mapR (azimuth d a) x) y (δ.1, δ.2 + a) := by
  have h := (pass_map_iff hm (isRot_azimuth hd a).norm_map).mpr hxy.pass
  rw [azimuth_map_map hd, add_comm] at h
  exact h

theorem rotate_right (hxy : Hop m h x y δ) (hd : d = 2 ∨ d = 3) (a : ℝ) :
    Hop m h x (mapR (azimuth d a) y) (δ.1, δ.2 - a) := by
  unfold Hop
  rw [azimuth_map_map hd]
  simpa only [sub_add_cancel] using hxy.pass

end Hop

theorem hop_planeIncl_iff (hm : m.Pos) {x y : RPt 2} :
    Hop m h (mapR planeIncl x) (mapR planeIncl y) δ ↔ Hop m h x y δ :=
  hop_map_iff hm norm_planeIncl (fun _ => (azimuth_planeIncl ..).symm)

theorem Hop.plane {x y : RPt 2} (hxy : Hop m h x y δ) (hm : m.Pos) :
    Hop m h (mapR planeIncl x) (mapR planeIncl y) δ :=
  (hop_planeIncl_iff hm).mpr hxy

theorem hop_scale_iff (hm : m.Pos) {u : Triple.Scale} (hu : u.Pos) :
    Hop (u.mass • m) (u.energy * h) (u.rpt m x) (u.rpt m y) (u.time * δ.1, δ.2) ↔
      Hop m h x y δ := by
  simp only [Hop, ← Scale.rpt_mapR, Scale.pass_rpt_iff hm hu]

theorem hop_dilation_iff (hm : m.Pos) {σ : ℝ} (hσ : 0 < σ) :
    Hop m (h / σ ^ 2) ((dilation σ).rpt m x) ((dilation σ).rpt m y)
        (σ ^ 3 * δ.1, δ.2) ↔
      Hop m h x y δ := by
  simpa only [dilation_mass, dilation_energy, dilation_time, one_smul, div_eq_inv_mul]
    using (hop_scale_iff (δ := δ) (x := x) (y := y) (h := h) hm (pos_dilation hσ))

theorem hop_ord_iff (hm : m.Pos) (hd : d = 2 ∨ d = 3)
    {s : Split} {x y : Pt d} (_hx : x ∈ s.dom m) (_hy : y ∈ s.dom m)
    (he : s.H m x = h) :
    Hop m h (s.ord m x) (s.ord m y) δ ↔
      s.Pass m δ.1 x (mapPt (azimuth d δ.2) y) := by
  rw [Hop, s.mapR_ord hm (isRot_azimuth hd _).norm_map, s.pass_ord_iff hm, and_iff_left he]

end

namespace FlowsAlong

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  {l : Filter P} {m : P → M} {h : P → ℝ} {x y z : P → RPt d}

theorem trans (hxy : FlowsAlong l m h x y) (hyz : FlowsAlong l m h y z)
    (hm : ∀ᶠ p in l, (m p).Pos) (hd : d = 2 ∨ d = 3) :
    FlowsAlong l m h x z := by
  obtain ⟨δ, hδ⟩ := hxy
  obtain ⟨ε, hε⟩ := hyz
  refine ⟨fun p => δ p + ε p, ?_⟩
  filter_upwards [hδ, hε, hm] with _ ⟨hc, hxy, hp⟩ ⟨hc', hyz, hp'⟩ hm'
  exact ⟨hc.add hc', hxy.trans hyz hm' hd, add_pos hp hp'⟩

theorem of_pass (t : P → ℝ) (ht : ∀ᶠ p in l, ContinuousAt t p ∧
    Pass (m p) (h p) (x p) (y p) (t p) ∧ 0 < t p) :
    FlowsAlong l m h x y :=
  ⟨fun p => (t p, 0), ht.mono fun _ ⟨hc, hxy, hp⟩ =>
    ⟨hc.prodMk_nhds continuousAt_const, hxy.hop, hp⟩⟩

theorem filter_mono (hxy : FlowsAlong l m h x y) {l' : Filter P} (hl : l' ≤ l) :
    FlowsAlong l' m h x y :=
  hxy.imp fun _ hδ => hδ.filter_mono hl

theorem comp (hxy : FlowsAlong l m h x y) {l' : Filter Q} {g : Q → P}
    (hg : Tendsto g l' l) (hc : ∀ᶠ q in l', ContinuousAt g q) :
    FlowsAlong l' (fun q => m (g q)) (fun q => h (g q))
      (fun q => x (g q)) (fun q => y (g q)) := by
  obtain ⟨δ, hδ⟩ := hxy
  exact ⟨δ ∘ g, ((hg.eventually hδ).and hc).mono fun _ ⟨⟨hδ, ho⟩, hg⟩ =>
    ⟨hδ.comp hg, ho⟩⟩

theorem congr_full (hxy : FlowsAlong l m h x y) {m' : P → M} {h' : P → ℝ}
    {x' y' : P → RPt d}
    (hm : m =ᶠ[l] m') (hh : h =ᶠ[l] h') (hx : x =ᶠ[l] x') (hy : y =ᶠ[l] y') :
    FlowsAlong l m' h' x' y' := by
  obtain ⟨δ, hδ⟩ := hxy
  refine ⟨δ, ?_⟩
  filter_upwards [hδ, hm, hh, hx, hy] with _ hδ hm hh hx hy using
    hy ▸ hx ▸ hh ▸ hm ▸ hδ

theorem congr (hxy : FlowsAlong l m h x y) {x' y' : P → RPt d}
    (hx : x =ᶠ[l] x') (hy : y =ᶠ[l] y') :
    FlowsAlong l m h x' y' :=
  hxy.congr_full .rfl .rfl hx hy

theorem eventually {p : P} (hxy : FlowsAlong (𝓝 p) m h x y) :
    ∀ᶠ q in 𝓝 p, FlowsAlong (𝓝 q) m h x y := by
  obtain ⟨δ, hδ⟩ := hxy
  exact hδ.eventually_nhds.mono fun _ h => ⟨δ, h⟩

theorem hop {p : P} (hxy : FlowsAlong (𝓝 p) m h x y) :
    ∃ δ, Hop (m p) (h p) (x p) (y p) δ ∧ 0 < δ.1 := by
  obtain ⟨δ, hδ⟩ := hxy
  exact ⟨_, hδ.self_of_nhds.2⟩

theorem rev (hxy : FlowsAlong l m h x y)
    (hm : ∀ᶠ p in l, (m p).Pos) (hd : d = 2 ∨ d = 3) :
    FlowsAlong l m h
      (fun p => revR d (y p)) (fun p => revR d (x p)) := by
  obtain ⟨δ, hδ⟩ := hxy
  exact ⟨fun p => ((δ p).1, -(δ p).2), (hδ.and hm).mono fun _ ⟨⟨hc, hxy, hp⟩, hm'⟩ =>
    ⟨hc.fst.prodMk_nhds hc.snd.neg, hxy.rev hm' hd, hp⟩⟩

theorem meridian (hxy : FlowsAlong l m h x y)
    (hm : ∀ᶠ p in l, (m p).Pos) (hd : d = 2 ∨ d = 3) :
    FlowsAlong l m h
      (fun p => mapR (flipAxis d 1) (x p)) (fun p => mapR (flipAxis d 1) (y p)) := by
  obtain ⟨δ, hδ⟩ := hxy
  exact ⟨fun p => ((δ p).1, -(δ p).2), (hδ.and hm).mono fun _ ⟨⟨hc, hxy, hp⟩, hm'⟩ =>
    ⟨hc.fst.prodMk_nhds hc.snd.neg, hxy.meridian hm' hd, hp⟩⟩

theorem equator (hxy : FlowsAlong l m h x y)
    (hm : ∀ᶠ p in l, (m p).Pos) (hd : d = 2 ∨ d = 3) :
    FlowsAlong l m h
      (fun p => mapR (flipAxis d 2) (x p)) (fun p => mapR (flipAxis d 2) (y p)) := by
  obtain ⟨δ, hδ⟩ := hxy
  exact ⟨δ, (hδ.and hm).mono fun _ ⟨⟨hc, hxy, hp⟩, hm'⟩ =>
    ⟨hc, hxy.equator hm' hd, hp⟩⟩

theorem plane {x y : P → RPt 2} (hxy : FlowsAlong l m h x y)
    (hm : ∀ᶠ p in l, (m p).Pos) :
    FlowsAlong l m h
      (fun p => mapR planeIncl (x p)) (fun p => mapR planeIncl (y p)) := by
  obtain ⟨δ, hδ⟩ := hxy
  exact ⟨δ, (hδ.and hm).mono fun _ ⟨⟨hc, hxy, hp⟩, hm'⟩ =>
    ⟨hc, hxy.plane hm', hp⟩⟩

end FlowsAlong

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ∞ω} {m : M} {h : ℝ} {Ω : Bil Z} {s : Split}

private lemma ord_aux {A : Z → Pt d} {z : Z}
    (hn : 1 ≤ n) (hm : m.Pos) (ha : ContDiffAt ℝ n A z)
    (hw : A z ∈ s.dom m) (hh : s.H m (A z) = h)
    (hp : Preserves Ω (form d) (fderiv ℝ A z)) :
    ContDiffAt ℝ n (s.ord m ∘ A) z ∧
    (sys m d).Good h (s.ord m (A z)) ∧
    pull2 (regForm d) (s.ord m ∘ A) z = Ω := by
  have ho := s.analyticAt_ord hm hw
  refine ⟨ho.contDiffAt.comp z ha, (s.good_ord hm).mpr ⟨hw, hh⟩, ?_⟩
  rw [pull2_comp _ ho.differentiableAt (ha.differentiableAt (zero_lt_one.trans_le hn).ne'),
    pull2, s.pull2_ord hm hw]
  exact preserves_iff.mp hp

theorem CutAt.of_ord {A : Z → Pt d} {z : Z}
    (hn : 1 ≤ n) (hm : m.Pos) (hs : IsSymp Ω)
    (hd : d = 2 ∨ d = 3) (hdim : Module.finrank ℝ Z = 4 * d - 2)
    (he : ∀ᶠ x in 𝓝 z,
      ContDiffAt ℝ n A x ∧
      A x ∈ s.dom m ∧
      s.H m (A x) = h ∧
      Preserves Ω (form d) (fderiv ℝ A x)) :
    CutAt n m h Ω (fun x => s.ord m (A x)) z := by
  have ha := he.mono fun _ hx => ord_aux hn hm hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  simp only [eventually_and] at ha
  exact ⟨hn, hm, hs, hd, hdim, ha.1, ha.2.1, ha.2.2⟩

theorem SliceAt.of_ord {A : ℝ × Z → Pt d} {z : ℝ × Z}
    (hn : 1 ≤ n) (hm : m.Pos) (hs : IsSymp Ω)
    (hd : d = 2 ∨ d = 3) (hdim : Module.finrank ℝ Z = 2 * d)
    (hj : d = 3 → z.1 ≠ 0)
    (he : ∀ᶠ x in 𝓝 z,
      ContDiffAt ℝ n A x ∧
      A x ∈ s.dom m ∧
      s.H m (A x) = h ∧
      J (A x) = x.1 • north d ∧
      ∀ u v, form d (fderiv ℝ A x u) (fderiv ℝ A x v) = Ω u.2 v.2) :
    SliceAt n m h Ω (fun x => s.ord m (A x)) z := by
  let Ω' := pull Ω (ContinuousLinearMap.snd ℝ ℝ Z)
  have ha := he.mono fun _ hx => ord_aux (Ω := Ω') hn hm hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.2
  simp only [eventually_and] at ha
  exact ⟨hn, hm, hs, hd, hj, hdim, ha.1, ha.2.1,
    he.mono (fun _ hx => (s.regJ_ord hm hx.2.1).trans hx.2.2.2.1), ha.2.2⟩

lemma fderiv_vars {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Vars Z → F} {x : ℝ × Z} (ha : DifferentiableAt ℝ A (m, h, x)) (u : ℝ × Z) :
    fderiv ℝ (fun x => A (m, h, x)) x u = fderiv ℝ A (m, h, x) (0, 0, u) :=
  congrArg (· u) (ha.hasFDerivAt.comp (f := fun x => (m, h, x)) x
    ((hasFDerivAt_const m x).prodMk ((hasFDerivAt_const h x).prodMk (hasFDerivAt_id x)))).fderiv

theorem SliceFamilyAt.of_ord {A : Vars Z → Pt d} {z : Vars Z}
    (hn : 1 ≤ n) (hm : z.1.Pos) (hs : IsSymp Ω)
    (hd : d = 2 ∨ d = 3) (hdim : Module.finrank ℝ Z = 2 * d)
    (hj : d = 3 → z.2.2.1 ≠ 0)
    (he : ∀ᶠ x in 𝓝 z,
      ContDiffAt ℝ n A x ∧
      A x ∈ s.dom x.1 ∧
      s.H x.1 (A x) = x.2.1 ∧
      J (A x) = x.2.2.1 • north d ∧
      ∀ u v, form d (fderiv ℝ A x (0, 0, u)) (fderiv ℝ A x (0, 0, v)) = Ω u.2 v.2) :
    SliceFamilyAt n Ω (fun x => s.ord x.1 (A x)) z := by
  have hm' : ∀ᶠ x in 𝓝 z, x.1.Pos := continuousAt_fst (Mass.isOpen_pos.mem_nhds hm)
  refine ⟨?_, ?_⟩
  · exact (hm'.and he).mono fun x hx =>
      (s.ncAt_ord hx.1 hx.2.2.1).analyticAt.contDiffAt.comp
        (f := fun x => (x.1, A x)) x (contDiffAt_fst.prodMk hx.2.1)
  have hj' : ∀ᶠ x in 𝓝 z, d = 3 → x.2.2.1 ≠ 0 := by
    by_cases h : d = 3
    · exact (continuousAt_snd.snd.fst.eventually_ne (hj h)).mono fun _ hx _ => hx
    exact .of_forall fun _ hd => (h hd).elim
  filter_upwards [hm', hj', he.eventually_nhds] with ⟨m, h, x⟩ hm hj he
  let g (x : ℝ × Z) : Vars Z := (m, h, x)
  have hg : ContDiff ℝ n g := contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  refine SliceAt.of_ord (A := fun x => A (m, h, x)) hn hm hs hd hdim hj ?_
  filter_upwards [hg.continuous.continuousAt.eventually he] with y ⟨ha, hy, he, hj, hp⟩
  refine ⟨ha.comp y hg.contDiffAt, hy, he, hj, fun u v => ?_⟩
  have eq := fderiv_vars (ha.differentiableAt (zero_lt_one.trans_le hn).ne')
  rw [eq, eq]
  exact hp u v

end OAI.MathematicalPhysics.NewtonianGravity.Two
