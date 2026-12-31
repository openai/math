module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Almanac.Launcher
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Almanac.Solar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.WaveSolved
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.WaveEscape
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegLocalBoot
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Rim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Almanac

open scoped Names

open_stabilization_methods

/-!
# Shading the potential outside the chamber

In the torus machine used at a laser trial. To apply the level-one
wave estimate (Hm) despite possible giant potentials, we use the
parametrix hypothesis on the chamber and taper off the exterior potential
through a thin strip. The taper width is chosen according to the potential
size; it's inverse polynomial, and all cutoff derivatives remain polynomial.
The modified wave still gives estimates for the original machine on chamber.

This change does not affect transport coefficients or renewal geometry.

Then:

* Apply the level-one wave estimate and He escape potential minorant
  in this new medium, from the shock and parametrix hypotheses.
* Tune the first para cutoff to obtain level-one para prices in it,
  uniformly over the trial family.
* Use high prices from renewal (para), and the smoothing of the
  generator difference (true). Transfer everything back, adding
  delays as necessary.
* Tune the high pass via the launcher, obtaining the full report
  for the original machines.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab

open Set Branching.Ha SmoothBranching.Ha Ha.Bench Branching.Gear SmoothBranching.Gear Branching.EAlg SmoothBranching.EAlg Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Filter
open scoped ENat ContDiff Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

set_option synthInstance.maxSize 2048

open scoped FastGround AlmanacFast

/-! ## The cutoff -/

def roof (δ : ℝ) : Ground ℝ := fun _ x =>
  1 - Real.smoothTransition (δ⁻¹ * (torRad x - 0.133))

namespace Roof

variable {δ : ℝ}

theorem inside (hd : 0 < δ) (t : ℝ) {x : V 3} (hx : torRad x ≤ 0.133) :
    roof δ t x = 1 := by
  unfold roof
  rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)

private theorem high {x} (hd : 0 < δ) (hx : δ ≤ torRad x - 0.133) :
    1 ≤ δ⁻¹ * (torRad x - 0.133) :=
  (inv_mul_cancel₀ hd.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left hx (by positivity))

theorem outside (hd : 0 < δ) (t : ℝ) {x : V 3} (hx : δ ≤ torRad x - 0.133) :
    roof δ t x = 0 := by
  unfold roof
  rw [Real.smoothTransition.one_of_one_le (high hd hx), sub_self]

theorem size (δ t : ℝ) (x : V 3) : |roof δ t x| ≤ 1 :=
  (abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))).trans_le
    (sub_le_self _ (Real.smoothTransition.nonneg _))

theorem per (δ : ℝ) : (roof δ).Per univ :=
  fun _ _ x k => by unfold roof; rw [torRad_per _ _]

end Roof

structure Width (b : Budget) (δ : Hy ℝ) : Prop where
  pos : Ev (0 < δ)
  small : δ ≺ 1
  cost : δ⁻¹ ≲[b] 1

variable {b : Budget} {δ : Hy ℝ}

private def height (z : V 4) := torRad (sp z) - 0.133

private theorem height_cont : Continuous height :=
  (continuous_torRad.comp continuous_sp).sub continuous_const

private theorem transition (b : Budget) (y : Hy ℝ) :
    AllJetAt b 1 Real.smoothTransition y := by
  by_cases hl : Ev (y < 0)
  · refine AllJetAt.zero.congr (hl.mono fun h => ?_)
    exact (gt_mem_nhds h).mono fun _ g => Real.smoothTransition.zero_of_nonpos (le_of_lt g)
  by_cases hu : Ev (1 < y)
  · refine (AllJetAt.const (c := 1) (by ugrow [])).congr (hu.mono fun h => ?_)
    exact (lt_mem_nhds h).mono fun _ g => Real.smoothTransition.one_of_one_le (le_of_lt g)
  exact AllJetAt.of_compact (s := Icc 0 1) isCompact_Icc
    (fun _ _ => Real.smoothTransition.contDiff.contDiffAt)
    (filter_all _i => ⟨not_lt.mp ¡(ev_not.mpr hl), not_lt.mp ¡(ev_not.mpr hu)⟩)

namespace Width
open SmoothBranching.Ultra.Extensions

variable (h : Width b δ)
include h

theorem jet_center {p : V 4} (hp : sp p ∈ cube) {z : Hy (V 4)} (hz : Near (𝓝 p) z) :
    AllJetAt b 1 (roof δ).uncurry z := by
  have hn : Near (𝓝 (height p)) (height z) := hz.map_nhds height_cont.continuousAt
  rcases lt_trichotomy (height p) 0 with lt | eq | gt
  · refine (AllJetAt.const (c := 1) (by ugrow [])).congr ?_
    filter_upwards [h.pos, hn.ev_lt (.const _) lt] with i hd hl
    exact (height_cont.continuousAt.eventually_lt continuousAt_const hl).mono fun _ g =>
      Roof.inside hd _ (sub_nonpos.mp (le_of_lt g))

  · have hr : rad (sp p) = 0.133 := (torRad_eq hp).symm.trans (sub_eq_zero.mp eq)
    have hd : ContDiffAt ℝ ∞ height p :=
      (((contDiffAt_rad (rad_pos_iff.mp (by rw [hr]; norm_num))).congr_of_eventuallyEq
        (eventuallyEq_torRad (by rw [hr]; norm_num))).comp p
        contDiff_sp.contDiffAt).sub contDiffAt_const
    have hh : AllJetAt b 1 (fun y => δ⁻¹ * height y) z := by
      simpa only [smul_eq_mul, one_mul] using (AllJetAt.of_near hd hz).const_smul h.cost
    exact (AllJetAt.const (c := 1) (by ugrow [])).sub
      (hh.comp_left (transition b _))
  · refine AllJetAt.zero.congr ?_
    filter_upwards [h.pos, (near_zero_iff.mpr h.small).ev_lt hn gt] with i hd hl
    exact (continuousAt_const.eventually_lt height_cont.continuousAt hl).mono fun _ g =>
      Roof.outside hd _ g.le

theorem iso (k : ℕ) : roof δ ≲g[b, Iso k univ] 1 := by
  refine GBound.iso_univ_of_jet fun z => ?_
  obtain ⟨j, hj⟩ : ∃ j : Hy (Λ 3), Ev (sp z + grid j ∈ cube) :=
    ev_exists.mp (.of_forall (exists_grid_cube _))
  obtain ⟨y, hy, hn⟩ := isCompact_cube.exists_near hj
  let a : Hy (V 4) := tx (-z 0) (grid j)
  have hs : Near (𝓝 (tx 0 y)) (a + z) := by
    have ht := ((Near.const (0:ℝ)).prodMk hn).map_nhds (txCLE 3).continuous.continuousAt
    change Near _ (tx 0 (sp z + grid j)) at ht
    exact ht.congr (.of_forall (by
      intro
      simpa [a, add_comm] using tx_add (-z 0) (z 0) (grid j) (sp z)))
  refine (((h.jet_center (by rwa [sp_tx]) hs).comp_add_left a).congr ?_) k
  exact .of_forall (.of_forall (fun _ => by
    unfold uncurry a roof
    beta_reduce
    rw [sp_add, sp_tx, add_comm (grid j), torRad_per _ _]))
end Width

/-! ## Regularity with tapered potential -/

def shade (z : Coeff) (δ : ℝ) : Coeff := fun t x =>
  ((z t x).1, (z t x).2.1, roof δ t x • (z t x).2.2)

theorem shade_in (z : Coeff) {δ : ℝ} (hd : 0 < δ) (t : ℝ) {x : V 3} (hx : torRad x ≤ 0.133) :
    shade z δ t x = z t x := by
  unfold shade
  rw [Roof.inside hd _ hx, one_smul]

namespace Width

open ContinuousLinearMap

variable (h : Width b δ) {z : Hy Coeff}
include h

theorem shade_iso {k : ℕ} (hz : z ≲g[b, Iso k univ] 1) :
    shade z δ ≲g[b, Iso k univ] 1 := by
  refine (hz.iso_clm (fst ..)).iso_prod
    (((hz.iso_clm (snd ..)).iso_clm (fst ..)).iso_prod ?_)
  simpa only [mul_one] using! (((h.iso k).const_box Iso_evValid (Ultra.Box.unit ∅)).box_iso_bilin
    (((hz.iso_clm (snd ..)).iso_clm (snd ..)).const_box Iso_evValid _)
    (lsmul ℝ ℝ) (.const _) .left).of_const_box

variable [RegAPI]

theorem ws (r : ℝ) : roof δ ≲g[b, WS r 0 univ] 1 :=
  let ⟨k, hk⟩ := exists_nat_gt r
  ((h.iso (k+1)).iso_tri (.of_forall (Roof.per _))).tri_ws (by simpa using hk.le) (Nat.zero_le _)

theorem shade_ws [TorBoxAPI] {r : ℝ} (hr : Machine.threshold ≤ r)
    (hz : z ≲g[b, WS r 0 univ] 1) : shade z δ ≲g[b, WS r 0 univ] 1 := by
  refine (hz.ws_clm (fst ..)).ws_prod
    (((hz.ws_clm (snd ..)).ws_clm (fst ..)).ws_prod ?_)
  have hs : SobProd 3 r r r := .self ((by norm_num [Machine.threshold] :
    ((3:ℕ) : ℝ) / 2 < Machine.threshold).trans_le hr)
  simpa only [mul_one] using! (h.ws r).ws_bilin ((hz.ws_clm (snd ..)).ws_clm (snd ..))
    (lsmul ℝ ℝ) hs

end Width

def shadeMach (l : Machine SymIx) (δ : ℝ) := {l with lc := shade l.lc δ}

theorem Width.new_matter (h : Width b δ) {l : Hy (Machine SymIx)} (hz : Matter b l) :
    Matter b (shadeMach l δ) where
  iso := h.shade_iso hz.iso
  per := by
    filter_upwards [hz.per] with i hp t ht x k
    change shade l.lc δ t _ = shade l.lc δ t _
    unfold shade
    rw [hp t ht x k, Roof.per δ t ht x k]
  hyp :=
    let ⟨_, h, he⟩ := hz.hyp
    ⟨_, h, he.mono fun g t =>
      ⟨(g t).one_le, (g t).symm, (g t).time, (g t).pos⟩⟩

/-! ## Choosing width -/

def depth (l : Coeff) : ℝ := ⨆ z, ‖l.uncurry z‖

def thin (K : ℝ) (l : Coeff) : ℝ := (K + depth l ^ 2)⁻¹

variable {W : Laser.Scale}

structure Cover (W : Laser.Scale) (l : Hy Coeff) (δ : Hy ℝ) : Prop extends
    Width W.poly δ where
  level (x : Hy (V 4)) : ‖((shade l δ).uncurry x).c‖ ^ 2 ≲ δ⁻¹

theorem thin_cover {l : Hy (Machine SymIx)} (h : Matter W.poly l) :
    Cover W l.lc (thin W.K l.lc) := by
  obtain ⟨m, hi, hm⟩ := h.iso
  have he : Ev (∀ x, ‖l.lc.uncurry x‖ ≤ depth l.lc ∧ depth l.lc ≤ m) := by
    filter_upwards [hi] with i hi x
    have g (y) : ‖l.lc.uncurry y‖ ≤ m :=
      (norm_le_jnorm 200009 ..).trans (Iso_jnorm hi isOpen_univ trivial)
    exact ⟨le_ciSup (f := fun y => ‖l.lc.uncurry y‖) ⟨m, by rintro _ ⟨y, rfl⟩; exact g y⟩ x, ciSup_le g⟩

  have hd : depth l.lc ≲[W.poly] 1 :=
    .trans (.of_le (he.mono fun h => (norm_nonneg _).trans (h 0).1)
      (he.mono fun h => (h 0).2)) hm
  unfold thin
  refine ⟨⟨?_, ?_, ?_⟩, fun x => ?_⟩
  · exact W.K_pos.mono fun hk => by positivity
  · ugrow [W.K_pos, W.K_sub.strict]
  · ugrow [hd, W.K_poly.1]
  · simp only [inv_inv]
    refine Bound.of_le (.of_forall (sq_nonneg _)) ?_
    filter_upwards [W.K_pos, he] with i hk he
    apply le_add_of_nonneg_of_le hk.le
    refine pow_le_pow_left₀ (norm_nonneg _) ((le_trans ?_ (norm_snd_le _)).trans (he x).1) 2
    apply le_trans _ (norm_snd_le _)
    exact (norm_smul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg _) (Roof.size ..))

/-! ## Verification of the potential criterion -/

variable {θ : Turf} {τ : Take θ} {r : Rack} {γ : ℕ}

def pick (s : Take θ) (γ : ℕ) := (s.mach ⟨γ, 0, 0, 0⟩).lc

private def rim (x : V 4) := rad (sp x) - 0.133

private theorem rim_sp {p : V 4} (h : sp p ≠ 0) :
    sp (grad rim p) = dir (sp p) := by
  have hd : DifferentiableAt ℝ rad (spCLM 3 p) :=
    (contDiffAt_rad (k := 1) h).differentiableAt one_ne_zero
  funext i
  have he : sp (Pi.single i.succ 1 : V 4) = Pi.single i 1 := by
    funext j; simp [sp, Pi.single_apply]
  change fderiv ℝ (fun x => (rad ∘ (spCLM 3)) x - 0.133) p (Pi.single i.succ 1) = _
  rw [fderiv_sub_const, fderiv_comp p hd (spCLM 3).differentiableAt, (spCLM 3).fderiv,
    ContinuousLinearMap.comp_apply, spCLM_apply, spCLM_apply, fderiv_rad h,
    he, dotProduct_single_one]

section

variable [Cusp.Engine] [Climate] [CabinetAPI]

omit [CabinetAPI] in
private theorem rim_temporal (h : Dawn τ r γ) {p : V 4} (hp : rad (sp p) = 0.133) :
    (Cone.ofSlice (((τ.scene.lc τ.u).uncurry p).a)⁻¹).temporal (grad rim p) := by
  have he : ((τ.scene.lc τ.u).uncurry p).a = symbol (met τ.u p) := Reduced.psym_decode _
  obtain ⟨_, hr, hg⟩ := symbol_inv (G := met τ.u p)
    ((Reduced.sliced_decode _).mpr (h.live.studio.good _ _ hp.le))
  have hx : grad rim p = grad (fun y => rad (sp y)) p := by
    unfold rim
    funext i; simp only [grad, pd, fderiv_sub_const]
  rw [he, hg, Cone.ofSlice_smul hr, Cone.scale_temporal _ hr, hx]
  exact h.live.studio.out p (by rw [hp]; exact ⟨by norm_num, le_rfl⟩)

variable {s : Hy (Take θ)}

open SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Giant

private theorem covered_inside (ht : Hot W r τ γ s)
    (hc : Cover W (pick s γ) δ) {p : V 4} (hp : p 0 ∈ Icc 0 τ.P) (hx : sp p ∈ ki)
    {D : Set (V 4)} (hd : ∀ᶠ x in 𝓝 p, x ∈ D → rad (sp x) < 0.133) :
    Local W p D ((τ.scene.lc τ.u).uncurry p).a (shade (pick s γ) δ).uncurry := by
  apply (ht.core p hp hx).transfer
  intro y hy hD
  have hw : Ev (rad (sp y) < 0.133) := filter_all _i => (¡(hy.ev hd)) ¡hD
  refine ⟨hw, ?_⟩
  have he : Ev ((shade (pick s γ) δ).uncurry y = (s.scene.lc s.u).uncurry y) := by

    filter_upwards [hw, hc.pos, ht.live, ht.ready] with i hw hδ hl hr
    rw [uncurry, shade_in _ hδ _ ((torRad_le _).trans hw.le)]
    exact (CabinetAPI.match_clip (p := ⟨γ, 0, 0, 0⟩) hl.studio hr).lc _ hw.le
  have e : Ev (‖(shade (pick s γ) δ).uncurry y - (s.scene.lc s.u).uncurry y‖ = 0) :=
    he.mono fun g => norm_eq_zero.mpr (sub_eq_zero.mpr g)
  ugrow [e]

omit [Cusp.Engine] [Climate] [CabinetAPI] in
private theorem bounded_outside {p : V 4} {D : Hy (Set (V 4))} {l : Hy Coeff}
    (hc : Cover W l δ)
    (h : ∀ y : Hy (V 4), Near (𝓝 p) y → Ev (y ∈ D) → Ev (δ ≤ height y)) :
    Bounded p D (shade l δ).uncurry := by
  intro y hy hd
  have he : Ev (‖((shade l δ).uncurry y).c‖ = 0) := by
    filter_upwards [hc.pos, h y hy hd] with i hδ hw
    change ‖roof δ (y 0) (sp y) • _‖ = 0
    rw [Roof.outside hδ _ hw, zero_smul, norm_zero]
  ugrow [he]

theorem Hot.covered (h : Dawn τ r γ) (ht : Hot W r τ γ s)
    (hc : Cover W (pick s γ) δ) :
    Laser.Core.Covered W τ.P (pick τ γ).uncurry (shade (pick s γ) δ).uncurry := by
  intro p hp hx
  rcases lt_or_ge 0.133 (rad (sp p)) with hi | hi
  · have hg : 0 < height p := by
      rw [height, torRad_eq (mem_cube.mpr hx)]
      exact sub_pos.mpr hi
    exact .inl (.inl (bounded_outside hc fun y hy _ =>
      ((near_zero_iff.mpr hc.small).ev_lt (hy.map_nhds height_cont.continuousAt) hg).mono
        fun a => a.le))
  · have he : (pick τ γ).uncurry p = (τ.scene.lc τ.u).uncurry p :=
      (CabinetAPI.match_clip (p := ⟨γ, 0, 0, 0⟩) h.live.studio h.ready).lc _ hi
    rw [he]
    rcases lt_or_eq_of_le hi with hi' | hi'
    · exact .inl (covered_inside ht hc hp hi
        (((continuous_rad.comp continuous_sp).continuousAt.eventually_lt continuousAt_const hi').mono
          fun _ hy _ => hy))
    have hn : sp p ≠ 0 := rad_pos_iff.mp (by rw [hi']; norm_num)
    refine .inr ⟨rim, δ, ((contDiffAt_rad hn).comp p contDiff_sp.contDiffAt).sub contDiffAt_const,
      rim_temporal h hi', ?_, hc.pos, hc.small,
      covered_inside ht hc hp hi (.of_forall (fun _ hx => sub_neg.mp hx.2)),
      fun y _ _ _ => hc.level y, bounded_outside hc ?_⟩
    · rw [rim_sp hn]
      exact rad_pos_iff.mp (by rw [rad_dir hn]; norm_num)

    · intro y hy hd
      filter_upwards [hd, (hy.map_nhds continuous_sp.continuousAt).ev
        (eventuallyEq_torRad (by rw [hi'];norm_num))] with i hd eq
      rw [height, eq]
      exact le_of_lt hd.2

end
/-! ## Prices and regularity -/

/-- Budgeted regularity for an auxiliary or actual machine. -/
def Funded (b : Budget) (l : Hy (Machine SymIx)) (q : ℝ) : Prop :=
  ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (l.Regular shopI q univ C)

variable {l : Hy (Machine SymIx)} {q : ℝ}

namespace Funded

variable (h : Funded b l q)
include h

theorem ready : Ev (l.Ready shopI q univ) :=
  let ⟨_, _, h⟩ := h
  h.mono Machine.Regular.ready

theorem free : Funded b l.free q :=
  let ⟨_, hc, h⟩ := h
  ⟨_, hc, h.mono Machine.Regular.free⟩

theorem level : Machine.threshold ≤ q :=
  ev_const.mp (h.ready.mono Machine.Ready.reg)

theorem tor (t : Hy ℝ) : l.w t ≲g[b, torGauge (sob q)] 1 :=
  let ⟨_, hc, h⟩ := h
  ⟨_, h.mono (fun g => g.path.tor _ trivial), hc⟩

theorem wave_reg (T : Hy (Set ℝ)) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (WC.WaveReg T q C l.w) :=
  let ⟨_, hc, h⟩ := h
  ⟨_, hc, h.mono fun g => machine_waveReg (g.mono (subset_univ T))⟩

private theorem ws_w : l.w ≲g[b, WS q 0 univ] 1 :=
  let ⟨_, hc, h⟩ := h
  ⟨_, h.mono (fun g => WS_zero_iff.mpr ⟨zero_le_one.trans (g.path.hyp 0 trivial).one_le,
    g.path.tor⟩), hc⟩

private def project : WCVal 3 SymIx →L[ℝ] WJ.LC SymIx ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (z.1, fun i => (z.2.1 i).map Complex.re, z.2.2.map Complex.re)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => Prod.ext rfl (Prod.ext
        (funext fun _ => Matrix.ext fun _ _ => Complex.smul_re ..)
        (Matrix.ext fun _ _ => Complex.smul_re ..)) }

theorem ws : l.lc ≲g[b, WS q 0 univ] 1 :=
  h.ws_w.ws_clm project

theorem shade_machine [RegAPI] [TorBoxAPI] (hw : Width b δ) (hm : Matter b l) :
    Funded b (shadeMach l δ) q := by
  apply afford (p := fun C => (shadeMach l δ).Regular shopI q univ C)
  intro C hC
  have g := hw.new_matter hm
  have path := g.path hC (hw.shade_ws h.level h.ws)
  have hp := g.principal (T := univ) hC
  obtain ⟨_, hc, h⟩ := h
  filter_upwards [path, hp, h, hC.upper hc] with i path hp h hc
  exact ⟨h.reg, path, hp, h.shop, h.out, h.inner, h.choice, h.stencil, h.damp, h.k, h.pad,
    (h.weaken h.reg le_rfl hc).delay⟩

end Funded

/-- Price over one period without detuning. -/
def Toll (b : Budget) (P : ℝ) (v : Hy (ℝ → WC 3 SymIx))
    (c : Hy (WaveChoice 3)) (j : ℝ) : Prop :=
  UWPOn b (waveQ j) (Icc 0 P) (instant (fun t => c.gen (v t)))

variable {P j : ℝ} {k : Hy ℝ} {d : He.Damp}
  {v : Hy (ℝ → WC 3 SymIx)} {c : Hy (WaveChoice 3)}

theorem credit_iff (hp : 0 < P) (hk : Ev (k = 0)) :
    He.Credit b P v d k c j ↔ Toll b P v c j := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [h, hk] with i h hk
    rw [hk, He.wave_off] at h
    exact ⟨(h _ _ hp.le (subset_refl _)).nonneg, h _ _⟩
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [h, hk] with i h hk
    rw [hk, He.wave_off]
    exact fun _ _ => h.wp

theorem Toll.wave (h : Toll b P v c j) :
    UWPOn b (waveQ j) (Icc 0 P) (He.wave c 0 0 v) := by
  simp only [He.wave_off]
  exact h

theorem Toll.bid [TransferAPI] (hp : 1 ≤ P) (h : Toll b P l.w l.choice j)
    (hk : Ev (l.k = 0)) (hn : Ev l.NoDelay)
    (hr : Ev (l.Can shopI j univ)) (hj : 1 ≤ j)
    (hw : Ev (Function.Periodic l.w P)) {a z : Hy ℝ} (haz : Ev (a < z)) (hz : z-a ≲ 1) :
    Machine.Bid b l shopI j a z := by
  have hl : z-a ≲ P :=
    hz.trans (.of_le (.of_forall zero_le_one) (.of_forall hp))
  have g := UWPOn.periodic h (.of_forall (zero_lt_one.trans_le hp))
    (hw.mono fun g t => congrArg l.choice.gen (g t)) hl
  have u : UWPOn b (waveQ j) (Icc a z) l.onTorus :=
    g.congr (hk.mono fun hk => by unfold Machine.onTorus; rw [hk, He.wave_off])
  exact Machine.bid_of_uwp hj ⟨_, .of_forall rfl⟩ haz hn (hr.mono fun g => g.mono (subset_univ _))
    (u.wp (haz.mono le_of_lt) (.of_forall (fun h => h)))

open SmoothBranching.Stab.Laser

private theorem core_regular {n : ℕ} (h : Matter b l) (hn : n+1 ≤ 200010) :
    Ev (Laser.Core.Regular n P l.lc.uncurry) := by
  obtain ⟨_, hi, _⟩ := h.iso
  obtain ⟨_, _, hg⟩ := h.hyp
  filter_upwards [hi, hg, h.per] with i hi hg hp
  refine ⟨?_, ?_, fun x _ => (hg (x 0)).goodA (sp x)⟩
  · intro x _
    rw [← tx_sp x]
    exact Iso_class (Iso_of_le hi hn) isOpen_univ _ trivial _
  · intro t _
    simp only [uncurry, tx_zero, sp_tx]
    exact hp t trivial

private theorem core_poly (h : Matter W.poly l) : Laser.Core.Poly W P l.lc.uncurry := by
  intro x _
  have hj := h.iso.iso_univ_jet (k := 200009) x

  have hg : JetAt W.poly 200008 1 (grad l.lc.uncurry) x :=
    JetAt.pi fun i => JetAt.pd i (k := 200008) hj
  exact ((hj.of_le (.of_forall (by intro;decide))).prodMk hg).val

private theorem reduce_shock {E F : Type} [Norm E] [Norm F]
    {a₀ : V 4 → Mat 4 4} {a : Hy (V 4 → Mat 4 4)}
    {f : Hy (V 4 → E)} {g : Hy (V 4 → F)} {D : Hy (Set (V 4))}
    (h : Shock W univ a₀ a f) (he : ∀ x : Hy (V 4), Ev (‖f x‖ = ‖g x‖)) :
    Shock W D a₀ a g := by
  intro p
  rcases h p with ⟨U, hu, h⟩|⟨z, hz, h⟩
  · refine .inl ⟨U, hu, fun x hx _ => ?_⟩
    obtain ⟨ha, hb, hc⟩ := h x hx (.of_forall trivial)
    refine ⟨ha, hb, ?_⟩
    ugrow [he x, hc]
  · refine .inr ⟨z, hz, fun x hx _ => ?_⟩
    obtain ⟨ha, hb, hc⟩ := h x hx (.of_forall trivial)
    have he : Ev (‖f x‖ = ‖g x‖) := he x
    exact ⟨ha, hb, by ugrow [hc, he]⟩

private theorem same_error (x y : WJ.LC SymIx ℝ) :
    ‖x.b - y.b‖ = ‖x.toComplex.b - y.toComplex.b‖ := by
  have e (a : ℝ) (ha : 0 ≤ a) :
      ‖x.b - y.b‖ ≤ a ↔ ‖x.toComplex.b - y.toComplex.b‖ ≤ a := by
    simp only [pi_norm_le_iff_of_nonneg ha, Matrix.norm_def, Pi.sub_apply, Matrix.sub_apply,
      WJ.LC.toComplex, WJ.LC.b, Matrix.map_apply, ← Complex.ofReal_sub, Complex.norm_real]
  exact le_antisymm ((e _ (norm_nonneg _)).mpr le_rfl) ((e _ (norm_nonneg _)).mp le_rfl)

/-! ## The hot trial -/

def shadeAt (K : ℝ) (γ : ℕ) (s : Take θ) :=
  shade (pick s γ) (thin K (pick s γ))

def glass (K : ℝ) (γ : ℕ) (s : Take θ) :=
  (swap s ⟨γ, 0, 0, 0⟩ (shadeAt K γ s)).w

def trial (γ n₀ : ℕ) : Props := ⟨γ, n₀, 0, 0⟩

variable [Cusp.Engine] [Climate]

structure Sun (W : Scale) (τ : Take θ) (r : Rack) (γ : ℕ) (s : Hy (Take θ)) : Prop where
  dawn : Dawn τ r γ
  hot : Hot W r τ γ s

variable {s : Hy (Take θ)}

namespace Sun

variable (h : Sun W τ r γ s)
include h

theorem period : Ev (s.P = τ.P) := h.hot.fix.mono And.left

theorem off : Ev (s.k = 0) := h.hot.fix.mono fun g => g.2.2.2

theorem weather :
    Weather θ τ.P τ.rates.κ τ.red τ.I r s.k s.I :=
  { h.hot.weather with
    admit := by
      filter_upwards [h.hot.weather.admit, h.off] with _ ha hk
      rwa [hk] }

theorem roomy (n₀ len n : Hy ℕ) : Ev (Roomy s ⟨γ, n₀, len, n⟩) :=
  filter_all _i => live_roomy ¡(h.hot.live) ¡(h.hot.ready)

theorem crate_hot :
    Crate W.poly (Ultra.Box.unit ∅) 500000 500000 τ.setup s.scene s.u := by
  have hm := (crate_label (low_label h.dawn.live)).mix₀
  have he : Ev (s.scene = τ.scene) := h.hot.fix.mono fun g => g.2.1
  refine ⟨⟨by decide, le_rfl⟩, ⟨hm.dim, ?_, ?_, hm.size, hm.score.congr ?_⟩,
    (h.hot.iso.iso_of_le (by decide : 500000 ≤ 500001)).const_box Iso_evValid _,
    h.hot.live.mono (fun g _ _ => g.per), fun _ _ z _ => h.hot.values _ _,
    τ.setup.locus, ?_, fun _ _ => h.hot.sensor⟩
  · filter_upwards [he, hm.keys] with i he hk _ hx
    change τ.setup.Keys s.setup
    unfold Take.setup
    rw [he]
    exact hk hx
  · filter_upwards [he, hm.shape] with i e hg _ hx
    rw [e]
    exact hg hx
  · filter_upwards [he] with i e
    funext _
    exact congrArg Scene.sheet e.symm
  · filter_upwards [he] with i e _ _
    rw [e]
    rw [h.dawn.live.shrink, Setup.shrink_sensors]
    exact fun _ hx => .inl hx

-- The rest of this implementation uses the regularity backbone.
-- Keep its dependencies uniform for clarity (they are all needed on
-- the final theorem).

set_option linter.unusedSectionVars false

variable [Wiring.API] [ClipAPI] [RegAPI] [MoserAPI] [PanelAPI] [TorBoxAPI]
  [LabelAPI] [CabinetAPI] [ShockAPI]

theorem seed (n₀ : Hy ℕ) : Seed W.poly (trial γ n₀) s :=
  Shelf.seed (τ := s) ⟨h.crate_hot, γ, .of_forall rfl⟩
    (a := ∅) (.of_forall (by simp))

theorem para (n₀ : Hy ℕ) :
    Funded W.poly (s.mach (trial γ n₀)) 200000 :=
  let ⟨_, hc, g⟩ := (h.seed n₀).regular_afford (h.roomy n₀ 0 0)
  ⟨_, hc, g.mono And.right⟩

theorem cover : Cover W (pick s γ) (thin W.K (pick s γ)) :=
  thin_cover (h.seed 0).para

theorem aux (n₀ : Hy ℕ) :
    Funded W.poly (swap s (trial γ n₀) (shadeAt W.K γ s)) 200000 :=
  (h.para n₀).shade_machine h.cover.toWidth (h.seed n₀).para

theorem base_matter : Matter .base (τ.mach (trial γ 0)) :=
  (home_seed h.dawn.live.home γ 0 0 0).1.para

theorem matter : Matter W.poly (swap s (trial γ 0) (shadeAt W.K γ s)) :=
  h.cover.toWidth.new_matter (h.seed 0).para

theorem rotates : Ev (Rotates s.P ki s.I (glass W.K γ s)) := by
  filter_upwards [h.hot.live, h.hot.ready, h.matter.region] with i hl hr hg
  have gr := live_rotates (p := trial γ 0) (hl.of_le le_top) hr
  have hp := Hall.para_period (p := trial γ 0) hl.studio hl.period
  refine ⟨⟨hg, fun t => funext fun x => ?_⟩, gr.principal⟩
  have e : pick s γ (t+s.P) = pick s γ t := hp.lc t
  have g : shadeAt W.K γ s (t+s.P) x = shadeAt W.K γ s t x := by
    unfold shadeAt shade
    rw [e]
    rfl
  exact congrArg WJ.LC.toComplex g

theorem periodic : Ev (Function.Periodic (glass W.K γ s) τ.P) :=
  filter_all _i => (¡(h.period)) ▸ (¡(h.rotates)).period

theorem agree : Ev (∀ t, EqOn (shadeAt W.K γ s t) (pick s γ t) shopI.out) :=
  h.cover.pos.mono fun hd _ _ hx => shade_in _ hd _ (mem_ball.mp hx).le

theorem shade_shock :
    ShockB W univ (pick τ γ).uncurry (shadeAt W.K γ s).uncurry :=
  h.hot.shock

theorem low : Toll W.poly τ.P (glass W.K γ s) .actual 1 := by
  have g := ShockAPI.giant (zero_lt_one.trans_le h.dawn.live.one)
    (ev_const.mp (core_regular (P := τ.P) h.base_matter (by decide)))

    (core_regular h.matter (by decide))
    (core_poly h.matter)
    (reduce_shock h.shade_shock (fun _ => .of_forall rfl))
    (Hot.covered h.dawn h.hot h.cover)
  change Laser.Core.Priced _ _ (shadeAt W.K γ s).uncurry at g
  unfold Laser.Core.Priced Laser.Core.medium uncurry at g
  simp only [tx_zero, sp_tx] at g
  exact g

theorem medium : He.Medium W.poly τ.P (back τ γ) (glass W.K γ s) := by
  have hb : He.Regular τ.P (back τ γ) :=
    (live_rotates (p := trial γ 0) h.dawn.live h.dawn.ready).toReel.regular
  have hr : Ev (He.Regular τ.P (glass W.K γ s)) :=
    h.rotates.mono fun g => .of_region g.region (subset_univ _)
  refine ⟨hr, h.matter.limited, .inr (hb.minorant W hr ?_)⟩
  exact reduce_shock h.shade_shock (fun _ => .of_forall (same_error _ _))

variable [ParaAPI] [WaveGenAPI]
  {n₀ : Hy ℕ}

theorem low_huge (hn : Bench.Huge W.poly (dyad n₀)) :
    Toll W.poly τ.P (glass W.K γ s) (trial γ n₀).choice 1 := by
  obtain ⟨_, hc, hw⟩ := (h.aux n₀).wave_reg (Icc 0 τ.P)
  have hs : (trial γ n₀).cfg.scale⁻¹ ≺₀[W.poly] 1 := by
    change (dyad n₀)⁻¹ ≺₀[_] 1
    ugrow [hn.big]
  exact para_low_huge (c := (trial γ n₀).cfg) (S := ballStencil) (by decide)
    (.of_forall rfl) (.of_forall rfl) hs
    (W.poly.of_bound (.const _)) hw hc h.low

theorem positive : 0 < τ.P := zero_lt_one.trans_le h.dawn.live.one

variable (hn : dyad n₀ ≲[W.poly] 1)
  (hp : Toll W.poly τ.P (glass W.K γ s) (trial γ n₀).choice 1)
include hn hp

theorem prep :
    He.Prepared W.poly τ.P (back τ γ) (glass W.K γ s) τ.damp s.k (trial γ n₀).choice :=
  have g : He.Scaled W.poly (trial γ n₀).cfg := ⟨⟨_, .of_forall rfl⟩, hn⟩
  ⟨h.medium, He.Allowed.para g g (.of_forall rfl), .inr ((credit_iff h.positive h.off).mpr hp)⟩

theorem pad (len n : Hy ℕ) : Pad W.poly τ r γ s ⟨γ, n₀, len, n⟩ (shadeAt W.K γ s) :=
  ⟨h.dawn, h.period, h.hot.fix.mono (fun g => g.2.2.1), h.roomy n₀ len n,
    (h.para n₀).ready, (h.aux n₀).ready, h.agree, h.rotates, h.prep hn hp, h.weather, .inl h.off⟩
variable [He.RenewalAPI] [TransferAPI] [DelayAPI]

theorem toll_para (hj : 1 ≤ j) :
    Toll W.poly τ.P (glass W.K γ s) (trial γ n₀).choice j :=
  have hw := live_rotates (p := trial γ 0) h.dawn.live h.dawn.ready
  (credit_iff h.positive h.off).mp (He.RenewalAPI.credit h.dawn.live.one hw.toReel.regular
    ⟨h.dawn.live.studio.damp, .inl h.off⟩ (h.prep hn hp) (.inr hj))

theorem priced_para (hj : 1 ≤ j) :
    priced W.poly (s.mach (trial γ n₀)) j := by
  intro a z haz _ hw
  have hr := (h.aux n₀).ready
  have b := Toll.bid (l := swap s (trial γ n₀) (shadeAt W.K γ s)) h.dawn.live.one
    (h.toll_para hn hp hj) h.off (.of_forall rfl) (hr.mono fun g => g.can (.inr swap_para))
    hj h.periodic haz hw
  exact b.agree (h.agree.mono (fun g => ⟨fun t _ => g t, rfl, rfl, fun _ => rfl, rfl⟩))
    (hr.mono fun g => g.mono (subset_univ _))
    ((h.para n₀).ready.mono fun g => g.mono (subset_univ _))
section

variable [WaveWPAPI] (hf : Funded W.poly (s.real (trial γ n₀)) q)
  (hj : 1 ≤ j) (hq : j ≤ q + 1)

include hf hj hq

theorem toll_real :
    Toll W.poly τ.P (glass W.K γ s) .actual j := by
  have hg := hf.shade_machine h.cover.toWidth (h.seed n₀).real
  obtain ⟨_, _, hw⟩ := hg.wave_reg (Icc 0 τ.P)
  have hs : WaveChoice.ScaleCosts W.poly (trial γ n₀).choice :=
    WaveChoice.ScaleCosts.para (S := ballStencil) (S' := ballStencil)
      (.of_forall rfl) (.of_forall rfl) hn hn
  have hh : UWPOn W.poly (waveQ j) (Icc 0 τ.P) (He.wave .actual 0 0 (glass W.K γ s)) :=
    true_high (c := (trial γ n₀).choice) (.of_forall DampOK.zero)
      (.of_forall le_rfl) (.of_forall rfl) hs hw (fun t _ => hg.tor t)
      (W.poly.of_bound (.const _))
      (show -(q/2) ≤ 1 by have := hf.level; unfold Machine.threshold at this; linarith only [this])
      hq hj h.low.wave (fun _ hu _ => (h.toll_para hn hp hu.le).wave)
  simpa only [He.wave_off, Toll] using hh

theorem priced_free : priced W.poly (s.real (trial γ n₀)).free j := by
  intro a z haz _ hw
  have hr := (hf.shade_machine h.cover.toWidth (h.seed n₀).real).free.ready
  have b := Toll.bid
    (l := (shadeMach (s.real (trial γ n₀)) (thin W.K (pick s γ))).free)
    h.dawn.live.one (h.toll_real hn hp hf hj hq) h.off (.of_forall rfl)
    (hr.mono fun g => g.can (.inl hq)) hj h.periodic haz hw

  exact b.agree (h.agree.mono (fun g => ⟨fun t _ => g t, rfl, rfl, fun _ => rfl, rfl⟩))
    (hr.mono fun g => g.mono (subset_univ _))
    (hf.free.ready.mono fun g => g.mono (subset_univ _))

theorem priced_real : priced W.poly (s.real (trial γ n₀)) j := by
  intro a z haz ha hw
  refine DelayAPI.bid hj haz ha hw ?_
    (hf.ready.mono fun g => (g.mono (subset_univ _)).can (.inl hq)) ?_
    (h.priced_free hn hp hf hj hq a z haz (.of_forall Machine.free_aligned) hw)
  · refine ⟨_, h.dawn.live.studio.periodic.setup.span_pos, ?_⟩
    filter_upwards [h.hot.fix] with i he _
    change _ ≤ s.setup.span
    unfold Take.setup
    rw [he.2.1]
  · obtain ⟨_, hc, hf⟩ := hf
    exact .of_cost (hf.mono (fun g => (g.mono (subset_univ _)).delay.cost.of_le
      (by linarith only [hq]))) hc

end

theorem report [WaveWPAPI] {len n : Hy ℕ} (hs : Props.Slow W.poly ⟨γ, n₀, len, n⟩)
    {C : Hy ℝ} (hc : C ≲[W.poly] 1) (he : Ev (CheckB ⟨γ, n₀, len, n⟩ s C)) :
    Report W.poly ⟨γ, n₀, len, n⟩ s where
  slow := hs
  check := ⟨_, hc, he⟩
  para _ hj := h.priced_para hn hp hj
  real _ _ hj hq _ hk hr :=
    ⟨h.priced_real hn hp ⟨_, hk, hr⟩ hj hq, h.priced_free hn hp ⟨_, hk, hr⟩ hj hq⟩

end Sun
/-! ## Uniformization

Tune the para cutoff first (low wave estimates). Then tune
the high pass for renewal, independent of laser tolerance.
-/

variable [Wiring.API] [ClipAPI] [RegAPI] [MoserAPI] [PanelAPI] [TorBoxAPI]
  [LabelAPI] [CabinetAPI] [ShockAPI] [ParaAPI] [WaveGenAPI]

theorem tune_low (A : Hy (ℝ → Set (Take θ)))
    (hA : ∀ (δ : Hy ℝ) (s : Hy (Take θ)), δ ≺₀[W.poly] 1 →
      Ev (s ∈ A δ) → Sun W τ r γ s) :
    ∃ n₀ : Hy ℕ, dyad n₀ ≲[W.poly] 1 ∧
      ∀ (δ : Hy ℝ) (s : Hy (Take θ)), δ ≺₀[W.poly] 1 →
        Ev (s ∈ A δ) → Toll W.poly τ.P (glass W.K γ s) (trial γ n₀).choice 1 := by
  obtain ⟨n₀, hn, he⟩ := tune_dyad W.poly A
    (fun n s => WPOn (waveQ 1) (Icc 0 τ.P)
      (instant (fun t => (trial γ n).choice.gen (glass W.K γ s t))) (dyad n))
    (fun _ hn δ s hδ hs =>
      let ⟨_, hc, g⟩ := (hA δ s hδ hs).low_huge hn
      filter_all _i => (¡g).mono ¡(hn.upper hc))
  exact ⟨n₀, hn, fun δ s hδ hs => ⟨_, hn, he δ s hδ hs⟩⟩

theorem makeSolarAPI [WaveWPAPI] [TransferAPI] [DelayAPI] [He.RenewalAPI]
    [FamiliarAPI] [ClimateAPI] [CoolingAPI] [ThermostatAPI] [ThermalLaw]
    [RunAPI] [StateAPI] : SolarAPI where
  reports {θ τ r γ} ht hr {W} A hA := by
    have h : Dawn τ r γ := ⟨ht.toLive.of_le le_top, ht.toMellow, hr⟩
    have hs (δ : Hy ℝ) (s : Hy (Take θ)) (hδ : δ ≺₀[W.poly] 1)
        (hx : Ev (s ∈ A δ)) : Sun W τ r γ s :=
      ⟨h, hA δ s hδ hx⟩
    obtain ⟨len, hl⟩ := h.length
    obtain ⟨n₀, h₀, ht⟩ := tune_low A hs
    obtain ⟨n, hn, he⟩ := tune_high A n₀ hl (fun δ s hδ hx n =>
      ⟨_, (hs δ s hδ hx).pad h₀ (ht δ s hδ hx) len n⟩)
    have g : Props.Slow W.poly ⟨γ, n₀, len, n⟩ :=
      ⟨⟨_, .of_forall rfl⟩, ⟨_, .of_forall rfl⟩, h₀, hn⟩
    exact ⟨_, .of_forall rfl, g, _, hn, fun δ s hδ hx => ⟨he δ s hδ hx,
      (hs δ s hδ hx).report h₀ (ht δ s hδ hx) g hn (he δ s hδ hx)⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Almanac.makeSolarAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Almanac
