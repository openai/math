module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart.Fair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatOptics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasCoeff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraMove
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dynamics in the long chart (V.D1.2)

Local Hamiltonian estimates from natural jet bounds and sliced
geometry, followed by the classical trajectory comparison. We use
the gas driver (V.C) for its slow-growth bounds. On an orbit inside
the true zone:

* Follow a ray in chart coordinates. Read back a point of the driver's
  phase space (`pane`: physical position and normalized momentum).
* It follows exactly the driver vector field times a scalar. Integrate
  this scalar to obtain the `clock`. The scalar evolution for `J` can
  also be integrated on the ray (see `action`).
* This is valid through a full outward ray from a reachable point, as
  our barriers propagate by finite physical speed.
* On the outward ray and any subleg in either direction, the clock
  length is bounded by the natural-time endpoint of the outward ray
  plus sharp constants (use the radial log as proxy). Hence we have
  good control of both the change of frequency and of the derivative
  of driver flow at fixed terminal clock (`Flying.price`).

We go on to prove the first-derivative bound by matching and
oblique projection, then obtain full flow jets by variation of
constants. Finally we assemble the `FairAPI`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Micro
open _root_.Filter _root_.Set
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
## Hamiltonian as symbol
-/

theorem mask_width : Width (1/2) (3/4) := by
  constructor <;> norm_num

theorem root_smul (c : Chart) (g : Tensor) (j : ℤ) (y : V 4) (ξ : V 3)
    {p : ℝ} (hp : 0 ≤ p) :
    c.root g j y (p • ξ) = p * c.root g j y ξ := by
  rw [root, smul_comm, Bichar.ham_smul _ _ hp, dotProduct_smul, smul_eq_mul, root]
  ring

def chord (u : EAlg.Ten ℝ × V 3) : ℝ :=
  Bichar.ham (EAlg.mat u.1) u.2

theorem chord_jet {a : Hy (EAlg.Ten ℝ)} {ξ : Hy (V 3)}
    (ha : Halo 2 {a | Sliced (EAlg.mat a)} a) (hξ : ‖ξ‖ ≐[sharp] 1) :
    AllJetAt sharp 1 chord (a, ξ) :=
  (ha.prod ((Halo.univ_of_norm hξ.1).punctured hξ.2)).allJetAt fun a h =>
    (Bichar.cd_ham h.1 h.2).comp (f := fun u : EAlg.Ten ℝ × V 3 => (EAlg.mat u.1, u.2)) a
      ((EAlg.mat.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffAt

abbrev Input := ℝ × PS 3

def lift (c : Chart) (y : V 4) (u : Input) : V 4 :=
  y + stretch c.D⁻¹ (tx u.1 u.2.1)

theorem lift_zero (c : Chart) (y : V 4) : lift c y 0 = y := by
  simp [lift]

theorem lift_continuous (c : Chart) (y : V 4) : Continuous (lift c y) :=
  continuous_const.add ((stretch c.D⁻¹).continuous.comp
    ((txCLE 3).continuous.comp (continuous_fst.prodMk continuous_snd.fst)))

section

variable [Freq] [Later] {c : Hy Chart} {g : Hy Tensor} {y : Hy (V 4)}

structure Lit (c : Hy Chart) (g : Hy Tensor) : Prop where
  valid : Valid c
  nice : CNice sharp 1 1 g
  metric ⦃x : Hy (V 4)⦄ : Ev (x ≠ 0) → Halo 2 {a | Sliced (EAlg.mat a)} (g x)

omit [Later] in
theorem Fair.lit (h : Fair c g) : Lit c g :=
  ⟨h.valid, h.nice, h.metric⟩

omit [Freq] [Later] in
theorem input_jet : AllJetAt sharp 1 (fun u : Input => u) 0 :=
  .id (.const _)

omit [Later] in
theorem lift_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)}
    (hc : Valid c)
    (hf : AllJetAt sharp 1 (f ∘ stretch c.D⁻¹) (stretch c.D⁻¹⁻¹ y)) :
    AllJetAt sharp 1 (fun u => f (lift c y u)) 0 := by
  have hu := (stretch_center_jet (hc.dPos.mono fun h => inv_ne_zero h.ne')).mpr hf
  refine ((input_jet.fst.prodMk input_jet.snd.fst).map
    (txCLE 3).toContinuousLinearMap).comp_left (hu.congr_point ?_)
  exact .of_forall (map_zero (txCLE 3)).symm

theorem price_root (h : Lit c g) (j : Hy ℤ)
    (hy : Ev (y ∈ tsupport (c.cut (1/2) (3/4))))
    {ξ : Hy (V 3)} (hξ : ‖ξ‖ ≐[sharp] 1) :
    AllJetAt sharp 1 (fun u => c.root g j (lift c y u) (ξ + u.2.2)) 0 := by
  let z : Hy (V 4) := stretch c.D⁻¹⁻¹ y
  have e : Ev (stretch c.D⁻¹ z = y) :=
    h.valid.dPos.mono fun hd => stretch_inv_stretch (inv_ne_zero hd.ne') _
  have hz : Ev (stretch c.D⁻¹ z ∈ tsupport (c.cut (1/2) (3/4))) :=
    (e.and hy).mono fun h => h.1.symm ▸ h.2
  have hf := h.valid.film_good j mask_width
  have hg : AllJetAt sharp 1 (fun u => g (c.phys j (lift c y u))) 0 :=
    lift_jet (f := g ∘ c.phys j) h.valid (NiceAt.one_iff.mp
      (hf.pre_toPhys le_rfl .rfl hz (h.nice.niceAt (hf.phys_ne hz))))
  have hv : AllJetAt sharp 1 (fun u : Input => ξ + u.2.2) 0 :=
    (AllJetAt.const hξ.1).add input_jet.snd.snd
  have hw := hv.const_smul (c := c.B⁻¹) (B := 1) (by fgrow [h.valid.bSize])
  simp only [one_mul] at hw
  refine AllJetAt.sub ((hg.prodMk hw).comp_left (chord_jet ?_ ?_)) ?_
  · apply h.metric
    simp only [lift_zero]
    filter_upwards [e, hf.phys_ne hz] with _ e hne
    rw [← e]
    exact hne
  · simp only [Prod.snd_zero, add_zero, norm_smul]
    fgrow [hξ, h.valid.bSize]
  · have hyz := (h.valid.works.and hz).mono fun h =>
      h.1.zone_mono (show (3 : ℝ)/4 ≤ 1 by norm_num) (h.1.cut_tsupport mask_width h.2)
    have hx := (lift_jet (f := id) h.valid (h.valid.stretch_jet hyz)).map (spCLM 3)
    have hd : AllJetAt sharp 1 (fun u => sp (lift c y u) ⬝ᵥ (ξ + u.2.2)) 0 := by
      refine AllJetAt.sum (f := fun i u => sp (lift c y u) i * (ξ + u.2.2) i) ?_
      intro i _
      simpa only [one_mul] using! (hx.apply i).mul (hv.apply i)
    simpa only [one_mul] using (lift_jet (f := fun y => c.tau (y 0)) h.valid
      (h.valid.tau_jet _)).mul hd

theorem price_cut_root (h : Lit c g) (j : Hy ℤ) (y : Hy (V 4))
    {ξ : Hy (V 3)} (hξ : ‖ξ‖ ≐[sharp] 1) :
    AllJetAt sharp 1 (fun u => c.cut (1/2) (3/4) (lift c y u) *
      c.root g j (lift c y u) (ξ + u.2.2)) 0 := by
  by_cases hy : Ev (y ∈ tsupport (c.cut (1/2) (3/4)))
  · simpa only [one_mul] using
      (lift_jet h.valid (h.valid.cut_jet mask_width _)).mul (price_root h j hy hξ)
  · refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hy] with _ hy
    have htl : Tendsto (lift c y) (𝓝 0) (𝓝 y) := by
      simpa only [lift_zero] using (lift_continuous c y).tendsto 0
    filter_upwards [htl.eventually (notMem_tsupport_iff_eventuallyEq.mp hy)] with u hu
    rw [hu]; exact zero_mul _

end

theorem ham_wrap {c : Chart} (hs : Cyl.Short (c.cut (1/2) (3/4))) (g : Tensor) (j : ℤ)
    (t : ℝ) (z : PS 3) (y : V 4) (hy : ‖y‖ < 3/4)
    (he : Cyl.wrap (tx t z.1) = Cyl.wrap y) :
    c.ham g j t z = c.D * c.cut (1/2) (3/4) y * c.root g j y z.2 := by
  dsimp only [ham]
  rw [he]
  exact (hs.of_vanish (g := fun y => c.D * c.cut (1/2) (3/4) y * c.root g j y z.2)
    (fun y h => by rw [h, mul_zero, zero_mul])).wrap_eq hy

section

variable [Freq] [Later] {c : Hy Chart} {g : Hy Tensor} {p : Hy ℝ}

theorem price_ham (h : Lit c g) (j : Hy ℤ) (hp : Ev (0 < p))
    (t : Hy ℝ) (x : Hy (V 3)) {ξ : Hy (V 3)} (hξ : ‖ξ‖ ≐[sharp] p) :
    TGoodAt sharp c.D p 1 (c.D * p) (c.ham g j) t x ξ := by
  have hnorm : ‖p⁻¹ • ξ‖ ≐[sharp] 1 := by
    simp only [norm_smul]; fgrow [hp, hξ]
  let y : Hy (V 4) := Cyl.wrap (tx t x)
  have hj := (price_cut_root h j y hnorm).const_smul (.refl (c.D * p))
  simp only [mul_one, smul_eq_mul] at hj
  refine hj.congr ?_
  filter_upwards [(h.valid.screen mask_width).short, hp] with _ hs hp
  obtain ⟨i, hi⟩ := Cyl.exists_wrap_grid (tx t x)
  have hy : ∀ᶠ u in 𝓝 (0 : Input), ‖lift c y u‖ < 3/4 :=
    (lift_continuous c y).norm.continuousAt.eventually (gt_mem_nhds (by
      dsimp only
      rw [lift_zero]
      exact (Cyl.norm_wrap _).trans_lt (by norm_num)))
  filter_upwards [hy] with u hu
  rw [ham_wrap hs _ _ _ _ _ hu]
  · dsimp only
    conv_lhs =>
      rw [show ξ + p • u.2.2 = p • (p⁻¹ • ξ + u.2.2) by
        rw [smul_add, smul_inv_smul₀ hp.ne']]
    rw [root_smul _ _ _ _ _ hp.le]
    ring
  · simp only [inv_one, one_smul, tx_add, lift, y, stretch_tx, tx_zero, sp_tx,
      ← hi, add_right_comm (tx t x) _ (tx _ _), Cyl.wrap_grid]

theorem Lit.symbol (h : Lit c g) (j : Hy ℤ) {b : Budget} (hb : sharp ≤ b)
    (hp : Ev (0 < p))
    (t : Hy ℝ) (x : Hy (V 3)) {ξ : Hy (V 3)} (hξ : ‖ξ‖ ≐[b] p) :
    TGoodAt b c.D p 1 (c.D * p) (c.ham g j) t x ξ := by
  have hn : Ev (0 < ‖ξ‖) := by fgrow [hξ, hp]
  exact (((price_ham h j hn t x (ξ:=ξ) ⟨.rfl, .rfl⟩).mono_budget hb).rescale
    (h.valid.dPos.mono fun h => h.ne') (hn.mono fun h => h.ne') (.of_forall one_ne_zero)
    .rfl hξ.2 .rfl).mono (by fgrow [hξ])

theorem Lit.symbol_fast (h : Lit c g) (j : Hy ℤ) {b : Budget} (hb : sharp ≤ b)
    (hp : Ev (0 < p)) (hd : c.D ≲[b] 1)
    (t : Hy ℝ) (x : Hy (V 3)) {ξ : Hy (V 3)} (hξ : ‖ξ‖ ≐[b] p) :
    TGoodAt b 1 p 1 p (c.ham g j) t x ξ :=
  ((h.symbol j hb hp t x hξ).rescale (h.valid.dPos.mono fun h => h.ne')
    (hp.mono fun h => h.ne') (.of_forall one_ne_zero) hd .rfl .rfl).mono (by fgrow [hd])

theorem Lit.smooth (h : Lit c g) (j : Hy ℤ) : HamSmooth (c.ham g j) := by
  intro k
  have cd : Ev (∀ t z, z.2 ≠ 0 → ContDiffAt ℝ k (Function.uncurry (c.ham g j)) (t, z)) := by
    refine ev_forall.mpr fun t => ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    have hn := hz.mono norm_pos_iff.mpr
    exact (price_ham h j hn t z.1 (ξ:=z.2) ⟨.rfl, .rfl⟩).cd (h.valid.dPos.mono fun h => h.ne')
      (hn.mono fun h => h.ne') (.of_forall one_ne_zero) k
  filter_upwards [cd] with _ cd
  refine ⟨@fun _ _ _ hz => cd _ _ hz, ?_, ?_⟩
  · intro t _ z _ r hr
    simp only [ham, dilPhase, root_smul _ _ _ _ _ hr.le, Real.rpow_one, smul_eq_mul]
    ring
  · intro t _ z _ i
    simp only [ham, deckPhase]
    have e : tx t (z.1 + grid i) = tx t z.1 + grid (Fin.cons 0 i) := by
      rw [gridCons, ← tx_add, Int.cast_zero, add_zero]
    rw [e, Cyl.wrap_grid]

/-!
## Stability under negligible change
-/

theorem fuzz_chord {a a' : Hy (EAlg.Ten ℝ)} (ha : Halo 2 {a | Sliced (EAlg.mat a)} a)
    (hf : Tiny ‖a' - a‖) {p : Hy (V 3)} (hp : Tame ‖p‖) :
    Tiny ‖Bichar.ham (EAlg.mat a') p - Bichar.ham (EAlg.mat a) p‖ := by
  have hn : Ev (0 < ‖p‖) := by fgrow [hp]
  let q : Hy (V 3) := ‖p‖⁻¹ • p
  have hq : ‖q‖ ≐[sharp] 1 := by simp only [q, norm_smul]; fgrow [hn]
  have hk (z : Hy (EAlg.Ten ℝ)) (hz : ‖z - a‖ ≺[sharp] 1) :
      AllJetAt sharp 1 (fun w => Bichar.ham (EAlg.mat w) q) z :=
    have hz' := ha.perturb_norm hz
    ((AllJetAt.id hz'.bound).prodMk (.const hq.1)).comp_left (chord_jet hz' hq)
  have hg : ‖a' - a‖ ≺[sharp] 1 := by
    fgrow [hf, sharp_le, subpow_le_poly]
  have hl := lip_of_halo hk hg
  have he : Ev (Bichar.ham (EAlg.mat a') p - Bichar.ham (EAlg.mat a) p =
      ‖p‖ * (Bichar.ham (EAlg.mat a') q - Bichar.ham (EAlg.mat a) q)) := by
    filter_upwards [hn] with _ hn
    dsimp only [q]
    rw [mul_sub, ← Bichar.ham_smul _ _ hn.le, ← Bichar.ham_smul _ _ hn.le,
      smul_inv_smul₀ hn.ne']
  fgrow [he, hl, hf, hp, sharp_le, subpow_le_poly]

theorem dPoly (h : Valid c) : c.D ≲[poly] 1 :=
  h.dMid.mono (h.mid_subpow.trans subpow_le_poly)

theorem fuzz_local (h : Lit c g) {g' : Hy Tensor} (hf : g' ≋ g)
    (j : Hy ℤ) (t : Hy ℝ) {z : Hy (PS 3)} (hz : Tame ‖z.2‖) :
    Tiny ‖c.ham g' j t z - c.ham g j t z‖ := by
  let y : Hy (V 4) := Cyl.wrap (tx t z.1)
  let x : Hy (V 4) := c.phys j y
  simp only [ham, root, ← mul_sub, sub_sub_sub_cancel_right, norm_mul]
  by_cases hk : Ev (c.cut (1/2) (3/4) y ≠ 0)
  · have hx : Ev (x ≠ 0) := by
      filter_upwards [h.valid.works, hk] with _ hc hk using
        hc.phys_ne (hc.cut_zone mask_width hk) j
    have hp : Tame ‖c.B⁻¹ • z.2‖ := by
      simp only [norm_smul]
      fgrow [hz, h.valid.bSize, sharp_le, subpow_le_poly]
    have hw := fuzz_chord (h.metric hx) (by simpa only [dist_eq_norm] using hf x) hp
    dsimp only [x, y] at hw
    have hb := (h.valid.screen mask_width).sup y
    dsimp only [y] at hb
    fgrow [hw, hb, dPoly h.valid, sharp_le, subpow_le_poly]
  · refine Tiny.of_zero ?_
    filter_upwards [ev_not.mpr hk] with _ hk
    rw [show c.cut _ _ _ = 0 from not_ne_iff.mp hk]
    simp

theorem poly_local (h : Lit c g) (j : Hy ℤ) (t : Hy ℝ)
    {z : Hy (PS 3)} (hz : Tame ‖z.2‖) :
    AllJetAt poly 1 (c.ham g j t) z := by
  have hu := (h.symbol_fast j (sharp_le.trans subpow_le_poly)
    (.of_forall one_pos) (dPoly h.valid) t z.1 hz).slice
  unfold GoodAt at hu
  simp only [inv_one, one_smul] at hu
  exact jet_at_add.mp hu

def vfMap : (PS 3 →L[ℝ] ℝ) →L[ℝ] PS 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun L => (fun i => L (0, Pi.single i 1), fun i => -L (Pi.single i 1, 0))
    map_add' := fun _ _ => Prod.ext (funext fun _ => rfl)
      (funext fun _ => neg_add ..)
    map_smul' := fun c _ => Prod.ext (funext fun _ => rfl)
      (funext fun _ => (smul_neg c _).symm)
  }

theorem Lit.fuzz_vf (h : Lit c g) {g' : Hy Tensor} (hn : CNice sharp 1 1 g') (hf : g ≋ g')
    (j : Hy ℤ) (t : Hy ℝ) {z : Hy (PS 3)} (hz : Tame ‖z.2‖) :
    Tiny (dist (hamVF (c.ham g j t) z) (hamVF (c.ham g' j t) z)) := by
  have h' : Lit c g' := by
    refine ⟨h.valid, hn, fun x hx => (h.metric hx).perturb ?_⟩
    fgrow [hf.symm x, sharp_le, subpow_le_poly]
  let s : Hy (Set (PS 3)) := {w | ‖z.2‖ / 2 ≤ ‖w.2‖ ∧ ‖w.2‖ ≤ 2 * ‖z.2‖}
  have hw (w : Hy (PS 3)) (hw : Ev (w ∈ s)) : Tame ‖w.2‖ := by
    obtain ⟨hl, hr⟩ := ev_and.mp hw
    fgrow [hz, hl, hr]
  have hc : InterpCone poly (fun w => Ev (w ∈ s)) z 1 := by
    refine InterpCone.halo.mono fun w hw => ?_
    have he : Ev (‖w-z‖ ≤ ‖z.2‖ / 2) := by fgrow [hw, hz]
    filter_upwards [he] with _ he
    have hww := (abs_norm_sub_norm_le w.2 z.2).trans
      ((norm_snd_le (w-z)).trans he)
    constructor <;> linarith only [(abs_le.mp hww), norm_nonneg z.2]
  let F : Hy (PS 3 → ℝ) := c.ham g j t - c.ham g' j t
  have ht : Tiny (jnorm 1 F z) :=
    tiny_iff_little.mpr (hc.jnorm_little (.const 2)
      (fun w hs => (fuzz_local h' hf j t (hw w hs)).little)
      (fun w hs => ((poly_local h j t (hw w hs)).sub (poly_local h' j t (hw w hs))) _)
      (.of_forall fun [_i : UIdx] => by decide))
  have he : Ev (dist (hamVF (c.ham g j t) z) (hamVF (c.ham g' j t) z) ≤
      ‖vfMap‖ * jnorm 1 F z) := by
    filter_upwards [(poly_local h j t hz 1).cd, (poly_local h' j t hz 1).cd] with _ h₁ h₂
    have e := (vfMap.le_opNorm (fderiv ℝ F z)).trans
      (mul_le_mul_of_nonneg_left (fderiv_le_jnorm (k := 1) le_rfl) (norm_nonneg _))
    dsimp only [F] at e
    rw [fderiv_sub (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp)), map_sub] at e
    rw [dist_eq_norm]
    exact e
  have hp : Ev (0 ≤ dist (hamVF (c.ham g j t) z) (hamVF (c.ham g' j t) z)) :=
    .of_forall dist_nonneg
  have hb := Budget.Bound.const (b := poly) ‖vfMap‖
  fgrow [he, ht, hp, hb]

end

/-!
## Vector field and canonical lift
-/

structure Flying (c : Chart) (g : Tensor) : Prop where
  works : c.Works
  ready : Damping.driver.Ready g
  speed : ∀ x, x ≠ 0 → ∀ p, p ≠ 0 → rad (Bichar.vel (Cyl.met g x) p) ≤ c.B / 100000
  ham (j : ℤ) : Hamilton univ 2 (c.ham g j)

theorem Fair.flying [Freq] [Later] {c : Hy Chart} {g : Hy Tensor}
    (h : Fair c g) : Ev (Flying c g) := by
  have hp : Ev (∀ j, HPath univ (2+1) 1 (c.ham g j)) :=
    ev_forall.mpr fun j => h.lit.smooth j (2+1)
  obtain ⟨_, -, _, -, hq⟩ := h.tranquil
  filter_upwards [h.valid.works, hq, h.speed, hp] with _ hw hq hs hp
  exact ⟨hw, hq.ready, hs, fun j =>
    ⟨isOpen_univ, isPreconnected_univ, by decide, hp j⟩⟩

theorem curve (x v : V 3) : ∃ L : ℝ → V 3, L 0 = x ∧ HasDerivAt L v 0 :=
  ⟨fun t => x + t • v, by simp, by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x⟩

namespace Flying

variable {c : Chart} {g : Tensor} (h : Flying c g) {j : ℤ} {t : ℝ} {z : PS 3}
include h

theorem dx (hz : z.2 ≠ 0) :
    DifferentiableAt ℝ (c.ham g j t) z :=
  (((h.ham j).path.cd (mem_univ t) hz).differentiableAt (by norm_num)).comp z
    ((differentiableAt_const _).prodMk differentiableAt_id)

theorem vel (hz : z.2 ≠ 0) :
    (hamVF (c.ham g j t) z).1 =
      let y := Cyl.wrap (tx t z.1)
      (c.D * c.cut (1/2) (3/4) y) •
        (c.B⁻¹ • Bichar.vel (Cyl.met g (c.phys j y)) z.2 -
          c.tau (y 0) • sp y) := by
  let y := Cyl.wrap (tx t z.1)
  let G := Cyl.met g (c.phys j y)
  funext i
  obtain ⟨L, h0, hL⟩ := curve z.2 (Pi.single i 1)
  refine ((h.dx hz).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 z.1).prodMk hL) (by simp [h0])).unique ?_
  simp only [Function.comp_def, Chart.ham, Pi.smul_apply, smul_eq_mul]
  rw [show Cyl.wrap (tx t z.1) = y from rfl]
  by_cases hk : c.cut (1/2) (3/4) y = 0
  · simp only [hk, mul_zero, zero_mul]
    exact hasDerivAt_const ..
  refine HasDerivAt.const_mul _ ?_
  have hs : Sliced G :=
    h.ready.base.good _ (h.works.phys_ne (h.works.cut_zone mask_width hk) j)
  have hd : DifferentiableAt ℝ (Bichar.ham G) z.2 :=
    ((Bichar.cd_ham (n := 1) hs hz).differentiableAt (by simp)).comp _
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hu := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL h0.symm
  rw [Bichar.fderiv_ham hs hz] at hu
  simp only [root, Bichar.ham_smul _ _ (inv_pos.mpr h.works.bPos).le]
  simpa using! (hu.const_mul c.B⁻¹).sub
    (((hasDerivAt_const 0 (sp y)).dotProduct hL).const_mul (c.tau (y 0)))

theorem speed_chart (hz : z.2 ≠ 0) : rad (hamVF (c.ham g j t) z).1 ≤ c.D := by
  let y := Cyl.wrap (tx t z.1)
  rw [h.vel hz, show Cyl.wrap (tx t z.1) = y from rfl]
  have hd := h.works.dPos
  have hb := h.works.bPos
  dsimp only
  by_cases hk : c.cut (1/2) (3/4) y = 0
  · simpa only [hk, mul_zero, zero_smul, rad_zero] using hd.le
  have hy := h.works.cut_zone mask_width hk
  rw [rad_smul, abs_of_nonneg (mul_nonneg hd.le (cut_nonneg ..)), mul_assoc]
  refine mul_le_of_le_one_right hd.le ((mul_le_of_le_one_left (rad_nonneg _) (cut_le_one ..)).trans ?_)
  refine (rad_sub_le ..).trans ?_
  rw [rad_smul, abs_of_pos (inv_pos.mpr hb), rad_smul]
  have h₁ := h.speed _ (h.works.phys_ne hy j) _ hz
  have h₂ := (h.works.b_rad_sp_le_rho y).trans hy.2.2
  apply le_of_mul_le_mul_left _ hb
  rw [mul_add, mul_inv_cancel_left₀ hb.ne', mul_left_comm c.B]
  linarith only [h₁, (mul_le_of_le_one_left (mul_nonneg hb.le (rad_nonneg _))
    (c.abs_tau_lt (y 0)).le).trans h₂, hb]

theorem force (hz : z.2 ≠ 0) (hy : tx t z.1 ∈ c.zone (1/3)) :
    (hamVF (c.ham g j t) z).2 = c.D • (c.R j t •
      Bichar.force (Cyl.met g) (c.phys j (tx t z.1)) z.2 + c.tau t • z.2) := by
  let y := tx t z.1
  let x := c.phys j y
  let f (x : V 4) := Bichar.ham (Cyl.met g x) z.2
  have hx : x ≠ 0 :=
    h.works.phys_ne (h.works.zone_mono (by norm_num) hy) j
  have hd : DifferentiableAt ℝ f x := by
    have hm : DifferentiableAt ℝ (Cyl.met g) x :=
      EAlg.mat.differentiableAt.comp x ((h.ready.cd _ hx).differentiableAt (by simp))
    exact ((Bichar.cd_ham (n := 1) (h.ready.base.good _ hx) hz).differentiableAt
      (by simp)).comp (f := fun x => (Cyl.met g x, z.2)) x (hm.prodMk (differentiableAt_const _))
  funext i
  let v : V 3 := Pi.single i (1 : ℝ)
  obtain ⟨L, h0, hL⟩ := curve z.1 v
  have hw : Width (1/3) (1/2) := by constructor <;> norm_num
  have ht := (hasDerivAt_const 0 t).tx hL
  have hu := ((c.contDiff_phys (n := 1) j).differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq
    0 ht (by simp [h0, y])
  rw [fderiv_phys, tx_zero, mul_zero, mul_zero, zero_smul, add_zero, sp_tx] at hu
  have hm := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp [x, y, h0])
  have hu' := ((hm.const_mul c.B⁻¹).sub
    ((hL.dotProduct (hasDerivAt_const 0 z.2)).const_mul (c.tau t))).const_mul c.D
  have he := ((h.dx (t := t) (j := j) hz).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hL.prodMk (hasDerivAt_const 0 z.2)) (by simp [h0])).unique
    (hu'.congr_of_eventuallyEq (by
      filter_upwards [ht.continuousAt (by simpa only [h0] using h.works.zone_mem hw.lt hy)]
        with u hu
      have he := h.works.ham_eq g j (show tx t (L u) ∈ c.zone (1/2) from hu) z.2
      rw [root, tx_zero, sp_tx, Bichar.ham_smul _ _ (inv_nonneg.mpr h.works.bPos.le)] at he
      exact he))
  rw [map_smul, show tx 0 (c.B • v) = c.B • tx 0 v by rw [← tx_smul, mul_zero],
    map_smul] at he
  have hv : fderiv ℝ f x (tx 0 v) = - Bichar.force (Cyl.met g) x z.2 i := by
    simpa [v] using neg_eq_iff_eq_neg.mp (Bichar.force_dot (Cyl.met g) x z.2 v).symm
  rw [hv] at he
  dsimp only [hamVF]
  rw [he]
  simp [v, x, y]
  field_simp [h.works.bPos.ne']
  ring

theorem velocity (hz : z.2 ≠ 0) (hy : tx t z.1 ∈ c.zone (1/3)) :
    fderiv ℝ (c.phys j) (tx t z.1) (tx 1 (hamVF (c.ham g j t) z).1) =
      (c.D * c.R j t) • Bichar.tang (Cyl.met g (c.phys j (tx t z.1))) z.2 := by
  have hc := h.works.cut_one mask_width (h.works.zone_mono (by norm_num) hy)
  rw [fderiv_phys, h.vel hz, h.works.wrap_eq (h.works.zone_mono (by norm_num) hy)]
  simp only [sp_tx, tx_zero, hc, mul_one, Bichar.tang]
  rw [mul_comm c.D (c.R j t), mul_smul (c.R j t), ← tx_smul 1, mul_one,
    smul_sub, mul_comm (c.tau t) c.D, mul_smul, sub_add_cancel,
    smul_comm c.D c.B⁻¹, smul_inv_smul₀ h.works.bPos.ne']

theorem canonical : Canonical c g := by
  intro j x p hp hx
  let y := c.coords j x
  let t := y 0
  let r := c.R j t
  let F := Bichar.force (Cyl.met g) x p
  let z : PS 3 := (sp y, (c.B * r) • p)
  let v := hamVF (c.ham g j t) z
  change _ = (c.rho y / c.D) • (tx 1 v.1, v.2)
  have hbr := mul_pos h.works.bPos (c.R_pos j t)
  have hz : z.2 ≠ 0 := smul_ne_zero hbr.ne' hp
  have e : tx t z.1 = y := tx_sp y
  have hy : tx t z.1 ∈ c.zone (1/3) := e.symm ▸ (h.works.zone_mono (by norm_num) hx)
  have xy : c.phys j y = x := h.works.phys_coords ..
  obtain ⟨P, h0, hP⟩ := curve p ((c.D * r) • F)
  obtain ⟨L, hL0, hL⟩ := curve z.1 v.1
  have ht := (hasDerivAt_id' (0 : ℝ)).const_add t
  have hy' := ht.tx hL
  have hX := ((c.contDiff_phys (n := 1) j).differentiable (by simp)
    (tx t z.1)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hy' (by simp [hL0])
  have hz₂ : z.2 = (c.B * r) • p := rfl
  rw [h.velocity hz hy, e, xy, hz₂, Bichar.tang_smul _ _ hbr] at hX
  have hC := ((h.works.contDiff_phaseCoords (n := 1) j).differentiable
    (by simp) (x, p)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hX.prodMk hP)
    (by simp only [add_zero, hL0, h0, e, xy, Function.comp_apply])
  have hR := ((c.hasDerivAt_R j (t+0)).comp 0 ht).const_mul c.B
  simp only [Function.comp_def, phaseCoords, h.works.coords_phys, tx_zero] at hC
  have he := hC.unique (hy'.prodMk (hR.smul hP))
  simp only [h0, Function.comp_apply, add_zero, mul_one] at he
  have hv : v.2 = (c.B * c.R j t) • (c.D * r) • F +
      (c.B * (c.R j t * c.tau t * c.D)) • p := by
    dsimp only [v]
    rw [h.force hz hy, e, xy, hz₂, Bichar.force_smul _ _ _ hbr.le]
    dsimp only [r, F]
    module
  have hr : rad x = (c.rho y / c.D) * (c.D * r) := by
    conv_lhs => rw [← xy, rad_phys]
    rw [← mul_assoc, div_mul_cancel₀ _ h.works.dPos.ne', mul_comm]
  rw [hr, mul_smul, map_smul, hv]
  exact congrArg (_ • ·) he

end Flying

/-!
## Propagation of the barriers
-/

theorem march {s t : ℝ} (hs : s ∈ uIcc 0 t)
    {P : Set ℝ} (hc : IsClosed P) (h : s ∈ P)
    (next : ∀ u ∈ uIcc s t, u ∈ P → ∀ᶠ v in 𝓝[≠] u, u ∈ uIcc 0 v → v ∈ P) :
    uIcc s t ⊆ P := by
  rcases mem_uIcc.mp hs with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · rw [uIcc_of_le ht] at *
    refine (hc.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h
      (fun u ⟨h, h₁, h₂⟩ => ?_)
    filter_upwards [(next u ⟨h₁, h₂.le⟩ h).filter_mono (nhdsGT_le_nhdsNE _),
      self_mem_nhdsWithin] with v hv hlt
    exact hv (mem_uIcc.mpr (.inl ⟨hs.trans h₁, (show u < v from hlt).le⟩))
  · rw [uIcc_of_ge ht] at *
    suffices hd : @Icc ℝᵒᵈ _ s t ⊆ P from fun u ⟨h₁, h₂⟩ => hd ⟨h₂, h₁⟩
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (α := ℝᵒᵈ)
      (IsClosed.inter hc isClosed_Icc) h (fun u ⟨h, h₁, h₂⟩ => ?_)
    filter_upwards [(next u ⟨h₂.le, h₁⟩ h).filter_mono (nhdsLT_le_nhdsNE _),
      self_mem_nhdsWithin] with v hv hlt
    exact hv (mem_uIcc.mpr (.inr ⟨le_of_lt hlt, le_trans h₁ hs⟩))

theorem Works.phys_nonneg {c : Chart} (h : c.Works) {y : V 4} (j : ℤ) (hy : 0 ≤ y 0) :
    0 ≤ c.phys j y 0 := by
  rw [phys_time]
  exact mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (mul_nonneg h.dPos.le hy))

theorem Works.phys_nonpos {c : Chart} (h : c.Works) {y : V 4} (j : ℤ) (hy : y 0 ≤ 0) :
    c.phys j y 0 ≤ 0 := by
  rw [phys_time]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.sinh_nonpos_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos h.dPos.le hy))

namespace Flying

variable {c : Chart} {g : Tensor} (h : Flying c g) {j : ℤ} {s t : ℝ}
include h

theorem tang {x : V 4} (hx : x ≠ 0) {p : V 3} (hp : p ≠ 0) :
    rad (Bichar.tang (Cyl.met g x) p) < c.B/20000 := by
  apply (rad_le _).trans_lt
  rw [Bichar.tang, norm_tx]
  have hv := (norm_le_rad _).trans (h.speed x hx p hp)
  norm_num
  rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rcases max_choice 1 ‖Bichar.vel (Cyl.met g x) p‖ with e | e <;>
    rw [e] <;> linarith only [hv, h.works.bLarge]

theorem barrier {δ : ℝ} (hδ : 0 ≤ δ) (hu : δ ≤ 1)
    (hs : s ∈ uIcc 0 t) (ht : t ∈ interval)
    {z : PS 3} (hb : δ ≤ c.barrier (tx s z.1)) (hz : z.2 ≠ 0) :
    ∀ u ∈ uIcc s t, δ ≤ c.barrier (tx u (ray (c.ham g j) s z u).1) := by
  let w := ray (c.ham g j) s z
  let y := fun u => tx u (w u).1
  let X := c.phys j ∘ y
  have hy u := (hasDerivAt_id' u).tx ((h.ham j).ray_deriv (mem_univ s) hz (mem_univ u)).fst
  have hc : Continuous y := continuous_iff_continuousAt.mpr fun u => (hy u).continuousAt
  refine fun u h₁ => march hs (isClosed_le continuous_const
    (c.continuous_barrier.comp hc)) (by simpa [y, w]) ?_ h₁
  intro u hut hub
  have hi : u ∈ interval :=
    uIcc_subset_Icc (uIcc_subset_Icc (by constructor <;> norm_num) ht hs) ht hut
  have hym : y u ∈ c.zone (1/4) := h.works.zone_interval hi (hδ.trans hub)
  have hx := h.works.phys_ne (h.works.zone_mono (by norm_num) hym) j
  have hd := ((c.contDiff_phys (n := 1) j).differentiable (by simp) (y u)).hasFDerivAt.comp_hasDerivAt
    (f := y) u (hy u)
  have hw := (h.ham j).ray_ne (mem_univ s) hz (mem_univ u)
  rw [h.velocity hw (h.works.zone_mono (by norm_num) hym)] at hd
  have hl : ∀ᶠ v in 𝓝[≠] u, rad (slope X u v) < c.B/20000 * slope X u v 0 := by
    refine hd.tendsto_slope (U := {w | rad w < c.B/20000 * w 0}) ?_
    apply (isOpen_lt continuous_rad (continuous_const.mul (continuous_apply 0))).mem_nhds
    have hp := mul_pos h.works.dPos (c.R_pos j u)
    simp only [mem_ofPred_eq, Pi.mul_apply, rad_smul, abs_of_pos hp, Pi.smul_apply, smul_eq_mul,
      Bichar.tang_time, mul_one]
    rw [mul_comm (c.B/20000)]
    exact mul_lt_mul_of_pos_left (h.tang hx hw) hp
  filter_upwards [hl] with v hv huv
  have e : X v - X u = (v-u) • slope X u v := (sub_smul_slope X u v).symm
  have e' : |X v 0| - |X u 0| = |v-u| * slope X u v 0 := by
    have pos (x : ℝ) (hx : 0 ≤ x) : 0 ≤ X x 0 := h.works.phys_nonneg j hx
    have neg (x : ℝ) (hx : x ≤ 0) : X x 0 ≤ 0 := h.works.phys_nonpos j hx
    rcases mem_uIcc.mp huv with ⟨h₁, h₂⟩|⟨h₂, h₁⟩
    · rw [abs_of_nonneg (pos _ (h₁.trans h₂)), abs_of_nonneg (pos _ h₁),
        abs_of_nonneg (sub_nonneg.mpr h₂)]
      exact congrFun e 0
    · rw [abs_of_nonpos (neg _ (h₂.trans h₁)), abs_of_nonpos (neg _ h₁),
        abs_of_nonpos (sub_nonpos.mpr h₂), neg_mul, neg_sub_neg, ← neg_sub]
      exact congrArg Neg.neg (congrFun e 0)
  have hs : rad (X v - X u) ≤ c.B/20000 * (|X v 0| - |X u 0|) := by
    rw [e, e', rad_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv.le (abs_nonneg _)
  have he := nonneg_of_mul_nonneg_right ((rad_nonneg _).trans hs)
    (div_pos h.works.bPos (by norm_num))
  exact h.works.barrier_cone (sub_nonneg.mp he) hs hu hub

end Flying

open Damping

/-!
## Matching to driver flow
-/

/-- A ray leg entirely in the true chart. -/
def Clear (c : Chart) (g : Tensor) (j : ℤ) (s : ℝ) (z : PS 3) (t : ℝ) (a : ℝ) : Prop :=
  z.2 ≠ 0 ∧ ∀ u ∈ uIcc s t, tx u (ray (c.ham g j) s z u).1 ∈ c.zone a

def pane (c : Chart) (j : ℤ) (t : ℝ) (z : PS 3) : Driver.Pt :=
  (c.phys j (tx t z.1), dir z.2)

def shutter (c : Chart) (g : Tensor) (j : ℤ) (t : ℝ) (z : PS 3) : ℝ :=
  c.D / c.rho (tx t z.1) / driver.pace g (c.pane j t z)

/-- Time on the paced gas flow corresponding to a ray leg. -/
def clock (c : Chart) (g : Tensor) (j : ℤ) (s : ℝ) (z : PS 3) (t : ℝ) : ℝ :=
  ∫ u in s..t, c.shutter g j u (ray (c.ham g j) s z u)

theorem clock_self (c : Chart) (g : Tensor) (j : ℤ) (s : ℝ) (z : PS 3) :
    c.clock g j s z s = 0 :=
  intervalIntegral.integral_same

section Roll

variable {d : Driver} {g : Tensor}

theorem rewind_deriv (hr : d.Ready g)
    {X : ℝ → Driver.Pt} {p : ℝ → ℝ} {u v : ℝ} (hx : X u ∈ Driver.domain)
    (hX : HasDerivAt X (v • d.field g (X u)) u) (hp : HasDerivAt p v u) :
    HasDerivAt (fun t => d.flow g (-p t) (X t)) 0 u := by
  have cd2 : ∀ x ∈ Cyl.X, ContDiffAt ℝ ((↑(1 : ℕ))+1) g x := by
    simpa only [Nat.cast_one, one_add_one_eq_two] using hr.cd
  have hd := ((hr.cd_flow (k := 1) cd2 _ hx (-p u)).differentiableAt (by simp)).hasFDerivAt
  have he := (hr.flow_deriv hx 0).scomp_of_eq u (hp.sub_const (p u)) (by simp)
  rw [hr.flow_zero hx] at he
  have hconst := hd.comp_hasDerivAt_of_eq u (hp.neg.prodMk he) (by simp [hr.flow_zero hx])
  have h := hd.comp_hasDerivAt u (hp.neg.prodMk hX)
  suffices he : fderiv ℝ (Function.uncurry (d.flow g)) (-p u, X u)
      (-v, v • d.field g (X u)) = 0 by
    rw [he] at h
    exact h
  refine hconst.unique ((hasDerivAt_const _ (d.flow g (-p u) (X u))).congr_of_eventuallyEq
    (.of_forall fun t => ?_))
  dsimp only [Function.comp_apply, Function.uncurry]
  rw [← hr.flow_add hx, Pi.neg_apply, show -p t + (p t - p u) = -p u by ring]

theorem arrive (hr : d.Ready g) {X : ℝ → Driver.Pt} {p v : ℝ → ℝ} {s t : ℝ}
    (hp0 : p s = 0)
    (hx : ∀ u ∈ uIcc s t, X u ∈ Driver.domain)
    (hX : ∀ u ∈ uIcc s t, HasDerivAt X (v u • d.field g (X u)) u)
    (hp : ∀ u ∈ uIcc s t, HasDerivAt p (v u) u) :
    d.flow g (p t) (X s) = X t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => rewind_deriv hr (hx u hu) (hX u hu) (hp u hu)) intervalIntegrable_const
  rw [intervalIntegral.integral_zero, hp0, neg_zero,
    hr.flow_zero (hx s left_mem_uIcc)] at h
  rw [← sub_eq_zero.mp h.symm, ← hr.flow_add (hx t right_mem_uIcc),
    add_neg_cancel, hr.flow_zero (hx t right_mem_uIcc)]

end Roll

namespace Flying

variable {c : Chart} {g : Tensor} (h : Flying c g) {j : ℤ}
  {s t : ℝ} {z : PS 3}

local notation "H" => c.ham g j
local notation "w" => ray H s z

theorem cd_pane (hz : z.2 ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (c.pane j)) (t, z) :=
  ((c.contDiff_phys j).contDiffAt.comp _ (contDiffAt_fst.tx contDiffAt_snd.fst)).prodMk
    ((contDiffAt_dir hz).comp (t, z) contDiffAt_snd.snd)

include h

theorem pane_domain (hz : z.2 ≠ 0) (hy : tx t z.1 ∈ c.zone (1/3)) :
    c.pane j t z ∈ Driver.domain :=
  ⟨h.works.phys_ne (h.works.zone_mono (by norm_num) hy) _, dir_eq_zero.not.mpr hz⟩

theorem cd_shutter (hz : z.2 ≠ 0) (hy : tx t z.1 ∈ c.zone (1/3)) :
    ContDiffAt ℝ 1 (Function.uncurry (c.shutter g j)) (t, z) := by
  have hr := h.works.rho_pos (h.works.zone_mono (by norm_num) hy)
  have hd := h.pane_domain (j := j) hz hy
  have hx := (c.contDiffAt_rho (n := 1) hr).comp (f := fun x : ℝ × PS 3 => tx x.1 x.2.1)
    (t, z) (contDiffAt_fst.tx contDiffAt_snd.fst)
  have hp := h.ready.cd_pace (k := 1) (fun x hx => (h.ready.cd x hx).of_le (by norm_num)) _ hd
  have hp' := hp.comp (f := Function.uncurry (c.pane j)) (t, z) (cd_pane hz)
  simp only [Nat.cast_one] at hp'
  exact (contDiffAt_const.div hx hr.ne').div hp' (h.ready.pace_pos hd).ne'

theorem ray_ne (hz : z.2 ≠ 0) : (w t).2 ≠ 0 :=
  (h.ham j).ray_ne trivial hz trivial

theorem cd_ray (hz : z.2 ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (ray H s)) (z, t) :=
  (((h.ham j).cd_ray (mem_univ s) hz (mem_univ t)).comp
    (f := fun zt => (s, zt)) (z, t)
    (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)

variable (hv : Clear c g j s z t (1/3))
include hv

theorem cd_path (u : ℝ) (hu : u ∈ uIcc s t) :
    ContDiffAt ℝ 1 (fun p : PS 3 × ℝ => c.shutter g j p.2 (ray H s p.1 p.2)) (z, u) :=
  (h.cd_shutter (j := j) (h.ray_ne hv.1) (hv.2 u hu)).comp
    (f := fun p => (p.2, ray H s p.1 p.2)) (z, u) (contDiffAt_snd.prodMk (h.cd_ray hv.1))

theorem diff_clock :
    DifferentiableAt ℝ (fun z => c.clock g j s z t) z := by
  have hb : ContDiffAt ℝ 1 (fun z => ∫ u in uIcc s t,
      c.shutter g j u (ray H s z u)) z :=
    contDiffAt_setIntegral_compact isCompact_uIcc (h.cd_path hv) (by simp)
  apply ContDiffAt.differentiableAt (n := 1) _ (by simp)
  rcases le_total s t with he | he
  · simp_rw [uIcc_of_le he, MeasureTheory.integral_Icc_eq_integral_Ioc] at hb
    simp_rw [clock, intervalIntegral.integral_of_le he]
    exact hb
  · simp_rw [uIcc_of_ge he, MeasureTheory.integral_Icc_eq_integral_Ioc] at hb
    simp_rw [clock, intervalIntegral.integral_of_ge he]
    exact hb.neg

theorem clock_deriv (u : ℝ) (hu : u ∈ uIcc s t) :
    HasDerivAt (c.clock g j s z) (c.shutter g j u (w u)) u := by
  have hc (v) (hx : v ∈ uIcc s t) :
      ContDiffAt ℝ 1 (fun u => c.shutter g j u (w u)) v :=
    (h.cd_path hv v hx).comp (f := fun u => (z, u)) v (contDiffAt_const.prodMk contDiffAt_id)
  refine intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable (fun v hx =>
      (hc v (uIcc_subset_uIcc_left hu hx)).continuousAt.continuousWithinAt)) ?_
    (hc u hu).continuousAt
  obtain ⟨S, hS, ho, hu⟩ := mem_nhds_iff.mp ((hc u hu).eventually (by simp))
  refine ContinuousOn.stronglyMeasurableAtFilter ho (fun v hv => ?_) u hu
  have h := hS hv
  simp only [mem_ofPred_eq] at h
  exact h.continuousAt.continuousWithinAt

end Flying

/-!
## Matching identities

On a true ray, the position and projected momentum in physical
variables advance by the driver vector field times `shutter`.
The rate for log J times the shutter equals twice the derivative
of radial log plus four times the derivative of
`log (rad ξ / R)`, giving the identity with `action`.
-/

def action (c : Chart) (j : ℤ) (t : ℝ) (z : PS 3) : ℝ :=
  2 * Real.log (rad (c.pane j t z).1) +
    4 * (Real.log (rad z.2) - Real.log (c.R j t))

theorem dot_self {ξ : V 3} (h : ξ ≠ 0) : dir ξ ⬝ᵥ ξ = rad ξ := by
  rw [dir, smul_dotProduct, ← rad_sq, smul_eq_mul, sq,
    inv_mul_cancel_left₀ (rad_eq_zero.not.mpr h)]

namespace Flying

variable {c : Chart} {g : Tensor} (h : Flying c g) {j : ℤ}
  {s t : ℝ} {z : PS 3}
include h

theorem path {w : ℝ → PS 3}
    (hw : HasDerivAt w (hamVF (c.ham g j t) (w t)) t)
    (hξ : (w t).2 ≠ 0) (hy : tx t (w t).1 ∈ c.zone (1/3)) :
    HasDerivAt (fun u => c.pane j u (w u))
      (c.shutter g j t (w t) • driver.field g (c.pane j t (w t))) t ∧
    HasDerivAt (fun u => c.action j u (w u))
      (c.shutter g j t (w t) * driver.pace g (c.pane j t (w t)) *
        Driver.rate g (c.pane j t (w t))) t := by
  let x := c.phys j (tx t (w t).1)
  let ξ := (w t).2
  let G := Cyl.met g x
  let e := Gas.jet (Cyl.met g) x
  let V := Bichar.tang G ξ
  let κ := c.D / c.rho (tx t (w t).1)
  let σ := c.D * c.tau t
  have hd := h.pane_domain (j := j) hξ hy
  have hx : x ≠ 0 := hd.1
  have hk : κ * rad x = c.D * c.R j t := by
    dsimp only [κ, x]
    have hr := h.works.rho_pos (h.works.zone_mono (by norm_num) hy)
    rw [rad_phys, tx_zero]
    field_simp
  rw [Driver.field, smul_smul, shutter, div_mul_cancel₀ _ (h.ready.pace_pos hd).ne']
  have hf := ((c.contDiff_phys (n := 1) j).differentiable (by simp)
    (tx t (w t).1)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).tx hw.fst)
  rw [h.velocity hξ hy, ← hk, mul_smul] at hf
  have hm : Gas.push G e ξ = rad x • Bichar.force (Cyl.met g) x ξ :=
    Gas.push_jet (EAlg.mat.differentiableAt.comp x
      ((h.ready.cd x hx).differentiableAt (by simp)))
      ((eventually_ne_nhds hx).mono fun y => h.ready.base.good y) hξ
  have hp : HasDerivAt (fun u => (w u).2) (κ • Gas.push G e ξ + σ • ξ) t := by
    rw [hm, ← mul_smul, hk, mul_smul, show σ = c.D * c.tau t from rfl, mul_smul, ← smul_add]
    exact (h.force (j := j) hξ hy) ▸ hw.snd
  constructor
  · have hu := (differentiableAt_dir hξ).hasFDerivAt.comp_hasDerivAt t hp
    rw [map_add, map_smul, Gas.fderiv_dir_push _ _ hξ, map_smul, fderiv_dir hξ,
      dot_self hξ, rad_smul_dir, sub_self, smul_zero, smul_zero, add_zero] at hu
    have qa : Bichar.tang G (dir ξ) = V :=
      Bichar.tang_smul _ _ (inv_pos.mpr (rad_pos_iff.mpr hξ))
    change HasDerivAt _ (κ • (rad x • Bichar.tang G (dir ξ), Gas.turn G e (dir ξ))) t
    rw [qa]
    exact hf.prodMk hu
  · have hx' : HasDerivAt (fun u => Real.log (rad (c.pane j u (w u)).1))
        (κ * (dir x ⬝ᵥ V)) t := by
      have hh := (differentiableAt_rad hx).hasFDerivAt.comp_hasDerivAt t hf
      have h1 := hh.log (rad_eq_zero.not.mpr hx)
      dsimp only [Function.comp_apply] at h1
      rw [map_smul, Gas.fderiv_rad_scaled hx, smul_eq_mul, ← mul_assoc,
        mul_div_cancel_right₀ _ (rad_eq_zero.not.mpr hx)] at h1
      exact h1
    have hp' : HasDerivAt (fun u => Real.log (rad (w u).2))
        (κ * Gas.gain G e ξ + σ) t := by
      have hh := (differentiableAt_rad hξ).hasFDerivAt.comp_hasDerivAt t hp
      have h1 := hh.log (rad_eq_zero.not.mpr hξ)
      dsimp only [Function.comp_apply] at h1
      rw [map_add, map_smul, map_smul, Gas.fderiv_rad_push _ _ hξ,
        fderiv_rad hξ, dot_self hξ, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← add_mul,
        mul_div_cancel_right₀ _ (rad_eq_zero.not.mpr hξ)] at h1
      exact h1
    have hr := (c.hasDerivAt_R j t).log (c.R_pos j t).ne'
    rw [show _ / c.R j t = σ by unfold σ; field_simp [(c.R_pos j t).ne']] at hr
    have he : Driver.rate g (c.pane j t (w t)) =
        2 * (dir x ⬝ᵥ V) + 4 * Gas.gain G e ξ :=
      Gas.rate_dir G e (dir x) ξ
    rw [he, mul_add, mul_left_comm κ 2, mul_left_comm κ 4]
    have hv := hp'.sub hr
    rw [add_sub_cancel_right] at hv
    exact (hx'.const_mul 2).add (hv.const_mul 4)

local notation "w" => ray (c.ham g j) s z

variable (hv : Clear c g j s z t (1/3))
include hv

theorem match_pane :
    driver.flow g (c.clock g j s z t) (c.pane j s z) =
      c.pane j t (w t) := by
  simpa only [ray_self] using arrive (X := fun u => c.pane j u (w u))
    (v := fun u => c.shutter g j u (w u)) h.ready (c.clock_self g j s z)
    (fun u hu => h.pane_domain (h.ray_ne hv.1) (hv.2 u hu))
    (fun u hu => (h.path ((h.ham j).ray_deriv trivial hv.1 trivial)
      (h.ray_ne hv.1) (hv.2 u hu)).1)
    (h.clock_deriv hv)

theorem log_J :
    Real.log (driver.J g (c.clock g j s z t) (c.pane j s z)) =
      c.action j t (w t) - c.action j s z := by
  have hz := hv.2 s left_mem_uIcc
  rw [ray_self] at hz
  have hd := h.pane_domain (j := j) hv.1 hz
  let f := fun u => Real.log (driver.J g (c.clock g j s z u) (c.pane j s z)) -
    c.action j u (w u)
  have hf (u : ℝ) (hu : u ∈ uIcc s t) : HasDerivAt f 0 u := by
    have hj := (h.ready.J_deriv hd (c.clock g j s z u)).log (h.ready.J_pos hd _).ne'
    -- evaluate at clock(u)
    have hk := hj.comp u (h.clock_deriv hv u hu)
    have hm : Clear c g j s z u (1/3) := ⟨hv.1, fun v h => hv.2 v (uIcc_subset_uIcc_left hu h)⟩
    rw [mul_div_cancel_right₀ _ (h.ready.J_pos hd _).ne', h.match_pane hm,
      mul_comm _ (c.shutter ..), ← mul_assoc] at hk
    have he := hk.sub (h.path ((h.ham j).ray_deriv trivial hv.1 trivial)
      (h.ray_ne hv.1) (hv.2 u hu)).2
    rw [sub_self] at he
    exact he
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hf intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at he
  dsimp only [f] at he
  rw [clock_self, h.ready.J_zero hd, Real.log_one, ray_self] at he
  linarith only [he]

end Flying

/-!
## Slow-growth bounds
-/

theorem pane_ell_bound {c : Chart} (h : c.Works) (j : ℤ)
    {T t : ℝ} (ht : t ∈ uIcc 0 T) {z : PS 3} (hy : tx t z.1 ∈ c.zone 1) :
    Cyl.ell (c.pane j t z).1 ∈
      Icc (Cyl.shift j - Real.log c.B)
        (Cyl.shift j + |c.D * T| + Real.log c.B) := by
  have ht' : |c.D * t| ≤ |c.D * T| := by
    rw [abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact abs_le.mpr (uIcc_subset_Icc
      ⟨neg_nonpos.mpr (abs_nonneg T), abs_nonneg _⟩
      ⟨neg_abs_le _, le_abs_self _⟩ ht)
  dsimp only [pane]
  rw [c.ell_phys (h.rho_pos hy), tx_zero]
  have h₀ := Real.log_nonneg (Real.one_le_cosh (c.D * t))
  have h₁ := Real.log_le_log (Real.cosh_pos _) (cosh_le (c.D * t))
  rw [Real.log_exp] at h₁
  constructor <;> linarith only [h₀, h₁, ht', abs_le.mp (h.abs_log_rho hy)]

namespace Flying

variable {c : Chart} {g : Tensor} (h : Flying c g) {j : ℤ}
  {s t T : ℝ} {z : PS 3}
include h

local notation "w" => ray (c.ham g j) s z

theorem pane_log (hy : tx t z.1 ∈ c.zone 1) :
    |Real.log (rad (c.pane j t z).1) - Real.log (c.R j t)| ≤ Real.log c.B := by
  dsimp only [pane]
  rw [rad_phys, tx_zero, Real.log_mul (c.R_pos ..).ne' (h.works.rho_pos hy).ne',
    add_sub_cancel_left]
  exact h.works.abs_log_rho hy

theorem signs (hs : s ∈ uIcc 0 T) (ht : t ∈ uIcc 0 T) (τ : ℝ)
    (j : ℤ) (z z' : PS 3) :
    0 ≤ τ * (c.pane j s z).1 0 ∨ 0 ≤ -τ * (c.pane j t z').1 0 := by
  rcases le_total 0 T with hT | hT
  · rw [uIcc_of_le hT] at hs ht
    rcases le_total 0 τ with hτ | hτ
    · exact .inl (mul_nonneg hτ (h.works.phys_nonneg _ hs.1))
    · exact .inr (mul_nonneg (neg_nonneg.mpr hτ) (h.works.phys_nonneg _ ht.1))
  · rw [uIcc_of_ge hT] at hs ht
    rcases le_total τ 0 with hτ | hτ
    · exact .inl (mul_nonneg_of_nonpos_of_nonpos hτ (h.works.phys_nonpos _ hs.2))
    · exact .inr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hτ)
        (h.works.phys_nonpos _ ht.2))

variable (hv : Clear c g j s z t (1/3))
include hv

theorem start_zone : tx s z.1 ∈ c.zone 1 := by
  have hs := hv.2 s left_mem_uIcc
  rw [ray_self] at hs
  exact h.works.zone_mono (by norm_num) hs

theorem end_zone : tx t (w t).1 ∈ c.zone 1 :=
  h.works.zone_mono (by norm_num) (hv.2 _ right_mem_uIcc)

theorem start_domain : c.pane j s z ∈ Driver.domain :=
  ⟨h.works.phys_ne (h.start_zone hv) _, dir_eq_zero.not.mpr hv.1⟩

theorem start_shell : c.pane j s z ∈ Driver.shell :=
  ⟨(h.start_domain hv).1,
    show rad (dir z.2) ∈ Icc (1/4) 2 from by rw [rad_dir hv.1]; constructor <;> norm_num⟩

theorem clock_bound {C : ℝ} (hc : driver.Control g C) (hs : s ∈ uIcc 0 T) (ht : t ∈ uIcc 0 T) :
    |c.clock g j s z t| ≤ C + 2 * Real.log c.B + |c.D * T| := by
  have hx := pane_ell_bound h.works j hs (h.start_zone hv)
  have hy := pane_ell_bound h.works j ht (h.end_zone hv)
  have hd := h.start_domain hv
  rcases h.signs hs ht (c.clock g j s z t) j z (w t) with hsign | hsign
  · have hq := hc.outward hd _ hsign
    rw [Driver.radialChange, h.match_pane hv] at hq
    linarith only [hx.1, hy.2, (abs_le.mp hq).1]
  · rw [← h.match_pane hv] at hsign hy
    have hq := hc.outward (h.ready.flow_mem hd _) _ hsign
    rw [Driver.radialChange, ← h.ready.flow_add hd, neg_add_cancel, h.ready.flow_zero hd,
      abs_neg] at hq
    linarith only [hx.2, hy.1, (abs_le.mp hq).1]

theorem freq_bound {C : ℝ} {k : ℕ} (hc : driver.Slow g k C) :
    |Real.log (rad (w t).2) - Real.log (rad z.2)| ≤
      2 * Real.log c.B + C / 4 + |c.clock g j s z t| / (k+5 : ℝ) := by
  have hb := hc.J (h.start_shell hv) (c.clock g j s z t)
  rw [h.log_J hv, action, action, Driver.radialChange, h.match_pane hv, Cyl.ell, Cyl.ell,
    mul_div_assoc] at hb
  have hx := h.pane_log (j := j) (h.start_zone hv)
  have hy := h.pane_log (j := j) (h.end_zone hv)
  rw [abs_le] at *
  constructor <;> linarith only [hb, hx, hy]

theorem price {k : ℕ} {C : ℝ} (hq : Tranquil k C g)
    (hm : 1 ≤ c.m) (hk : c.m ≤ k)
    (hs : s ∈ uIcc 0 T) (ht : t ∈ uIcc 0 T) :
    let E := 2*C + 4 * Real.log c.B + |c.D*T|/c.m
    |Real.log (rad (w t).2) - Real.log (rad z.2)| ≤ E ∧
      ‖driver.cylD g (c.clock g j s z t) (c.pane j s z)‖ ≤ Real.exp E := by
  obtain ⟨A, hA, hA', hAc⟩ := hq.control
  obtain ⟨B, hB, hB', hBs⟩ := hq.slow
  have hl := Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 10^6).trans h.works.bLarge)
  have hk' : c.m ≤ (k : ℝ) + 5 := hk.trans (le_add_of_nonneg_right (by norm_num))
  have hr : |c.clock g j s z t| / (k + 5 : ℝ) ≤
      (A + 2 * Real.log c.B) + |c.D*T|/c.m := by
    refine (div_le_div_of_nonneg_right (h.clock_bound hv hAc hs ht) (by positivity)).trans ?_
    rw [add_div]
    exact add_le_add (div_le_self (by positivity) (hm.trans hk'))
      (div_le_div_of_nonneg_left (abs_nonneg _) (one_pos.trans_le hm) hk')
  dsimp only
  constructor
  · refine (h.freq_bound hv hBs).trans ?_
    linarith only [hr, hA', hB', hB]
  · refine (hBs.flow (h.start_shell hv) _).trans (Real.exp_le_exp.mpr ?_)
    linarith only [hr, hA', hB', hl]

omit hv in
theorem clear_near (hq : Clear c g j s z t (1/4)) :
    ∀ᶠ a in 𝓝 z, Clear c g j s a t (1/3) := by
  let P := fun p : PS 3 × ℝ => tx p.2 (ray (c.ham g j) s p.1 p.2).1
  obtain ⟨u, v, ho, -, hu, hv, h⟩ := generalized_tube_lemma (s := {z}) (t := uIcc s t)
    (n := interior (P ⁻¹' c.zone (1/3))) isCompact_singleton isCompact_uIcc isOpen_interior
    (by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      obtain rfl : a = z := ha
      have hp : ContinuousAt P (a, b) := (contDiffAt_snd.tx (h.cd_ray hq.1).fst).continuousAt
      exact mem_interior_iff_mem_nhds.mpr
        (hp (h.works.zone_mem (by norm_num) (hq.2 b hb))))
  filter_upwards [ho.mem_nhds (singleton_subset_iff.mp hu),
    continuous_snd.continuousAt.eventually (eventually_ne_nhds hq.1)] with a ha hn
  exact ⟨hn, fun b hb => show (a, b) ∈ P ⁻¹' c.zone (1/3) from
    interior_subset (h (a := (a, b)) ⟨ha, hv hb⟩)⟩

end Flying

/-!
## The first variation on a ray

V.D1.2. Driver flow is slow at fixed clock. On varying initial position
and momentum, we keep the *time coordinate* of the endpoint fixed,
so the driver-flow derivative simply needs to be projected obliquely
along its vector field (`projected`). This controls position and
normalized momentum variation. Finally we differentiate the integral
formula for log wave number.
-/

def view (z : PS 3) : PS 3 := (z.1, dir z.2)

def send (a : ℝ) (v : PS 3) : Driver.Pt := (tx 0 (a • v.1), v.2)

def receive (a : ℝ) (v : Driver.Pt) : PS 3 := (a⁻¹ • sp v.1, v.2)

def aspect (c : Chart) (t : ℝ) (z : PS 3) : ℝ :=
  c.B / c.rho (tx t z.1)

def arrow (g : Tensor) (w : Driver.Pt) : Driver.Pt :=
  (Bichar.tang (Cyl.met g w.1) w.2,
    Gas.turn (Cyl.met g w.1) (Gas.jet (Cyl.met g) w.1) w.2)

theorem receive_send {a : ℝ} (ha : a ≠ 0) (v : PS 3) :
    receive a (send a v) = v := by simp [receive, send, ha]

open Damping.Driver

theorem cd_view {z : PS 3} (hz : z.2 ≠ 0) : ContDiffAt ℝ 1 view z :=
  contDiffAt_fst.prodMk ((contDiffAt_dir hz).comp z contDiffAt_snd)

theorem arrow_time (g : Tensor) (w : Pt) :
    (arrow g w).1 0 = 1 :=
  rfl

theorem field_arrow (g : Tensor) (w : Pt) :
    driver.field g w =
      driver.pace g w • scale (rad w.1) (arrow g w) :=
  rfl

theorem scale_cancel {r : ℝ} (hr : r ≠ 0) (w : Pt) :
    scale r⁻¹ (scale r w) = w := by simp [scale_apply, hr]

theorem pane_send {c : Chart} (hc : c.Works)
    (j : ℤ) {t : ℝ} {z : PS 3} (hz : tx t z.1 ∈ c.zone 1)
    {f : ℝ → PS 3} {v : PS 3} (hv : HasDerivAt (view ∘ f) v 0) :
    HasDerivAt (c.pane j t ∘ f)
      (scale (rad (c.pane j t z).1) (send (aspect c t z) v)) 0 := by
  have he : rad (c.pane j t z).1 * aspect c t z = c.B * c.R j t := by
    dsimp only [pane, aspect]
    rw [rad_phys, tx_zero]
    field_simp [(hc.rho_pos hz).ne']
  rw [scale_apply, send, ← tx_smul, mul_zero, smul_smul, he]
  simp only [Function.comp_def, pane, phys, tx_zero, sp_tx]
  have hu : HasDerivAt (fun r => (f r).1) v.1 0 := hv.fst
  exact ((hasDerivAt_const 0 _).tx (hu.const_smul (c.B * c.R j t))).prodMk hv.snd

theorem flow_curve {g : Tensor} (hg : driver.Ready g)
    {w : Pt} (hw : w ∈ domain) (t : ℝ) {u : ℝ → ℝ} {u' : ℝ}
    {p : ℝ → Pt} {v : Pt} (hu : HasDerivAt u u' 0) (hp : HasDerivAt p v 0)
    (ht : u 0 = t) (hp0 : p 0 = w) :
    HasDerivAt (fun r => driver.flow g (u r) (p r))
      (fderiv ℝ (driver.flow g t) w v + u' • driver.field g (driver.flow g t w)) 0 := by
  have hd := ((hg.cd_flow (k := 1)
    (by simpa only [Nat.cast_one, one_add_one_eq_two] using hg.cd)
    w hw t).differentiableAt (by simp)).hasFDerivAt
  have hx := (hd.comp w ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w))).fderiv
  have hy := hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t w))
  have hy' := hy.unique (hg.flow_deriv hw t)
  have hz := hd.comp_hasDerivAt_of_eq 0 (hu.prodMk hp) (by rw [ht, hp0])
  rw [show (u', v) = (0, v) + u' • (1, 0) by simp, map_add, map_smul, hy'] at hz
  change fderiv ℝ (driver.flow g t) w = _ at hx
  rw [hx]
  exact hz

namespace Flying

variable {c : Chart} {g : Tensor} (h : Flying c g) {j : ℤ} {s t : ℝ} {z : PS 3}
include h
local notation "endpt" => (fun z => ray (c.ham g j) s z t)

theorem cd_endpt (hz : z.2 ≠ 0) :
    ContDiffAt ℝ 1 endpt z :=
  (h.cd_ray hz).comp (f := fun z => (z, t)) z (contDiffAt_id.prodMk contDiffAt_const)

theorem cd_seen (hz : z.2 ≠ 0) :
    ContDiffAt ℝ 1 (view ∘ endpt) z :=
  (cd_view (h.ray_ne hz)).comp (f := endpt) z (h.cd_endpt hz)

omit h in
theorem readout (g : Tensor) (w : Pt) {a : ℝ} (ha : a ≠ 0) (d : Pt)
    (x : PS 3) (r : ℝ) (e : send a x = d + r • arrow g w) :
    x = receive a (d - d.1 0 • arrow g w) := by
  have ht := congrArg (fun p => p.1 0) e
  simp [send, arrow_time] at ht
  rw [← receive_send ha x, e, show r = -d.1 0 by linarith only [ht], neg_smul, sub_eq_add_neg]

theorem projected (hq : Clear c g j s z t (1/4)) (v : PS 3) :
    let d := driver.cylD g (c.clock g j s z t) (c.pane j s z)
      (send (aspect c s z) (fderiv ℝ view z v))
    fderiv ℝ (view ∘ endpt) z v =
      receive (aspect c t (endpt z)) (d - d.1 0 • arrow g (c.pane j t (endpt z))) := by
  let f := fun r : ℝ => z + r • v
  have hf : HasDerivAt f v 0 := by
    simpa [f] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have h0 : z = f 0 := by simp [f]
  have hv := (h.clear_near hq).self_of_nhds
  have h₁ := pane_send h.works j (h.start_zone hv)
    (((cd_view hv.1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hf h0)
  have h₂ := pane_send h.works j (f := endpt ∘ f) (h.end_zone hv)
    (((h.cd_seen (j := j) (s := s) (t := t) hv.1).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hf h0)
  have h₃ := flow_curve h.ready (h.start_domain hv) (c.clock g j s z t)
    ((h.diff_clock hv).hasFDerivAt.comp_hasDerivAt_of_eq 0 hf h0) h₁
    (by simp [← h0]) (by simp [← h0])
  have hf' : Tendsto f (𝓝 0) (𝓝 z) := by rw [h0]; exact hf.continuousAt
  have h₄ := h₂.unique (h₃.congr_of_eventuallyEq
    ((hf'.eventually (h.clear_near hq)).mono fun _ hu => (h.match_pane hu).symm))
  rw [h.match_pane hv, field_arrow, smul_smul] at h₄
  have hr := rad_eq_zero.not.mpr (show (c.pane j t (endpt z)).1 ≠ 0 from
    h.works.phys_ne (h.end_zone hv) j)
  have h₅ := congrArg (scale (rad (c.pane j t (endpt z)).1)⁻¹) h₄
  rw [scale_cancel hr, map_add, map_smul, scale_cancel hr] at h₅
  have ha : aspect c t (endpt z) ≠ 0 :=
    (div_pos h.works.bPos (h.works.rho_pos (h.end_zone hv))).ne'
  rw [cylD, h.match_pane hv]
  exact readout _ _ ha _ _ _ h₅

end Flying

section

variable {b : Budget}

theorem size_rad (x : Hy (V 3)) : rad x ≐[b] ‖x‖ := by
  have h₁ : Ev (‖x‖ ≤ rad x) := .of_forall (norm_le_rad x)
  have h₂ : Ev (rad x ≤ √(3 : ℕ) * ‖x‖) := .of_forall (rad_le x)
  fgrow [h₁, h₂, Budget.Bound.const (b := b) (√(3 : ℕ))]

theorem ratio {x y : Hy (V 3)} (hx : Ev (x ≠ 0)) (hy : Ev (y ≠ 0))
    {e : Hy ℝ} (he : Real.exp e ≲[b] 1)
    (h : Ev (|Real.log (rad x) - Real.log (rad y)| ≤ e)) :
    ‖x‖ ≐[b] ‖y‖ := by
  have hh : Ev (rad x ≤ Real.exp e * rad y ∧ rad y ≤ Real.exp e * rad x) := by
    filter_upwards [hx, hy, h] with _ hx hy h
    obtain ⟨hl, hr⟩ := abs_sub_le_iff.mp h
    constructor
    · simpa only [Real.exp_log (rad_pos_iff.mpr hx), Real.exp_add,
        Real.exp_log (rad_pos_iff.mpr hy)] using Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hl)
    · simpa only [Real.exp_log (rad_pos_iff.mpr hy), Real.exp_add,
        Real.exp_log (rad_pos_iff.mpr hx)] using Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hr)
  obtain ⟨hl, hr⟩ := ev_and.mp hh
  fgrow [hl, hr, he, size_rad (b := b) x, size_rad (b := b) y,
    hx.mono rad_pos_iff.mpr, hy.mono rad_pos_iff.mpr]

variable {c : Hy Chart} {g : Hy Tensor} {j : Hy ℤ} {s t T : Hy ℝ} {z : Hy (PS 3)}

structure Lane [Freq] (b : Budget) (c : Hy Chart) (g : Hy Tensor)
    (j : Hy ℤ) (T s : Hy ℝ) (z : Hy (PS 3)) (t : Hy ℝ) : Prop where
  fair : Fair c g
  age_le : age c T ≤ b
  start : Ev (s ∈ uIcc 0 T)
  finish : Ev (t ∈ uIcc 0 T)
  clear : Ev (Clear c g j s z t (1/4))

local notation "w" => ray (c.ham g j) s z

namespace Lane

variable [Freq] (h : Lane b c g j T s z t)
include h

theorem valid : Valid c := h.fair.valid

theorem budget : sharp ≤ b := (sharp_le_age ..).trans h.age_le

theorem ne : Ev (z.2 ≠ 0) := h.clear.mono fun h => h.1

theorem length : c.D * (t - s) ≲[b] 1 := by
  have he : Ev (|t - s| ≤ |T|) := by
    filter_upwards [h.start, h.finish] with _ hs ht
    simpa using abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hs ht)
  fgrow [he, h.valid.elapsed T, h.age_le]

variable [Later]

theorem flying : Ev (Flying c g) := h.fair.flying

theorem true : Ev (Clear c g j s z t (1/3)) := by
  filter_upwards [h.flying, h.clear] with _ h hv using (h.clear_near hv).self_of_nhds

theorem finish_ne : Ev ((w t).2 ≠ 0) := by
  filter_upwards [h.flying, h.ne] with _ h hn using h.ray_ne hn

theorem prices :
    ‖(w t).2‖ ≐[b] ‖z.2‖ ∧
    ‖driver.cylD g (c.clock g j s z t) (c.pane j s z)‖ ≲[b] 1 := by
  obtain ⟨k, hk, C, hC, hq⟩ := h.fair.tranquil
  let E : Hy ℝ := 2 * C + 4 * Real.log c.B + |c.D*T|/c.m
  have h₀ : Real.exp (2 * C + 4 * Real.log c.B) ≲[sharp] 1 :=
    sharp_exp (by fgrow [hC.level_bound, h.valid.log_b])
  have he : Real.exp E ≲[b] 1 := by
    simp only [Real.exp_add] at h₀
    simp only [E, Real.exp_add]
    fgrow [h₀, h.budget, age_exp c T, h.age_le]
  have hp : Ev (|Real.log (rad (w t).2) - Real.log (rad z.2)| ≤ E ∧
      ‖driver.cylD g (c.clock g j s z t) (c.pane j s z)‖ ≤ Real.exp E) := by
    filter_upwards [h.flying, h.true, h.start, h.finish, hk,
      h.valid.mHuge.one_lt, hq] with _ hf hv hs ht hk hm hq
    exact hf.price hv hq hm.le hk hs ht
  obtain ⟨hl, hr⟩ := ev_and.mp hp
  exact ⟨ratio h.finish_ne h.ne he hl, by fgrow [hr, he]⟩

theorem freq : ‖(w t).2‖ ≐[b] ‖z.2‖ := h.prices.1

theorem part {u v : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) (hv : Ev (v ∈ uIcc s t)) :
    Lane b c g j T u (w u) v := by
  refine ⟨h.fair, h.age_le, ?_, ?_, ?_⟩
  · filter_upwards [h.start, h.finish, hu] with _ hs ht hu using uIcc_subset_uIcc hs ht hu
  · filter_upwards [h.start, h.finish, hv] with _ hs ht hv using uIcc_subset_uIcc hs ht hv
  · filter_upwards [h.flying, h.clear, hu, hv] with _ hf hc hu hv
    refine ⟨hf.ray_ne hc.1, fun r hr => ?_⟩
    rw [(hf.ham j).ray_ray trivial hc.1 trivial trivial]
    exact hc.2 r (uIcc_subset_uIcc hu hv hr)

theorem first {u : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) :
    Lane b c g j T s z u := by
  simpa only [ray_self] using h.part (.of_forall left_mem_uIcc) hu

theorem zone_start : Ev (tx s z.1 ∈ c.zone 1) := by
  filter_upwards [h.flying, h.true] with _ hf hv using hf.start_zone hv

theorem zone_finish : Ev (tx t (w t).1 ∈ c.zone 1) := by
  filter_upwards [h.flying, h.true] with _ hf hv using hf.end_zone hv

theorem pos_start : ‖z.1‖ ≲[b] 1 := by
  have he : Ev (‖z.1‖ ≤ 1/8) := by
    filter_upwards [h.flying, h.zone_start] with _ hf hy
    simpa only [sp_tx] using hf.works.norm_sp hy
  fgrow [he]

theorem pos_finish : ‖(w t).1‖ ≲[b] 1 :=
  (h.part (.of_forall right_mem_uIcc) (.of_forall right_mem_uIcc)).pos_start

theorem bound (hz : ‖z.2‖ ≐[b] 1) : ‖w t‖ ≲[b] 1 := by
  simp only [Prod.norm_def]
  exact h.pos_finish.max (h.freq.1.trans hz.1)

end Lane

theorem angular {x : Hy (V 3)} (hx : ‖x‖ ≐[b] 1) :
    AllJetAt b 1 dir x ∧ AllJetAt b 1 rad x := by
  have hp : Ev (0 < ‖x‖) := by fgrow [hx]
  have hs : Ev (‖x‖⁻¹ • x ∈ Metric.sphere 0 1) := by
    filter_upwards [hp] with _ hp
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_cancel₀ hp.ne']
  have hn (y : V 3) (hy : y ∈ Metric.sphere 0 1) : y ≠ 0 := by
    rintro rfl
    simp at hy
  have hh := (AllJetAt.id hx.1).const_smul (c := ‖x‖⁻¹) (B := 1) (by fgrow [hx])
  simp only [one_mul] at hh
  constructor
  · refine (hh.comp_left (AllJetAt.of_compact (isCompact_sphere ..)
      (fun y hy => contDiffAt_dir (hn y hy)) hs)).congr ?_
    filter_upwards [hp] with _ hp using
      .of_forall fun y => (dir_smul (inv_pos.mpr hp) y).symm
  · have h := (hh.comp_left (AllJetAt.of_compact (isCompact_sphere ..)
      (fun y hy => contDiffAt_rad (hn y hy)) hs)).const_smul hx.1
    simp only [one_mul, smul_eq_mul, rad_smul] at h
    refine h.congr ?_
    filter_upwards [hp] with _ hp
    exact .of_forall fun y => by dsimp only; rw [abs_of_pos (inv_pos.mpr hp), mul_inv_cancel_left₀ hp.ne']

theorem dir_size {x : Hy (V 3)} (hx : Ev (x ≠ 0)) : ‖dir x‖ ≐[b] 1 := by
  have he := hx.mono fun h => rad_dir h
  fgrow [he, size_rad (b := b) (dir x)]

theorem arrow_bound [Freq] (h : Fair c g)
    (hz : Ev (z.2 ≠ 0)) (hy : Ev (tx t z.1 ∈ c.zone 1)) :
    ‖arrow g (c.pane j t z)‖ ≲[sharp] 1 := by
  let x : Hy (V 4) := c.phys j (tx t z.1)
  have hm : Halo 2 {G | Sliced G} (Cyl.met g x) :=
    (h.metric ((h.valid.works.and hy).mono fun h => h.1.phys_ne h.2 j)).map
      (f := EAlg.mat) (fun _ _ => EAlg.mat.continuous.continuousAt) (fun _ h => h)
  have hj : CNice sharp 1 1 (Gas.jet (Cyl.met g)) := by
    refine CNice.pi fun i => ?_
    simpa only [one_mul] using! (h.nice.map EAlg.mat).rpd .rfl i
  have hd := dir_size (b := sharp) hz
  have hk := (hm.prod (Halo.univ_of_norm (hj.val x))).prod
    ((Halo.univ_of_norm hd.1).punctured hd.2)
  have hv := (hk.allJetAt
    (f := fun y => (Bichar.tang y.1.1 y.2, Gas.turn y.1.1 y.1.2 y.2)) (by
      intro a ha
      exact ((Bichar.cd_tang ha.1.1 ha.2).comp
        (f := fun y => (y.1.1, y.2)) a (contDiffAt_fst.fst.prodMk contDiffAt_snd)).prodMk
          (Gas.cd_turn contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd ha.1.1 ha.2))).val
  dsimp only [x] at hv
  dsimp only [arrow, pane]
  exact hv

theorem project_bound {a r : Hy ℝ} {u : Hy Pt}
    {L : Hy (Pt →L[ℝ] Pt)} {F G : Hy (PS 3 →L[ℝ] PS 3)}
    (ha : a ≲[b] 1) (hr : r⁻¹ ≲[b] 1) (hu : ‖u‖ ≲[b] 1)
    (hL : ‖L‖ ≲[b] 1) (hF : ‖F‖ ≲[b] 1)
    (he : Ev (∀ v, let d := L (send a (F v)); G v = receive r (d - d.1 0 • u))) :
    ‖G‖ ≲[b] 1 := by
  have hf : AllJetAt b 1 (fun v => F v) 0 :=
    .of_clm hF (by simp; exact .const _)
  have hx := hf.fst.const_smul ha
  simp only [one_mul] at hx
  have hs : AllJetAt b 1 (fun v => send a (F v)) 0 :=
    ((AllJetAt.zero.prodMk hx).map (txCLE 3).toContinuousLinearMap).prodMk hf.snd
  have hd := hs.clm_comp hL
  simp only [one_mul] at hd
  have hq := (hd.fst.apply 0).smul (.const hu)
  simp only [one_mul] at hq
  have hp := hd.sub hq
  have hy := (hp.fst.map (spCLM 3)).const_smul hr
  simp only [one_mul] at hy
  have hg : AllJetAt b 1 (fun v => G v) 0 :=
    (hy.prodMk hp.snd).congr (he.mono fun h => .of_forall h)
  simpa only [ContinuousLinearMap.fderiv] using hg.fderiv.val

theorem aspect_size [Freq] (h : Valid c) (hy : Ev (tx t z.1 ∈ c.zone 1)) :
    aspect c t z ≐[sharp] 1 := by
  unfold aspect
  fgrow [h.bSize, h.rho_bound hy]

local notation "endpt" => (fun z => ray (c.ham g j) s z t)

namespace Lane

variable [Freq] [Later] (h : Lane b c g j T s z t)
    (hz : ‖z.2‖ ≐[b] 1)
include h hz

theorem id_start : AllJetAt b 1 (fun z => z) z :=
  .id (h.pos_start.max hz.1)

theorem projection :
    ‖fderiv ℝ (view ∘ endpt) z‖ ≲[b] 1 := by
  have hv : AllJetAt b 1 view z :=
    (h.id_start hz).fst.prodMk ((h.id_start hz).snd.comp_left (angular hz).1)
  refine project_bound ((aspect_size h.valid h.zone_start).1.mono h.budget)
    (r := aspect c t (w t)) (by fgrow [aspect_size h.valid h.zone_finish, h.budget])
    ((arrow_bound h.fair (j := j) h.finish_ne h.zone_finish).mono h.budget)
    h.prices.2 hv.fderiv.val ?_
  filter_upwards [h.flying, h.clear] with _ hf hc using hf.projected hc

theorem seen : JetAt b 1 1 (view ∘ endpt) z := by
  constructor
  · filter_upwards [h.flying, h.ne] with _ hf hn
    rw [Nat.cast_one]
    exact hf.cd_seen hn
  · simp only [jnorm_succ' (k := 0), jnorm_zero]
    exact (h.pos_finish.max (dir_size h.finish_ne).1).max (h.projection hz)

end Lane

theorem Lit.vf [Freq] [Later] (h : Lit c g) (j : Hy ℤ) (hb : sharp ≤ b) (t : Hy ℝ)
    (hz : ‖z.2‖ ≐[b] 1) :
    TGoodAt b c.D 1 1 c.D (fun t => hamVF (c.ham g j t)) t z.1 z.2 := by
  have hh := h.symbol j hb (.of_forall one_pos) t z.1 hz
  have hd := h.valid.dPos.mono fun h => h.ne'
  have hx : TGoodAt b c.D 1 1 c.D (fun t q => (hamVF (c.ham g j t) q).1) t z.1 z.2 := by
    refine TGoodAt.pi fun i => ?_
    simpa only [mul_one, inv_one] using! hh.pξ hd ev_one_ne ev_one_ne i
  have hp : TGoodAt b c.D 1 1 c.D (fun t q => (hamVF (c.ham g j t) q).2) t z.1 z.2 := by
    refine TGoodAt.pi fun i => ?_
    simpa only [mul_one] using! (hh.px hd ev_one_ne ev_one_ne i).neg
  exact AllJetAt.prodMk hx hp

end

/-!
## Recovering radial momentum
-/

def chirp (c : Chart) (g : Tensor) (j : ℤ) (s : ℝ) (z : PS 3) (t : ℝ) : ℝ :=
  let y := view (ray (c.ham g j) s z t)
  y.2 ⬝ᵥ (hamVF (c.ham g j t) y).2

def chirps (c : Chart) (g : Tensor) (j : ℤ) (s : ℝ) (z : PS 3) (t : ℝ) : ℝ :=
  ∫ u in s..t, chirp c g j s z u

namespace Flying

variable {c : Chart} {g : Tensor} (h : Flying c g) {j : ℤ} {s t : ℝ} {z : PS 3}
include h
local notation "w" => ray (c.ham g j) s z

theorem cd_chirp (hz : z.2 ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (chirp c g j s)) (z, t) := by
  have hy := (cd_view (h.ray_ne hz)).comp
    (f := Function.uncurry (ray (c.ham g j) s)) (z, t) (h.cd_ray hz)
  have hf : ContDiffAt ℝ 1 (fun p : ℝ × PS 3 => hamVF (c.ham g j p.1) p.2)
      (t, view (w t)) :=
    (h.ham j).domain (mem_univ t) (dir_eq_zero.not.mpr (h.ray_ne hz))
  exact hy.snd.dotProduct (hf.comp (f := fun p => (p.2, view (ray (c.ham g j) s p.1 p.2)))
    (z, t) (contDiffAt_snd.prodMk hy)).snd

theorem chirper (hz : z.2 ≠ 0) :
    Real.exp (chirps c g j s z t) * rad z.2 = rad (w t).2 := by
  have hc (u : ℝ) : ContinuousAt (chirp c g j s z) u :=
    (h.cd_chirp hz).continuousAt.comp (f := fun u => (z, u))
      (continuous_const.prodMk continuous_id).continuousAt
  have hd (u : ℝ) : HasDerivAt (fun t => Real.log (rad (w t).2)) (chirp c g j s z u) u := by
    have hn : (w u).2 ≠ 0 := h.ray_ne hz
    have hr := rad_pos_iff.mpr hn
    have h₁ : HasDerivAt (fun t => (w t).2) (hamVF (c.ham g j u) (w u)).2 u :=
      ((h.ham j).ray_deriv (mem_univ s) hz (mem_univ u)).snd
    have h₀ := (differentiableAt_rad hn).hasFDerivAt.comp_hasDerivAt u h₁
    have h₂ := h₀.log hr.ne'
    rw [fderiv_rad hn] at h₂
    change HasDerivAt _ (dir (w u).2 ⬝ᵥ
      (hamVF (c.ham g j u) (dilPhase (rad (w u).2)⁻¹ (w u))).2) u
    rw [(h.ham j).path.hamVF_dil trivial hn (inv_pos.mpr hr), dilPhase, dotProduct_smul,
      smul_eq_mul, ← div_eq_inv_mul]
    exact h₂
  rw [chirps, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((continuous_iff_continuousAt.mpr hc).intervalIntegrable s t), ray_self, Real.exp_sub,
    Real.exp_log (rad_pos_iff.mpr hz), Real.exp_log (rad_pos_iff.mpr (h.ray_ne hz)),
    div_mul_cancel₀ _ (rad_eq_zero.not.mpr hz)]

end Flying

variable {b : Budget} {c : Hy Chart} {g : Hy Tensor} {j : Hy ℤ}
  {s t T : Hy ℝ} {z : Hy (PS 3)}

local notation "endpt" => (fun z => ray (c.ham g j) s z t)

namespace Lane

variable [Freq] [Later] (h : Lane b c g j T s z t)
    (hz : ‖z.2‖ ≐[b] 1)
include h hz

theorem chirp_jet :
    JetAt b 1 c.D (fun z => chirp c g j s z t) z := by
  have hs := h.seen hz
  have hx : ‖(view (endpt z)).2‖ ≐[b] 1 := dir_size h.finish_ne
  have hf := (h.fair.lit.vf j h.budget t hx).slice
  unfold GoodAt at hf
  simp only [inv_one, one_smul] at hf
  have hf' : AllJetAt b c.D (hamVF (c.ham g j t)) (view (endpt z)) :=
    jet_at_add.mp hf
  have hk : b.PowClosed 1 := .const 1
  have hv := hs.comp_left (hf' 1) hk
  dsimp only [chirp, dotProduct]
  refine JetAt.sum (f := fun i z =>
    (view (endpt z)).2 i * (hamVF (c.ham g j t) (view (endpt z))).2 i) fun i _ => ?_
  simpa only [one_mul] using! (hs.snd.apply i).mul (hv.snd.apply i) hk

open MeasureTheory in
theorem chirps_jet :
    JetAt b 1 1 (fun z => chirps c g j s z t) z := by
  have hv (s t : ℝ) : volume.real (uIcc s t) = |t - s| := by
    rcases le_total s t with h | h
    · rw [uIcc_of_le h, Real.volume_real_Icc_of_le h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [uIcc_of_ge h, Real.volume_real_Icc_of_le h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  have hi : JetAt b 1 1 (fun z => ∫ u in uIcc s t, chirp c g j s z u) z := by
    refine (JetAt.setIntegral_compact' (f := chirp c g j s)
      (.of_forall fun [_i : UIdx] => isCompact_uIcc) ?_ (fun u hu => (h.first hu).chirp_jet hz)).mono ?_
    · intro u _
      filter_upwards [h.flying, h.ne] with _ hf hn
      rw [Nat.cast_one]
      exact hf.cd_chirp hn
    · simp only [hv]
      fgrow [h.length]
  by_cases hs : Ev (s ≤ t)
  · refine hi.congr ?_
    filter_upwards [hs] with _ hs
    exact .of_forall fun z => by
      dsimp only
      rw [chirps, intervalIntegral.integral_of_le hs, uIcc_of_le hs, integral_Icc_eq_integral_Ioc]
  · refine hi.neg.congr ?_
    filter_upwards [ev_not.mpr hs] with _ hs
    have ht : t ≤ s := le_of_not_ge hs
    exact .of_forall fun z => by
      dsimp only
      rw [chirps, intervalIntegral.integral_of_ge ht, uIcc_of_ge ht, integral_Icc_eq_integral_Ioc]

theorem factor :
    JetAt b 1 1 (fun z => Real.exp (chirps c g j s z t)) z := by
  have he : Ev (Real.exp (chirps c g j s z t) * rad z.2 = rad (endpt z).2) := by
    filter_upwards [h.flying, h.ne] with _ hf hn using hf.chirper hn
  have hb : Real.exp (chirps c g j s z t) ≲[b] 1 := by
    fgrow [he, h.freq, hz, size_rad (b := b) z.2, size_rad (b := b) (endpt z).2]
  have hi := h.chirps_jet hz
  have hu := hi.sub (.const hi.val)
  have hv := hu.comp_left
    (JetAt.of_compact (f := Real.exp) (isCompact_singleton (x := (0 : ℝ)))
      (fun _ _ => contDiffAt_id.exp) (.of_forall (by simp)))
    (.const 1)
  have hw := hv.const_smul hb
  simp only [one_mul, smul_eq_mul, ← Real.exp_add, add_sub_cancel] at hw
  exact hw

/-- Normalized first jet at the end of any good leg. -/
theorem variation :
    JetAt b 1 1 endpt z := by
  have hr := ((h.id_start hz).snd.comp_left (angular hz).2) 1
  have hs := h.seen hz
  have hv := ((h.factor hz).mul hr (.const 1)).smul hs.snd (.const 1)
  simp only [one_mul] at hv
  refine (hs.fst.prodMk hv).congr ?_
  filter_upwards [h.flying, h.ne] with _ hf hn
  filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds hn)] with y hy
  dsimp only [Function.comp_apply, view]
  rw [hf.chirper hy, rad_smul_dir]

end Lane
/-!
## Higher jets

Apply the leg-jet theorem after rescaling time to natural coordinates.
-/

def drift (c : Chart) (g : Tensor) (j : ℤ) (x : ℝ × PS 3) : PS 3 :=
  c.D⁻¹ • hamVF (c.ham g j (c.D⁻¹ * x.1)) x.2

abbrev eng (c : Chart) (g : Tensor) (j : ℤ) :=
  ode {p | ContDiffAt ℝ 1 (drift c g j) p} (drift c g j)

theorem Flying.run {c : Chart} {g : Tensor} (h : Flying c g)
    (j : ℤ) (s : ℝ) {z : PS 3} (hz : z.2 ≠ 0) (t : ℝ) :
    (eng c g j).Lives s z t ∧ (eng c g j).flow s z t =
      ray (c.ham g j) (c.D⁻¹ * s) z (c.D⁻¹ * t) := by
  let γ := fun u : ℝ => ray (c.ham g j) (c.D⁻¹ * s) z (c.D⁻¹ * u)
  have hγ : (eng c g j).Sol γ univ := by
    intro u _
    constructor
    · have hf : ContDiffAt ℝ 1 (fun p : ℝ × PS 3 => hamVF (c.ham g j p.1) p.2)
          (c.D⁻¹ * u, γ u) :=
        (h.ham j).domain trivial (h.ray_ne hz)
      exact (contDiffAt_const (c := c.D⁻¹)).smul (hf.comp (f := fun p => (c.D⁻¹ * p.1, p.2))
        (u, γ u) ((contDiffAt_const.mul contDiffAt_fst).prodMk contDiffAt_snd))
    · have hx : HasDerivAt (fun u => c.D⁻¹ * u) c.D⁻¹ u := by
        simpa using (hasDerivAt_id' u).const_mul c.D⁻¹
      exact (((h.ham j).ray_deriv trivial hz trivial).scomp u hx).hasDerivWithinAt
  have hg := odeC_good (drift c g j)
  have hl := hg.lives_of_sol isPreconnected_univ hγ (mem_univ s) (mem_univ t)
  have he := hg.eq_of_sol isPreconnected_univ hγ (mem_univ s) (mem_univ t)
  simp only [γ, ray_self] at hl he
  exact ⟨hl, he⟩

variable [Freq] [Later]

theorem drift_jet (h : Fair c g) (hb : sharp ≤ b) (s : Hy ℝ)
    (hz : ‖z.2‖ ≐[b] 1) :
    AllJetAt b 1 (drift c g j) (s, z) := by
  have hf := (h.lit.vf j hb (c.D⁻¹ * s) hz).jet
  have hx : AllJetAt b c.D (fun p : ℝ × PS 3 =>
      hamVF (c.ham g j (c.D⁻¹ * p.1)) p.2) (s, z) := by
    apply jet_at_add.mp
    simpa only [dil_apply, inv_one, one_smul, mul_add, Prod.fst_add, Prod.snd_add] using! hf
  exact (hx.const_smul (.refl c.D⁻¹)).mono (by fgrow [h.valid.dPos])

namespace Lane

variable (h : Lane b c g j T (c.D⁻¹ * s) z (c.D⁻¹ * t))
  (hz : ‖z.2‖ ≐[b] 1)
local notation "P" => eng c g j

include h hz

theorem engine_var :
    ‖(P).stateDeriv s z t‖ ≲[b] 1 := by
  have he : JetAt b 1 1 (fun z => (P).flow s z t) z := by
    refine (h.variation hz).congr ?_
    filter_upwards [h.flying, h.ne] with _ hf hn
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds hn)] with y hy
    exact (hf.run _ _ hy _).2
  exact (JetAt.fderiv (k := 0) he).val

omit hz [Later] in
theorem shorter {u : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) :
    Ev (c.D⁻¹ * u ∈ uIcc (c.D⁻¹ * s) (c.D⁻¹ * t)) := by
  filter_upwards [h.valid.dPos, hu] with _ hd hu
  exact (show Monotone (fun x => c.D⁻¹ * x) from
    fun _ _ h => mul_le_mul_of_nonneg_left h (inv_pos.mpr hd).le).mapsTo_uIcc hu

omit hz in
theorem along (u : Hy ℝ) :
    Ev ((P).flow s z u = ray (c.ham g j) (c.D⁻¹ * s) z (c.D⁻¹ * u)) := by
  filter_upwards [h.flying, h.ne] with _ hf hn using (hf.run j _ hn _).2

theorem finish_freq :
    ‖(ray (c.ham g j) (c.D⁻¹ * s) z (c.D⁻¹ * t)).2‖ ≐[b] 1 :=
  ⟨h.freq.1.trans hz.1, hz.2.trans h.freq.2⟩

theorem engine_jet :
    AllJetAt b 1 (fun p => (P).flowMap p - z) (s, z, t) := by
  refine Move.Leg.jet_all (v := drift c g j)
    (D := {p | ContDiffAt ℝ 1 (drift c g j) p}) (s := s) (x := z) (t := t) ?_ ?_
  · constructor
    · exact .of_forall (odeC_good _)
    · filter_upwards [h.flying, h.ne] with _ hf hn using (hf.run j _ hn _).1
    · have hh := h.length
      simp only [← mul_sub] at hh
      fgrow [hh, h.valid.dPos]
    · intro u v hu hv
      have hv' : Ev (v ∈ uIcc s t) := by
        filter_upwards [hu, hv] with _ hu hv using uIcc_subset_uIcc_right hu hv
      have hu' := h.shorter hu
      have he := (h.part hu' (h.shorter hv')).engine_var ((h.first hu').finish_freq hz)
      refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans he
      filter_upwards [h.along u] with _ he
      rw [← he]
  · intro u hu
    refine (drift_jet h.fair h.budget u ((h.first (h.shorter hu)).finish_freq hz)).congr_point ?_
    filter_upwards [h.along u] with _ he
    rw [← he]

theorem joint :
    AllJetAt b 1 (fun p : ℝ × PS 3 × ℝ =>
      ray (c.ham g j) (c.D⁻¹ * p.1) p.2.1 (c.D⁻¹ * p.2.2)) (s, z, t) := by
  refine ((h.engine_jet hz).add (.const (h.id_start hz).val)).congr ?_
  filter_upwards [h.flying, h.ne] with _ hf hn
  filter_upwards [continuous_snd.fst.snd.continuousAt.eventually
    (eventually_ne_nhds hn)] with p hp
  rw [sub_add_cancel]
  exact (hf.run _ _ hp _).2.symm

end Lane

namespace Lane

variable (h : Lane b c g j T s z t)
include h

omit [Later] in
theorem congr {s' t' : Hy ℝ} {z' : Hy (PS 3)}
    (hs : Ev (s = s')) (hz : Ev (z = z')) (ht : Ev (t = t')) :
    Lane b c g j T s' z' t' := by
  refine ⟨h.fair, h.age_le, ?_, ?_, ?_⟩
  · filter_upwards [h.start, hs] with _ hh e using e ▸ hh
  · filter_upwards [h.finish, ht] with _ hh e using e ▸ hh
  · filter_upwards [h.clear, hs, hz, ht] with _ hc hs hz ht
    rwa [← hs, ← hz, ← ht]

abbrev Pair := (ℝ × ℝ) × PS 3

theorem normalized (hz : ‖z.2‖ ≐[b] 1) {d : Hy ℝ} (hd : c.D * d⁻¹ ≲[b] 1) :
    AllJetAt b 1 (fun p : Pair => ray (c.ham g j)
      (s + d⁻¹ * p.1.1) (z + p.2) (t + d⁻¹ * p.1.2)) 0 := by
  have e (u : Hy ℝ) : Ev (u = c.D⁻¹ * (c.D * u)) :=
    h.valid.dPos.mono fun hd => (inv_mul_cancel_left₀ hd.ne' _).symm
  have hu := (h.congr (e s) (.of_forall rfl) (e t)).joint hz
  have hf := jet_at_add.mpr hu
  have hp : AllJetAt b 1 (fun p : Pair => p) 0 := .id (.const _)
  have h₁ := hp.fst.fst.const_smul hd
  have h₂ := hp.fst.snd.const_smul hd
  simp only [one_mul, smul_eq_mul] at h₁ h₂
  refine ((h₁.prodMk (hp.snd.prodMk h₂)).comp_left
    (hf.congr_point (.of_forall (by intro; simp; rfl)))).congr ?_
  filter_upwards [h.valid.dPos] with _ hd
  refine .of_forall fun p => ?_
  dsimp only [Prod.fst_add, Prod.snd_add]
  rw [mul_assoc c.D, ← mul_add, inv_mul_cancel_left₀ hd.ne',
    mul_assoc c.D, ← mul_add, inv_mul_cancel_left₀ hd.ne']

theorem dil {p : Hy ℝ} (hp : Ev (0 < p)) :
    Lane b c g j T s (dilPhase p z) t := by
  refine ⟨h.fair, h.age_le, h.start, h.finish, ?_⟩
  filter_upwards [h.flying, hp, h.clear] with _ hf hp hc
  refine ⟨smul_ne_zero hp.ne' hc.1, fun u hu => ?_⟩
  rw [(hf.ham j).ray_dil trivial hc.1 trivial hp]
  exact hc.2 u hu

theorem flow {d p : Hy ℝ} (hd : c.D * d⁻¹ ≲[b] 1)
    (hp : Ev (0 < p)) (hz : ‖z.2‖ ≐[b] p) :
    FlowJet b d p (c.ham g j) s z t := by
  have hu := h.dil (hp.mono fun h => inv_pos.mpr h)
  have hz' : ‖(dilPhase p⁻¹ z).2‖ ≐[b] 1 := by
    simp only [dilPhase, norm_smul]
    fgrow [hz, hp]
  refine ((hu.normalized hz' hd).sub
    (AllJetAt.const (c := (z.1, 0)) (h.pos_start.max (.const ‖(0 : V 3)‖)))).congr ?_
  filter_upwards [h.flying, hp, h.ne] with _ hf hp hn
  have he : ContinuousAt (fun v : Pair => (z + dilPhase p v.2).2) 0 :=
    (continuous_const.add ((dilPhaseL p).continuous.comp continuous_snd)).snd.continuousAt
  filter_upwards [he.eventually (eventually_ne_nhds (by simpa [dilPhase] using hn))] with v hv
  rw [show dilPhase p⁻¹ z + v.2 = dilPhase p⁻¹ (z + dilPhase p v.2) from
    Prod.ext rfl (by simp [dilPhase, smul_add, hp.ne'])]
  rw [(hf.ham j).ray_dil trivial hv trivial (inv_pos.mpr hp)]
  exact Prod.ext rfl (by simp [dilPhase])

end Lane

/-!
## Outward trajectories, and assembly of the chart API
-/

theorem Lane.flow_deck
    (h : Lane b c g j T s z t)
    {y : Hy (PS 3)} {i : Hy (Λ 3)} (e : Ev (deckPhase i y = z))
    {d p : Hy ℝ} (hd : c.D * d⁻¹ ≲[b] 1)
    (hp : Ev (0 < p)) (hz : ‖z.2‖ ≐[b] p) :
    FlowJet b d p (c.ham g j) s y t := by
  refine AllJetAt.congr (h.flow hd hp hz) ?_
  filter_upwards [h.flying, h.ne, e] with _ hf hn e
  rw [← e] at hn ⊢
  have he : ContinuousAt (fun v : Lane.Pair => (y + dilPhase p v.2).2) 0 :=
    (continuous_const.add ((dilPhaseL p).continuous.comp continuous_snd)).snd.continuousAt
  filter_upwards [he.eventually (eventually_ne_nhds
    (by simpa [dilPhase, deckPhase] using hn))] with v hv
  rw [show deckPhase i y + dilPhase p v.2 = deckPhase i (y + dilPhase p v.2)
      from Prod.ext (add_right_comm ..) rfl, (hf.ham j).ray_deck trivial hv trivial]
  exact congrArg _ (Prod.ext (add_sub_add_right_eq_sub ..).symm rfl)

theorem Fair.trip (h : Fair c g) (j : Hy ℤ) (hs : Ev (s ∈ uIcc 0 t)) (ht : Ev (t ∈ interval))
    (hr : Reach c s z.1) (hz : Ev (z.2 ≠ 0)) : Trip c (c.ham g j) s z t := by
  obtain ⟨δ, hp, hδ, hm, hbar⟩ := hr.margin
  let i : Hy (Λ 3) := (Cyl.exists_wrap_grid z.1).choose
  let y : Hy (PS 3) := deckPhase i z
  let x : Hy (ℝ → PS 3) := ray (c.ham g j) s z
  let p : Hy (ℝ → PS 3) := ray (c.ham g j) s y
  have hf := h.flying
  have hb : Ev (∀ u ∈ uIcc s t, δ ≤ c.barrier (tx u (p u).1)) := by
    filter_upwards [hf, hp, hδ, hs, ht, hbar, hz] with _ hf hp hδ hs ht hbar hz
    refine hf.barrier hp.le hδ hs ht ?_ hz
    rwa [show y.1 = Cyl.wrap z.1 from (Cyl.exists_wrap_grid _).choose_spec]
  have hv {b : Budget} (ha : age c t ≤ b) : Lane b c g j t s y t := by
    refine ⟨h, ha, hs, .of_forall right_mem_uIcc, ?_⟩
    filter_upwards [hf, hp, hs, ht, hb, hz] with _ hf hp hs ht hb hz
    refine ⟨hz, fun u hu => hf.works.zone_interval ?_ (hp.le.trans (hb u hu))⟩
    rw [tx_zero]
    exact uIcc_subset_Icc (show 0 ∈ interval from by constructor <;> norm_num)
      ht (uIcc_subset_uIcc_right hs hu)
  have he (u : Hy ℝ) : Ev (deckPhase i (x u) = p u) := by
    filter_upwards [hf, hz] with _ hf hz using
      ((hf.ham j).ray_deck trivial hz trivial i).symm
  have hj {b : Budget} (ha : age c t ≤ b)
      {d r u v : Hy ℝ} (hd : c.D * d⁻¹ ≲[b] 1) (hp : Ev (0 < r)) (hy : ‖z.2‖ ≐[b] r)
      (hu : Ev (u ∈ uIcc s t)) (hw : Ev (v ∈ uIcc s t)) :
      FlowJet b d r (c.ham g j) u (x u) v := by
    have hff := ((hv ha).first hu).freq
    exact ((hv ha).part hu hw).flow_deck (he u) hd hp
      ⟨hff.1.trans hy.1, hy.2.trans hff.2⟩
  constructor
  · intro u hu
    refine (Reach.of_raw h.valid hp hm
      ((hb.and hu).mono fun h => h.1 u h.2)).congr (.of_forall rfl) ?_
    filter_upwards [he u] with _ he
    rw [← he]
    exact Cyl.wrap_grid ..
  · intro u hu
    have hff : ‖(p u).2‖ ≐[age c t] ‖z.2‖ := ((hv le_rfl).first hu).freq
    have he' : Ev (‖(x u).2‖ = ‖(p u).2‖) := (he u).mono fun he => by rw [← he]; rfl
    change ‖(x u).2‖ ≐[age c t] ‖z.2‖
    fgrow [hff, he']
  · intro b ha r hp hy u v hu hw
    exact hj ha (by fgrow [h.valid.dPos]) hp hy hu hw
  · intro b ha r hp hy hd u v hu hw
    exact hj ha (by simpa) hp hy hu hw

theorem Fair.pilot (h : Fair c g) : Pilot c g where
  valid := h.valid
  nice := h.nice
  metric := h.metric
  good := h.flying.mono fun h => h.ready.base.good
  speed := h.flying.mono fun h x hx p hp =>
    (h.speed x hx p hp).trans (by linarith only [h.works.bPos])
  speed_chart := h.flying.mono fun h _ _ _ => h.speed_chart
  canonical := h.flying.mono fun h => h.canonical
  smooth := h.lit.smooth
  symbol j _ hb _ hp := h.lit.symbol j hb hp
  symbol_fast j _ hb _ hp := h.lit.symbol_fast j hb hp
  trip j _ _ _ hs := h.trip j hs
  fuzz_vf := h.lit.fuzz_vf

omit [Freq] [Later] in
public theorem fair_impl : FairAPI where
  pilot := Fair.pilot

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Chart.fair_impl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart
