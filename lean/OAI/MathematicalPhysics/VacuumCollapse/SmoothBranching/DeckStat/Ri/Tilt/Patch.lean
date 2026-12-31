module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt.LocalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.LP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickWickAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DFormation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickMaskedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Slicing the quiet fields at a tilt (Ri3)

Proof of `Tilt.API`. Here we apply
the local tilt estimates to a batch of horizontal prices and construct
the disk seed for a patch. Three stages:

* Stack: on tilted spacetime, including the redivision.
* Tip: to disk prices including the cap.
* Output: grade splitting and assembling the disk readout.

The conclusions are for one chart side; no coupling of the estimates
between sides is needed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Stat Stat.D Render Micro
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

section Stack
open Cone.Extensions

open EAlg

/-!
# The tilted chart (Ri3)

We transport to a torus in a `Film`: the disk becomes horizontal.
The `LocalAPI` estimates will ultimately lead to disk prices by
ordinary slice estimation there.

Here we prepare the film (a stack of nested windows). We have
sharp temporality in both slicings: indeed the actual tilt
of the horizontal covector is level-one infinitesimal. Next
we transport equations and estimates into this picture; the
estimates at first are horizontal, obtained by effectively
pulling across a level film.

* `window` is the stack of cutoffs in tilted spacetime, capturing
  the disk and avoiding the vertex. `lens` and `levelLens` are
  films with the tilted and untilted slicing. `SettingOK` collects
  the geometry hypotheses.
* `pull_wave` uses windows 0 through 2 to directly transfer ordinary wave
  prices, on the torus in the new slicing.
* `Stock` collects horizontal estimates coming from the master.
  In particular we exploit the source splitting for the sum of Z.
  Windows 3–6 are the terrain for second-order division in the
  tilted chart, to window 7.
* This gives the split `hi` / `lo` to be used on Z:
  `hi_cost` after division; low piece at low spacetime
  frequency (`lo_low`), also stampable after readout
  (`zread_total`, `lo_stamp`).

-/

open _root_.Filter Topology _root_.Set
open scoped _root_.ContDiff

/-! ## The cutoffs -/

namespace Window

def rimRad (y : V 4) : ℝ := max |y 0| (rad (sp y))

def rim (j : ℕ) : ℝ := 0.02 + 0.01 / (j+1 : ℝ)

theorem rim_anti : StrictAnti rim := fun _ _ h =>
  add_lt_add_right (div_lt_div_of_pos_left (by norm_num) (by positivity) (by gcongr)) _

theorem rim_range (j : ℕ) : rim j ∈ Icc 0.02 0.03 :=
  ⟨le_add_of_nonneg_right (by positivity),
    (rim_anti.antitone (Nat.zero_le j)).trans (by norm_num [rim])⟩

structure Base (j : ℕ) (f : V 4 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  sub : tsupport f ⊆ {y | rimRad y < rim j}
  plateau (y : V 4) (hy : rimRad y ≤ rim (j+1)) : f =ᶠ[𝓝 y] fun _ => 1

theorem exists_base (j : ℕ) : ∃ f, Base j f := by
  have cr : Continuous rimRad :=
    (continuous_apply 0).abs.max (continuous_rad.comp (spCLM 3).continuous)
  have hc : IsCompact {y | rimRad y ≤ rim (j+1)} := by
    refine (isCompact_closedBall 0 (rim (j+1))).of_isClosed_subset
      (isClosed_le cr continuous_const) fun y hy =>
        mem_closedBall_zero_iff.mpr (le_trans (b := rimRad y) ?_ hy)
    nth_rw 1 [← tx_sp y]
    rw [norm_tx]
    exact max_le_max le_rfl (norm_le_rad _)
  have ho : IsOpen {y | rimRad y < rim j} := isOpen_lt cr continuous_const
  obtain ⟨f, d, c, s, p, -⟩ := Cyl.tile_cutoff hc ho
    (fun _ h => lt_of_le_of_lt h (rim_anti (Nat.lt_succ_self _)))
  exact ⟨f, d, c, s, fun _ h => p.filter_mono (nhds_le_nhdsSet (s := {y | rimRad y ≤ rim (j+1)}) h)⟩

end Window

def window (P : Plan) (j : ℕ) : V 4 → ℝ :=
  (Window.exists_base j).choose ∘ stretch P.W

section

open Window

variable {P : Plan} {j k : ℕ} {y : V 4}

theorem window_sub (hy : y ∈ tsupport (window P j)) :
    rimRad (stretch P.W y) ≤ rim j :=
  le_of_lt ((exists_base j).choose_spec.sub
    (tsupport_comp_subset_preimage _ (stretch _).continuous hy))

theorem window_plateau (hy : rimRad (stretch P.W y) ≤ rim (j+1)) :
    window P j =ᶠ[𝓝 y] fun _ => 1 :=
  ((exists_base j).choose_spec.plateau _ hy).comp_tendsto
    (stretch _).continuous.continuousAt

theorem window_nest (P : Plan) (h : j < k) : Nest (window P k) (window P j) :=
  fun _ hy => window_plateau ((window_sub hy).trans (rim_anti.antitone h))

theorem window_sub' (hy : y ∈ tsupport (window P j)) :
    |P.W * y 0| ≤ 0.03 ∧ rad (sp y) ≤ 0.03 := by
  have h := (window_sub hy).trans (rim_range j).2
  rwa [stretch_tx, rimRad, tx_zero, sp_tx, max_le_iff] at h

theorem window_short (h : 1 ≤ P.W) (hy : y ∈ tsupport (window P j)) :
    ‖y‖ ≤ 0.03 := by
  obtain ⟨ht, hx⟩ := window_sub' hy
  rw [abs_mul] at ht
  rw [← tx_sp y, norm_tx]
  exact max_le ((le_mul_of_one_le_left (abs_nonneg _)
    (h.trans (le_abs_self _))).trans ht) ((norm_le_rad _).trans hx)

theorem window_seat {x : V 3} (hx : rad x ≤ 0.02) :
    window P j =ᶠ[𝓝 (tx 0 x)] fun _ => 1 := by
  refine window_plateau (le_trans ?_ (rim_range _).1)
  rw [stretch_tx, tx_zero, mul_zero, sp_tx, rimRad, tx_zero, abs_zero, sp_tx]
  exact max_le (by norm_num) hx

end

/-! ## Tilt to the disk -/

def slope (P : Plan) (ℓ : ℝ) (i : Side) (x : V 3) : ℝ :=
  P.W⁻¹ * (ℓ + rise P i (retract x))

def lens (P : Plan) (ℓ : ℝ) (i : Side) (j : ℕ) : Film :=
  Film.tilt P.W (slope P ℓ i) (window P j)

def levelLens (P : Plan) (ℓ : ℝ) (i : Side) (j : ℕ) : Film :=
  Film.tilt P.W 0 (window P j ∘ fromLevel (slope P ℓ i))

section
variable {P : Plan} {ℓ : ℝ} (i : Side) (j : ℕ)

theorem lens_phys (h : P.W ≠ 0) (t : ℝ) {x : V 3} (hx : rad x ≤ 0.03) :
    (lens P ℓ i j).phys (tx t x) =
      tx (P.W * t + (ℓ + rise P i x)) (P.W • x) := by
  rw [lens, Film.tilt_phys, shear_tx, ← tx_smul, mul_add, slope,
    retract_id hx, mul_inv_cancel_left₀ h]

theorem lens_far (h : P.W ≠ 0) (hb : 2 < P.B) (ho : |ℓ| < 0.001)
    {y : V 4} (hy : y ∈ tsupport (window P j)) :
    0.8 ≤ ‖(lens P ℓ i j).phys y‖ := by
  obtain ⟨t, x⟩ := window_sub' hy
  have hd : ‖(lens P ℓ i j).phys y - site P ℓ i (sp y)‖ ≤ 0.03 := by
    nth_rw 1 [← tx_sp y]
    rw [lens_phys i j h _ x, site_eq, ← tx_sub, sub_self, add_sub_cancel_right, norm_tx]
    exact max_le t (by norm_num)
  rw [norm_sub_rev] at hd
  linarith only [hd, site_floor hb ho.le i (sp y),
    norm_sub_norm_le (site P ℓ i (sp y)) ((lens P ℓ i j).phys y)]

end

variable {P : Hy Plan} {ℓ : Hy ℝ}

section

variable (h : Room P ℓ) (i : Side) (j : ℕ)

include h

theorem slope_good : Slope (slope P ℓ i) where
  per := .of_forall fun x k => by rw [slope, slope, per_retract x k]
  nice x := by
    have ho : AllJetAt sharp 1 (fun _ => ℓ) x := .const (by ugrow [h.offset])
    have hw : AllJetAt sharp 1 (fun _ => P.W⁻¹) x := .const (by ugrow [h.wSharp])
    have hr := retract_jet x
    exact NiceAt.one_iff.mpr
      ((hw.mul (ho.add (hr.comp_left (h.rise_jet i hr.val)))).mono (by ugrow []))
  small := by
    filter_upwards [h.w_large 200 (.const _), h.offset] with _ hw ho x
    have hp : 0 < P.W := lt_trans (by norm_num) hw
    rw [slope, ← div_eq_inv_mul, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact (abs_add_le ..).trans (by linarith only [hw, ho, rise_le_one P i (retract x)])

theorem away (y : Hy (V 4)) (hy : Ev (y ∈ tsupport (window P j))) :
    1 ≲[sharp] ‖shear (slope P ℓ i) y‖ := by
  have he : Ev (0.8 ≤ ‖P.W‖ * ‖shear (slope P ℓ i) y‖) := by
    filter_upwards [h.wpos, h.big, h.offset, hy] with _ hw hb ho hy
    rw [← norm_smul]
    exact lens_far i j hw.ne' hb ho hy
  ugrow [he, h.wSharp]

theorem untilt_short :
    Ev (Cyl.Short (window P j ∘ shear (-(slope P ℓ i)))) := by
  filter_upwards [h.w_large.one_lt, (slope_good h i).small] with _ hw hs y hy
  have hn := window_short hw.le (subset_tsupport (window P j) hy)
  rw [shear, norm_tx, max_le_iff, Real.norm_eq_abs, Pi.neg_apply] at hn
  rw [← tx_sp y, norm_tx]
  refine max_le ?_ (hn.2.trans (by norm_num))
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [abs_le.mp hn.1, abs_le.mp (hs (sp y))]

variable [Freq]

theorem screen : Screen 1 (window P j) := by
  have r := (Window.exists_base j).choose_spec
  refine .one ?_ ((nice_of_compactSupport r.cd r.compact .rfl).stretch h.wSharp.1)
  exact h.w_large.one_lt.mono fun hw _ hy =>
    (window_short hw.le (subset_tsupport _ hy)).trans (by norm_num)

variable [Later]

theorem lens_good : Film.Good (lens P ℓ i j) :=
  Film.tilt_good (h.wpos.mono (·.ne')) (screen h j)
    (slope_good h i).nice (away h i j)

theorem levelLens_good : Film.Good (levelLens P ℓ i j) :=
  Film.untilt_good (h.wpos.mono (·.ne')) (screen h j)
    (slope_good h i).nice (away h i j) (untilt_short h i j)

end

/-! ## Temporality -/

open Ultra.Budget

theorem halo_mono_open {E : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    {k m : ℕ} {s : Set E} {x : Hy E} (h : Halo k s x)
    (hs : IsOpen s) (hle : k ≤ m) : Halo m s x := by
  classical
  obtain ⟨a, ha, hm, near⟩ := h
  choose! t hc hi hs using fun x hx => exists_compact_subset hs (x := x) hx
  exact .of_compact_subset ((ha.map t).mono hle)
    (hm.mono (hc a)) (hm.mono (hs a))
    (near _ (ha.map t) (hm.mono fun h => mem_interior_iff_mem_nhds.mp (hi a h)))

def oriented : Set (Ten ℝ × V 4) :=
  {z | Sliced (mat z.1) ∧ (Cone.ofSlice (mat z.1)).temporal z.2}

theorem oriented_open : IsOpen oriented := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have c := (mat.continuous.comp continuous_fst).tendsto z
  have sym : ∀ᶠ w in 𝓝 z, (mat w.1).IsSymm := .of_forall fun _ => isSymm_mat _
  exact (c.eventually_sliced hz.1 sym).and
    ((c.cone_ofSlice hz.1 sym).eventually_temporal (continuous_snd.tendsto z) hz.2)

def tiltGrad (φ : V 3 → ℝ) (x : V 3) : V 3 :=
  fun j => pd j φ x

theorem tiltGrad_bound (φ : V 3 → ℝ) (x : V 3) :
    ‖tiltGrad φ x‖ ≤ ‖fderiv ℝ φ x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  simpa only [tiltGrad, pd, Pi.norm_single, norm_one, mul_one] using
    (fderiv ℝ φ x).le_opNorm (Pi.single j 1)

theorem slope_flat (h : Room P ℓ) (i : Side) (x : Hy (V 3)) :
    ‖tiltGrad (slope P ℓ i) x‖ ≺[level 1] 1 := by
  have e : Ev (‖tiltGrad (slope P ℓ i) x‖ ≤
      ‖P.W⁻¹‖ * (‖fderiv ℝ (rise P i) (retract x)‖ * ‖fderiv ℝ retract x‖)) := by
    filter_upwards [h.bpos] with _ hb
    have d := ((cd_rise P i hb).differentiable (by simp) _).hasFDerivAt.comp x
      (cd_retract.differentiable (by simp) x).hasFDerivAt
    have d' := ((d.const_add ℓ).const_smul P.W⁻¹).fderiv
    change fderiv ℝ (slope P ℓ i) x = _ at d'
    refine (tiltGrad_bound ..).trans ?_
    rw [d', norm_smul]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _)
  have g := (per_jet per_retract cd_retract (b := level 1) x).fderiv.val
  ugrow [e, g, h.wpos, h.rise_small i (retract x)]

/-- Transport a covector with unit time component. -/
theorem tilt_frame {w : ℝ} {φ : V 3 → ℝ} {η : V 4 → ℝ}
    (hw : w ≠ 0) (hd : Differentiable ℝ φ) (y : V 4) (v : V 3) :
    (Film.tilt w φ η).frame y *ᵥ tx 1 v =
      (rad ((Film.tilt w φ η).phys y) * w⁻¹) • tx 1 (v - tiltGrad φ (sp y)) := by
  let g := Film.tilt w φ η
  have e : g.toNat = fun z => shear (-φ) (w⁻¹ • z) := by
    funext z
    show stretch 1⁻¹ ((Film.tilt w φ η).coords z) = _
    rw [inv_one, stretch_one, Film.tilt_coords]
  have p (j : Fin 4) : pd j g.toNat (g.phys y) =
      w⁻¹ • pd j (shear (-φ)) (shear φ y) := by
    rw [e, pd, fderiv_comp_smul, Film.tilt_phys, inv_smul_smul₀ hw]
    rfl
  funext j
  change (rad _ • pd j g.toNat _) ⬝ᵥ tx 1 v = _
  rw [p, smul_smul, smul_dotProduct, Pi.smul_apply]
  congr 1
  have hd' := hd.neg (sp (shear φ y))
  have hs : sp (shear φ y) = sp y := sp_tx ..
  induction j using Fin.cases with
  | zero => rw [pd_shear_zero hd', single_dotProduct, tx_zero, one_mul, tx_zero]
  | succ i =>
    rw [pd_shear_succ hd', add_dotProduct, smul_dotProduct, single_dotProduct, one_mul,
      single_dotProduct, tx_zero, one_mul, tx_succ, smul_eq_mul, mul_one, hs, pd_neg, tx_succ]
    rfl

theorem tx_unit : tx 1 (0 : V 3) = Pi.single 0 1 := by
  funext j
  induction j using Fin.cases <;> simp

theorem oriented_smul {a : Hy (Ten ℝ)} {u : Hy (V 3)} {r : Hy ℝ}
    (ha : Halo 1 {z | Sliced (mat z)} a)
    (hu : ‖u‖ ≺[level 1] 1)
    (hp : Ev (0 ≤ r)) (hr : r ≐[sharp] 1) :
    Halo 2 oriented (a, r • tx 1 u) := by
  have hz : Halo 1 oriented (a, tx 1 0) := by
    simp only [tx_unit]
    exact ha.map (fun _ _ => continuousAt_id.prodMk continuousAt_const)
      (fun _ h => ⟨h, Sliced.temporal h⟩)
  have hi : Halo 2 oriented (a, tx 1 u) := by
    refine halo_mono_open (hz.perturb ?_) oriented_open (by decide)
    simp only [Prod.dist_eq, dist_self]
    simpa only [dist_eq_norm, ← tx_sub, sub_self, sub_zero,
      norm_tx, norm_zero, max_eq_right (norm_nonneg _)] using hu
  have hr₀ : Halo 2 univ r := .univ_of_norm (by ugrow [hr])
  have hr₁ := (hr₀.of_closed isClosed_Ici hp).inter (hr₀.punctured (by ugrow [hr]))
  exact (hi.prod hr₁).map (fun _ _ =>
    continuousAt_fst.fst.prodMk (continuousAt_snd.smul continuousAt_fst.snd))
    (fun _ hz => ⟨hz.1.1, hz.1.2.smul (lt_of_le_of_ne' hz.2.1 hz.2.2)⟩)

structure SettingOK (P : Hy Plan) (ℓ : Hy ℝ) (d : Hy Core) : Prop where
  room : Room P ℓ
  bg : Background d
  coarse ⦃z : Hy (V 4)⦄ : Ev (z ≠ 0) → Halo 1 {a | Sliced (mat a)} (d.g z)

section

variable [Freq] [Later] {d : Hy Core}

namespace SettingOK

variable (h : SettingOK P ℓ d) (i : Side) (j : ℕ)

include h

theorem orient {y : Hy (V 4)} {v : Hy (V 3)}
    (hy : Ev (y ∈ tsupport (window P j))) (hv : ‖v‖ ≺[level 1] 1) :
    Halo 2 oriented
      (d.g ((lens P ℓ i j).phys y), (lens P ℓ i j).frame y *ᵥ tx 1 v) := by
  have s := slope_good h.room i
  have hd := s.nice.cd (.of_forall one_ne_zero) 1
  have hu : ‖v - tiltGrad (slope P ℓ i) (sp y)‖ ≺[level 1] 1 := by
    have he : Ev (‖v - tiltGrad (slope P ℓ i) (sp y)‖ ≤
        ‖v‖ + ‖tiltGrad (slope P ℓ i) (sp y)‖) := .of_forall (norm_sub_le ..)
    ugrow [hv, slope_flat h.room i (sp y), he]
  have hw : rad ((lens P ℓ i j).phys y) ≐[sharp] P.W :=
    Film.tilt_radius (screen h.room j) s.nice hy (away h.room i j y hy)
  refine (oriented_smul (h.coarse ((lens_good h.room i j).phys_ne hy))
    hu (h.room.wpos.mono fun hp =>
      mul_nonneg (rad_nonneg ((lens P ℓ i j).phys y)) (inv_nonneg.mpr hp.le))
    (by ugrow [hw, h.room.wpos])).congr ?_
  filter_upwards [hd, h.room.wpos] with _ hd hw
  exact congrArg _ (tilt_frame hw.ne' (hd.differentiable (by simp)) _ _).symm

theorem form : Form.Good ((lens P ℓ i j).form d) := by
  refine (lens_good h.room i j).form_good h.bg fun y hy => ?_
  rw [← tx_unit]
  exact h.orient i j hy (by simp only [norm_zero]; ugrow [])

theorem dual : DualTime (slope P ℓ i) ((lens P ℓ i j).form d) where
  slope := slope_good h.room i
  rate := .of_forall rfl
  temporal _ hy :=
    (h.orient i j hy (slope_flat h.room i _)).congr
      (.of_forall (congrArg (Prod.mk · _) (d.row_g0 _).symm))

end SettingOK

/-! ## Horizontal transfer and equations -/

section

variable (h : Room P ℓ) (i : Side) {j k : ℕ}
variable {u v : Hy Tensor}

include h

theorem pull_lhs (d : Hy Core) (w : j < k) (hu : CReg u) :
    Ev ((lens P ℓ i k).pull (lhs d u) =
        ((lens P ℓ i k).form d).lhs ((lens P ℓ i j).pull u)) := by
  filter_upwards [(lens_good h i k).regular, hu.cd (.of_forall one_ne_zero) 2] with _ a b
  exact (a.lhs_pull d (window_nest P w) b).symm

theorem pull_quad (d : Hy Core) (w : j < k) (hu : CReg u) (hv : CReg v) :
    Ev ((lens P ℓ i k).pull (quadOp d u v) =
        ((lens P ℓ i k).form d).quadOp ((lens P ℓ i j).pull u) ((lens P ℓ i j).pull v)) := by
  filter_upwards [(lens_good h i k).regular, hu.cd (.of_forall one_ne_zero) 2,
    hv.cd (.of_forall one_ne_zero) 2] with _ a b c
  exact (a.quadOp_pull d (window_nest P w) b c).symm

omit [Later] in
theorem pull_horizontal (j : ℕ) (u : Hy Tensor) :
    Ev ((levelLens P ℓ i j).pull u =
        (lens P ℓ i j).pull u ∘ fromLevel (slope P ℓ i)) := by
  filter_upwards [(slope_good h i).per, (screen h j).short, untilt_short h i j]
    with _ a b c
  exact (Film.untilt_pull _ a b c u).symm

variable [BridgeAPI]

theorem pull_hSlip [PacketAPI] (j : ℕ) {p b : Hy ℝ} {tight : Prop}
    (hu : CSlip tight p u b) :
    Slip tight p ((lens P ℓ i j).pull u ∘ fromLevel (slope P ℓ i)) b :=
  ((levelLens_good h i j).pull_slip (.of_forall (Film.tilt_zero_level ..)) hu).congr
    (pull_horizontal h i j u)

end

variable {T I : Hy Type} [∀ [UIdx], Nonempty T] [∀ [UIdx], Nonempty I]
variable {m : Family (Mask I)} {x : Bool} {p b : Hy ℝ} {f : Family (T → I → Tensor)}

theorem pull_hCost [BridgeAPI] (h : Room P ℓ) (i : Side) (j : ℕ)
    (u : MBill m x True p f b) :
    HCost (slope P ℓ i) m x True p
      (fun t k => (lens P ℓ i j).pull (f t k)) b := by
  have c : (masked subpow m x).CBill True p (fun k : T × I => injectField ℂ (f k.1 k.2)) b :=
    ⟨u.scale, u.tame, fun k => (u.bundle k.1 k.2).map (injectVec ℂ).toContinuousLinearMap, u.cost⟩
  refine ((levelLens_good h i j).pull_bill (.of_forall (Film.tilt_zero_level ..)) c).congr ?_
  refine Pay.family_ext fun k => ?_
  filter_upwards [pull_horizontal h i j (f k.1 k.2)] with _ e
  rw [← e]
  exact Film.pull_map _ (injectVec ℂ) _

omit [Later] in
theorem hCost_congr {φ : Hy (V 3 → ℝ)} {g : Family (T → I → Tensor)}
    (u : HCost φ m x True p f b) (e : ∀ (t : Family T) (k : Family I), Ev (f t k = g t k)) :
    HCost φ m x True p g b :=
  Tariff.Bill.congr u (Pay.family_ext fun k =>
    (e k.1 k.2).mono fun e => by beta_reduce; rw [e])

/-- Transfer ordinary waves through windows 0, 1, 2. -/
theorem SettingOK.pull_wave [BridgeAPI] [LocalAPI] (h : SettingOK P ℓ d)
    (i : Side) (hp : High p) (u : WaveBill d m x p f b) :
    TCost m x True p (fun t k => (lens P ℓ i 2).pull (f t k)) (b / p) := by
  have tilted := LocalAPI.transfer (h.form i 1) (h.dual i 1) (screen h.room 2)
    (.of_forall (window_nest P (by decide))) hp (pull_hCost h.room i 0 u.value)
    (hCost_congr (pull_hCost h.room i 1 u.eqn) fun t k =>
      pull_lhs h.room i d (by decide) (u.value.bundle t k).low.reg)
  refine Tariff.Bill.congr tilted (.of_forall (funext fun k => ?_))
  exact congrArg _ (Film.pull_withCut (d := lens P ℓ i 0) (window_nest P
    (show 0 < 2 from by decide)) _).symm

end

/-! ## Re-division of Z

We sum Z before dividing in tilted spacetime frequency.
The new dyads to keep for pricing run down only to order 0.465
(versus 0.46 for source Z). The remaining low piece will get
a direct readout bound. Here we do all the spacetime estimates;
returning ultimately to the spatial disk will use this as input.
-/

variable [Freq]
local notation "N" => Freq.N

structure Stock {T : Hy Type} (P : Hy Plan) (ℓ : Hy ℝ) (d : Hy Core)
    (δ : ℝ) (base : Family (NoiseSlot → Tensor))
    (u : Family (T → Parts)) (p : Family (T → Pieces NoiseSlot)) : Prop where
  ok : SettingOK P ℓ d
  pos : 0 < δ
  batch : Batch d δ u
  hor : Horizontal d δ base p
  motion (a x : Bool) : a ≠ x →
    MBill (mask a) x True N
      (fun t k => lhs d ((p t).A k) +
        (2 : ℝ) • quadOp d (Parts.w N (u t)) ((p t).A k))
      (Npow (-1.5) / N)

def kneeSet (n : ℝ) : Finset ℕ := {j ∈ blocks n | dyFreq j ≤ knee n}

omit [Freq] in
theorem w_eq (n : ℝ) (u : Parts) : Parts.w n u = ∑ j ∈ kneeSet n, u.1 j := by
  rw [Parts.w, Parts.through, LinearMap.sum_apply]
  rfl

theorem knee_card : (kneeSet N).card ≲ₛ 1 :=
  blocks_subset_card (.of_forall fun [_] => Finset.filter_subset ..)

variable {d : Hy Core} {δ : ℝ}

theorem knee_slot {u : Hy Parts} (h : CanUse d δ u) (pos : 0 < δ)
    {j : Hy ℕ} (hj : Ev (j ∈ kneeSet N)) :
    dyFreq j ≲ₛ N ∧ CSlip False (dyFreq j) (u.1 j) (1 / (N * bern (dyFreq j))) := by
  simp only [kneeSet, Finset.mem_filter, ev_and] at hj
  have s : Scale (dyFreq j) := block_scale hj.1
  have t := h.slot hj.1
  refine ⟨by dgrow [freq_hints, s.pos, hj.2], s, ?_, t.bundle.low.bundle, t.slice.trans ?_⟩
  · exact Tame.one.div (Freq.tame.mul (s.tame.rpow_posBase s.pos _))
  · have hr : radius N δ ≲ₛ N ^ (-1 : ℝ) :=
      Npow.le (by linarith only [pos])
    dgrow [freq_hints, hr, s.lower, s.pos] unfolding [bern]

theorem knee_low {u : Hy Parts} (h : CanUse d δ u) (pos : 0 < δ) :
    CLow N (Parts.w N u) := by
  simp only [w_eq]
  refine (CBundle.hsum (α := False) (knee_card.mono subpow_le_poly) ?_).low
  intro j hj
  obtain ⟨b, u⟩ := knee_slot h pos hj
  exact (u.low.mono b).bundle

variable {T : Hy Type} {base : Family (NoiseSlot → Tensor)}
  {u : Family (T → Parts)} {p : Family (T → Pieces NoiseSlot)}

namespace Stock

variable (h : Stock P ℓ d δ base u p) (i : Side)
include h

theorem a_bundle (t : Family T) (k : Family NoiseSlot) :
    CBundle True N ((p t).A k) :=
  (h.hor.A false true (by decide)).value.bundle t k

variable [∀ [UIdx], Nonempty T]
  [Later] [PacketAPI] [BridgeAPI] [LocalAPI]

theorem primary : Primary (slope P ℓ i) ((lens P ℓ i 3).form d)
    (fun t => (lens P ℓ i 2).pull (Parts.w N (u t)))
    (fun t k => (lens P ℓ i 2).pull ((p t).A k)) where
  value a := h.ok.pull_wave i Freq.high (h.hor.A _ _ (by simp))
  low := by
    refine ⟨kneeSet N, fun j t => (lens P ℓ i 2).pull ((u t).1 j), knee_card, ?_, ?_⟩
    · intro j hj
      have s (t : Family T) := knee_slot (h.batch t) h.pos hj
      let t : Family T := Classical.ofNonempty
      exact ⟨_, (s t).2.scale, (s t).1, fun t => pull_hSlip h.ok.room i _ (s t).2⟩
    · exact .of_forall (funext fun t => by simp only [w_eq, map_sum, Finset.sum_apply])
  motion a := by
    refine hCost_congr (pull_hCost h.ok.room i 3 (h.motion _ _ (by simp))) fun t k => ?_
    have can := (knee_low (h.batch t) h.pos).reg
    have ar := (h.a_bundle t k).low.reg
    have l := pull_lhs h.ok.room i d (show 2 < 3 from by decide) ar
    have q := pull_quad h.ok.room i d (show 2 < 3 from by decide) can ar
    filter_upwards [l, q] with _ l q
    simp only [map_add, map_smul, l, q]

end Stock

theorem active_sub : Ev (active N ⊆ blocks N) :=
  .of_forall fun [_] => Finset.filter_subset ..

theorem active_card : (active N).card ≲ₛ 1 :=
  blocks_subset_card active_sub

theorem active_freq {j : Hy ℕ} (hj : Ev (j ∈ active N)) :
    High (width N j) ∧ N ^ (0.46 : ℝ) ≲ₛ width N j ∧ width N j ≲ₛ N := by
  simp only [mem_active, ev_and] at hj
  constructor
  · constructor <;> dgrow [hj.2.1, freq_hints] unfolding [width]
  · dgrow [hj.2.1, freq_hints] unfolding [width]

theorem active_remainder [Later] [BridgeAPI] [PacketAPI] {f : Hy Tensor} (hf : CLow N f) :
    CLow (N ^ (0.46 : ℝ)) (f - ∑ j ∈ active N, cLP (dyFreq j) f) := by
  refine hf.bundle.remainder Freq.scale (by fgrow [Freq.large]) active_sub
    fun j hj miss b _ => ?_
  simp only [mem_active, ev_and] at miss
  by_contra gt
  exact miss ⟨hj, by dgrow [gt, b, (block_scale hj).pos, freq_hints] unfolding [dyFreq]⟩

/-- Aggregation before redivision. -/
def totalZ {K : Type} (n : ℝ) (p : Pieces K) : K × K → Tensor :=
  ∑ j ∈ active n, p.Z j

def missed (n : ℝ) (f : Tensor) : Tensor :=
  f - ∑ j ∈ active n, cLP (dyFreq j) f

omit [Freq] in
theorem lhs_totalZ {K : Type} (n : ℝ) (p : Pieces K) (d : Core) (k : K × K)
    (f : Tensor) :
    lhs d (totalZ n p k) + f - missed n f =
      ∑ j ∈ active n, (lhs d (p.Z j k) + cLP (dyFreq j) f) := by
  rw [totalZ, Finset.sum_apply, missed, sub_sub_eq_add_sub, Finset.sum_add_distrib]
  have e : lhs d (∑ j ∈ active n, p.Z j k) = ∑ j ∈ active n, lhs d (p.Z j k) :=
    map_sum (lhsL ℝ d) _ _
  rw [e]; abel

namespace Stock

variable (h : Stock P ℓ d δ base u p) (i : Side)

include h

theorem z_bill {j : Hy ℕ} (hj : Ev (j ∈ active N))
    (a b x : Bool) (hx : a ≠ x ∨ b ≠ x) :
    QuadraticBill d p j (mask2 a b) x (zPrice a b (width N j)) := by
  by_cases e : a = b
  · simp only [zPrice, ite_eq_left e]
    exact h.hor.Z hj _ _ _ hx
  · simp only [zPrice, ite_eq_right e]
    exact h.hor.Z_mix hj _ _ _ e

theorem totalZ_low (t : Family T) (k : Family (NoiseSlot × NoiseSlot)) :
    CLow N (totalZ N (p t) k) := by
  simp only [totalZ, Finset.sum_apply]
  refine (CBundle.hsum (α := False) (active_card.mono subpow_le_poly) ?_).low
  intro j hj
  have z := (h.z_bill hj false false true (by decide)).value.bundle t k
  exact (z.low.mono (active_freq hj).2.2).bundle

variable [Later] [BridgeAPI] [PacketAPI]

theorem missed_low (t : Family T) (k l : Family NoiseSlot) :
    CLow (N ^ (0.46 : ℝ)) (missed N (quadOp d ((p t).A k) ((p t).A l))) := by
  apply active_remainder
  obtain ⟨_, hk⟩ := (h.a_bundle t k).exists_stamp Freq.scale
  obtain ⟨_, hl⟩ := (h.a_bundle t l).exists_stamp Freq.scale
  have nice := h.ok.bg.quadOp sharp_le Freq.scale.lower hk.nice hl.nice
  exact nice.low Freq.scale (by fgrow [hk.tame, hl.tame, Freq.tame])

variable [∀ [UIdx], Nonempty T]

theorem secondary (a b x : Bool) (hx : a ≠ x ∨ b ≠ x) :
    Secondary (slope P ℓ i) ((lens P ℓ i 6).form d)
      (fun t k => (lens P ℓ i 2).pull ((p t).A k))
      (fun t k => (lens P ℓ i 2).pull (totalZ N (p t) k)) a b x where
  proper := hx
  value := by
    refine ⟨active N, fun j t k => (lens P ℓ i 2).pull ((p t).Z j k), active_card, ?_, ?_⟩
    · exact fun _ hj => ⟨_, (active_freq hj).1,
        pull_hCost h.ok.room i _ (h.z_bill hj a b x hx).value⟩
    · exact .of_forall (funext fun t => funext fun k => by
        simp only [totalZ, Finset.sum_apply, map_sum])
  source := by
    refine ⟨(fun t k => (lens P ℓ i 6).pull (missed N
      (quadOp d ((p t).A k.1) ((p t).A k.2)))), ?_, active N,
      (fun j t k => (lens P ℓ i 6).pull (lhs d ((p t).Z j k) +
        cLP (dyFreq j) (quadOp d ((p t).A k.1) ((p t).A k.2)))),
      active_card, ?_, ?_⟩
    · exact fun t k => ((lens_good h.ok.room i 6).pull_bundle
        (freq_high (by norm_num) (by norm_num)).scale
        (h.missed_low t k.1 k.2).bundle).low
    · exact fun _ hj => ⟨_, (active_freq hj).1,
        pull_hCost h.ok.room i _ (h.z_bill hj a b x hx).eqn⟩
    · refine Pay.family_ext fun t => Pay.family_ext fun k => ?_
      have l := pull_lhs h.ok.room i d (show 2 < 6 from by decide) (h.totalZ_low t k).reg
      have q := pull_quad h.ok.room i d (show 2 < 6 from by decide)
        (h.a_bundle t k.1).low.reg (h.a_bundle t k.2).low.reg
      filter_upwards [l, q] with _ l q
      simp only [Finset.sum_apply]
      rw [← l, ← q, ← map_add, ← map_sub, lhs_totalZ, map_sum]

end Stock

/-! ## The new splitting -/

def ridge (n : ℝ) : Finset ℕ :=
  {j ∈ blocks n | n ^ (0.465 : ℝ) ≤ dyFreq j}

theorem ridge_sub : Ev (ridge N ⊆ blocks N) :=
  .of_forall fun [_] => Finset.filter_subset ..

theorem ridge_card : (ridge N).card ≲ₛ 1 :=
  blocks_subset_card ridge_sub

theorem ridge_freq {j : Hy ℕ} (hj : Ev (j ∈ ridge N)) :
    High (dyFreq j) ∧ N ^ (0.46 : ℝ) ≺ₛ dyFreq j := by
  simp only [ridge, Finset.mem_filter, ev_and] at hj
  have s : Scale (dyFreq j) := block_scale hj.1
  exact ⟨⟨s.pos, by dgrow [hj.2, freq_hints], s.upper⟩, by dgrow [hj.2, freq_hints]⟩

theorem below_ridge (j : Hy ℕ) (hj : Ev (j ∈ blocks N)) (hm : ¬ Ev (j ∈ ridge N)) :
    dyFreq j ≲ₛ N ^ (0.465 : ℝ) := by
  simp only [ridge, Finset.mem_filter, ev_and, hj, true_and] at hm
  have s : Scale (dyFreq j) := block_scale hj
  dgrow [s.pos, hm, freq_hints]

section
variable (P : Plan) (ℓ : ℝ) (i : Side) (n : ℝ)

def trim : Tensor →ₗ[ℝ] Tensor where
  toFun f y := Cyl.wrapFun (window P 7) y • f y
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' a b := funext fun y => smul_comm _ a (b y)

def hi (j : ℕ) : Tensor →ₗ[ℝ] Tensor :=
  trim P ∘ₗ tLP (dyFreq j) ∘ₗ (lens P ℓ i 2).pull

def lo : Tensor →ₗ[ℝ] Tensor :=
  trim P ∘ₗ (LinearMap.id - ∑ j ∈ ridge n, tLP (dyFreq j)) ∘ₗ (lens P ℓ i 2).pull

omit [Freq] in
theorem lo_eq (f : Tensor) :
    lo P ℓ i n f = trim P ((lens P ℓ i 2).pull f -
      ∑ j ∈ ridge n, tLP (dyFreq j) ((lens P ℓ i 2).pull f)) := by
  simp only [lo, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.sum_apply]

omit [Freq] in
theorem split_lens (f : Tensor) :
    (lens P ℓ i 7).pull f = lo P ℓ i n f + ∑ j ∈ ridge n, hi P ℓ i j f := by
  simp only [lo_eq, hi, LinearMap.comp_apply, ← map_sum, ← map_add, sub_add_cancel]
  exact Film.pull_withCut (d := lens P ℓ i 2) (window_nest P (by decide)) f

end

theorem zread_total {p : Family (Pieces NoiseSlot)} {dice : Family Dice} (hr : ZRead p dice) :
    CStamp False N (wick2 dice (totalZ N p)) (Npow (-1.73)) := by
  simp only [totalZ, map_sum]
  refine CStamp.hsum Freq.scale (Npow.tame _) active_card fun j hj => ?_
  obtain ⟨high, b, c⟩ := active_freq hj
  have g := (hr hj).trans (B := Npow (-1.73))
    (by dgrow [high.pos, b, freq_hints] unfolding [Npow]) (Npow.tame _)
  exact ⟨Freq.scale, g.tame, (g.low.mono c).bundle, g.sup⟩

theorem low_scale : Scale (N ^ (0.465 : ℝ)) :=
  (freq_high (by norm_num) (by norm_num)).scale

variable [Later] [PacketAPI]

theorem trim_stamp (h : Room P ℓ) : Stamp False 1 (Cyl.wrapFun (window P 7)) 1 := by
  refine Nice.stamp ?_ .one .one (.of_forall (Cyl.tPer_wrapFun _))
  exact ((screen h 7).wrap.mono_budget sharp_le).congr
    (.of_forall (funext fun y => by simp only [Function.comp_apply, stretch_one]))

variable [BridgeAPI]

theorem lo_stamp [LPAPI] (h : Room P ℓ) (i : Side) {f : Hy Tensor} {B : Hy ℝ}
    (hf : CStamp False N f B) :
    Stamp False (N ^ (0.465 : ℝ)) (lo P ℓ i N f) B := by
  simp only [lo_eq]
  have stamp := (lens_good h i 2).pull_stamp hf
  exact (stamp.remainder low_scale (by fgrow [Freq.large]) ridge_sub
    (fun j hj hm _ _ => below_ridge j hj hm)).times₁ (trim_stamp h)

theorem lo_low [LPAPI] (h : Room P ℓ) (i : Side) {f : Hy Tensor}
    (hf : CLow N f) : Low (N ^ (0.465 : ℝ)) (lo P ℓ i N f) := by
  obtain ⟨_, hs⟩ := hf.bundle.exists_stamp Freq.scale
  exact (lo_stamp h i hs).low

theorem hi_far {I : Hy Type} [∀ [UIdx], Nonempty T] [∀ [UIdx], Nonempty I]
    {f : Family (T → I → Tensor)} (h : Room P ℓ) (i : Side)
    (hf : ∀ (t : Family T) (k : Family I), CLow N (f t k))
    {j : Hy ℕ} (hj : Scale (dyFreq j)) (far : N ≺ₛ dyFreq j)
    (m : Family (Mask I)) (x : Bool) {B : Hy ℝ} (hb : Tame B) :
    TCost m x True (dyFreq j) (fun t k => hi P ℓ i j (f t k)) B := by
  let g : Family (T × I → V 4 → Ten ℂ) :=
    fun k => injectField ℂ ((lens P ℓ i 2).pull (f k.1 k.2))
  have bun (k : Family (T × I)) : Bundle False N (g k) :=
    ((lens_good h i 2).pull_bundle Freq.scale (hf k.1 k.2).bundle).map
      (injectVec ℂ).toContinuousLinearMap
  have c : (masked subpow m x).Bill True (dyFreq j)
      (fun k : T × I => tLP (dyFreq j) (g k)) B :=
    (Tariff.Bill.zero hj hb).fuzz (fun k => (bun k).low.reg.tLP _)
      (fun k => ((bun k).tLP_fuzz Freq.scale hj (fun he => far he.1)).symm)
  refine (c.times₁ (trim_stamp h)).congr (.of_forall (funext fun k => ?_))
  have e : tLP (dyFreq j) (g k) =
      injectField ℂ (tLP (dyFreq j) ((lens P ℓ i 2).pull (f k.1 k.2))) :=
    tLP_clm (dyFreq j) (injectVec ℂ).toContinuousLinearMap ((lens P ℓ i 2).pull (f k.1 k.2))
  funext y
  rw [e]
  exact (map_smul (injectVec ℂ) _ _).symm

omit [Later] [PacketAPI] [BridgeAPI] in
theorem zPrice_tame (a b : Bool) {q : Hy ℝ} (hq : Tame q) :
    Tame (zPrice a b q) := by
  by_cases e : a = b
  · simp only [zPrice, ite_eq_left e]
    exact (Npow.tame _).div hq
  · simp only [zPrice, ite_eq_right e]
    exact Npow.tame _

/-- Prices after redivision. -/
theorem Stock.hi_cost [∀ [UIdx], Nonempty T] [LocalAPI]
    (h : Stock P ℓ d δ base u p) (i : Side)
    (a b x : Bool) (hx : a ≠ x ∨ b ≠ x) {j : Hy ℕ} (hj : Ev (j ∈ ridge N)) :
    TCost (mask2 a b) x True (dyFreq j)
      (fun t k => hi P ℓ i j (totalZ N (p t) k)) (zPrice a b (dyFreq j) / dyFreq j) := by
  obtain ⟨high, large⟩ := ridge_freq hj
  by_cases far : N ≺ₛ dyFreq j
  · exact hi_far h.ok.room i h.totalZ_low high.scale far _ _
      ((zPrice_tame a b high.tame).div high.tame)
  let terrain : Hy Division.Terrain :=
    ⟨(lens P ℓ i 3).form d, window P 6, window P 5, window P 4⟩
  have good : Division.Terrain.Good terrain :=
    ⟨h.ok.form i _, screen h.ok.room _, screen h.ok.room _, screen h.ok.room _,
      .of_forall (window_nest P (by decide)), .of_forall (window_nest P (by decide)),
      .of_forall (window_nest P (by decide))⟩
  exact LocalAPI.second good (h.ok.dual i _) (screen h.ok.room 7)
    (.of_forall (window_nest P (by decide))) (h.primary i) (h.secondary i _ _ _ hx)
    high large (not_not.mp far)

end Stack

section Tip

open EAlg

/-!
# Tilted pricing on the disk (Ri3)

From the tilted film bills we now have disk prices (and frequency ceilings).
The trace on the tilted slice is an ordinary slice there. This is the
operation `tip`. To estimate it, we build a field out of position, velocity
and the trace frame and cutoff in the film variables (`Glass.field`).
Then we slice and lift: this last estimate is `Lift.spot` and is developed first.
`tip_pull` shows that `tip` of a pull from the physical spacetime agrees
exactly with the physical operation `dish` (which directly reads
the data at physical locations on the disk).

We have yet to split the trace into grades, but give here a few technical
tools for it. We'll remove very low spatial frequencies (`clean`); on the
hard-annulus records (`crop`) this has no effect. `white_small` is a general
high-probability estimate for such a removed term, from a white price.
-/

open Stat.Rf

local notation "N" => Freq.N
local notation "Λₛ" => (Λ 3 × RawIx)

/-! ## Spots: a disk price and frequency ceiling -/

theorem band_diag (m x : Report) (q : ℝ) :
    lpBand q (diagOp m x) = diagOp m (lpBand q x) :=
  funext fun _ => mul_left_comm ..

section Spots

variable [Freq] {I : Hy Type} {p q : Hy ℝ} {m : Hy Report}

theorem dust_map {M : Hy (Op Λₛ Λₛ)} {x : Hy Report} (hx : Dust x)
    (h : OBd poly 1 1 M 1) : Dust (M x) :=
  (h.ap_right hx).trans (by ugrow [])

def Tail (p : Hy ℝ) (x : Hy Report) : Prop :=
  ∀ q : Hy ℝ, Dyad q → p ≺ₛ q → Dust (lpBand q x)

theorem Tail.diag {x : Hy Report} (h : Tail p x)
    (hm : OBd subpow 1 1 (diagOp m) 1) : Tail p (diagOp m x) := by
  intro q hq far
  simp only [band_diag]
  exact dust_map (h q hq far) (hm.mono subpow_le_poly)

structure Spot (t : Tariff subpow I) (p : Hy ℝ) (x : Family (I → Report)) (b : Hy ℝ) :
    Prop where
  cost : t.Cost x b
  tail (k : Family I) : Tail p (x k)

namespace Spot

variable {t : Tariff subpow I} {x y : Family (I → Report)} {a b : Hy ℝ}

theorem congr (h : Spot t p x a) (e : Ev (x = y)) : Spot t p y a :=
  ⟨h.cost.congr e, fun k q hq far =>
    (h.tail k q hq far).congr (e.mono fun he => by beta_reduce; rw [he])⟩

theorem trans (h : Spot t p x a) (e : a ≲ₛ b) : Spot t p x b :=
  ⟨h.cost.trans e, h.tail⟩

theorem mono (h : Spot t p x a) (e : p ≲ₛ q) : Spot t q x a :=
  ⟨h.cost, fun i r hr er => h.tail i r hr (by ugrow [e, er])⟩

theorem add (h : Spot t p x a) (g : Spot t p y a) : Spot t p (x + y) a :=
  ⟨h.cost.add g.cost, fun i q hq far => by
    simp only [Pi.add_apply, map_add]
    exact (h.tail i q hq far).add (g.tail i q hq far)⟩

theorem diag (h : Spot t p x a) (hm : OBd subpow 1 1 (diagOp m) 1) :
    Spot t p (fun i => diagOp m (x i)) a :=
  ⟨h.cost.map₁ hm, fun i => (h.tail i).diag hm⟩

theorem hsum {s : Hy (Finset ℕ)} {f : Family (ℕ → I → Report)}
    (ha : Ev (a ≠ 0)) (hs : s.card ≲ₛ 1)
    (h : ∀ j : Hy ℕ, Ev (j ∈ s) → Spot t p (f j) a) :
    Spot t p (∑ j ∈ s, f j) a :=
  ⟨.hsum₁ ha hs fun j hj => (h j hj).cost, fun i q hq far => by
    simp only [Finset.sum_apply, map_sum]
    exact Dust.hsum_poly (hs.mono subpow_le_poly) fun j hj => (h j hj).tail i q hq far⟩

end Spot

end Spots

/-! ## Lifting a spatial field

Price an LP cap of a Fourier lift with a bracket on the position slots.
The input field carries the frequency scale p as an extra factor on those slots;
the lift costs at most constant times 1 + q/p at dyad q. Thus through
frequencies of order p we use the direct price called for in `Spot`, and further
out we combine this with a dust bound.
-/

def saucer (n : ℝ) : Op Λₛ Λₛ :=
  lpLow (n^2 / 8)

theorem saucer_supp {n : ℝ} (h : 1 ≤ n^2 / 8) (x : Report) :
    Supported (fball (n^2 / 2)) (saucer n x) :=
  (supported_lpLow h x).mono (fball_mono (by linarith only [h]))

theorem saucer_blocks {n : ℝ} (h : 3 ≤ n) (x : Report) :
    ∑ j ∈ blocks n, lpBand (2^j) (saucer n x) = saucer n x := by
  have h₁ : 1 ≤ n := le_trans (by norm_num) h
  have h₂ : 1 ≤ n^2 / 8 := by
    have : (3 : ℝ)^2 ≤ n^2 := by gcongr
    linarith only [this]
  rw [← LinearMap.sum_apply, blocks, lpBand_sum]
  refine lpLow_eq (by positivity) ((saucer_supp h₂ x).mono (fball_mono ?_))
  exact (half_le_self (sq_nonneg _)).trans ((pow_le_pow_right₀ h₁
    (by decide : 2 ≤ 3)).trans (pow_lastBlock h₁).1)

namespace Lift

def weight (p : ℝ) (k : Λₛ) : ℝ :=
  if order k.2 = 1 then brk (freq k.1) / p else 1

def lift (n p : ℝ) : Op Λₛ Λₛ :=
  saucer n ∘ₗ diagOp (fun k => weight p k)

def clip (n p q : ℝ) : Op Λₛ Λₛ :=
  saucer n ∘ₗ diagOp (fun k => ((min (weight p k) (1 + 3*q/p) : ℝ) : ℂ))

theorem band {n p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (x : Report) :
    lpBand q (lift n p x) = clip n p q (lpBand q x) := by
  unfold lift clip
  rw [LinearMap.comp_apply]
  rw [show ∀ y, lpBand q (saucer n y) = saucer n (lpBand q y)
    from fun _ => band_diag .., band_diag, LinearMap.comp_apply]
  refine congrArg _ (funext fun k => ?_)
  rw [diagOp_apply, diagOp_apply]
  by_cases h : k ∈ ann 3 q
  · have h₀ : 0 < q := zero_lt_one.trans_le hq
    refine congrArg (· * _) (congrArg _ (min_eq_left ?_).symm)
    unfold weight
    split
    · exact (div_le_div_of_nonneg_right h.2 hp.le).trans (le_add_of_nonneg_left zero_le_one)
    · exact le_add_of_nonneg_right (by positivity)
  · rw [supported_lpBand hq x k h, mul_zero, mul_zero]

theorem bound {n p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Bd 1 1 (clip n p q) (1 + 3*q/p) := by
  have b : Bd 1 1 (saucer n) 1 := lpLow_bd ..
  rw [← one_mul (1 + _)]
  refine b.comp (bd_diagOp (by positivity) (fun k => ?_))
  rw [Wt.one_apply, one_mul, mul_one, Complex.norm_real]
  have w : 0 ≤ weight p k := by
    unfold weight
    split
    · exact div_nonneg (brk_nonneg _) hp.le
    · exact zero_le_one
  rw [Real.norm_of_nonneg (le_min w (by positivity))]
  exact min_le_right ..

theorem band_analyze {q : ℝ} (hq : 0 < q) (f : V 3 → RawIx → ℂ) :
    lpBand q (vanalyze f) = vanalyze (tLP q f) := by
  funext k
  exact congrFun ((sends_tLP hq f).project (ContinuousLinearMap.proj k.2)).symm k.1

variable [Freq] {p q a : Hy ℝ}

theorem ob {b : Budget} (hp : Scale p) (hq : Scale q)
    (low : q ≲[b] p) : OBd b 1 1 (clip N p q) 1 :=
  (RBd.of_ball ((hp.pos.and hq.pos).mono fun h => bound h.1 h.2)).trans
    (by ugrow [hp.pos, hq.pos, low])

variable [PacketAPI]

theorem dust {f : Hy (V 3 → RawIx → ℂ)} (hf : Low p f) (hp : Scale p) (hq : Scale q)
    (hq₁ : Ev (1 ≤ q)) (far : p ≺ₛ q) :
    Dust (lpBand q (lift N p (vanalyze f))) := by
  have d := ((hf.reg.tLP q).fuzz_dist .zero).mp
    (hf.bundle.tLP_fuzz hp hq (fun e => far e.1))
  simp only [map_zero, sub_zero] at d
  refine (dust_map d (ob hp hq (by fgrow [hp.tame, hq.tame]))).congr ?_
  filter_upwards [hp.pos, hq₁] with _ hp hq
  rw [band hp hq, band_analyze (zero_lt_one.trans_le hq)]

end Lift

variable [Freq] in
theorem dy_scale {p : Hy ℝ} (h : Dyad p) : Scale p :=
  ⟨h.pos, by ugrow [h.one_le], by ugrow [h.upper, h.pos, Freq.large]⟩

theorem Lift.spot [Freq] [PacketAPI] {I : Hy Type} {t : Tariff subpow I}
    {f : Family (I → V 3 → RawIx → ℂ)} {a p : Hy ℝ}
    (hp : Scale p) (ha : Tame a) (hf : ∀ i : Family I, Low p (f i))
    (hc : t.FieldCost f a) :
    Spot t p (fun i => lift N p (vanalyze (f i))) a := by
  have banded (q : Hy ℝ) (hq : Scale q) (hq₁ : Ev (1 ≤ q)) :
      t.Cost (fun i => lpBand q (lift N p (vanalyze (f i)))) a := by
    by_cases e : q ≲ₛ p
    · have b : OBd subpow 1 1 (lpBand (n := 3) (I := RawIx) q) 1 :=
        .of_ball (.of_forall (lpBand_bd ..))
      exact ((hc.cost.map₁ b).map₁ (ob hp hq e)).congr
        ((hp.pos.and hq₁).mono fun h => funext fun _ => (band h.1 h.2 _).symm)
    · exact .free ha fun i => dust (hf i) hp hq hq₁ e
  refine ⟨?_, fun i _ hq => dust (hf i) hp (dy_scale hq) hq.one_le⟩
  refine (Tariff.Cost.hsum₁ hc.nz blocks_card
    (f := fun j i => lpBand (2^j) (lift N p (vanalyze (f i)))) (fun j hj =>
    banded _ (block_scale hj) (.of_forall (one_le_pow₀ one_le_two)))).congr ?_
  filter_upwards [Freq.huge 3 (.const _)] with _ h
  funext i
  rw [Finset.sum_apply]
  exact saucer_blocks h.le _

/-! ## Making the spatial field -/

open _root_.Filter Topology
open scoped _root_.ContDiff

local notation "Codes" => (RawIx → ℂ)
local notation "Mat4" => (Mat 4 4)

namespace Glass

def write : Bool → Mat4 →L[ℝ] Codes
  | true => rawSlots.toContinuousLinearMap ∘L .inl ..
  | false => rawSlots.toContinuousLinearMap ∘L .inr ..

def re : Ten ℂ →L[ℝ] Ten ℝ :=
  (Complex.reLm.compLeft _).toContinuousLinearMap

def element (b : Bool) (z : ℝ × Mat4) : Ten ℂ →L[ℝ] Codes :=
  write b ∘L (z.1 • frame z.2) ∘L mat ∘L re

theorem cd_element (b : Bool) : ContDiff ℝ ∞ (element b) :=
  contDiff_clm_apply_iff.mpr fun v =>
    (write b).contDiff.comp
      (contDiff_fst.smul ((contDiff_const (c := mat (re v))).pull contDiff_snd))

theorem per_sp {E : Type*} {f : V 3 → E} (h : TPer f) :
    TPer (f ∘ sp) := fun y k => h (sp y) (k ∘ Fin.succ)

theorem cd_wrap : ContDiff ℝ ∞ (Cyl.wrapFun seat) := by
  refine Cyl.Short.contDiff_wrap ?_ cd_seat
  intro x hx
  have h : rad x < 0.02 := lt_of_not_ge (fun h => hx (seat_zero h))
  exact ((norm_le_rad x).trans h.le).trans (by norm_num)

def reader (P : Plan) (ℓ : ℝ) (i : Side) (b : Bool) (y : V 4) : Ten ℂ →L[ℝ] Codes :=
  element b (Cyl.wrapFun seat (sp y), pane P ℓ i (retract (sp y)))

theorem reader_stamp [Freq] [PacketAPI] [Later] {P : Hy Plan} {ℓ : Hy ℝ}
    (h : Room P ℓ) (i : Side) (b : Bool) : Stamp False 1 (reader P ℓ i b) 1 := by
  have per := per_sp (Cyl.tPer_wrapFun seat)
  have pr := per_sp per_retract
  refine Nice.stamp (Nice.mono_budget ?_ sharp_le) .one .one (.of_forall ?_)
  · intro y
    have hs := per_jet per (cd_wrap.comp (spCLM _).contDiff) (b := sharp) y
    have hr := per_jet pr (cd_retract.comp (spCLM _).contDiff) (b := sharp) y
    have hz := hs.prodMk (hr.comp_left (h.pane_jet i hr.val))
    exact NiceAt.one_iff.mpr (hz.comp_left
      (vary_jet (.const _) (.of_forall (cd_element b)) hz.val))
  · intro _ y k
    unfold reader
    rw [show Cyl.wrapFun seat (sp (y + grid k)) = _ from per y k,
      show retract (sp (y + grid k)) = _ from pr y k]
    rfl

section

variable (P : Plan) (ℓ : ℝ) (i : Side)

/-- Frame and cutoff. Note `reader` applied to `injectVec` is
definitionally this operation followed by `write`. -/
def view (y : V 4) : Ten ℝ →L[ℝ] Mat4 :=
  ((Cyl.wrapFun seat (sp y)) • frame (pane P ℓ i (retract (sp y)))) ∘L mat

def tick : ℝ := i.sign / P.W

/-- The testing field. Here `p` multiplies the position part. -/
def field (p : ℝ) : Tensor →ₗ[ℝ] (V 4 → Codes) where
  toFun f y :=
    p • write true (view P ℓ i y (f y)) +
      tick P i • write false (view P ℓ i y (qdiff f y))
  map_add' _ _ := by
    funext y
    simp only [map_add, Pi.add_apply, smul_add]
    exact add_add_add_comm ..
  map_smul' a _ := by
    funext y
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_add]
    rw [smul_comm p a, smul_comm (tick P i) a]

theorem field_slots (p : ℝ) (f : Tensor) (y : V 4) :
    field P ℓ i p f y =
      rawSlots (p • view P ℓ i y (f y), tick P i • view P ℓ i y (qdiff f y)) := by
  let a := view P ℓ i y (f y)
  let b := view P ℓ i y (qdiff f y)
  show p • rawSlots (a, 0) + tick P i • rawSlots (0, b) = _
  rw [← map_smul, ← map_smul, ← map_add]
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
  rfl

def field0 (p : ℝ) : Tensor →ₗ[ℝ] (V 3 → Codes) where
  toFun f x := field P ℓ i p f (tx 0 x)
  map_add' _ _ := funext fun _ => congrFun (map_add _ _ _) _
  map_smul' _ _ := funext fun _ => congrFun (map_smul _ _ _) _

theorem resize (p : ℝ) (f : Tensor) (u : RawIx) :
    (fun x => field0 P ℓ i p f x u) =
      (if order u = 1 then p else 1) • (fun x => field0 P ℓ i 1 f x u) := by
  funext x
  change field P ℓ i p f _ u = (_ : ℝ) • field P ℓ i 1 f _ u
  rw [field_slots, field_slots, one_smul]
  rcases u with (⟨_ | _, j, k⟩ | u)
  · simp [order, rawSlots_left]
  · simp [order, rawSlots_left, Complex.real_smul]
  · simp [rawSlots_right]

theorem lift_resize (n p : ℝ) (hp : p ≠ 0) (f : Tensor) :
    Lift.lift n p (vanalyze (field0 P ℓ i p f)) =
      saucer n (liftRaw (vanalyze (field0 P ℓ i 1 f))) := by
  rw [Lift.lift, LinearMap.comp_apply]
  refine congrArg _ (funext fun k => ?_)
  rw [diagOp_apply, liftRaw_apply]
  change _ * analyze (fun x => field0 P ℓ i p f x k.2) k.1 =
    _ * analyze (fun x => field0 P ℓ i 1 f x k.2) k.1
  rw [resize, LinearMap.map_smul_of_tower, Pi.smul_apply, Lift.weight]
  split
  next e => rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    div_mul_cancel₀ _ hp, e, sob_one]
  next e =>
    have : order k.2 = 0 := by revert e; unfold order; split <;> simp
    rw [one_smul, this, sob_apply, Real.rpow_zero]

end

theorem hpds_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : V 4 → E} {y : V 4}
    (h : ContDiffAt ℝ 1 f y) : hpds 1 [0] f y = pd 0 f y := by
  rw [hpds_eq _ _ (by simpa using h), one_pow, one_smul]
  rfl

theorem field_bill [Freq] [Later] [PacketAPI] [SliceFeeAPI]
    {P : Hy Plan} {ℓ : Hy ℝ} {I : Hy Type} [Testable I] {t : Tariff subpow I}
    {f : Family (I → Tensor)} {p a : Hy ℝ} {α : Prop}
    (h : Room P ℓ) (i : Side) (ht : t.IsReal)
    (b : t.Bill α p (fun k => injectField ℂ (f k)) a) :
    t.Bill α p (fun k => field P ℓ i p (f k)) (p*a) := by
  have c : tick P i ≲ₛ 1 := by
    have w := h.wSharp.2.mono sharp_le
    unfold tick
    ugrow [w]
  have pos := (b.rclm₁ ht (reader_stamp h i true)).rsmul .rfl b.scale.tame
  have vel := ((b.pd 0).rclm₁ ht (reader_stamp h i false)).rsmul₁ c
  refine (pos.add vel).congr (Pay.family_ext fun k => ?_)
  filter_upwards [(b.bundle k).low.reg.cd 1] with _ hc
  rw [Nat.cast_one] at hc
  funext y
  have e : pd 0 (injectField ℂ (f k)) y = injectVec ℂ (qdiff (f k) y) :=
    (hpds_zero hc.contDiffAt).symm.trans (hpds_map 1 [0] (f k) y (injectVec ℂ))
  simp only [Pi.add_apply, Pi.smul_apply, e]
  rfl

end Glass

/-- Read the t = 0 slice of a film, including the velocity.
Fourier lift and cap both included. -/
def tip (P : Plan) (ℓ : ℝ) (i : Side) (n : ℝ) : Tensor →ₗ[ℝ] Report :=
  ((saucer n ∘ₗ liftRaw ∘ₗ vanalyze).restrictScalars ℝ) ∘ₗ Glass.field0 P ℓ i 1

section

variable [Freq] [Later] [PacketAPI] [SliceFeeAPI]
  {P : Hy Plan} {ℓ : Hy ℝ} {p a : Hy ℝ} {α : Prop}
  (h : Room P ℓ) (i : Side)

include h

theorem spot_tip {I : Hy Type} [Testable I] {t : Tariff subpow I}
    {f : Family (I → Tensor)} (ht : t.IsReal)
    (b : t.Bill α p (fun k => injectField ℂ (f k)) a) :
    Spot t p (fun k => tip P ℓ i N (f k)) (p*a) := by
  have r := Glass.field_bill h i ht b
  exact (Lift.spot b.scale r.tame (fun j => (r.bundle j).low.slice 0)
    (r.cost 0)).congr (b.scale.pos.mono fun hp => funext fun _ =>
      Glass.lift_resize P ℓ i _ _ hp.ne' _)

theorem stamp_tip {f : Hy Tensor} (hf : Stamp α p f a) :
    OBall subpow 1 (tip P ℓ i N f) (p*a) ∧ Tail p (tip P ℓ i N f) := by
  have s := spot_tip h i (f := fun _ : Unit => f) Tariff.isReal_basic
    (.of_slip hf.scale hf.tame fun _ =>
      (hf.map (injectVec ℂ).toContinuousLinearMap).slip)
  exact ⟨(Tariff.cost_basic.mp s.cost).2 (), s.tail ()⟩

theorem low_tip {f : Hy Tensor} (hp : Scale p) (hf : Low p f) :
    Tail p (tip P ℓ i N f) := by
  obtain ⟨_, s⟩ := hf.bundle.exists_stamp hp
  exact (stamp_tip h i s).2

theorem tCost_tip [MaskTheory] {T I : Hy Type} [Testable (T × I)]
    {m : Family (Mask I)} {x : Bool} {f : Family (T → I → Tensor)}
    (b : TCost m x α p f (a/p)) :
    Spot (masked subpow m x) p (fun k : T × I => tip P ℓ i N (f k.1 k.2)) a :=
  (spot_tip h i masked.isReal b).trans (by ugrow [b.scale.pos])

end

/-! ## Identifying the trace -/

namespace Glass

open Cyl

variable {P : Plan} {ℓ : ℝ} {i : Side} {j : ℕ} {f : Tensor}

theorem qline {f : Tensor} {t : ℝ} {x : V 3}
    (h : ContDiffAt ℝ 1 f (tx t x)) :
    HasDerivAt (fun s => f (tx s x)) (qdiff f (tx t x)) t := by
  rw [qdiff_eq, hpds_zero h]
  exact hasDerivAt_tx_left (h.differentiableAt one_ne_zero)

theorem through (hw : P.W ≠ 0) {x : V 3} (hx : rad (wrap x) ≤ 0.02)
    (hf : ContDiffAt ℝ 1 f (site P ℓ i (wrap x)))
    (hp : TPer ((lens P ℓ i j).pull f))
    (hg : ContDiffAt ℝ 1 ((lens P ℓ i j).pull f) (tx 0 x)) :
    (lens P ℓ i j).pull f (tx 0 x) = f (site P ℓ i (wrap x)) ∧
    qdiff ((lens P ℓ i j).pull f) (tx 0 x) = P.W • qdiff f (site P ℓ i (wrap x)) := by
  rw [site_eq] at hf ⊢
  let a := ℓ + rise P i (wrap x)
  let path (t : ℝ) := P.W * t + a
  have e : (fun t => (lens P ℓ i j).pull f (tx t x)) =ᶠ[𝓝 0]
      fun t => f (tx (path t) (P.W • wrap x)) := by
    have c : ContinuousAt (fun t => tx t (wrap x)) 0 :=
      continuousAt_id.tx continuousAt_const
    have hs : ‖tx 0 (wrap x)‖ < 1/2 := by
      rw [norm_tx, norm_zero]
      exact max_lt (by norm_num) (((norm_le_rad _).trans hx).trans_lt (by norm_num))
    filter_upwards [c.eventually (window_seat (P := P) (j := j) hx),
      c.norm.eventually (gt_mem_nhds hs)] with t he hs
    have ee : (lens P ℓ i j).cut (tx t (wrap x)) = 1 := he
    refine (tPer_wrap (slicePer hp t) x).symm.trans ?_
    rw [Film.pull_apply, wrap_eq hs, ee, one_smul, lens_phys i j hw _ (hx.trans (by norm_num))]
  have ez : path 0 = a := by simp only [path, mul_zero, zero_add]
  refine ⟨e.self_of_nhds.trans (by beta_reduce; rw [ez]), (qline hg).unique ?_⟩
  have d : HasDerivAt path P.W 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul P.W).add_const a
  exact ((qline hf).scomp_of_eq 0 d ez.symm).congr_of_eventuallyEq e

theorem field0_pull (hw : P.W ≠ 0)
    (hf : ∀ x, ContDiffAt ℝ 1 f (site P ℓ i x))
    (hp : TPer ((lens P ℓ i j).pull f))
    (hg : ContDiff ℝ 1 ((lens P ℓ i j).pull f)) :
    field0 P ℓ i 1 ((lens P ℓ i j).pull f) = traceSlots P ℓ i f := by
  funext x
  change field P ℓ i 1 _ _ = _
  rw [field_slots, one_smul, traceSlots_apply, traceDt_eq, traceBase_eq, traceBase_eq]
  simp only [view, sp_tx, ContinuousLinearMap.comp_apply, smul_apply,
    wrapFun, Pi.smul_apply]
  rcases le_total 0.02 (rad (wrap x)) with hx|hx
  · simp only [seat_zero hx, zero_smul, smul_zero]
  obtain ⟨v, d⟩ := through hw hx (hf _) hp hg.contDiffAt
  rw [← tPer_wrap per_retract x, retract_id (hx.trans (by norm_num)), v, d, map_smul, map_smul,
    smul_comm (seat _) P.W, smul_smul, tick, div_mul_cancel₀ _ hw]

end Glass

/-- Physical dish trace with cap. -/
def dish (P : Plan) (ℓ : ℝ) (i : Side) (n : ℝ) : Tensor →ₗ[ℝ] Report :=
  ((saucer n).restrictScalars ℝ) ∘ₗ traceRaw P ℓ i

section

variable [Freq] {P : Hy Plan} {ℓ : Hy ℝ}

theorem tip_pull [Later] (h : Room P ℓ) (i : Side) (j : ℕ)
    {f : Hy Tensor} (hf : CReg f) :
    Ev (tip P ℓ i N ((lens P ℓ i j).pull f) = dish P ℓ i N f) := by
  have r := (lens_good h i j).pull_reg hf
  filter_upwards [h.big, h.wpos, h.offset, hf.cd (.of_forall one_ne_zero) 1, r.per, r.cd 1]
    with _ hb hw ho hf hp hg
  rw [Nat.cast_one] at hf hg
  have d (x : V 3) : ContDiffAt ℝ 1 f (site P ℓ i x) :=
    hf.contDiffAt (norm_pos_iff.mp ((site_floor hb ho.le i x).trans_lt' (by norm_num)))
  show saucer N (liftRaw (vanalyze (Glass.field0 _ _ _ _ _))) = _
  rw [Glass.field0_pull hw.ne' d hp hg]
  rfl

theorem SettingOK.dish_wave [Later] [LocalAPI] [BridgeAPI] [PacketAPI] [SliceFeeAPI]
    [MaskTheory] {d : Hy Core} {T I : Hy Type} [∀ [UIdx], Nonempty T] [∀ [UIdx], Nonempty I]
    {m : Family (Mask I)} {x : Bool} {p b : Hy ℝ} {f : Family (T → I → Tensor)}
    (h : SettingOK P ℓ d) (i : Side) (hp : High p) (u : WaveBill d m x p f b) :
    Spot (masked subpow m x) p (fun k : T × I => dish P ℓ i N (f k.1 k.2)) b :=
  (tCost_tip h.room i (h.pull_wave i hp u)).congr (Pay.family_ext fun k =>
    tip_pull h.room i 2 (u.value.bundle k.1 k.2).low.reg)

end

/-! ## Splitting off the small ball -/

/-- Low-frequency separator just *above* the second-division floor. -/
def tab (n : ℝ) : ℝ := n ^ (0.47 : ℝ)

def small (n : ℝ) : Op Λₛ Λₛ := projOp (fball (tab n))
def clean (n : ℝ) : Op Λₛ Λₛ := projOp (fball (tab n))ᶜ

theorem split_clean (n : ℝ) (x : Report) :
    x - clean n x = small n x := by
  classical
  funext k
  by_cases h : k ∈ fball (tab n) <;> simp [small, clean, projOp_apply, h]

theorem band_clean (n : ℝ) (x : Report) (q : ℝ) :
    lpBand q (clean n x) = clean n (lpBand q x) :=
  band_diag ..

structure Fresh (n : ℝ) (x : Report) : Prop where
  real : vflipConj x = x
  supp : Supported (fball (n^2 / 2)) x

namespace Fresh

variable {n : ℝ} {x y : Report}

theorem zero : Fresh n 0 :=
  ⟨map_zero _, fun _ _ => rfl⟩

theorem add (h : Fresh n x) (g : Fresh n y) : Fresh n (x + y) :=
  ⟨by rw [map_add, h.real, g.real], h.supp.add g.supp⟩

theorem clean (h : Fresh n x) : Fresh n (clean n x) := by
  classical
  refine ⟨?_, h.supp.diag _⟩
  rw [Tilt.clean, projOp, vflipConj_diagOp, h.real]
  congr 2
  funext k
  simp [vflipConj_apply, Set.indicator, mem_fball, brk_neg]

theorem buf (h : Fresh n x) (m : ℝ) : Fresh n (buf m n x) := by
  refine ⟨?_, h.supp.diag _⟩
  rw [buf_def]
  split
  · simp only [LinearMap.sub_apply, map_sub, vflipConj_lpLow, h.real]
  · rw [vflipConj_lpLow, h.real]

theorem dish (h : 1 ≤ n^2 / 8) (P : Plan) (ℓ : ℝ) (i : Side) (f : Tensor) :
    Fresh n (dish P ℓ i n f) := by
  have s : star (traceSlots P ℓ i f) = traceSlots P ℓ i f := by
    funext x u
    rw [Pi.star_apply, Pi.star_apply, traceSlots_apply]
    rcases u with (⟨b, j, k⟩|_)
    · rw [rawSlots_left, Complex.star_def, Complex.conj_ofReal]
    · rw [rawSlots_right, star_zero]
  show Fresh n (lpLow _ (liftRaw (vanalyze _)))
  refine ⟨?_, saucer_supp h _⟩
  rw [vflipConj_lpLow, liftRaw, vflipConj_diagOp, vflipConj_vanalyze, s]
  congr 3
  funext k
  simp [vflipConj_apply, sob_apply, brk_neg]

end Fresh

section

variable [Freq]

theorem tab_high : High (tab N) :=
  freq_high (by norm_num) (by norm_num)

theorem clean_ob : OBd subpow 1 1 (clean N) 1 :=
  .of_ball (.of_forall (bd_projOp ..))

theorem Tail.clean {x : Hy Report} {p : Hy ℝ} (h : Tail p x) :
    Tail p (clean N x) :=
  h.diag clean_ob

theorem clean_low {q : Hy ℝ} (hq : Dyad q) (below : q ≺ₛ tab N) :
    Ev (∀ x, lpBand q (clean N x) = 0) := by
  have e : Ev (3*q ≤ tab N) := by ugrow [tab_high.pos, below]
  classical
  filter_upwards [hq.one_le, e] with _ hq he x
  rw [band_clean]
  funext k
  rw [clean, projOp_apply]
  split
  next h => exact supported_lpBand hq x k fun hk => h (hk.2.trans he)
  · rfl

end

/-! ## Buffer operations and crop -/

structure Placement (c : Chart) (n : ℝ) : Prop where
  size : 1 ≤ n
  buffer : 1 ≤ c.buffer
  cap : 1 ≤ n ^ 2 / 8
  above : tab n < n / (4*c.buffer)
  below : 4*c.buffer*n ≤ n ^ 2 / 8

namespace Placement

variable {n : ℝ} {c : Chart}
  (h : Placement c n) (P : Plan) (ℓ : ℝ) (i : Side)

include h

theorem supp (f : Tensor) :
    Supported (ann (4*c.buffer) n) (crop P ℓ i c n f) :=
  supported_buf h.buffer h.size _

theorem buf_dish (f : Tensor) :
    buf c.buffer n (dish P ℓ i n f) = crop P ℓ i c n f := by
  calc
    _ = lpLow (n ^ 2 / 8) (crop P ℓ i c n f) := funext fun _ => mul_left_comm ..
    _ = _ := lpLow_eq (zero_lt_one.trans_le h.cap)
      ((h.supp P ℓ i f).mono fun _ hk => hk.2.trans h.below)

theorem fresh (f : Tensor) :
    Fresh n (crop P ℓ i c n f) := by
  rw [← h.buf_dish]
  exact (Fresh.dish h.cap ..).buf _

theorem small_crop (f : Tensor) :
    small n (crop P ℓ i c n f) = 0 := by
  classical
  funext k
  rw [small, projOp_apply]
  split
  next hk =>
    exact h.supp P ℓ i f k fun ha => h.above.not_ge (ha.1.trans hk)
  · rfl

theorem clean_crop (f : Tensor) :
    clean n (crop P ℓ i c n f) = crop P ℓ i c n f :=
  (sub_eq_zero.mp ((split_clean _ _).trans (h.small_crop P ℓ i f))).symm

end Placement

section

variable [Freq] [Later] {c : Hy Chart}

theorem placement (g : Chart.Valid c) : Ev (Placement c N) := by
  have hb := g.buffer_sub
  have big := g.buffer_huge.one_lt
  have ea : Ev (tab N < N / (4*c.buffer)) := by
    unfold tab
    ugrow [freq_hints, hb, big]
  have ec : Ev (1 ≤ N ^ 2 / 8) := by ugrow [freq_hints]
  have eb : Ev (4*c.buffer*N ≤ N ^ 2 / 8) := by ugrow [freq_hints, hb, big]
  filter_upwards [Freq.huge.one_lt, big, ec, ea, eb] with _ h b
  exact Placement.mk h.le b.le

variable {P : Hy Plan} {ℓ : Hy ℝ} {i : Side}

theorem crop_miss (g : Chart.Valid c) {q : Hy ℝ} (hq : Dyad q) (miss : ¬ q ≐ₛ N) :
    Ev (∀ f, lpBand q (crop P ℓ i c N f) = 0) := by
  have either : Ev (3*q < N / (4*c.buffer) ∨ 4*c.buffer*N < q/3) := by
    have hb := g.buffer_sub
    have hb₁ := g.buffer_huge.one_lt
    by_cases h : q ≲ₛ N
    · have far : q ≺ₛ N := fun e => miss ⟨h, e⟩
      have e : Ev (3*q < N / (4*c.buffer)) := by ugrow [hb, hb₁, far, freq_hints]
      exact e.mono Or.inl
    · have e : Ev (4*c.buffer*N < q/3) := by ugrow [hb, h, hq.pos]
      exact e.mono Or.inr
  filter_upwards [either, placement g, hq.one_le] with _ e p hq f
  funext k
  by_cases hk : k ∈ ann (4*c.buffer) N
  · refine supported_lpBand hq _ k fun hk' => ?_
    exact e.elim (fun h => h.not_ge (hk.1.trans hk'.2)) (fun h => h.not_ge (hk'.1.trans hk.2))
  · exact (p.supp P ℓ i f).lpBand q k hk

theorem SettingOK.crop_wave [LocalAPI] [BridgeAPI] [PacketAPI] [SliceFeeAPI]
    [MaskTheory] {d : Hy Core} {T I : Hy Type} [∀ [UIdx], Nonempty T] [∀ [UIdx], Nonempty I]
    {m : Family (Mask I)} {x : Bool} {b : Hy ℝ} {f : Family (T → I → Tensor)}
    (h : SettingOK P ℓ d) (i : Side) (g : Chart.Valid c) (u : WaveBill d m x N f b) :
    Spot (masked subpow m x) N (fun k : T × I => crop P ℓ i c N (f k.1 k.2)) b := by
  have op : OBd subpow 1 1 (buf (I := RawIx) c.buffer N) 1 := by
    refine .of_ball (.of_forall (bd_diagOp zero_le_one fun k => ?_))
    rw [Wt.one_apply, one_mul, mul_one, Complex.norm_real]
    exact abs_bufSym_le_one ..
  exact ((h.dish_wave i Freq.high u).diag op).congr ((placement g).mono fun pl =>
    funext fun _ => pl.buf_dish ..)

end

/-! ## Small-ball price to high-probability estimate

Here a direct dimensional cost for closing the white price suffices:
on the small ball it adds 3/2 powers of frequency. Together with 0.505
for Sobolev this is an N cost of 0.94235, strictly inside 0.96.
-/

def cells (r : ℝ) : Finset Λₛ :=
  ((freqBall 3 r) ×ˢ Finset.univ).filter fun k => brk (freq k.1) ≤ r

theorem cells_set (r : ℝ) : (cells r : Set Λₛ) = fball r := by
  ext k
  simp only [cells, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    mem_freqBall, and_true, mem_fball, and_iff_right_iff_imp]
  exact fun h => (norm_le_brk _).trans h

theorem cells_bound {r : ℝ} (h : 1 ≤ r) :
    (cells r).card ≤ (2*r)^3 * (Fintype.card RawIx : ℝ) := by
  refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le ..)) ?_
  rw [Finset.card_product, Finset.card_univ, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (card_freqBall_le' h) (Nat.cast_nonneg _)

variable [Freq]

theorem cells_card {r : Hy ℝ} (h : Ev (1 ≤ r)) :
    (cells r).card ≲ₛ r ^ 3 := by
  have nn : Ev (0 ≤ ((cells r).card : ℝ)) := .of_forall (Nat.cast_nonneg _)
  ugrow [nn, h, h.mono cells_bound]

theorem noise_poly : Fintype.card NoiseSlot ≲[poly] 1 := by
  have nn : Ev (0 ≤ (Fintype.card NoiseSlot : ℝ)) := .of_forall (Nat.cast_nonneg _)
  fgrow [nn, noise_card, Freq.tame]

theorem label_poly (g : Grade) : Fintype.card (g.lbl NoiseSlot) ≲[poly] 1 := by
  simp only [Fintype.card_congr g.slots, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  simpa only [one_pow] using noise_poly.pow g.deg

theorem open_band [MaskTheory]
    {T I : Hy Type} [∀ [UIdx], Fintype I] [Testable (T × I)]
    {m : Family (Mask I)} {x : Bool} {a q : Hy ℝ} {f : Family (T × I → Report)}
    (hi : Fintype.card I ≲[poly] 1) (hq : Dyad q)
    (h : (masked subpow m x).Cost (fun j => lpBand q (f j)) a) :
    Open subpow (m.prod (mask x)) (fun t k => lpBand q (f (t, k.1)) k.2) a := by
  have b : Ev (1 ≤ 3*q) :=
    hq.one_le.mono (one_le_mul_of_one_le_of_one_le (by norm_num))
  refine h.open_finite hi (cells (3*q))
    (by fgrow [(cells_card b).mono subpow_le_poly, (dy_scale hq).tame]) ?_
  filter_upwards [hq.one_le] with _ hq j
  exact (supported_lpBand hq (f j)).mono ((cells_set _).symm ▸ ann_subset_fball _ _)

abbrev Spare (x : Hy Report) :=
  RBall subpow.Little (vsob 0.505) x N⁻¹

omit [Freq] in
theorem small_bd {n : ℝ} (h : 0 ≤ tab n) :
    Bd 1 (vsob 0.505) (small n) ((tab n) ^ (0.505 : ℝ)) := by
  classical
  refine bd_diagOp (by positivity) fun k => ?_
  rw [vsob_apply, sob_apply, Wt.one_apply, mul_one]
  by_cases hk : k ∈ fball (tab n)
  · rw [Set.indicator_of_mem hk, norm_one, mul_one]
    exact Real.rpow_le_rpow (brk_nonneg _) hk (by norm_num)
  · rw [Set.indicator_of_notMem hk, norm_zero, mul_zero]
    positivity

theorem small_spare {x : Hy Report} (h : OBall subpow 1 x (Npow (-1.25))) :
    Spare (small N x) := by
  have m : OBd subpow 1 (vsob 0.505) (small N) ((tab N) ^ (0.505 : ℝ)) :=
    .of_ball (tab_high.pos.mono fun e => small_bd e.le)
  refine (m.ap h).trans_rel ?_
  dgrow [freq_hints] unfolding [Npow, tab]

theorem white_small [MaskTheory] [WickTheory]
    {T : Hy Type} [Testable T] (g : Grade) {f : Family (T × g.lbl NoiseSlot → Report)}
    (h : (masked subpow (mask false) true).Cost f (Npow (-1.96))) :
    ∀ᶠ (dice : Family Dice) in odds, ∀ t : Family T,
      Spare (small N (g.wick dice (fun k => f (t, k)))) := by
  have b : Ev (1 ≤ tab N) := by dgrow [freq_hints] unfolding [tab]
  have move := (h.open_out (label_poly g)).move_proj (y := false) (cells (tab N))
  simp only [cells_set] at move
  have opening : Open subpow (mask false)
      (fun t (k : g.lbl NoiseSlot × Λₛ) => small N (f (t, k.1)) k.2)
      (Npow (-1.25)) := by
    refine move.trans ?_
    dgrow [freq_hints, cells_card b] unfolding [Npow, tab]
  filter_upwards [opening.wickEval_vec (D := 1) g.slots] with dice hdice t
  have hp := hdice t
  simp only [max_self, Real.sqrt_one, one_pow, mul_one] at hp
  refine (small_spare hp).congr (.of_forall ?_)
  intro
  rw [show g.wick dice (fun i => fun x => small N (f (t, i)) x) =
      small N (g.wick dice (fun i => f (t, i))) from
        (map_wickEval ((small N).restrictScalars ℝ) g.slots dice (fun i => f (t, i))).symm]
  rw [small, projOp_projOp, Set.inter_self]

end Tip

section Output

/-!
# Tilted statistical data (Ri3)
-/

open _root_.Filter Stat.Rf

local notation "N" => Freq.N

/-! ## The actual seed

First describe the disk records, with each noise port still open,
just before stripping low spatial frequencies. We bundle the
single-Wick-label insertion with V (only the H3 part supplies
the insertion record in Rf).
-/

section

variable (P : Plan) (ℓ : ℝ) (i : Side) (c : Chart) (n : ℝ)
  {K : Type} (p : Pieces K)

def totalV1 := ∑ j ∈ active n, p.V1 j
def totalV3 := ∑ j ∈ active n, p.V3 j

def record : Blocks RawIx K
  | .a => crop P ℓ i c n ∘ p.A
  | .h1 => 0
  | .h3 => crop P ℓ i c n ∘ p.H3
  | .v1 => crop P ℓ i c n ∘ p.H1 + dish P ℓ i n ∘ totalV1 n p
  | .v3 => dish P ℓ i n ∘ totalV3 n p
  | .z => dish P ℓ i n ∘ totalZ n p
  | .w1 => dish P ℓ i n ∘ p.W1
  | .w3 => dish P ℓ i n ∘ p.W3
  | .w5 => dish P ℓ i n ∘ p.W5

def out : Blocks RawIx K :=
  fun g k => clean n (record P ℓ i c n p g k)

variable [Fintype K] (w : K → ℝ)

theorem read_total :
    p.X n w - (p.readA w + p.readH w) =
      wick2 w (totalZ n p) +
      (wick1 w (totalV1 n p) + wick3 w (totalV3 n p)) +
      p.readW w := by
  simp only [Pieces.X, Pieces.readZ, Pieces.readV, Finset.sum_add_distrib,
    totalZ, totalV1, totalV3, map_sum]
  abel

theorem record_value :
    dish P ℓ i n (p.X n w - (p.readA w + p.readH w)) +
      crop P ℓ i c n (p.readA w + p.readH w) =
    value w (record P ℓ i c n p) := by
  rw [read_total, value_eq]
  simp only [record, Pieces.readA, Pieces.readH, Pieces.readW, map_add, map_zero,
    wick1, wick2, wick3, wick5, map_wickEval, zero_add]
  have shuffle (a z h k v s w : Report) :
      z + (v + s) + w + (a + (h + k)) = a + z + k + (h + v + s) + w := by abel
  exact shuffle ..

theorem read_error :
    lpLow (n^2 / 8) (traceRaw P ℓ i (p.X n w - (p.readA w + p.readH w))) +
      crop P ℓ i c n (p.readA w + p.readH w) -
      value w (out P ℓ i c n p) =
    ∑ g : Grade, small n (g.wick w (record P ℓ i c n p g)) := by
  change dish P ℓ i n _ + _ - _ = _
  rw [record_value, show value w (out P ℓ i c n p) =
    clean n (value w (record P ℓ i c n p)) from
      (map_value ((clean n).restrictScalars ℝ) ..).symm,
    split_clean, value_apply, map_sum]

end

theorem Placement.out_fresh {n : ℝ} {c : Chart} (pl : Placement c n)
    (P : Plan) (ℓ : ℝ) (i : Side) {K : Type} (p : Pieces K)
    (g : Grade) (k : g.lbl K) : Fresh n (out P ℓ i c n p g k) := by
  have d := Fresh.dish pl.cap P ℓ i
  have e := pl.fresh P ℓ i
  apply Fresh.clean
  cases g
  case a => exact e _
  case h1 => exact .zero
  case h3 => exact e _
  case v1 => exact (e _).add (d _)
  all_goals exact d _

variable [Freq]

/-! ## Ordinary grades (all but Z) -/

theorem pow_le_fee {a b : ℝ} (h : a ≤ -1.5 + b) :
    Npow a ≲ₛ baseFee N * Npow b := by
  show _ ≲ₛ Npow (-1.5) * Npow b
  ugrow [Npow.le h, Npow.add (-1.5) b]

theorem fee_le_pow {a b : ℝ} (h : -1.5 + a ≤ b) :
    baseFee N * Npow a ≲ₛ Npow b := by
  show Npow (-1.5) * Npow a ≲ₛ _
  ugrow [Npow.le h, Npow.add (-1.5) a]

/-- Input orientation on every noise slot. -/
def white : (g : Grade) → g.lbl Bool
  | .a | .h1 | .v1 | .w1 => false
  | .z => (false, false)
  | .h3 | .v3 | .w3 => (false, false, false)
  | .w5 => (false, false, false, false, false)

omit [Freq] in
theorem white_need (g : Grade) : g.Need (white g) true := by
  cases g <;> simp [Grade.Need, white]

omit [Freq] in
theorem white_port (g : Grade) (K : Type) : g.port (K := K) (white g) = mask false := by
  cases g <;> rfl

theorem white_fee {g : Grade} (ha : g ≠ .a) (hz : g ≠ .z) :
    g.fee N N (white g) true ≲ₛ Npow (-1.96) := by
  cases g
  case a => contradiction
  case z => contradiction
  all_goals exact fee_le_pow (by norm_num)

variable {P : Hy Plan} {ℓ : Hy ℝ} {d : Hy Core} {T : Hy Type}

section

variable [Later] [LocalAPI] [BridgeAPI] [PacketAPI] [SliceFeeAPI]
  [MaskTheory] [∀ [UIdx], Nonempty T]

theorem SettingOK.dish_total {I : Hy Type} [∀ [UIdx], Nonempty I]
    (h : SettingOK P ℓ d) (i : Side) {m : Family (Mask I)} {x : Bool}
    (f : Family (T → ℕ → I → Tensor)) {a : ℝ}
    (u : ∀ j : Hy ℕ, Ev (j ∈ active N) →
      WaveBill d m x (width N j) (fun t => f t j) (Npow a)) :
    Spot (masked subpow m x) N
      (fun k : T × I => dish P ℓ i N ((∑ j ∈ active N, f k.1 j) k.2)) (Npow a) := by
  have s (j : Hy ℕ) (hj : Ev (j ∈ active N)) :
      Spot (masked subpow m x) N (fun k : T × I => dish P ℓ i N (f k.1 j k.2)) (Npow a) :=
    (h.dish_wave i (active_freq hj).1 (u j hj)).mono (active_freq hj).2.2
  refine (Spot.hsum (Npow.tame a).nz active_card
    (f := fun j (k : T × I) => dish P ℓ i N (f k.1 j k.2)) s).congr
      (.of_forall (funext fun k => ?_))
  simp only [Finset.sum_apply, map_sum]

end

variable {δ : ℝ} {base : Family (NoiseSlot → Tensor)}
  {u : Family (T → Parts)} {p : Family (T → Pieces NoiseSlot)} {c : Hy Chart}

theorem sharpen [Later] {a b : Hy ℝ} (h : a ≺ₛ b) : a ≲[sharp] b :=
  (show a ≺[sharp] b from fun e => h (e.mono sharp_le)).bound

theorem band_ob (q : Hy ℝ) :
    OBd subpow 1 1 (lpBand (n := 3) (I := RawIx) q) 1 :=
  .of_ball (.of_forall (lpBand_bd ..))

namespace Stock

variable [Later] [LocalAPI] [BridgeAPI] [PacketAPI] [SliceFeeAPI]
  [MaskTheory] [∀ [UIdx], Nonempty T]
  (h : Stock P ℓ d δ base u p) (i : Side) (hc : Chart.Valid c)

include h hc

/-- Combine the singleton insertion and V1 (also used for the
Hilbert-Schmidt bound). -/
theorem v1_spot {m x : Bool} {a b : ℝ} {s : Hy ℝ}
    (ha : WaveBill d (mask m) x N (fun t => (p t).H1) (Npow a))
    (hb : ∀ j : Hy ℕ, Ev (j ∈ active N) →
      WaveBill d (mask m) x (width N j) (fun t => (p t).V1 j) (Npow b))
    (ea : Npow a ≲ₛ s) (eb : Npow b ≲ₛ s) :
    Spot (masked subpow (mask m) x) N
      (fun k : T × NoiseSlot => record P ℓ i c N (p k.1) .v1 k.2) s :=
  ((h.ok.crop_wave i hc ha).trans ea).add
    ((h.ok.dish_total i (fun t => (p t).V1) hb).trans eb)

theorem ordinary {g : Grade} (hz : g ≠ .z)
    {m : g.lbl Bool} {x : Bool} (hm : g.Need m x) (q : Hy ℝ) :
    Spot (masked subpow (g.port m) x) N
      (fun k : T × g.lbl NoiseSlot => record P ℓ i c N (p k.1) g k.2)
      (g.fee N q m x) := by
  cases g
  case z => contradiction
  case a => exact (h.ok.crop_wave i hc (h.hor.A m x hm) :)
  case h1 =>
    refine ⟨.zero ((Npow.tame _).mul (Npow.tame _)).nz, ?_⟩
    intro k q _ _
    simp only [record, Pi.zero_apply, map_zero]
    exact RBall.zero
  case h3 =>
    by_cases e : m.1 = x
    · simp only [Grade.fee, ite_eq_left e]
      exact (h.ok.crop_wave i hc
        (h.hor.H3_mix m.1 _ _ _ (Or.resolve_left hm (not_not.mpr e)))).trans
          (pow_le_fee le_rfl)
    · simp only [Grade.fee, ite_eq_right e]
      exact (h.ok.crop_wave i hc (h.hor.H3 _ m.2.1 m.2.2 _ e)).trans
        (pow_le_fee le_rfl)
  case v1 =>
    exact h.v1_spot i hc (h.hor.H1 _ _ hm) (fun _ hj => h.hor.V1 hj _ _ hm)
      (pow_le_fee (by norm_num [gap])) (pow_le_fee (by norm_num [gap]))
  case v3 =>
    exact (h.ok.dish_total i (fun t => (p t).V3)
      (fun _ hj => h.hor.V3 hj _ _ _ _ hm)).trans (pow_le_fee (by norm_num [gap]))
  case w1 =>
    obtain ⟨rfl, rfl⟩ := hm
    exact (h.ok.dish_wave i Freq.high h.hor.W1).trans (pow_le_fee le_rfl)
  case w3 =>
    obtain ⟨rfl, rfl⟩ := hm
    exact (h.ok.dish_wave i Freq.high h.hor.W3).trans (pow_le_fee le_rfl)
  case w5 =>
    obtain ⟨rfl, rfl⟩ := hm
    exact (h.ok.dish_wave i Freq.high h.hor.W5).trans (pow_le_fee le_rfl)

/-! ## Two sharper conclusions -/

theorem hs (t : Family T) :
    OBall sharp 1 (Function.uncurry (out P ℓ i c N (p t) .v1)) N⁻¹ := by
  have v := h.v1_spot i hc h.hor.H1_hs (fun _ hj => h.hor.V1_hs hj)
    .rfl (Npow.le (by norm_num [gap, theta]))
  obtain ⟨s, hs, e⟩ := (v.cost.map₁ clean_ob).masked_hs noise_poly t
  exact ⟨s, hs, sharpen (by dgrow [e, freq_hints] unfolding [Npow])⟩

omit h hc [Later] [LocalAPI] [BridgeAPI] [PacketAPI] [SliceFeeAPI] [MaskTheory] in
theorem fee_slack (pos : 0 < δ) {q : Hy ℝ} (hq : Dyad q) (near : q ≐ₛ N) (j : ℕ) :
    Npow (-1.5 - δ) ≺ₛ baseFee N / wt N q ^ j := by
  have price : Npow (-1.5 - δ) ≺ₛ baseFee N :=
    Npow.lt (by linarith only [pos])
  have w : wt N q ≐ₛ 1 := by unfold wt; ugrow [Freq.huge.pos, hq.pos, near]
  have pow : wt N q ^ j ≐ₛ 1 :=
    ⟨by simpa only [one_pow] using w.1.pow j, by simpa only [one_pow] using w.2.pow j⟩
  ugrow [price, pow]

theorem shift_sharp :
    SharpProfile (fun t k => crop P ℓ i c N ((p t).A k - base k)) := by
  intro q hq x j
  by_cases near : q ≐ₛ N
  · have s := h.ok.crop_wave i hc (h.hor.shift (!x) x (by cases x <;> decide))
    obtain ⟨r, hr, e⟩ := open_band noise_poly hq (s.cost.map₁ (band_ob q))
    exact ⟨r, hr, sharpen (by ugrow [e, fee_slack h.pos hq near j])⟩
  · refine Open.zero.congr ?_
    filter_upwards [crop_miss (P := P) (ℓ := ℓ) (i := i) hc hq near] with _ e
    funext t k
    simp only [Pi.zero_apply, e]

theorem sharpA (s : SharpProfile (fun _ : T => crop P ℓ i c N ∘ base)) :
    SharpProfile (fun t => out P ℓ i c N (p t) .a) := by
  intro q hq x j
  refine ((h.shift_sharp i hc q hq x j).add (s q hq x j)).congr ?_
  filter_upwards [placement hc] with _ pl
  funext t k
  simp only [Pi.add_apply, map_sub, Function.comp_apply, Pi.sub_apply,
    sub_add_cancel, out, record, pl.clean_crop]

end Stock

/-! ## Z after redivision in the tilted chart

We keep the exact dish trace on Z before stripping low spatial frequencies.
To price it and complete the readout, we take advantage of the new spacetime
decomposition from section Stack.
-/

section

variable (P : Plan) (ℓ : ℝ) (i : Side) (n : ℝ)

def loZ {K : Type} (p : Pieces K) : K × K → Report :=
  fun k => tip P ℓ i n (lo P ℓ i n (totalZ n p k))

def hiZ {K : Type} (p : Pieces K) (j : ℕ) : K × K → Report :=
  fun k => tip P ℓ i n (hi P ℓ i j (totalZ n p k))

end

local notation "ZPair" => (NoiseSlot × NoiseSlot)

theorem loZ_read [Later] [PacketAPI] [BridgeAPI] [LPAPI] [SliceFeeAPI]
    {p : Family (Pieces NoiseSlot)} {dice : Family Dice}
    (h : Room P ℓ) (i : Side) (hr : ZRead p dice) :
    Spare (small N (wick2 dice (loZ P ℓ i N p))) := by
  have b := (stamp_tip h i (lo_stamp h i (zread_total hr))).1
  refine small_spare ((b.congr (.of_forall ?_)).trans ?_)
  · intro
    simp only [wick2, map_wickEval]
    rfl
  · dgrow [freq_hints] unfolding [Npow]

theorem zPrice_mono {q r : Hy ℝ} (hq : Scale q) (e : q ≲ₛ r)
    (a b : Bool) :
    zPrice a b r ≲ₛ zPrice a b q := by
  by_cases h : a = b
  · simp only [zPrice, ite_eq_left h]
    ugrow [hq.pos, e]
  · simp only [zPrice, ite_eq_right h]
    exact .rfl

theorem zPrice_fee (q : Hy ℝ) (m : Grade.z.lbl Bool) (x : Bool) :
    zPrice m.1 m.2 q ≲ₛ Grade.z.fee N q m x := by
  by_cases h : m.1 = m.2
  · simp only [zPrice, Grade.fee, ite_eq_left h]
    exact .rfl
  · simp only [zPrice, Grade.fee, ite_eq_right h, baseFee]
    ugrow [freq_hints]

namespace Stock

variable [Later]
  (h : Stock P ℓ d δ base u p) (i : Side)
include h

theorem split_z (c : Hy Chart) (t : Family T) :
    Ev (record P ℓ i c N (p t) .z =
      loZ P ℓ i N (p t) + ∑ j ∈ ridge N, hiZ P ℓ i N (p t) j) := by
  refine Pay.family_ext fun k => ?_
  filter_upwards [tip_pull h.ok.room i 7 (h.totalZ_low t k).reg] with _ e
  simp only [record, Function.comp_apply, Pi.add_apply, Finset.sum_apply]
  rw [← e, split_lens P ℓ i N, map_add, map_sum]
  rfl

variable [PacketAPI] [SliceFeeAPI] [BridgeAPI]

theorem z_tail (c : Hy Chart) (t : Family T) (k : Family ZPair) :
    Tail N (record P ℓ i c N (p t) .z k) := by
  have s := h.totalZ_low t k
  have e := tip_pull h.ok.room i 7 s.reg
  have z := ((lens_good h.ok.room i 7).pull_bundle Freq.scale s.bundle).low
  intro q hq far
  refine (low_tip h.ok.room i Freq.scale z q hq far).congr ?_
  exact e.mono fun e => congrArg (lpBand q) e

variable [∀ [UIdx], Nonempty T] [LocalAPI] [MaskTheory]
  {a b x : Bool}

/-- High spacetime dyads bring both prices and a disk frequency ceiling. -/
theorem hiZ_spot (hx : a ≠ x ∨ b ≠ x) {j : Hy ℕ} (hj : Ev (j ∈ ridge N)) :
    Spot (masked subpow (mask2 a b) x) (dyFreq j)
      (fun k : T × ZPair => hiZ P ℓ i N (p k.1) j k.2) (zPrice a b (dyFreq j)) :=
  (tCost_tip h.ok.room i (h.hi_cost i a b x hx hj) :)

theorem hiZ_white :
    (masked subpow (mask false) true).Cost
      (fun k : T × ZPair => (∑ j ∈ ridge N, hiZ P ℓ i N (p k.1) j) k.2)
      (Npow (-1.96)) := by
  refine (Tariff.Cost.hsum₁ (Npow.tame _).nz ridge_card
    (f := fun j (k : T × ZPair) => hiZ P ℓ i N (p k.1) j k.2) ?_).congr ?_
  · intro j hj
    refine (h.hiZ_spot i (a := false) (b := false) (x := true) (by decide) hj).cost.trans ?_
    have r := ridge_freq hj
    simp only [zPrice, ite_true]
    dgrow [freq_hints, r.1.pos, r.2] unfolding [Npow]
  · exact .of_forall (funext fun k => by simp only [Finset.sum_apply])

variable [LPAPI]

theorem z_read [WickTheory] (c : Hy Chart) :
    ∀ᶠ (dice : Family Dice) in odds, ∀ t : Family T,
      ZRead (p t) dice → Spare (small N (wick2 dice (record P ℓ i c N (p t) .z))) := by
  filter_upwards [white_small .z (h.hiZ_white i)] with dice hp t hr
  refine ((loZ_read h.ok.room i hr).add (hp t)).congr ?_
  filter_upwards [h.split_z i c t] with _ e
  rw [e, map_add, map_add]
  rfl

/-- At spatial frequencies reaching the separator, the low spacetime piece
has disappeared modulo dust, and the high spacetime prices transfer at the
spatial frequency (which cannot be substantially larger except for dust).
-/
theorem z_cost (c : Hy Chart) (hx : a ≠ x ∨ b ≠ x)
    {q : Hy ℝ} (hq : Dyad q) (hw : tab N ≲ₛ q) :
    (masked subpow (mask2 a b) x).Cost
      (fun k : T × ZPair => lpBand q (record P ℓ i c N (p k.1) .z k.2))
      (zPrice a b q) := by
  have r := zPrice_tame a b (dy_scale hq).tame
  have low : (masked subpow (mask2 a b) x).Cost
      (fun k : T × ZPair => lpBand q (loZ P ℓ i N (p k.1) k.2)) (zPrice a b q) := by
    refine .free r fun k => ?_
    have l := lo_low h.ok.room i (h.totalZ_low k.1 k.2)
    exact low_tip h.ok.room i low_scale l q hq
      (by dgrow [hw, freq_hints] unfolding [tab])
  refine (low.add (Tariff.Cost.hsum₁ r.nz ridge_card
    (f := fun j (k : T × ZPair) => lpBand q (hiZ P ℓ i N (p k.1) j k.2)) ?_)).congr ?_
  · intro j hj
    have v := h.hiZ_spot i hx hj
    by_cases e : q ≲ₛ dyFreq j
    · exact (v.cost.map₁ (band_ob q)).trans (zPrice_mono (dy_scale hq) e a b)
    · exact .free r fun k => v.tail k q hq e
  · refine Pay.family_ext fun k => ?_
    filter_upwards [h.split_z i c k.1] with _ e
    simp only [e, Pi.add_apply, Finset.sum_apply, map_add, map_sum]

end Stock

/-! ## Soft profile and assembly -/

theorem below_floor [Later] (hc : Chart.Valid c) (g : Grade)
    {q : Hy ℝ} (hq : Dyad q) (lo : q ≺ₛ g.floorFreq N) (P : Hy Plan) (ℓ : Hy ℝ) (i : Side) :
    Ev (∀ p : Pieces NoiseSlot, ∀ k, lpBand q (out P ℓ i c N p g k) = 0) := by
  by_cases e : tab N ≲ₛ q
  · have hard : g = .a ∨ g = .h1 ∨ g = .h3 := by
      have rel : tab N ≺ₛ g.floorFreq N := by ugrow [e, lo]
      have b : N ^ (0.46 : ℝ) ≲ₛ tab N := Npow.le (by norm_num)
      cases g
      case a => exact .inl rfl
      case h1 => exact .inr (.inl rfl)
      case h3 => exact .inr (.inr rfl)
      all_goals exact (rel b).elim
    have l : q ≺ₛ N := by rcases hard with rfl|rfl|rfl <;> exact lo
    filter_upwards [placement hc, crop_miss (P := P) (ℓ := ℓ) (i := i)
      hc hq (fun h => l h.2)] with _ pl miss p k
    rcases hard with rfl|rfl|rfl <;>
      simp only [out, record, Function.comp_apply, pl.clean_crop, miss, Pi.zero_apply, map_zero]
  · exact (clean_low hq e).mono fun miss _ _ => miss _

namespace Stock

variable [Later] [PacketAPI] [SliceFeeAPI] [BridgeAPI] [LPAPI] [LocalAPI]
  [MaskTheory] [∀ [UIdx], Nonempty T]
  (h : Stock P ℓ d δ base u p) (i : Side) (hc : Chart.Valid c)
include h hc

theorem soft (g : Grade) : SoftProfile g (fun t => out P ℓ i c N (p t) g) where
  tail q hq inactive t k := by
    by_cases e : g.floorFreq N ≲ₛ q
    · have far : N ≺ₛ q := fun r => inactive ⟨e, r⟩
      have s : Tail N (record P ℓ i c N (p t) g k) := by
        by_cases hz : g = .z
        · subst g
          exact h.z_tail i c t k
        · exact (h.ordinary i hc hz (white_need g) N).tail (t, k)
      exact s.clean q hq far
    · exact RBall.zero.congr ((below_floor hc g hq e P ℓ i).mono fun u => (u _ _).symm)
  cost q m x hq hm := by
    by_cases e : tab N ≲ₛ q
    · have b : (masked subpow (g.port m) x).Cost
          (fun k : T × g.lbl NoiseSlot => lpBand q (record P ℓ i c N (p k.1) g k.2))
          (g.fee N q m x) := by
        by_cases hz : g = .z
        · subst g
          exact (h.z_cost i c hm hq e).trans (zPrice_fee q m x)
        · exact (h.ordinary i hc hz hm q).cost.map₁ (band_ob q)
      exact open_band (label_poly g) hq
        (f := fun k : T × g.lbl NoiseSlot => out P ℓ i c N (p k.1) g k.2)
        ((b.map₁ clean_ob).congr (.of_forall (funext fun _ => (band_clean ..).symm)))
    · refine Open.zero.congr ?_
      filter_upwards [clean_low hq e] with _ miss
      simp only [out, miss]
      rfl

theorem program (s : SharpProfile (fun _ : T => crop P ℓ i c N ∘ base)) :
    Program P ℓ i c p (fun t => out P ℓ i c N (p t)) where
  seed := {
    real := (placement hc).mono fun pl t g k => (pl.out_fresh P ℓ i (p t) g k).real
    supp := (placement hc).mono fun pl t g k => (pl.out_fresh P ℓ i (p t) g k).supp
    soft := h.soft i hc
    sharpA := h.sharpA i hc s
  }
  hs := h.hs i hc
  a := (placement hc).mono fun pl _ => funext fun _ => pl.clean_crop ..
  h1 := .of_forall fun _ => funext fun _ => map_zero _
  h3 := (placement hc).mono fun pl _ => funext fun _ => pl.clean_crop ..

variable [WickTheory]

theorem read (g : Grade) :
    ∀ᶠ (dice : Family Dice) in odds, ∀ t : Family T,
      ZRead (p t) dice → Spare (small N (g.wick dice (record P ℓ i c N (p t) g))) := by
  by_cases hz : g = .z
  · subst g
    exact h.z_read i c
  by_cases ha : g = .a
  · subst g
    refine Eventually.of_forall fun dice t _ => RBall.zero.congr ?_
    filter_upwards [placement hc] with _ pl
    have e := map_wickEval ((small N).restrictScalars ℝ) Grade.a.slots dice
      (record P ℓ i c N (p t) .a)
    symm
    refine e.trans ?_
    refine (congrArg (wickEval Grade.a.slots dice) ?_).trans (map_zero _)
    exact funext fun _ => pl.small_crop ..
  have s := (h.ordinary i hc hz (white_need g) N).cost.trans (white_fee ha hz)
  simp only [white_port] at s
  exact (white_small g s).mono fun _ hs t _ => hs t

theorem prepared (s : SharpProfile (fun _ : T => crop P ℓ i c N ∘ base)) :
    Prepared P ℓ i c p := by
  refine ⟨_, h.program i hc s, ?_⟩
  filter_upwards [eventually_all.mpr (h.read i hc)] with _ r t z
  simp only [read_error]
  exact RBall.sum (fun g _ => r g t z)

end Stock

end Output

public theorem api [LocalAPI] [PacketAPI] [SliceFeeAPI] [BridgeAPI] [LPAPI]
    [MaskTheory] [WickTheory] : API where
  patch i hr hd coarse hc room _ delta h u :=
    Stock.prepared
      ⟨⟨room, hr.background hd, coarse⟩, delta.1, u, h.horizontal hd u, h.motion hd u⟩
      i hc

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Ri.Tilt.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt
