module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Spaces
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Integrals
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube.RenderPush

/-!
# Approximation on twisted spaces for the density bridge

Smooth (all orders in these C norms) twisted controls are dense among
finite regularity ones, preserving all constraints on launches and cap
stress. We localize by the period tile, smooth, and resum. For cap fields
the compact approximant on the tile (before resumming) can even be chosen
supported in the open cap, by pushing slightly into the future cone while
smoothing.

The lemma `twistApprox_ctrl` is convenient for the low-frequency
argument. The full density bridge contract (which is not needed here)
is `BridgeAPI` in `Render.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Set Filter Tube
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {n k p : ℕ} {z : Circle}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## The cone -/

namespace Cap

/-- Linear-minus-convex defining function (superadditive and homogeneous). -/
@[expose] def margin (α : ℝ) (x : V 4) : ℝ := x 0 - α * rad x

@[expose] def openCone (α : ℝ) : Set (V 4) := {x | 0 < margin α x}

variable {α : ℝ} {x : V 4}

theorem continuous_margin (α : ℝ) : Continuous (margin α) :=
  (continuous_apply _).sub (continuous_const.mul continuous_rad)

theorem isOpen_openCone : IsOpen (openCone α) :=
  isOpen_lt continuous_const (continuous_margin α)

theorem margin_zero (α : ℝ) : margin α 0 = 0 := by simp [margin]

theorem margin_smul {a : ℝ} (ha : 0 ≤ a) (α : ℝ) (x : V 4) :
    margin α (a • x) = a * margin α x := by
  rw [margin, margin, Pi.smul_apply, smul_eq_mul, rad_smul, abs_of_nonneg ha, mul_sub,
    mul_left_comm α]

theorem margin_add (ha : 0 ≤ α) (x y : V 4) :
    margin α x + margin α y ≤ margin α (x+y) := by
  rw [margin, margin, margin, Pi.add_apply, sub_add_sub_comm, ← mul_add]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (rad_add_le ..) ha)

theorem margin_neg_iff : margin α x < 0 ↔ x ∈ region α := by
  rw [mem_region]
  by_cases hx : x = 0
  · simp [hx, margin_zero]
  rw [and_iff_right hx, lat, div_lt_iff₀ (rad_pos_iff.mpr hx), margin, sub_neg]

theorem mem_openCone : x ∈ openCone α ↔ x ≠ 0 ∧ α < lat x := by
  change 0 < margin α x ↔ _
  by_cases hx : x = 0
  · simp [hx, margin_zero]
  rw [and_iff_right hx, lat, lt_div_iff₀ (rad_pos_iff.mpr hx), margin, sub_pos]

theorem openCone_nonempty (ha : α < 1) : (openCone α).Nonempty := by
  refine ⟨Pi.single 0 1, ?_⟩
  simpa [openCone, margin, rad, sub_pos] using ha

theorem cap_iff_margin {F : Type} [Zero F] {f : V 4 → F} :
    Cap α f ↔ ∀ x ∈ tsupport f, 0 ≤ margin α x := by
  constructor
  · intro h x hx
    by_contra! hn
    exact notMem_tsupport_iff_eventuallyEq.mpr
      (h.eventuallyEq (margin_neg_iff.mp hn)) hx
  · intro h x hx
    by_contra hn
    exact (margin_neg_iff.mpr hx).not_ge (h _ (subset_closure hn))

end Cap

/-! ## Approximating by periodized tiles -/

/-- Continuity of twisted periodization from fields supported on a
fixed compact subset of punctured space. -/
theorem twistSum_small {K : Set (V n)} (hK : IsCompact K) (ho : 0 ∉ K) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃u : Fin 2 → V n → E⦄,
      (∀ i, ContDiff ℝ k (u i)) → (∀ i, tsupport (u i) ⊆ K) →
      (∀ i, ∀ x ∈ K, jnorm k (u i) x ≤ δ) →
      ∀ p, 0 < p → ∀ z i, cdGauge k (twistSum p z u i) ε := by
  have hcont : Continuous (fun x : V n => max 1 (rad x) ^ k) :=
    (continuous_const.max continuous_rad).pow k
  obtain ⟨A, hA⟩ := hK.bddAbove_image hcont.continuousOn
  obtain ⟨C, -, hC⟩ := cdBall_twistSum (E := E) hK ho
  let r := ε / max 1 C
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r / max 1 A, by positivity, ?_⟩
  intro u hu hs hd p hp z
  have hs' (i) := (subset_closure (s := Function.support (u i))).trans (hs i)
  have hb (i) : CdBall k (u i) r := by
    have ha : Annular (u i) := ⟨K, hK, ho, hs' i⟩
    refine ⟨ha.isCd (hu i), hr.le, fun {x} _ => ?_⟩
    by_cases hx : x ∈ K
    · exact (cnorm_le_jnorm (hu i).contDiffAt).trans
        ((mul_le_mul_of_nonneg_right
          ((hA ⟨x, hx, rfl⟩).trans (le_max_right 1 _)) (jnorm_nonneg ..)).trans
          ((le_div_iff₀' (by positivity)).mp (hd i x hx)))
    · have hn : x ∉ tsupport (u i) := fun h => hx (hs i h)
      rw [cnorm_congr (notMem_tsupport_iff_eventuallyEq.mp hn), cnorm_zero_fun]
      exact hr.le
  intro i
  exact (cdGauge_valid k).mono (hC p hp z k _ _ hs' hb i)
    ((mul_le_mul_of_nonneg_right (le_max_right 1 C) hr.le).trans_eq
      (mul_div_cancel₀ ε (by positivity)))

variable [CompleteSpace E]

private theorem approx_from_tile {f : Fin 2 → V n → E}
    (hp : 0 < p) (hf : ∀ i, IsCd k (f i)) (ht : Twists p z f)
    (S : Set (V n)) {U : Set (V n)} (ho : IsOpen U) (hne : U.Nonempty)
    (hs : ∀ i, ∀ x ∈ tsupport (f i), ∀ w ∈ U, ∀ t : ℝ, 0 < t → x + t • w ∈ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Fin 2 → V n → E, (∀ i, ContDiff ℝ ∞ (u i)) ∧ (∀ i, Annular (u i)) ∧
      (∀ i, tsupport (u i) ⊆ S) ∧ ∀ i, cdGauge k (twistSum p z u i - f i) ε := by
  obtain ⟨a, ha, hsupp⟩ := Kernel.exists_mass ho hne
  have hT := annular_periodTile (n := n) p
  obtain ⟨K, hK, hsub, hK'⟩ := exists_compact_between hT.compact
    (show IsOpen {(0 : V n)}ᶜ from isClosed_singleton.isOpen_compl)
    (fun x hx he => hT.off_zero ((show x = 0 from he) ▸ hx))
  have hK0 : 0 ∉ K := fun h => hK' h rfl
  obtain ⟨δ, hd, hδ⟩ := twistSum_small (E := E) hK hK0 k hε
  let g := fun i => periodTile (n := n) p • f i
  have hag (i) : Annular (g i) := hT.smul_left (f i)
  have hg (i) : ContDiff ℝ k (g i) := (hag i).contDiff
    (((isCd_periodTile p).of_le (WithTop.coe_le_coe.mpr le_top)).smul (hf i))
  have hsg (i) : tsupport (g i) ⊆ interior K := (tsupport_smul_subset_left ..).trans hsub
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hev := (eventually_all.mpr (fun i => a.error (hg i) ha hK hd)).and
    (eventually_all.mpr (fun i => a.tsupp_eventually (hag i).compact isOpen_interior (hsg i)))
  obtain ⟨t, ht0, he, hsK⟩ := (hpos.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  let u := fun i => a.push t (g i)
  have hu (i) : ContDiff ℝ ∞ (u i) := a.smoothing (hg i).continuous (ne_of_gt ht0)
  refine ⟨u, hu, fun i => ⟨K, hK, hK0, subset_closure.trans ((hsK i).trans interior_subset)⟩,
    ?_, fun i => ?_⟩
  · intro i x hx
    obtain ⟨y, hy, w, hw, rfl⟩ := a.tsupp (hag i).compact hx
    exact hs i y (tsupport_smul_subset_right _ _ hy) w (hsupp hw) _ ht0
  · have heg : twistSum p z g = f := ht.twistSum_tile hp (fun i => (hf i).at_zero)
    rw [← heg, ← Pi.sub_apply, ← map_sub]
    exact hδ (fun j => ((hu j).of_le (WithTop.coe_le_coe.mpr le_top)).sub (hg j))
      (fun j => (tsupport_sub ..).trans
        ((union_subset (hsK j) (hsg j)).trans interior_subset)) he p hp z i

/-- Approximation of a twisted cap field by periodizing smooth compact tiles.
Importantly, each tile has strict interior support. -/
theorem Cap.approx_from_tile {α : ℝ} (hα : α ∈ Ioo 0 1) (hp : 0 < p)
    {f : Fin 2 → V 4 → E} (hf : ∀ i, IsCd k (f i)) (ht : Twists p z f)
    (hc : ∀ i, Cap α (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Fin 2 → V 4 → E, (∀ i, ContDiff ℝ ∞ (u i)) ∧ (∀ i, Annular (u i)) ∧
      (∀ i, tsupport (u i) ⊆ Cap.openCone α) ∧
      ∀ i, cdGauge k (twistSum p z u i - f i) ε := by
  refine Render.approx_from_tile hp hf ht _ Cap.isOpen_openCone
    (Cap.openCone_nonempty hα.2) ?_ hε
  intro i x hx w hw t ht
  have hw' : 0 < Cap.margin α (t • w) := by
    rw [Cap.margin_smul ht.le]
    exact mul_pos ht hw
  exact (add_pos_of_nonneg_of_pos (Cap.cap_iff_margin.mp (hc i) x hx) hw').trans_le
    (Cap.margin_add hα.1.le _ _)

/-! ## Density in the various gauges -/

variable {A B : Type} [AddCommGroup A] [Module ℝ A] [Dilate A]
  [AddCommGroup B] [Module ℝ B] [Dilate B]

/-- The intersection to all orders is dense at each order, for a fixed twist. -/
structure TwistApprox (p : ℕ) (z : Circle) (q : ℕ → Gauge A) : Prop where
  valid (k : ℕ) : (q k).Valid
  approx {k : ℕ} {u : Fin 2 → A} :
    LoopTwist p z u → (∀ i, (q k).mem (u i)) → ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ v : Fin 2 → A, LoopTwist p z v ∧ (∀ i l, (q l).mem (v i)) ∧
      ∀ i, q k (v i - u i) ε

theorem TwistApprox.prod {q : ℕ → Gauge A} {r : ℕ → Gauge B}
    (hq : TwistApprox p z q) (hr : TwistApprox p z r) :
    TwistApprox p z (fun k => (q k).prod (r k)) where
  valid k := (hq.valid k).prod (hr.valid k)
  approx {k u} ht hm _ he := by
    obtain ⟨x, xt, xm, xe⟩ := hq.approx (k := k) ht.fst
      (fun i => ⟨_, (hm i).choose_spec.1⟩) he
    obtain ⟨y, yt, ym, ye⟩ := hr.approx (k := k) ht.snd
      (fun i => ⟨_, (hm i).choose_spec.2⟩) he
    refine ⟨fun i => (x i, y i), xt.prod yt, fun i l => ?_, fun i => ⟨xe i, ye i⟩⟩
    obtain ⟨a, ha⟩ := xm i l
    obtain ⟨b, hb⟩ := ym i l
    exact ⟨max a b, (hq.valid l).mono ha (le_max_left ..), (hr.valid l).mono hb (le_max_right ..)⟩

omit [CompleteSpace E] in
private theorem twistSum_mem (hp : 0 < p) (z : Circle) {u : Fin 2 → V n → E}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (ha : ∀ i, Annular (u i)) (i : Fin 2) (l : ℕ) :
    (cdGauge l).mem (twistSum p z u i) :=
  (twists_twistSum hp z ha).cd_mem hp
    (isCd_twistSum hp z ha (fun j => ((ha j).isCd (hu j)).of_le
      (WithTop.coe_le_coe.mpr le_top))) i

theorem twistApprox_cd (hp : 0 < p) (z : Circle) :
    TwistApprox p z (cdGauge (n := n) (E := E)) where
  valid k := cdGauge_valid k
  approx {k u} ht hm _ he := by
    obtain ⟨v, hv, ha, -, h⟩ := approx_from_tile (k := k) (f := u) hp
      (fun i => (hm i).choose_spec.1) ht univ isOpen_univ univ_nonempty (by simp) he
    exact ⟨_, twists_twistSum hp z ha, twistSum_mem hp z hv ha, h⟩

omit [Dilate A] in
theorem cap_twistSum {α : ℝ} {u : Fin 2 → V 4 → A}
    (hu : ∀ i, Cap α (u i)) (p : ℕ) (z : Circle) (i) :
    Cap α (twistSum p z u i) :=
  fun _ hx => twistSum_vanish z
    (fun _ j => hu j _ ((dy_mem_region _).mpr hx)) i

theorem twistApprox_cap {α : ℝ} (hα : α ∈ Ioo 0 1) (hp : 0 < p) (z : Circle) :
    TwistApprox p z (fun k => capG α (cdGauge (E := E) k)) where
  valid k := capG_valid (cdGauge_valid k)
  approx {k u} ht hm _ he := by
    have hc : ∀ i, Cap α (u i) := fun i => (hm i).choose_spec.1
    obtain ⟨v, hv, ha, hs, h⟩ := Cap.approx_from_tile (k := k) hα hp
      (fun i => (hm i).choose_spec.2.1) ht hc he
    have hc' := cap_twistSum (u := v) (α := α)
      (fun i => Cap.cap_iff_margin.mpr fun _ hx => le_of_lt (hs i hx)) p z
    refine ⟨_, twists_twistSum hp z ha, ?_, fun i => ⟨(hc' i).sub (hc i), h i⟩⟩
    exact fun i l => ⟨_, hc' i, (twistSum_mem hp z hv ha i l).choose_spec⟩

open Gas

theorem twistApprox_phase (hp : 0 < p) (z : Circle) {l : ℕ} (hl : l ≠ 0) :
    TwistApprox p z (phaseGauge (n := n) l) where
  valid _ := phaseGauge_valid
  approx {k u} ht hm ε he := by
    have ht' : LoopTwist p z (fun i => pack (u i)) :=
      ht.map pack fun _ => pack_dilate (show 0 < (2:ℝ) ^ (p : ℤ) by positivity)
    obtain ⟨A, -, hA⟩ := pack_bound n k l hl
    obtain ⟨C, hc, hC⟩ := unpack_bound n k l hl
    obtain ⟨w, hw, hw', h⟩ := (twistApprox_cd hp z).approx (k := k) ht'
      (fun i => ⟨_, hA (hm i).choose_spec⟩) (div_pos he hc)
    refine ⟨fun i => unpack l (w i), hw.map (unpack l)
      (fun _ => unpack_dilate (show 0 < (2:ℝ) ^ (p : ℤ) by positivity)), ?_, ?_⟩
    · intro i j
      obtain ⟨B, -, hB⟩ := unpack_bound n j l hl
      exact ⟨_, hB (hw' i j).choose_spec⟩
    · intro i
      have hu := (hm i).choose_spec.1
      simpa only [map_sub, unpack_pack hu.at_zero hu.profile, mul_div_cancel₀ ε hc.ne']
        using hC (h i)

theorem twistApprox_launch (hp : 0 < p) (z : Circle) (c : Mode) :
    TwistApprox p z (launchC c) where
  valid _ := launchC_valid
  approx {k u} ht hm _ he := by
    by_cases hc : c.gas = false
    · have hu : u = 0 := funext fun i => (hm i).choose_spec.1 hc
      subst u
      refine ⟨0, ht, fun _ _ => ⟨_, launchC_valid.zero⟩, fun i => ?_⟩
      rw [sub_self]
      exact launchC_valid.zero_of_nonneg he.le
    obtain ⟨v, hv, hv', h⟩ := (twistApprox_phase hp z one_ne_zero).approx (k := k)
      ht (fun i => ⟨_, (hm i).choose_spec.2⟩) he
    exact ⟨v, hv, fun i l => ⟨_, fun h => (hc h).elim, (hv' i l).choose_spec⟩,
      fun i => ⟨fun h => (hc h).elim, h i⟩⟩

theorem twistApprox_seed (hp : 0 < p) (z : Circle) (c : Mode) :
    TwistApprox p z (seedC c) :=
  (twistApprox_cd hp z).prod (twistApprox_launch hp z c)

theorem twistApprox_ctrl {c : Mode} (hα : c.α ∈ Ioo 0 1) (hp : 0 < p) (z : Circle) :
    TwistApprox p z (ctrlC c) :=
  (twistApprox_seed hp z c).prod ((twistApprox_cap hα hp z).prod (twistApprox_cd hp z))

theorem twistApprox_force {c : Mode} (hα : c.α ∈ Ioo 0 1) (hp : 0 < p) (z : Circle) :
    TwistApprox p z (forceC c) :=
  (twistApprox_cd hp z).prod (twistApprox_cap hα hp z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
