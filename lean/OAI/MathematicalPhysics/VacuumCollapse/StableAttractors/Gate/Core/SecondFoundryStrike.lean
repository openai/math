module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core.SecondFoundrySound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Site
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFixedPoint
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Gate steering

We now bridge `Sound` and the interface of `Carve` to the installation
step `strike`. Our payload construction solves for arbitrary
leading-order readings even with the narrowing packet aperture, and
then the nonlinear zero is obtained by a disk argument (Foundry.4).
We also provide the linearized asymptotic `linear_limit` needed for
cluster steering.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

section
open scoped Price Sat.Tactic

open Filter Topology ER Carve

variable {d k : ℕ} {g : Ten ℝ}

/-! ## Passing to frame frequencies -/

variable {B : Mat 4}

theorem freq_null (hB : FrameOK g B) (ω : X 3) :
    (Mat.inv (unpack g)).bil (freq B ω) (freq B ω) = 0 ↔ ω ∈ shell 3 := by
  obtain ⟨c, hc, e⟩ := hB.ortho
  unfold freq
  rw [← Mat.pull_bil, ← Mat.inv_pull, e, Mat.inv_smul, mink_inv, Mat.smul_bil,
    mink_bil, X.cons_zero, X.tail_cons, mem_shell]
  have d : -ω ⬝ᵥ -ω = len ω ^ 2 := by rw [len_sq]; simp [dotProduct, sq]
  rw [d]
  constructor <;> intro h <;> price only [hc, h, len_nonneg ω]

theorem recover_freq (hB : B.det ≠ 0) (ω : X 3) :
    B.tp.mv (freq B ω) = X.cons 1 (-ω) := by
  rw [freq, ← Mat.mm_mv, ← Mat.tp_mm, Mat.inv_mm_self hB, Mat.tp_one, Mat.one_mv]

theorem freq_ne (hB : B.det ≠ 0) (ω : X 3) : freq B ω ≠ 0 := by
  intro h
  have e := congrFun (recover_freq hB ω) 0
  simp [h] at e

theorem freq_near (hB : B.det ≠ 0) {x : X 3} {s : Set (X 3)} (hs : s ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 (freq B x), ∃ (a : ℝ) (ω : X 3), a ≠ 0 ∧ ω ∈ s ∧ a • q = freq B ω := by
  let Y := B.tp.mv
  let f (q : X 4) := -X.tail ((Y q 0)⁻¹ • Y q)
  have hc : Continuous Y := B.tp.clm.continuous
  have hc0 := (continuous_apply 0).comp hc
  have hn : Y (freq B x) 0 ≠ 0 := by simp [Y, recover_freq hB]
  have fx : f (freq B x) = x := by simp [f, Y, recover_freq hB]
  have fc : ContinuousAt f (freq B x) :=
    (X.continuous_tail.continuousAt.comp
      ((hc0.continuousAt.inv₀ hn).smul hc.continuousAt)).neg
  filter_upwards [hc0.continuousAt.eventually_ne hn,
    fc (show s ∈ 𝓝 (f (freq B x)) by rwa [fx])] with q hne hqs
  refine ⟨(Y q 0)⁻¹, f q, inv_ne_zero hne, hqs, ?_⟩
  apply Mat.mv_injective (by rwa [Mat.det_tp] : B.tp.det ≠ 0)
  rw [recover_freq hB, Mat.mv_smul, show -f q = _ from neg_neg _]
  have he := X.cons_tail ((Y q 0)⁻¹ • Y q)
  change Y q 0 ≠ 0 at hne
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne] at he
  exact he.symm

variable {p : Port}

theorem port_span (hg : Temporal (unpack g)) (hp : p.Good g)
    (S : Submodule ℝ (X (rank d)))
    (hs : ∀ᶠ ω in 𝓝 p.center, ω ∈ shell 3 →
      ∀ (i : Fin 2) (j : Fin d) (c : ℂ),
      sound (unpack g) (tone d (harmonic j) (freq p.B ω) (p.v ω i) c) ∈ S) :
    S = ⊤ := by
  refine sound_span hg (freq_ne hp.frame.det p.center)
    ((freq_null hp.frame _).mpr hp.center) _ ?_
  filter_upwards [freq_near hp.frame.det (hs.and hp.stereo)] with q h
  intro hq
  obtain ⟨a, ω, ha, hω, e⟩ := h
  have hmem : ω ∈ shell 3 := by
    rw [← freq_null hp.frame, ← e, Mat.bil_smul_left, Mat.bil_smul_right, hq]
    simp
  exact ⟨a, p.v ω, ha, e.symm ▸ hω.2 hmem,
    fun i j c => by rw [e]; exact hω.1 hmem i j c⟩

/-! ## Smooth payloads

At any width the realizable towers map onto the whole reading space.
We use `port_span` (the polarized span result above). Annihilators of
realizable towers annihilate the point tones in the cap of that width,
by testing integral formulas with bumps; thus the image contains those
point tones. Then exploit that the space of realizable towers stabilizes
as the width decreases, and use saturation to hit fixed towers even
with a shrinking width.
-/

open MeasureTheory

theorem voice_single (ω : X 3) (j : Fin d) (i : Fin 2) (c : ℂ) :
    voice p ω (Pi.single j (Pi.single i c)) = pureTone p j i ω c := by
  rw [voice_def, Finset.sum_eq_single_of_mem j (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · intro k _ ne
    rw [Pi.single_eq_same, Pi.single_eq_of_ne ne, map_zero]
  · intro k _ ne
    simp [ne]

/-- Smooth payloads. -/
def smooth (d : ℕ) : Submodule ℝ (Payload d) where
  carrier := {u | COn ⊤ u (shell 3)}
  zero_mem' _ _ := contDiffAt_const
  add_mem' hf hg ω h := (hf ω h).add (hg ω h)
  smul_mem' _ _ hf ω h := contDiffAt_const.smul (hf ω h)

theorem smooth_reg (u : smooth d) : COn ⊤ u.val (shell 3) := u.property

theorem voice_int (hp : p.Good g) (u : smooth d) :
    Integrable (fun ω => voice p ω (u.val ω)) (area 3) :=
  integrable_area fun ω h =>
    (hp.voice_cont h (smooth_reg u ω h).continuousAt).continuousWithinAt

/-- Payload-to-tower map. -/
def toneMap (d : ℕ) (hp : p.Good g) : smooth d →ₗ[ℝ] Tower d where
  toFun a := p.target a
  map_add' a b := by
    simp only [Port.target, Submodule.coe_add, Pi.add_apply, map_add]
    exact integral_add (voice_int hp a) (voice_int hp b)
  map_smul' c a := by
    simp only [Port.target, SetLike.val_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
    exact integral_smul _ _

/-- Smooth payloads vanishing outside `U`. -/
def localize (d : ℕ) (U : Set (X 3)) : Submodule ℝ (smooth d) :=
  Submodule.comap (smooth d).subtype (Submodule.pi Uᶜ fun _ => ⊥)

variable {U : Set (X 3)}

theorem localize_mono : Monotone (localize d) :=
  fun _ _ h _ hu x hx => hu x (Set.compl_subset_compl.mpr h hx)

/-- Realizable towers in cap `U`. -/
def space (d : ℕ) (hp : p.Good g) (U : Set (X 3)) : Submodule ℝ (Tower d) :=
  (localize d U).map (toneMap d hp)

/-- Duality: individual voices are in the image of the tower map. -/
theorem voice_mem (hp : p.Good g)
    {x : X 3} (hx : x ∈ shell 3) (hU : x ∈ interior U) (a : Cell d) :
    voice p x a ∈ space d hp U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun L hL => ?_
  let C := L.toContinuousLinearMap
  let f (ω : X 3) := C (voice p ω a)
  have fc ω (h : ω ∈ shell 3) : ContinuousAt f ω :=
    C.continuous.continuousAt.comp (hp.voice_cont h continuousAt_const)
  have fi := integrable_area (fun ω h => (fc ω h).continuousWithinAt)
  have he : ∀ᵐ ω ∂area 3, ω ∈ interior U → f ω = 0 := by
    refine isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (fi.locallyIntegrable.locallyIntegrableOn _) ?_
    intro φ hφ _ hs
    let u : smooth d := ⟨fun ω => φ ω • a, fun _ _ => hφ.contDiffAt.smul contDiffAt_const⟩
    have hu : u ∈ localize d U := by
      intro ω h
      have h0 : φ ω = 0 := image_eq_zero_of_notMem_tsupport
        (fun h' => h (interior_subset (hs h')))
      exact show φ ω • a = 0 by rw [h0, zero_smul]
    have he : C (p.target u) = 0 :=
      (Submodule.mem_dualAnnihilator L).mp hL _ ⟨u, hu, rfl⟩
    simpa only [u, map_smul] using (C.integral_comp_comm (voice_int hp u)).trans he
  change f x = 0
  by_contra h
  exact (area_pos hx ((isOpen_interior.eventually_mem hU).and
    ((fc x hx).eventually_ne h))).ne'
    (measure_eq_zero_iff_ae_notMem.mpr (he.mono fun ω he ⟨h₁, h₂⟩ => h₂ (he h₁)))

theorem reach (hg : Temporal (unpack g)) (hp : p.Good g) (hU : U ∈ 𝓝 p.center) :
    (space d hp U).map (sound (unpack g)) = ⊤ := by
  refine port_span hg hp _ ?_
  filter_upwards [interior_mem_nhds.mpr hU] with ω hω
  intro hx i j c
  refine ⟨_, ?_, rfl⟩
  have hm := voice_mem hp hx hω (Pi.single j (Pi.single i c))
  rw [voice_single] at hm
  exact hm

/-- Fix a realizing tower independent of aperture, using stabilization at a minimal image. -/
theorem shrink_reach (hg : Temporal (unpack g)) (hp : p.Good g)
    (y : X (rank d)) :
    ∃ z, sound (unpack g) z = y ∧ ∀ U ∈ 𝓝 p.center, z ∈ space d hp U := by
  have : WellFoundedLT (Submodule ℝ (Tower d)) := Submodule.finrank_strictMono.wellFoundedLT
  obtain ⟨U, hU, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ 𝓝 p.center)
    (space d hp) ⟨_, univ_mem⟩
  have mono : Monotone (space d hp) := fun _ _ h => Submodule.map_mono (localize_mono h)
  have hym : y ∈ (space d hp U).map (sound (unpack g)) := by rw [reach hg hp hU]; trivial
  obtain ⟨z, hz, rfl⟩ := hym
  exact ⟨z, rfl, fun V hV => mono Set.inter_subset_right
    (hmin (inter_mem hU hV) (mono Set.inter_subset_left) hz)⟩

/-- Shrinking aperture and moderate seminorms, by saturation. -/
theorem seed (hg : Temporal (unpack g)) (hp : p.Good g)
    (y : X (rank d)) (K : Scale) :
    ∃ (z : Tower d) (u : ℋ (smooth d)), sound (unpack g) z = y ∧
      Payload.OK p K u.val ∧ Ev (toneMap d hp u = z) := by
  obtain ⟨z, he, hz⟩ := shrink_reach hg hp y
  obtain ⟨s, hs⟩ := (𝓝 p.center).exists_antitone_basis
  have sat : Sat fun u : ℋ (smooth d) =>
      Ev (toneMap d hp u = z) ∧
      ∀ (w : List (Fin 3)) (ω : ℋ (X 3)), Ev (ω ∈ shell 3) → K.Bd 0 (pds w u.val ω) := by sati
  have loc n : Sat fun u => Ev (u ∈ localize d (s n)) := by sati
  obtain ⟨u, ⟨hu, hb⟩, hloc⟩ := sat.compact_nat_in loc (by
    intro n
    obtain ⟨u, hmem, huz⟩ := hz _ (hs.mem n)
    refine ⟨u, ⟨Ev.all huz, fun w ω hω => ?_⟩, fun i hi =>
      Ev.all (localize_mono (hs.antitone hi) hmem)⟩
    obtain ⟨x, hx, hc⟩ := exists_cv_mem (isCompact_shell 3) hω
    exact Scale.Bd.zero_iff.mpr (Gauge.Dom.of_ordinary (hc.post
      ((smooth_reg u).pds (l := 0) w le_top x hx).continuousAt).dom))
  refine ⟨z, u, he, ⟨Ev.all (smooth_reg u), fun r hr => ?_, hb⟩, hu⟩
  obtain ⟨n, hn⟩ := hs.mem_iff.mp (Metric.ball_mem_nhds _ hr)
  exact (hloc n).mono fun h ω _ hω => h ω (fun h' => hω.not_gt (hn h'))

/-- A disk of payloads whose realized towers project onto the reading disk of radius `M`
(when `M > 0`), in the carrier limit. -/
theorem spread (d : ℕ) (hg : Temporal (unpack g)) (hp : p.Good g) (K : Scale) (M : ℝ) :
    ∃ u : ℋ (Fin (rank d) → Payload d), (∀ i, Payload.OK p K (u i)) ∧
      ∀ (v : ℋ (X (rank d))) (w : X (rank d)), Cv v w →
        ∃ z, sound (unpack g) z = M • w ∧ Cv (p.target (Payload.mix u v)) z := by
  choose z u hz using fun i : Fin (rank d) => seed hg hp (Pi.single i M) K
  refine ⟨fun i => (u i).val, fun i => (hz i).2.1, fun v w hv =>
    ⟨∑ i, w i • z i, ?_, ?_⟩⟩
  · have e (i) := (hz i).1
    funext i
    simp [e, Finset.sum_apply, Pi.single_apply, mul_comm]
  · have hc : Cv (∑ i, v i • z i) (∑ i, w i • z i) :=
      tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp hv i).smul tendsto_const_nhds
    have he : Ev (∀ i, toneMap d hp (u i) = z i) :=
      eventually_all.mpr fun i => (hz i).2.2
    refine Cv.congr_ev hc ?_
    evt [he]
    have e : Payload.mix (fun i => (u i).val) v = (∑ i, v i • u i).val := by simp [Payload.mix]
    rw [e]
    change _ = toneMap d hp (∑ i, v i • u i)
    simp only [map_sum, map_smul, he]

/-! ## Anisotropic limit of gate readings

Assume metric-jet jumps at every order j through d are asymptotic to a
fixed tower times `L^(j-d)`. Then so are reading jumps, replacing the
tower with its image under `sound`. Indeed each row factors through the
truncation to that row's degree. After scaling to that degree, lower
jet changes are negligible and we see the affine dependence on the top
jet. We also use this factorization to prove the corresponding linear
response formula.
-/

@[expose] public section

def pitch (r L : ℝ) (j : ℕ) : ℝ := r * (L^j)⁻¹

def degree (d : ℕ) (i : Fin (rank d)) : ℕ :=
  (idx d i).1.val+2

/-- Damping of reading coordinates by `L^(-j)` at degree `j`. -/
def tune (L : ℝ) : X (rank d) →L[ℝ] X (rank d) :=
  LinearMap.toContinuousLinearMap
    { toFun y i := (L ^ degree d i)⁻¹ * y i
      map_add' _ _ := funext fun _ => mul_add ..
      map_smul' _ _ := funext fun _ => mul_left_comm .. }

theorem tune_apply (L : ℝ) (y : X (rank d)) (i) :
    tune L y i = (L ^ degree d i)⁻¹ * y i := rfl

theorem tune_inj {L : ℝ} (h : L ≠ 0) : Function.Injective (tune (d := d) L) :=
  fun _ _ he => funext fun i =>
    mul_left_cancel₀ (inv_ne_zero (pow_ne_zero (degree d i) h)) (congrFun he i)

theorem tune_le {L : ℝ} (h : 1 ≤ L) (y : X (rank d)) :
    ‖tune L y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i => ?_
  rw [tune_apply]
  have hp := one_le_pow₀ (n := degree d i) h
  rw [norm_mul, norm_inv, Real.norm_of_nonneg (zero_le_one.trans hp)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hp)).trans (norm_le_pi_norm y i)

/-- Jet convergence after damping and multiplying additionally by `a`. -/
def Scaled (K : Scale) (a : ℋ ℝ) (δ : ℋ (Data d)) (z : Tower d) : Prop :=
  ∀ (j : ℕ) (h : j ≤ d), Cv (pitch a K.val j • δ.part h) (floorJet z h)

end

variable {K : Scale} {a : ℋ ℝ} {δ : ℋ (Data d)} {z : Tower d}

theorem pitch_down (r : ℝ) {L : ℝ} {j l : ℕ} (h : j ≤ l) :
    (L ^ (l-j))⁻¹ * pitch r L j = pitch r L l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  simp only [pitch, pow_add, mul_inv]
  ring

theorem pitch_eq {L : ℝ} (hne : L ≠ 0) (h : k ≤ d) :
    pitch (L^d) L k = L^(d-k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pitch, add_comm, pow_add, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hne), mul_one]

theorem Scaled.low (hδ : Scaled K a δ z) {l : ℕ} (h : k ≤ d) (hk : k < l) :
    Cv (pitch a K.val l • δ.part h) 0 := by
  have hL : Tendsto (fun c : Cur => @Scale.val K c) (↑curU) atTop :=
    tendsto_atTop.2 K.large
  have hcv : Cv ((K.val^(l-k))⁻¹) 0 :=
    ((tendsto_pow_atTop (by omega)).comp hL).inv_tendsto_atTop
  have := hcv.smul (hδ k h)
  rw [zero_smul] at this
  exact Cv.congr_ev this (Ev.all (by intro; rw [smul_smul, pitch_down _ hk.le]))

theorem cv_tape {t : Data d}
    (h : ∀ (j : ℕ) (hj : j ≤ d), Cv (δ.part hj) (t.part hj)) :
    Cv δ t := by
  refine tendsto_pi_nhds.mpr ?_
  rintro ⟨w, hw⟩
  have hv := tendsto_pi_nhds.mp (h _ hw) w.get
  simpa only [Tape.part, List.ofFn_get] using hv

theorem Scaled.trunc (hδ : Scaled K a δ z) {l : ℕ} (h : k ≤ d) (hk : k < l) :
    Cv (pitch a K.val l • δ.trunc h) 0 :=
  cv_tape fun _ hj => hδ.low (hj.trans h) (lt_of_le_of_lt hj hk)

/-- Pair lower jet and top coefficient. -/
abbrev Up (k : ℕ) := Data (k+1) × H (k+2)

def cut (h : k+2 ≤ d) : Data d →L[ℝ] Up k :=
  LinearMap.toContinuousLinearMap
    { toFun t := (t.trunc ((Nat.le_succ _).trans h), t.part h)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

theorem Scaled.cut_cv (hδ : Scaled K a δ z) (h : k+2 ≤ d) :
    Cv (pitch a K.val (k+2) • cut h δ) (0, floorJet z h) :=
  (hδ.trunc ((Nat.le_succ _).trans h) (Nat.lt_succ_self _)).prodMk_nhds (hδ _ h)

def high (u : Up k) : X (rowRank k) :=
  probeL u.1.value u.2

/-- One row of readings, passing through `cut`. This exhibits the key structure
of that row: smooth and affine in the last variable. -/
def recombine (u : Up k) : X (rowRank k) :=
  high u + rowLower u.1

theorem high_reg {u : Up k} (ht : Temporal u.1.value) : CAt ⊤ high u :=
  probe_reg ((Tape.cAt_value _).chain contDiffAt_fst) ht contDiffAt_snd

theorem recombine_reg {u : Up k} (ht : Temporal u.1.value) : CAt ⊤ recombine u :=
  (high_reg ht).add ((lower_reg ht).chain contDiffAt_fst)

theorem recombine_cut (t : Data d) (h : k+2 ≤ d) :
    row (t.trunc h) = recombine (cut h t) := row_eq (t.trunc h)

theorem read_cut (t : Data d) (h : k+2 ≤ d) (i : Fin (rowRank k)) :
    readTape d t (subidx h i) = recombine (cut h t) i :=
  (read_subidx ..).trans (congrFun (recombine_cut ..) i)

/-! ### Linear response -/

theorem recombine_vertical {u : Up k} (ht : Temporal u.1.value)
    (v : H (k+2)) :
    fderiv ℝ recombine u (0, v) = probeL u.1.value v := by
  have hd := ((recombine_reg ht).differentiableAt (by simp)).hasFDerivAt
  have h := hd.comp (f := fun y => (u.1, y)) u.2 ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have h' : HasFDerivAt (fun y => recombine (u.1, y)) (probeL u.1.value) u.2 :=
    (probeL _).hasFDerivAt.add_const (rowLower u.1)
  exact DFunLike.congr_fun (h.unique h') v

theorem read_linear {t : Data d} (ht : Temporal t.value)
    (h : k+2 ≤ d) (i : Fin (rowRank k)) (v : Data d) :
    fderiv ℝ (readTape d) t v (subidx h i) =
      fderiv ℝ recombine (cut h t) (cut h v) i := by
  have hl := hasFDerivAt_pi'.mp
    ((read_reg ht).differentiableAt (by simp)).hasFDerivAt (subidx h i)
  have hd := recombine_reg (u := cut h t) ht
  have hr := hasFDerivAt_pi'.mp
    (((hd.differentiableAt (by simp)).hasFDerivAt).comp t (cut h).hasFDerivAt) i
  simp only [read_cut] at hl
  exact DFunLike.congr_fun (hl.unique hr) v

theorem degree_subidx (h : k+2 ≤ d) (i : Fin (rowRank k)) :
    degree d (subidx h i) = k+2 :=
  congrArg (fun v => v.1.val+2) (idx_subidx h i)

/-- Anisotropic convergence of a linearized column, with optional
additional scale `a` (useful also for off-diagonal error bounds). -/
public theorem linear_limit (hδ : Scaled K a δ z)
    {t : Data d} {t' : ℋ (Data d)} (ht : Temporal t.value) (ht' : Cv t' t)
    (he : Ev (Temporal t'.value)) :
    Cv (a • tune K.val (fderiv ℝ (readTape d) t' δ)) (sound t.value z) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  obtain ⟨k, h, i, rfl⟩ := cover i
  rw [sound_subidx]
  have hd := (ht'.post (cut h).continuous.continuousAt).post
    ((recombine_reg ht).continuousAt_fderiv (by simp))
  have hv := Cv.post (hd.prodMk_nhds (hδ.cut_cv h))
    (continuous_fst.continuousAt.clm_apply continuous_snd.continuousAt)
  rw [recombine_vertical ht] at hv
  refine Cv.congr_ev (tendsto_pi_nhds.mp hv i) ?_
  evt [he]
  rw [map_smul, Pi.smul_apply, Pi.smul_apply, tune_apply, read_linear he, degree_subidx,
    pitch, smul_eq_mul, smul_eq_mul, mul_assoc]

/-! ### Finite response -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {y : ℋ E}

theorem small_cv (ha : Ev (1 ≤ a)) (h : Cv (a • (y-x)) 0) : Cv y x := by
  have h0 := tendsto_zero_iff_norm_tendsto_zero.mp h
  rw [Cv, ← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm' (ha.mono fun ha => by rw [norm_smul]; price) h0

theorem small_post {f : E → F} (hf : DifferentiableAt ℝ f x)
    (ha : Ev (1 ≤ a)) (h : Cv (a • (y-x)) 0) :
    Cv (a • (f y - f x)) 0 := by
  obtain ⟨C, hC⟩ := hf.isBigO_sub.bound
  have hc : Cv (C * ‖a • (y-x)‖) 0 := by
    simpa only [norm_zero, mul_zero] using h.norm.const_mul C
  refine squeeze_zero_norm' ?_ hc
  exact ((small_cv ha h).ev hC).mono fun he => by rw [norm_smul, norm_smul]; price

end

theorem recombine_post {u : Up k} (hu : Temporal u.1.value) {v : ℋ (Up k)} {w : H (k+2)}
    (ha : Ev (1 ≤ a)) (hv : Cv (a • (v-u)) (0, w)) :
    Cv (a • (recombine v - recombine u)) (high (u.1, w)) := by
  have h₁ : Cv (a • (v.1-u.1)) 0 := (hv.post continuous_fst.continuousAt :)
  have hr := (recombine_reg (u := u) hu).differentiableAt (by simp)
  have lo := small_post (hr.comp (f := fun x => (x, u.2)) u.1 (differentiableAt_id.prodMk
    (differentiableAt_const u.2))) ha h₁
  have hi : Cv (high (v.1, a • (v.2-u.2))) (high (u.1, w)) :=
    Cv.post ((small_cv ha h₁).prodMk_nhds (hv.post continuous_snd.continuousAt))
      (high_reg (u := (u.1, w)) hu).continuousAt
  have h := hi.add lo
  rw [add_zero] at h
  refine Cv.congr_ev h (Ev.all ?_)
  intro
  simp only [Function.comp_apply, recombine, high, map_smul, map_sub, ← smul_add]
  congr 1
  abel

/-- Nonlinear tuning (with `a = L^d`). -/
def amplify (L : ℝ) : X (rank d) →L[ℝ] X (rank d) :=
  L^d • tune L

theorem amplify_subidx (L : ℝ) (x : X (rank d)) (h : k+2 ≤ d) (i : Fin (rowRank k)) :
    amplify L x (subidx h i) = pitch (L^d) L (k+2) * x (subidx h i) := by
  rw [amplify, smul_apply, Pi.smul_apply, tune_apply, degree_subidx,
    smul_eq_mul, pitch, mul_assoc]

theorem amplify_zero {L : ℝ} (hne : L ≠ 0) {x : X (rank d)} (h : amplify L x = 0) : x = 0 := by
  apply tune_inj hne
  rw [map_zero]
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ hne)

variable {t : Data d} {t' : ℋ (Data d)}

/-- Nonlinear reading asymptotic. -/
theorem nonlinear_limit (ht : Temporal t.value)
    (hδ : Scaled K (K.val^d) (t'-t) z) :
    Cv (amplify K.val (readTape d t' - readTape d t)) (sound t.value z) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  obtain ⟨k, h, i, rfl⟩ := cover j
  rw [sound_subidx]
  have hv := hδ.cut_cv h
  simp only [map_sub] at hv
  have hc := recombine_post (u := cut h t) ht (Ev.all (by
    intro
    rw [pitch_eq K.pos.ne' h]
    exact one_le_pow₀ K.one_lt.le)) hv
  refine Cv.congr_ev (tendsto_pi_nhds.mp hc i) (Ev.all ?_)
  intro
  rw [amplify_subidx, Pi.sub_apply, read_cut, read_cut]
  rfl

theorem Scaled.value_temp (hd : 0 < d) (ht : Temporal t.value)
    (hδ : Scaled K (K.val^d) (t'-t) z) (hs : Ev t'.value.Symm) :
    Ev (Temporal t'.value) := by
  have h := hδ.trunc (Nat.zero_le d) hd
  have hc : Cv (t'.trunc (Nat.zero_le d)) (t.trunc (Nat.zero_le d)) :=
    small_cv (a := pitch (K.val^d) K.val d) (Ev.all (by
      intro; rw [pitch_eq K.pos.ne' le_rfl, Nat.sub_self, pow_zero])) h
  have hv : Cv t'.value t.value :=
    (hc.post (Tape.cAt_value (k := 0) _).continuousAt :)
  exact hs.mp (hv.ev ht.eventually)

/-- No amplification of the center if lower readings are zero. -/
theorem amplify_low
    (ht : readTape (d-1) (t.trunc (Nat.sub_le _ _)) = 0)
    {L : ℝ} (hne : L ≠ 0) :
    amplify L (readTape d t) = readTape d t := by
  funext j
  obtain ⟨k, h, i, rfl⟩ := cover j
  rw [amplify_subidx, pitch_eq hne h]
  rcases eq_or_lt_of_le h with he | he
  · rw [show d-(k+2) = 0 by omega, pow_zero, one_mul]
  · have h' : k+2 ≤ d-1 := by omega
    have e : readTape d t (subidx h i) =
        readTape (d-1) (t.trunc (Nat.sub_le _ _)) (subidx h' i) := by
      rw [read_subidx, read_subidx]
      rfl
    rw [e, ht, Pi.zero_apply, mul_zero]

/-! ## Solving on the disk -/

open Metric

/-- Brouwer: disk map with limit `b + M • v` (`‖b‖ < M`) has a zero. -/
theorem disk_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℋ (E → E)} (b : E) (M : ℝ) (hm : ‖b‖ < M)
    (h : ∀ (v : ℋ E) (w : E), Ev (‖v‖ ≤ 1) → Cv v w →
        Cv (f v) (b + M • w) ∧ Ev (ContinuousWithinAt f (closedBall 0 1) v)) :
    ∃ v : ℋ E, Ev (‖v‖ ≤ 1 ∧ f v = 0) := by
  let g : ℋ (E → E) := fun v => v - M⁻¹ • f v
  have hc := isCompact_closedBall (0 : E) 1
  have mp : 0 < M := (norm_nonneg _).trans_lt hm
  have he : Ev (∀ v ∈ closedBall 0 1, ContinuousWithinAt g (closedBall 0 1) v ∧
      g v ∈ closedBall 0 1) := by
    refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => ?_
    obtain ⟨w, _, hw⟩ := exists_cv_mem hc hv
    obtain ⟨hf, hr⟩ := h v w (hv.mono fun x => mem_closedBall_zero_iff.mp x) hw
    refine (hr.mono fun h' =>
      continuousWithinAt_id.sub (continuousWithinAt_const.smul h')).and ?_
    have hg : Cv (g v) (-(M⁻¹ • b)) := by
      simpa [smul_add, smul_smul, mp.ne'] using hw.sub (hf.const_smul M⁻¹)
    have hnorm : ‖-(M⁻¹ • b)‖ < 1 := by rw [norm_neg, norm_smul]; price only [hm, mp]
    exact (Cv.ev hg.norm (gt_mem_nhds hnorm)).mono fun h' =>
      mem_closedBall_zero_iff.mpr h'.le
  refine (Ev.exists_iff (r := fun v => ‖v‖ ≤ 1 ∧ f v = 0)).mp (he.mono fun he' => ?_)
  have nonempty : (closedBall (0 : E) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨v, hv, eq⟩ := fixedPoint nonempty hc (convex_closedBall ..)
    (fun v h => (he' v h).2) (fun v h => (he' v h).1)
  exact ⟨v, mem_closedBall_zero_iff.mp hv, by simpa [g, mp.ne'] using eq⟩

theorem solve_read (hd : 0 < d) (ht : Temporal t.value)
    (ht0 : readTape (d-1) (t.trunc (Nat.sub_le _ _)) = 0)
    (M : ℝ) (hm : ‖readTape d t‖ < M) (K : Scale)
    (F : ℋ (X (rank d) → Data d))
    (hc : Ev (ContinuousOn F (closedBall 0 1)))
    (hv : ∀ (v : ℋ (X (rank d))) (w : X (rank d)), Ev (‖v‖ ≤ 1) → Cv v w →
      Ev (F v).value.Symm ∧
        ∃ z, Scaled K (K.val^d) (F v - t) z ∧ sound t.value z = M • w) :
    ∃ v : ℋ (X (rank d)), Ev (‖v‖ ≤ 1 ∧ readTape d (F v) = 0) := by
  let f : ℋ (X (rank d) → X (rank d)) :=
    fun v => amplify K.val (readTape d (F v))
  have hf (v : ℋ (X (rank d))) (w : X (rank d))
      (h : Ev (‖v‖ ≤ 1)) (hw : Cv v w) :
      Cv (f v) (readTape d t + M • w) ∧ Ev (ContinuousWithinAt f (closedBall 0 1) v) := by
    obtain ⟨hs, z, hz, he⟩ := hv v w h hw
    constructor
    · rw [← he]
      refine Cv.congr_ev (cv_const.add (nonlinear_limit ht hz)) (Ev.all ?_)
      intro
      rw [map_sub, amplify_low ht0 K.pos.ne', add_sub_cancel]
    · evt [hc, h, hz.value_temp hd ht hs] with hc h hr
      exact (amplify _).continuous.continuousAt.comp_continuousWithinAt
        ((read_reg hr).continuousAt.comp_continuousWithinAt (hc v (mem_closedBall_zero_iff.mpr h)))
  obtain ⟨v, h⟩ := disk_zero _ _ hm hf
  exact ⟨v, h.mono fun hh => ⟨hh.1, amplify_zero K.pos.ne' hh.2⟩⟩

variable {c : Source.Config} {S : Station c} {x : X 4} {box : Set (X 3)}

theorem carved_scaled {u : ℋ (Payload d)} {T : ℋ (Station c)}
    (h : Carved d S x box p K u T)
    (hz : Cv (p.target u) z) :
    Scaled K (K.val^d) (localJet d T x - localJet d S x) z := by
  intro j hj
  have hc : Cv (floorJet (p.target u) hj) (floorJet z hj) :=
    tendsto_pi_nhds.mp hz ⟨j, by omega⟩
  have hv := (h.target j hj).add hc
  rw [zero_add] at hv
  refine Cv.congr_ev hv (Ev.all ?_)
  intro
  rw [sub_add_cancel, pitch_eq K.pos.ne' hj]
  rfl

theorem local_symm (S : Station c) : (localJet d S x).value.Symm :=
  unpack_swap _

/-- Given the port obtained from conic synthesis, knock out the gate
readings at order `d`, starting with zero readings at previous orders. -/
public theorem strike (hd : 0 < d) (ht : Temporal (S.G .inner x))
    (ht0 : Gate.read (d-1) (S.G .inner) x = 0)
    (hp : Port.Serves d S x box p) (K : Scale) :
    ∃ (u : ℋ (Payload d)) (T : ℋ (Station c)),
      Carved d S x box p K u T ∧ Ev (Gate.read d (T.G .inner) x = 0) := by
  obtain ⟨M, hm⟩ := exists_gt ‖readTape d (localJet d S x)‖
  obtain ⟨u, hu, hz⟩ := spread d ht hp.good K M
  obtain ⟨T, hc, hT⟩ := hp.disk K (rank d) u hu
  obtain ⟨v, hv⟩ := solve_read hd (t := localJet d S x) ht ht0 M hm K
    (fun v => localJet d (T v) x) hc (by
      intro v w hv hw
      obtain ⟨z, he, hz'⟩ := hz v w hw
      exact ⟨Ev.all (local_symm _), z, carved_scaled (hT v hv) hz', he⟩)
  exact ⟨_, _, hT v (hv.mono fun h => h.1), hv.mono fun h => h.2⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core
