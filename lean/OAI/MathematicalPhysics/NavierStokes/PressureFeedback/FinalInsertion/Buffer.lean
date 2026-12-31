module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.AxialMasksAndPhaseIssue
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.ElemBasic

/-!
# Station lanes, longitude frame and buffers

Arcs are the Nest fans, further translated to get three disjoint
station types in each tuning page. This gives station laws.
Each island occurs in the workspace: its width is more than enough
to find each desired azimuth by a short vertical shift.

Separately, the longitude is a global extension even across the arcs.
On a page the angle formula rotates precisely our roster row.

Then build smooth buffers on these regions, and normalize a periodic
axial bump to get mean square exactly one.
-/

open OAI.Analysis AsymptoticField PlanarIsometry
open SeparatedParameters
open SmoothRepresentative NormEstimates
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.FinalInsertion.Arcs

open AsymptoticField Set Cadence WindingPlacement
open BufferedCylinder (Day Hall)
open Material
open scoped FastCol
open Real (exp)

variable [Scale]

section

lemma row_eq (j) : row j = O2.rotate2 (-fixed (beta j)) ![1, 0] := by
  have e : 2 * cpi * fixed (beta j) = fixed (Real.pi / 2 - Real.arctan j.val) := by
    have eb : 2 * Real.pi * beta j = Real.pi / 2 - Real.arctan j.val := by
      unfold beta
      rw [mul_sub, mul_div_cancel₀ _ (by positivity)]
      ring
    rw [← eb, fixed_mul, fixed_mul, show fixed (2 : ℝ) = 2 from fixed_natCast 2]
    rfl
  rw [O2.rotate2_apply, mul_neg, e, ccos_neg, csin_neg, ccos_fixed, csin_fixed,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
  ext i
  fin_cases i <;> simp [row, div_eq_mul_inv, fixed_mul, mul_comm]

lemma unit (j) : row j ⬝ᵥ row j = 1 := by
  rw [row_eq, O2.dotProduct_act2]
  simp [dotProduct, Fin.sum_univ_two]

lemma norm_row (j) : ‖row j‖ = 1 := by
  rw [row_eq, O2.norm_act2, norm_asymptoticVector2]
  simp

lemma rotation (j v) : row j ⬝ᵥ v = O2.rotate2 (fixed (beta j)) v 0 := by
  rw [row_eq, O2.act2_dotProduct, O2.proper_neg, inv_inv]
  simp [dotProduct, Fin.sum_univ_two]

variable {s t : Station}

lemma shift_small (s : Station) : |s.shift / 63| ≤ 0.1 / 63 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : 𝓡) < 63)]
  gcongr
  cases s <;> norm_num [Station.shift]

lemma ext (h : s.slot = t.slot) (he : |s.shift / 63 - t.shift / 63| < 0.1 / 63) : s = t := by
  have hp : (0 : 𝓡) < 63 := by norm_num
  rw [← sub_div, abs_div, abs_of_pos hp, div_lt_div_iff_of_pos_right hp] at he
  have eq := congrArg (fun i : Slot => i.val) h
  cases s <;> cases t
  all_goals first | exact congrArg _ (Fin.ext eq) | norm_num [Station.shift] at he

lemma arc_zone (s : Station) : s.arc 0.04 ⊆ fan (some s.slot) 0.15 := by
  intro x h
  obtain ⟨n, hn, hx⟩ := round_out h
  refine round_in hn ((abs_sub_le _ s.center _).trans ?_)
  rw [Station.center, add_sub_cancel_left]
  exact (add_le_add hx.le (shift_small s)).trans (by norm_num)

lemma arc_lane (s : Station) : s.arc 0.04 ⊆ zone (some s.slot) :=
  (arc_zone s).trans (Fans.fan_mono (by norm_num))

lemma arc_unique {x} (h : x ∈ s.arc 0.04) (h' : x ∈ t.arc 0.04) : s = t := by
  have e := Fans.zone_unique (arc_lane s h) (arc_lane t h')
  refine ext (Option.some.inj e) ?_
  have eq : s.center - t.center = s.shift / 63 - t.shift / 63 := by
    rw [Station.center, Station.center, e, add_sub_add_left_eq_sub]
  rw [← eq]
  refine round_gap h h' (by norm_num) (by norm_num) ?_
  rw [eq]
  exact (abs_sub ..).trans ((add_le_add (shift_small s) (shift_small t)).trans (by norm_num))

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act]

lemma patch_mono (s : Station) : Monotone s.patch :=
  fun _ _ h _ hx => round_mono h hx

lemma patch_open (s : Station) (r) : OpenRep (s.patch r) :=
  cue_arc_open _ _

lemma wider (s : Station) : s.island ⊆ s.patch 0.04 :=
  patch_mono s (by norm_num)

lemma sector (s : Station) : s.island ⊆ lane (some s.slot) :=
  fun _ hx => arc_lane s (wider s hx)

lemma inside (s : Station) : s.patch 0.04 ⊆ eraCore ∩ WindingPlacement.lanes false :=
  fun _ hx => ⟨⟨_, Fans.fan_mono (by norm_num) (arc_zone s hx)⟩,
    mem_iUnion.mpr ⟨_, arc_lane s hx⟩⟩

variable [BufferedCylinder.Hall] [Encore] [p : Params] [GridOK]

omit [LaunchLabels.Address] in
lemma kappa_inv : ‖kappa‖⁻¹ = exp (-p.B 800) := by
  rw [GridOK.norm_kappa, Real.exp_neg]

lemma phase_short {z w} (h : ‖w - z‖ < exp (-p.B 800)) : ‖phase w - phase z‖ < 1 :=
  phase_close (kappa_inv.symm ▸ h)

lemma stable (s : Station) (r) {x y : AsymptoticVector3}
    (h : ‖y 2 - x 2‖ < exp (-p.B 800)) : x ∈ s.patch r → y ∈ s.patch r :=
  round_local _ _ (phase_short h)

lemma reach_center (s : Station) (x : AsymptoticVector3) :
    ∃ y ∈ s.island, ‖y - x‖ ≤ exp (-p.B 800) := by
  let u := phase (x 2) - s.center
  let c := cfloor u
  have hc : ‖c - u‖ ≤ 1 := by
    rw [norm_sub_rev]
    exact col_unit_le (Ico_subset_Icc_self (sub_cfloor_mem u))
  have hk : kappa ≠ 0 := norm_pos_iff.mp (by rw [GridOK.norm_kappa]; exact Real.exp_pos _)
  let v := (c - u) / kappa
  let y := x + mk3 0 v
  refine ⟨y, round_in (cfloor_mem u) ?_, ?_⟩
  · have e : phase (y 2) = phase (x 2) + (c - u) := by
      rw [phase, phase]
      dsimp only [y]
      rw [Pi.add_apply, mk3_two, add_right_comm _ v, mul_add]
      rw [show kappa * v = c - u from mul_div_cancel₀ _ hk]
    rw [show phase (y 2) - c - s.center = 0 by rw [e]; dsimp only [u]; ring]
    norm_num
  · dsimp only [y, v]
    rw [add_sub_cancel_left, norm_mk3, norm_zero, norm_div, ← kappa_inv]
    exact max_le (inv_nonneg.mpr (norm_nonneg _)) (by
      rw [← one_div]
      exact div_le_div_of_nonneg_right hc (norm_nonneg _))

variable [VorticityPreparation.LaunchDepth.Cabinet] [Ready₂]

omit [GridOK] in
lemma halo_eq {z j} (h : phase z ∈ halo j) : longitude z = row j := by
  rw [longitude, Ready₂.theta_left h, row_eq]

theorem longitude_law : LongitudeLaw where
  reg := RegOn.rotate2 Ready₂.theta_regular.neg (.const _)
  unit z := by
    rw [longitude, O2.dotProduct_act2]
    simp [dotProduct, Fin.sum_univ_two]
  jet z := by
    rw [← kappa_inv]
    exact CJet.rotate2 (Ready₂.theta_jet z).neg
      ((JetBound.const _).mono (by simp [norm_asymptoticVector2])) le_rfl
  axis := halo_eq
  island s _ hx z hz :=
    halo_eq (Fans.halo_left _ (Fans.fan_local _ _ (phase_short hz) (sector s hx)))

end

/-!
## Buffers for aperture support

Say two nested sets admit a smooth buffer in the given directions
if there's a [0,1] cutoff marking their separation, jet-bounded
by one through all directions. A convenient calculus combining
the various yard, longitude and sector masks.

This file constructs in particular buffered arcs on the phase
circle using sawtooth markers, kept strictly in the main lobe.
-/

section

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- The desired cutoff behavior. -/
structure Fence (D S T : Set X) (f : X → 𝓡) : Prop where
  reg : Regular f
  jet (x) : JetBound D f x 1
  values (x) : f x ∈ Icc 0 1
  full {x} : x ∈ S → f x = 1
  active {x} : f x ≠ 0 → x ∈ T

def Buffer (D S T : Set X) : Prop := ∃ f, Fence D S T f

variable {D S T D' S' T' : Set X}

lemma Buffer.mono (h : Buffer D S T) (hs : S' ⊆ S) (ht : T ⊆ T') :
    Buffer D S' T' :=
  let ⟨f, hf⟩ := h
  ⟨f, hf.reg, hf.jet, hf.values, fun hx => hf.full (hs hx), fun hx => ht (hf.active hx)⟩

lemma Buffer.dirs (h : Buffer D S T) (hd : D' ⊆ D) : Buffer D' S T :=
  let ⟨f, hf⟩ := h
  ⟨f, hf.reg, fun x => (hf.jet x).mono_set hd, hf.values, hf.full, hf.active⟩

lemma Buffer.inter (h : Buffer D S T) (h' : Buffer D S' T') :
    Buffer D (S ∩ S') (T ∩ T') := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨fun x => f x * g x, {
    reg := hf.reg.mul hg.reg
    jet x := ((hf.jet x).mul (hg.jet x)).mono (mul_one _).le
    values x :=
      ⟨mul_nonneg (hf.values x).1 (hg.values x).1,
        ProductBound.le_one (hf.values x).2 (hg.values x).1 (hg.values x).2⟩
    full hx := by rw [hf.full hx.1, hg.full hx.2, mul_one]
    active hx := ⟨hf.active (left_ne_zero_of_mul hx), hg.active (right_ne_zero_of_mul hx)⟩ }⟩

lemma Buffer.compl (h : Buffer D S T) : Buffer D Tᶜ Sᶜ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun x => 1 - f x, (RegularOn.const 1).sub hf.reg,
    fun x => ((JetBound.const 1).sub (hf.jet x)).mono (by simp), fun x =>
      ⟨sub_nonneg.mpr (hf.values x).2, sub_le_self _ (hf.values x).1⟩, ?_, ?_⟩
  · intro x hx
    rw [show f x = 0 from by_contra fun h => hx (hf.active h), sub_zero]
  · exact fun h hx => h (sub_eq_zero.mpr (hf.full hx).symm)

lemma Buffer.union (h : Buffer D S T) (h' : Buffer D S' T') :
    Buffer D (S ∪ S') (T ∪ T') := by
  simpa [compl_inter] using (h.compl.inter h'.compl).compl

lemma Buffer.iUnion {ι : Type} [Finite ι] {S T : ι → Set X}
    (h : ∀ i, Buffer D (S i) (T i)) : Buffer D (⋃ i, S i) (⋃ i, T i) := by
  classical
  cases nonempty_fintype ι
  have aux (s : Finset ι) : Buffer D (⋃ i ∈ s, S i) (⋃ i ∈ s, T i) := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_false, iUnion_empty]
      exact ⟨fun _ => 0, RegularOn.const _, fun _ => (JetBound.const _).mono (by simp),
        fun _ => ⟨le_rfl, zero_le_one⟩, fun hx => hx.elim, fun hx => hx rfl⟩
    | @insert i s _ ih => simpa using (h i).union ih
  simpa using aux Finset.univ

lemma Buffer.preimage {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace X X₀] (h : Buffer D S T) {g : Y → X} {Q}
    (hr : Regular g) (hj : ∀ y, PositiveOrderJetBound Q g y D) :
    Buffer Q (g ⁻¹' S) (g ⁻¹' T) :=
  let ⟨f, hf⟩ := h
  ⟨fun y => f (g y), hf.reg.after hr, fun y => (hf.jet _).comp (hj y), fun y => hf.values (g y),
    fun hx => hf.full hx, fun hx => hf.active hx⟩

end

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {D : Set X} {g : X → 𝓡} {a b : 𝓡}

lemma buffer_ramp (hab : a < b) (hgap : 1 ≤ ‖b - a‖) (hr : Regular g)
    (hj : ∀ x, CJetOffset D g x 1) :
    Buffer D {x | Fringe 1 (g x) a} {x | g x < b} := by
  let c := (b - a) / 2
  have hp : 0 < c := half_pos (sub_pos.mpr hab)
  have hn : ‖c‖ = ‖b - a‖ := by unfold c; rw [norm_div, norm_ofNat_col, div_one]
  refine ⟨fun x => cramp (-b) c (-g x), (cramp.reg _ _).after hr.neg,
    fun x => (cramp.jetNorm (hgap.trans hn.ge)).comp_offset (hj x).neg,
    fun _ => ⟨cstep_nonneg _, cstep_le_one _⟩, ?_, ?_⟩
  · intro x hx
    have h : g x < a + c :=
      Fringe.upper hx ((lt_add_iff_pos_right _).mpr hp) (by rwa [add_sub_cancel_left, hn])
    exact cramp.right hp (le_trans (by apply le_of_eq; unfold c; ring) (neg_le_neg h.le))
  · exact fun hx => lt_of_not_ge fun h => hx (cramp.left hp (neg_le_neg h))

abbrev unitBall := {v : 𝓡 | ‖v‖ ≤ 1}

lemma unitBall_map (x) : PositiveOrderJetBound unitBall (fun x => x) x unitBall :=
  PositiveOrderJetBound.id (by simp [unitBall]) Subset.rfl

lemma buffer_strip (hab : a < b) (hgap : 1 ≤ ‖b - a‖) :
    Buffer unitBall {x | Fringe 1 |x| a} {x | |x| ≤ b} := by
  have hj (x) := (unitBall_map x).toOffset zero_le_one
  refine ((buffer_ramp hab hgap .id hj).inter
    (buffer_ramp hab hgap (.neg .id) (fun x => (hj x).neg))).mono ?_ ?_
  · intro x hx
    exact ⟨Fringe.of_le (le_abs_self _) hx, Fringe.of_le (neg_le_abs _) hx⟩
  · rintro x ⟨h, h'⟩
    exact abs_le.mpr ⟨neg_le.mp (le_of_lt h'), le_of_lt h⟩

end

/-! ## A periodic buffer for small phase arcs -/

lemma ring_fence (c a b : 𝓡) (hb : b ≤ 1) (hab : a < b) (hgap : 1 ≤ ‖b - a‖) :
    ∃ f, Fence unitBall (roundArc c a) (roundArc c b) f ∧ Function.Periodic f 1 := by
  have hab' : a / 63 < b / 63 := by gcongr
  have hgap' : 1 ≤ ‖b / 63 - a / 63‖ := by rwa [← sub_div, norm_div, norm_ofNat_col, div_one]
  obtain ⟨f, h⟩ := buffer_strip hab' hgap'
  have hf : ToFold 1 f :=
    ⟨b / 63, 0, by linarith only [hb],
      fun y hy => by_contra fun hx => hy.not_ge (h.active hx)⟩
  refine ⟨fun x => f (cbar 1 (x - c)),
    ⟨(hf.reg h.reg).after (RegularOn.id.sub (.const c)),
      fun x => (hf.jetNorm (h.jet _)).comp ((unitBall_map x).sub_const c),
      fun _ => h.values _,
      fun hx => h.full (round_iff.mp hx),
      fun hx => round_iff.mpr (Fringe.le (h.active hx))⟩, ?_⟩
  intro x
  dsimp only
  rw [add_sub_right_comm, cbar_periodic zero_le_one]

lemma round_buffer (c a b : 𝓡) (hb : b ≤ 1) (hab : a < b) (hgap : 1 ≤ ‖b - a‖) :
    Buffer unitBall (roundArc c a) (roundArc c b) :=
  let ⟨_, hf, _⟩ := ring_fence c a b hb hab hgap
  ⟨_, hf⟩

variable [p : Params]

abbrev axial := {v : 𝓡 | ‖v‖ ≤ exp (-p.B 800)}
abbrev longDirs := {v : AsymptoticVector3 | v 2 ∈ axial}
abbrev yardDirs := {v : AsymptoticVector3 | ‖v‖ ≤ exp (-p.B 281)}

omit [Params] in
lemma Buffer.fiber {Q S T : Set 𝓡} (h : Buffer Q S T) {D : Set AsymptoticVector3}
    (hz : 0 ∈ Q) (hd : ∀ v ∈ D, v 2 ∈ Q) :
    Buffer D {v | v 2 ∈ S} {v | v 2 ∈ T} :=
  h.preimage (g := fun v : AsymptoticVector3 => v 2) (RegularOn.id.apply 2)
    (fun _ => PositiveOrderJetBound.of_clm (.proj 2) hz (fun {_} hv => hd _ hv))

lemma Buffer.long {S T : Set 𝓡} (h : Buffer axial S T) :
    Buffer longDirs {v | v 2 ∈ S} {v | v 2 ∈ T} :=
  h.fiber (by simp [axial, (Real.exp_pos _).le]) (fun _ hx => hx)

section
variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act] [BufferedCylinder.Hall] [Encore] [GridOK]

lemma phase_map (x) : PositiveOrderJetBound axial phase x unitBall := by
  have he : CJetOffset axial (fun z => z) x (exp (-p.B 800)) :=
    (PositiveOrderJetBound.id (by simp [(Real.exp_pos _).le]) Subset.rfl).toOffset (Real.exp_pos _).le
  have hf := (he.add_const LaunchLabels.Address.f0).const_mul kappa
  rw [GridOK.norm_kappa, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne'] at hf
  exact hf.toMap

lemma Buffer.azimuth {S T : Set 𝓡} (h : Buffer unitBall S T) :
    Buffer axial (phase ⁻¹' S) (phase ⁻¹' T) :=
  h.preimage (by unfold phase Regular; fun_prop) phase_map

lemma patch_buffer (s : Station) (a b : 𝓡) (hb : b ≤ 1) (hab : a < b) (hgap : 1 ≤ ‖b - a‖) :
    Buffer longDirs (s.patch a) (s.patch b) :=
  (round_buffer s.center a b hb hab hgap).azimuth.long

end

lemma yard_buffer [Separated p] [Farm] [YardLaws] (a b : ℝ) (hab : a < b) :
    Buffer yardDirs (yard a) (yard b) := by
  have gap : ‖fixed b - fixed a‖ = 1 := by
    rw [← fixed_sub, norm_fixed (sub_pos.mpr hab).ne']
  exact (buffer_ramp (fixed_lt.mpr hab) gap.ge YardLaws.bands.marker.reg
    (fun x => (YardLaws.jet x).toOffset)).mono Subset.rfl
      (fun _ hx => Or.inl (le_of_lt hx))

end

/-!
## Chirp, collars, pads

Normalize a short arc mask by its root mean square. Its squared
integral is bounded below by the literal dimensionless width on
which it is constant one. Thus normalization is also harmless for
all sharp jet prices.

The island collar uses instead an unnormalized arc mask on the
somewhat wider arcs, intersected with a yard cutoff.
-/

section

lemma chirp_exists (c : 𝓡) :
    ∃ f : 𝓡 → 𝓡, Regular f ∧ Function.Periodic f 1 ∧
      intervalIntegral 0 1 (fun z => f z ^ 2) = 1 ∧
      (∀ z, JetBound (Metric.closedBall 0 1) f z 1) ∧
      ∀ z, f z ≠ 0 → z ∈ roundArc c 0.001 := by
  let a : 𝓡 := 0.0005
  obtain ⟨g, hg, per⟩ := ring_fence c a 0.001 (by norm_num)
    (by unfold a; norm_num) (by unfold a; norm_num)
  let q := fun z => g z ^ 2
  let I := intervalIntegral 0 1 q
  have ni : NearlyInternal q := (hg.reg.pow 2).ni
  have per' : Function.Periodic q 1 := fun z => congrArg (· ^ 2) (per z)
  have ha : 0 < a / 63 := by unfold a; positivity
  have hi : a / 63 ≤ I := by
    have ha' : c ≤ c + a / 63 := le_add_of_nonneg_right ha.le
    dsimp only [I]
    rw [← intervalIntegral_period ni per' c, ← intervalIntegral_add_adjacent (b := c + a / 63)
      (ni.mono (subset_univ _)) (ni.mono (subset_univ _))]
    have h₁ : intervalIntegral c (c + a / 63) q = a / 63 := by
      refine (intervalIntegral_congr (g := fun _ => 1) ?_).trans (by simp)
      rw [uIcc_of_le ha']
      intro z hz
      dsimp only [q]
      rw [hg.full, one_pow]
      refine round_in (zero_mem _) ?_
      rw [sub_zero, abs_of_nonneg (sub_nonneg.mpr hz.1)]
      exact sub_le_iff_le_add'.mpr hz.2
    rw [h₁]
    exact le_add_of_nonneg_right (intervalIntegral_nonneg (add_le_add le_rfl (by unfold a; norm_num))
      (ni.mono (subset_univ _)) (fun _ _ => sq_nonneg _))
  have hp := ha.trans_le hi
  let d := (csqrt I)⁻¹
  have hd : ‖d‖ ≤ 1 := by
    have h : 1 ≤ ‖I‖ := le_trans (by unfold a; norm_num) (AsymptoticField.norm_mono ha.le hi)
    unfold d; rw [norm_inv, norm_csqrt hp.le]
    exact inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt h)
  refine ⟨fun z => d * g z, (RegularOn.const _).mul hg.reg,
    fun z => congrArg (d * ·) (per z), ?_, fun z => ?_,
    fun z hz => hg.active (right_ne_zero_of_mul hz)⟩
  · simp only [mul_pow]
    rw [intervalIntegral_const_mul (ni.mono (subset_univ _))]
    change (csqrt I)⁻¹ ^ 2 * I = 1
    rw [inv_pow, sq_csqrt hp.le, inv_mul_cancel₀ hp.ne']
  · exact (((JetBound.const _).mul (hg.jet z)).mono (by simpa using hd)).mono_set
      (fun _ hv => mem_closedBall_zero_iff.mp hv)

variable [p : Params] [LaunchLabels.Address] [BufferedCylinder.Day]
  [BufferedCylinder.Hall] [Act] [Encore] [GridOK]

theorem station [Farm] [YardLaws] [Separated p] : StationLaw where
  unit := unit
  norm := norm_row
  rotation := rotation
  arc_mono _ _ _ := round_mono
  arc_unique := arc_unique
  arc_zone := arc_zone
  mono := patch_mono
  stable := stable
  unique {s t x} h h' := arc_unique (wider s h) (wider t h')
  sector := sector
  inner s _ hx := (inside s (wider s hx)).1
  openU s := (YardLaws.region _).inter (patch_open s _)
  stableU s _ _ h hz hx := ⟨YardLaws.stable hx.1 h, stable s _ hz hx.2⟩
  nonemptyU s := by
    obtain ⟨x, hx⟩ := YardLaws.nonempty (r := 7.6) (by norm_num)
    obtain ⟨y, hy, h⟩ := reach_center s x
    exact ⟨y, YardLaws.stable hx (h.trans (by tfast)), hy⟩
  exists_pad s := by
    obtain ⟨f, hf⟩ := (round_buffer s.center 0.02 0.03
      (by norm_num) (by norm_num) (by norm_num)).azimuth
    exact ⟨f, hf.reg, hf.jet, hf.values, fun _ hx => hf.full hx, fun _ hx => hf.active hx⟩

variable [Farm] [YardLaws] [Separated p]

lemma collar_buffer (s : Station) :
    Buffer {d | ‖d‖ ≤ exp (-p.B 300) ∧ ‖d 2‖ ≤ exp (-p.B 800)}
      (yard 7.1 ∩ s.patch 0.01) (yard 7.2 ∩ s.patch 0.02) := by
  refine Buffer.inter ((yard_buffer _ _ (by norm_num)).dirs ?_)
    ((patch_buffer s _ _ (by norm_num) (by norm_num) (by norm_num)).dirs
      (fun _ hx => hx.2))
  intro d hd
  exact hd.1.trans (by tfast)

lemma collars : ∃ _ : Collars, CollarLaw := by
  choose chirp reg per norm jet arc using fun s : Station => chirp_exists s.center
  choose collar hc using collar_buffer
  let : Collars := ⟨chirp, collar⟩
  exact ⟨this, reg, per, norm, jet, fun s => arc s _, fun s => (hc s).reg,
    fun s => (hc s).values, fun s => (hc s).full,
    fun s => (hc s).active, fun s => (hc s).jet⟩

end

end PressureFeedback.FinalInsertion.Arcs

namespace PressureFeedback.FinalInsertion
open Cadence

theorem pitch_station :
    WStep (GridOK LaunchLabels.Address YardLaws) (Collars CollarLaw : StationLaw) := by
  filter_upwards [SeparatedParameters.eventually_isSeparated] with p hp
  intros
  obtain ⟨c, hc⟩ := Arcs.collars
  exact ⟨c, hc, Arcs.station⟩

theorem pitch_longitude :
    WStep (GridOK WindingPlacement.Ready₂) (: LongitudeLaw) := by
  filter_upwards with p
  intros
  exact Arcs.longitude_law

theorem pitch_issue :
    WStep (MarkerLaw LongitudeLaw) (Stage : Issued) := by
  filter_upwards with p
  intros
  let stage : Stage := ⟨issue⟩
  exact ⟨stage, ⟨rfl,
    ⟨LongitudeLaw.reg, LongitudeLaw.unit, LongitudeLaw.jet,
      MarkerLaw.tilt_regular, MarkerLaw.tilt_jet⟩⟩⟩

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
