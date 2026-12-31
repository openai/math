module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.Heat.Pre.Dynamics
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SeeleyExtensionForShortSlab
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryGeometry
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
import OAI.Analysis.AsymptoticField.Glue
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# The focusing column solve with a mass term

Apply the factored log-time inverse to the extended source and
restrict the result to the focusing window. The kernel gates
preserve both a spatially varying rate and *exact* silence on the
overlap.
-/

open OAI.Analysis AsymptoticField AnalyticDisc
open AsymptoticField.FourierTransform
open SmoothRepresentative
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Wall.Heat.Pre
open AsymptoticField Set FocusingFixedPoint
open scoped FastPack

variable [Scale]

section Reach

/-!
## Extension for focusing

Before using the log time equation we extend its forcing: zero to
the left and by Seeley to the right. We need Seeley extension only
on a short terminal slice, where the time rate is constant and the
space rate may depend on space but not time.

Here `Regular` modifies "horizontal" to the scalar setting and
includes the zero condition at the incoming overlap.
-/

abbrev Native := TrigonometricField win.slab

structure Regular (f : Native) : Prop where
  time : TrigonometricField.Rate dtDir (fun x => chart.τ x.1) f
  space : TrigonometricField.Rate dzDir chart.ζ f
  zero : ∀ x ∈ win.slab.dom, ThroughLayer.Overlap x.1 → f x = 0

lemma square : win.slab.SquareOK (fun x => chart.τ x.1) chart.ζ :=
  chart.squareOK _ chart_S_le

/-- Bound throughout all larger time scales. -/
def Back (f : Native) (t : 𝓡) (A : ℝ) : Prop :=
  ∀ u ∈ win.tile.dom, ‖t‖ ≤ ‖u‖ → ∀ z, ‖f (u, z)‖ ≤ A

variable {f : Native} {A : ℝ} {t u : 𝓡}

lemma Back.nonneg (h : Back f t A) (ht : t ∈ win.tile.dom) : 0 ≤ A :=
  (norm_nonneg _).trans (h _ ht le_rfl 0)

lemma Back.before (h : Back f t A) (hu : ‖t‖ ≤ ‖u‖) : Back f u A :=
  fun _ hv he => h _ hv (hu.trans he)

namespace Reach

/-- Align the right endpoints. -/
def shift := stop - Time.stop

lemma shift_add : Time.stop + shift = stop := add_sub_cancel ..
lemma shift_lt : shift < stop := sub_lt_self _ Time.stop_pos

lemma size_shift : ‖shift‖ ≤ ‖emissionTimescale‖ := by
  rw [shift, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
  rw [norm_stop, norm_neg, Time.norm_stop, max_self]

lemma size_terminal (hl : shift ≤ t) (hr : t < 0) : ‖t‖ ≤ ‖emissionTimescale‖ := by
  rw [← norm_neg]
  exact (AsymptoticField.norm_mono (neg_nonneg.mpr hr.le) (neg_le_neg hl)).trans
    ((norm_neg _).trans_le size_shift)

lemma small_after (h : ‖t‖ ≤ ‖emissionTimescale‖) : -Dawn < t := by
  rw [neg_lt]
  exact col_lt (cpowN_pos _).le ((norm_neg _).trans_le h |>.trans_lt norm_emissionTimescale_lt_Dawn)

lemma start_lt : start < -Dawn := by
  unfold start
  exact neg_lt_neg (lt_mul_of_one_lt_left (cpowN_pos _) one_lt_two)

lemma slice_size (ht : t ∈ timeTile.dom) : ‖t + shift‖ ≤ ‖emissionTimescale‖ :=
  (IsUltrametricDist.norm_add_le_max ..).trans (max_le (Time.norm_le ht) size_shift)

lemma slice_mem (ht : t ∈ timeTile.dom) : t + shift ∈ win.tile.dom := by
  obtain ⟨u, hu, h⟩ := ht
  refine ⟨u + shift, ⟨start_lt.le.trans (small_after (slice_size (Time.sub hu))).le,
    (add_le_add_left hu.2 shift).trans_eq shift_add⟩, ?_⟩
  simpa using h

lemma slice_inv (ht : t ∈ win.tile.dom) (hl : shift < t) :
    t - shift ∈ timeTile.dom := by
  rcases le_total (t - shift) Time.stop with h | h
  · exact Time.sub ⟨Time.start_neg.le.trans (sub_nonneg.mpr hl.le), h⟩
  apply Time.shift Time.stop_mem
  rw [sub_sub, add_comm shift, shift_add]
  exact win.right ht (shift_add.symm.trans_le (le_sub_iff_add_le.mp h))

lemma shifter :
    (fun x : Space => (x.1 + shift, x.2)) = (fun x => x + (shift, 0)) := by ext <;> simp

lemma maps : Tile.Maps slab win.slab (fun x => (x.1 + shift, x.2)) := by
  rw [shifter]
  exact Tile.Maps.affine (.id _ _) _ (fun _ h => ⟨slice_mem h.1, trivial⟩) (fun _ h => h)

/-- Pull back the terminal slice, for extension through the right endpoint. -/
def slice := TrigonometricField.pull maps

lemma slice_at (ht : t ∈ timeTile.dom) (f : Native) (z) :
    slice f (t, z) = f (t + shift, z) := TrigonometricField.pull_apply maps f ⟨ht, trivial⟩

def finalRate := chart.B / ‖emissionTimescale‖

lemma τ_final (h : ‖t‖ ≤ ‖emissionTimescale‖) : chart.τ t = finalRate :=
  congrArg (chart.B / ·) (max_eq_right h)

lemma ζ_final (h : ‖t‖ ≤ ‖emissionTimescale‖) (z) : chart.ζ (t, z) = chart.ζ (stop, z) := by
  have e : chart.S t = chart.S stop :=
    (max_eq_right h).trans (max_eq_right norm_stop.le).symm
  unfold Memory.Chart.ζ Memory.Chart.Z
  dsimp only
  rw [e]

lemma rate_pos : 0 < finalRate := τ_final norm_stop.le ▸ chart.τ_pos _

lemma rate_big : ‖emissionTimescale‖⁻¹ ≤ finalRate := by
  rw [finalRate, ← one_div]
  exact div_le_div_of_nonneg_right chart.B_one (norm_nonneg _)

lemma collar : Time.radius < finalRate⁻¹ := by tfast

lemma slice_pd (v f) : TrigonometricField.pd v (slice f) = slice (TrigonometricField.pd v f) :=
  TrigonometricField.pd_pull _ _ _ _
    (fun x _ => by rw [shifter, dirDerivWithin_univ, fderiv_add_const, fderiv_fun_id]; rfl)

lemma slice_time (hf : Regular f) : TrigonometricField.Rate dtDir (fun _ => finalRate) (slice f) :=
  hf.time.carry _ (slice_pd _) fun _ hx => ⟨_, maps.mapsTo hx,
    (τ_final (slice_size hx.1)).symm, fun _ => slice_at hx.1 ..⟩

lemma slice_space (hf : Regular f) :
    TrigonometricField.Rate dzDir (fun x => chart.ζ (stop, x.2)) (slice f) :=
  hf.space.carry _ (slice_pd _) fun _ hx => ⟨_, maps.mapsTo hx,
    (ζ_final (slice_size hx.1) _).symm, fun _ => slice_at hx.1 ..⟩

def right : Native →L[𝓒] TrigonometricField
    (fullTime.prod zTile) := (Seeley.op (b := zTile)).comp slice

open Classical in
def extend (f : Native) (x : Space) : 𝓒 :=
  if x.1 ∈ win.tile.dom then f x else
    if start < x.1 then right f (x.1 - shift, x.2) else 0

lemma agree (ht : t ∈ win.tile.dom) (f : Native) (z) :
    extend f (t, z) = f (t, z) := ite_eq_left ht

lemma rig (x : Space) : RigOn (fun f => extend f x) univ := by
  unfold extend
  split
  · exact rigOn_cclm (TrigonometricField.evL _)
  split
  · exact rigOn_cclm ((TrigonometricField.evL _).comp right)
  · exact RigOn.const _

lemma star_extend (f : Native) (x) : extend (star f) x = star (extend f x) := by
  have eg : right (star f) = star (right f) := Seeley.op_star (slice f)
  unfold extend
  split
  · exact TrigonometricField.star_apply f x
  split
  · rw [eg, TrigonometricField.star_apply]
  · rw [star_zero]

lemma terminal (hf : Regular f) (hl : shift < t) (z) :
    extend f (t, z) = right f (t - shift, z) := by
  by_cases ht : t ∈ win.tile.dom
  · have hu := slice_inv ht hl
    rw [agree ht]
    exact (Seeley.op_agree finalRate rate_big collar (slice_time hf)
      hu (x := z) trivial |>.trans ((slice_at hu f z).trans (by rw [sub_add_cancel]))).symm
  rw [extend, ite_eq_right ht, ite_eq_left (start_lt.trans ((small_after size_shift).trans hl))]

lemma silent (hf : Regular f) (ht : ThroughLayer.Overlap t) (ht0 : t < 0) (z) :
    extend f (t, z) = 0 := by
  by_cases hu : t ∈ win.tile.dom
  · exact (agree hu f z).trans (hf.zero _ ⟨hu, trivial⟩ ht)
  have hl : t < shift := by
    refine lt_of_not_ge fun hc => ?_
    have h : seam (tick t) := by
      rw [seam, s_tick ht0, neg_neg]; exact ht
    exact norm_emissionTimescale_lt_Dawn.not_ge ((seam_big h).trans
      ((norm_s_tick ht0).trans_le (size_terminal hc ht0)))
  rw [extend, ite_eq_right hu, ite_eq_right (fun hs => hu (win.sub ⟨hs.le, (hl.trans shift_lt).le⟩))]

lemma initial (hf : Regular f) (ht : t < -Dawn) (z) : extend f (t, z) = 0 :=
  silent hf (ThroughLayer.Overlap.of_le ht.le)
    (ht.trans (neg_neg_of_pos (cpowN_pos _))) z

lemma cases_time (t : 𝓡) :
    t < -Dawn ∨ t ∈ Ioo start stop ∨ shift < t :=
  or_iff_not_imp_left.mpr fun h =>
    or_iff_not_imp_right.mpr fun g =>
      ⟨start_lt.trans_le (not_lt.mp h), (not_lt.mp g).trans_lt shift_lt⟩

lemma regular_extend (hf : Regular f) : AsymptoticField.Regular (extend f) := by
  have h1 : RegularOn (extend f) (Iio (-Dawn) ×ˢ univ) :=
    (RegularOn.const 0).congr (fun _ h => initial hf h.1 _)
  have h2 : RegularOn (extend f) (Ioo start stop ×ˢ univ) :=
    (f.reg.mono (prod_mono (Ioo_subset_Icc_self.trans win.sub) Subset.rfl)).congr
      (fun _ h => agree (win.sub (Ioo_subset_Icc_self h.1)) f _)
  have h3 : RegularOn (extend f) (Ioi shift ×ˢ univ) :=
    ((right f).reg.comp ((RegularOn.id.fst.sub (RegularOn.const shift)).prod RegularOn.id.snd)
      (fun _ _ => ⟨trivial, trivial⟩)).congr (fun _ h => terminal hf h.1 _)
  have o3 := (OpenRep.Ioi shift).prod (OpenRep.univ (X := 𝓡))
  have o2 := (OpenRep.Ioo start stop).prod (OpenRep.univ (X := 𝓡))
  apply (h1.union (h2.union h3 o2 o3) ((OpenRep.Iio _).prod .univ)
    (o2.union o3)).mono
  rintro ⟨t, z⟩ _
  rcases cases_time t with h | h | h
  · exact Or.inl ⟨h, trivial⟩
  · exact Or.inr (Or.inl ⟨h, trivial⟩)
  · exact Or.inr (Or.inr ⟨h, trivial⟩)

lemma cover (t : 𝓡) : t < -Dawn ∨ t ∈ win.tile.dom ∨ shift < t :=
  (cases_time t).imp_right (Or.imp_left (fun h => win.sub (Ioo_subset_Icc_self h)))

lemma back (hf : Regular f) (hb : Back f u A) (hu : u ∈ win.tile.dom)
    (ht : t < 0) (hlt : ‖u‖ ≤ ‖t‖) (z) :
    ‖extend f (t, z)‖ ≤ A := by
  rcases cover t with h | h | h
  · rw [initial hf h, norm_zero]
    exact hb.nonneg hu
  · rw [agree h]; exact hb t h hlt z
  rw [terminal hf h]
  refine Seeley.bound_op (slice f) trivial (fun v hv => ?_) _
  rw [slice_at hv]
  exact hb _ (slice_mem hv) (hlt.trans
    ((size_terminal h.le ht).trans (norm_time_ge (slice_mem hv)))) z

lemma jet_time (hf : Regular f) :
    ∃ A, ∀ t < 0, ∀ z,
      JetBound (testBall (chart.τ t)⁻¹) (fun u => extend f (u, z)) t A := by
  obtain ⟨a, ha⟩ := hf.time
  have h : TrigonometricField.Rate dtDir (fun _ => finalRate) (right f) :=
    Seeley.rate_time_op finalRate rate_big collar (slice_time hf)
  obtain ⟨b, hb⟩ := h
  refine ⟨max 0 (max a b), fun t ht z => ?_⟩
  rcases cover t with h | h | h
  · apply ((JetBound.const 0).mono (norm_zero.trans_le (le_max_left ..))).congr
    filter_upwards [gt_mem_nhds h] with u hu using initial hf hu z
  · have hx : (t, z) ∈ win.slab.dom := ⟨h, trivial⟩
    apply (((TrigonometricField.rateAt_left_iff_cjet (chart.τ_pos _) hx).mp (ha _ hx)).mono
      (le_max_of_le_right (le_max_left ..))).congr
    filter_upwards [win.tile.isOpen.mem_nhds h] with u hu using agree hu f z
  have hy : (t - shift, z) ∈ (fullTime.prod zTile).dom := ⟨trivial, trivial⟩
  have j := (TrigonometricField.rateAt_left_iff_cjet rate_pos hy).mp (hb _ hy)
  rw [τ_final (size_terminal h.le ht)]
  have jm : PositiveOrderJetBound (testBall finalRate⁻¹) (· - shift) t (testBall finalRate⁻¹) :=
    PositiveOrderJetBound.affine (.id _ _) (-shift) (norm_zero.trans_le (inv_pos.mpr rate_pos).le)
      (fun _ h => h)
  apply ((j.comp (f := (· - shift)) jm).mono (le_max_of_le_right (le_max_right ..))).congr
  filter_upwards [lt_mem_nhds h] with u hu using terminal hf hu z

lemma jet_space (hf : Regular f) :
    ∃ A, ∀ t < 0, ∀ z,
      JetBound (testBall (chart.ζ (t, z))⁻¹) (fun y => extend f (t, y)) z A := by
  obtain ⟨a, ha⟩ := hf.space
  have h : TrigonometricField.Rate dzDir (fun x => chart.ζ (stop, x.2)) (right f) :=
    Seeley.rate_op (ρ := fun z => chart.ζ (stop, z)) (slice_space hf)
  obtain ⟨b, hb⟩ := h
  refine ⟨max 0 (max a b), fun t ht z => ?_⟩
  rcases cover t with h | h | h
  · rw [funext (initial hf h)]
    exact (JetBound.const _).mono (norm_zero.trans_le (le_max_left ..))
  · rw [funext (agree h f)]
    have hx : (t, z) ∈ win.slab.dom := ⟨h, trivial⟩
    exact ((TrigonometricField.rateAt_right_iff_cjet (chart.ζ_pos _) hx).mp (ha _ hx)).mono
      (le_max_of_le_right (le_max_left ..))
  rw [funext (terminal hf h), ζ_final (size_terminal h.le ht)]
  have hy : (t - shift, z) ∈ (fullTime.prod zTile).dom := ⟨trivial, trivial⟩
  exact ((TrigonometricField.rateAt_right_iff_cjet (chart.ζ_pos _) hy).mp (hb _ hy)).mono
    (le_max_of_le_right (le_max_right ..))

end Reach

/-! ## Transfer to log time -/

def feed (f : Native) (x : Space) := Reach.extend f (-s x.1, x.2)

def logIn (f : Native) := TrigonometricField.build box (feed f)

lemma shrink {g : 𝓡 → 𝓡} {R} (hj : JetBound (testBall R) g t A) :
    PositiveOrderJetBound (testBall (R / chart.B)) g t (testBall (A / chart.B)) := by
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact hj.map.shrink_ball cap_pos cap_small.le

variable {r : 𝓡}

lemma map_s (hr : r ∈ logs) :
    PositiveOrderJetBound time.cap (fun r => -s r) r (testBall (chart.τ (-s r))⁻¹) := by
  have h := shrink (jet_s hr).neg
  rw [one_div] at h
  apply h.mono
  intro v hv
  rw [Memory.Chart.τ, inv_div, Memory.Chart.S, norm_neg]
  exact le_trans hv (div_le_div_of_nonneg_right (le_max_left ..) chart.B_pos.le)

lemma z_cap_subset (x) : zTile.cap ⊆ testBall (chart.ζ x)⁻¹ :=
  fun v hv => (chart.cap_dir win x (a := (0, v)) ⟨win.tile.zero_mem_cap, hv⟩).2

lemma fits_feed (hf : Regular f) : box.Fits (feed f) := by
  have hr : RegularOn (feed f) box.dom :=
    (Reach.regular_extend hf).after (((reg_s.comp RegularOn.id.fst
      (fun _ h => h.1)).neg).prod RegularOn.id.snd)
  obtain ⟨a, ha⟩ := Reach.jet_time hf
  obtain ⟨b, hb⟩ := Reach.jet_space hf
  refine Tile.Fits.of_separate (A := b) hr.ni ?_ ?_ ?_
  · intro z hz
    refine ⟨hr.holdRight hz, a, ?_⟩
    intro r h
    exact (ha _ (neg_neg_of_pos (s_pos h)) z).comp (x := r) (f := fun v => -s v) (map_s h)
  · intro r h
    refine ⟨hr.holdLeft h, b, ?_⟩
    intro z _
    exact (hb _ (neg_neg_of_pos (s_pos h)) z).mono_set (z_cap_subset _)
  · exact fun x h => (hb _ (neg_neg_of_pos (s_pos h.1)) x.2).norm

lemma logIn_val (hf : Regular f) (hr : r ∈ logs) (z) :
    logIn f (r, z) = Reach.extend f (-s r, z) :=
  TrigonometricField.build_apply (fits_feed hf) ⟨hr, trivial⟩

lemma rig_logIn : RigOn logIn {f | Regular f} := by
  apply TrigonometricField.rigOn_iff.mpr
  rintro ⟨r, z⟩ hx
  exact (Reach.rig (-s r, z)).of_univ.congr (fun _ hf => (logIn_val hf hx.1 z).symm)

lemma Regular.star (hf : Regular f) : Regular (star f) :=
  ⟨hf.time.star, hf.space.star,
    fun x hx h => by rw [TrigonometricField.star_apply, hf.zero _ hx h, star_zero]⟩

lemma star_logIn (hf : Regular f) : logIn (star f) = star (logIn f) := by
  ext ⟨r, z⟩ hx
  rw [TrigonometricField.star_apply, logIn_val hf.star hx.1, logIn_val hf hx.1, Reach.star_extend]

lemma map_tick (ht : t ∈ win.tile.dom) :
    PositiveOrderJetBound (testBall (chart.τ t)⁻¹) tick t time.cap := by
  have h0 : JetBound (testBall ‖t‖) (fun x : 𝓡 => -x) t ‖-t‖ :=
    (JetBound.id le_rfl (fun _ h => h)).neg.mono (norm_neg t).ge
  have hj : JetBound (testBall ‖t‖) tick t 1 :=
    ((cjet_clog (neg_pos.mpr (time_neg ht)).ne').comp_ball (x := t)
      (f := fun x => -x) h0).neg
  have h := shrink hj
  rw [one_div] at h
  rw [Memory.Chart.τ, chart_S ht, inv_div]
  exact h

lemma maps_out : Tile.Maps win.slab box (fun x => (tick x.1, x.2)) := by
  have h : Tile.Maps win.tile time tick := by
    apply Tile.Maps.of_cjetMap (fun _ _ => tick_mem _)
      (RegularOn.id.neg.clog (fun _ ht => (neg_pos.mpr (time_neg ht)).ne')).neg
    intro t ht
    exact (map_tick ht).mono_set (fun v hv =>
      (chart.cap_dir win (t, 0) (a := (v, 0)) ⟨hv, zTile.zero_mem_cap⟩).1)
  exact (h.comp Tile.Maps.fst (fun _ hu _ hv =>
    (IsUltrametricDist.norm_add_le_max ..).trans (max_le hu hv))).prodMk Tile.Maps.snd

def logOut := TrigonometricField.pull maps_out

lemma logOut_val (X : TrigonometricField box) (ht : t ∈ win.tile.dom) (z) :
    logOut X (t, z) = X (tick t, z) :=
  TrigonometricField.pull_apply maps_out X ⟨ht, trivial⟩

lemma time_logOut (X : TrigonometricField box) :
    TrigonometricField.Rate dtDir (fun x => chart.τ x.1) (logOut X) := by
  refine ⟨‖X‖, ?_⟩
  rintro ⟨t, z⟩ hx
  apply (TrigonometricField.rateAt_left_iff_cjet (chart.τ_pos _) hx).mpr
  have h : PositiveOrderJetBound (testBall (chart.τ t)⁻¹) (fun u => (tick u, z)) t box.cap :=
    (map_tick hx.1).prod (PositiveOrderJetBound.const _ zTile.zero_mem_cap)
  apply ((X.jet (x := (tick t, z)) ⟨tick_mem _, trivial⟩).comp
    (x := t) (f := fun u => (tick u, z)) h).congr
  filter_upwards [win.tile.isOpen.mem_nhds hx.1] with u hu using logOut_val X hu z

end Reach

/-- Desired spatial rates retimed. Use pseudolocal propagation across lag integrals. -/
def Wide (X : Field) : Prop :=
  ∃ A, ∀ r ∈ logs, ∀ z,
    JetBound (testBall (chart.ζ (-s r, z))⁻¹) (row X r) z A

variable {m : Mode} {r v z t : 𝓡} {f : Native} {X : Field}

lemma wide_in (hf : Regular f) : Wide (logIn f) := by
  obtain ⟨A, h⟩ := Reach.jet_space hf
  exact ⟨A, fun _ hr z => (h _ (neg_neg_of_pos (s_pos hr)) z).congr
    (Filter.Eventually.of_forall (logIn_val hf hr))⟩

lemma silent_in (hf : Regular f) : Silent (logIn f) :=
  fun _ hr h => funext fun z => (logIn_val hf hr z).trans
    (Reach.silent hf h (neg_neg_of_pos (s_pos hr)) z)

lemma wide_out (h : Wide X) : TrigonometricField.Rate dzDir chart.ζ (logOut X) := by
  obtain ⟨A, h⟩ := h
  refine ⟨A, ?_⟩
  rintro ⟨t, z⟩ hx
  apply (TrigonometricField.rateAt_right_iff_cjet (chart.ζ_pos _) hx).mpr
  have hj := h _ (tick_mem t) z
  rw [s_tick (time_neg hx.1), neg_neg] at hj
  exact hj.congr (Filter.Eventually.of_forall (logOut_val X hx.1))

lemma widens {y : 𝓡} (h : ‖s r‖ ≤ ‖s v‖) (hy : ‖y - z‖ < (chart.ζ (-s r, z))⁻¹) :
    (chart.ζ (-s r, z))⁻¹ ≤ (chart.ζ (-s v, y))⁻¹ := by
  have ht : ‖-s r - -s r‖ ≤ (chart.τ (-s r))⁻¹ := by
    rw [sub_self, norm_zero]
    exact (inv_pos.mpr (chart.τ_pos _)).le
  rw [← chart.ζ_stable (x' := (-s r, y)) ht hy.le,
    Memory.Chart.ζ, Memory.Chart.ζ, inv_div, inv_div]
  apply div_le_div_of_nonneg_right _ chart.B_pos.le
  unfold Memory.Chart.Z Memory.Chart.S
  dsimp only
  rw [norm_neg, norm_neg]
  exact max_le_max (max_le_max h le_rfl) le_rfl

lemma Kernel.wide (D : Kernel m) (h : Wide X) :
    Wide (D.op X) := by
  obtain ⟨A, h⟩ := h
  refine ⟨frame.width * max ‖X‖ A, fun r hr z => ?_⟩
  refine D.jet_space hr (inv_pos.mpr (chart.ζ_pos _)) (le_max_left ..)
    (fun b d hd hn y hy => ?_)
  exact ((h _ (sub_logs hr (lag_logs hd)) y).mono_set
    (fun _ hv => le_trans hv (widens (D.advance hr hd hn) hy))).mono (le_max_right ..)

lemma dawnFreq_pos : 0 < chart.B / ‖Dawn‖ :=
  div_pos chart.B_pos (zero_lt_one.trans dawn_big)

lemma seam_band (h : Wide X) (hr : r ∈ logs) (hs : ‖s r‖ = ‖Dawn‖) :
    FourierTransform.Band (row X r) (chart.B / ‖Dawn‖) := by
  obtain ⟨A, h⟩ := h
  refine ⟨A, fun z => (h _ hr z).mono_set (fun d hd => ?_)⟩
  have hz : ‖Dawn‖ ≤ chart.Z (-s r, z) :=
    ((norm_neg _).trans hs).symm.trans_le
      (le_max_of_le_left (le_max_left ..))
  have hd' : ‖d‖ ≤ 1 / (chart.B / ‖Dawn‖) :=
    (le_div_iff₀ dawnFreq_pos).mpr hd
  rw [one_div, inv_div] at hd'
  rw [Memory.Chart.ζ, inv_div]
  exact hd'.trans (div_le_div_of_nonneg_right hz chart.B_pos.le)

/-- Even the unstable inverse is causal on overlap, due to the low axial rate there. -/
lemma Pair.no_leak (P : Pair m) (h : Wide X) (hf : Silent X)
    (hr : r ∈ logs) (he : seam r) (hs : ‖s r‖ = ‖Dawn‖) :
    P.un.op X (r, z) = 0 := by
  erw [P.un.op_apply _ (x := (r, z)) ⟨hr, trivial⟩]
  apply Window.both_zero
  intro b d hd
  have hv := sub_logs hr (lag_logs hd)
  change cmul (P.un.sym b r d) (row X (r - d)) z = 0
  by_cases hn : P.un.sym b r d = 0
  · rw [hn, zero_cmul]; rfl
  cases b
  case past =>
    erw [hf hv (seam_anti hv (sub_le_self _ (past hd)) he), cmul_zero]; rfl
  have hs' : ‖s (r - d)‖ = ‖Dawn‖ := by
    refine (le_antisymm ?_ (P.un.advance hr hd hn)).trans hs
    exact AsymptoticField.norm_mono (s_pos hv).le
      (s_anti hr (le_sub_iff_add_le.mpr (add_le_of_nonpos_right (future hd))))
  exact congrFun (cmul_eq_zero_of_band (P.un.test hr (lag_logs hd))
    (regular_row X hv) (seam_band h hv hs') dawnFreq_pos
    (fun k hk => P.causal_low hr hd (m.seam_load hv hs' k hk))) z

/-! ## Changing back to original time -/

abbrev vel := TrigonometricField.pd (b := win.slab) dtDir

lemma tick_core (ht : t ∈ win.tile.dom) : tick t ∈ core := by
  refine ⟨tick_mem _, ?_⟩
  rw [norm_s_tick (time_neg ht)]
  exact (show 1 < ‖emissionTimescale‖ by tfast).trans_le (norm_time_ge ht)

set_option backward.isDefEq.respectTransparency false in
lemma z_logOut (X : Field) : TrigonometricField.pd dzDir
    (logOut X) = logOut (TrigonometricField.pd dzDir X) := by
  ext ⟨t, z⟩ hx
  have h : row (logOut X) t = row X (tick t) := funext (logOut_val X hx.1)
  rw [logOut_val _ hx.1]
  change row (TrigonometricField.pd dzDir (logOut X)) t z =
    row (TrigonometricField.pd dzDir X) (tick t) z
  erw [pd_space_row _ hx.1, pd_space_row X (tick_mem _), h]

lemma mom_logOut (X : Field) (n) : mom n (logOut X) = logOut (mom n X) :=
  inter_mom _ _ z_logOut _

lemma has_deriv {T : Tile Space} (g : TrigonometricField T) (hx : (t, z) ∈ T.dom) :
    HasDerivAt (fun u => g (u, z)) (TrigonometricField.pd dtDir g (t, z)) t := by
  exact g.along ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z)) hx

lemma dt_logOut (X : Field) (ht : t ∈ win.tile.dom) (z) :
    (-t) • vel (logOut X) (t, z) = dt X (tick t, z) := by
  have hn := (neg_pos.mpr (time_neg ht)).ne'
  have hd : HasDerivAt tick (-t)⁻¹ t := by
    simpa only [mul_neg_one, neg_neg] using!
      ((hasDerivAt_clog hn).comp t (hasDerivAt_neg t)).neg
  have h := (has_deriv X (t := tick t) (z := z) ⟨tick_mem _, trivial⟩).scomp t hd
  have e : vel (logOut X) (t, z) = (-t)⁻¹ • dt X (tick t, z) :=
    (has_deriv (logOut X) ⟨ht, trivial⟩).unique (h.congr_of_eventuallyEq (by
      filter_upwards [win.tile.isOpen.mem_nhds ht] with u hu using logOut_val X hu z))
  rw [e, smul_inv_smul₀ hn]

lemma dd_logOut (X : Field) (ht : t ∈ win.tile.dom) (z) :
    (t ^ 2) • vel (vel (logOut X)) (t, z) = dt (dt X) (tick t, z) + dt X (tick t, z) := by
  let Y := vel (logOut X)
  have hx : (t, z) ∈ win.slab.dom := ⟨ht, trivial⟩
  have h := (hasDerivAt_neg t).smul (has_deriv Y hx)
  have e := (has_deriv (logOut (dt X)) hx).unique (h.congr_of_eventuallyEq (by
    filter_upwards [win.tile.isOpen.mem_nhds ht] with u hu
    exact (logOut_val _ hu z).trans (dt_logOut X hu z).symm))
  rw [← dt_logOut _ ht, ← dt_logOut _ ht, e]
  rw [smul_add, neg_one_smul, smul_neg, smul_smul, neg_mul_neg, ← sq,
    ← sub_eq_add_neg]
  exact (sub_add_cancel _ ((-t) • Y (t, z))).symm

/-! ## Native equation -/

def waveTime : Native := (FocusingFixedPoint.clock (fun t => t ^ 2)) 0

lemma waveProfile : Profile (fun t => t ^ 2) (fun t => ‖t‖ ^ 2) where
  reg := RegularOn.id.pow 2
  bounded := ⟨_, fun _ ht => pow_le_pow_left₀ (norm_nonneg _) (norm_time_le ht) _⟩
  jet _ _ := (JetBound.id le_rfl (fun _ h => h)).pow 2

lemma waveTime_val (ht : t ∈ win.tile.dom) (z) : waveTime (t, z) = (t : 𝓒) ^ 2 := by
  rw [← map_pow]
  exact waveProfile.val ⟨ht, trivial⟩

namespace Mode

variable (m : Mode)

def beta : Native := (m.c : 𝓒) • (waveTime * stiffness 0)

lemma beta_val (ht : t ∈ win.tile.dom) (z) :
    m.beta (t, z) = (m.R (tick t) : 𝓒) ^ 2 := by
  have hx : (t, z) ∈ win.slab.dom := ⟨ht, trivial⟩
  rw [← map_pow, m.R_sq (tick_mem _), s_tick (time_neg ht), neg_neg, neg_sq,
    map_mul, map_mul, map_pow, beta, TrigonometricField.smul_apply, TrigonometricField.mul_apply,
    waveTime_val ht, stiffness_apply hx, smul_eq_mul, mul_left_comm]

/-- Normalized column operator and the feedback needed on account of
the tiny spectral mass. -/
def lhs : Native →L[𝓒] Native :=
  waveTime • vel.comp vel - m.beta • mom (m.n + m.n)

def feedback : Native := (gap : 𝓒) ^ 2 • m.beta

lemma lhs_apply (f) :
    m.lhs f = waveTime * vel (vel f) - m.beta * mom (m.n + m.n) f := rfl

/-- Value and the two types of regularity gain at one point. -/
structure Paid (t z : 𝓡) (A : ℝ) (f : Native) : Prop where
  val : ‖f (t, z)‖ ≤ A
  speed : ‖t‖ * ‖vel f (t, z)‖ ≤ A
  space : ‖m.beta (t, z)‖ * ‖mom (m.n + m.n) f (t, z)‖ ≤ A

end Mode

namespace Pair

variable (P : Pair m)

/-- Native solve still with the mass gap. -/
def stent (f : Native) : Native := logOut (P.solve (logIn f))

lemma rig_stent : RigOn P.stent {f | Regular f} :=
  (rig_logIn.cmap _).cmap _

lemma solve_star (X : Field) : P.solve (star X) = star (P.solve X) := by
  have e (D : Kernel m) (X : Field) : D.op (star X) = star (D.op X) :=
    D.op_star D.toDuhamel (fun _ _ _ _ _ _ => D.star_sym ..) X
  change P.un.op (P.st.op (star X)) = _
  rw [e]
  exact e P.un _

lemma stent_star (hf : Regular f) : P.stent (star f) = star (P.stent f) := by
  rw [stent, star_logIn hf, P.solve_star]
  rfl

lemma regular_stent (hf : Regular f) : Regular (P.stent f) where
  time := time_logOut _
  space := wide_out (P.un.wide (P.st.wide (wide_in hf)))
  zero := by
    rintro ⟨t, z⟩ hx h
    have he : seam (tick t) := by
      rw [seam, s_tick (time_neg hx.1), neg_neg]; exact h
    have hs : ‖s (tick t)‖ = ‖Dawn‖ :=
      le_antisymm ((norm_s_tick (time_neg hx.1)).trans_le (norm_time_le hx.1))
        (seam_big he)
    rw [stent, logOut_val _ hx.1]
    exact P.no_leak (P.st.wide (wide_in hf)) (P.silent_st (silent_in hf))
      (tick_mem _) he hs

lemma paid_stent {A} (hf : Regular f) (hb : Back f t A)
    (ht : t ∈ win.tile.dom) (z) : m.Paid t z A (P.stent f) := by
  have hr := tick_core ht
  have hg : Budget (logIn f) (tick t) A := by
    intro v hv h y
    rw [logIn_val hf hv]
    apply Reach.back hf hb ht (neg_neg_of_pos (s_pos hv))
    rw [norm_neg, ← norm_s_tick (time_neg ht)]
    exact h
  unfold stent
  constructor
  · rw [logOut_val _ ht]
    exact P.bound hr.1 hg z
  · rw [← norm_neg t, ← norm_smul, dt_logOut _ ht]
    exact P.bound_dt hr (silent_in hf) hg z
  · rw [m.beta_val ht, norm_pow, norm_algebraMap', mom_logOut, logOut_val _ ht]
    exact P.bound_mom hr.1 hg z

lemma lhs_stent (hf : Regular f) :
    m.lhs (P.stent f) = f + m.feedback * P.stent f := by
  ext ⟨t, z⟩ hx
  have hd := dd_logOut (P.solve (logIn f)) hx.1 z
  rw [Algebra.smul_def, map_pow,
    P.equation (silent_in hf) (tick_core hx.1),
    logIn_val hf (tick_mem t), s_tick (time_neg hx.1), neg_neg,
    Reach.agree hx.1] at hd
  rw [m.lhs_apply, stent, TrigonometricField.sub_apply, TrigonometricField.add_apply,
    TrigonometricField.mul_apply, TrigonometricField.mul_apply, TrigonometricField.mul_apply,
    Mode.feedback, TrigonometricField.smul_apply, smul_eq_mul,
    m.beta_val hx.1, waveTime_val hx.1, hd,
    mom_logOut, logOut_val _ hx.1, logOut_val _ hx.1]
  ring

end Pair

end HarmonicTransfer.Wall.Heat.Pre

end

end OAI.MathematicalPhysics.NavierStokes
