module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath.GasPack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolvePaceField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Integrals
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin.CalcSphereMode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Squares
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive

/-!
# The pitch of a launch: norms, modes and packing

A mode of index m costs O(mᵏ) in Hᵏ at unit L² input (`Pitch.bound`).
We want this bound also for launch amplitudes synthesized from those
modes, and we want to measure them in Gear (dyadic Sobolev on the
packed gas). So here we bridge between local L² (`Squares`) and the
other norms of the high-harmonic argument:
* sphere vs annulus;
* Gear vs local estimates for CSS fields;
* packing/unpacking gas bounds.

See `Launch` for the synthesis step and `Sound` for trace estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped Accelerate FastAdditive

/-! ## Annulus and area -/

section area

variable {d : ℕ} {E : Type} [NormedAddCommGroup E]
  {f : ℋ (X d → E)} {r : ℋ ℝ}

-- Keep the power in the endpoint for defeq with DSS.periodIntegral.

def ann (d : ℕ) := {x : X d | len x ∈ Set.Ico (1:ℝ) (2^1)}
def annC (d : ℕ) := {x : X d | len x ∈ Set.Icc (1:ℝ) 2}
def annVol (d : ℕ) := volume.restrict (ann d)

lemma ann_compact : IsCompact (annC d) :=
  (isCompact_len_le d 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_len) (fun _ h => h.2)

lemma ann_ne {x} (h : x ∈ annC d) : x ≠ 0 :=
  len_pos.mp (lt_of_lt_of_le zero_lt_one h.1)

lemma ann_ae : ∀ᵐ x ∂(annVol d), x ∈ annC d :=
  (ae_restrict_mem (measurableSet_Ico.preimage continuous_len.measurable)).mono
    fun _ h => ⟨h.1, by simpa using h.2.le⟩

lemma ann_cv : ∀ᶠ z in lProbe (annVol d), ∃ x ≠ 0, Cv z.x x := by
  filter_upwards [LProbe.ae (Ev.all ann_ae)] with z h
  obtain ⟨x, m, c⟩ := exists_cv_mem ann_compact h
  exact ⟨x, ann_ne m, c⟩

lemma ann_square (q : ∀ x, x ≠ 0 → LSq f x r) : ordinary.LTwo (annVol d) f r :=
  LSq.cover Measure.restrict_le_self ann_compact ann_ae fun x h => q x (ann_ne h)

lemma ann_local (q : ordinary.LTwo (annVol d) f r)
    (c : Ev (∀ t : ℝ, 0 < t → ∀ x, f (t • x) = f x))
    {x} (hx : x ≠ 0) : LSq f x r := by
  let t := 1.5 / len x
  have ht : 0 < t := div_pos (by norm_num) (len_pos.mpr hx)
  have e : len (t • x) = 1.5 := by
    rw [len_smul, abs_of_pos ht, div_mul_cancel₀ _ (len_pos.mpr hx).ne']
  have m : ann d ∈ 𝓝 (t • x) :=
    continuous_len.continuousAt (Ico_mem_nhds (by rw [e]; norm_num) (by rw [e]; norm_num))
  have z : LSq f (t • x) r := Eventually.filter_mono (here_le m) q
  have p := reprobe_chart (x := x) (fun x => t • x) (fun x => t⁻¹ • x) rfl
    (by unfold CAt; fun_prop) (by unfold CAt; fun_prop)
    (Eventually.of_forall fun _ => inv_smul_smul₀ ht.ne' _)
  exact (z.pull p).congr fun _ _ => c.mono fun g => g t ht _

lemma ann_map (hd : 0 < d) : ∃ b : ENNReal, b ≠ ⊤ ∧ b ≠ 0 ∧
    (annVol d).map ang = b • area d := by
  let S := Set.Ico (1:ℝ) 2
  let b := radVol d S
  have e : b = radVol d (Set.Iio 2) - radVol d (Set.Iio 1) := by
    have : S = Set.Iio 2 \ Set.Iio 1 := by ext; simp [S]
    rw [show b = _ from congrArg (radVol d) this]
    exact measure_sdiff (Set.Iio_subset_Iio (by norm_num)) measurableSet_Iio.nullMeasurableSet
      (by rw [radVol_Iio hd (by norm_num)]; exact ENNReal.ofReal_ne_top)
  rw [radVol_Iio hd (by norm_num), radVol_Iio hd (by norm_num)] at e
  refine ⟨b, by rw [e]; finiteness, ?_, ?_⟩
  · rw [e]
    exact (tsub_pos_of_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      ((div_lt_div_iff_of_pos_right (by positivity)).mpr
        (pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne')))).ne'
  let P (x : X d) := (len x, ang x)
  have m := (measurePreserving_polar hd).restrict_preimage
    (show MeasurableSet (S ×ˢ Set.univ) from measurableSet_Ico.prod MeasurableSet.univ)
  have ep : P ⁻¹' (S ×ˢ Set.univ) = ann d := by ext; simp [P, S, ann]
  rw [ep, ← Measure.prod_restrict, Measure.restrict_univ] at m
  change (volume.restrict (ann d)).map (Prod.snd ∘ P) = _
  rw [← Measure.map_map measurable_snd m.measurable, m.map_eq, Measure.map_snd_prod]
  simp [b]

lemma along (hd : 0 < d) (q : ordinary.LTwo (area d) f r) :
    ordinary.LTwo (annVol d) (fun y => f (ang y)) r := by
  obtain ⟨_, hb, -, e⟩ := ann_map hd
  exact (LProbe.tendsto_map hb (Ev.all ⟨measurable_ang, e.le⟩)).eventually q

lemma area_cost (hd : 0 < d) {u : ℋ (X d → ℝ)}
    (q : ordinary.OneProbe (annVol d) (fun x => u (ang x)) r) :
    ordinary.Dom (∫ x, u x ∂area d) r := by
  obtain ⟨b, hb, b0, e⟩ := ann_map hd
  apply (q.integral.const_mul b.toReal⁻¹).mono_left
  evt []
  by_cases h : Integrable u (area d)
  · have m := (h.smul_measure hb).1
    rw [← e] at m
    rw [← integral_map measurable_ang.aemeasurable m, e, integral_smul_measure, smul_eq_mul,
      inv_mul_cancel_left₀ (ENNReal.toReal_ne_zero.mpr ⟨b0, hb⟩)]
  · rw [integral_undef h, norm_zero]
    exact norm_nonneg _

end area

/-! ## Comparison with the dyadic norms

`MeasureGear.local_of_gear`, `MeasureGear.gear_of_local`:
for a regular CSS field, Gear bounds of natural order are
equivalent to the corresponding local bounds off zero (on
the Gear side we want a nonnegative cost). At order zero use
`DSS.periodIntegral_norm_sq`: we can measure on a single annulus
with the positive continuous density. Higher orders follow by
recursing with r∂.
-/

namespace MeasureGear

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {f : ℋ (X d → E)} {r : ℋ ℝ}

lemma local_of_gear0 (css : Ev (Gear.CSS f)) (q : Gear.O 1 0 f r) :
    ∀ x, x ≠ 0 → LSq f x r := by
  obtain ⟨C, -, h⟩ := DSS.periodIntegral_norm_sq d E
  let a : ℋ (X d → ℝ) := fun x => (len x ^ d)⁻¹ * ‖f x‖^2
  have nn [Cur] x : 0 ≤ a x := mul_nonneg (inv_nonneg.mpr (pow_nonneg (len_nonneg x) _)) (sq_nonneg _)
  have m : ordinary.OneProbe (annVol d) a (r^2) := by
    refine .of_nonneg (Ev.all nn) (q.has.mono fun h =>
      DSS.period_integrable 1 (fun x hx => (h.2.cont x hx).norm.pow 2)) ?_
    refine ((q.norm_dom.pow 2).const_mul C).mono_left ?_
    evt [q.has] with g
    rw [Real.norm_of_nonneg (integral_nonneg nn)]
    exact (h g.2).2.trans (le_abs_self _)
  refine fun x hx => ann_local ?_ (css.mono fun c t ht => congrFun (c t ht)) hx
  rw [Gauge.lTwo_iff_sq]
  filter_upwards [m, ann_cv] with z p ⟨y, hy, c⟩
  have v := ((c.post (continuous_len.continuousAt.pow d)).dom.mul p)
  simp only [one_mul] at v
  apply v.congr
  evt [c.ev (eventually_ne_nhds hy)] with hz
  exact mul_inv_cancel_left₀ (pow_ne_zero _ (len_pos.mpr hz).ne') _

lemma gear0_of_local (reg : Ev (Gear.Has 1 0 f)) (nn : Ev (0 ≤ r))
    (l : ∀ x, x ≠ 0 → LSq f x r) : Gear.O 1 0 f r := by
  obtain ⟨C, -, h⟩ := DSS.periodIntegral_norm_sq d E
  have m : ordinary.OneProbe (annVol d) (fun x => (len x ^ d)⁻¹ * ‖f x‖^2) (r^2) := by
    filter_upwards [Gauge.lTwo_iff_sq.mp (ann_square l), ann_cv] with z p ⟨x, hx, c⟩
    simpa using c.post ((continuous_len.continuousAt.pow d).inv₀ (pow_ne_zero _ (len_pos.mpr hx).ne'))
      |>.dom |>.mul p
  refine (Gear.big_norm reg).dom (Gauge.probe_dom_of_sq ((m.integral.const_mul C).mono_left ?_)) nn
  evt [reg]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (h reg.2).1.trans (le_abs_self _)

variable {n : ℕ}

structure Regular (n : ℕ) (f : X d → E) : Prop where
  c : Gear.C n f
  css : Gear.CSS f

lemma Regular.has {f : X d → E} (h : Regular n f) : Gear.Has 1 n f :=
  h.c.has h.css.periodic

lemma Regular.lower {f : X d → E} {m} (h : Regular n f) (l : m ≤ n) :
    Regular m f := ⟨h.c.lower (by exact_mod_cast l), h.css⟩

lemma Regular.one {f : X d → E} (h : Regular (n+1) f) : COn 1 f {0}ᶜ :=
  fun x hx => (h.c.2 x hx).lower (by exact_mod_cast (Nat.succ_pos n))

private lemma Regular.rpd {f : X d → E} (h : Regular (n+1) f) (i) : Regular n (DSS.rpd i f) := by
  refine ⟨⟨DSS.rpd_zero .., fun x hx =>
    (contDiffAt_len hx).smul ((h.c.2 x hx).pd i (by simp))⟩, ?_⟩
  intro t p
  have e : (fun x => f (t • x)) = f := h.css t p
  exact (DSS.rpd_dilate h.one i p).symm.trans (by rw [e])

lemma Regular.near {x} (hx : x ≠ 0) (c : Ev (Regular n f))
    (y : ℋ (X d)) (cy : Cv y x) : Ev (CAt n f y) := by
  evt [c, cy.ev (eventually_ne_nhds hx)] with c h
  exact c.c.2 _ h

lemma local_of_gear (c : Ev (Regular n f)) (q : Gear.O 1 n f r) (x) (hx : x ≠ 0) :
    LSqJet n f x r := by
  induction n generalizing f with
  | zero =>
      apply LSqJet.start (by simpa using Regular.near hx c)
      exact local_of_gear0 (c.mono Regular.css) (by simpa using q) _ hx
  | succ n ih =>
      refine LSqJet.step (Regular.near hx c)
        (local_of_gear0 (c.mono Regular.css) (q.lower (by positivity)) _ hx)
        (fun i => ?_)
      have g : Gear.O 1 n (DSS.rpd i f) r := by
        simpa using q.rpd (c.mono Regular.one) i
      have d := ih (c.mono fun c => c.rpd i) g
      refine (d.smul ((contDiffAt_len hx).inv (len_pos.mpr hx).ne')).congr ?_
      intro y cy
      evt [cy.ev (eventually_ne_nhds hx)] with h
      exact inv_smul_smul₀ (len_pos.mpr h).ne' _

private lemma step (c : Ev (Regular (n+1) f))
    (q : Gear.O 1 n f r) (p : ∀ i, Gear.O 1 n (DSS.rpd i f) r) :
    Gear.O 1 (n+1) f r := by
  obtain ⟨C, hc, h⟩ := DSS.bd_of_rpd d E n
  choose B hb p using p
  obtain ⟨b, hh⟩ := (Set.finite_range B).bddAbove
  have nn := q.nn
  obtain ⟨a, ha, q⟩ := q
  refine ⟨C * max a b, mul_pos hc (ha.trans_le (le_max_left ..)), ?_⟩
  evt [c, q, nn, eventually_all.mpr p] with c q nn p
  rw [mul_assoc]
  refine Gear.Level.of_dyadic c.c.1 (h
    (q.dyadic.mono (mul_le_mul_of_nonneg_right (le_max_left ..) nn))
    c.one (fun i => (p i).dyadic.mono (mul_le_mul_of_nonneg_right ?_ nn)))
  exact (hh (Set.mem_range_self i)).trans (le_max_right ..)

lemma gear_of_local (c : Ev (Regular n f)) (nn : Ev (0 ≤ r))
    (l : ∀ x, x ≠ 0 → LSqJet n f x r) : Gear.O 1 n f r := by
  induction n generalizing f with
  | zero =>
      simp only [Nat.cast_zero]
      exact gear0_of_local (by simpa using c.mono Regular.has) nn fun x hx => (l x hx).base
  | succ n ih =>
      rw [Nat.cast_succ]
      exact step c (ih (c.mono fun h => h.lower (by omega)) (fun x hx => (l x hx).lower (by omega)))
        (fun i => ih (c.mono fun h => h.rpd i)
          (fun x hx => ((l x hx).pd i).smul (contDiffAt_len hx)))

end MeasureGear

/-! ## Angular mode derivative estimates

At order zero, use radiality and the L² bound on the sphere.
For the inductive step, the spin Casimir controls L² of
`Spin.derive` in terms of L² of the mode with linear loss
in mode number. Now `Spin.derive` maps modes to modes.
Rotations span off the radial direction; radial derivative is zero.
-/

namespace Pitch

open Spin

variable {f : X 3 → X 4} {m : ℕ}

def strength (f : X 3 → X 4) := ∫ x, len (f x)^2 ∂area 3

lemma nonneg (f) : 0 ≤ strength f := integral_nonneg fun _ => sq_nonneg _

lemma step (h : Mode m f) (hm : 1 ≤ m) (j)
    {r : ℝ} (b : strength f ≤ r^2) :
    strength (derive j f) ≤ (2*m*r)^2 := by
  have a : angEig 3 m ≤ (2*m)^2 := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    unfold angEig
    push_cast
    nlinarith only [this]
  rw [mul_pow]
  exact (h.derive_energy_le j).trans (mul_le_mul a b (nonneg f) (sq_nonneg _))

lemma rotate_pd (h : Mode m f) {x} (hx : x ≠ 0) (j) :
    pd j f x = (len x ^ 2)⁻¹ • ∑ i, x i • rot i j f x := by
  have z : fderiv ℝ f x x = 0 :=
    radial_zero (fun t ht => by rw [← h.radial (t • x), ang_smul ht, h.radial])
  rw [sum_rot, z, smul_zero, sub_zero, ← len_sq_dot,
    inv_smul_smul₀ (pow_ne_zero _ (len_pos.mpr hx).ne')]

variable {w : ℋ (X 3 → X 4)} {k : ℋ ℕ} {n : ℕ} {x : X 3} {r : ℋ ℝ}

lemma via_rotation (h : Ev (Mode k w)) (hx : x ≠ 0)
    (q : LSqJet n w x r)
    (p : ∀ i, LSqJet n (derive i w) x r) :
    LSqJet (n+1) w x r := by
  have v i := q.post (contDiffAt_const (c := rotVecL (nextAxis i).succ (prevAxis i).succ))
  have next i : LSqJet n (rot (nextAxis i) (prevAxis i) w) x r := by
    refine ((p i).add (v i)).congr ?_
    intro y cy
    evt [h, cy.ev (eventually_ne_nhds hx)] with h hy
    rw [Pi.add_apply, derive_eq _ ((h.smooth hy).diff (by simp)), rotVecL_apply, sub_add_cancel]
  have all (i j) : LSqJet n (rot i j w) x r := by
    rcases (show ∀ i j, i = j ∨ (∃ k, i = nextAxis k ∧ j = prevAxis k) ∨
      (∃ k, j = nextAxis k ∧ i = prevAxis k) by decide) i j with rfl|⟨l, rfl, rfl⟩|⟨l, rfl, rfl⟩
    · exact LSqJet.zero.congr (fun _ _ => Ev.all (by simp [rot]))
    · exact next l
    · refine ((next l).smul (contDiffAt_const (c := (-1:ℝ)))).congr ?_
      intro y _
      evt []
      rw [neg_one_smul, rot_swap (nextAxis l) (prevAxis l)]
  refine LSqJet.step (fun y cy => ?_) q.base (fun j => ?_)
  · evt [h, cy.ev (eventually_ne_nhds hx)] with h hy
    exact (h.smooth hy).lower le_top
  have t : LSqJet n (fun y => ∑ i, y i • rot i j w y) x r :=
    LSqJet.sum (fun i _ => (all i j).smul (by unfold CAt; fun_prop))
  refine (t.smul (((contDiffAt_len hx).pow 2).inv
    (pow_ne_zero _ (len_pos.mpr hx).ne'))).congr ?_
  intro y cy
  evt [h, cy.ev (eventually_ne_nhds hx)] with h hy
  exact (rotate_pd h hy j).symm

lemma bound_area (c : Ev (ContinuousOn w (shell 3))) (b : Ev (strength w ≤ r^2)) :
    ordinary.LTwo (area 3) w r := by
  have p : ordinary.OneProbe (area 3) (fun x => len (w x)^2) (r^2) := by
    apply Gauge.OneProbe.of_nonneg (Ev.all fun _ => sq_nonneg _)
      (c.mono fun h => integrable_area ((continuous_len.comp_continuousOn h).pow 2))
    refine .of_le ?_
    evt [b]
    change ‖strength w‖ ≤ _
    rw [Real.norm_of_nonneg (nonneg w)]
    exact b.trans (le_abs_self _)
  rw [Gauge.lTwo_iff_sq]
  filter_upwards [p] with z h
  refine h.mono_left (Ev.all ?_)
  intro
  simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le_len (w z.x)) 2

lemma bound_zero (c : Ev (Spin.IsField w ∧ ∀ x, x ≠ 0 → CAt ⊤ w x))
    (b : Ev (strength w ≤ r^2)) (hx : x ≠ 0) : LSqJet 0 w x r := by
  apply LSqJet.start
  · intro y cy
    evt [c, cy.ev (eventually_ne_nhds hx)] with c hy
    exact (c.2 _ hy).lower le_top
  have q := bound_area (c.mono fun g _ h =>
    (g.2 _ (ne_zero_of_mem_shell h)).continuousAt.continuousWithinAt) b
  exact (ann_local (along (by decide) q)
    (Ev.all fun t ht y => by rw [ang_smul ht]) hx).congr fun y _ => c.mono fun g => g.1.radial y

/-- Frequency cost for local bulk derivatives. -/
lemma bound (n : ℕ) (h : Ev (Mode k w)) (hk : Ev (1 ≤ k))
    (b : Ev (strength w ≤ r^2)) (hx : x ≠ 0) :
    LSqJet n w x ((k:ℝ)^n*r) := by
  induction n generalizing w r with
  | zero =>
      simp only [pow_zero, one_mul]
      exact bound_zero (h.mono fun p => ⟨p.toIsField, fun _ => p.smooth⟩) b hx
  | succ n ih =>
      refine via_rotation h hx ((ih h b).relax (.of_le ?_)) ?_
      · evt [hk]
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by exact_mod_cast hk) (by omega)) (abs_nonneg _)
      intro i
      have e : Ev (strength (derive i w) ≤ (2*k*r)^2) := by
        evt [h, hk, b]; exact step h hk i b
      refine (ih (h.mono fun p => p.derive i) e).relax
        ((Gauge.Dom.refl.const_mul 2).congr ?_)
      evt []
      rw [pow_succ]
      ring

end Pitch

/-! ## Packing charts -/

namespace Parcel

open Red Red.Sheath Function Module

variable {d : ℕ}

lemma dim : finrank ℝ (X (d+3)) = finrank ℝ (X d × X 3) := by simp [X]

lemma pack_css {b : X d → X 3 → ℝ} (h : ∀ t : ℝ, 0 < t → ∀ x, b (t • x) = b x) :
    Gear.CSS (pack b) := by
  intro t ht
  exact (pack_scale (b := b) t ht).symm.trans (by simp [h t ht])

variable {r : ℋ ℝ}

lemma ok_pack {k : ℕ} {b : ℋ (X d → X 3 → ℝ)}
    (l : ∀ x p, x ≠ 0 → p ≠ 0 → LSqJet k (uncurry b) (x, p) r)
    {y} (hy : y ≠ 0) : LSqJet k (pack b) y r := by
  by_cases h : y ∈ strip
  · have hx := spac_ne h hy
    have hp := mom_ne h hy
    have c : CAt k (fun z => window (Sheath.rad z)) y :=
      (window_adaptor.rad_reg y hy).lower le_top
    exact ((l _ _ hx hp).pull (x := y) (p := unfurl) (unfurl_reg hx) <|
      reprobe_chart unfurl furl dim (unfurl_reg hx) (furl_reg hx)
        ((spac_reg (n := 0)).continuous.continuousAt.eventually
          (eventually_ne_nhds hx) |>.mono (fun _ => furl_unfurl))).smul c
  refine LSqJet.zero.congr fun z cz => ?_
  evt [cz.ev (isClosed_strip.isOpen_compl.mem_nhds h)] with hz
  exact (off_strip b hz).eq_of_nhds.symm

lemma launch_bound {k : ℕ} {b : ℋ GasDir}
    (reg : Ev (Gear.C k b ∧ Gear.CSS b))
    (l : ∀ x p, x ≠ 0 → p ≠ 0 → LSqJet k (uncurry b) (x, p) r)
    (nn : Ev (0 ≤ r)) : Gear.O 1 k b r := by
  have s : Ev (MeasureGear.Regular k (pack b)) := by
    evt [reg]
    exact ⟨⟨pack_origin _, reg.1.2⟩, pack_css (fun t ht => congrFun (reg.2 t ht))⟩
  obtain ⟨M, hM, w⟩ := MeasureGear.gear_of_local s nn (fun _ => ok_pack l)
  refine ⟨M, hM, ?_⟩
  evt [w, reg]
  exact ⟨⟨reg.1.1, w.1.2⟩, w.2⟩

lemma unpack_live {b : ℋ Br} (l : ∀ y, y ≠ 0 → LSq (pack b) y r)
    {x p} (hx : x ≠ 0) (w : window (len p) ≠ 0) :
    LSq (uncurry b) (x, p) r := by
  have bnd : LSq (fun z => pack b (furl z)) (x, p) r :=
    (l _ (furl_ne hx)).pull <| reprobe_chart furl unfurl dim.symm (furl_reg hx)
      (unfurl_reg (by rw [spac_furl]; exact hx))
      ((continuousAt_fst.eventually (eventually_ne_nhds hx)).mono fun _ => unfurl_furl)
  filter_upwards [bnd, here_cv] with z d cz
  have cv := (Cv.post cz.snd_nhds continuous_len.continuousAt).post
    window_spec.1.continuous.continuousAt
  have h := (Cv.dom (cv.inv₀ w)).mul d
  simp only [one_mul] at h
  apply h.congr
  evt [Cv.ev cz.fst_nhds (eventually_ne_nhds hx), cv.ev (eventually_ne_nhds w)] with zx zp
  rw [pack_eq, spac_furl, mom_furl zx, inv_mul_cancel_left₀ zp]
  rfl

lemma unpack_cost {b : ℋ Br} (css : Ev (Gear.CSS b)) (q : Gear.O 1 0 b r)
    {x p} (hx : x ≠ 0) (hp : p ≠ 0) : LSq (uncurry b) (x, p) r := by
  have cp : Ev (Gear.CSS (pack b)) :=
    css.mono fun c => pack_css (fun t ht => congrFun (c t ht))
  obtain ⟨M, hM, s⟩ := q
  have qb : Gear.O 1 0 (pack b) r :=
    ⟨M, hM, s.mono fun h => ⟨⟨pack_origin _, h.1.2⟩, h.2⟩⟩
  obtain ⟨t, ht, wt⟩ := exists_window
  let a := t / len p
  have ha : 0 < a := div_pos (zero_lt_one.trans ht) (len_pos.mpr hp)
  have v : LSq (uncurry b) (x, a • p) r := by
    apply unpack_live (MeasureGear.local_of_gear0 cp qb) hx
    rwa [len_smul, abs_of_pos ha, div_mul_cancel₀ _ (len_pos.mpr hp).ne']
  have t := reprobe_chart (x := (x, p)) (fun z => (z.1, a • z.2)) (fun z => (z.1, a⁻¹ • z.2)) rfl
    (by unfold CAt; fun_prop) (by unfold CAt; fun_prop)
    (Eventually.of_forall fun z => by rw [inv_smul_smul₀ ha.ne'])
  filter_upwards [t.eventually v] with z d
  refine (d.const_mul (a ^ 4)).congr ?_
  evt [s]
  have rb : RepGas 4 b := s.1.1
  rw [uncurry, rb.hom _ _ _ ha, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ ha.ne')]
  rfl

end Parcel

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp
