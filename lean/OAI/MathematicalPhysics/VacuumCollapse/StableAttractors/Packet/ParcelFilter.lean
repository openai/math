module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelSampling
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelModes

/-!
# Axial multipliers on profiles

Longitudinal filtering (`filterAt`) preserves `Packed` with the same
amplitude, assuming a kernel room condition (`Fit`: the kernel needs
asymptotically less room than the parcel's width).

* Analyze the kernel using discrete Fourier analysis, in particular
  spectral decay of the smooth compact multiplier.
* Bound the envelope by convolution: shift the envelope of the
  synthesize-analyze reconstruction. Its tail is handled similarly.
  Here the narrow condition isn't needed, and we obtain control of
  the output Fourier coefficients. This generality is useful for
  initial frequency separation (`Letters`).
* Then if the input is narrow so is the output.
* In particular this works for all (localized) half-integer powers of
  normalized negative axial frequency (`fit_rad`).

Also some lemmas on comoving time derivatives of Fourier coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology

open Ep (K H)

open Net Gauge Parcel

namespace PO

variable [Epoch]

/-! ## Longitudinal kernel -/

section

variable [Cur]

theorem marginal (g : ℤ → ℂ) :
    ∑ k ∈ keys, g (k 0) = (∑ j ∈ line, g j) * (line.card : ℂ)^2 := by
  simpa [Fin.prod_univ_three, keys, sq, mul_assoc] using
    (Finset.prod_univ_sum (fun _ : Fin 3 => line)
      (fun i j => if i = 0 then g j else 1)).symm

def axial (j : ℤ) : Key := fun i => if i = 0 then j else 0

theorem axial_mem {j : ℤ} (h : j ∈ line) : axial j ∈ keys := by
  apply (key_mem _).2; intro i
  unfold axial
  split
  · exact h
  · exact (line_mem 0).2 (by simp [m_pos.le])

omit [Epoch] [Cur] in
theorem axial_eq {j k : ℤ} : axial j = axial k ↔ j = k :=
  ⟨fun h => congrFun h 0, congrArg axial⟩

theorem axial_plane (j : ℤ) (k : Key) :
    plane (axial j) (loc k) = cis ((j/rad) * step (k 0)) := by
  simp [plane, dotProduct, eta, axial, loc, Fin.sum_univ_three]

theorem line_ne : (line.card : ℂ) ≠ 0 := by exact_mod_cast line_pos.ne'

theorem kernel_ft (μ : ℝ → ℝ) (N : ℝ) (j : ℤ) :
    kernel μ N j = ft (fun y => (μ (-(y 0/(mesh*rad))/N) : ℂ)) (-axial j) := by
  let g (k : ℤ) := cis ((k / rad) * step j) * (μ (-(k / rad)/N) : ℂ)
  have h (k : Key) :
      plane (axial j) (loc k) • (μ (-((loc k) 0/(mesh*rad))/N) : ℂ) = g (k 0) := by
    rw [axial_plane]
    have h' : (loc k) 0/(mesh*rad) = k 0/rad := by
      rw [loc, step_eq, mul_div_mul_left _ _ mesh_pos.ne']
    rw [h', step_eq]
    unfold g
    rw [step_eq, smul_eq_mul, show (j/rad) * (mesh * (k 0 : ℝ)) =
      k 0/rad * (mesh * j) by ring]
  change (line.card : ℝ)⁻¹ • (∑ k ∈ line, g k) = _
  simp only [ft, neg_neg, h, marginal, Complex.real_smul, keys_count]
  push_cast
  field_simp [line_ne]

theorem axial_orthog {k l : ℤ} (hk : k ∈ line) (hl : l ∈ line) :
    ∑ j ∈ line, cis ((k/rad) * step j + (l/rad) * -step j) =
      if k = l then (line.card : ℂ) else 0 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 line_ne)
  have h : axial k - axial l = axial (k-l) := by
    ext i; simp only [Pi.sub_apply, axial]; split <;> simp
  have h' (j : ℤ) : ((k-l : ℤ) : ℝ)/rad * step j = (k/rad) * step j + (l/rad) * -step j := by
    push_cast; ring
  have H := orthog (axial_mem hk) (axial_mem hl)
  simp only [h, axial_plane, h', axial_eq, keys_count, Nat.cast_pow] at H
  rw [← marginal, H]
  split <;> ring

theorem kernel_inv (μ : ℝ → ℝ) (N : ℝ) {l : ℤ} (hl : l ∈ line) :
    ∑ j ∈ line, kernel μ N j * cis ((l/rad) * -step j) = (μ (-(l/rad)/N) : ℂ) := by
  simp only [kernel, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc,
    Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h (k : ℤ) (hk : k ∈ line) :
      ∑ j ∈ line, cis ((k/rad) * step j) * ((μ (-(k/rad)/N) : ℂ) * cis ((l/rad) * -step j)) =
      (if k = l then (line.card : ℂ) else 0) * μ (-(k/rad)/N) := by
    rw [← axial_orthog hk hl, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [cis_add]; ring
  rw [Finset.sum_congr rfl h]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', hl, ite_true]
  rw [← mul_assoc, inv_mul_cancel₀ line_ne, one_mul]

/-- Convolution formula. -/
theorem filter_formula {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : Parcel) (μ : ℝ → ℝ) (f : X 3 → E) (x : X 3) :
    p.filterAt μ f x = ∑ j ∈ line, kernel μ p.tone j •
      synth (p.hear f) (x + (-step j) • axis (X 3) 0) := by
  simp only [filterAt, synth, Finset.smul_sum, plane_shift, plane_axis]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [← Complex.coe_smul, eta, ← kernel_inv μ p.tone ((key_mem k).1 hk 0)]
  simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm]

end

section

variable {μ : ℝ → ℝ} {N : ℋ ℝ}

omit [Epoch] in
theorem Pulse.arg (hm : Pulse μ) {x : ℋ ℝ} (hx : ¬ Ev (μ x = 0)) : K.Bd 0 x := by
  obtain ⟨R, hR⟩ := hm.off
  have h : Ev (|x| < R) := by
    evt [Ev.not_iff.mpr hx] with h
    exact not_le.1 fun e => h (hR x e)
  dust [h]

/-- Localization to shifts ≲ 1/N. -/
theorem Pulse.kernel_decay (hm : Pulse μ) (lo : K.Lo 0 N) (hi : K.Bd (4*Ep.p) N)
    {j : ℋ ℤ} (hj : Ev (j ∈ line)) (hs : ¬ K.Bd 0 (N * step j)) :
    K.Negl (kernel μ N j) := by
  let R : ℋ ℝ := mesh*rad*N
  let g : ℋ (X 3 → ℂ) := fun x => (μ (-(x 0 / R)) : ℂ)
  have sy (x : ℋ (X 3)) : K.g.Sym ⊤ g x (fun _ => R⁻¹) 1 := by
    have D : K.g.Drift ⊤ (fun y => -(y 0 / R)) x (fun _ => R⁻¹) 1 := by
      apply Drift.neg (drift_div (drift_coord _ ?_))
      unfold R
      dust [mesh_mag, rad_mag, lo]
    exact ((hm.sym _).comp D.fits_one).clm Complex.ofRealCLM
  have foc : Focus g 0 := by
    intro x hx
    suffices h : Ev (μ (-(x 0/R)) = 0) by
      evt [h]; simp [g, h]
    by_contra h
    unfold R at h
    dust [hm.arg h, hx, lo, hi, mesh_mag, rad_mag, p_pos]
  have hj' : Ev (-axial j ∈ keys) := by
    evt [hj]; exact key_neg (axial_mem hj)
  have eq : Ev (eta (-axial j) 0 = -(j/rad)) := by
    evt []; rw [eta_neg]; rfl
  have he : ¬ K.g.Dom (eta (-axial j) 0) R⁻¹ := by
    unfold R
    dust [eq, hs, Ev.all (step_eq j), mesh_mag, rad_mag, lo]
  have h : Ev (kernel μ N j = ft g (-axial j)) := by
    evt []
    simp only [kernel_ft, g, R, neg_div, div_div]
  intro a
  have e := ft_decay sy foc hj' he a
  dust +defeq [h, e]

theorem Pulse.kernel_size (hm : Pulse μ) (lo : K.Lo 0 N) (j : ℋ ℤ) :
    K.g.Dom (kernel μ N j) (mesh*N) := by
  classical
  let s : ℋ (Finset ℤ) := line.filter fun k => μ (-(k/rad)/N) ≠ 0
  have hs : K.g.Dom (s.card : ℋ ℝ) (rad*N) := by
    apply count_line (by dust [lo, rad_mag, p_pos])
    intro k hk
    have hn : ¬ Ev (μ (-(k/rad)/N) = 0) := by
      rw [← Ev.not_iff]
      evt [hk]; exact (Finset.mem_filter.mp hk).2
    dust [hm.arg hn, lo, rad_mag]
  let g : ℋ (ℤ → ℂ) := fun k => cis ((k/rad)*step j) * μ (-(k/rad)/N)
  have hb : K.g.Dom (∑ k ∈ s, g k) ((s.card : ℝ) * 1) :=
    Dom.hsum_card fun k _ => by
      unfold g
      dust [dom_cis ((k/rad)*step j), (hm.sym (-(k/rad)/N)).val]
  have he : Ev (kernel μ N j = (line.card : ℝ)⁻¹ • ∑ k ∈ s, g k) := by
    evt []
    unfold kernel g
    rw [Finset.sum_subset (Finset.filter_subset _ _)]
    intro k hk h
    have h : μ (-(k/rad)/N) = 0 := by simpa [hk] using h
    simp [h]
  dust [he, hb, hs, rad_mag, count_mag, mesh_mag]

/-- A summable majorant not itself negligible. -/
def weight [Cur] (μ : ℝ → ℝ) (N : ℝ) (j : ℤ) : ℝ :=
  (line.card : ℝ)⁻¹ + if (line.card : ℝ)⁻¹ < ‖kernel μ N j‖ then ‖kernel μ N j‖ else 0

theorem Pulse.weight_sum (hm : Pulse μ) (lo : K.Lo 0 N) (hi : K.Bd (4*Ep.p) N) :
    K.g.Dom (∑ j ∈ line, |weight μ N j|) 1 := by
  let s : ℋ (Finset ℤ) := line.filter fun j => (line.card : ℝ)⁻¹ < ‖kernel μ N j‖
  have hs : K.g.Dom (s.card : ℋ ℝ) (mesh*N)⁻¹ := by
    apply count_line (by dust [lo, hi, mesh_mag, p_pos])
    intro j hj
    have hj' : Ev (j ∈ line) ∧ Ev ((line.card : ℝ)⁻¹ < ‖kernel μ N j‖) := by
      simpa only [s, Finset.mem_filter, Ev.and_iff] using hj
    have hb : K.Bd 0 (N*step j) := by
      by_contra h
      dust [hj'.2, hm.kernel_decay lo hi hj'.1 h, count_mag,
        show Ev (0 < (line.card : ℝ)⁻¹) from Ev.all (inv_pos.mpr line_pos)]
    dust [hb, Ev.all (step_eq j), lo, mesh_mag]
  have a : K.g.Dom (∑ j ∈ s, ‖kernel μ N j‖) (s.card * (mesh*N)) :=
    Dom.hsum_card fun j _ => (hm.kernel_size lo j).norm
  have e : Ev ((∑ j ∈ line, |weight μ N j|) = 1 + ∑ j ∈ s, ‖kernel μ N j‖) := by
    evt []
    have hw (j) : |weight μ N j| = weight μ N j := by
      apply abs_of_nonneg
      unfold weight
      split <;> positivity
    simp only [hw]
    simp only [weight, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ line_pos.ne', s, Finset.sum_filter]
  dust [a, e, hs]

theorem weight_lo (μ : ℝ → ℝ) (N : ℋ ℝ) (j : ℋ ℤ) :
    K.g.Dom ((line.card : ℝ)⁻¹) (weight μ N j) ∧
    K.g.Dom (kernel μ N j) (weight μ N j) := by
  constructor <;> apply Dom.of_le <;> evt []
  · rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr line_pos)]
    apply le_trans _ (le_abs_self _)
    apply le_add_of_nonneg_right
    split <;> positivity
  · apply le_trans _ (le_abs_self _)
    unfold weight
    split
    · exact le_add_of_nonneg_left (by positivity)
    · rename_i h; simpa using le_of_not_gt h

end

end PO

open PO

variable [Epoch] [Ladder] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : ℋ Parcel} {f : ℋ (X 3 → E)} {A : ℋ ℝ} {x : ℋ (X 3)}

/-! ## Filtering profiles -/

theorem Shape.tone_bd (hp : Shape p) : K.Bd (4*Ep.p) p.tone := by
  dust [hp.tone_hi]

theorem Shape.peel_high (hp : Shape p) (h : K.g.Sym ⊤ f x (fun _ => high) A) :
    K.g.Sym ⊤ (p.peel f) x (fun _ => high) A :=
  (((sym_cis (hp.phase_drift x).neg).cost (fun _ => by dust [hp.tone_bd])).smul h).mono
    (by dust [])

theorem Envelope.synth (hf : Envelope p f A) (hp : Shape p) (hx : Ev (x ∈ tile)) :
    K.g.Sym ⊤ (p.peel (synth (p.hear f))) x p.caps A := by
  let g : ℋ (X 3 → E) := fun y => Net.synth (p.hear f) y - p.sealAt f y
  have rough (b : ℝ) : K.g.Sym ⊤ (p.peel g) x (fun _ => high) (A * K.val ^ b) :=
    hp.peel_high ((hf.sample hp).reconstruct hx b)
  have sharp : K.g.Sym ⊤ (p.peel g) x p.caps A := by
    refine ⟨(rough 0).uc, fun w _ _ => (dust_cost w (c := fun _ => high) (fun _ => by dust [])
      hp.caps_lo ?_).dom⟩
    intro b
    dust +defeq [(rough b).bound w le_top]
  refine (sharp.add (hf.seal_env hp x)).congr ?_
  evt []
  filter_upwards with y
  simp [peel, g, smul_sub]

omit [Ladder] in
/-- Shifting by ≲ one wavelength preserves envelope bounds:
the phase increment has symbol estimates at the envelope caps. -/
theorem Shape.peel_shift (hp : Shape p) {a : ℋ ℝ} (ha : K.Bd 0 (a * p.tone))
    (hf : K.g.Sym ⊤ (p.peel f) (x + a • axis (X 3) 0) p.caps A) :
    K.g.Sym ⊤ (p.peel (fun y => f (y + a • axis (X 3) 0))) x p.caps A := by
  have h : K.g.Sym ⊤ (fun y => p.phase (y + a • axis (X 3) 0) - p.phase y) x p.caps 1 :=
    (step_sym 0 a (fun _ _ => ⟨hp.phase _, hp.grad _ 0⟩)).mono (by dust [ha])
  refine (((sym_cis h.drift).smul hf.translate).mono (by dust [])).congr ?_
  evt []
  filter_upwards with y
  rw [peel, peel, smul_smul, ← cis_add, sub_add_eq_add_sub, add_neg_cancel, zero_sub]

namespace PO

/-! ### Filter envelope and modes -/

variable {μ : ℝ → ℝ} {j : ℋ ℤ}

/-- Enough room to use the kernel. -/
structure Fit (p : ℋ Parcel) (μ : ℝ → ℝ) : Prop extends Pulse μ where
  shift (j : ℋ ℤ) (hj : Ev (j ∈ line)) (hn : ¬ K.Negl (kernel μ p.tone j))
    (n : ℕ) : Ev (n * |step j| ≤ p.width)

namespace Fit

theorem significant (hm : Fit p μ) (hp : Shape p) (hj : Ev (j ∈ line))
    (hn : ¬ K.Negl (kernel μ p.tone j)) :
    K.Bd 0 (p.tone * step j) := not_not.1 fun h =>
  hn (hm.toPulse.kernel_decay hp.tone_lo hp.tone_bd hj h)

theorem term (hm : Fit p μ) (hp : Shape p) (hf : Envelope p f A) (hj : Ev (j ∈ line))
    (hx : Ev (x ∈ p.box)) :
    K.g.Sym ⊤ (p.peel (fun y => kernel μ p.tone j •
      synth (p.hear f) (y + (-step j) • axis (X 3) 0))) x p.caps (weight μ p.tone j*A) := by
  by_cases hn : K.Negl (kernel μ p.tone j)
  · refine sharp_cost (fun _ => ?_) hp.caps_lo (hp.peel_high
      ((Sym.const Dom.self_norm).smul (((hf.sample hp).synth _).translate))) ?_
    · dust []
    · dust +defeq [hn, (weight_lo μ p.tone j).1, count_mag]
  have hd := hm.significant hp hj hn
  have htile : Ev (x + (-step j) • axis (X 3) 0 ∈ tile) := by
    change Ev (‖_‖ ≤ Real.pi * rad)
    dust [hd, hp.tone_lo, hp.box_size hx, p_pos, rad_mag, Real.pi_pos,
      show Ev (0 < rad) from Ev.all rad_pos]
  refine ((Sym.const (weight_lo μ p.tone j).2).smul
    (hp.peel_shift (by dust [hd]) (hf.synth hp htile))).congr ?_
  evt []
  filter_upwards with y
  exact smul_comm _ _ _

theorem tail (hm : Fit p μ) (hp : Shape p) (hf : Envelope p f A)
    (hx : Ev (x ∈ tile)) (ht : ¬ Heart p x) : Dust (p.filterAt μ f x) A := by
  simp only [filter_formula]
  refine Dust.sum ?_ (fun j hj => ?_)
  · dust [count_mag]
  let y : ℋ (X 3) := x + (-step j) • axis (X 3) 0
  change Dust (kernel μ p.tone j • synth (ft (p.sealAt f)) y) A
  by_cases hn : K.Negl (kernel μ p.tone j)
  · dust +defeq [hn, ((hf.sample hp).synth y).val]
  have hd := hm.significant hp hj hn
  have hr : Ev (|-step j| ≤ rad) := by
    dust [hd, hp.tone_lo, p_pos, rad_mag, show Ev (0 < rad) from Ev.all rad_pos]
  have he : ¬ Heart p y := by
    intro h
    apply ht
    simpa only [y, neg_smul, neg_add_cancel_right] using
      h.move_z hp (hm.shift j hj hn) hd
  dust +defeq [hf.seal_tail hp y he, (hf.sample hp).rec_step hx 0 hr,
    hm.toPulse.kernel_size hp.tone_lo j, hp.tone_bd, mesh_mag]

theorem filter (hm : Fit p μ) (hp : Shape p) (hf : Envelope p f A) :
    Envelope p (p.filterAt μ f) A := by
  refine ⟨?_, fun x hx => hm.tail hp hf (by evt [hx, hp.box_tile] with hx he; exact he hx)⟩
  intro x hx
  refine (sym_hsum (f := fun j => p.peel (fun y => kernel μ p.tone j •
      synth (p.hear f) (y + (-step j) • axis (X 3) 0))) (w := fun j => weight μ p.tone j*A)
    (fun j hj => hm.term hp hf hj hx)
    ((weight_mul (hm.toPulse.weight_sum hp.tone_lo hp.tone_bd)).trans (by dust []))).congr ?_
  evt []
  filter_upwards with y
  simp only [peel, filter_formula, Finset.smul_sum]

theorem seal_filter (hm : Fit p μ) (hp : Shape p) (hf : Envelope p f A)
    (hx : Ev (x ∈ tile)) :
    Dust (p.sealAt (p.filterAt μ f) x - p.filterAt μ f x) A := by
  by_cases ht : Heart p x
  · apply Dust.of_eq
    evt [ht.cut hp] with he; rw [sealAt, he.eq_of_nhds, one_smul]
  · exact ((hm.filter hp hf).seal_tail hp x ht).sub (hm.tail hp hf hx ht)

/-- Axial filter acts as multiplier even after sealing. -/
theorem freq (hm : Fit p μ) (hp : Shape p) (hf : Envelope p f A)
    {k : ℋ Key} (hk : Ev (k ∈ keys)) :
    Dust (p.hear (p.filterAt μ f) k - μ (-eta k 0 / p.tone) • p.hear f k) A := by
  have h : Dust (p.hear (p.filterAt μ f) k - ft (p.filterAt μ f) k) A :=
    dust_ft_sub (fun _ hj => hm.seal_filter hp hf (by evt [hj]; exact loc_tile hj)) k
  have he : Ev (ft (p.filterAt μ f) k = μ (-eta k 0 / p.tone) • p.hear f k) := by
    evt [hk]
    exact ft_synth _ hk
  refine h.congr ?_
  evt [he]
  rw [he]

/-- Axial filtering preserves profiles. -/
theorem packed (hm : Fit p μ) (hp : Shape p) (hf : Packed p f A) :
    Packed p (p.filterAt μ f) A := by
  refine (hm.filter hp hf.envelope).packed (fun k hk ht => ?_)
  dust [hm.freq hp hf.envelope hk, hf.narrow k hk ht,
    (hm.toPulse.sym (-eta k 0 / p.tone)).val]

end Fit

/-! ### Radial powers -/

section
omit [Epoch] [Ladder]

theorem Pulse.rad (e : ℤ) : Pulse (radPow e) := by
  have off (x : ℝ) (h : 1 ≤ |10 * (x-1)|) : radPow e x = 0 := by
    rw [radPow, bell_zero h, zero_mul]
  refine ⟨?_, 2, fun x h => off x ?_⟩
  · intro x
    by_cases hx : 0 < x
    · unfold radPow
      apply ContDiffAt.mul
      · exact ContDiffAt.comp x (g := Parcel.bell) (Pulse.bell.reg _) (by fun_prop)
      · have h : CAt ⊤ Real.sqrt x := contDiffAt_id.sqrt hx.ne'
        cases e with
        | ofNat n => simpa using ContDiffAt.pow h n
        | negSucc n =>
          simp only [zpow_negSucc]
          exact (ContDiffAt.pow h _).inv (by positivity)
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds (show x < 0.5 by linarith)] with y hy
      exact off y (le_trans (by linarith) (neg_le_abs _))
  · rcases le_abs.1 h with h|h
    · exact (show (1 : ℝ) ≤ 10 * (x-1) by linarith).trans (le_abs_self _)
    · exact (show (1 : ℝ) ≤ -(10 * (x-1)) by linarith).trans (neg_le_abs _)

theorem rad_eq {x : ℝ} (hx : |x-1| ≤ 0.05) (e : ℤ) :
    radPow e x = (Real.sqrt x)^e := by
  rw [radPow, bell_one, one_mul]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  linarith

end

theorem fit_rad (hp : Shape p) (e : ℤ) : Fit p (radPow e) := by
  have hm := Pulse.rad e
  refine ⟨hm, fun j hj hn => ?_⟩
  rcases Parcel.cases p with hr|hr
  · exact not_not.1 fun h => hn (hp.room hr e j hj h)
  have hb : K.Bd 0 (p.tone*step j) := not_not.1 fun h =>
    hn (hm.kernel_decay hp.tone_lo hp.tone_bd hj h)
  obtain ⟨_, hlo, hhi, he⟩ := hp.rib hr
  intro n
  dust [hb, hlo, hhi, he, hp.wide_pos, hp.wide_mag]

/-! ## Time commutation for Fourier coefficients -/

section
omit [Epoch] [Ladder]

/-- Has continuous jet through order j, with specified j-th derivative. -/
structure DJ (j : ℕ) (t : ℝ) (u : ℝ → E) (b : E) : Prop where
  cat : CAt j u t
  eq : pds (List.replicate j ()) u t = b

variable {j : ℕ} {t : ℝ}

theorem DJ.smul (a : ℂ) {u : ℝ → E} {b : E} (h : DJ j t u b) :
    DJ j t (fun r => a • u r) (a • b) := by
  refine ⟨contDiffAt_const.smul h.cat, ?_⟩
  rw [← h.eq]
  exact pds_clm (f := u) ((mulC E a).restrictScalars ℝ) _ (by simpa using h.cat)

theorem DJ.real (a : ℝ) {u : ℝ → E} {b : E} (h : DJ j t u b) :
    DJ j t (fun r => a • u r) (a • b) :=
  h.smul a

theorem DJ.sum {I : Type} {s : Finset I} {u : I → ℝ → E} {b : I → E}
    (h : ∀ i ∈ s, DJ j t (u i) (b i)) :
    DJ j t (fun r => ∑ i ∈ s, u i r) (∑ i ∈ s, b i) := by
  refine ⟨ContDiffAt.sum (fun i hi => (h i hi).cat), ?_⟩
  rw [pds_sum _ (fun i hi => by simpa using (h i hi).cat)]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eq

end

variable {g : ℋ (X 4 → E)} {t c : ℋ ℝ}

def timeJet (g : X 4 → E) (t : ℝ) (j : ℕ) (x : X 3) : E :=
  pds (List.replicate j 0) g (X.cons t x)

def listen [Cur] (p : Parcel) (g : X 4 → E) (k : Key) (t : ℝ) : E :=
  p.hear (fun x => g (X.cons t x)) k

/-- Commutation of comoving time derivatives with analysis. -/
theorem DJ.hear (hg : Roll p g t c A) (hp : Shape p) (j : ℕ) :
    Ev (∀ k, DJ j t (listen p g k) (p.hear (timeJet g t j) k)) := by
  have input : Ev (∀ x, DJ j t (fun r => p.cut x • g (X.cons r x))
      (p.cut x • timeJet g t j x)) := by
    rw [Ev.forall_iff]; intro x
    by_cases hx : Ev (x ∈ p.box)
    · evt [hg.loc x hx j le_top, uc_time (hg.loc x hx) j le_top] with hu ht
      exact DJ.real _ ⟨ht, Tjet_eq hu⟩
    · have hcut : Ev (p.cut x = 0) := by
        evt [hp.cage_box, hp.cut_off, Ev.not_iff.mpr hx] with hs hc hx
        refine (hc x ?_).self_of_nhds
        exact fun h => hx (interior_subset (hs h))
      evt [hcut]
      rw [hcut]; simp only [zero_smul]
      exact ⟨contDiffAt_const, by simp⟩
  evt [input]
  intro k
  unfold listen Parcel.hear ft
  refine DJ.real _ (DJ.sum ?_)
  intro l _
  exact (input (loc l)).smul _

theorem sym_listen (hg : Roll p g t c A) (hp : Shape p) (k : ℋ Key) :
    K.g.Sym ⊤ (listen p g k) t (fun _ => c) A := by
  refine ⟨fun j _ => ?_, fun w _ _ => ?_⟩
  · evt [DJ.hear hg hp j] with h; exact (h k).cat
  · obtain ⟨j, rfl⟩ : ∃ j, w = List.replicate j () :=
      ⟨w.length, List.ext_getElem (by simp) (fun _ _ _ => Subsingleton.elim _ _)⟩
    simp only [List.map_replicate, List.prod_replicate]
    have h : K.g.Dom (p.hear (timeJet g t j) k) (A * c ^ j) :=
      hp.hear_dom (fun _ => (hg.tower j).val) k
    refine h.congr ?_
    evt [DJ.hear hg hp j] with he
    exact (he k).eq.symm

end PO

omit [Ladder] in
theorem PO.band_modt (p : ℋ Parcel) : K.Modt (p.band.card : ℋ ℝ) :=
  modt_card (by evt []; exact Finset.filter_subset _ _) keys_modt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
