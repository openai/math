module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FourthRadDiscrete
import Mathlib.Analysis.Calculus.Deriv.Add -- internal
import Mathlib.Analysis.Calculus.Deriv.Mul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight

-- internal

/-!
# Spectral calculus on the torus

Power spectra on regular field sequences:

* Algebraic properties; Fourier multipliers.
* `Spec.of_atU`, etc.: spectra of slices (come from the original
  spectrum!).
* Bernstein bounds: `RegT.sup_pd` for directional derivative given
  just a frequency constraint in that direction;
  `regT_sym_iff` for symbolic bounds with coordinate costs.

All for complex fields. Builds on `Sob.Fourier.RegT`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped ComplexConjugate

/-! ## Linear extension -/
section
namespace Torus

variable {d : ℕ}

lemma linearFc_apply {f : X d → ℂ} (hf : Continuous f) :
    linearFc d f = fc f := /-impl-/ by
  have h := Hamel.exists_extend (E := X d → ℂ) ℂ fc Continuous continuous_const
    (fun hx hy => hx.add hy) (fun c _ hx => continuous_const.smul hx)
    (fun hx hy => fc_add (integrable_μ hx) (integrable_μ hy))
    (fun c _ _ => fc_smul c _)
  exact Classical.epsilon_spec h f hf

lemma linearSyn_apply {u : Z d → ℂ} (hu : Summable u) :
    linearSyn d u = syn u := /-impl-/ by
  have h := Hamel.exists_extend (E := Z d → ℂ) ℂ syn Summable summable_zero
    (fun hx hy => hx.add hy) (fun c _ hx => hx.mul_left c)
    (fun hx hy => syn_add hx hy)
    (fun c _ _ => syn_smul c _)
  exact Classical.epsilon_spec h u hu

theorem multiplier_apply {f : X d → ℂ} (m : Z d → ℂ) (hf : Continuous f)
    (hm : Summable (m * fc f)) : multiplier m f = syn (m * fc f) := /-impl-/ by
  change linearSyn d (m * linearFc d f) = _
  rw [linearFc_apply hf, linearSyn_apply hm]

end Torus
end

namespace Scale
open Extensions
open scoped Price

open Torus

variable {K : Scale} {d : ℕ} {a b : ℝ} {f g : ℋ (X d → ℂ)} {k l : ℋ (Z d)}

/-! ## Algebra -/

lemma RegT.mul (hf : K.RegT f) (hg : K.RegT g) : K.RegT (f*g) := /-impl-/
  hf.bilin hg (ContinuousLinearMap.mul ℝ ℂ)

lemma RegT.cx {v : ℋ (X d → ℝ)} (hv : K.RegT v) : K.RegT (cx v) := /-impl-/
  hv.clm Complex.ofRealCLM

lemma RegT.conj (hf : K.RegT f) : K.RegT (fun x => conj (f x)) := /-impl-/
  hf.clm Complex.conjCLE.toContinuousLinearMap

lemma RegT.continuous_cplx (hf : K.RegT f) : Ev (Continuous f) := /-impl-/ by
  evt [hf.contDiff 0] with h; exact h.continuous

lemma RegT.eq_of_fc (rf : K.RegT f) (rg : K.RegT g) (h : Ev (fc f = fc g)) :
    Ev (f = g) := /-impl-/ by
  evt [rf.syn_fc, rg.syn_fc, h] with hf hg h
  rw [← hf.2, h, hg.2]

lemma RegT.vanish_iff (hf : K.RegT f) :
    K.VanishT f ↔ ∀ k : ℋ (Z d), ¬ K.Spec f k := /-impl-/ by
  simp only [Spec, not_not]
  exact hf.negl_iff_fc

lemma Spec.congr (h : K.Spec f k) (hfg : Ev (f = g)) (hkl : Ev (k = l)) :
    K.Spec g l := /-impl-/ by
  intro hn
  apply h
  apply hn.congr
  evt [hfg, hkl]; rw [hfg, hkl]

lemma Spec.modt (h : K.Spec f k) (hf : K.RegT f) :
    K.Modt (lat k) := /-impl-/ by
  obtain ⟨b, hb⟩ := hf.modt_of_fc h
  exact ⟨b, (bd_wt_iff.mp hb).2⟩

lemma not_spec_zero : ¬ K.Spec (fun _ => 0) k := /-impl-/ by
  intro h
  apply h
  refine Negl.zero.congr ?_
  evt []; rw [fc_zero]; rfl

lemma Spec.ne_zero (h : K.Spec f k) : Ev (fc f k ≠ 0) := /-impl-/
  let ⟨_, hb⟩ := not_negl_iff.mp h
  hb.ne_zero

lemma Spec.of_const {z : ℋ ℂ} (h : K.Spec (fun _ : X d => z) k) :
    Ev (k = 0) := /-impl-/ by
  evt [h.ne_zero] with h
  by_contra hk
  exact h (by rw [fc_const, Pi.single_eq_of_ne hk])

lemma Spec.of_add (h : K.Spec (f + g) k) (hf : K.RegT f) (hg : K.RegT g) :
    K.Spec f k ∨ K.Spec g k := /-impl-/ by
  simp only [Spec]
  contrapose! h
  simp only [Spec, not_not]
  apply (h.1.add h.2).congr
  evt [hf.int_fc, hg.int_fc] with hf hg
  exact (congrFun (fc_add hf hg) k).symm

lemma Spec.of_neg (h : K.Spec (-f) k) : K.Spec f k := /-impl-/ by
  intro hn
  apply h
  apply hn.neg.congr
  evt []; exact (congrFun (fc_neg f) k).symm

lemma Spec.of_sub (h : K.Spec (f - g) k) (hf : K.RegT f) (hg : K.RegT g) :
    K.Spec f k ∨ K.Spec g k := /-impl-/ by
  simp only [sub_eq_add_neg] at h
  exact (h.of_add hf hg.neg).imp_right Spec.of_neg

lemma Spec.transfer (h : K.Spec f k) (hf : K.RegT f) (hg : K.RegT g)
    (he : K.VanishT (f - g)) : K.Spec g k := /-impl-/ by
  have e : K.Spec (f - g + g) k := by simpa only [sub_add_cancel] using h
  exact (e.of_add (hf.sub hg) hg).resolve_left ((hf.sub hg).vanish_iff.mp he k)

lemma Spec.of_mul (h : K.Spec (f * g) k) (hf : K.RegT f) (hg : K.RegT g) :
    ∃ i : ℋ (Z d), K.Spec f i ∧ K.Spec g (k - i) := /-impl-/
  hf.product_frequency hg h

lemma RegT.csmul (rf : K.RegT f) {z : ℋ ℂ} (hz : K.Modt z) : K.RegT (z • f) := /-impl-/
  (RegT.const hz).mul rf

lemma Spec.of_csmul {z : ℋ ℂ} (hz : K.Modt z) {k : ℋ (Z d)}
    (h : K.Spec (z • f) k) : K.Spec f k := /-impl-/ by
  intro hn
  apply h
  apply (hz.mul_negl hn).congr
  evt []
  exact (congrFun (fc_const_mul z f) k).symm

lemma Spec.of_conj (h : K.Spec (fun x => conj (f x)) k) : K.Spec f (-k) := /-impl-/ by
  intro hn
  apply h
  intro b
  apply (hn b).mono_left
  evt []
  rw [fc_conj, conjD, RCLike.norm_conj]

lemma Spec.of_sum' {ι : ℋ Type*} [∀ [Cur], Nonempty ι]
    {s : ℋ (Finset ι)} {f : ℋ (ι → X d → ℂ)}
    (h : K.Spec (∑ i ∈ s, f i) k) (hs : K.Modt (Nat.cast (R := ℝ) s.card))
    (hf : ∀ i : ℋ ι, Ev (i ∈ s) → K.RegT (f i)) :
    ∃ i : ℋ ι, Ev (i ∈ s) ∧ K.Spec (f i) k := /-impl-/ by
  by_contra! hn
  exact h (RegT.negl_fc_sum hs hf fun i hi => not_not.mp (hn i hi))

lemma Spec.of_sum {ι : Type*} {s : ℋ (Finset ι)} {f : ℋ (ι → X d → ℂ)}
    (h : K.Spec (∑ i ∈ s, f i) k) (hs : K.Modt (Nat.cast (R := ℝ) s.card))
    (hf : ∀ i : ℋ ι, Ev (i ∈ s) → K.RegT (f i)) :
    ∃ i : ℋ ι, Ev (i ∈ s) ∧ K.Spec (f i) k := /-impl-/ by
  cases isEmpty_or_nonempty ι
  · exfalso
    apply not_spec_zero (K := K) (k := k)
    exact h.congr (by evt []; rw [Finset.sum_of_isEmpty]; rfl) (by evt []; rfl)
  · exact h.of_sum' hs hf

lemma spec_wave_mul_iff :
    K.Spec (wave (lat k) * f) l ↔ K.Spec f (l-k) := /-impl-/ by
  simp only [Spec]
  simp only [show ∀ k f, fc (wave (lat k)*f) = _ from fc_wave_mul]

/-! ## Multipliers and differentiation -/

/-- Polynomial growth for a multiplier symbol, in K and frequency. -/
@[expose] def FPoly (K : Scale) (m : ℋ (Z d → ℂ)) : Prop :=
  ∃ s : ℝ, ∀ k : ℋ (Z d), K.Modt (‖m k‖ / wt k ^ s)

variable {m : ℋ (Z d → ℂ)}

lemma FPoly.of_modt (h : ∀ k : ℋ (Z d), K.Modt (m k)) : K.FPoly m := /-impl-/ by
  refine ⟨0, fun k => (h k).norm.congr ?_⟩
  evt []; rw [Real.rpow_zero, div_one]

lemma RegT.mult_def (hf : K.RegT f) (hm : K.FPoly m) :
    Ev (multiplier m f = syn (m * fc f)) := /-impl-/ by
  obtain ⟨s, hm⟩ := hm
  evt [hf.continuous_cplx, (hf.multiplier m s hm).2] with h h'
  exact multiplier_apply _ h h'.1

lemma RegT.mult (hf : K.RegT f) (hm : K.FPoly m) :
    K.RegT (multiplier m f) := /-impl-/ by
  obtain ⟨s, hs⟩ := hm
  apply (hf.multiplier m s hs).1.congr
  evt [hf.mult_def ⟨s, hs⟩] with h
  exact h.symm

lemma RegT.fc_mult (hf : K.RegT f) (hm : K.FPoly m) :
    Ev (fc (multiplier m f) = m * fc f) := /-impl-/ by
  have h := hf.mult_def hm
  obtain ⟨s, hs⟩ := hm
  evt [h, (hf.multiplier m s hs).2] with h h'
  rw [h]
  exact h'.2

/-- A polynomial symbol has moderate size on any significant mode:
divide the coefficient of the output by that of the input. -/
lemma Spec.modt_mult (h : K.Spec f k) (hf : K.RegT f) (hm : K.FPoly m) :
    K.Modt (m k) := /-impl-/ by
  obtain ⟨a, ha⟩ := not_negl_iff.mp h
  apply (((hf.mult hm).modt_fc k).mul ha.inv.modt).congr
  evt [hf.fc_mult hm, h.ne_zero] with he hn
  rw [he, Pi.mul_apply, mul_inv_cancel_right₀ hn]

lemma Spec.of_mult (h : K.Spec (multiplier m f) k) (hf : K.RegT f)
    (hm : K.FPoly m) : K.Spec f k ∧ ¬ K.Negl (m k) := /-impl-/
  hf.multiplier_freq (hf.fc_mult hm) hm h

lemma RegT.fc_pd (hf : K.RegT f) (i : Fin d) :
    Ev (∀ k, fc (pd i f) k = (Complex.I * lat k i) * fc f k) := /-impl-/ by
  evt [hf.per, hf.contDiff 1] with hp hc
  norm_cast at hc
  intro k
  rw [Torus.fc_pd hp hc i, dp]
  simp only [lat_apply, Complex.ofReal_intCast]

lemma fPoly_pdSym (i : Fin d) : K.FPoly (pdSym i) := /-impl-/ by
  refine ⟨1, fun k => ((K.const_bd (1 : ℝ)).mono_left ?_).modt⟩
  evt []
  rw [Real.rpow_one, Real.norm_of_nonneg (by positivity), norm_one,
    div_le_one (wt_pos _), pdSym, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  exact abs_apply_le_wt k i

lemma RegT.pdOp_eq (hf : K.RegT f) (i : Fin d) : Ev (pdOp i f = StableAttractors.pd i f) := /-impl-/ by
  refine (hf.mult (fPoly_pdSym i)).eq_of_fc (hf.pd i) ?_
  evt [hf.fc_mult (fPoly_pdSym i), hf.fc_pd i] with hm hp
  exact hm.trans (funext hp).symm

lemma Spec.of_pds {w : List (Fin d)} (h : K.Spec (pds w f) k) (hf : K.RegT f) :
    K.Spec f k := /-impl-/
  fun hn => h (hf.negl_fc_pds hn w)

lemma Spec.of_pd {i : Fin d} (h : K.Spec (pd i f) k) (hf : K.RegT f) :
    K.Spec f k := /-impl-/
  Spec.of_pds (w := [i]) h hf

section
variable (s : ℋ (Set (Z d)))

lemma fPoly_indicator : K.FPoly (s.indicator (fun _ => 1)) := /-impl-/ by
  apply FPoly.of_modt
  intro k
  refine ((K.const_bd (1 : ℂ)).mono_left ?_).modt
  evt []
  by_cases hk : k ∈ s <;> simp [hk]

lemma RegT.project (hf : K.RegT f) : K.RegT (project s f) := /-impl-/
  hf.mult (fPoly_indicator s)

lemma RegT.fc_project (hf : K.RegT f) :
    Ev (fc (Torus.project s f) = s.indicator (fc f)) := /-impl-/ by
  evt [hf.fc_mult (fPoly_indicator s)] with h
  rw [Torus.project, h]
  funext k; by_cases hk : k ∈ s <;> simp [hk]

lemma spec_project_iff (hf : K.RegT f) :
    K.Spec (project s f) k ↔ K.Spec f k ∧ Ev (k ∈ s) := /-impl-/ by
  constructor
  · intro h
    refine ⟨(h.of_mult hf (fPoly_indicator s)).1, ?_⟩
    evt [hf.fc_project s, h.ne_zero] with he hn
    by_contra hk
    exact hn (by rw [he, Set.indicator_of_notMem hk])
  · rintro ⟨h, hk⟩ hn
    apply h
    apply hn.congr
    evt [hf.fc_project s, hk] with he hk
    rw [he, Set.indicator_of_mem hk]

end

lemma RegT.vanish_project (rf : K.RegT f) (s : ℋ (Set (Z d)))
    (h : ∀ k : ℋ (Z d), K.Spec f k → Ev (k ∈ s)) :
    K.VanishT (Torus.project s f - f) := /-impl-/ by
  have hm := fPoly_indicator (K := K) s
  apply rf.multiplier_id (rf.project s) (rf.fc_mult hm) hm
  intro k hk
  exact Negl.zero.congr ((h k hk).mono fun hj => by simp [hj])

lemma RegT.pd_mult (rf : K.RegT f) {m : ℋ (Z d → ℂ)} (hm : K.FPoly m) (i : Fin d) :
    Ev (StableAttractors.pd i (Torus.multiplier m f) = Torus.multiplier m (StableAttractors.pd i f)) := /-impl-/ by
  have rg := rf.mult hm
  apply (rg.pd i).eq_of_fc ((rf.pd i).mult hm)
  evt [rg.fc_pd i, (rf.pd i).fc_mult hm, rf.fc_mult hm, rf.fc_pd i] with h₁ h₂ h₃ h₄
  funext k; rw [h₁, h₂, h₃, Pi.mul_apply, Pi.mul_apply, h₄]
  exact mul_left_comm ..

lemma RegT.pd_project (rf : K.RegT f) (s : ℋ (Set (Z d))) (i : Fin d) :
    Ev (StableAttractors.pd i (Torus.project s f) = Torus.project s (StableAttractors.pd i f)) := /-impl-/
  rf.pd_mult (fPoly_indicator s) i

/-! ## Slice spectra

We pull back along affine maps preserving period structure;
this includes slicing and adjoining a dummy variable.
The Fourier coefficient on any slice selects a subseries (projection onto
frequencies restricting to that mode). Thus the power spectrum on any slice
comes from ambient spectrum.
-/

variable {e : ℕ}

-- begin internal

private lemma cut_select (cut : ℋ (X e → X d)) (freq : ℋ (Z d → Z e))
    (hw : Ev (∀ k y, wave (lat k) (cut y) = wave (lat (freq k)) y))
    (hf : K.RegT f) (j : ℋ (Z e)) :
    Ev (∀ b, fc (fun y => f (b + cut y)) j =
      project {k | freq k = j} f b) := by
  evt [hf.syn_fc, hf.mult_def (fPoly_indicator {k | freq k = j}), hw] with h hm hw
  intro b
  rw [project, hm, ← fc_syn_slice cut freq hw h.1, h.2]

private lemma cut_spec (cut : ℋ (X e → X d)) (freq : ℋ (Z d → Z e))
    (hw : Ev (∀ k y, wave (lat k) (cut y) = wave (lat (freq k)) y))
    (hf : K.RegT f) {j : ℋ (Z e)}
    {b : ℋ (X d)} (h : K.Spec (fun y => f (b + cut y)) j) :
    ∃ k : ℋ (Z d), Ev (freq k = j) ∧ K.Spec f k := by
  by_contra! h'
  let s : ℋ (Set (Z d)) := {k | freq k = j}
  have hz := (hf.project s).vanish_iff.mpr fun k hk =>
    let ⟨hkf, hks⟩ := (spec_project_iff s hf).mp hk
    h' k hks hkf
  apply h
  apply (hz b).congr
  evt [cut_select cut freq hw hf j] with h; exact (h b).symm

-- end internal

/-- Under a map pulling back each character to a character, every power-size Fourier
mode comes from such a mode of the original function. -/
lemma RegT.spec_comp (hf : K.RegT f)
    (cut : ℋ (X e → X d)) (freq : ℋ (Z d → Z e))
    (hw : Ev (∀ k y, wave (lat k) (cut y) = wave (lat (freq k)) y))
    {j : ℋ (Z e)} (h : K.Spec (f ∘ cut) j) :
    ∃ k : ℋ (Z d), Ev (freq k = j) ∧ K.Spec f k := /-impl-/ by
  exact cut_spec cut freq hw hf (b := 0) (by simp only [zero_add]; exact h)

-- begin internal

private lemma cons_dual (k : Z (d+1)) (x : X d) :
    wave (lat k) (X.cons 0 x) = wave (lat (tailZ k)) x := by
  rw [wave, X.dot_tail, X.cons_zero, mul_zero, zero_add, X.tail_cons]
  rfl

private lemma tail_dual (k : Z d) (x : X (d+1)) :
    wave (lat k) (X.tail x) = wave (lat (Fin.cons 0 k)) x := by
  have h : lat (Fin.cons 0 k) = X.cons 0 (lat k) := by
    funext i; cases i using Fin.cases <;> simp
  simp only [wave, h, X.dot_tail (_ : X (d+1)), X.cons_zero, zero_mul, zero_add, X.tail_cons]

-- end internal

variable {F : ℋ (X (d+1) → ℂ)} {j : ℋ (Z (d+1))} {u : ℋ ℝ}

lemma RegT.atU (h : K.RegT F) (u : ℋ ℝ) : K.RegT (atU u F) := /-impl-/ by
  let L := (X.consEquiv d).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ (X d))
  have g : K.RegT (fun y => F (X.cons u 0 + X.cons 0 y)) :=
    h.affine _ L tailZ cons_dual
  simp only [← X.cons_add, add_zero, zero_add] at g
  exact g

lemma RegT.overU (h : K.RegT f) : K.RegT (overU f) := /-impl-/ by
  have g := h.affine 0 (X.tailL d) _ tail_dual
  simp only [zero_add] at g
  exact g

lemma RegT.pd_atU (h : K.RegT F) (u : ℋ ℝ) (i : Fin d) :
    Ev (StableAttractors.pd i (Torus.atU u F) = Torus.atU u (StableAttractors.pd i.succ F)) := /-impl-/ by
  evt [h.contDiff 1] with hc
  norm_cast at hc
  exact funext fun _ => pd_slice i (hc.differentiable one_ne_zero _)

lemma Spec.of_overU (h : K.Spec (overU f) j) (hf : K.RegT f) :
    Ev (j 0 = 0) ∧ K.Spec f (tailZ j) := /-impl-/ by
  obtain ⟨k, he, hk⟩ := hf.spec_comp X.tail _ (.all tail_dual) h
  constructor
  · evt [he]
    rw [← he]
    simp
  · apply hk.congr (by evt []; rfl)
    evt [he]
    rw [← he]
    funext i; simp [tailZ]

lemma Spec.of_atU (h : K.Spec (atU u F) k) (hf : K.RegT F) :
    ∃ j : ℋ (Z (d+1)), Ev (tailZ j = k) ∧ K.Spec F j := /-impl-/ by
  exact cut_spec (X.cons 0) tailZ (.all cons_dual) hf (b := X.cons u 0)
    (by simp only [← X.cons_add, add_zero, zero_add]; exact h)

/-- A spatial frequency selection is the same as the Fourier coefficient on each slice,
times the spatial mode. -/
lemma RegT.select_atU (hf : K.RegT F) (k : ℋ (Z d)) :
    Ev (∀ u y, Torus.project {j | tailZ j = k} F (X.cons u y) =
      wave (lat k) y * fc (Torus.atU u F) k) := /-impl-/ by
  have per : Ev (∀ u, Per (Torus.atU u F)) :=
    Ev.forall_iff.mpr fun u => (hf.atU u).per
  evt [cut_select (X.cons 0) tailZ (.all cons_dual) hf k, per] with h per
  intro u y
  refine (h (X.cons u y)).symm.trans ?_
  simp only [← X.cons_add, add_zero, add_comm y]
  exact congrFun (fc_translate (per u) y) k

lemma Spec.exists_atU (h : K.Spec F j) (hf : K.RegT F) :
    ∃ u : ℋ ℝ, K.Spec (atU u F) (tailZ j) := /-impl-/ by
  by_contra! hn
  let s : ℋ (Set (Z (d+1))) := {l | tailZ l = tailZ j}
  have hs := (spec_project_iff s hf).mpr ⟨h, by evt []; rfl⟩
  refine ((hf.project s).vanish_iff.mp ?_) j hs
  intro x b
  have hu := not_not.mp (hn (x 0)) b
  apply hu.mono_left
  evt [hf.select_atU (tailZ j)] with h
  specialize h (x 0) (X.tail x)
  rw [X.cons_tail] at h
  unfold s
  rw [h, norm_mul, norm_wave, one_mul]

/-! ### Derivatives on closed intervals -/

lemma RegT.exists_sup (hf : K.RegT f) : ∃ b : ℝ, K.SupT b f := /-impl-/
  hf.exists_bd_values

lemma RegT.negl_time (rf : K.RegT F) {u l r : ℋ ℝ} (hu : Ev (u ∈ Set.Icc l r))
    (hl : ¬ K.Negl (r-l)) (y : ℋ (X d))
    (h : ∀ v : ℋ ℝ, Ev (v ∈ Set.Icc l r) → K.Negl (F (X.cons v y))) :
    K.Negl (StableAttractors.pd 0 F (X.cons u y)) := /-impl-/ by
  intro a
  obtain ⟨m, hm⟩ := not_negl_iff.mp hl
  obtain ⟨b, hb⟩ := ((rf.pd 0).pd 0).exists_sup
  let z := min (m-1) (a-b)
  let p : ℋ ℝ := K.val ^ z
  have hp : K.Mag z p := K.pow_mag z
  have hp' : Ev (0 < p) := by evt []; exact Real.rpow_pos_of_pos K.pos _
  have he := ((K.const_bd (2 : ℝ)).mul hp.bd).ev_lt hm (by price!)
  have hex : Ev (∃ v, v ∈ Set.Icc l r ∧ |v-u| = p) := by
    evt [hp', he, hu]
    by_cases hg : l ≤ u-p
    · exact ⟨u-p, by price⟩
    · exact ⟨u+p, by price⟩
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp hex
  have len : K.Mag z (v-u) := Mag.of_norm (hp.congr (hv.mono fun h => h.2.symm))
  -- First-order Taylor estimate by moving the base point.
  let T : ℋ (ℝ → ℂ) := fun t => F (X.cons t y) + (v-t) • StableAttractors.pd 0 F (X.cons t y)
  have est : K.Bd (z+(z+b)) (T v - T u) := by
    refine len.bd.mvt_gap fun t ht => ?_
    have step : K.Bd z (v-t) := len.bd.mono_left (ht.mono fun h => Set.abs_sub_right_of_mem_uIcc h)
    refine ⟨_, ?_, step.smul (hb (X.cons t y))⟩
    evt [rf.contDiff 1, (rf.pd 0).contDiff 1] with hf hg
    norm_cast at hf hg
    have d := (hf.differentiable one_ne_zero (X.cons t y)).along_time
    have dd := (hg.differentiable one_ne_zero (X.cons t y)).along_time
    simpa only [neg_smul, one_smul, ← sub_eq_add_neg, add_sub_cancel]
      using d.fun_add (((hasDerivAt_id' t).const_sub v).fun_smul dd)
  simp only [T, sub_self, zero_smul, add_zero, ← sub_sub] at est
  have hn := (h v (hv.mono And.left)).sub (h u hu)
  have slope := (hn _).sub est
  simp only [sub_sub_cancel] at slope
  refine ((len.inv.bd.smul slope).mono (by price!)).congr ?_
  evt [len.lo.ne_zero] with ne; exact inv_smul_smul₀ ne _

-- begin internal

private lemma select_zero (rf : K.RegT F) (k : ℋ (Z d)) (u : ℋ ℝ) :
    Ev (fc (atU u F) k = project {j | tailZ j = k} F (X.cons u 0)) := by
  evt [rf.select_atU k] with h
  rw [h, wave_zero, one_mul]

-- end internal

/-- On a closed buffer, slices of derivatives need no wider spectrum
than slices of the field there. -/
lemma Spec.of_atU_pd {u : ℋ ℝ} {k : ℋ (Z d)} {i : Fin (d+1)}
    (h : K.Spec (atU u (pd i F)) k) (rf : K.RegT F)
    {l r : ℋ ℝ} (hu : Ev (u ∈ Set.Icc l r)) (hl : ¬ K.Negl (r-l)) :
    ∃ v : ℋ ℝ, Ev (v ∈ Set.Icc l r) ∧ K.Spec (atU v F) k := /-impl-/ by
  cases i using Fin.cases with
  | succ j =>
    refine ⟨u, hu, Spec.of_pd (i := j) ?_ (rf.atU u)⟩
    exact h.congr (by evt [rf.pd_atU u j] with he; exact he.symm) (by evt []; rfl)
  | zero =>
    by_contra! hn
    apply h
    let s : ℋ (Set (Z (d+1))) := {j | tailZ j = k}
    have hz := (rf.project s).negl_time hu hl 0 fun v hv =>
      (not_not.mp (hn v hv)).congr (select_zero rf k v)
    apply hz.congr
    evt [rf.pd_project s 0, select_zero (rf.pd 0) k u] with h he
    rw [h, he]

/-! ## Spectral characterization of anisotropic derivative bounds

Even for a single direction. Costs `K^a` only charged on derivatives.
Here is the `Sob.Fourier.RegT` API in terms of `Spec` and `SupT`.
-/

lemma SupT.mono (h : K.SupT a f) (hab : a ≤ b) : K.SupT b f := /-impl-/
  fun x => (h x).mono hab

lemma SupT.add (hf : K.SupT a f) (hg : K.SupT a g) :
    K.SupT a (f+g) := /-impl-/
  fun x => (hf x).add (hg x)

lemma SupT.mul (hf : K.SupT a f) (hg : K.SupT b g) :
    K.SupT (a+b) (f*g) := /-impl-/
  fun x => (hf x).mul (hg x)

lemma SupT.fc {a : ℝ} (h : K.SupT a f) (k : ℋ (Z d)) :
    K.Bd a (fc f k) := /-impl-/
  RegT.bd_fc_of_values h k

lemma Spec.bd_coord {a b : ℝ} {i : Fin d} (h : K.Spec f k) (hf : K.RegT f)
    (hb : ∀ n : ℕ, K.SupT (b + n*a) (pds (List.replicate n i) f)) :
    K.Bd a (lat k i) := /-impl-/
  hf.bd_lat_of_replicate h hb

lemma lat_wt_bd {a : ℝ} (ha : 0 ≤ a) (h : K.Bd a (lat k)) : K.Bd a (wt k) := /-impl-/
  bd_wt_iff.mpr ⟨ha, h⟩

lemma RegT.sup_pd (hf : K.RegT f) {b : ℝ} (hb : K.SupT b f)
    {i : Fin d} {a : ℝ} (ha : ∀ k : ℋ (Z d), K.Spec f k → K.Bd a (lat k i)) :
    K.SupT (b + a) (pd i f) := /-impl-/
  hf.bd_pd_cap hb ha

lemma RegT.sym (hf : K.RegT f) {b : ℝ} (hb : K.SupT b f)
    (a : Fin d → ℝ) (ha : ∀ k : ℋ (Z d), K.Spec f k → ∀ i, K.Bd (a i) (lat k i))
    (x : ℋ (X d)) :
    K.g.Sym ⊤ f x (fun i => K.val ^ a i) (K.val ^ b) := /-impl-/
  hf.sym_caps hb a ha x

lemma regT_sym_iff (hp : Ev (Per f)) (a : Fin d → ℝ) (b : ℝ) :
    (∀ x : ℋ (X d), K.g.Sym ⊤ f x (fun i => K.val ^ a i) (K.val ^ b)) ↔
     K.RegT f ∧ K.SupT b f ∧
      ∀ k : ℋ (Z d), K.Spec f k → ∀ i, K.Bd (a i) (lat k i) := /-impl-/
  RegT.sym_caps_iff hp a b

end Scale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
