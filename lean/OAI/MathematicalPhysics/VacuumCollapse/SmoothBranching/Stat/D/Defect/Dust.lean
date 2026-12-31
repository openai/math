module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Defect.Tail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts

/-!
# Cap terms of the polynomial defect

Along with Einstein equation we must solve the conservation law for
the cap stress. In lowered form its operator is bilinear (`dust`),
so the defect to estimate is polynomial, but there are several issues
of derivative gain.

* On the leading packet the two linear terms combine to give terms
  **without** derivatives plus one involving just the Lorenz combination,
  small by the trace analysis.
* On the quadratic term the pure form is a divergence + lower order,
  so that even at negative Sobolev order we can always trade the size-cost
  of a derivative for one unit of regularity.
* For the remaining terms containing the rough cap correction, we likewise
  rewrite the operator to keep derivatives off the perturbed metric, and
  use tame estimates. The two-level gauges and the price for multiplication
  by the perturbed metric at **positive** regularity let us stay with
  integer-order estimates in these steps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Defect

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl Render Micro
open scoped Matrix.Norms.Elementwise Render.ModuleShortcut
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open Filter
open scoped Topology ContDiff

local notation "N" => Freq.N

open EAlg WJ Render.Gravity Matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev CleanCoef (f : Hy (V 4 → E)) := CNice sharp 1 1 f

variable [Freq]

abbrev Cost (s t : ℝ) (A : Hy ℝ) (f : Hy (V 4 → E)) := f ≲g[subpow, twoG N s t] A

variable {f f' : Hy (V 4 → E)} {g : Hy (V 4 → F)} {s t s' t' : ℝ} {A B : Hy ℝ}

theorem CleanCoef.smooth [Later] (h : CleanCoef f) (k : ℕ) : C k 1 f :=
  C.of_cd ((h.cdGauge k).mono sharp_le)

namespace Cost

theorem trans (hf : Cost s t A f) (h : A ≲ₛ B) : Cost s t B f := GBound.trans hf h

theorem congr (hf : Cost s t A f) (h : Ev (f = f')) : Cost s t A f' := GBound.congr hf h

theorem add (hf : Cost s t A f) (hg : Cost s t A f') : Cost s t A (f + f') := twoG_evValid.add hf hg

theorem sub (hf : Cost s t A f) (hg : Cost s t A f') : Cost s t A (f - f') := twoG_evValid.sub hf hg

theorem scale (hf : Cost s t A f) (a : ℝ) : Cost s t A (a • f) := by
  simpa only [one_mul] using twoG_evValid.smul (subpow.of_bound (.const a)) hf

theorem sum {ι : Type} [Fintype ι] {f : Hy (ι → V 4 → E)} (hf : ∀ i, Cost s t A (f i)) :
    Cost s t A (fun x => ∑ i, f i x) :=
  (twoG_evValid.sum (t := Finset.univ) (fun i _ => hf i)).congr
    (.of_forall (funext fun _ => Finset.sum_apply ..))

theorem both :
    Cost s t A f ↔ (f ≲g[subpow, hLoc s] A) ∧ f ≲g[subpow, hLoc t] (N ^ (t - s) * A) :=
  gbound_twoG Freq.huge.pos

theorem change (hf : Cost s t A f) (hz : Ev (f' 0 = 0))
    (h : Ev (∀ z, z ≠ 0 → f' z = f z)) : Cost s t A f' := by
  refine hf.congr ?_
  filter_upwards [(both.mp hf).1.loc_at_zero, hz, h] with _ h₀ h₀' h
  exact funext fun z => if hz : z = 0 then by simp only [hz, h₀, h₀'] else (h z hz).symm

theorem isCd [FiniteDimensional ℝ E] (hf : Cost s t A f) (k : ℕ) (hk : k + 2 < t) : Ev (IsCd k f) :=
  (both.mp hf).2.loc_isCd (by push_cast; linarith only [hk])

theorem shrink (hf : Cost s t A f) (hs : s' ≤ s) (hb : s' ≤ t') (ht : t' ≤ t) : Cost s' t' A f :=
  hf.map (wide.mono fun h _ h' => twoG_mono (by positivity) hb ht (twoG_weaken h h' hs))

theorem raise (hf : Cost s t A f) (hs : s ≤ s') (ht : s' ≤ t) : Cost s' t (N ^ (s' - s) * A) f :=
  gbound_twoG_raise Freq.huge.pos hf (.of_forall hs) (.of_forall ht)

theorem deriv [DilationAPI] (hf : Cost s t A f) (hc : Ev (IsCd 1 f)) (i : Ix) :
    Cost (s - 1) (t - 1) A (rpd i f) := by
  obtain ⟨hl, hh⟩ := both.mp hf
  rw [both, sub_sub_sub_cancel_right]
  exact ⟨hl.loc_rpd hc i, hh.loc_rpd hc i⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  [DilationAPI] [TorBoxAPI] [Later]

private theorem loc_mul (L : F →L[ℝ] E →L[ℝ] G) (hf : f ≲g[subpow, hLoc t] A) (hg : CleanCoef g) :
    (fun x => L (g x) (f x)) ≲g[subpow, hLoc t] A := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (max t (-t)))
  rw [max_lt_iff, max_lt_iff] at hn
  simpa only [mul_one] using! hf.loc_bilin ((hg.cdGauge n).mono sharp_le).cd_loc L.flip
    (u := t) (Or.inl ⟨by linarith, le_rfl, hn.2.1.le, by push_cast; linarith⟩)

theorem mul (L : F →L[ℝ] E →L[ℝ] G) (hf : Cost s t A f) (hg : CleanCoef g) :
    Cost s t A (fun x => L (g x) (f x)) :=
  both.mpr ⟨loc_mul L (both.mp hf).1 hg, loc_mul L (both.mp hf).2 hg⟩

theorem bi (L : E →L[ℝ] F →L[ℝ] G) (hf : Cost s t A f) (hg : CleanCoef g) :
    Cost s t A (fun x => L (f x) (g x)) :=
  hf.mul L.flip hg

end Cost

abbrev Plus (k : ℕ) := Cost (E := E) sExp k
abbrev Minus (k : ℕ) := Cost (E := E) (sExp - 1) (k - 1)

variable {k : ℕ}

theorem Plus.minus (hf : Plus k A f) (hk : 1 ≤ k) : Minus k A f :=
  hf.shrink (by linarith) (sub_le_sub_right (sExp_le hk) _) (by linarith)

theorem Plus.toH (hf : Plus k A f) : H k A f :=
  hf.shrink (by norm_num [sExp]) (by positivity) le_rfl

theorem H.toMinus (hf : H (k - 1) A f) (hk : 1 ≤ k) : Minus k A f :=
  Cost.shrink hf (by norm_num [sExp]) (sub_le_sub_right (sExp_le hk) _)
    (by rw [Nat.cast_sub hk, Nat.cast_one])

variable {d : Hy Core}

section
open SmoothBranching.Extensions
omit [Freq]

theorem CleanCoef.deriv (h : CleanCoef f) (i : Ix) : CleanCoef (rpd i f) := by
  simpa only [mul_one] using h.rpd .rfl i

theorem CleanCoef.jet (h : CleanCoef f) : CleanCoef (rj1 f) :=
  h.prodMk (CNice.pi fun i => h.deriv i)

theorem direction (i : Ix) : CleanCoef (fun x => dir x i) := cnice_dir.apply i

abbrev Record := Jet1 (Ten ℝ) × Jet1 (Ten ℝ) × V 4
def record (d : Core) (x : V 4) : Record := (rj1 d.g x, rj1 d.stress x, dir x)

theorem coef_clean (hd : Background d) (Φ : Record → E)
    (hΦ : ∀ r, (EAlg.mat r.1.1).det ≠ 0 → ContDiffAt ℝ ∞ Φ r) :
    CleanCoef (post Φ (record d)) := by
  have h : CleanCoef (record d) :=
    (CleanCoef.jet hd.g).prodMk ((CleanCoef.jet hd.stress).prodMk cnice_dir)
  refine CNice.puncture fun x hx => ?_
  have hh := (Halo.univ_of_norm (h.val x)).preimage (f := fun r : Record => r.1.1)
    (fun _ _ => continuousAt_fst.fst) (hd.metric hx)
  refine NiceAt.comp (NiceAt.one_iff.mpr (hh.allJetAt (fun y hy => hΦ y hy.det_ne)))
    (.of_forall one_ne_zero) ?_
  simp only [inv_one]
  exact h.niceAt hx

def Jcoef (d : Core) := puncture fun x => stressJ (d.g x) (d.stress x)
def DJcoef (d : Core) (i) := puncture fun x => stressDJ (rj1 d.g x) (rj1 d.stress x) i
def Scoef (d : Core) := puncture fun x => stressLinear (dir x) (rj1 d.g x) (rj1 d.stress x)
def Lcoef (d : Core) (i) := puncture fun x => lorenz (d.g x) (Pi.single i 1)
def Icoef (d : Core) := puncture fun x => (EAlg.mat (d.g x))⁻¹

variable (hd : Background d)
include hd

theorem J_clean : CleanCoef (Jcoef d) :=
  coef_clean hd (fun r => stressJ r.1.1 r.2.1.1) fun _ =>
    stressJ_cd contDiffAt_fst.fst contDiffAt_snd.fst.fst

theorem DJ_clean (i) : CleanCoef (DJcoef d i) :=
  coef_clean hd (fun r => stressDJ r.1 r.2.1 i) fun _ h =>
    (contDiffAt_pi.mp (stressDJ_cd contDiffAt_fst contDiffAt_snd.fst h)) i

theorem S_clean : CleanCoef (Scoef d) :=
  coef_clean hd (fun r => stressLinear r.2.2 r.1 r.2.1) fun _ =>
    stressLinear_cd contDiffAt_snd.snd contDiffAt_fst contDiffAt_snd.fst

theorem L_clean (i) : CleanCoef (Lcoef d i) :=
  coef_clean hd (fun r => lorenz r.1.1 (Pi.single i 1)) fun _ =>
    lorenz_cd contDiffAt_fst.fst contDiffAt_const

theorem I_clean : CleanCoef (Icoef d) :=
  coef_clean hd (fun r => (EAlg.mat r.1.1)⁻¹) fun _ =>
    (EAlg.mat.contDiff.contDiffAt.comp _ contDiffAt_fst.fst).matrix_inv

end

omit [Freq] in
theorem Jcoef_mul (d : Core) (h : Tensor) : (fun x => mulVecB (Jcoef d x) (h x)) = impost d h := by
  funext x
  by_cases hx : x = 0
  · simp [impost, Jcoef, hx]
  · simp [impost, Jcoef, puncture_eq _ hx, mulVecB_apply]

omit [Freq] in
theorem harmonic_eq (d : Core) (h : Tensor) :
    harmonic d h = fun x => ∑ i, mulVecB (Lcoef d i x) (rpd i h x) := by
  funext x
  by_cases hx : x = 0
  · simp [harmonic, hx]
  · simp [harmonic, Lcoef, puncture_eq _ hx, mulVecB_apply]

variable [Later] {x : Hy Tensor}

theorem C.impost (hx : C k A x) (hd : Background d) : C k A (impost d x) := by
  simpa only [one_mul, ← Jcoef_mul] using ((J_clean hd).smooth k).bi mulVecB hx

variable [DilationAPI]

theorem H.impost (hx : H k A x) (hd : Background d) : H k A (impost d x) := by
  simpa only [one_mul, ← Jcoef_mul] using ((J_clean hd).smooth k).mulH mulVecB hx

variable [TorBoxAPI]

theorem Cost.impost (hx : Cost s t A x) (hd : Background d) : Cost s t A (impost d x) := by
  simpa only [← Jcoef_mul] using hx.mul mulVecB (J_clean hd)

theorem Plus.harmonic (hx : Plus k A x) (hc : Ev (IsCd 1 x)) (hd : Background d) :
    Minus k A (harmonic d x) := by
  simp only [harmonic_eq]
  refine Cost.sum (f := fun i z => mulVecB (Lcoef d i z) (rpd i x z)) fun i => ?_
  have h := (hx.deriv hc i).mul mulVecB (L_clean hd i)
  exact h

variable [StressAPI]

theorem cross (hd : Background d) (hx : Minus k A x) (hh : Minus k A (harmonic d x))
    (hk : 8 ≤ k) :
    Minus k A (dust d.g (impost d x) + dust x d.stress) := by
  have h := (hx.mul mulVecB (S_clean hd)).sub
    ((hh.mul mulVecB (hd.stress.map dualMat)).mul mulVecB (hd.g.map EAlg.mat))
  refine h.change (.of_forall (by simp [dust_zero])) ?_
  have hk' : 8 ≤ (k : ℝ) := by exact_mod_cast hk
  have cd : (2 : ℕ) + 2 < (k : ℝ) - 1 := by push_cast; linarith only [hk']
  filter_upwards [hd.good, (CleanCoef.smooth hd.g 2).isCd, (CleanCoef.smooth hd.stress 2).isCd,
    hx.isCd 2 cd, (hx.impost hd).isCd 2 cd] with _ gd g s h hx
  intro z hz
  simp only [Pi.sub_apply, Pi.add_apply, Scoef, puncture_eq _ hz, mulVecB_apply]
  exact dust_cross hz gd g s h hx

variable {h σ : Hy Tensor}

omit [StressAPI] in
theorem dust_bound (hk : 8 ≤ k) (hc : Ev (IsCd 2 h)) (hs : Ev (IsCd 2 σ))
    (hp : ∀ L : Ten ℝ →L[ℝ] Ten ℝ →L[ℝ] V 4, Plus k A (fun x => L (h x) (σ x)))
    (hr : ∀ i, Minus k A (fun x => pair i (h x) (rpd i σ x))) :
    Minus k A (dust h σ) := by
  have he : (1 : ℕ) + 2 < (k : ℝ) := by exact_mod_cast (show 1 + 2 < k by omega)
  have bound (i : Ix) :=
    (((hp (drag i - pair i)).deriv ((hp _).isCd 1 he) i).add (hr i)).sub
      ((((hp (drag i)).minus (by omega)).mul (.lsmul ℝ ℝ) (direction i)).scale 2)
  refine (Cost.sum bound).change (.of_forall (dust_zero ..)) ?_
  filter_upwards [hc, hs] with _ hc hs
  intro z hz
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_smul, ContinuousLinearMap.lsmul_apply]
  exact dust_div hz (hc.contDiffAt hz) (hs.contDiffAt hz)

omit [StressAPI] in
theorem Plus.dust_stress (hk : 8 ≤ k) (hd : Background d) (hx : Plus k A x) :
    Minus k A (dust x d.stress) := by
  refine dust_bound hk (hx.isCd 2 (by exact_mod_cast (show 2 + 2 < k by omega)))
    (CleanCoef.smooth hd.stress 2).isCd (fun L => hx.bi L hd.stress) ?_
  intro i
  exact Plus.minus (hx.bi (pair i) (CleanCoef.deriv hd.stress i)) (by omega)

theorem dust_diagonal (hk : 8 ≤ k) (hd : Background d)
    (hc : Ev (IsCd 2 h)) (hs : Ev (IsCd 2 (impost d h)))
    (hp : ∀ L : Ten ℝ →L[ℝ] Ten ℝ →L[ℝ] V 4, Plus k A (fun x => L (h x) (impost d h x)))
    (hr : ∀ i, Plus k A (fun x => pair i (h x) (mulVecB (DJcoef d i x) (h x)))) :
    Minus k A (dust h (impost d h)) := by
  have he : (1 : ℕ) + 2 < (k : ℝ) := by exact_mod_cast (show 1 + 2 < k by omega)
  have h₁ (i : Ix) :=
    (hp (drag i - (2 : ℝ)⁻¹ • pair i)).deriv ((hp _).isCd 1 he) i
  have h₂ (i : Ix) :=
    Plus.minus (((hr i).scale 2⁻¹).sub (((hp (drag i)).mul (.lsmul ℝ ℝ) (direction i)).scale 2)) (by omega)
  refine ((Cost.sum h₁).add (Cost.sum h₂)).change (.of_forall (dust_zero ..)) ?_
  filter_upwards [hc, hs, hd.good, (CleanCoef.smooth hd.g 2).isCd, (CleanCoef.smooth hd.stress 2).isCd]
    with _ hc hs gd g s
  intro z hz
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_smul, DJcoef, puncture_eq _ hz,
    ContinuousLinearMap.lsmul_apply, mulVecB_apply]
  exact dust_pure hz gd g s hc hs

/-! ## The rough metric product -/

variable {t : Tune}

structure Pert (t : Tune) (k : ℕ) (h : Hy Tensor) : Prop where
  tune : t.Good
  big : 1000 ≤ k
  peak : C (midLevel k) N⁻¹ h
  /-- The high Sobolev factor is either smooth, or very small in scaled `H`. -/
  split : ∃ l : Hy Tensor, C k N⁻¹ l ∧ H k (N ^ (-2 - sExp - t.δ / 2)) (h - l)

section
omit [Later] [TorBoxAPI] [StressAPI]

omit [DilationAPI] in
theorem pert_split (ht : t.Good) (hk : RunLevel t k) {y : Hy Y} (hx : C k N⁻¹ x)
    (hs : Cushioned t k y.u 1) : Pert t k (pert x y) := by
  have hb := hk.big
  have hm : midLevel k ≤ k := by unfold midLevel; omega
  obtain ⟨l, hl, hc, hs⟩ := hs
  have low := ((C.lower hl (Nat.le_add_left ..)).trans (by dgrow [ht.powers])).add hx
  refine ⟨ht, by omega, ?_, l + x, low, ?_⟩
  · simpa only [pert, ← add_assoc, sub_add_cancel] using
      (C.trans hc (by dgrow [ht.powers])).add (low.lower hm)
  · simp only [pert, add_sub_add_right_eq_sub]
    exact (Cost.shrink hs le_rfl (by positivity) (by linarith)).trans (by dgrow [ht.powers])

omit [DilationAPI] in
theorem Pert.sob (hp : Pert t k h) : H k N⁻¹ h := by
  obtain ⟨l, hl, hs⟩ := hp.split
  simpa only [sub_add_cancel] using (hs.trans (by dgrow [hp.tune.powers])).add hl.toH

theorem Pert.multiply (hp : Pert t k h) (L : Ten ℝ →L[ℝ] Ten ℝ →L[ℝ] V 4)
    {j : ℕ} (hj : k - 1 ≤ j) (hjk : j ≤ k) (hx : H j A x) :
    H j (N ^ (-sExp - t.δ / 4) * A) (fun z => L (h z) (x z)) := by
  have hb := hp.big
  have hm : (midLevel k : ℝ) + 4 ≤ j := by
    exact_mod_cast (show midLevel k + 4 ≤ j by unfold midLevel; omega)
  have hc := hx.toC (s := 2 + t.δ / 4) (by linarith only [hp.tune.δ_pos])
    (i := midLevel k) (by
      have := hp.tune.ag.2
      rw [gap] at this
      linarith only [hm, this, hp.tune.delta.2])
  obtain ⟨l, hl, hs⟩ := hp.split
  have ht := hp.peak.sub (hl.lower (by unfold midLevel; omega))
  refine H.congr (H.add ((hs.lower hjk).tame L hx ht hc (by unfold midLevel; omega)
    (by dgrow [hp.tune.powers]) (by dgrow [hp.tune.powers]))
    (((hl.lower hjk).mulH L hx).trans (by dgrow [hp.tune.powers]))) ?_
  exact .of_forall (funext fun z => by simp)

theorem Pert.paired (hp : Pert t k h) (L : Ten ℝ →L[ℝ] Ten ℝ →L[ℝ] V 4)
    (hx : H k N⁻¹ x) (hc : C (midLevel k) N⁻¹ x) :
    Plus k (defectRate t) (fun z => L (h z) (x z)) := by
  have hv := hp.sob.tame L hx hp.peak hc (by unfold midLevel; omega) .rfl .rfl
  exact (hv.to_plus ((by decide : 1 ≤ 1000).trans hp.big)).trans
    (by dgrow [hp.tune.powers] unfolding [defectRate])

end

theorem Pert.pure (hp : Pert t k h) (hd : Background d) :
    Minus k (defectRate t) (dust h (impost d h)) := by
  have hb := hp.big
  have hc : 2 ≤ midLevel k := by unfold midLevel; omega
  refine dust_diagonal (by omega) hd ((hp.peak.lower hc).isCd)
    (((hp.peak.impost hd).lower hc).isCd)
    (fun L => hp.paired L (hp.sob.impost hd) (hp.peak.impost hd)) ?_
  intro i
  have dj := DJ_clean hd i
  apply hp.paired
  · simpa only [one_mul] using (dj.smooth k).mulH mulVecB hp.sob
  · simpa only [one_mul] using (dj.smooth _).bi mulVecB hp.peak

def allowance (t : Tune) : Hy ℝ := N ^ (5 * t.beta) * radius N t.δ

omit [StressAPI] in
theorem Pert.rough (hp : Pert t k h) (hs : Plus k (allowance t) σ) :
    Minus k (defectRate t) (dust h σ) := by
  have hb := hp.big
  have hk : 1 ≤ k := by omega
  refine dust_bound (by omega) ((hp.peak.lower (show 2 ≤ midLevel k by unfold midLevel; omega)).isCd)
    (hs.isCd 2 (by exact_mod_cast (show 2 + 2 < k by omega))) (fun L => ?_) (fun i => ?_)
  · have hv := hp.multiply L (by omega) le_rfl hs.toH
    exact (hv.to_plus hk).trans (by dgrow [hp.tune.powers] unfolding [defectRate, allowance])
  · have hv := hs.deriv (hs.isCd 1 (by exact_mod_cast (show 1 + 2 < k by omega))) i
    have h' : H (k - 1) (N ^ (0 - (sExp - 1)) * allowance t) (rpd i σ) := by
      have hu : (0 : ℝ) ≤ k - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
      unfold H
      simp only [Nat.cast_sub hk, Nat.cast_one]
      exact hv.raise (by norm_num [sExp]) hu
    exact ((hp.multiply (pair i) le_rfl (by omega) h').toMinus hk).trans
      (by dgrow [hp.tune.powers] unfolding [defectRate, allowance])

variable {cal : Hy Calendar} {y : Hy Y}

theorem Pert.dust_all (hp : Pert t k (pert x y)) (hd : Background d) (hy : BudgetY cal t d k y) :
    Minus k (defectRate t) (dust (pert x y) (y.c + impost d x)) := by
  have hk : 1 ≤ k := (by decide : 1 ≤ 1000).trans hp.big
  have hu : Plus k (allowance t) y.u :=
    Cost.shrink (sob_of_y hp.tune hy.soft hk)
      (by linarith) (sExp_le hk) (by linarith)
  have hc : Plus k (allowance t) y.c :=
    (gbound_yG.mp hy.soft).2.2.2.1.trans (by dgrow [hp.tune.powers] unfolding [allowance])
  refine ((hp.rough (hc.sub (hu.impost hd))).add (hp.pure hd)).congr (.of_forall ?_)
  intro
  unfold pert
  rw [← (dust_right _).map_add, (impost_linear d).map_add, ← add_assoc, sub_add_cancel]

omit [StressAPI] in
theorem Cost.lift {v : Hy VField} (hv : Minus k A v) (hd : Background d) : Minus k A (lift d.g v) := by
  refine (hv.mul mulVecB (I_clean hd)).congr ?_
  have hz := (both.mp hv).1.loc_at_zero
  filter_upwards [hz] with _ hz
  funext z
  by_cases h : z = 0
  · simp [h, hz, Defect.lift]
  · simp [Icoef, puncture_eq _ h, mulVecB_apply, Defect.lift]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Defect
