module

public import OAI.AlgebraicGeometry.Langlands.Betti.Anti
public import OAI.AlgebraicGeometry.Langlands.Betti.Scalar

/-!
Pullback of forms along antiholomorphic maps. This pullback is still
complex *linear*, and swaps degrees.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology
open scoped ContDiff
variable {n : ℕ}

def starV : V n →L[ℝ] V n where
  toFun := star
  map_add' := star_add
  map_smul' r v := by simp [star_smul]
  cont := continuous_star

lemma cd_star (x : V n) : ContDiffAt ℝ ∞ star x :=
  starV.contDiff.contDiffAt

lemma deriv_star (x : V n) : fderiv ℝ star x = starV :=
  starV.hasFDerivAt.fderiv

namespace Blade

/-- Pull along conjugation of coordinates. -/
def swap : Blade n →ₐ[ℂ] Blade n := pull starV

lemma swap_swap (a : Blade n) : swap (swap a) = a := by
  have h : (starV (n := n)).comp starV = .id _ _ :=
    ContinuousLinearMap.ext fun _ => star_star _
  rw [swap, ← pull_comp, h, pull_id]

lemma swap_dz (i : Fin n) : swap (dz i) = db i :=
  pull_cov starV (Cot.z i)

lemma swap_db (i : Fin n) : swap (db i) = dz i := by
  rw [← swap_dz, swap_swap]

lemma paint_swap (f : ℕ → ℕ → ℂ) (a : Blade n) :
    paint f (swap a) = swap (paint (fun p q => f q p) a) := by
  induction a using induction_z generalizing f with
  | one => simp [paint_one]
  | add _ _ h g => simp only [map_add, h, g]
  | smul _ _ h => simp only [map_smul, h]
  | dz _ _ h => simp only [map_mul, swap_dz, paint_db_mul, paint_dz_mul, h]
  | db _ _ h => simp only [map_mul, swap_db, paint_dz_mul, paint_db_mul, h]

private lemma swap_conj {m} {h : V m → V n} {z} (hh : DifferentiableAt ℝ h z)
    (a : Blade n) :
    swap (pull (fderiv ℝ (star ∘ h ∘ star) (star z)) a) =
      pull (fderiv ℝ h z) (swap a) := by
  have hh' : DifferentiableAt ℝ h (star (star z)) := by rwa [star_star]
  have hs := cdDiff (cd_star (star z))
  rw [fderiv_comp _ (cdDiff (cd_star _)) (hh'.comp _ hs),
    fderiv_comp _ hh' hs, star_star, deriv_star, deriv_star, pull_comp, pull_comp]
  exact swap_swap _

lemma subst_star (a : V n → Blade n) (z) :
    subst star a z = swap (a (star z)) := by
  rw [subst, deriv_star]; rfl

end Blade

variable {X Y Z : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y] [TopologicalSpace Z] [PlotSpace Z]
  {f : X → Y} {g : Y → Z}
  {p : V n → X} {z : V n}

namespace Form

private def viaAnti (f : X → Y) (a : Form Y) : Raw X :=
  fun _ p z => Blade.swap (a.ev (f ∘ p ∘ star) (star z))

private lemma viaAnti_regular (hf : Anti f) (a : Form Y) (x) :
    (viaAnti f a).Regular x where
  cd _ _ _ _ hp := cdLinC Blade.swap.toLinearMap
    ((a.cd (hf.plot hp)).comp _ (cd_star _))
  rule := by
    intro _ _ p q h z _ hp hh hq
    have he : (star ∘ h ∘ star) (star z) = star (h z) := by simp
    have hp' : Plot (f ∘ p ∘ star) ((star ∘ h ∘ star) (star z)) := by
      rw [he]
      exact hf.plot hp
    have hq' : f ∘ q ∘ star =ᶠ[𝓝 (star z)] (f ∘ p ∘ star) ∘ (star ∘ h ∘ star) := by
      have e : q =ᶠ[𝓝 (star (star z))] p ∘ h := by rwa [star_star]
      filter_upwards [continuous_star.continuousAt.eventually e] with y hy
      simp only [Function.comp_apply, hy, star_star]
    unfold viaAnti
    rw [a.rule hp' (analyticAt_conjugate hh) hq', he,
      Blade.swap_conj hh.restrictScalars.differentiableAt]

private def antiPull' (hf : Anti f) (a : Form Y) : Form X :=
  (viaAnti f a).form (viaAnti_regular hf a)

private lemma ev_antiPull' (hf : Anti f) (a : Form Y) (hp : Plot p z) :
    (antiPull' hf a).ev p z = Blade.swap (a.ev (f ∘ p ∘ star) (star z)) :=
  (viaAnti f a).form_ev _ hp

/-- Pullback along an antiholomorphic map. -/
@[no_expose] def antiPull (hf : Anti f) : Form Y →ₐ[ℂ] Form X where
  toFun := antiPull' hf
  map_one' := ext fun _ _ _ hp => by simp [ev_antiPull' _ _ hp]
  map_zero' := ext fun _ _ _ hp => by simp [ev_antiPull' _ _ hp]
  map_add' _ _ := ext fun _ _ _ hp => by simp [ev_antiPull' _ _ hp]
  map_mul' _ _ := ext fun _ _ _ hp => by simp [ev_antiPull' _ _ hp]
  commutes' _ := ext fun _ _ _ hp => by simp [ev_antiPull' _ _ hp]

lemma ev_antiPull (hf : Anti f) (a : Form Y) (hp : Plot p z) :
    (antiPull hf a).ev p z = Blade.swap (a.ev (f ∘ p ∘ star) (star z)) :=
  ev_antiPull' hf a hp

lemma antiPull_comp_holo (hg : Anti g) (hf : Holo f) (a : Form Z) :
    antiPull (hg.comp_holo hf) a = pull hf (antiPull hg a) :=
  ext fun _ _ _ hp => by
    rw [ev_antiPull _ _ hp, ev_pull _ _ hp, ev_antiPull _ _ (hf.plot hp)]
    rfl

lemma antiPull_holo_comp (hg : Holo g) (hf : Anti f) (a : Form Z) :
    antiPull (hg.comp_anti hf) a = antiPull hf (pull hg a) :=
  ext fun _ _ _ hp => by
    rw [ev_antiPull _ _ hp, ev_antiPull _ _ hp, ev_pull _ _ (hf.plot hp)]
    rfl

lemma pull_comp_anti (hg : Anti g) (hf : Anti f) (a : Form Z) :
    pull (hg.comp hf) a = antiPull hf (antiPull hg a) :=
  ext fun _ _ _ hp => by
    rw [ev_pull _ _ hp, ev_antiPull _ _ hp, ev_antiPull _ _ (hf.plot hp),
      Blade.swap_swap]
    simp [Function.comp_def]

lemma antiPull_cc (hf : Anti f) (a : Form Y) :
    antiPull hf (cc a) = cc (antiPull hf a) :=
  ext fun _ _ _ hp => by
    rw [ev_cc, ev_antiPull _ _ hp, ev_antiPull _ _ hp, ev_cc]
    exact Blade.pull_cc ..

lemma paint_antiPull (hf : Anti f) (c : ℕ → ℕ → ℂ) (a : Form Y) :
    paint c (antiPull hf a) = antiPull hf (paint (fun p q => c q p) a) :=
  ext fun _ _ _ hp => by
    rw [ev_paint, ev_antiPull _ _ hp, ev_antiPull _ _ hp, ev_paint, Blade.paint_swap]

lemma antiPull_d (hf : Anti f) (a : Form Y) :
    antiPull hf (d a) = d (antiPull hf a) := by
  apply ext
  intro _ p z hp
  have e : (antiPull hf a).ev p =ᶠ[𝓝 z] Blade.subst star (a.ev (f ∘ p ∘ star)) :=
    hp.eventually.mono fun _ h => by rw [ev_antiPull _ _ h, Blade.subst_star]
  rw [ev_antiPull _ _ hp, ev_d _ (hf.plot hp), ev_d _ hp, Blade.δ_congr _ e,
    Blade.d_subst (Eventually.of_forall cd_star) (a.cd (hf.plot hp)),
    Blade.subst_star]

lemma antiPull_mem_band {P Q : ℕ → ℕ → Prop} (hf : Anti f) {a : Form Y}
    (ha : a ∈ band Y P) (h : ∀ ⦃p q⦄, P p q → Q q p) :
    antiPull hf a ∈ band X Q := by
  rw [mem_band']
  intro c hc
  rw [paint_antiPull, mem_band'.mp ha, map_zero]
  exact fun _ _ hp => hc (h hp)

lemma antiPull_mem_grade (hf : Anti f) {a : Form Y} {k} (ha : a ∈ grade Y k) :
    antiPull hf a ∈ grade X k :=
  antiPull_mem_band hf ha (fun _ _ h => (Nat.add_comm ..).trans h)

lemma antiPull_fil (hf : Anti f) {a : Form Y} {k} (ha : a ∈ fil Y k) :
    cc (antiPull hf a) ∈ fil X k :=
  cc_mem_band
    (antiPull_mem_band (Q := fun _ q => k ≤ q) hf ha (fun _ _ h => h))
    (fun _ _ h => h)

end Form

lemma PSmooth.comp_anti {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Y → E} (hg : PSmooth g) (hf : Anti f) :
    PSmooth (g ∘ f) := by
  intro _ _ p z _ hp
  simpa [Function.comp_def] using (hg.plot (hf.plot hp)).comp z (cd_star _)

lemma Form.antiPull_c (hf : Anti f) {g : Y → ℂ} (hg : PSmooth g) :
    antiPull hf (c hg) = c (hg.comp_anti hf) :=
  ext fun _ _ _ hp => by simp [ev_antiPull _ _ hp]

end OAI.AlgebraicGeometry.Langlands.Betti
