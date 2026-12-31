module

public import OAI.MathematicalPhysics.NewtonianGravity.CoreNC
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Range
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.NewtonianGravity.NC.At

/-!
# Geometric buffers for programmable encounters

Tools to enlarge environment sets and change arguments by a small amount
while retaining the geometric conditions (at the cost of some margin).
See especially `Dim.Bounded.buffer` and `Dim.Bounded.geometry_buffer`.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Set Metric Filter
open scoped FastNormed FastBox FastBoxCLM FastCoord
set_option maxSynthPendingDepth 3

variable {D : Dim}

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

lemma lip_buffer [CompleteSpace F] {K : Set E} (hK : IsCompact K)
    {f : E → F} (h : AnalyticOnNhd ℝ f K) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ > 0, ∀ p ∈ K, ∀ q, dist q p ≤ δ →
      dist (f q) (f p) ≤ C * dist q p := by
  let := FiniteDimensional.proper_real E
  obtain ⟨δ, hδ, m⟩ := hK.exists_cthickening_subset_open (isOpen_analyticAt ℝ f) h
  have hl : LocallyLipschitzOn (cthickening δ K) f := by
    intro x hx
    obtain ⟨C, s, hs, h⟩ := (show AnalyticAt ℝ f x from m hx).contDiffAt.exists_lipschitzOnWith
    exact ⟨C, s, mem_nhdsWithin_of_mem_nhds hs, h⟩
  obtain ⟨C, hC⟩ := hl.exists_lipschitzOnWith_of_compact hK.cthickening
  refine ⟨↑C + 1, by positivity, δ, hδ, fun p hp q hq => ?_⟩
  have mq : q ∈ cthickening δ K := mem_cthickening_of_dist_le _ _ _ _ hp hq
  exact (hC.dist_le_mul q mq p (self_subset_cthickening _ hp)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

lemma dist_buffer [CompleteSpace F] {K : Set E} (hK : IsCompact K)
    {f : E → F} (h : AnalyticOnNhd ℝ f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, ∀ q, dist q p ≤ δ * r →
      dist (f q) (f p) ≤ ε * r := by
  obtain ⟨C, hC, δ, hδ, h⟩ := lip_buffer hK h
  refine ⟨min δ (ε / C), by positivity, fun p hp r hr q hq => ?_⟩
  have hd := hq.trans
    (mul_le_mul (min_le_left _ _) hr.2 hr.1 hδ.le)
  rw [mul_one] at hd
  apply (h p hp q hd).trans
  exact (mul_le_mul_of_nonneg_left hq hC.le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hC).mp (min_le_right ..)) hr.1)

end

namespace Prony.Scene

open Harmonic
open scoped Topology
variable {n d : ℕ}
noncomputable section

local instance : Fintype (Labels n) := Fintype.ofFinite _

/-- Package exactly the quantities used to test Geometry, before taking
norms, as an analytic function. -/
private def fields (p : Scene n d) := fun i =>
  (p.node i, p.transverse i, (fun o => p.vertical o i),
    fun j => wedge (p.X i) (p.X j))

private lemma analyticAt_fields {p : Scene n d} (h : ∀ i, p.X i ≠ 0) :
    AnalyticAt ℝ fields p :=
  AnalyticAt.pi fun i =>
    (smooth_node (h i)).analyticAt.prod <|
      (smooth_transverse (h i)).analyticAt.prod <|
        (AnalyticAt.pi fun o => (smooth_vertical (h i) o).analyticAt).prod <|
          AnalyticAt.pi fun j => (wedge.analyticAt_bilinear _).comp
            ((smooth_X i).contDiffAt.analyticAt.prod (smooth_X j).contDiffAt.analyticAt)

variable {C C' r r' : ℝ} {o : Labels n} {p : Scene n d}

lemma Geometry.mono (h : p.Geometry C r o) (hC : 0 < C) (hc : C ≤ C') (hr : r' ≤ r) :
    p.Geometry C' r' o where
  node i := (inv_anti₀ hC hc).trans (h.node i)
  gap i j hij := (inv_anti₀ hC hc).trans (h.gap i j hij)
  rank hd := by obtain ⟨i, j, t⟩ := h.rank hd; exact ⟨i, j, hr.trans t⟩
  vertical hd i := hr.trans (h.vertical hd i)
  slope hd i := (h.slope hd i).trans (mul_le_mul_of_nonneg_right hc
    (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h.slope hd i)) hC))

private lemma slope_aux {a a' b b' : ℝ} (hc : 1 ≤ C) (hr : 0 ≤ r)
    (ha : a' - a ≤ r / 4) (hb : b - b' ≤ r / 4) (hv : r ≤ b) (hs : a ≤ C * b) :
    a' ≤ 2 * C * b' := by
  have h : r / 4 ≤ 2 * b' - b := by linarith only [hb, hv, hr]
  have h' := mul_le_mul hc h (by positivity) (zero_le_one.trans hc)
  linarith only [ha, hs, h']

private lemma norm_close {E : Type} [SeminormedAddCommGroup E] {x y : E} {ε : ℝ}
    (h : dist x y ≤ ε) : -ε ≤ ‖x‖ - ‖y‖ ∧ ‖x‖ - ‖y‖ ≤ ε := by
  rw [dist_eq_norm] at h
  exact abs_le.mp ((dist_norm_norm_le _ _).trans h)

private lemma Geometry.perturb_aux {ε : ℝ} {q : Scene n d}
    (h : p.Geometry C r o) (hc : 1 ≤ C) (hr : 0 ≤ r)
    (hm : ε ≤ C⁻¹ / 4) (he : ε ≤ r / 4) (hd : dist (fields q) (fields p) ≤ ε) :
    q.Geometry (2 * C) (r / 2) o := by
  have hf i := (dist_le_pi_dist (fields q) (fields p) i).trans hd
  simp only [fields, Prod.dist_eq, max_le_iff] at hf
  have node i := norm_close (hf i).1
  have vv i : p.vertical o i - q.vertical o i ≤ r / 4 := by
    have hv := ((dist_le_pi_dist _ _ o).trans (hf i).2.2.1).trans he
    rw [dist_comm] at hv
    exact (abs_le.mp hv).2
  have eq : (2 * C)⁻¹ = C⁻¹ / 2 := by rw [mul_inv_rev, div_eq_mul_inv]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [eq]; linarith only [h.node i, node i, hm]
  · intro i j hij
    rw [eq]; linarith only [h.gap i j hij, node (o.perm i), node (o.perm j), hm]
  · intro d i
    linarith only [h.vertical d i, vv i, hr]
  · intro d i
    exact slope_aux hc hr ((norm_close (hf i).2.1).2.trans he) (vv i)
      (h.vertical d i) (h.slope d i)
  · intro d
    obtain ⟨i, j, t⟩ := h.rank d
    refine ⟨i, j, ?_⟩
    have w := norm_close ((dist_le_pi_dist _ _ j).trans (hf i).2.2.2)
    linarith only [t, w, he, hr]

/-- On a compact set of normalized data away from the position origin,
geometric conditions persist under sufficiently small perturbations relative
to the margin (allowed to vary down to zero). -/
lemma geometry_buffer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → Scene n d} {K : Set E} (hK : IsCompact K) (hf : AnalyticOnNhd ℝ f K)
    (h : ∀ p ∈ K, ∀ i, (f p).X i ≠ 0) (hc : 1 ≤ C) :
    ∃ δ > 0, ∀ p ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, ∀ o, (f p).Geometry C r o →
      ∀ q, dist q p ≤ δ * r → (f q).Geometry (2 * C) (r / 2) o := by
  have hC := zero_lt_one.trans_le hc
  obtain ⟨δ, hδ, H⟩ := dist_buffer hK (fun p hp => (analyticAt_fields (h p hp)).comp (hf p hp))
    (show 0 < C⁻¹ / 4 by positivity)
  refine ⟨δ, hδ, fun p hp r hr o g q hd =>
    g.perturb_aux hc hr.1 ?_ ?_ (H p hp r hr q hd)⟩
  · exact mul_le_of_le_one_right (by positivity) hr.2
  · rw [div_mul_eq_mul_div]
    gcongr
    exact mul_le_of_le_one_left hr.1 (inv_le_one_of_one_le₀ hc)

lemma geometry_of_freq {X : Type*} [TopologicalSpace X] {f : X → Scene n d} {x : X}
    (hf : ContinuousAt f x) (hg : ∀ i, (f x).X i ≠ 0) {C r : ℝ}
    (h : ∃ᶠ y in 𝓝 x, ∃ o, (f y).Geometry C r o) : ∃ o, (f x).Geometry C r o := by
  obtain ⟨o, ho⟩ := frequently_exists.mp h
  have hc := (analyticAt_fields hg).continuousAt.comp hf
  have h := continuousAt_pi.mp hc
  have hn i : ContinuousAt (fun y => ‖(f y).node i‖) x := (h i).fst.norm
  have ht i : ContinuousAt (fun y => (f y).transverse i) x := (h i).snd.fst
  have hv i : ContinuousAt (fun y => (f y).vertical o i) x :=
    continuousAt_pi.mp (h i).snd.snd.fst o
  have hw i j : ContinuousAt (fun y => ‖wedge ((f y).X i) ((f y).X j)‖) x :=
    (continuousAt_pi.mp (h i).snd.snd.snd j).norm
  refine ⟨o, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun i => le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (hn i)
      (ho.mono fun _ g => g.node i)
  · exact fun i j h => le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
      ((hn (o.perm j)).sub (hn (o.perm i))) (ho.mono fun _ g => g.gap i j h)
  · exact fun d i => le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (hv i)
      (ho.mono fun _ g => g.vertical d i)
  · exact fun d i => le_of_tendsto_of_tendsto_of_frequently (ht i).norm
      (continuousAt_const.mul (hv i)) (ho.mono fun _ g => g.slope d i)
  · intro d
    have h' : ∃ᶠ y in 𝓝 x, ∃ i j, r ≤ ‖wedge ((f y).X i) ((f y).X j)‖ :=
      ho.mono fun _ g => g.rank d
    obtain ⟨i, hi⟩ := frequently_exists.mp h'
    obtain ⟨j, hj⟩ := frequently_exists.mp hi
    exact ⟨i, j, le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (hw i j) hj⟩

end
end Prony.Scene

namespace Dim.Bounded

variable {I : D.Idx} {K K' : D.Env}
variable (h : D.Bounded I K)
include h

lemma union (h' : D.Bounded I K') : D.Bounded I (K ∪ K') where
  compact := h.compact.union h'.compact
  good p hp := hp.elim (h.good p) (h'.good p)

lemma image_deck : D.Bounded I ((fun p => (p.1, D.deckBase p.2)) '' K) where
  compact := h.compact.image
    (continuous_fst.prodMk (D.deckBase.continuous.comp continuous_snd))
  good := by rintro _ ⟨p, hp, rfl⟩; exact (h.good p hp).deck

lemma cthickening : ∃ δ > 0, D.Bounded I (Metric.cthickening δ K) := by
  let := FiniteDimensional.proper_real (D.Inputs × D.Base)
  obtain ⟨δ, hδ, H⟩ := h.compact.exists_cthickening_subset_open (Inputs.isOpen_good I)
    (fun p => h.good p)
  exact ⟨δ, hδ, h.compact.cthickening, fun _ hp => H hp⟩

/-- Enlarge an environment to one stable under deck, with room. -/
lemma buffer :
    ∃ K', D.Bounded I K' ∧
      (∀ p ∈ K', (p.1, D.deckBase p.2) ∈ K') ∧
      ∃ δ > 0, Metric.cthickening δ K ⊆ K' := by
  obtain ⟨δ, hδ, g⟩ := h.cthickening
  refine ⟨_, g.union g.image_deck, ?_, δ, hδ, subset_union_left⟩
  rintro p (hp | ⟨q, hq, rfl⟩)
  · exact Or.inr ⟨p, hp, rfl⟩
  · left
    change (q.1, (q.2.1, - -q.2.2)) ∈ _
    rw [neg_neg]; exact hq

lemma geometry_buffer {C : ℝ} (hc : 1 ≤ C) :
    ∃ δ > 0, ∀ x ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, ∀ o, (x.1.cf I x.2).Geometry C r o →
      ∀ y : D.Inputs × D.Base, dist y x ≤ δ * r →
        (y.1.cf I y.2).Geometry (2 * C) (r / 2) o :=
  Prony.Scene.geometry_buffer h.compact (fun x hx => (h.good x hx).ncAt_cf.snd.1)
    (fun x hx => (h.good x hx).good_cf.nz) hc

end Dim.Bounded
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Physical buffers for near and geometry conditions in the encounter theorem

Changing a base by a power-small amount gives another admissible base upon
paying arbitrarily small slack in the exponents and enlarging the environment.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter
open scoped FastNormed FastBox FastBoxCLM FastCoord
set_option maxSynthPendingDepth 3

lemma scaleL.eventually_mul_le {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ n in atTop, C * scaleL n ^ a ≤ scaleL n ^ b := by
  filter_upwards [tendsto_atTop.mp (scaleL.tendsto_rpow (sub_pos.mpr h)) C] with n hn
  rw [Real.rpow_sub (scaleL.pos n)] at hn
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (scaleL.pos _) _)).mp hn

lemma scaleL.eventually_le_mul {a b C : ℝ} (h : a < b) (hC : 0 < C) :
    ∀ᶠ n in atTop, scaleL n ^ a ≤ C * scaleL n ^ b := by
  filter_upwards [eventually_mul_le h C⁻¹] with n hn using (inv_mul_le_iff₀ hC).mp hn

namespace Setup

variable {D : Dim} {S : Setup D} {K K' : D.Env}

lemma Near.mono {j n r r' w e b} (h : S.Near j K n r w e b)
    (hm : K ⊆ K') (hr : r ≤ r') : S.Near j K' n r' w e b :=
  ⟨hm h.mem, h.mass.trans hr, h.spin.trans hr⟩

/-- Perturbation of admissible inputs. -/
lemma near_buffer_add (hK : D.Bounded S.idx K)
    {δ : ℝ} (hδ : 0 < δ) (hKK : Metric.cthickening δ K ⊆ K')
    {a' d : ℝ} (hd : d < a') (hd' : d < 0) :
    ∀ᶠ n in atTop, ∀ {r j w e b}, S.Near j K n r w e b →
      ∀ {w' e' b'}, dist ((w', e'), b') ((w, e), b) ≤ scaleL n ^ d →
        S.Near j K' n (r + scaleL n ^ a') w' e' b' := by
  have hj : AnalyticOnNhd ℝ (fun p => p.1.j S.idx p.2) K :=
    fun p hp => (hK.good p hp).ncAt_j.1
  obtain ⟨C, hC, ε, hε, t⟩ := lip_buffer hK.compact hj
  filter_upwards [scaleL.eventually_mul_le hd 1, scaleL.eventually_mul_le hd C,
    (scaleL.tendsto_zero hd').eventually (ge_mem_nhds hδ),
    (scaleL.tendsto_zero hd').eventually (ge_mem_nhds hε)] with n hd hc hδ' hε'
      r j w e b h w' e' b' hdist
  have hd₀ := ((dist_nonneg).trans hdist)
  have hdist' : dist (D.physical n w' e', b') (D.physical n w e, b) ≤ scaleL n ^ d := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_le (max_le (by exact (dist_self _).le.trans hd₀)
      ((le_max_left _ _).trans hdist)) ((le_max_right _ _).trans hdist)
  refine ⟨hKK (Metric.mem_cthickening_of_dist_le _ _ _ _ h.mem (hdist'.trans hδ')), ?_, ?_⟩
  · have hh : dist w' w ≤ scaleL n ^ d :=
      (le_max_left _ _).trans ((le_max_left _ _).trans hdist)
    refine (dist_triangle _ w.1 _).trans ((add_le_add ((le_max_left _ _).trans hh) h.mass).trans ?_)
    exact (add_comm _ _).le.trans (add_le_add le_rfl (by rwa [one_mul] at hd))
  · have hh := (t _ h.mem _ (hdist'.trans hε')).trans
      (mul_le_mul_of_nonneg_left hdist' hC.le)
    refine (dist_triangle _ _ _).trans ((add_le_add hh h.spin).trans ?_)
    exact (add_comm _ _).le.trans (add_le_add le_rfl hc)

lemma near_buffer (hK : D.Bounded S.idx K)
    {δ : ℝ} (hδ : 0 < δ) (hKK : Metric.cthickening δ K ⊆ K')
    {a a' d : ℝ} (ha : a < a') (hd : d < a') (hd' : d < 0) :
    ∀ᶠ n in atTop, ∀ {j w e b}, S.Near j K n (scaleL n ^ a) w e b →
      ∀ {w' e' b'}, dist ((w', e'), b') ((w, e), b) ≤ scaleL n ^ d →
        S.Near j K' n (scaleL n ^ a') w' e' b' := by
  obtain ⟨d', hdd', hd'B⟩ := exists_between hd
  filter_upwards [near_buffer_add hK hδ hKK hdd' hd',
    scaleL.eventually_mul_le ha 2, scaleL.eventually_mul_le hd'B 2]
    with n hn h₁ h₂ j w e b h w' e' b' hdist
  exact (hn h hdist).mono Set.Subset.rfl (by linarith only [h₁, h₂])

end Setup

lemma Dim.Bounded.geometry_pow_buffer {D : Dim} {I : D.Idx} {K}
    (hK : D.Bounded I K) {C : ℝ} (hc : 1 ≤ C)
    {b b' d : ℝ} (hb : b' < b) (hd : d < b) (hb' : b ≤ 0) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ∀ o, (x.1.cf I x.2).Geometry C (scaleL n ^ b) o →
      ∀ y : D.Inputs × D.Base, dist y x ≤ scaleL n ^ d →
        (y.1.cf I y.2).Geometry (2 * C) (scaleL n ^ b') o := by
  obtain ⟨δ, hδ, t⟩ := hK.geometry_buffer hc
  filter_upwards [scaleL.eventually_mul_le hb 2, scaleL.eventually_le_mul hd hδ]
    with n hb hd x hx o g y hy
  have hm : scaleL n ^ b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg (scaleL.pos n).le _, Real.rpow_le_one_of_one_le_of_nonpos
      (scaleL.one_le n) hb'⟩
  exact (t x hx _ hm o g y (hy.trans hd)).mono (by linarith only [hc])
    le_rfl (by linarith only [hb])

lemma Setup.Near.yaw {D : Dim} {S : Setup D} {K j n r w e b}
    (h : S.Near j K n r w e b) (θ : ℝ) :
    S.Near j (D.yawImage K) n r w e (D.yaw θ b) where
  mem := D.mem_yawImage h.mem θ
  mass := h.mass
  spin := by rw [Dim.Inputs.j_yaw]; exact h.spin

end OAI.MathematicalPhysics.NewtonianGravity.Three
