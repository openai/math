module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Regular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Boundary generators

The angular flow is global on the given time interval by compact sphere
continuation. We work also off the unit sphere
and with arbitrary time origins on possibly closed intervals.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open Filter
open scoped ContDiff Topology

variable {g f : V 4 → Mat 4 4} {n : V 3} {s t u r : ℝ} {k M : ℕ} {J : Set ℝ}

lemma wind_tangent (g : V 4 → Mat 4 4) (t : ℝ) (n : V 3) :
    n ⬝ᵥ wind g (t, n) = 0 := by
  obtain rfl | hn := eq_or_ne n 0
  · rw [zero_dotProduct]
  let z := face (t, n)
  have hz : x z < 2 := (x_face (p := (t, n)) hn).trans_lt zero_lt_two
  have ha : ang z = dir n := ang_face hn
  have h : ang z ⬝ᵥ wind g (t, n) = 0 := by
    change _ ⬝ᵥ (rad n • fderiv ℝ ang z (gen g z)) = 0
    rw [fderiv_ang hz, dotProduct_smul, dotProduct_smul, dotProduct_sub, dotProduct_smul,
      ang_dot hz, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, sub_self, mul_zero, mul_zero]
  rw [ha] at h
  calc
    _ = (rad n • dir n) ⬝ᵥ wind g (t, n) := by rw [rad_smul_dir]
    _ = 0 := by rw [smul_dotProduct, h, smul_zero]

lemma wind_smul (g : V 4 → Mat 4 4) (hr : 0 < r) (t : ℝ) (n : V 3) :
    wind g (t, r • n) = r • wind g (t, n) := by
  simp only [wind, dir_smul hr, rad_smul, abs_of_pos hr, mul_smul]

@[simp] lemma fly_self (g : V 4 → Mat 4 4) (s : ℝ) (n : V 3) : fly g s s n = n :=
  Evolution.flow_self ..

/-- Radius preservation even off the lifespan (fallback is identity). -/
@[simp] lemma rad_fly (g : V 4 → Mat 4 4) (s t : ℝ) (n : V 3) :
    rad (fly g s t n) = rad n := by
  by_cases hl : (odeC (wind g)).Lives s n t
  · obtain ⟨F, hF, hs, ht⟩ := hl.exists_sol
    have sq (x : V 3) := (contDiff_sq_rad (k := 1)).differentiable_one x
    have hd (u : ℝ) (hu : u ∈ uIcc s t) :
        HasDerivWithinAt (fun u => rad (F u) ^ 2) 0 (uIcc s t) u := by
      have hc := (sq (F u)).hasFDerivAt.comp_hasDerivWithinAt u (hF u hu).2
      rw [fderiv_sq_rad, wind_tangent, mul_zero] at hc
      exact hc
    have hb := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => 0) hd (fun _ _ => norm_zero.le) left_mem_uIcc right_mem_uIcc
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, ht, hs,
      sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)] at hb
    exact hb
  · rw [fly, Evolution.flow, dite_eq_right hl]

@[simp] lemma fly_zero (g : V 4 → Mat 4 4) (s t : ℝ) : fly g s t 0 = 0 := by
  rw [← rad_eq_zero, rad_fly, rad_zero]

lemma fly_ne (hn : n ≠ 0) : fly g s t n ≠ 0 := by
  rwa [← rad_pos_iff, rad_fly, rad_pos_iff]

lemma fly_unit (hn : rad n = 1) : rad (fly g s t n) = 1 :=
  (rad_fly ..).trans hn

@[simp] lemma toFace_zero (g : V 4 → Mat 4 4) (s t : ℝ) (n : V 3) :
    toFace g s t n 0 = t := rfl

lemma x_toFace (hn : n ≠ 0) : x (toFace g s t n) = 0 :=
  x_polar t zero_lt_two (fly_unit (rad_dir hn))

lemma ang_toFace (hn : n ≠ 0) : ang (toFace g s t n) = fly g s t (dir n) :=
  ang_polar t zero_lt_two (fly_unit (rad_dir hn))

lemma toFace_self (g : V 4 → Mat 4 4) (s : ℝ) (n : V 3) :
    toFace g s s n = face (s, n) :=
  congrArg (polar s 0) (fly_self ..)

namespace Air
open SmoothBranching.Extensions

variable (h : Air k M g J)

include h

lemma order' : (1 : ℕ∞ω) ≤ k := by exact_mod_cast h.order

lemma wind_one (ht : t ∈ J) (hn : n ≠ 0) : ContDiffAt ℝ 1 (wind g) (t, n) :=
  (h.wind_c ht hn).of_le h.order'

lemma lives (hs : s ∈ J) (ht : t ∈ J) (hn : n ≠ 0) :
    (odeC (wind g)).Lives s n t :=
  (odeC_good _).subset_life_of_isCompact h.interval.isPreconnected hs (h.wind_one hs hn)
    (isCompact_rad_eq (rad n))
    (fun _ hp => h.wind_one hp.1 (rad_pos_iff.mp ((rad_pos_iff.mpr hn).trans_eq hp.2.symm)))
    (fun _ _ _ => rad_fly ..) ht

lemma hasDerivAt_fly (hs : s ∈ J) (ht : t ∈ J) (hn : n ≠ 0) :
    HasDerivAt (fun t => fly g s t n) (wind g (t, fly g s t n)) t :=
  (odeC_good _).hasDerivAt (h.lives hs ht hn)

lemma fly_fly (hs : s ∈ J) (ht : t ∈ J) (hu : u ∈ J) (n : V 3) :
    fly g t u (fly g s t n) = fly g s u n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp only [fly_zero]
  · exact (odeC_good _).flow_flow (h.lives hs ht hn) (h.lives hs hu hn)

lemma fly_back (hs : s ∈ J) (ht : t ∈ J) (n : V 3) :
    fly g t s (fly g s t n) = n :=
  (h.fly_fly hs ht hs n).trans (fly_self ..)

lemma bijOn_fly (hs : s ∈ J) (ht : t ∈ J) :
    BijOn (fly g s t) {n | rad n = 1} {n | rad n = 1} :=
  ⟨fun _ => fly_unit, (Function.LeftInverse.injective (h.fly_back hs ht)).injOn,
    fun _ hn => ⟨_, fly_unit hn, h.fly_back ht hs _⟩⟩

lemma fly_eq {F : ℝ → V 3} {I : Set ℝ} (hc : IsPreconnected I) (hi : I ⊆ J)
    (hF : ∀ u ∈ I, F u ≠ 0)
    (hd : ∀ u ∈ I, HasDerivWithinAt F (wind g (u, F u)) I u)
    (hs : s ∈ I) (ht : t ∈ I) :
    fly g s t (F s) = F t :=
  (odeC_good _).eq_of_sol hc (fun u hu => ⟨h.wind_one (hi hu) (hF u hu), hd u hu⟩) hs ht

lemma fly_smul (hs : s ∈ J) (ht : t ∈ J) (hr : 0 < r) (n : V 3) :
    fly g s t (r • n) = r • fly g s t n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp only [fly_zero, smul_zero]
  · have H := h.fly_eq (F := fun u => r • fly g s u n) h.interval.isPreconnected Subset.rfl
      (fun _ _ => smul_ne_zero hr.ne' (fly_ne hn))
      (fun u hu => wind_smul g hr u _ ▸
        ((h.hasDerivAt_fly hs hu hn).const_smul r).hasDerivWithinAt) hs ht
    rwa [fly_self] at H

lemma fly_dir (hs : s ∈ J) (ht : t ∈ J) (n : V 3) :
    fly g s t (dir n) = dir (fly g s t n) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp only [fly_zero, dir_zero]
  · rw [dir, dir, rad_fly, h.fly_smul hs ht (inv_pos.mpr (rad_pos_iff.mpr hn))]

lemma toFace_fly (hs : s ∈ J) (ht : t ∈ J) (hu : u ∈ J) (n : V 3) :
    toFace g t u (fly g s t n) = toFace g s u n := by
  rw [toFace, ← h.fly_dir hs ht, h.fly_fly hs ht hu, toFace]

lemma gen_zero {z : V 4} (ht : z 0 ∈ J) (hz : x z = 0) : gen g z 0 = 1 :=
  inv_mul_cancel₀ (h.forward ht hz).ne'

lemma gen_null {z : V 4} (ht : z 0 ∈ J) (hz : x z = 0) :
    fderiv ℝ x z (gen g z) = 0 := by
  rw [gen, map_smul, h.null ht hz, smul_zero]

lemma wind_unit (ht : t ∈ J) (hn : rad n = 1) :
    tx 1 ((2 - (0 : ℝ)) • wind g (t, n)) = gen g (polar t 0 n) := by
  let z := polar t 0 n
  have hz : x z = 0 := x_polar t zero_lt_two hn
  have hl := hz.trans_lt zero_lt_two
  have he := h.gen_null ht hz
  rw [fderiv_x hl, neg_eq_zero] at he
  have hs : (2 - (0 : ℝ)) • fderiv ℝ ang z (gen g z) = sp (gen g z) := by
    rw [fderiv_ang hl, hz, he, zero_smul, sub_zero, sub_zero,
      smul_inv_smul₀ zero_lt_two.ne']
  simp only [wind, hn, dir_eq hn, one_smul]
  rw [hs, ← h.gen_zero ht hz, tx_sp]

lemma hasDerivAt_toFace (hs : s ∈ J) (ht : t ∈ J) (hn : n ≠ 0) :
    HasDerivAt (fun t => toFace g s t n) (gen g (toFace g s t n)) t := by
  have H := h.hasDerivAt_fly hs ht (dir_eq_zero.not.mpr hn)
  have H' := (hasDerivAt_id' t).tx (H.const_smul (2 - (0 : ℝ)))
  rw [h.wind_unit ht (fly_unit (rad_dir hn))] at H'
  exact H'

lemma fly_c (hs : s ∈ J) (ht : t ∈ J) (hn : n ≠ 0) :
    ContDiffAt ℝ k (fun p : ℝ × ℝ × V 3 => fly g p.1 p.2.1 p.2.2) (s, t, n) :=
  ((odeC_good _).contDiffAt_flowMap (h.lives hs ht hn) h.order' (by simp)
    (fun _ hu => h.wind_c (h.interval.uIcc_subset hs ht hu) (fly_ne hn))).comp
    (f := fun p => (p.1, p.2.2, p.2.1)) (s, t, n)
    (contDiffAt_fst.prodMk (contDiffAt_snd.snd.prodMk contDiffAt_snd.fst))

lemma toFace_c (hs : s ∈ J) (ht : t ∈ J) (hn : n ≠ 0) :
    ContDiffAt ℝ k (fun p : ℝ × ℝ × V 3 => toFace g p.1 p.2.1 p.2.2) (s, t, n) :=
  contDiffAt_polar contDiffAt_snd.fst contDiffAt_const
    ((h.fly_c hs ht (dir_eq_zero.not.mpr hn)).comp
      (f := fun p => (p.1, p.2.1, dir p.2.2)) (s, t, n)
      (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
        ((contDiffAt_dir hn).comp (s, t, n) contDiffAt_snd.snd))))

variable {l P : ℕ} {K : Set ℝ}

/-- Compare generator labels under time translation respecting the wind fields. -/
lemma fly_shift (h' : Air l P f K) (hi : MapsTo (· + r) J K)
    (he : ∀ u ∈ J, ∀ n : V 3, n ≠ 0 → wind g (u, n) = wind f (u + r, n))
    (hs : s ∈ J) (ht : t ∈ J) (n : V 3) :
    fly g s t n = fly f (s + r) (t + r) n := by
  obtain rfl | hn := eq_or_ne n 0
  · rw [fly_zero, fly_zero]
  have hd : ∀ u ∈ J, HasDerivWithinAt (fun u => fly f (s + r) (u + r) n)
      (wind g (u, fly f (s + r) (u + r) n)) J u := by
    intro u hu
    rw [he u hu _ (fly_ne hn)]
    exact ((h'.hasDerivAt_fly (hi hs) (hi hu) hn).comp_add_const u r).hasDerivWithinAt
  have H := h.fly_eq h.interval.isPreconnected Subset.rfl (fun _ _ => fly_ne hn) hd hs ht
  rwa [fly_self] at H

lemma fly_congr (h' : Air l P f K) (hi : J ⊆ K)
    (he : ∀ z : V 4, z 0 ∈ J → x z = 0 → g z = f z)
    (hs : s ∈ J) (ht : t ∈ J) (n : V 3) :
    fly g s t n = fly f s t n := by
  simpa only [add_zero] using h.fly_shift h' (r := 0) (fun _ hu => by
    simpa only [add_zero] using hi hu)
    (fun u hu m hm => by rw [add_zero]; exact wind_congr (he _ hu (x_face hm))) hs ht n

end Air

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
