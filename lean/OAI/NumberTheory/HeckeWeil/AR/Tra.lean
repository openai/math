module

public import OAI.NumberTheory.HeckeWeil.AR.TraLat

/-!
# Transverse space of a cone

Dilation by r > 0 sends a path p to `t ↦ r • p (t/r)`.
For 0 < r ≤ 1 this is radial interpolation: approximate p at t/r by
flow from time t and write flow as cone addition. Also, projection is
solar here by cone geometry.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Topology unitInterval
namespace Tra

variable {X : Type*}

section
variable [Cone X] {D : Tits X} {a b : Tra D} {p q : ℝ → X} {r s : ℝ}

lemma Good.dil (hp : Good D p) (hr : 0 < r) :
    Good D (fun t => dil r (p (t / r))) := by
  intro ε hε
  filter_upwards [(tendsto_id.atTop_div_const hr).eventually (hp _ (div_pos hε hr))]
    with s hs
  intro t ht
  simp only [id_eq] at hs
  have k := hs (t / r) (div_le_div_of_nonneg_right ht hr.le)
  rw [← sub_div, lt_div_iff₀' hr, ← dist_dil hr.le,
    dil_flow _ hr.le _ (div_nonneg (sub_nonneg.mpr ht) hr.le),
    mul_div_cancel₀ _ hr.ne'] at k
  exact k

instance : Dil (Tra D) where
  dil r a := if 0 < r then point D (fun t => dil r (a.rep (t / r))) else 0

lemma Lim.dil (hp : Lim p a) (hr : 0 < r) :
    Lim (fun t => dil r (p (t / r))) (dil r a) := by
  change Lim _ (if 0 < r then _ else _)
  rw [ite_eq_left hr]
  apply (a.lim_rep.good.dil hr).lim_point.congr_dist
  simp_rw [dist_dil hr.le]
  exact mul_zero r ▸ ((a.lim_rep.dist_zero hp).comp (tendsto_id.atTop_div_const hr)).const_mul r

lemma nonpos (hr : r ≤ 0) (a : Tra D) : dil r a = 0 := ite_eq_right hr.not_gt

lemma dil_proj {r : ℝ} (hr : 0 ≤ r) (D : Tits X) (x : X) :
    dil r (proj D x) = proj D (dil r x) := by
  rcases hr.eq_or_lt with h | h
  · subst r
    rw [nonpos le_rfl, dil_zero_left, proj_zero]
  apply ((lim_proj D x).dil h).unique
  apply (lim_proj D (dil r x)).congr
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [dil_flow D hr x (div_nonneg ht hr), mul_div_cancel₀ _ h.ne']

lemma mul_rule (hr : 0 ≤ r) (hs : 0 ≤ s) (a : Tra D) :
    dil (r * s) a = dil r (dil s a) := by
  rcases hr.eq_or_lt with h | h
  · subst r; rw [zero_mul, nonpos le_rfl, nonpos le_rfl]
  rcases hs.eq_or_lt with k | k
  · subst s
    rw [mul_zero, nonpos le_rfl, ← proj_zero D, dil_proj hr, dil_zero]
  exact (a.lim_rep.dil (mul_pos h k)).eq ((a.lim_rep.dil k).dil h) fun t => by
    rw [dil_mul hr hs, show t / (r * s) = t / r / s by field_simp]

lemma similarity (hr : 0 ≤ r) (a b : Tra D) :
    dist (dil r a) (dil r b) = r * dist a b := by
  rcases hr.eq_or_lt with h | h
  · subst r; rw [nonpos le_rfl, nonpos le_rfl, dist_self, zero_mul]
  apply tendsto_nhds_unique ((a.lim_rep.dil h).dist (b.lim_rep.dil h))
  simp_rw [dist_dil hr]
  exact ((a.lim_rep.dist b.lim_rep).comp (tendsto_id.atTop_div_const h)).const_mul _

lemma radial_unit (a : Tra D) (u : I) :
    dil u a = chord 0 a u := by
  rcases u.property.1.eq_or_lt with h | h
  · have : u = 0 := Subtype.ext h.symm
    subst u
    rw [chord_zero]
    exact nonpos (le_refl (0 : ℝ)) a
  apply (a.lim_rep.dil h).unique
  apply (lim_zero.chord a.lim_rep u).congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [a.lim_rep.good _ (div_pos hε h),
    eventually_ge_atTop (0 : ℝ)] with t ht ht'
  have h₁ : t ≤ t / u := (le_div_iff₀ h).mpr (mul_le_of_le_one_right ht' u.property.2)
  have k := ht _ h₁
  rw [lt_div_iff₀' h, ← dist_dil h.le,
      dil_flow D h.le _ (sub_nonneg.mpr h₁), flow_eq_cadd] at k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, chord_eq_cadd, cadd_comm,
    D.as_dil t, dil_dil (sub_nonneg.mpr u.property.2) ht',
    ← D.as_dil, show (1 - (u : ℝ)) * t = u * (t / u - t) by field_simp]
  exact k

lemma radial_dist (a : Tra D) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (dil r a) (dil s a) = |r - s| * size a := by
  obtain ⟨M, hM, h₁, h₂⟩ : ∃ M, 0 < M ∧ r ≤ M ∧ s ≤ M :=
    ⟨r + s + 1, by linarith, by linarith, by linarith⟩
  apply mul_left_cancel₀ (inv_pos.mpr hM).ne'
  have aux {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ M) :
      dil M⁻¹ (dil x a) = chord 0 a (fraction x M) := by
    rw [← mul_rule (inv_pos.mpr hM).le hx, ← radial_unit,
      fraction_eq hx hx', div_eq_inv_mul]
  rw [← similarity (inv_pos.mpr hM).le, aux hr h₁, aux hs h₂,
    dist_chord_time, Subtype.dist_eq, Real.dist_eq,
    fraction_eq hr h₁, fraction_eq hs h₂, ← sub_div, abs_div, abs_of_pos hM, dist_origin_left]
  ring

instance : Cone (Tra D) where
  dil_nonpos := nonpos
  dil_one a := (radial_unit a 1).trans (chord_one ..)
  dil_mul := mul_rule
  dist_dil := similarity
  dist_dil_self hr hs a := radial_dist a hr hs

lemma dil_slide (hr : 0 ≤ r) (a : Tra D) (s : ℝ) :
    dil r (slide a s) = slide (dil r a) (r * s) := by
  rcases hr.eq_or_lt with h | h
  · subst r; simp
  exact ((a.lim_rep.slide s).dil h).eq ((a.lim_rep.dil h).slide _) fun t => by
    rw [add_div, mul_div_cancel_left₀ _ h.ne']

lemma size_proj (D : Tits X) (x : X) : size (proj D x) = size x :=
  tendsto_nhds_unique ((lim_proj ..).size) (by
    simp_rw [flow_eq_cadd, dist_cadd_right]
    exact tendsto_const_nhds)

lemma isSolar_proj (D : Tits X) : IsSolar (proj D) :=
  ⟨size_proj D, dist_proj_le D⟩

end

instance [AxialCone X] {D : Tits X} : AxialCone (Tra D) where

instance [WBTCone X] {D : Tits X} : WBTCone (Tra D) where
  dil_mono s a b h := by
    rcases le_or_gt s 0 with hs | hs
    · rw [dil_nonpos hs, dil_nonpos hs]
    have e : dil s (a ⊓ b) = dil s a ⊓ dil s b :=
      ((a.lim_rep.inf b.lim_rep).dil hs).eq ((a.lim_rep.dil hs).inf (b.lim_rep.dil hs))
        fun _ => dil_inf ..
    rw [inf_eq_left.mpr h] at e
    exact inf_eq_left.mp e.symm

instance [BTCone X] {D : Tits X} : BTCone (Tra D) where

lemma axialSolar_proj [AxialCone X] (D : Tits X) : AxialSolar (proj D) :=
  ⟨isSolar_proj D, proj_shift D⟩

lemma orderedSolar_proj [BTCone X] (D : Tits X) : OrderedSolar (proj D) :=
  ⟨axialSolar_proj D, proj_mono D⟩

end Tra

end OAI.NumberTheory.HeckeWeil.AR
