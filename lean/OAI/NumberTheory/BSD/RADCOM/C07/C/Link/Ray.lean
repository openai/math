module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Doubling
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Arrows
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Scalar

/-!
# Lengths and image lengths along a square direction

Affine interpolation, continuity, proportionality on a zero-intercept ray.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet Filter Topology

variable {T : Tower} {C : Sheet} [T.Laws] {F G : Pen T C} {ℓ : C.LocLen}
  {u d : HMat ℕ}

theorem Domain.ray_mem {S D} (h : Domain S D) (hon : d.On S) (hd : d.Step)
    {s t : ℚ} (hs : u + s • d ∈ D) (ht : s ≤ t) :
    u + t • d ∈ D := by
  simpa only [add_assoc, ← add_smul, add_sub_cancel] using
    h.add_step hs (hon.rat_smul (t-s)) (hd.rat_smul (sub_nonneg.mpr ht))

theorem Domain.eventually_ray {S D} (h : Domain S D) (hon : d.On S) (hd : d.Step)
    (hu : u ∈ D) :
    ∀ᶠ t : ℚ in 𝓝 0, u + t • d ∈ D := by
  obtain ⟨q,hq,hq'⟩ := h.lower_ray hu (hd.width hon)
  filter_upwards [eventually_ge_nhds (neg_neg_of_pos hq)] with t ht
  exact h.ray_mem hon hd (by rwa [neg_smul, ← sub_eq_add_neg]) ht

/-- Affine length along square ray at two points of the domain. -/
theorem Ex.len_ray (h : F.Ex) (hl : F.IsLocal ℓ) (hon : d.On F.supp) (hd : d.Step)
    {s t : ℚ} (hs : u + s • d ∈ F.dom) (ht : u + t • d ∈ F.dom) :
    ℓ.obj (F.obj (u + t • d)) =
      ℓ.obj (F.obj (u + s • d)) + (t - (s:ℝ)) *
        (ℓ.obj (F.obj (u + (s+1) • d)) - ℓ.obj (F.obj (u + s • d))) := by
  have hm : u + min s t • d ∈ F.dom := by
    rcases min_choice s t with hm|hm <;> rwa [hm]
  have hf : MidAffine (min s t) (fun x => ℓ.obj (F.obj (u + x • d))) := by
    intro x z hx hz
    simp only [add_smul, ← add_assoc, ← two_mul]
    exact (h.rank_affine hl (h.ray_mem hon hd hm hx) (hon.rat_smul z) (hd.rat_smul hz.le)).symm
  exact hf.eq (min_le_left ..) (min_le_right ..)

theorem Ex.len_ray_zero (h : F.Ex) (hl : F.IsLocal ℓ) (hon : d.On F.supp) (hd : d.Step)
    {t : ℚ} (hu : u ∈ F.dom) (ht : u + t • d ∈ F.dom) :
    ℓ.obj (F.obj (u + t • d)) = ℓ.obj (F.obj u) +
      t * (ℓ.obj (F.obj (u+d)) - ℓ.obj (F.obj u)) := by
  simpa using h.len_ray hl hon hd (s := 0) (by simpa) ht

theorem Ex.tendsto_len_ray (h : F.Ex) (hl : F.IsLocal ℓ) (hon : d.On F.supp) (hd : d.Step)
    (hu : u ∈ F.dom) :
    Tendsto (fun t : ℚ => ℓ.obj (F.obj (u + t • d))) (𝓝 0) (𝓝 (ℓ.obj (F.obj u))) := by
  have ht := tendsto_const_nhds (x := ℓ.obj (F.obj u)) |>.add
    ((Rat.continuous_coe_real.tendsto 0).mul_const (ℓ.obj (F.obj (u+d)) - ℓ.obj (F.obj u)))
  rw [Rat.cast_zero, zero_mul, add_zero] at ht
  exact ht.congr' ((h.eventually_ray hon hd hu).mono fun _ him => (h.len_ray_zero hl hon hd hu him).symm)

namespace HomOn
variable [Steps] [C.Ab] {a : HMat ℕ → C.Arr}
variable (ha : F.HomOn G a F.dom) (hf : F.Ex) (hg : G.Lex)
  (hl : F.IsLocal ℓ)
include ha hf hg hl

theorem abs_image_sub (hD : F.dom ⊆ G.dom) {v} (hu : u ∈ F.dom) (hv : v ∈ F.dom) (h : u ≤ v) :
    |ℓ.arr (a v) - ℓ.arr (a u)| ≤ |ℓ.obj (F.obj v) - ℓ.obj (F.obj u)| := by
  rw [abs_of_nonneg (sub_nonneg.mpr (ha.image_mono hf.toSeparated hg.toSeparated hD hl hu hv h))]
  dsimp only
  rw [ha.image_rank hl hu, ha.image_rank hl hv, sub_sub_sub_comm]
  exact (sub_le_self _ (sub_nonneg.mpr
    (ha.ker_mono hf.toSeparated hg.toSeparated hD hl hu hv h))).trans (le_abs_self _)

theorem tendsto_image_ray (hD : F.dom ⊆ G.dom) (hon : d.On F.supp) (hd : d.Step)
    (hu : u ∈ F.dom) :
    Tendsto (fun t : ℚ => ℓ.arr (a (u + t • d))) (𝓝 0) (𝓝 (ℓ.arr (a u))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_iff_norm_sub_tendsto_zero.mp (hf.tendsto_len_ray hl hon hd hu))
  filter_upwards [hf.eventually_ray hon hd hu] with t ht
  simp only [Real.norm_eq_abs]
  rcases le_total 0 t with ht'|ht'
  · exact ha.abs_image_sub hf hg hl hD hu ht (le_add_of_nonneg_right (hd.rat_smul ht').nonneg)
  · rw [abs_sub_comm, abs_sub_comm (ℓ.obj _)]
    exact ha.abs_image_sub hf hg hl hD ht hu
      (add_le_of_nonpos_right (smul_nonpos_of_nonpos_of_nonneg ht' hd.nonneg))

omit [C.Ab] in
theorem image_double (hl' : G.IsLocal ℓ) (hr : F.ZeroRay ℓ u d) (hr' : G.ZeroRay ℓ u d) :
    ℓ.arr (a (u+d+d)) = ℓ.arr (a (u+d)) + ℓ.arr (a (u+d)) := by
  obtain ⟨s,t,hp⟩ := T.exists_pencil hr.step
  have hsrc : ℓ.Local (a (u+d)).tgt.full := by rw [(ha.on hr.mem_one).tgt]; exact hl' hr'.mem_one
  have htgt : ℓ.Local (a (u+d+d)).src.full := by rw [(ha.on hr.mem_two).src]; exact hl hr.mem_two
  have hgsrc : ℓ.Local (G.row u d s t).src.full := by
    rw [src_row]
    exact (hl' hr'.mem_one).plus (hl' hr'.mem_one)
  rw [← ℓ.arr_comp_eq_left (g := F.row u d s t)
    (by rw [tgt_row, (ha.on hr.mem_two).src]) htgt
    (by rw [tgt_row, hr.row_rank hf.toLex hl hp]), ← ha.row hr.mem_one hr.mem_two hp,
    ℓ.arr_comp_eq_right _ hgsrc, ℓ.arr_plus hsrc.of_tgt hsrc.of_tgt]
  · simpa [hr'.row_ker hg hl' hp] using ℓ.arr_add_ker _ hgsrc
  · simp [(ha.on hr.mem_one).tgt]

/-- Homogeneity of rank on zero-intercept rays shared by source and target. -/
theorem image_ray (hl' : G.IsLocal ℓ) (hD : F.dom ⊆ G.dom)
    (hr : F.ZeroRay ℓ u d) (hr' : G.ZeroRay ℓ u d) {t : ℚ} (ht : 0 < t) :
    ℓ.arr (a (u + t • d)) = t * ℓ.arr (a (u + d)) := by
  let f (x : ℚ) := ℓ.arr (a (u + x • d))
  suffices f t = t * f 1 by simpa [f]
  refine RankVar.proportional _ ?_ ?_ _ ht
  · intro x z hx hz
    simp only [f, add_smul, ← add_assoc, ← two_mul]
    exact ha.image_concave hf hg.toSeparated hD hl (hr.mem hx)
      ((hr.on hf.toWidths).rat_smul z) (hr.step.rat_smul hz.le)
  · intro x hx
    simp only [f, add_smul, ← add_assoc]
    exact ha.image_double hf hg hl hl' (hr.rescale hx) (hr'.rescale hx)

end HomOn
end OAI.NumberTheory.BSD.RADCOM.Pen
