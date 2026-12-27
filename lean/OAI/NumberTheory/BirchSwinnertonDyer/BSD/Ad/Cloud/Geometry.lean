module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Leak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Trap

/-!
# Metric formulas for cloud algebra
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud

open H.Row Mat H2 CAT _root_.Filter Filter Topology MeasureTheory

variable {A B C : Slot} [Live A] [Live B] [Live C] {e : Env}

private theorem area_map (f : Cloud e A → Cloud e B)
    (hf : ∀ X Y, gap (f X) (f Y) = gap X Y)
    (hs : ∀ s X, f (shift s X) = shift s (f X)) (X Y : Cloud e A) :
    area (f X) (f Y) = area X Y := by
  simp [area, ← hs, hf]

private theorem dist_map (f : Cloud e A → Cloud e B)
    (hf : ∀ X Y, gap (f X) (f Y) = gap X Y)
    (hs : ∀ s X, f (shift s X) = shift s (f X)) (X Y : Cloud e A) :
    dist (f X) (f Y) = dist X Y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← (near (f X) (f Y)).area_sum, ← (near X Y).area_sum,
    area_map f hf hs, area_map f hf hs]

private theorem mix_map (f : Cloud e A → Cloud e B)
    (hf : ∀ X Y, dist (f X) (f Y) = dist X Y)
    (t : ℝ) (X Y : Cloud e A) :
    f (mix t X Y) = mix t (f X) (f Y) := by
  rw [← mix_clip t (f X)]
  apply IsMix.eq_mix _ (clip_mem _)
  simpa [IsMix, hf] using isMix_mix_clip t X Y

theorem dist_act {u : BasisChange B A} (h : e.Ready u) (X X' : Cloud e A) :
    dist (act u X) (act u X') = dist X X' :=
  dist_map _ (gap_act h) (act_shift h) _ _

theorem act_mix {u : BasisChange B A} (h : e.Ready u) (t : ℝ) (X X' : Cloud e A) :
    act u (mix t X X') = mix t (act u X) (act u X') :=
  mix_map _ (dist_act h) ..

theorem isometry_act {u : BasisChange B A} (h : e.Ready u) :
    Isometry (act (e:=e) u) := Isometry.of_dist_eq (dist_act h)

@[simp] theorem dist_perm (s : Reindex A B) (X X' : Cloud e A) :
    dist (perm s X) (perm s X') = dist X X' := dist_act (.perm s) ..

theorem perm_mix (s : Reindex A B) (t : ℝ) (X X' : Cloud e A) :
    perm s (mix t X X') = mix t (perm s X) (perm s X') := act_mix (.perm s) ..

theorem isometry_perm (s : Reindex A B) :
    Isometry (perm (e:=e) s) := isometry_act (.perm s)

@[simp] theorem dist_ten_left (X : Cloud e A) (Y Y' : Cloud e B) :
    dist (X.ten Y) (X.ten Y') = dist Y Y' :=
  dist_map _ (gap_ten_left X) (fun _ _ => ten_shift _) _ _

@[simp] theorem dist_ten_right (X X' : Cloud e A) (Y : Cloud e B) :
    dist (X.ten Y) (X'.ten Y) = dist X X' :=
  dist_map (·.ten Y) (fun _ _ => gap_ten_right ..) (fun _ _ => shift_ten _) _ _

theorem dist_ten_le (X X' : Cloud e A) (Y Y' : Cloud e B) :
    dist (X.ten Y) (X'.ten Y') ≤ dist X X' + dist Y Y' := by
  simpa using dist_triangle (X.ten Y) (X'.ten Y) (X'.ten Y')

theorem ten_mix (t : ℝ) (X : Cloud e A) (Y Y' : Cloud e B) :
    X.ten (mix t Y Y') = mix t (X.ten Y) (X.ten Y') :=
  mix_map _ (dist_ten_left X) ..

theorem mix_ten (t : ℝ) (X X' : Cloud e A) (Y : Cloud e B) :
    (mix t X X').ten Y = mix t (X.ten Y) (X'.ten Y) :=
  mix_map (·.ten Y) (fun _ _ => dist_ten_right ..) ..

section
variable (h : e.Peers A B)
include h

private theorem area_sum (X X' : Cloud e A) (Y Y' : Cloud e B) :
    area (X.sum Y) (X'.sum Y') =
      e.ratio A (A + B) * area X X' + e.ratio B (A + B) * area Y Y' := by
  unfold area
  simp only [← sum_shift h, gap_sum h]
  rw [integral_add ((integrableOn_gap ..).const_mul _) ((integrableOn_gap ..).const_mul _),
    integral_const_mul, integral_const_mul]
  ring

theorem dist_sum_sq (X X' : Cloud e A) (Y Y' : Cloud e B) :
    dist (X.sum Y) (X'.sum Y') ^ 2 =
      e.ratio A (A + B) * dist X X' ^ 2 + e.ratio B (A + B) * dist Y Y' ^ 2 := by
  simp only [← (near _ _).area_sum, area_sum h]
  ring

private theorem sum_mix' (X X' : Cloud e A) (Y Y' : Cloud e B) {t} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (mix t X X').sum (mix t Y Y') = mix t (X.sum Y) (X'.sum Y') := by
  apply IsMix.eq_mix _ ht
  constructor
  · rw [← sq_le_sq₀ dist_nonneg (mul_nonneg ht.1 dist_nonneg),
      mul_pow, dist_sum_sq h, dist_sum_sq h, (isMix_mix ht X X').left,
      (isMix_mix ht Y Y').left]
    apply le_of_eq; ring
  · rw [← sq_le_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg),
      mul_pow, dist_sum_sq h, dist_sum_sq h, (isMix_mix ht X X').right,
      (isMix_mix ht Y Y').right]
    apply le_of_eq; ring

theorem sum_mix (t : ℝ) (X X' : Cloud e A) (Y Y' : Cloud e B) :
    (mix t X X').sum (mix t Y Y') = mix t (X.sum Y) (X'.sum Y') := by
  simpa using sum_mix' h X X' Y Y' (clip_mem t)

end

section
variable {f : Op B A} (hf : e.Admits f) (X X' : Cloud e A) (Y Y' : Cloud e B)
include hf

private theorem area_pair :
    e.ratio A B * area (X.cut f Y) (X'.cut f Y') + area (X.extend f Y) (X'.extend f Y') ≤
      e.ratio A B * area X X' + area Y Y' := by
  unfold area
  simp only [← integral_const_mul]
  rw [← integral_add, ← integral_add]
  · apply integral_mono
    · exact (((integrableOn_gap ..).const_mul _).const_mul _).add ((integrableOn_gap ..).const_mul _)
    · exact (((integrableOn_gap ..).const_mul _).const_mul _).add ((integrableOn_gap ..).const_mul _)
    · intro t
      dsimp only
      rw [← cut_shift hf, ← extend_shift hf]
      linarith only [gap_pair hf X (shift t X') Y (shift t Y')]
  all_goals first
    | exact ((integrableOn_gap ..).const_mul _).const_mul _
    | exact (integrableOn_gap ..).const_mul _

/-- Weighted pair contraction. -/
theorem dist_pair_sq :
    e.ratio A B * dist (X.cut f Y) (X'.cut f Y') ^ 2 +
        dist (X.extend f Y) (X'.extend f Y') ^ 2 ≤
      e.ratio A B * dist X X' ^ 2 + dist Y Y' ^ 2 := by
  simp only [← (near _ _).area_sum]
  linarith only [area_pair hf X X' Y Y', area_pair hf X' X Y' Y]

theorem dist_extend_sq :
    dist (X.extend f Y) (X'.extend f Y') ^ 2 ≤
      e.ratio A B * dist X X' ^ 2 + dist Y Y' ^ 2 :=
  (le_add_of_nonneg_left (mul_nonneg hf.peers.pos.le (sq_nonneg _))).trans (dist_pair_sq hf ..)

theorem dist_cut_sq :
    dist (X.cut f Y) (X'.cut f Y') ^ 2 ≤
      dist X X' ^ 2 + e.ratio B A * dist Y Y' ^ 2 := by
  apply le_of_mul_le_mul_left _ hf.peers.pos
  rw [mul_add, ← mul_assoc, hf.peers.ratio_inv, one_mul]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (dist_pair_sq hf ..)

end

section
variable {f : Op B A} {X X' : Cloud e A} {Y Y' : Cloud e B}

theorem matches_shear (h : e.Peers B A) :
    (Y.sum X).Matches (.shear f) (Y.sum X) ↔ X.Carry f Y := by
  have aux (g : Op B A) : (Y.sum X).Carry (block 1 g 0 1) (Y.sum X) ↔ X.Carry g Y := by
    rw [block, carry_rows h, carry_cols h, carry_cols h, carry_one, carry_one]
    simp [Carry.zero h]
  constructor
  · exact fun k => (aux f).mp k.fwd
  · exact fun k => ⟨(aux f).mpr k, (aux _).mpr k.neg⟩

theorem Carry.interpolate (h : X.Carry f Y) (k : X'.Carry f Y') (t) :
    (CAT.mix t X X').Carry f (CAT.mix t Y Y') := by
  have hp := h.admits.peers.symm
  have hx := (matches_shear hp).mpr h
  have hy := (matches_shear hp).mpr k
  rw [← matches_shear hp, sum_mix hp]
  have hm := Matches.act hx.ready (CAT.mix t (Y.sum X) (Y'.sum X'))
  rwa [act_mix hx.ready, hx.act_eq, hy.act_eq] at hm
end

variable {ι : Type*} {l : Filter ι} {x : ι → Cloud e A} {X : Cloud e A}
  {y : ι → Cloud e B} {Y : Cloud e B}

private theorem tendsto_sq (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y))
    (a b : ℝ) {z : ι → Cloud e C} {Z : Cloud e C}
    (h : ∀ i, dist (z i) Z ^ 2 ≤ a * dist (x i) X ^ 2 + b * dist (y i) Y ^ 2) :
    Tendsto z l (𝓝 Z) := by
  rw [tendsto_iff_dist_tendsto_zero] at *
  apply squeeze_zero (fun _ => dist_nonneg) (fun i => Real.le_sqrt_of_sq_le (h i))
  simpa using (((hx.pow 2).const_mul a).add ((hy.pow 2).const_mul b)).sqrt

theorem tendsto_ten (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y)) :
    Tendsto (fun i => (x i).ten (y i)) l (𝓝 (X.ten Y)) := by
  rw [tendsto_iff_dist_tendsto_zero] at *
  apply squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_ten_le ..)
  simpa using hx.add hy

theorem tendsto_sum (h : e.Peers A B) (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y)) :
    Tendsto (fun i => (x i).sum (y i)) l (𝓝 (X.sum Y)) :=
  tendsto_sq hx hy _ _ (fun _ => le_of_eq (dist_sum_sq h ..))

variable {f : Op B A}

theorem tendsto_extend (h : e.Admits f) (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y)) :
    Tendsto (fun i => (x i).extend f (y i)) l (𝓝 (X.extend f Y)) :=
  tendsto_sq hx hy (e.ratio A B) 1 (by intro; rw [one_mul]; exact dist_extend_sq h ..)

theorem tendsto_cut (h : e.Admits f) (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y)) :
    Tendsto (fun i => (x i).cut f (y i)) l (𝓝 (X.cut f Y)) :=
  tendsto_sq hx hy 1 (e.ratio B A) (by intro; rw [one_mul]; exact dist_cut_sq h ..)

theorem tendsto_leak (h : e.Admits f) (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y)) :
    Tendsto (fun i => (x i).leak f (y i)) l (𝓝 (X.leak f Y)) :=
  (continuous_vol.continuousAt.tendsto.comp (tendsto_extend h hx hy)).sub
    (continuous_vol.continuousAt.tendsto.comp hy)

theorem carry_of_limit [l.NeBot] (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y))
    (h : ∀ᶠ i in l, (x i).Carry f (y i)) : X.Carry f Y := by
  have hf := h.exists.choose_spec.admits
  exact ⟨hf, tendsto_nhds_unique_of_eventuallyEq (tendsto_extend hf hx hy) hy
    (h.mono fun _ hi => hi.eq)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud
