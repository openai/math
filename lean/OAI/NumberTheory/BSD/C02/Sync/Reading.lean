module
public import OAI.NumberTheory.BSD.C02.Sync.Render

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Sync
open HeckeWeil.AR HeckeWeil.G Filter
open Finset
open scoped Topology BigOperators

section

variable {X : Type*} [Cat X] (x y : Tits X) {s t : ℝ}

def slope (t : ℝ) := -rayPair x (y t) / t

lemma slope_bound (ht : 0 < t) : |slope x y t| ≤ size (x 1) * size (y 1) := by
  rw [slope, abs_div, abs_neg, abs_of_pos ht, div_le_iff₀ ht]
  exact (abs_rayPair x _).trans (by rw [y.size_apply ht.le]; exact le_of_eq (by ring))

lemma slope_mono (hs : 0 < s) (hst : s ≤ t) : slope x y s ≤ slope x y t := by
  have h := rayPair_chord x 0 (y t) (fraction s t)
  rw [y.chord_fraction hs.le hst, fraction_eq hs.le hst, rayPair_origin,
    mul_zero, zero_add] at h
  rw [slope, slope, div_le_iff₀ hs]
  exact (neg_le_neg h).trans_eq (by ring)

lemma tends_diag :
    Tendsto (fun t => pair (x t) (y t) / t^2) atTop (𝓝 (pair x y)) := by
  refine (((((x.heads.size).pow 2).add (y.heads.size.pow 2)).sub
    ((x.tends y).pow 2)).div_const 2).congr fun t => ?_
  simp only [pair, div_pow]
  ring

lemma le_slope (ht : 0 < t) : -(pair (x t) (y t) / t^2) ≤ slope x y t := by
  rw [slope, neg_div, neg_le_neg_iff, sq, div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ ht.le
  rw [le_div_iff₀' ht]
  exact (rayPair_sandwich _ _ ht.le).1

lemma slope_le (ht : 0 < t) : slope x y t ≤ -pair x y := by
  have e : charge Tits.evalOne x = rayPair x := by simp [charge, Tits.evalOne_dil]
  have h := Tits.isSolar_evalOne.pair_le_charge x (dil t y)
  rw [pair_dil_right ht.le, e, Tits.evalOne_dil] at h
  rwa [slope, div_le_iff₀' ht, mul_neg, neg_le_neg_iff]

lemma tendsto_slope : Tendsto (slope x y) atTop (𝓝 (-pair x y)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (tends_diag x y).neg tendsto_const_nhds
    ((eventually_gt_atTop _).mono fun _ ht => le_slope x y ht)
    ((eventually_gt_atTop _).mono fun _ ht => slope_le x y ht)

end

variable {P : Type} {ν : P → ℝ} {M : Mesh ν} {v : P} {s : ℕ → ℝ}
  {F : Frame} [Copies F] {D : Persona M F} {A : F}

namespace Plate
variable {V : View M v s} {Y : Web F} [Lat Y] [Blocks Y] (p : Plate D V Y)

lemma tendsto_pair {f g : V.Row D A} {x y} (hx : p.Lim f x) (hy : p.Lim g y) :
    Tendsto (fun i => 𝔼 j, pair (f i j) (g i j) / V.unit i ^ 2) V.uf (𝓝 (pair x y)) := by
  refine ((((p.size_sq hx).add (p.size_sq hy)).sub
    (p.dist_sq hx hy)).div_const 2).congr fun i => ?_
  rw [← expect_add_distrib, ← expect_sub_distrib, expect_div]
  refine expect_congr rfl fun j _ => ?_
  simp only [pair, div_pow]
  ring

lemma tendsto_ray {x : D.Family A} {y : Y.sky A}
    (h : ∀ t, p.Lim (V.along x t) (y t))
    {f : V.Row D A} {z} (hf : p.Lim f z) :
    Tendsto (fun i => 𝔼 j, rayPair (x (V.obs i j)) (f i j) / V.unit i)
      V.uf (𝓝 (rayPair y z)) := by
  let P (t i) := 𝔼 j, pair (V.along x t i j) (f i j) / V.unit i ^ 2
  let E (i) := 𝔼 j, (size (f i j) / V.unit i)^2
  have pt (t) : Tendsto (P t) V.uf (𝓝 (pair (y t) z)) := p.tendsto_pair (h t) hf
  have et : Tendsto E V.uf (𝓝 (size z ^ 2)) := p.size_sq hf
  have k (i j) (t : ℝ) :
      t * (rayPair (x (V.obs i j)) (f i j) / V.unit i) =
      (V.unit i * t) * rayPair (x (V.obs i j)) (f i j) / V.unit i ^ 2 := by
    have hu : V.unit i ≠ 0 := (V.pos i).ne'
    field_simp
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨t,ht,hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((tendsto_rayPair y z).eventually (lt_mem_nhds ha))).exists
    have h' : a < (pair (y t) z - size z^2 / 2) / t :=
      hb.trans_eq (by rw [pair, div_mul_eq_div_div]; ring)
    filter_upwards [(((pt t).sub (et.div_const 2)).div_const t).eventually
      (lt_mem_nhds h')] with i hi
    refine hi.trans_le ((div_le_iff₀' ht).mpr ?_)
    unfold P E
    rw [expect_div, ← expect_sub_distrib, mul_expect]
    refine expect_le_expect fun j _ => ?_
    rw [k, div_pow, div_right_comm, ← sub_div]
    exact div_le_div_of_nonneg_right
      (sub_le_iff_le_add.mpr (rayPair_sandwich _ _ (mul_nonneg (V.pos i).le ht.le)).2)
      (sq_nonneg _)
  · intro a ha
    obtain ⟨t,ht,hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((tendsto_pair_apply y z).eventually (gt_mem_nhds ha))).exists
    filter_upwards [((pt t).div_const t).eventually (gt_mem_nhds hb)] with i hi
    refine lt_of_le_of_lt ((le_div_iff₀' ht).mpr ?_) hi
    rw [mul_expect]
    refine expect_le_expect fun j _ => ?_
    rw [k]
    exact div_le_div_of_nonneg_right
      (rayPair_sandwich _ _ (mul_nonneg (V.pos i).le ht.le)).1 (sq_nonneg _)

lemma tendsto_slope [Fintype P] (h : D.Valid) {x : D.Family A} {a} (hx : D.Quote x a)
    (m : Test A) (t : ℝ) :
    Tendsto (fun i => 𝔼 j,
      slope (x (V.obs i j)) (D.ray m (V.obs i j)) (V.unit i * t))
      V.uf (𝓝 (slope (p.render x) (m.eval Y.sky) t)) := by
  have r := p.tendsto_ray (p.lim_render h hx) (p.test m t)
  refine (r.neg.div_const t).congr fun i => ?_
  rw [← expect_neg_distrib, expect_div]
  refine expect_congr rfl fun j _ => ?_
  rw [slope, div_mul_eq_div_div, ← neg_div]

end Plate

end OAI.NumberTheory.BSD.C02.Sync
