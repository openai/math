module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Over
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Point
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.SplitLocal

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace BFlag

open Scheme.Hom

variable {X S : Scheme.{0}} {m n : ℕ}

section

variable (F : BFlag X)

/-- Inclusion of thick corner into X. -/
abbrev inc (b : Side) (m n : ℕ) := F.κι b m n ≫ F.ι m

theorem hypD (m : ℕ) : (F.ι m).IsHypersurface (F.x ^ m) := F.reg_x.thick _

theorem hypK (b : Side) (m n : ℕ) :
    (F.κι b m n).IsHypersurface (F.axisD b m ^ n) :=
  (F.reg_axisD b m).thick _

variable {b : Side}

theorem nonunit_K (p : F.K b m n) : ¬ IsUnit (F.axis b (F.inc b m n p)) :=
  fun h => (F.hypK b m n).nonunit p
    ((h.map ((F.ι m).mapOs (F.κι b m n p))).pow n)

theorem inc_z : (F.inc b m n).rawMap F.z = 1 := by
  funext p
  rw [rawMap_apply, F.z_one (p := F.inc b m n p) (F.nonunit_D (F.κι b m n p)) (F.nonunit_K p), map_one]; rfl

theorem inc_H : (F.inc b m n).lineMap F.H = 1 := by
  have := F.reg_z.pull (F.inc b m n)
  rw [inc_z] at this
  exact LineBundle.ext_unit fun p => ⟨1, this p, LineBundle.reg_one _ p, isUnit_one⟩

theorem inc_reg_mark (b' : Side) (i : ℕ) :
    ((F.inc b m n).lineMap (F.H / F.Hx)).Reg ((F.inc b m n).rawMap (F.mark b' i)) := by
  intro p
  apply LineBundle.RegAt.pull
  apply F.reg_mark
  change IsUnit (F.z _)
  rw [F.z_one (p := F.inc b m n p) (F.nonunit_D (F.κι b m n p)) (F.nonunit_K p)]
  exact isUnit_one

theorem range_inc (hm : 0 < m) (hn : 0 < n) (p : X) :
    p ∈ Set.range (F.inc b m n) ↔ ¬ IsUnit (F.x p) ∧ ¬ IsUnit (F.axis b p) := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨F.nonunit_D (F.κι b m n p), F.nonunit_K p⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨p, rfl⟩ := ((F.hypD m).mem_range_iff p).mpr
      (fun h => hx ((isUnit_pow_iff hm.ne').mp h))
    obtain ⟨q, rfl⟩ := ((F.hypK b m n).mem_range_iff p).mpr fun h =>
      hy ((isUnit_map_iff ((F.ι m).mapOs p) _).mp ((isUnit_pow_iff hn.ne').mp h))
    exact ⟨q, rfl⟩

end

namespace Split

variable {F : BFlag X} {π : X ⟶ S} {d : ℕ} (h : F.Split π d)

@[simp]
theorem π_point (b : Mark d) (s : S) : π (h.point b s) = s := by
  simp [point, ← comp_apply]

@[reassoc (attr := simp)]
theorem σK_inc (hm : 0 < m) (hn : 0 < n) (b : Mark d) :
    h.σK hm hn b ≫ F.inc b.1 m n = h.σ b := by simp [inc]

@[simp]
theorem inc_pointK (hm : 0 < m) (hn : 0 < n) (b : Mark d) (s : S) :
    F.inc b.1 m n (h.pointK hm hn b s) = h.point b s := by
  rw [point, pointK, ← comp_apply, σK_inc]

theorem nonunit_point (b : Mark d) (s : S) :
    ¬ IsUnit (F.x (h.point b s)) ∧ ¬ IsUnit (F.axis b.1 (h.point b s)) :=
  (F.range_inc zero_lt_one zero_lt_one _).mp ⟨_, h.inc_pointK zero_lt_one zero_lt_one b s⟩

theorem unit_mark (b : Mark d) (j : Fin d) (s : S) :
    IsUnit (F.mark b.1 j (h.point b s)) ↔ b.2 = j := by
  rw [point, ← isUnit_map_iff ((h.σ b).mapOs s), ← rawMap_apply, h.σ_mark]
  by_cases e : b.2 = j <;> simp [e]

include h in
private theorem simple (b : Side) (p : F.K b 1 1) :
    Function.Bijective ((F.inc b 1 1 ≫ π).mapOs p) ∧
      ∃ i, h.pointK zero_lt_one zero_lt_one (b, i) (π (F.inc b 1 1 p)) = p ∧
        ∀ j : Fin d, (F.inc b 1 1).rawMap (F.mark b j) p = if i = j then 1 else 0 := by
  have eq : F.inc b 1 1 ≫ π = F.κι b 1 1 ≫ F.ι 1 ≫ π := Category.assoc ..
  have hf := h.finite_flat_corner b 1 1
  have hr := h.rank_corner b
  rw [← eq] at hf hr
  obtain ⟨_, _⟩ := hf
  refine split_stalk hr (fun i => h.σK zero_lt_one zero_lt_one (b, i)) ?_
    (fun j => (F.inc b 1 1).rawMap (F.mark b j)) ?_ ?_ p
  · intro; rw [← Category.assoc, σK_inc, σ_comp]
  · intro j; simpa [h.hx_eq] using F.inc_reg_mark (b := b) (m := 1)
      (n := 1) b j
  · intro i j; rw [← RingHom.comp_apply, ← comp_rawMap, σK_inc]
    exact h.σ_mark (b, i) j

include h in
theorem bijective_simple (b : Side) (p : F.K b 1 1) :
    Function.Bijective ((F.inc b 1 1 ≫ π).mapOs p) := (h.simple b p).1

theorem exists_point {b : Side} {p : X} (hx : ¬ IsUnit (F.x p)) (hb : ¬ IsUnit (F.axis b p)) :
    ∃ i, h.point (b, i) (π p) = p := by
  obtain ⟨p, rfl⟩ := (F.range_inc zero_lt_one zero_lt_one p).mpr ⟨hx, hb⟩
  obtain ⟨i, hi, -⟩ := (h.simple b p).2
  exact ⟨i, by rw [← h.inc_pointK zero_lt_one zero_lt_one, hi]⟩

theorem point_eq_iff (b : Mark d) (s : S) (p : X) :
    h.point b s = p ↔
      ¬ IsUnit (F.x p) ∧ ¬ IsUnit (F.axis b.1 p) ∧ IsUnit (F.mark b.1 b.2 p) ∧ π p = s := by
  constructor
  · rintro rfl
    exact ⟨(h.nonunit_point ..).1, (h.nonunit_point ..).2,
      (h.unit_mark b b.2 s).mpr rfl, h.π_point ..⟩
  · rintro ⟨hx, hy, hm, rfl⟩
    obtain ⟨i, hi⟩ := h.exists_point hx hy
    rw [← hi] at hm
    have e : i = b.2 := (h.unit_mark (b.1, i) b.2 _).mp hm
    subst i
    exact hi

theorem point_map {Y T : Scheme.{0}} {G : BFlag Y} {π' : Y ⟶ T} (h' : G.Split π' d)
    {u : X ⟶ Y} (hu : G.pull u = F) (b : Mark d) (s : S) (t : T)
    (w : π' (u (h.point b s)) = t) : u (h.point b s) = h'.point b t := by
  have H := (h.point_eq_iff b s _).mp rfl
  subst F
  symm
  rw [h'.point_eq_iff]
  simp only [pull_x, pull_axis, pull_mark, rawMap_apply, isUnit_map_iff] at H
  exact ⟨H.1, H.2.1, H.2.2.1, w⟩

@[simp] theorem point_inj (b b' : Mark d) (s s' : S) :
    h.point b s = h.point b' s' ↔ b = b' ∧ s = s' := by
  constructor
  · rw [point_eq_iff, π_point]
    rcases b with ⟨c, i⟩
    rcases b' with ⟨c', j⟩
    rintro ⟨hx, hy, hm, rfl⟩
    have e : c = c' := by
      have hh := F.unit_y_or_w hx
      have hy' := (h.nonunit_point (c', j) s').2
      cases c <;> cases c' <;> first | rfl | simp only [axis_Y, axis_W] at hy hy'; tauto
    subst c
    rw [← (h.unit_mark (c', j) i s').mp hm]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem exists_pointD (hm : 0 < m) {b : Side} {p : F.D m}
    (hp : ¬ IsUnit (F.axisD b m p)) :
    ∃ i, h.pointD hm (b, i) (π (F.ι m p)) = p := by
  obtain ⟨i, hi⟩ := h.exists_point (F.nonunit_D p)
    (fun hy : IsUnit (F.axis b _) => hp (hy.map ((F.ι m).mapOs p)))
  exact ⟨i, (F.ι m).isClosedEmbedding.injective (by rw [ι_pointD, hi])⟩

theorem exists_pointK (hm : 0 < m) (hn : 0 < n) {b : Side} (p : F.K b m n) :
    ∃ i, h.pointK hm hn (b, i) (π (F.inc b m n p)) = p := by
  obtain ⟨i, hi⟩ := h.exists_point (p := F.inc b m n p)
    (F.nonunit_D (F.κι b m n p)) (F.nonunit_K p)
  exact ⟨i, (F.inc b m n).isClosedEmbedding.injective (by rw [h.inc_pointK hm hn (b, i), hi])⟩

end Split

/-- Which germs vanish on a thick corner. -/
theorem inc_mapOs_zero (F : BFlag X) {b : Side} (q : F.K b m n) (r) :
    (F.inc b m n).mapOs q r = 0 ↔
      ∃ c d, r = F.x (F.inc b m n q) ^ m * c + F.axis b (F.inc b m n q) ^ n * d := by
  unfold inc at *
  revert r
  rw [comp_mapOs]
  let y := F.κι b m n q
  change ∀ r : X.Os (F.ι m y), (F.κι b m n).mapOs q ((F.ι m).mapOs y r) = 0 ↔
    ∃ c d, r = F.x (F.ι m y) ^ m * c + F.axis b (F.ι m y) ^ n * d
  intro r
  rw [(F.hypK b m n).mapOs_zero_iff,
    Pi.pow_apply, axisD, rawMap_apply, ← map_pow]
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨d, rfl⟩ := (show Function.Surjective ((F.ι m).mapOs _) from
      SurjectiveOnStalks.stalkMap_surjective (F.ι m) y) d
    rw [← map_mul, ← sub_eq_zero, ← map_sub, (F.hypD m).mapOs_zero_iff] at hd
    obtain ⟨c, hc⟩ := hd
    exact ⟨c, d, sub_eq_iff_eq_add.mp hc⟩
  · rintro ⟨c, d, h⟩
    have hd := ((F.hypD m).mapOs_zero_iff (F.κι b m n q) _).mpr ⟨c, rfl⟩
    rw [h]
    exact ⟨(F.ι m).mapOs _ d, (map_add ..).trans ((congrArg₂ (· + ·) hd (map_mul ..)).trans (zero_add _))⟩

namespace Split

variable {F : BFlag X} {π : X ⟶ S} {d : ℕ} (h : F.Split π d)

theorem simple_mark (b : Mark d) (s : S) (j : Fin d) :
    (F.inc b.1 1 1).rawMap (F.mark b.1 j) (h.pointK zero_lt_one zero_lt_one b s) =
      if b.2 = j then 1 else 0 := by
  obtain ⟨i, hi, hmark⟩ := (h.simple b.1 (h.pointK zero_lt_one zero_lt_one b s)).2
  rw [inc_pointK, π_point] at hi
  have hi' := congrArg (F.inc b.1 1 1) hi
  rw [h.inc_pointK zero_lt_one zero_lt_one (b.1, i), inc_pointK, point_inj] at hi'
  have : i = b.2 := congrArg Prod.snd hi'.1
  subst i
  exact hmark j

theorem mark_linear (b : Mark d) (s : S) (j : Fin d) :
    ∃ c a, F.mark b.1 j (h.point b s) - (if b.2 = j then 1 else 0) =
      F.x (h.point b s) * c + F.axis b.1 (h.point b s) * a := by
  let q := h.pointK zero_lt_one zero_lt_one b s
  rw [← h.inc_pointK zero_lt_one zero_lt_one]
  have := h.simple_mark b s j
  rw [rawMap_apply] at this
  simpa only [pow_one] using (F.inc_mapOs_zero q
    (F.mark b.1 j _ - (if b.2 = j then 1 else 0))).mp (by
      rw [map_sub, this, sub_eq_zero]
      symm
      split
      · exact map_one _
      · exact map_zero _)

theorem mark_power (b : Mark d) (s : S) (j : Fin d)
    (p k : ℕ) [Fact p.Prime] (ch : ∀ x, CharP (X.Os x) p)
    (hm : 0 < m) (hn : 0 < n) (hm' : m ≤ p ^ k) (hn' : n ≤ p ^ k) :
    ((F.inc b.1 m n).rawMap (F.mark b.1 j) (h.pointK hm hn b s)) ^ p ^ k =
      if b.2 = j then 1 else 0 := by
  let q := h.pointK hm hn b s
  have hq := h.mark_linear b s j
  rw [← h.inc_pointK hm hn] at hq
  let r := F.mark b.1 j (F.inc b.1 m n q)
  let a : X.Os (F.inc b.1 m n q) := if b.2 = j then 1 else 0
  have := ch (F.inc b.1 m n q)
  have ha : a ^ p ^ k = a := by
    have : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    unfold a; split
    · exact one_pow _
    · exact zero_pow (pow_ne_zero k this)
  have H : (F.inc b.1 m n).mapOs q (r ^ p ^ k - a) = 0 := by
    obtain ⟨c, d, hcd⟩ := hq
    apply (F.inc_mapOs_zero ..).mpr
    change r - a = _ at hcd
    rw [← ha, ← sub_pow_char_pow, hcd, add_pow_char_pow, mul_pow, mul_pow]
    have h₁ := dvd_mul_of_dvd_left (pow_dvd_pow (F.x (F.inc b.1 m n q)) hm') (c ^ p ^ k)
    have h₂ := dvd_mul_of_dvd_left (pow_dvd_pow (F.axis b.1 (F.inc b.1 m n q)) hn') (d ^ p ^ k)
    obtain ⟨u, hu⟩ := h₁
    obtain ⟨v, hv⟩ := h₂
    exact ⟨u, v, congrArg₂ (· + ·) hu hv⟩
  rw [map_sub, map_pow, sub_eq_zero] at H
  refine H.trans ?_
  unfold a
  split
  · exact map_one _
  · exact map_zero _

end Split
end BFlag
end OAI.AlgebraicGeometry.FunctionFieldBSD
