module

public import OAI.Geometry.PlaneColoring.ShortArc.Antipodes

/-!
# Circular caps

Basic inequalities for angles and short arcs; the part of a circle in a unit disk
(with distinct centers) is strictly convex in a small angular chart. In particular,
among three distinct points in a cap one lies strictly between the other two. Also
a sagitta estimate used to control distances via the endpoints of a short arc.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

open scoped Real RealInnerProductSpace

variable {x y z u v w : ℂ} {p q r s t : ℝ}

structure Pole (x y : ℂ) (t : ℝ) : Prop where
  ne : x ≠ y
  sub : y - x = dist x y • ray t

lemma exists_pole (hne : x ≠ y) (b : ℝ) :
    ∃ t, Pole x y t ∧ |t - b| ≤ 3 := by
  have h := dist_pos.mpr hne
  have hd : ‖(dist x y)⁻¹ • (y - x)‖ = 1 := by
    rw [norm_smul, ← dist_eq_norm, dist_comm y,
      Real.norm_of_nonneg (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne']
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ := exists_ray_eq_Ico (b - 3) hd
  refine ⟨t, ⟨hne, ?_⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  rw [he, smul_smul, mul_inv_cancel₀ h.ne', one_smul]

namespace Pole

variable (h : Pole x y t)
include h

lemma sq (s : ℝ) :
    dist (x + ray s) y ^ 2 =
      1 - 2 * (dist x y * ⟪ray t, ray s⟫) + dist x y ^ 2 := by
  rw [dist_eq_norm, show x + ray s - y = ray s - (y - x) by abel,
    norm_sub_sq_real, norm_ray, one_pow, ← dist_eq_norm, dist_comm y,
    h.sub, real_inner_smul_right, real_inner_comm]

lemma lt (hp : |t - p| ≤ 3) (hq : |t - q| ≤ 3)
    (hlt : |t - p| < |t - q|) :
    dist (x + ray p) y < dist (x + ray q) y := by
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, h.sq, h.sq]
  refine add_lt_add_left (sub_lt_sub_left ?_ _) _
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left ((inner_ray_lt_iff hq hp).mpr hlt) (dist_pos.mpr h.ne))
    (by norm_num)

lemma chart (hx : dist u x = 1) (hy : dist u y ≤ 1) :
    ∃ p, |t - p| < 3 / 2 ∧ x + ray p = u := by
  rw [dist_eq_norm] at hx
  obtain ⟨p, ⟨hp,hp'⟩, he⟩ := exists_ray_eq_Ico (t - 3) hx
  have eu : x + ray p = u := by rw [he, add_sub_cancel]
  refine ⟨p, (inner_ray_pos (abs_le.mpr ⟨by linarith, by linarith⟩)).mp ?_, eu⟩
  have hd := dist_pos.mpr h.ne
  have b := (sq_le_sq₀ dist_nonneg zero_le_one).mpr hy
  rw [← eu, h.sq] at b
  exact pos_of_mul_pos_right (by linarith only [b, sq_pos_of_pos hd]) hd.le

/-- A minimum excursion goes through the pole. -/
lemma excursion (hr : |t - r| ≤ 3) (hp : p < r) (hq : r < q)
    (hp' : dist (x + ray r) y ≤ dist (x + ray p) y)
    (hq' : dist (x + ray r) y ≤ dist (x + ray q) y) : p < t ∧ t < q := by
  have aux {a} (h' : dist (x + ray r) y ≤ dist (x + ray a) y) :
      ¬ |t - a| < |t - r| :=
    fun g => h'.not_gt (h.lt (le_trans g.le hr) hr g)
  constructor
  · by_contra! g
    apply aux hp'
    rw [abs_of_nonpos (sub_nonpos.mpr g),
      abs_of_neg (sub_neg.mpr (g.trans_lt hp))]
    linarith only [hp]
  · by_contra! g
    apply aux hq'
    rw [abs_of_nonneg (sub_nonneg.mpr g),
      abs_of_pos (sub_pos.mpr (hq.trans_le g))]
    linarith only [hq]

/-- A point at angle within half a unit of the pole. -/
lemma half (hp : |t - p| < 1/2) :
    dist (x + ray p) y ^ 2 < 1 - 2 * (dist x y * (√3 / 2)) + dist x y ^ 2 := by
  rw [h.sq]
  refine add_lt_add_left (sub_lt_sub_left (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left ?_ (dist_pos.mpr h.ne)) (by norm_num)) _) _
  have hcos : ⟪ray (1 / 2), ray 0⟫ = √3 / 2 := by
    rw [inner_ray, sub_zero, show 1 / 2 * (π / 3) = π / 6 by ring, Real.cos_pi_div_six]
  rw [← hcos, inner_ray_lt_iff (by norm_num) (le_trans hp.le (by norm_num))]
  simpa using hp

end Pole

lemma minimum_bound (hne : x ≠ y) (hp : p < t) (hq : t < q) (hlen : q - p < 1)
    (hp' : dist (x + ray t) y ≤ dist (x + ray p) y)
    (hq' : dist (x + ray t) y ≤ dist (x + ray q) y)
    (hr : 0 ≤ r) (hrp : r ≤ dist (x + ray p) y) (hrq : r ≤ dist (x + ray q) y) :
    r ^ 2 < 1 - 2 * (dist x y * (√3 / 2)) + dist x y ^ 2 := by
  obtain ⟨d,h,hd⟩ := exists_pole hne t
  obtain ⟨hp,hq⟩ := h.excursion hd hp hq hp' hq'
  by_cases g : |d - p| < 1 / 2
  · exact lt_of_le_of_lt ((sq_le_sq₀ hr dist_nonneg).mpr hrp) (h.half g)
  · rw [abs_of_pos (sub_pos.mpr hp), not_lt] at g
    have : |d - q| < 1 / 2 := by
      rw [abs_of_neg (sub_neg.mpr hq)]
      linarith only [g, hlen]
    exact lt_of_le_of_lt ((sq_le_sq₀ hr dist_nonneg).mpr hrq) (h.half this)

lemma sqrtThree_bounds : 1 < √3 ∧ √3 < 2 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

lemma cap_exterior (hne : x ≠ y) (hd : dist x y ≤ 1)
    (hp : p < t) (hq : t < q) (hlen : q - p < 1)
    (hp' : 1 ≤ dist (x + ray p) y) (hq' : 1 ≤ dist (x + ray q) y) :
    1 < dist (x + ray t) y := by
  by_contra! g
  have b := minimum_bound hne hp hq hlen (g.trans hp') (g.trans hq') zero_le_one hp' hq'
  linarith only [b, mul_le_mul_of_nonneg_left (hd.trans sqrtThree_bounds.1.le)
    (dist_nonneg (x:=x) (y:=y))]

lemma sagitta (a : ShortArc) (hr : 0 ≤ r)
    (h : ∀ b, r ≤ dist (a.tip x b) y) (hu : u ∈ a.trace x) :
    √(r^2-1/4) + √3/2 - 1 ≤ dist u y := by
  rcases le_or_gt r (dist u y) with g|g
  · have rs : √(r^2-1/4) ≤ r := Real.sqrt_le_iff.mpr ⟨hr, by linarith⟩
    linarith only [g, rs, sqrtThree_bounds.2]
  have hx := a.dist_mem hu
  have hne : x ≠ y := by
    rintro rfl
    rw [dist_comm, hx] at g
    have := h true
    rw [dist_comm, a.dist_tip] at this
    exact g.not_ge this
  have body : u ∈ a.body x := (a.body_or_tip hu).resolve_right (by
    rintro ⟨b,rfl⟩; exact g.not_ge (h b))
  have b : r ^ 2 < 1 - 2 * (dist x y * (√3 / 2)) + dist x y ^ 2 := by
    obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := body
    have len : a.stop - a.start < 1 := by unfold ShortArc.stop; linarith only [a.short]
    exact minimum_bound hne ht ht' len (g.le.trans (h false)) (g.le.trans (h true))
      hr (h false) (h true)
  have rs : √(r^2-1/4) ≤ |dist x y - √3/2| := by
    rw [Real.sqrt_le_iff, sq_abs]
    exact ⟨abs_nonneg _, by linarith only [b, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]⟩
  rw [sub_le_iff_le_add, ← le_sub_iff_add_le]
  refine rs.trans (abs_le.mpr ⟨?_,?_⟩)
  · linarith only [hx, dist_triangle x y u, dist_comm y u, sqrtThree_bounds.2]
  · linarith only [hx, dist_triangle x u y]

/-- Strictly between on the shorter arc (either half allowed for antipodes). -/
def Middle (x u v w : ℂ) : Prop :=
  ∃ p q r : ℝ, x + ray p = u ∧ x + ray q = v ∧ x + ray r = w ∧
    |p - r| ≤ 3 ∧ ((p < q ∧ q < r) ∨ (r < q ∧ q < p))

lemma middle_mk (x : ℂ) (hp : p < q) (hr : q < r) (hlen : r - p ≤ 3) :
    Middle x (x + ray p) (x + ray q) (x + ray r) :=
  ⟨_,_,_,rfl,rfl,rfl,by rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr (hp.trans hr))],
    .inl ⟨hp,hr⟩⟩

namespace Middle

lemma lift (h : Middle x (x + ray p) v (x + ray r)) (hlen : |p - r| < 3) :
    ∃ q, x + ray q = v ∧ ((p < q ∧ q < r) ∨ (r < q ∧ q < p)) := by
  obtain ⟨a,b,c,ea,rfl,ec,hac,lt⟩ := h
  have e := add_left_cancel ea
  have eq : a - c = p - r := by
    apply ray_inj
    · obtain ⟨_,_⟩ := abs_lt.mp hlen
      obtain ⟨_,_⟩ := abs_le.mp hac
      rw [abs_lt]
      constructor <;> linarith
    · rw [ray_sub, ray_sub, e, add_left_cancel ec]
  refine ⟨p + (b-a), ?_, ?_⟩
  · rw [ray_add, ← e, ← ray_add, add_sub_cancel]
  · rcases lt with ⟨_,_⟩|⟨_,_⟩
    · left; constructor <;> linarith
    · right; constructor <;> linarith

lemma body (h : Middle x u v w) (a : ShortArc)
    (hu : u ∈ a.trace x) (hw : w ∈ a.trace x) : v ∈ a.body x := by
  obtain ⟨p,hp,rfl⟩ := hu
  obtain ⟨r,hr,rfl⟩ := hw
  obtain ⟨q,eq,lt⟩ := h.lift ((a.abs_lt hp hr).trans (by norm_num))
  refine ⟨q, ?_, eq⟩
  rcases lt with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨hp.1.trans_lt l, r.trans_le hr.2⟩
  · exact ⟨hr.1.trans_lt l, r.trans_le hp.2⟩

private lemma chart_gap {p r t : ℝ} (hp : |t-p| < 3/2) (hr : |t-r| < 3/2) :
    |p - r| < 3 := by
  rw [abs_sub_comm] at hp
  linarith only [hp, hr, abs_sub_le p t r]

private lemma farther {p q r : ℝ} (t : ℝ) (hp : p < q) (hr : q < r) :
    |t - q| < |t - p| ∨ |t - q| < |t - r| := by
  rcases le_total q t with h|h
  · left; rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact lt_of_lt_of_le (by linarith) (le_abs_self (t-p))
  · right; rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact lt_of_lt_of_le (by linarith) (neg_le_abs (t-r))

lemma disk (h : Middle x u v w) (hne : x ≠ y)
    (hu : dist u y ≤ 1) (hw : dist w y ≤ 1) : dist v y < 1 := by
  have ds : dist u x = 1 ∧ dist w x = 1 := by
    obtain ⟨_,_,_,rfl,_,rfl,_⟩ := h
    exact ⟨dist_add_ray' .., dist_add_ray' ..⟩
  obtain ⟨t,ht,_⟩ := exists_pole hne 0
  obtain ⟨p,hp,rfl⟩ := ht.chart ds.1 hu
  obtain ⟨r,hr,rfl⟩ := ht.chart ds.2 hw
  obtain ⟨q,rfl,lt⟩ := h.lift (chart_gap hp hr)
  have : |t-q| < |t-p| ∨ |t-q| < |t-r| :=
    lt.elim (fun e => farther t e.1 e.2) fun e => (farther t e.1 e.2).symm
  rcases this with l|l
  · have hp' : |t-p| ≤ 3 := hp.le.trans (by norm_num)
    exact (ht.lt (l.le.trans hp') hp' l).trans_le hu
  · have hr' : |t-r| ≤ 3 := hr.le.trans (by norm_num)
    exact (ht.lt (l.le.trans hr') hr' l).trans_le hw

lemma some (hne : x ≠ y) (hux : dist u x = 1) (hvx : dist v x = 1) (hwx : dist w x = 1)
    (hu : dist u y ≤ 1) (hv : dist v y ≤ 1) (hw : dist w y ≤ 1)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    Middle x u v w ∨ Middle x v u w ∨ Middle x u w v := by
  obtain ⟨t,ht,_⟩ := exists_pole hne 0
  obtain ⟨p,hp,rfl⟩ := ht.chart hux hu
  obtain ⟨q,hq,rfl⟩ := ht.chart hvx hv
  obtain ⟨r,hr,rfl⟩ := ht.chart hwx hw
  have order {p q r : ℝ} (a : p ≠ q) (b : q ≠ r) (c : p ≠ r) :
      ((p < q ∧ q < r) ∨ (r < q ∧ q < p)) ∨
      ((q < p ∧ p < r) ∨ (r < p ∧ p < q)) ∨
      ((p < r ∧ r < q) ∨ (q < r ∧ r < p)) := by
    rcases a.lt_or_gt with a|a <;> rcases b.lt_or_gt with b|b
    · exact .inl (.inl ⟨a,b⟩)
    · rcases c.lt_or_gt with c|c
      · exact .inr (.inr (.inl ⟨c,b⟩))
      · exact .inr (.inl (.inr ⟨c,a⟩))
    · rcases c.lt_or_gt with c|c
      · exact .inr (.inl (.inl ⟨a,c⟩))
      · exact .inr (.inr (.inr ⟨b,c⟩))
    · exact .inl (.inr ⟨b,a⟩)
  rcases order (p := p) (q := q) (r := r)
      (by rintro rfl; exact huv rfl)
      (by rintro rfl; exact hvw rfl)
      (by rintro rfl; exact huw rfl) with l|l|l
  · left; exact ⟨_,_,_,rfl,rfl,rfl,(chart_gap hp hr).le,l⟩
  · right; left; exact ⟨_,_,_,rfl,rfl,rfl,(chart_gap hq hr).le,l⟩
  · right; right; exact ⟨_,_,_,rfl,rfl,rfl,(chart_gap hp hq).le,l⟩

end Middle

lemma arc_middle (a : ShortArc) (hu : u ∈ a.body x) :
    Middle x (a.tip x false) u (a.tip x true) := by
  obtain ⟨_,⟨hp,hq⟩,rfl⟩ := hu
  exact middle_mk (p := a.start) (r := a.stop) x hp hq (by unfold ShortArc.stop; linarith only [a.short])

/-- Extremal points of cap intersections; in the applications consumers exhibit
a unit disk that is tight there and contains the whole set. -/
structure Terminal (x : ℂ) (K : Set ℂ) (u : ℂ) : Prop where
  mem : u ∈ K
  sphere : dist u x = 1
  support : ∃ y, x ≠ y ∧ (∀ v ∈ K, dist v y ≤ 1) ∧ dist u y = 1

namespace Terminal

variable {K : Set ℂ}

lemma no_middle (h : Terminal x K v) (hu : u ∈ K) (hw : w ∈ K) :
    ¬Middle x u v w := by
  obtain ⟨_,hne,g,e⟩ := h.support
  exact fun m => (m.disk hne (g _ hu) (g _ hw)).ne e

lemma between (hu : Terminal x K u) (hw : Terminal x K w) (hne : u ≠ w)
    (hv : v ∈ K) (hd : dist v x = 1) :
    v = u ∨ v = w ∨ Middle x u v w := by
  refine or_iff_not_imp_left.mpr fun vu => or_iff_not_imp_left.mpr fun vw => ?_
  obtain ⟨_,hne',g,_⟩ := hu.support
  rcases Middle.some hne' hu.sphere hd hw.sphere (g _ hu.mem) (g _ hv) (g _ hw.mem)
      (Ne.symm vu) vw hne with m|m|m
  · exact m
  · exact (hu.no_middle hv hw.mem m).elim
  · exact (hw.no_middle hu.mem hv m).elim

lemma two (hu : Terminal x K u) (hw : Terminal x K w) (hne : u ≠ w)
    (hv : Terminal x K v) : v = u ∨ v = w := by
  rcases hu.between hw hne hv.mem hv.sphere with e|e|m
  · exact .inl e
  · exact .inr e
  · exact (hv.no_middle hu.mem hw.mem m).elim

lemma arc (hu : Terminal x K u) (hw : Terminal x K w) (hne : u ≠ w)
    {a : ShortArc} (hau : u ∈ a.trace x) (haw : w ∈ a.trace x)
    (hv : v ∈ K) (hd : dist v x = 1) : v ∈ a.trace x := by
  rcases hu.between hw hne hv hd with rfl|rfl|m
  · exact hau
  · exact haw
  · exact a.body_subset _ (m.body a hau haw)

end Terminal

lemma cap_tips {K : Set ℂ} {a : ShortArc}
    (h : ∀ b, Terminal x K (a.tip x b)) (hu : u ∈ K) (hd : dist u x = 1) :
    u ∈ a.trace x :=
  (h false).arc (h true) ((a.tip_injective x).ne (by decide))
    (a.tip_mem ..) (a.tip_mem ..) hu hd

end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry
