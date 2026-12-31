module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win.Plateau

/-!
# Fan bounds and cofinality
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open Filter

/-- Support and height bounds. -/
structure Win.Bounds (w : Win) (R H : ℝ) : Prop where
  range (t) : 0 < w t → |t| ≤ R
  high (t) : w t ≤ H

namespace Win

lemma Bounds.mono {w : Win} {R H R' H'} (b : w.Bounds R H)
    (r : R ≤ R') (h : H ≤ H') : w.Bounds R' H' :=
  ⟨fun t p ↦ (b.range t p).trans r, fun t ↦ (b.high t).trans h⟩

lemma eventually_bounds (w : Win) : ∀ᶠ r : ℝ in atTop, w.Bounds r r := by
  obtain ⟨a,ha⟩ := IsCompact.bddBelow w.compact
  obtain ⟨b,hb⟩ := IsCompact.bddAbove w.compact
  obtain ⟨c,hc⟩ := (IsCompact.image w.compact w.smooth.continuous).bddAbove
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b,
    eventually_ge_atTop c, eventually_ge_atTop 0] with r ra rb rc rp
  constructor
  · intro t p
    have mem := subset_tsupport w.f p.ne'
    exact abs_le.mpr ⟨(neg_le.mp ra).trans (ha mem), (hb mem).trans rb⟩
  · intro t
    by_cases z : w t = 0
    · exact z.le.trans rp
    exact (hc ⟨t,subset_tsupport w.f z,rfl⟩).trans rc

lemma bounds_plateau {δ R H : ℝ} (p : 0 < δ) (hp : 0 ≤ H) :
    (plateau (-R) R H p).Bounds (R+δ) H := by
  refine ⟨fun t h ↦ ?_, plateau_le p hp⟩
  have q := plateau_pos h
  rw [abs_le]
  constructor <;> linarith

/-- A universal increasing family of windows. -/
def scale (n : ℕ) : Win := plateau (-n) n n zero_lt_one

lemma scale_mono : Monotone scale := by
  intro m n h
  have e : (m : ℝ) ≤ n := by exact_mod_cast h
  exact plateau_mono _ (neg_le_neg e) e e

lemma scale_eq {n : ℕ} {t : ℝ} (h : |t| ≤ n) : scale n t = n :=
  plateau_eq _ (by positivity) (abs_le.mp h).1 (abs_le.mp h).2

lemma scale_bounds (n) : (scale n).Bounds (n+1) n :=
  bounds_plateau _ (by positivity)

lemma le_scale (w : Win) : ∀ᶠ n in atTop, w ≤ scale n := by
  obtain ⟨r,b⟩ := w.eventually_bounds.exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)]
    with n hn
  intro t
  rcases (w.nonneg t).eq_or_lt with e|p
  · rw [← e]; exact (scale n).nonneg _
  · rw [scale_eq ((b.range _ p).trans hn)]
    exact (b.high _).trans hn

end Win

/-- Times span at most R; each depth at most H. -/
structure Box.Bounds (x : Box) (s : Finset ℕ) (R H : ℝ) : Prop where
  span (i) (hi : i ∈ s) (j) (hj : j ∈ s) : |x.lag i j| ≤ R
  high (i) (hi : i ∈ s) : x.a i ≤ H

lemma Box.Bounds.mono {x : Box} {s t R H R' H'} (b : x.Bounds s R H)
    (sub : t ⊆ s) (r : R ≤ R') (h : H ≤ H') : x.Bounds t R' H' :=
  ⟨fun i hi j hj ↦ (b.span i (sub hi) j (sub hj)).trans r,
    fun i hi ↦ (b.high i (sub hi)).trans h⟩

lemma Box.Bounds.pair {x : Box} {s R H} (b : x.Bounds s R H)
    {i j} (hi : i ∈ s) (hj : j ∈ s) :
    x.a i + Real.exp (-(x.lag i j)) * x.a j ≤ H + Real.exp R * H :=
  add_le_add (b.high _ hi) (mul_le_mul
    (Real.exp_le_exp.mpr ((neg_le_abs _).trans (b.span i hi j hj)))
    (b.high _ hj) (x.pos _).le (Real.exp_pos _).le)

namespace Fan

/-- Uniform coordinate bounds for the leaf windows. -/
def Bounds (D : Fan) (R H : ℝ) :=
  ∀ i ∈ D.leaves, (D.win i).Bounds R H

lemma eventually_bounds (D : Fan) : ∀ᶠ r : ℝ in atTop, D.Bounds r r :=
  (eventually_all_finset D.leaves).mpr (fun i _ ↦ (D.win i).eventually_bounds)

variable {D : Fan} {R H : ℝ} {x : Box}

lemma Bounds.span (b : D.Bounds R H) (rp : 0 ≤ R) (hx : x ∈ D.mask)
    (i) (hi : i ∈ D.face) (j) (hj : j ∈ D.face) :
    |x.lag i j| ≤ 2 * R := by
  have p k (hk : k ∈ D.face) : |x.t k - x.t D.root| ≤ R := by
    obtain rfl|ne := eq_or_ne k D.root
    · simpa
    have kl : k ∈ D.leaves := Finset.mem_erase.mpr ⟨ne,hk⟩
    exact (b k kl).range _ (pos hx kl)
  rw [abs_le, Box.lag]
  constructor <;> linarith [abs_le.mp (p i hi), abs_le.mp (p j hj)]

lemma Bounds.box (b : D.Bounds R H) (rp : 0 ≤ R)
    (two : 1 < D.face.card) (hx : x ∈ D.mask) :
    x.Bounds D.face (2 * R) (Real.exp R * H) := by
  refine ⟨b.span rp hx, fun i hi ↦ ?_⟩
  obtain rfl|ne := eq_or_ne i D.root
  · obtain ⟨j,hj⟩ : D.leaves.Nonempty :=
      Finset.card_pos.mp (by rw [leaves, Finset.card_erase_of_mem D.rooted]; omega)
    have r := (b j hj).range _ (pos hx hj)
    have a : Real.exp (-R) * x.a D.root ≤ H :=
      calc
        _ ≤ Real.exp (-(x.lag j D.root)) * x.a D.root :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (abs_le.mp r).2))
            (x.pos _).le
        _ ≤ _ := (le_add_of_nonneg_left (x.pos j).le).trans
          ((hx _ hj).le.trans ((b j hj).high _))
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at a
    exact a
  · have il : i ∈ D.leaves := Finset.mem_erase.mpr ⟨ne,hi⟩
    have a : x.a i ≤ H := (le_add_of_nonneg_right
      (mul_pos (Real.exp_pos _) (x.pos D.root)).le).trans
        ((hx _ il).le.trans ((b i il).high _))
    exact a.trans (le_mul_of_one_le_left ((x.pos _).le.trans a)
      (Real.one_le_exp rp))

/-- Stars with constant window. -/
def star (s : Finset ℕ) (r : ℕ) (pr : r ∈ s) (w : Win) : Fan :=
  ⟨s, r, pr, fun _ ↦ w⟩

variable {s : Finset ℕ} {r : ℕ}

lemma star_bounds (pr : r ∈ s) {w : Win} (b : w.Bounds R H) :
    (star s r pr w).Bounds R H := fun _ _ ↦ b

lemma star_shrink (pr : r ∈ s) {u w : Win} (le : u ≤ w) :
    (star s r pr u).Shrink (star s r pr w) :=
  ⟨rfl,rfl,fun _ _ ↦ le⟩

lemma star_contains (pr : r ∈ s) {w : Win}
    (high : ∀ t, |t| ≤ R → H + Real.exp R * H < w t)
    (b : x.Bounds s R H) : x ∈ (star s r pr w).mask := by
  intro i hi
  have m : i ∈ s := Finset.mem_of_mem_erase hi
  exact (b.pair m pr).trans_lt (high _ (b.span i m r pr))

lemma star_scale_contains (pr : r ∈ s) {n : ℕ}
    (nr : R ≤ n) (nh : H + Real.exp R * H < n)
    (b : x.Bounds s R H) : x ∈ (star s r pr (Win.scale n)).mask :=
  star_contains pr (fun _ p ↦ by rwa [Win.scale_eq (p.trans nr)]) b

lemma star_scale_cofinal (pr : r ∈ s) (sub : s ⊆ D.face) :
    ∀ᶠ n in atTop, D ≤ star s r pr (Win.scale n) := by
  obtain ⟨r',b,p⟩ := (D.eventually_bounds.and (eventually_ge_atTop 0)).exists
  let H := Real.exp r' * r'
  let R := 2 * r'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (H + Real.exp R * H))]
    with n nr nh
  refine ⟨sub, fun z hz i hi ↦ ?_⟩
  have pair : i ≠ r ∧ i ∈ s := Finset.mem_erase.mp hi
  have two := Finset.one_lt_card.mpr ⟨i,sub pair.2,r,sub pr,pair.1⟩
  exact star_scale_contains pr nr nh ((b.box p two hz).mono sub le_rfl le_rfl) i hi

lemma star_scale_expand (D : Fan) :
    ∀ᶠ n in atTop, D.Shrink (star D.face D.root D.rooted (Win.scale n)) := by
  have : ∀ᶠ n in atTop, ∀ i ∈ D.leaves, D.win i ≤ Win.scale n :=
    (eventually_all_finset _).mpr (fun i _ ↦ (D.win i).le_scale)
  exact this.mono (fun _ e ↦ ⟨rfl,rfl,e⟩)

lemma star_scale_cover (pr : r ∈ s) {u : ℕ → ℕ} (cof : Tendsto u atTop atTop) :
    Area.full s ≤ ⨆ n, (star s r pr (Win.scale (u n))).area := by
  intro E he
  obtain ⟨n,h⟩ := (cof.eventually (star_scale_cofinal (D := E) pr he)).exists
  exact le_iSup (fun n ↦ (star s r pr (Win.scale (u n))).area) n h

end Fan

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
