module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Selector

@[expose] public section
noncomputable section

/-!
# Spectral calculation for one pair of geometric bins

After listening on a thin band I, the slope cutoff on the product
acts as:
* if first input at frequency high (>t·I with margin), raw product;
* if low, zero;
* if middle, only the middle of the second input can contribute,
  so both are at positive frequency.
This allows canonicalizing the middle part.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Knob

open Filter Topology Spectral
variable (k : Knob)

lemma plus_mono : Monotone k.plus := by
  intro i j hij
  unfold plus
  gcongr
  exact k.pos.le

lemma minus_mono : Monotone k.minus :=
  fun _ _ e => neg_le_neg (k.plus_mono (neg_le_neg e))

lemma plus_pos (i) : 0 < k.plus i := Real.exp_pos _

lemma minus_neg (i) : k.minus i < 0 := neg_neg_of_pos (k.plus_pos _)

lemma gap (i j) : 0 < k.plus i - k.minus j :=
  sub_pos.mpr ((k.minus_neg _).trans (k.plus_pos _))

lemma plus_step (i) : k.plus (i+1) ≤ k.plus i * (1+2*k.h) := by
  unfold plus
  rw [Int.cast_add, Int.cast_one, add_mul, one_mul, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h : k.h < 1 := by linarith [k.tiny]
  refine (Real.exp_bound_div_one_sub_of_interval k.pos.le h).trans
    ((div_le_iff₀ (sub_pos.mpr h)).mpr ?_)
  nlinarith [k.tiny,k.pos]

lemma minus_step (j) : k.minus (j+1) ≤ k.minus j * (1-k.h) := by
  unfold minus plus
  simp only [Int.cast_neg, Int.cast_add, Int.cast_one]
  rw [show -(↑j+1)*k.h = -↑j*k.h + -k.h by ring,
    Real.exp_add,neg_mul _ (1-k.h)]
  exact neg_le_neg (mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp (-k.h)]) (Real.exp_pos _).le)

/-- Low-frequency margin. -/
lemma low_geom {I : Band} {i j} {x y r}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : r = x+y)
    (hr : r ∈ Set.Icc I.a I.b) (hl : x ≤ (k.mid I).a) :
    k.plus (i+1)*x + k.minus (j+1)*y ≤ k.slope i j * r := by
  -- Enough x ≤ (t-2h)r
  have e : x ≤ (k.t-2*k.h)*r :=
    hl.trans (mul_le_mul (by linarith [k.pos]) hr.1 I.pos.le (by linarith [k.tiny,k.left]))
  let D := 2*k.h*(k.plus i-k.minus j)
  have a : k.plus (i+1) ≤ k.plus i + D :=
    (k.plus_step i).trans (by
      dsimp [D]; linarith [mul_neg_of_pos_of_neg k.pos (k.minus_neg j)])
  have b : k.minus (j+1) ≤ k.minus j + D :=
    (k.minus_step j).trans (by
      dsimp [D]; linarith [mul_pos k.pos (k.plus_pos i),
        mul_neg_of_pos_of_neg k.pos (k.minus_neg j)])
  refine (add_le_add (mul_le_mul_of_nonneg_right a hx)
    (mul_le_mul_of_nonneg_right b hy)).trans ?_
  subst r
  dsimp [D,slope]
  linarith only [mul_le_mul_of_nonneg_left e (k.gap i j).le]

/-- High-frequency margin. -/
lemma high_geom {I i j} {x y r} (hI : Thin k.h I)
    (hs : r = x+y) (hr : r ∈ Set.Icc I.a I.b) (hh : (k.mid I).b ≤ x) :
    k.slope i j * r + (k.plus i-k.minus j)*(k.h*I.a) ≤ k.plus i*x + k.minus j*y := by
  have e : k.t*r + k.h*I.a ≤ x := by
    refine (add_le_add (mul_le_mul_of_nonneg_left (hr.2.trans hI)
      (show 0 ≤ k.t by linarith [k.left])) le_rfl).trans (le_trans ?_ hh)
    dsimp [mid]
    linarith only [mul_nonneg (show 0 ≤ 9-k.t by linarith [k.right])
      (mul_pos k.pos I.pos).le]
  subst r
  unfold slope
  linarith only [mul_le_mul_of_nonneg_left e (k.gap i j).le]

lemma pair_mid_freq {I} {x y r} (hI : Thin k.h I)
    (hs : r = x+y) (hr : r ∈ Set.Icc I.a I.b)
    (hm : x ∈ Set.Icc (k.mid I).a (k.mid I).b) :
    (k.other I).a < y ∧ y < (k.other I).b := by
  obtain ⟨a,b⟩ := hm
  have lo := hr.1
  have hi := hr.2.trans hI
  dsimp [mid] at a b
  dsimp [other]
  constructor <;> linarith [mul_pos k.pos I.pos]

variable {R : Type} [CommRing R] [Spectra R] [Spectral R]
variable {I : Band} {l : Line} {i j : ℤ} {x y : R}

lemma pair_low
    (hx : Zone l x (k.plus i) (k.plus (i+1)))
    (hy : Zone l y (k.minus j) (k.minus (j+1)))
    {δ} (hd : 0 < δ) :
    listen I (up l (k.slope i j) δ (lo (k.mid I).a x * y)) = 0 := by
  refine listen_up_zero hd ?_
  intro z hz hr
  obtain ⟨u,w,a,b,s⟩ := live_mul hz
  obtain ⟨a,h⟩ := live_lo a
  obtain ⟨_,es,-,p⟩ := hx.real a rfl
  obtain ⟨_,et,-,q⟩ := hy.real b rfl
  rw [s.s_eq l rfl _ _ es et, EReal.coe_lt_coe_iff]
  exact ((add_le_add p q).trans (k.low_geom (live_nonneg a) (live_nonneg b)
    s.r_eq hr h)).trans_lt (lt_add_of_pos_right _ hd)

lemma pair_high (hI : Thin k.h I)
    (hx : Zone l x (k.plus i) (k.plus (i+1)))
    (hy : Zone l y (k.minus j) (k.minus (j+1))) :
    ∀ᶠ δ in 𝓝[>] 0,
      listen I (up l (k.slope i j) δ (upper (k.mid I).b x * y)) =
        listen I (upper (k.mid I).b x * y) := by
  filter_upwards [Ioo_mem_nhdsGT (mul_pos (k.gap i j)
    (mul_pos k.pos I.pos))] with δ hd
  refine listen_up_full hd.1 ?_
  intro z hz hr
  obtain ⟨u,w,a,b,s⟩ := live_mul hz
  obtain ⟨a,h⟩ := live_upper a
  obtain ⟨_,es,p,-⟩ := hx.real a rfl
  obtain ⟨_,et,q,-⟩ := hy.real b rfl
  rw [s.s_eq l rfl _ _ es et, EReal.coe_lt_coe_iff]
  exact (add_lt_add_right hd.2 _).trans_le
    ((k.high_geom hI s.r_eq hr h).trans (add_le_add p q))

lemma pair_middle (hI : Thin k.h I) (x y : R) :
    listen I (listen (k.mid I) x * y) =
      listen I (listen (k.mid I) x * listen (k.other I) y) := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub]
  refine listen_eq_zero compat_empty ?_
  intro z hz hr
  obtain ⟨u,w,a,b,s⟩ := live_mul hz
  obtain ⟨p,q⟩ := k.pair_mid_freq hI s.r_eq hr (live_listen a).2
  exact (live_rest b).2.elim p.not_ge q.not_ge

lemma pair_formula (hI : Thin k.h I)
    (hx : Zone l x (k.plus i) (k.plus (i+1)))
    (hy : Zone l y (k.minus j) (k.minus (j+1))) :
    ∀ᶠ δ in 𝓝[>] 0,
      listen I (up l (k.slope i j) δ (x*y)) =
      listen I (upper (k.mid I).b x * y) +
      listen I (up l (k.slope i j) δ (listen (k.mid I) x * listen (k.other I) y)) := by
  filter_upwards [k.pair_high hI hx hy, self_mem_nhdsWithin] with δ h hd
  have e : x = upper (k.mid I).b x + lo (k.mid I).a x + listen (k.mid I) x := by
    rw [upper_apply,listen_apply]
    abel
  nth_rw 1 [e]
  rw [add_mul,add_mul,map_add,map_add,map_add,map_add,h,k.pair_low hx hy hd,add_zero,
    listen_up,k.pair_middle hI,← listen_up]

omit [Spectra R] [Spectral R] in
private lemma evsum {ι α : Type*} {s : Finset ι} {r : Filter α} {f g : ι → α → R}
    (h : ∀ i ∈ s, ∀ᶠ a in r, f i a = g i a) :
    ∀ᶠ a in r, ∑ i ∈ s, f i a = ∑ i ∈ s, g i a :=
  ((eventually_all_finset s).mpr h).mono fun _ hh => Finset.sum_congr rfl hh

variable {F G : ℤ → R} {n : ℕ} {S T : ℝ}

/-- Listen to all upper parts of products. -/
def uppers (l : Line) (F G : ℤ → R) (I : Band) (n : ℕ) (δ : ℝ) :=
  ∑ i ∈ bins n, ∑ j ∈ bins n, listen I (up l (k.slope i j) δ (F i * G j))

lemma piece_formula (hI : Thin k.h I)
    (hf : Sliced l k.plus n S x F)
    (hg : Sliced l k.minus n T y G)
    (hx : Zone l x (k.plus (-n)) (k.plus n))
    (hy : Zone l y (k.minus (-n)) (k.minus n)) :
    ∀ᶠ δ in 𝓝[>] 0, k.uppers l F G I n δ =
      listen I (upper (k.mid I).b x * y) +
      listen I (k.core l (n,δ) (listen (k.mid I) x) (listen (k.other I) y)) := by
  have sum : listen I (upper (k.mid I).b x * y) =
      ∑ i ∈ bins n, ∑ j ∈ bins n, listen I (upper (k.mid I).b (F i) * G j) := by
    rw [← hf.sum, ← hg.sum, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum,map_sum]
  simp only [uppers,sum,core,map_sum,← Finset.sum_add_distrib]
  refine evsum fun i _ => evsum fun j _ => ?_
  filter_upwards [k.pair_formula hI (hf.cell k.plus_mono hx i)
    (hg.cell k.minus_mono hy j), hf.proj (k.mid I) i, hg.proj (k.other I) j]
    with δ e f g
  rw [e,f,g]

omit [Spectral R] in
lemma uppers_expand
    (hf : Sliced l k.plus n S x F)
    (hg : Sliced l k.minus n T y G)
    {m} (hm : n ≤ m) (I : Band) (δ) :
    k.uppers l F G I n δ = k.uppers l F G I m δ := by
  have sub : bins n ⊆ bins m := by
    intro i hi
    rw [mem_bins] at *
    omega
  unfold uppers
  rw [Finset.sum_subset sub]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_subset sub fun j _ hj => ?_
    simp [hg.zero hj]
  · intro i _ hi
    simp [hf.zero hi]

lemma listen_of_cuts
    {H : ℤ → ℤ → R} {U}
    (hh : ∀ i ∈ bins n, ∀ j ∈ bins n, CutPair l (k.slope i j) U
      (F i * G j) (H i j) (F i * G j - H i j))
    (I : Band) :
    ∀ᶠ δ in 𝓝[>] 0, listen I (∑ i ∈ bins n, ∑ j ∈ bins n, H i j) =
      k.uppers l F G I n δ := by
  simp only [map_sum,uppers]
  refine evsum fun i hi => evsum fun j hj => ?_
  filter_upwards [(hh i hi j hj).eventually_listen I] with δ e
  rw [listen_up,e.1]

/-- Pair contract on a fixed line. -/
def SameLine (l : Line) (x y z : R) :=
  ∀ I, Thin k.h I → ∀ᶠ c in cues, listen I z =
    listen I (upper (k.mid I).b x * y) +
    listen I (k.core l c (listen (k.mid I) x) (listen (k.other I) y))

lemma same_of_cuts (hn : 0 < n) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hf : Sliced l k.plus n S x F)
    (hg : Sliced l k.minus n T y G)
    (hx : Zone l x (k.plus (-n) + 1/S) (k.plus n - 1/S))
    (hy : Zone l y (k.minus (-n) + 1/T) (k.minus n - 1/T))
    {H : ℤ → ℤ → R} {U}
    (hh : ∀ i ∈ bins n, ∀ j ∈ bins n, CutPair l (k.slope i j) U
      (F i * G j) (H i j) (F i * G j - H i j)) :
    k.SameLine l x y (∑ i ∈ bins n, ∑ j ∈ bins n, H i j) := by
  intro I hI
  refine eventually_curry_iff.mpr ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  have mn : (n:ℤ) ≤ m := by exact_mod_cast hm
  have zx : Zone l x (k.plus (-m)) (k.plus m) :=
    hx.mono ((k.plus_mono (neg_le_neg mn)).trans
      (le_add_of_nonneg_right (one_div_nonneg.mpr hS)))
      ((sub_le_self _ (one_div_nonneg.mpr hS)).trans (k.plus_mono mn))
  have zy : Zone l y (k.minus (-m)) (k.minus m) :=
    hy.mono ((k.minus_mono (neg_le_neg mn)).trans
      (le_add_of_nonneg_right (one_div_nonneg.mpr hT)))
      ((sub_le_self _ (one_div_nonneg.mpr hT)).trans (k.minus_mono mn))
  filter_upwards [k.listen_of_cuts hh I, k.piece_formula hI
    (hf.expand hn k.plus_mono hx hm) (hg.expand hn k.minus_mono hy hm) zx zy]
    with δ e f
  rw [e,k.uppers_expand hf hg hm,f]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Knob
