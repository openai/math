module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Discrete fences
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Set Filter Topology

/-- Cut points partitioning ℝ. -/
structure Fence where
  posts : Set ℝ
  left : ∀ x, ∃ a ∈ posts, a < x
  right : ∀ x, ∃ a ∈ posts, x < a
  finite : ∀ a b, (posts ∩ Icc a b).Finite

namespace Fence

variable {G H : Fence} {a b c d x y z : ℝ}

/-- Closed star of x: union of the one or two closed intervals containing x. -/
def star (G : Fence) (x : ℝ) : Set ℝ :=
  {y | ∀ a ∈ G.posts, (a < x → a ≤ y) ∧ (x < a → y ≤ a)}

lemma prev (G : Fence) (x) : ∃ a ∈ G.posts, a < x ∧ ∀ t ∈ G.posts, t < x → t ≤ a := by
  obtain ⟨z,hz,hzx⟩ := G.left x
  obtain ⟨a,⟨ha,_,hax⟩,h⟩ :=
    ((G.finite z x).subset (inter_subset_inter_right G.posts Ico_subset_Icc_self)
      ).isCompact.exists_isGreatest ⟨_,hz,le_rfl,hzx⟩
  refine ⟨_,ha,hax, fun t ht hx => ?_⟩
  rcases le_total z t with le|le
  · exact h ⟨ht,le,hx⟩
  · exact le.trans (h ⟨hz,le_rfl,hzx⟩)

lemma next (G : Fence) (x) : ∃ a ∈ G.posts, x < a ∧ ∀ t ∈ G.posts, x < t → a ≤ t := by
  obtain ⟨z,hz,hzx⟩ := G.right x
  obtain ⟨a,⟨ha,hax,_⟩,h⟩ :=
    ((G.finite x z).subset (inter_subset_inter_right G.posts Ioc_subset_Icc_self)
      ).isCompact.exists_isLeast ⟨_,hz,hzx,le_rfl⟩
  refine ⟨_,ha,hax, fun t ht hx => ?_⟩
  rcases le_total t z with le|le
  · exact h ⟨ht,hx,le⟩
  · exact (h ⟨hz,hzx,le_rfl⟩).trans le

lemma mem_star (G : Fence) (x) : x ∈ G.star x :=
  fun _ _ => ⟨le_of_lt, le_of_lt⟩

lemma compact_star (G : Fence) (x) : IsCompact (G.star x) := by
  obtain ⟨a,ha,ha',ha''⟩ := G.prev x
  obtain ⟨b,hb,hb',hb''⟩ := G.next x
  have eq : G.star x = Icc a b := by
    ext z
    exact ⟨fun h => ⟨(h a ha).1 ha', (h b hb).2 hb'⟩,
      fun h _ ht => ⟨fun hx => (ha'' _ ht hx).trans h.1, fun hx => h.2.trans (hb'' _ ht hx)⟩⟩
  rw [eq]; exact isCompact_Icc

lemma eventually_star (G : Fence) (x) : ∀ᶠ y in 𝓝 x, G.star y ⊆ G.star x := by
  obtain ⟨a,ha,ha',ha''⟩ := G.prev x
  obtain ⟨b,hb,hb',hb''⟩ := G.next x
  filter_upwards [Ioo_mem_nhds ha' hb'] with y hy z hz t ht using
    ⟨fun hx => (ha'' _ ht hx).trans ((hz a ha).1 hy.1),
     fun hx => ((hz b hb).2 hy.2).trans (hb'' _ ht hx)⟩

lemma star_anti (sub : G.posts ⊆ H.posts) (x) : H.star x ⊆ G.star x :=
  fun _ h _ ht => h _ (sub ht)

lemma braid (hab : a ≤ b) (hx : x ∈ G.star a) (hy : y ∈ G.star b)
    (hyx : y ≤ x) : y ∈ G.star a ∧ x ∈ G.star b :=
  ⟨fun _ ht => ⟨fun h => (hy _ ht).1 (h.trans_le hab), fun h => hyx.trans ((hx _ ht).2 h)⟩,
   fun _ ht => ⟨fun h => ((hy _ ht).1 h).trans hyx, fun h => (hx _ ht).2 (hab.trans_lt h)⟩⟩

structure Gap (G : Fence) (a b : ℝ) : Prop where
  left : a ∈ G.posts
  right : b ∈ G.posts
  lt : a < b
  free : ∀ t ∈ G.posts, t ≤ a ∨ b ≤ t

lemma gap (hx : x ∉ G.posts) : ∃ a b, G.Gap a b ∧ x ∈ Ioo a b := by
  obtain ⟨a,ha,ha',ha''⟩ := G.prev x
  obtain ⟨b,hb,hb',hb''⟩ := G.next x
  refine ⟨a,b,⟨ha,hb,ha'.trans hb',fun t ht => ?_⟩,ha',hb'⟩
  exact (lt_or_gt_of_ne (ne_of_mem_of_not_mem ht hx)).imp (ha'' t ht) (hb'' t ht)

lemma Gap.notMem (h : G.Gap a b) (hx : x ∈ Ioo a b) : x ∉ G.posts :=
  fun he => (h.free x he).elim hx.1.not_ge hx.2.not_ge

lemma Gap.star (h : G.Gap a b) (hx : x ∈ Ioo a b) : G.star x = Icc a b := by
  ext y
  refine ⟨fun hy => ⟨(hy a h.left).1 hx.1, (hy b h.right).2 hx.2⟩, fun hy t ht => ?_⟩
  exact ⟨fun lt => ((h.free t ht).resolve_right (lt.trans hx.2).not_ge).trans hy.1,
    fun lt => hy.2.trans ((h.free t ht).resolve_left (hx.1.trans lt).not_ge)⟩

lemma Gap.eq (h : G.Gap a b) (k : G.Gap c d) (hx : x ∈ Ioo a b) (hx' : x ∈ Ioo c d) :
    a = c ∧ b = d := by
  have e := (h.star hx).symm.trans (k.star hx')
  obtain ⟨h₁,h₂⟩ := (Icc_subset_Icc_iff h.lt.le).mp e.le
  obtain ⟨h₃,h₄⟩ := (Icc_subset_Icc_iff k.lt.le).mp e.ge
  exact ⟨h₃.antisymm h₁, h₂.antisymm h₄⟩

lemma Gap.free_right (h : G.Gap a b) (k : G.Gap c b) : a = c :=
  le_antisymm ((k.free a h.left).resolve_right h.lt.not_ge)
    ((h.free c k.left).resolve_right k.lt.not_ge)

/-- In one open interval. -/
def Co (G : Fence) (x y : ℝ) : Prop := ∀ a ∈ G.posts, x < a ∧ y < a ∨ a < x ∧ a < y

lemma Gap.co (h : G.Gap a b) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : G.Co x y :=
  fun _ ht => (h.free _ ht).symm.imp (fun le => ⟨hx.2.trans_le le, hy.2.trans_le le⟩)
    (fun le => ⟨le.trans_lt hx.1, le.trans_lt hy.1⟩)

lemma Co.symm (h : G.Co x y) : G.Co y x :=
  fun _ ht => (h _ ht).imp And.symm And.symm

lemma Co.star (h : G.Co x y) : G.star x = G.star y := by
  ext z
  unfold Fence.star
  simp only [_root_.Set.mem_ofPred]
  refine forall₂_congr fun t ht => ?_
  rcases h t ht with h'|h' <;> simp [h'.1,h'.2,h'.1.not_gt,h'.2.not_gt]


/-- Deck translates preserve the grid. -/
def Repeats (G : Fence) (L : ℝ) : Prop :=
  ∀ (k : ℤ) (x : ℝ), x + k*L ∈ G.posts ↔ x ∈ G.posts

lemma Repeats.gap {L} (r : G.Repeats L) (h : G.Gap a b) (k : ℤ) :
    G.Gap (a+k*L) (b+k*L) :=
  ⟨(r _ _).mpr h.left,(r _ _).mpr h.right, by gcongr; exact h.lt, fun t ht =>
    (h.free (t-k*L) ((r k _).mp (by rwa [sub_add_cancel]))).imp
      (sub_le_iff_le_add.mp) (le_sub_iff_add_le.mp)⟩

def Fine (G : Fence) (δ : ℝ) : Prop :=
  ∀ x, ∀ y ∈ G.star x, |x - y| ≤ δ

lemma Fine.mono (h : G.Fine a) (sub : G.posts ⊆ H.posts) : H.Fine a :=
  fun x y hy => h x y (star_anti sub x hy)

lemma Fine.relax (h : G.Fine a) (hab : a ≤ b) : G.Fine b :=
  fun x y hy => (h x y hy).trans hab

lemma Fine.gap (h : G.Fine d) (g : G.Gap a b) : b - a ≤ d := by
  refine (le_abs_self _).trans (h b a fun t ht => ?_)
  exact ⟨fun lt => (g.free t ht).resolve_right lt.not_ge, fun lt => (g.lt.trans lt).le⟩

def union (G H : Fence) : Fence where
  posts := G.posts ∪ H.posts
  left x := by obtain ⟨_,ha,hax⟩ := G.left x; exact ⟨_,.inl ha,hax⟩
  right x := by obtain ⟨_,ha,hax⟩ := G.right x; exact ⟨_,.inl ha,hax⟩
  finite a b := by
    rw [union_inter_distrib_right]
    exact (G.finite a b).union (H.finite a b)

lemma union_left (G H : Fence) : G.posts ⊆ (G.union H).posts := subset_union_left

lemma union_right (G H : Fence) : H.posts ⊆ (G.union H).posts := subset_union_right

lemma Repeats.union {L} (h : G.Repeats L) (k : H.Repeats L) : (G.union H).Repeats L :=
  fun _ _ => or_congr (h _ _) (k _ _)

section

private lemma stride (hd : 0 < d) (x : ℝ) :
    ∃ k : ℤ, x < k*d ∧ k*d ≤ x+d := by
  refine ⟨⌊x/d⌋ + 1, ?_⟩
  rw [Int.cast_add, Int.cast_one]
  exact ⟨(div_lt_iff₀ hd).mp (Int.lt_floor_add_one _), by
    rw [add_mul,one_mul]; exact add_le_add_left ((le_div_iff₀ hd).mp (Int.floor_le _)) _⟩

private lemma stride' (hd : 0 < d) (x : ℝ) :
    ∃ k : ℤ, k*d < x ∧ x ≤ k*d+d := by
  obtain ⟨k,h₁,h₂⟩ := stride hd (-x)
  exact ⟨-k,by rw [Int.cast_neg,neg_mul]; constructor <;> linarith⟩

/-- Equally spaced lattice, offset a. -/
def lattice (hd : 0 < d) (a : ℝ) : Fence where
  posts := range (fun k : ℤ => k*d + a)
  left x := by
    obtain ⟨k,h,_⟩ := stride' hd (x-a)
    exact ⟨_,mem_range_self k,lt_sub_iff_add_lt.mp h⟩
  right x := by
    obtain ⟨k,h,_⟩ := stride hd (x-a)
    exact ⟨_,mem_range_self k,sub_lt_iff_lt_add.mp h⟩
  finite x y := by
    obtain ⟨j,h,_⟩ := stride' hd (x-a)
    obtain ⟨k,i,_⟩ := stride hd (y-a)
    apply ((finite_Icc j k).image (fun k : ℤ => k*d+a)).subset
    rintro _ ⟨⟨l,rfl⟩,hxl,hly⟩
    refine ⟨l, ⟨?_,?_⟩, rfl⟩
    · exact_mod_cast (mul_le_mul_iff_of_pos_right hd).mp (h.le.trans (sub_le_iff_le_add.mpr hxl))
    · exact_mod_cast (mul_le_mul_iff_of_pos_right hd).mp ((le_sub_iff_add_le.mpr hly).trans i.le)

lemma mem_lattice (hd : 0 < d) (a : ℝ) : a ∈ (lattice hd a).posts :=
  ⟨0, by simp⟩

lemma repeats_lattice (hd : 0 < d) (a : ℝ) : (lattice hd a).Repeats d := by
  intro k x
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j-k, by beta_reduce; rw [Int.cast_sub, sub_mul]; linarith⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j+k, by beta_reduce; rw [Int.cast_add, add_mul]; ring⟩

lemma exists_posts (hd : 0 < d) {S : Set ℝ} (h : S.Finite) :
    ∃ G : Fence, S ⊆ G.posts ∧ G.Repeats d := by
  induction S, h using Finite.induction_on with
  | empty => exact ⟨_,empty_subset _,repeats_lattice hd 0⟩
  | @insert a S _ _ ih =>
    obtain ⟨G,h,r⟩ := ih
    exact ⟨G.union (lattice hd a), insert_subset (Or.inr (mem_lattice hd a)) (h.trans (union_left ..)),
      r.union (repeats_lattice hd a)⟩

end

/-- Binary meshes respecting a period d. -/
def dyadic (hd : 0 < d) (n : ℕ) : Fence := lattice (d := d/2^n) (by positivity) 0

lemma fine_dyadic (hd : 0 < d) (n : ℕ) : (dyadic hd n).Fine (d/2^n) := by
  intro x y hy
  have pos : 0 < d/2^n := by positivity
  obtain ⟨j,hj,hj'⟩ := stride pos x
  obtain ⟨k,hk,hk'⟩ := stride' pos x
  rw [abs_le]
  constructor
  · linarith [(hy _ ⟨j,add_zero _⟩).2 hj]
  · linarith [(hy _ ⟨k,add_zero _⟩).1 hk]

lemma repeats_dyadic (hd : 0 < d) (n : ℕ) : (dyadic hd n).Repeats d := by
  intro k x
  have e : (k : ℝ) * d = ((k * 2^n : ℤ):ℝ)*(d/2^n) := by
    push_cast; field_simp
  rw [e]
  exact repeats_lattice ..

lemma mono_dyadic (hd : 0 < d) : Monotone fun n => (dyadic hd n).posts := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨k,rfl⟩
  refine ⟨k*2, ?_⟩
  dsimp
  push_cast
  rw [pow_succ]; field_simp

lemma eventually_fine (hd : 0 < d) (ha : 0 < a) :
    ∀ᶠ n in atTop, (dyadic hd n).Fine a := by
  filter_upwards [(tendsto_const_nhds (x := d) |>.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually
    (ge_mem_nhds ha)] with n hn using (fine_dyadic hd n).relax hn

/-! ## Minimum-height transform -/

/-- Step approximation from below to a lower semicontinuous function. -/
def val (G : Fence) (f : ℝ → ℝ) (x : ℝ) : ℝ := sInf (f '' G.star x)

variable {f : ℝ → ℝ}

lemma Co.val (h : G.Co x y) (f : ℝ → ℝ) : G.val f x = G.val f y := by
  unfold Fence.val
  rw [h.star]

lemma least (G : Fence) (hf : LowerSemicontinuous f) (x) :
    IsLeast (f '' G.star x) (G.val f x) := by
  obtain ⟨t,ht,hmin⟩ := (hf.lowerSemicontinuousOn _).exists_isMinOn
    ⟨_,G.mem_star x⟩ (G.compact_star x)
  have h : IsLeast (f '' G.star x) (f t) := by
    refine ⟨⟨_,ht,rfl⟩, ?_⟩
    rintro _ ⟨_,h,rfl⟩
    exact hmin h
  rwa [val,h.csInf_eq]

lemma val_le (hf : LowerSemicontinuous f) (hy : y ∈ G.star x) :
    G.val f x ≤ f y :=
  (G.least hf x).2 ⟨_,hy,rfl⟩

lemma vals (hf : LowerSemicontinuous f) (h : H.star y ⊆ G.star x) :
    G.val f x ≤ H.val f y := (G.least hf x).2 (image_mono h (H.least hf y).1)

lemma lsc (G : Fence) (hf : LowerSemicontinuous f) : LowerSemicontinuous (G.val f) :=
  fun x _ hx => (G.eventually_star x).mono fun _ sub => hx.trans_le (vals hf sub)

/-- One can choose the minimizing points monotonically from left to right. -/
lemma selector (G : Fence) (hf : LowerSemicontinuous f) :
    ∃ s, Monotone s ∧ G.val f = f ∘ s := by
  have ex (x) : ∃ t, IsLeast (G.star x ∩ f ⁻¹' Iic (G.val f x)) t := by
    obtain ⟨t,ht,he⟩ := (G.least hf x).1
    exact ((G.compact_star x).inter_right (hf.isClosed_preimage _)).exists_isLeast ⟨_,ht,he.le⟩
  choose s hs using ex
  have mem x := (hs x).1.1
  have eq x : G.val f x = f (s x) := le_antisymm (val_le hf (mem x)) (hs x).1.2
  refine ⟨s, fun x y h => ?_, funext eq⟩
  rcases le_total (s x) (s y) with le|le
  · exact le
  obtain ⟨hy,hx⟩ := braid h (mem x) (mem y) le
  exact (hs x).2 ⟨hy,(eq y).ge.trans ((val_le hf hx).trans (eq x).ge)⟩

lemma tendsto_dyadic (hd : 0 < d) (hf : LowerSemicontinuous f) (x) :
    Tendsto (fun n => (dyadic hd n).val f x) atTop (𝓝 (f x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun n =>
    (val_le hf (mem_star _ _)).trans_lt hb⟩
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (hf x a ha)
  filter_upwards [eventually_fine hd (half_pos hε)] with n hn
  obtain ⟨y,hy,e⟩ := ((dyadic hd n).least hf x).1
  rw [← e]
  exact h (by rw [Metric.mem_ball,dist_comm,Real.dist_eq]; exact (hn _ _ hy).trans_lt (half_lt_self hε))

end Fence

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
