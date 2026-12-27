module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoxSector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Relief
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Tile

/-!
# Threshold geometry for sector construction

Comparing on a grid; see `Comb.round`. Mesh exp(−N). We
zigzag: alternately lower and upper roundings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open BSD.Bound Time

variable {C : Context} {I : Type} {X : I → Ribbon} {u v : I → ℝ}

namespace Ribbon

/-- Bound relative times. -/
def FitsWithin (x : Ribbon) (L : ℝ) : Prop :=
  ∀ t ∈ x.times, ∀ a ∈ x.star.face, ∀ b ∈ x.star.face,
    |t a - t b| < L

lemma Geo.fitsWithin (h : Geo u X) :
    ∃ L, Lin u L ∧ (∀ i, 1 ≤ L i) ∧ ∀ i, (X i).FitsWithin (L i) := by
  obtain ⟨_,⟨c,hc,e⟩,r⟩ := h.edges.radius
  let R i := c * (1 + |u i|)
  have hr : Lin u R := ((Lin.const u 1).add (Lin.refl u).abs).const_mul _
  have hz i : 0 ≤ R i := by unfold R; positivity
  refine ⟨_, (hr.add hr).add (.const _ 1),
    fun i => le_add_of_nonneg_left (add_nonneg (hz i) (hz i)), ?_⟩
  intro i t p
  have bnd a (ha : a ∈ (X i).star.face) : |t a - t (X i).star.root| ≤ R i := by
    by_cases eq : a = (X i).star.root
    · simpa [eq] using hz i
    have hx := (X i).mem_leaves.mpr ⟨ha,eq⟩
    obtain ⟨g,k⟩ := (X i).mem_times.mp p a hx
    rw [← edge_of_mem _ hx] at k
    exact (r (i,a) g _ k).trans ((le_abs_self _).trans (e (i,a)))
  intro a ha b hb
  exact (dist_triangle_right (t a) (t b) (t (X i).star.root)).trans (add_le_add (bnd a ha) (bnd b hb))
    |>.trans_lt (lt_add_one _)

namespace Valid

variable {x : Ribbon} (hx : x.Valid C) {i : ℝ}

include hx in
lemma fitsWithin : ∃ L, 1 ≤ L ∧ x.FitsWithin L :=
  let ⟨_,_,e,h⟩ := (Geo.const (0 : Unit → ℝ) hx).fitsWithin
  ⟨_, e (), h ()⟩

end Valid
end Ribbon

namespace Rays

/-- Tilted condition. -/
def tilt (i j : ℝ) (s : Set ℝ) : Times := {t | t i - t j ∈ s}

lemma tilt_sector {x : Ribbon} {i j : ℝ} (hi : i ∈ x.star.face) (hj : j ∈ x.star.face)
    {s : Set ℝ} (h : s.OrdConnected) :
    IsSector x.star.face (tilt i j s) :=
  (RectSector.interval hi hj h).isSector

lemma stripe_approx_lt {x : Ribbon} (hx : x.Valid C)
    {i} (hi : i ∈ x.leaves) (a : ℝ) :
    ∃ p : Ticks, p.loss = 0 ∧ ∀ t ∈ x.times,
      (t i - t x.star.root ∈ p.stripe ↔ t i - t x.star.root < a) := by
  obtain ⟨L,h,e⟩ := hx.fitsWithin
  obtain ⟨p,eq,k⟩ := Ticks.threshold a L (by linarith)
  refine ⟨p, max_eq_right (neg_nonpos.mpr (Real.log_nonneg (by rw [eq]; linarith))),
    fun t m => ?_⟩
  have z := abs_lt.mp (e t m i (x.mem_leaves.mp hi).1 _ x.star.root_mem)
  exact k _ ⟨z.1.le,z.2⟩

/-- Either endpoint convention. -/
structure Gate (s : Set ℝ) (a : ℝ) : Prop where
  below {x} : x < a → x ∈ s
  le {x} : x ∈ s → x ≤ a

namespace Gate

lemma Iio (a) : Gate (Set.Iio a) a := ⟨id, fun p => (Set.mem_Iio.mp p).le⟩
lemma Iic (a) : Gate (Set.Iic a) a := ⟨le_of_lt, id⟩

variable {s : Set ℝ} {a : ℝ}

lemma cases (h : Gate s a) : s = Set.Iio a ∨ s = Set.Iic a := by
  by_cases m : a ∈ s
  · refine .inr (Set.Subset.antisymm (fun _ => h.le) (fun _ p => ?_))
    rcases (Set.mem_Iic.mp p).eq_or_lt with rfl|lt
    · exact m
    exact h.below lt
  · exact .inl (Set.Subset.antisymm
      (fun _ p => lt_of_le_of_ne (h.le p) (fun e => m (e ▸ p))) (fun _ => h.below))

lemma interval (h : Gate s a) : s.OrdConnected := by
  rcases h.cases with rfl|rfl <;> infer_instance

lemma fit (h : RectSector.Wall s) (L : ℝ) :
    ∃ u a, Gate u a ∧ ∀ ⦃x⦄, |x| < L → (x ∈ s ↔ x ∈ u) := by
  cases h with
  | univ => exact ⟨_, _, .Iio L, fun _ p => iff_of_true trivial (abs_lt.mp p).2⟩
  | Iio a => exact ⟨_, _, .Iio a, fun _ _ => Iff.rfl⟩
  | Iic a => exact ⟨_, _, .Iic a, fun _ _ => Iff.rfl⟩

end Gate

/-- Grid at precision N. -/
structure Comb where
  L : ℝ
  N : ℕ

namespace Comb

variable (g : Comb)

def mesh : ℝ := Real.exp (-(g.N:ℝ))
lemma pos : 0 < g.mesh := Real.exp_pos _

abbrev K := Fin (⌈2*g.L/g.mesh⌉₊)

def start (k : g.K) := -g.L + (k.val:ℝ) * g.mesh

def cell (k : g.K) := Set.Ico (g.start k) (g.start k + g.mesh)

lemma cover {x : ℝ} (h : |x| < g.L) : ∃ k, x ∈ g.cell k := by
  obtain ⟨lo,hi⟩ := abs_lt.mp h
  let n := ⌊(x + g.L) / g.mesh⌋₊
  have l : (n : ℝ) ≤ (x + g.L) / g.mesh := Nat.floor_le
    (div_nonneg (by linarith) g.pos.le)
  have r : (x + g.L) / g.mesh < n + 1 := Nat.lt_floor_add_one _
  have k : n < ⌈2*g.L/g.mesh⌉₊ :=
    Nat.lt_ceil.mpr (l.trans_lt ((div_lt_div_iff_of_pos_right g.pos).mpr (by linarith)))
  rw [le_div_iff₀ g.pos] at l
  rw [div_lt_iff₀ g.pos] at r
  refine ⟨⟨n,k⟩, ?_, ?_⟩ <;> dsimp [start] <;> linarith

lemma disjoint : Pairwise (Function.onFun Disjoint g.cell) := by
  have p {i j : g.K} (h : i < j) : Disjoint (g.cell i) (g.cell j) := by
    have e : g.start i + g.mesh ≤ g.start j := by
      have z : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
      unfold start
      linarith [mul_le_mul_of_nonneg_right z g.pos.le]
    exact Set.disjoint_left.mpr (fun _ a b => (a.2.trans_le (e.trans b.1)).false)
  intro i j ne
  exact ne.lt_or_gt.elim p (fun h => (p h).symm)

lemma count {I : Type} {u : I → ℝ} {d : I → Comb}
    (e : Moderate u (fun i => (d i).L))
    (l : ∀ i, 0 ≤ (d i).L) :
    Relief u (fun i => -((d i).N:ℝ)) (fun i => Fintype.card (d i).K) := by
  have h : Relief u (fun i => -((d i).N:ℝ)) (fun i => 1 / (d i).mesh) := by
    apply Relief.of_exp
    simp [mesh, Real.exp_neg]
  refine (h.mul (((Moderate.const _ 2).mul e).add (.const _ 1))
    (fun i => by have := l i; positivity)).of_le fun i => ?_
  have pos := (d i).pos
  rw [Fintype.card_fin]
  rw [mul_comm (1 / _), mul_one_div, add_div]
  refine (Nat.ceil_lt_add_one (by have := l i; positivity)).le.trans (add_le_add le_rfl ?_)
  rw [mesh, Real.exp_neg, one_div, inv_inv]
  exact Real.one_le_exp (Nat.cast_nonneg _)

def height (a : ℝ) (k : g.K) :=
  a + g.start k + if Even g.N then g.mesh else 0

variable (x : Ribbon) (i j a : ℝ)

def tooth (k : g.K) :=
  tilt j x.star.root (g.cell k) ∩
    tilt i x.star.root (Set.Iio (g.height a k))

def round : Times :=
  ⋃ k, g.tooth x i j a k

lemma disjoint_tooth : Pairwise (Function.onFun Disjoint (g.tooth x i j a)) :=
  fun _ _ ne => Set.disjoint_left.mpr (fun _ b c => Set.disjoint_left.mp (g.disjoint ne) b.1 c.1)

lemma mem (t) :
    t ∈ g.round x i j a ↔ ∃ k,
      t j - t x.star.root ∈ g.cell k ∧ t i - t x.star.root < g.height a k :=
  Set.mem_iUnion

variable {g x i j a} (hi : i ∈ x.star.face) (hj : j ∈ x.star.face)

include hi hj in
lemma tooth_sector (k : g.K) : IsSector x.star.face (g.tooth x i j a k) :=
  (IsSector.Ico hj x.star.root_mem ..).inter (.lt hi x.star.root_mem _)

include hi hj in
lemma sector : IsSector x.star.face (g.round x i j a) :=
  .iUnion (tooth_sector hi hj)

variable {s : Set ℝ} (h : Gate s a) (l : x.FitsWithin g.L) {t : ℝ → ℝ} (ht : t ∈ x.times)

include h hj l ht in
lemma upper (e : Even g.N) (p : t ∈ tilt i j s) :
    t ∈ g.round x i j a := by
  obtain ⟨k,kc⟩ := g.cover (l t ht _ hj _ x.star.root_mem)
  refine (g.mem ..).mpr ⟨k,kc,?_⟩
  rw [height,ite_eq_left e]
  linarith [kc.2, h.le p]

include h in
lemma lower (e : Odd g.N) :
    g.round x i j a ⊆ tilt i j s := by
  intro t ht
  obtain ⟨k,kc,z⟩ := (g.mem ..).mp ht
  rw [height,ite_eq_right (Nat.not_even_iff_odd.mpr e)] at z
  apply h.below
  linarith [kc.1]

include hj l ht in
lemma below (p : t i - t j ≤ a - g.mesh) :
    t ∈ g.round x i j a := by
  obtain ⟨k,kc⟩ := g.cover (l t ht _ hj _ x.star.root_mem)
  refine (g.mem ..).mpr ⟨k,kc,?_⟩
  rw [height]
  split <;> linarith [kc.2,g.pos]

lemma above (p : a + g.mesh ≤ t i - t j) :
    t ∉ g.round x i j a := by
  intro ht
  obtain ⟨k,kc,z⟩ := (g.mem ..).mp ht
  rw [height] at z
  split at z <;> linarith [kc.1,g.pos]

end Comb
end Rays
end BSD.P4

/-! ## Analysis for summing a comb, and for taking limits -/

namespace BSD.P4.Rays

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Topology

variable {I : Type} {u N : I → ℝ}

variable {K : I → Type} [∀ i, Fintype (K i)] {M : I → ℝ}

lemma relief_sum_loss {f : ∀ i, K i → ℝ}
    (cnt : Relief u (fun i => N i - M i) (fun i => Fintype.card (K i)))
    (h : Relief (fun x : Σ i, K i => u x.1) (fun x => M x.1) (fun x => f x.1 x.2)) :
    Relief u N (fun i => ∑ j, f i j) := by
  obtain ⟨P,b⟩ := h
  obtain ⟨Q,c⟩ := cnt
  refine ⟨P + Q, fun i => ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp (-M i + P |u i|)) (fun j _ => b ⟨i,j⟩)).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ]
  refine (mul_le_mul_of_nonneg_right (c i) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, Growth.add_apply]; linarith

lemma dist_sum_loss {A : I → Type*} [∀ i, SeminormedAddCommGroup (A i)]
    {f g : ∀ i, K i → A i}
    (cnt : Relief u (fun i => N i - M i) (fun i => Fintype.card (K i)))
    (h : Relief (fun x : Σ i, K i => u x.1) (fun x => M x.1)
      (fun x => dist (f x.1 x.2) (g x.1 x.2))) :
    Relief u N (fun i => dist (∑ j, f i j) (∑ j, g i j)) :=
  (relief_sum_loss (f := fun i j => dist (f i j) (g i j)) cnt h).of_le fun _ =>
    dist_sum_sum_le ..

lemma moderate_of_relief {z : I → ℝ} (hn : Poly u N)
    (h : Relief u N z) (p : ∀ i, 0 ≤ z i) :
    Moderate u z := by
  obtain ⟨P,b⟩ := h
  refine (hn.neg.add ((Poly.refl u).abs.growth P)).exp.of_le' fun i => ?_
  rw [abs_of_nonneg (p i)]
  exact b i

lemma relief_limit {A : I → Type*} [∀ i, MetricSpace (A i)] [∀ i, CompleteSpace (A i)]
    {f : ∀ i, ℕ → A i}
    (h : Relief (Relief.cost u) Relief.step
      (fun p => dist (f p.1 (p.2+1)) (f p.1 p.2))) :
    ∃ g : ∀ i, A i, (∀ i, Tendsto (f i) atTop (𝓝 (g i))) ∧
      Relief (Relief.cost u) Relief.step (fun p => dist (f p.1 p.2) (g p.1)) := by
  obtain ⟨q,e⟩ := Relief.tail (f := f) h
  have c (i) : CauchySeq (f i) := by
    let b n := Real.exp (-(n:ℕ) + q (Relief.cost u (i,n)))
    have r : Relief (fun n : ℕ => |u i| + ell n) (fun n => n) b :=
      ⟨q, fun n => by rw [abs_of_nonneg (by positivity)]⟩
    have t := r.tendsto_zero (fun _ => Real.exp_nonneg _)
      ((Poly.const _ |u i|).add (.refl _)) tendsto_natCast_atTop_atTop
    refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
    obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds he)).exists
    exact ⟨n, fun m nm => by rw [dist_comm]; exact (e i n m nm).trans_lt hn⟩
  choose g t using fun i => cauchySeq_tendsto_of_complete (c i)
  refine ⟨g,t,q,fun p => ?_⟩
  rw [abs_of_nonneg (by unfold Relief.cost; positivity)]
  refine le_of_tendsto (tendsto_const_nhds.dist (t p.1)) ?_
  exact (eventually_ge_atTop p.2).mono fun m nm => e _ _ _ nm

end BSD.P4.Rays

end OAI.NumberTheory.BirchSwinnertonDyer
