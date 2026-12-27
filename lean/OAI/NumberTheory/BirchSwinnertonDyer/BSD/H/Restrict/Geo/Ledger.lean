module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Junction

/-!
# Normalized costs at one station
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary Mesh

/-!
A station is a single positive-length parent slab at some axis,
with a bounded test. We record charge bookkeeping:

* normalized gains along piles (in units of parent length),
* rates (charge increment / actual chord length),
* a superadditivity lemma for disjoint piles,
* block-of-pads gain application.

Rates are automatically in [0,1] for ordered chords.
-/

variable [LinearOrder ι] [Fintype ι]
variable {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  [CompleteSpace X]

@[ext]
structure Station (V : Venue r I X) (i : WithBot ι) (f : Score X) where
  S : Slab I X
  start : S.Start V i
  len : 0 < S.len
  test : UnitCost f

namespace Station

variable {V : Venue r I X} {f : Score X} {i : WithBot ι}
variable (A : Station V i f)

def value := A.S.value f
def cost (x) := charge f x / A.S.len

/-- Intrinsic rate from a cut to the join with another. -/
def rate (f : Score X) (x y : X) :=
  (Chord.mk x (x ⊔ y)).value f

lemma cost_mono : Monotone A.cost :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (A.test.mono h) A.len.le

lemma value_cost : A.value = A.cost A.S.tip - A.cost A.S.base :=
  sub_div ..

lemma bounds : A.value ∈ Set.Icc 0 1 :=
  Chord.value_bounds A.start.le A.len A.test

lemma rate_bounds (h : UnitCost f) (x y) : rate f x y ∈ Set.Icc 0 1 := by
  have v := sub_nonneg.mpr (size_mono (le_sup_left (a:=x) (b:=y)))
  rcases v.eq_or_lt with e | lt
  · simp [rate,Chord.value,Chord.len,← e]
  exact Chord.value_bounds le_sup_left lt h

lemma rate_mul (x y) {m} (l : size (x ⊔ y) - size x = A.S.len * m) :
    rate f x y * m = A.cost (x ⊔ y) - A.cost x := by
  have len := A.len
  unfold rate Chord.value Chord.len cost
  dsimp
  rcases eq_or_ne m 0 with e | ne
  · subst m
    rw [mul_zero] at l
    have eq := eq_of_le_of_size_eq le_sup_left (sub_eq_zero.mp l).symm
    rw [← eq,mul_zero,sub_self]
  rw [l]
  field_simp

/-! ## Pile ledger -/

variable {M : Mesh r} (s : Stage r)

def cut := A.S.take V s (M:=M) (i:=i)
def book (P : M.Pile i) := A.cost (A.cut s P)

omit [CompleteSpace X] in
lemma cut_union (P Q : M.Pile i) :
    A.cut s (P ∪ Q) = A.cut s P ⊔ A.cut s Q :=
  A.S.take_union ..

omit [CompleteSpace X] in
lemma cut_mono : Monotone (A.cut s (M:=M)) :=
  fun _ _ ↦ A.S.take_mono V s

lemma book_mono : Monotone (A.book s (M:=M)) :=
  A.cost_mono.comp (A.cut_mono s)

lemma book_bound (P Q : M.Pile i) :
    A.book s Q - A.book s P ≤ A.value := by
  rw [A.value_cost]
  exact sub_le_sub (A.cost_mono (A.start.take_tip s Q)) (A.cost_mono (A.S.base_take ..))

variable {s} {P Q R : M.Pile i}

lemma size_sub (hp : P.OK s) (hq : Q.OK s) :
    size (A.cut s Q) - size (A.cut s P) = A.S.len * (Q.mass s - P.mass s) := by
  rw [cut, mul_sub,← A.start.take_size hp,← A.start.take_size hq]; ring

lemma book_sub (hp : P.OK s) (hq : Q.OK s) (h : P ⊆ Q) :
    A.book s Q - A.book s P ≤ Q.mass s - P.mass s := by
  rw [book,book,cost,cost,← sub_div,div_le_iff₀' A.len,← A.size_sub hp hq]
  exact A.test.delta (A.cut_mono s h)

lemma size_union (hp : P.OK s) (h : Pile.OK (P ∪ Q) s) (d : Disjoint P Q) :
    size (A.cut s (P ∪ Q)) - size (A.cut s P) = A.S.len * Q.mass s := by
  rw [A.size_sub hp h,Pile.mass_union s d]
  ring

lemma rate_book (hp : P.OK s) (h : Pile.OK (P ∪ Q) s) (d : Disjoint P Q) :
    rate f (A.cut s P) (A.cut s Q) * Q.mass s = A.book s (P ∪ Q) - A.book s P := by
  rw [book,A.cut_union]
  exact A.rate_mul _ _ (by rw [← A.cut_union]; exact A.size_union hp h d)

lemma rate_later (hp : P.OK s) (hq : Q.OK s) (le : P ⊆ Q)
    (hr : R.Down) (h : Pile.OK (Q ∪ R) s) (d : Disjoint Q R) :
    rate f (A.cut s P) (A.cut s R) * R.mass s ≤ A.book s (Q ∪ R) - A.book s Q := by
  have k := h.sub (union_subset_union le Subset.rfl) (hp.down.union hr)
  have dp := d.mono_left le
  rw [A.rate_book hp k dp]
  unfold book cost
  rw [← sub_div,← sub_div]
  refine div_le_div_of_nonneg_right (A.test.square
    (A.cut_mono s subset_union_left) (A.cut_mono s le) ?_ ?_) A.len.le
  · rw [← A.cut_union,union_right_comm P,union_eq_right.mpr le]
  · rw [A.size_union hq h d,A.size_union hp k dp]

/-- Rates for disjoint piles after a common prefix, integrated
against their masses, are bounded by gain for all the piles. -/
lemma sum_rate (hp : P.OK s) {α : Type} (F : Finset α) (D : α → M.Pile i)
    (hr : ∀ a, (D a).Down) (h : Pile.OK (P ∪ F.biUnion D) s)
    (d : Pairwise (Function.onFun Disjoint D)) (dp : ∀ a, Disjoint P (D a)) :
    ∑ a ∈ F, rate f (A.cut s P) (A.cut s (D a)) * (D a).mass s ≤
      A.book s (P ∪ F.biUnion D) - A.book s P := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ne ih =>
    rw [sum_insert ne]
    rw [biUnion_insert,union_comm (D a),← union_assoc] at h ⊢
    have k := h.sub subset_union_left (hp.down.union (Pile.down_biUnion (fun b _ ↦ hr b)))
    refine (add_le_add (A.rate_later hp k subset_union_left (hr a) h ?_) (ih k)).trans (by simp)
    rw [disjoint_union_left,disjoint_biUnion_left]
    exact ⟨dp _,fun _ m ↦ d (ne_of_mem_of_not_mem m ne)⟩

/-! ## Block bound -/

variable (L : M.Roster s i) (F : Finset r.Bin) (j : r.Bin)

/-- Rate to append sites at some label, after padding. -/
def quote (l) (U : Finset (M.Site i)) :=
  rate f (A.cut s (L.pads F)) (A.cut s (tag l U))

lemma quote_bounds (l U) : A.quote L F l U ∈ Set.Icc 0 1 :=
  rate_bounds A.test ..

lemma pay {U} (h : Early U) :
    A.quote L F L.win U * (M.area s i * U.card) =
      A.book s (L.plus F U) - A.book s (L.pads F) := by
  rw [quote,← Pile.mass_tag s U L.win]
  exact A.rate_book (L.pads_ok F) (L.plus_ok F h) (L.disjoint_win F U)

lemma block_rate (ne : j ∉ F) :
    ∑ a, A.quote L F (L.pad ⟨j,a⟩) (L.probe ⟨j,a⟩) * (L.pick j).p i a ≤
      A.book s (L.pads (insert j F)) - A.book s (L.pads F) := by
  let D (a) := tag (L.pad ⟨j,a⟩) (L.probe ⟨j,a⟩)
  have m (a) : (D a).mass s = (L.pick j).p i a := by
    rw [Pile.mass_tag]
    exact M.area_probe s (L.fitsTime j) a
  have e : L.pads (insert j F) = L.pads F ∪ univ.biUnion D := by
    rw [Roster.pads,biUnion_insert,union_comm]; rfl
  rw [e]
  apply le_trans _ (A.sum_rate (L.pads_ok F) univ D
    (fun _ ↦ Pile.down_tag _ (M.early_probe ..)) (by rw [← e]; exact L.pads_ok _) ?_ ?_)
  · simp only [m]; exact le_rfl
  · intro _ _ n; exact tag_ne (L.pad_injective.ne (by intro eq; cases eq; exact n rfl))
  · intro a
    have sub : D a ⊆ L.block j := subset_biUnion_of_mem D (mem_univ a)
    rw [Roster.pads,disjoint_biUnion_left]
    exact fun _ m ↦ (L.blocks_disjoint (ne_of_mem_of_not_mem m ne)).mono_right sub

end Station
end BSD.H.Restrict.Geo

/-!
# Cost of central visits through a cutoff
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary Mesh

/-!
From a station at one axis we may make child visits according to
the standard keys. The central ones in an age prefix are bounded
by two endpoints: padding, and padding plus initial plus fresh.
By summing disjoint charges and allowing for the initial portion,
we obtain a bound via a single rate (fresh after padding).
-/

namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M : Mesh r) (i : WithBot ι) (b : r.Bin) (y : ℝ)

/-- Central sites through a cutoff. -/
def visits : Finset (M.Site i) := M.fresh i b y \ M.initial i

lemma mem_visits {z} : z ∈ M.visits i b y ↔ z ∈ M.central i b ∧ M.upper z.2 ≤ y := by
  simp only [visits,mem_sdiff,fresh,mem_product,M.mem_young,M.mem_central]
  tauto

lemma area_sum (s : Stage r) (T : Finset (M.Site i)) (v : M.Site i → ℝ) :
    areaAll s i * (𝔼 z, ind (z ∈ T) * v z) = M.area s i * ∑ z ∈ T, v z := by
  rw [← M.area_mul,mul_assoc,expect_eq_sum_div_card,card_univ,
    mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
  simp [ind]

lemma visits_plus (s : Stage r) :
    M.area s i * (M.initial i ∪ M.fresh i b y).card =
      M.area s i * (M.visits i b y).card + areaAll s i * r.ε := by
  have eq : M.visits i b y ∪ M.initial i = M.initial i ∪ M.fresh i b y := by
    ext; simp [visits]; tauto
  rw [← eq,visits,card_union_of_disjoint (sdiff_disjoint),Nat.cast_add,mul_add,M.area_initial]

end Mesh

namespace Station

variable [LinearOrder ι] [Fintype ι]
variable {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  [CompleteSpace X] {V : Venue r I X} {f : Score X} {i : WithBot ι}
  (A : Station V i f) {M : Mesh r} {s : Stage r}
  (L : M.Roster s i) (F : Finset r.Bin) (b : r.Bin)

def visit (z) := (A.S.step V s z (some (L.key F b z))).toChord

lemma visit_len (z) : (A.visit L F b z).len = A.S.len * M.area s i :=
  A.start.step_len (c:=some (L.key F b z)) (L.key_ok ..)

lemma visit_pos (z) : 0 < (A.visit L F b z).len := by
  rw [A.visit_len]; exact mul_pos A.len (M.area_pos ..)

lemma visit_le (z) : (A.visit L F b z).base ≤ (A.visit L F b z).tip :=
  (A.start.good (c:=some (L.key F b z)) (L.key_ok ..)).le

def change (z) := (A.visit L F b z).value f - A.value

lemma change_abs (z) : |A.change L F b z| ≤ 1 := by
  have x := Chord.value_bounds (A.visit_le L F b z) (A.visit_pos ..) A.test
  rw [change,abs_le]
  exact ⟨by linarith [x.1,A.bounds.2],by linarith [x.2,A.bounds.1]⟩

lemma visits_le (y) :
    M.area s i * (∑ z ∈ M.visits i b y, (A.visit L F b z).value f) ≤
      A.book s (L.plus F (M.initial i ∪ M.fresh i b y)) - A.book s (L.pads F) := by
  rw [book,book,cost,cost,← sub_div,le_div_iff₀ A.len]
  refine le_trans ?_ (A.test.sum_le (M.visits i b y) (A.visit L F b)
    (A.cut_mono s (L.pads_sub ..)) ?_ (fun _ _ ↦ A.visit_pos ..) ?_)
  · simp_rw [A.visit_len]
    rw [← sum_mul]; exact le_of_eq (by ring)
  · intro z m
    obtain ⟨hz,hy⟩ := (M.mem_visits i b y).mp m
    exact ⟨A.cut_mono s (L.key_start ..),A.visit_le ..,A.cut_mono s (L.key_finish F _ hz hy)⟩
  · intro _ _ _ _ ne
    exact A.start.apart (L.key_ok ..) (L.key_apart F b ne)

def fresh (y) := A.quote L F L.win (M.fresh i b y)

lemma visits_mean {y} (hy : M.Point y) :
    𝔼 z, ind (z ∈ M.visits i b y) * A.change L F b z ≤
      portion r i y * (A.fresh L F b y - A.value) + r.ε := by
  rw [← mul_le_mul_iff_right₀ (M.areaAll_pos s i),M.area_sum]
  simp only [change,sum_sub_distrib,sum_const,nsmul_eq_mul]
  have ad := A.book_sub (L.plus_ok F (M.early_fresh i b y))
    (L.plus_ok F ((M.early_initial i).union (M.early_fresh i b y)))
    (L.plus_mono Subset.rfl subset_union_right)
  rw [L.plus_mass,L.plus_mass,M.visits_plus,M.area_fresh s hy] at ad
  have p := A.pay L F (M.early_fresh i b y)
  rw [M.area_fresh s hy,← fresh] at p
  have miss : M.area s i * (M.visits i b y).card ≤ areaAll s i * portion r i y := by
    rw [← M.area_fresh s hy i b]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset)) (M.area_pos ..).le
  linear_combination A.visits_le L F b y + ad - p +
    mul_le_mul_of_nonneg_left miss (sub_nonneg.mpr A.bounds.2)

end Station
end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
