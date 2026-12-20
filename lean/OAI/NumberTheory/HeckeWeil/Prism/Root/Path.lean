module

public import OAI.NumberTheory.HeckeWeil.Prism.Root.Insertion

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Insertion

open T Bell MvPolynomial MeasureTheory

local notation "PairS" => Pair Site

variable {K : Type} [Field K] {T : Tariff K} [Quiet T]
variable (P : Price Site T)
variable {D : Type} [CommRing D] [Algebra K D]
variable {Y I J : Type} [Fintype J]

/-! ## Geometry of a common tap -/

private lemma differences [Finite Y] (r : Y → PairS) :
    ∃ l : List PairS, (∀ d ∈ l, d.b < 0) ∧
      ∀ y z, (r y).b < (r z).b → r y - r z ∈ l := by
  classical
  let := Fintype.ofFinite Y
  let f (i : Y × Y) := r i.1 - r i.2
  refine ⟨((Finset.univ.image f).filter (·.b < 0)).toList, ?_, ?_⟩
  · simp only [Finset.mem_toList, Finset.mem_filter]
    exact fun _ h => h.2
  · intro y z h
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_image, Pair.sub_b]
    exact ⟨⟨(y, z), Finset.mem_univ _, rfl⟩, sub_neg.mpr h⟩

private lemma mem_box {d : PairS} {l : List PairS} (h : d ∈ l) : d ∈ box l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with e | h
    · simpa [e] using box_cons_right (zero_box l) a
    · exact box_cons_left (ih h) _

private lemma below_of_le (r : Y → PairS) (hinj : Function.Injective (fun y => (r y).b))
    {x y} (h : (r x).b ≤ (r y).b) : Below (r x) (r y) :=
  h.eq_or_lt.imp (fun e => congrArg r (hinj e)) id

-- At any given momentum, apply the greedy shift to the summand
-- minimizing placement value (breaking ties by lowest intercept).
-- This placement is also available for every other summand in the
-- path: toggle just one shift.
private lemma common_at (r : Y → PairS) (hinj : Function.Injective (fun y => (r y).b))
    {l : List PairS} (hd : ∀ y z, (r y).b < (r z).b → r y - r z ∈ l)
    {s : Finset Y} (hs : s.Nonempty) (p : Site) :
    ∃ y ∈ s, ∃ x ∈ box l, x p = hinges l p ∧
      ∀ z ∈ s, r y + x - r z ∈ box l := by
  obtain ⟨y, hy, hmin⟩ := s.exists_min_image (fun y => toLex (r y p, (r y).b)) hs
  obtain ⟨x, hx, he, ht⟩ := box_greedy l p
  refine ⟨y, hy, x, hx, he, fun z hz => ?_⟩
  obtain ⟨hv, htie⟩ := Prod.Lex.toLex_le_toLex'.mp (hmin z hz)
  rw [add_comm, add_sub_assoc]
  rcases lt_trichotomy (r y).b (r z).b with h | h | h
  · have h' := ht _ (hd y z h)
    rw [Pair.sub_apply, ite_eq_left (sub_nonpos.mpr hv)] at h'
    exact h'
  · obtain rfl := hinj h
    simpa
  · have h' := ht _ (hd z y h)
    have hpos : 0 < r z p - r y p :=
      sub_pos.mpr (hv.lt_of_ne (fun e => h.not_ge (htie e)))
    rw [Pair.sub_apply, ite_eq_right hpos.not_ge, neg_sub] at h'
    exact h'

-- Collect all common placements for all paths into a finite
-- envelope. Here d is the pivot map, i₀ the reference path.
private lemma common_taps [Finite Y] (r : Y → PairS)
    (hinj : Function.Injective (fun y => (r y).b))
    {s : I → Finset Y} {g : PL Site}
    (hg : ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p)
    (d : I → Y) (hmem : ∀ i, d i ∈ s i)
    (hmin : ∀ i, ∀ y ∈ s i, (r (d i)).b ≤ (r y).b)
    (i₀ : I) (hmax : ∀ i, (r (d i)).b ≤ (r (d i₀)).b) :
    ∃ (l : List PairS) (_ : ∀ a ∈ l, a.b < 0)
      (H : Type) (_ : Fintype H) (_ : Nonempty H) (v : H → PairS),
      TopTap v (r (d i₀)) ∧ g + hinges l ≤ env v ∧
      ∀ k, ∃ i, ∀ y ∈ s i, v k - r y ∈ box l := by
  obtain ⟨l, hl, hd⟩ := differences r
  let H := {yx : Y × box l // ∃ i, ∀ y ∈ s i, r yx.1 + yx.2 - r y ∈ box l}
  let v (k : H) := r k.val.1 + k.val.2
  have hv (k) : ∃ i, ∀ y ∈ s i, v k - r y ∈ box l := k.prop
  have hc (y) (hy : y ∈ s i₀) : r (d i₀) + 0 - r y ∈ box l := by
    rw [add_zero]
    rcases below_of_le r hinj (hmin i₀ y hy) with e | h
    · rw [e, sub_self]
      exact zero_box l
    · exact mem_box (hd _ _ h)
  let k₀ : H := ⟨(d i₀, ⟨0, zero_box l⟩), i₀, hc⟩
  have : Nonempty H := ⟨k₀⟩
  let := Fintype.ofFinite H
  refine ⟨l, hl, H, inferInstance, inferInstance, v, ⟨⟨k₀, add_zero _⟩, ?_⟩, ?_, hv⟩
  · intro k
    obtain ⟨i, hi⟩ := hv k
    simpa using (box_below hl (hi _ (hmem i))).add (below_of_le r hinj (hmax i))
  · intro p
    obtain ⟨i, hi⟩ := hg p
    obtain ⟨y, hy, x, hx, he, hall⟩ := common_at r hinj hd ⟨_, hmem i⟩ p
    apply le_trans _ (le_env v ⟨(y, ⟨x, hx⟩), i, hall⟩ p)
    change _ ≤ (r y + x) p
    rw [Pair.add_apply, he]
    exact add_le_add_left (hi y hy) _

/-! ## Modeling by path relations -/

private noncomputable def indicatorCoeff (s : Finset Y) : Y → ℤ := by
  classical
  exact fun y => if y ∈ s then 1 else 0

private lemma indicatorCoeff_out {s : Finset Y} {y : Y} (hy : y ∉ s) : indicatorCoeff s y = 0 :=
  ite_eq_right hy

private lemma lin_indicatorCoeff [Fintype Y] (s : Finset Y) (x : Y → D) :
    combo (indicatorCoeff s) x = ∑ y ∈ s, x y := by
  classical
  simp [combo, indicatorCoeff, ite_smul]

private lemma lin_sub [Fintype Y] (A B : Y → ℤ) (x : Y → D) :
    combo (A - B) x = combo A x - combo B x := by
  simp [combo, sub_smul, Finset.sum_sub_distrib]

variable [SaleAPI] [WidthRules] [Price.ScoreRules] [KernelAPI]

/-- Tap insertion bound given a finite pool of summands reading
`z` on `g`, with distinct summand-placement intercepts. -/
lemma path_bound [Finite Y] [Finite I] [Nonempty J]
    (q : Bell P D) (w : Feat (D →ₗ[K] K)) (b : J → PairS) {z : D} {g : PL Site}
    (h0 : env b 0 < g 0)
    (x : Y → D) (r : Y → PairS)
    (hinj : Function.Injective (fun y => (r y).b))
    (hx : ∀ y, q.Has (x y) (r y))
    (s : I → Finset Y) (hs : ∀ i, (s i).Nonempty)
    (hz : ∀ i, ∑ y ∈ s i, x y = z)
    (hg : ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p) :
    (q * pipe P b (fun _ => z)).eval w ≤ q.eval w +
      (↑(∫ p, (env b p - g p)⁺ ∂bose 0) : EReal) := by
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite I
  -- Choose pivots d i and a best reference path i₀.
  obtain ⟨ig, hig⟩ := hg 0
  have : Nonempty I := ⟨ig⟩
  choose d hmem hmin using fun i =>
    (s i).exists_min_image (fun y => (r y).b) (hs i)
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (fun i => (r (d i)).b)
  -- Model taps the relation (reference path minus given path)
  -- at each pivot, and includes all coordinate taps.
  let B := indicatorCoeff (s i₀)
  let A := Sum.elim coord (fun i => B - indicatorCoeff (s i))
  let a := Sum.elim r (fun i => r (d i))
  have hf : Full r a A := fun y => ⟨.inl y, rfl, rfl⟩
  have hreg : Regular r a A := by
    rintro (y | i) u hu
    · obtain rfl : u = y := of_not_not fun h => hu (coord_ne h)
      exact .refl _
    · apply below_of_le r hinj
      by_cases h : u ∈ s i
      · exact hmin i u h
      · have hm : u ∈ s i₀ := by
          by_contra hn
          exact hu (show indicatorCoeff (s i₀) u - indicatorCoeff (s i) u = (0 : ℤ) by
            rw [indicatorCoeff_out hn, indicatorCoeff_out h, sub_zero])
        exact (hmax i).trans (hmin i₀ u hm)
  have hb : Regular r b (fun _ => B) := by
    intro j y hy
    have hm : y ∈ s i₀ := of_not_not fun h => hy (indicatorCoeff_out h)
    have hj : (b j).b ≤ env b 0 := by simpa using le_env b j 0
    have hc : g 0 ≤ (r (d ig)).b := by simpa using hig _ (hmem ig)
    exact .inr ((hj.trans_lt h0).trans_le ((hc.trans (hmax ig)).trans (hmin i₀ y hm)))
  -- Actual system meets all tab P requests. The relations
  -- evaluate to zero.
  have hB : combo B x = z := (lin_indicatorCoeff _ _).trans (hz _)
  have ha : ∀ j, q.Has (combo (A j) x) (a j) := by
    rintro (y | i)
    · simpa [a, A] using hx y
    · simp only [A, Sum.elim_inr, lin_sub, hB, lin_indicatorCoeff, hz, sub_self]
      exact .zero
  -- After extrusion the model has the required taps.
  obtain ⟨l, hl, H, _, _, v, hv, he, hall⟩ :=
    common_taps r hinj hg d hmem hmin i₀ hmax
  rw [← hB]
  refine insertion P hreg hf B hb h0 hl hv he ?_ q x w hx ha
  let M := tab P r (boxed a l) (fun ix => A ix.1)
  intro k
  obtain ⟨i, hi⟩ := hall k
  -- Recover the path sum from coordinate taps, and add
  -- the relation, all at the common placement.
  have hp : M.Has (combo (indicatorCoeff (s i)) X) (v k) := by
    rw [lin_indicatorCoeff]
    refine Has.sum _ _ fun y hy => ?_
    rw [← lin_coord y X]
    exact model_taps_of_mem ⟨(.inl y, ⟨_, hi y hy⟩), add_sub_cancel _ _, rfl⟩
  have hr : M.Has (combo (B - indicatorCoeff (s i)) X) (v k) :=
    model_taps_of_mem ⟨(.inr i, ⟨_, hi _ (hmem i)⟩), add_sub_cancel _ _, rfl⟩
  simpa only [lin_sub, sub_add_cancel, M] using hr.add hp

end OAI.NumberTheory.HeckeWeil.Prism.Insertion
