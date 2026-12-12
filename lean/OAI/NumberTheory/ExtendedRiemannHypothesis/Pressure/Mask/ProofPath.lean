module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofInsertion

/-!
# Modeling a read

Suppose each of finitely many paths reads the same signal as a sum
of tapped summands; the summands are taken from a single finite
pool. We turn this data into a regular linear model. Each path is
assigned a pivot, namely the summand with lowest intercept, and
the model taps at this pivot placement the relation comparing
the path with a common reference path. For regularity we choose
the path with best pivot intercept as reference.

After extruding by all differences of summand placements with
negative intercept, each path gives a genuine tap read on
a convexified profile, as needed to apply the abstract insertion
bound. This part uses a direct toggle trick in place of geometric
reasoning on slope jumps.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]

/-! ## Geometry of a common tap -/

private lemma differences [Finite Y] (r : Y → Pair) :
    ∃ l : List Pair, (∀ d ∈ l, d.b < 0) ∧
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

private lemma mem_box {d : Pair} {l : List Pair} (h : d ∈ l) : d ∈ box l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with e | h
    · simpa [e] using box_cons_right (zero_box l) a
    · exact box_cons_left (ih h) _

private lemma below_of_le (r : Y → Pair) (hinj : Function.Injective (fun y => (r y).b))
    {x y} (h : (r x).b ≤ (r y).b) : Below (r x) (r y) :=
  h.eq_or_lt.imp (fun e => congrArg r (hinj e)) id

-- At any given momentum, apply the greedy shift to the summand
-- minimizing placement value (breaking ties by lowest intercept).
-- This placement is also available for every other summand in the
-- path: toggle just one shift.
private lemma common_at (r : Y → Pair) (hinj : Function.Injective (fun y => (r y).b))
    {l : List Pair} (hd : ∀ y z, (r y).b < (r z).b → r y - r z ∈ l)
    {s : Finset Y} (hs : s.Nonempty) (p : Plane) :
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
private lemma common_taps [Finite Y] (r : Y → Pair)
    (hinj : Function.Injective (fun y => (r y).b))
    {s : I → Finset Y} {g : PL}
    (hg : ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p)
    (d : I → Y) (hmem : ∀ i, d i ∈ s i)
    (hmin : ∀ i, ∀ y ∈ s i, (r (d i)).b ≤ (r y).b)
    (i₀ : I) (hmax : ∀ i, (r (d i)).b ≤ (r (d i₀)).b) :
    ∃ (l : List Pair) (_ : ∀ a ∈ l, a.b < 0)
      (D : Type) (_ : Finite D) (_ : Nonempty D) (v : D → Pair),
      TopTap v (r (d i₀)) ∧ g + hinges l ≤ env v ∧
      ∀ k, ∃ i, ∀ y ∈ s i, v k - r y ∈ box l := by
  obtain ⟨l, hl, hd⟩ := differences r
  let D := {yx : Y × box l // ∃ i, ∀ y ∈ s i, r yx.1 + yx.2 - r y ∈ box l}
  let v (k : D) := r k.val.1 + k.val.2
  have hv (k) : ∃ i, ∀ y ∈ s i, v k - r y ∈ box l := k.prop
  have hc (y) (hy : y ∈ s i₀) : r (d i₀) + 0 - r y ∈ box l := by
    rw [add_zero]
    rcases below_of_le r hinj (hmin i₀ y hy) with e | h
    · rw [e, sub_self]
      exact zero_box l
    · exact mem_box (hd _ _ h)
  let k₀ : D := ⟨(d i₀, ⟨0, zero_box l⟩), i₀, hc⟩
  have : Nonempty D := ⟨k₀⟩
  refine ⟨l, hl, D, inferInstance, inferInstance, v, ⟨⟨k₀, add_zero _⟩, ?_⟩, ?_, hv⟩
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

private noncomputable def coeff (s : Finset Y) : Y → R := by
  classical
  exact fun y => if y ∈ s then 1 else 0

private lemma coeff_out {s : Finset Y} {y : Y} (hy : y ∉ s) : coeff (R := R) s y = 0 :=
  ite_eq_right hy

section

variable [Fintype Y]

private lemma lin_coeff (s : Finset Y) (x : Y → Signal R L X) :
    Signal.lin (coeff s) x = ∑ y ∈ s, x y := by
  classical
  simp [Signal.lin, coeff, ite_smul]

private lemma lin_sub (A B : Y → R) (x : Y → Signal R L X) :
    Signal.lin (A - B) x = Signal.lin A x - Signal.lin B x := by
  simp [Signal.lin, sub_smul, Finset.sum_sub_distrib]

end

/-- Tap insertion bound given a finite pool of summands reading
`z` on `g`, with distinct summand-placement intercepts. -/
public lemma Setup.path_bound [Finite L] [Finite X] [Finite Y] [Finite I] [Finite J] [Nonempty J]
    (S : Setup R K) (T : Bose R L X)
    (w : BoseWeight K L X) (b : J → Pair) {z : Signal R L X} {g : PL}
    (h0 : env b 0 < g 0)
    (x : Y → Signal R L X) (r : Y → Pair)
    (hinj : Function.Injective (fun y => (r y).b))
    (hx : ∀ y, T.Taps (x y) (r y))
    (s : I → Finset Y) (hs : ∀ i, (s i).Nonempty)
    (hz : ∀ i, ∑ y ∈ s i, x y = z)
    (hg : ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p) :
    (T.addTaps b (fun _ => z)).press S.P S.t w ≤ T.press S.P S.t w +
      (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  let := Fintype.ofFinite Y
  -- Choose pivots d i and a best reference path i₀.
  obtain ⟨ig, hig⟩ := hg 0
  have : Nonempty I := ⟨ig⟩
  choose d hmem hmin using fun i =>
    (s i).exists_min_image (fun y => (r y).b) (hs i)
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (fun i => (r (d i)).b)
  -- Model taps the relation (reference path minus given path)
  -- at each pivot, and includes all coordinate taps.
  let B := coeff (R := R) (s i₀)
  let A := Sum.elim coord (fun i => B - coeff (s i))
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
          exact hu (show coeff (s i₀) u - coeff (s i) u = (0 : R) by
            rw [coeff_out hn, coeff_out h, sub_zero])
        exact (hmax i).trans (hmin i₀ u hm)
  have hb : Regular r b (fun _ => B) := by
    intro j y hy
    have hm : y ∈ s i₀ := of_not_not fun h => hy (coeff_out h)
    have hj : (b j).b ≤ env b 0 := by simpa using le_env b j 0
    have hc : g 0 ≤ (r (d ig)).b := by simpa using hig _ (hmem ig)
    exact .inr ((hj.trans_lt h0).trans_le ((hc.trans (hmax ig)).trans (hmin i₀ y hm)))
  -- Actual system meets all model requests. The relations
  -- evaluate to zero.
  have hB : Signal.lin B x = z := (lin_coeff _ _).trans (hz _)
  have ha : ∀ j, T.Taps (Signal.lin (A j) x) (a j) := by
    rintro (y | i)
    · simpa [a, A] using hx y
    · simp only [A, Sum.elim_inr, lin_sub, hB, lin_coeff, hz, sub_self]
      exact .zero _
  -- After extrusion the model has the required taps.
  obtain ⟨l, hl, D, _, _, v, hv, he, hall⟩ :=
    common_taps r hinj hg d hmem hmin i₀ hmax
  rw [← hB]
  refine S.insertion hreg hf B hb h0 hl hv he ?_ T x w hx ha
  let M := model r (boxed a l) (fun ix => A ix.1)
  intro k
  obtain ⟨i, hi⟩ := hall k
  -- Recover the path sum from coordinate taps, and add
  -- the relation, all at the common placement.
  have hp : M.Taps (Signal.lin (coeff (s i)) Signal.var) (v k) := by
    rw [lin_coeff]
    refine Taps.sum fun y hy => ?_
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨(.inl y, ⟨_, hi y hy⟩), add_sub_cancel _ _, rfl⟩
  have hr : M.Taps (Signal.lin (B - coeff (s i)) Signal.var) (v k) :=
    model_taps_of_mem ⟨(.inr i, ⟨_, hi _ (hmem i)⟩), add_sub_cancel _ _, rfl⟩
  simpa only [lin_sub, sub_add_cancel, M] using hr.add hp

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
