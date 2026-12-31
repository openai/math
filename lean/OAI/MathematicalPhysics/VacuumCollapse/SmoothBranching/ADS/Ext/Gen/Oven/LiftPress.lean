module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Oven.Generic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Press

/-!
# From the planar seeds to a printing press

This is the six-row choice in ADS bchirp, with a simple way of assuring
a suitable lift. Start with planar data having a positive triple and a
negative triple. We have this freedom by `Planar` (density at any
balanced data with enough velocity rank). On each triple separately add
a second velocity component $f$, uncharging the linear and mixed moments.
Scale to have unit absolute quadratic moment — thus the two triples
exactly offset.

Linear independence of the moment rows, even augmented by a half
indicator, follows readily: in particular, to detect the $f^2$ row
we can test against the weights restricted to one triple.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Oven

set_option autoImplicit false

noncomputable section

open Filter Matrix
open Ext.Tree hiding vec
open SW.Rosen hiding mom
open scoped Topology Matrix

open Finset

namespace Bind

private abbrev Page := Fin 24
private abbrev left := Pen.Press.left

private theorem length : left.card = 12 := by decide
private theorem length' : leftᶜ.card = 12 := by rw [card_compl, length]; decide

private structure Sets where
  pos : Finset Page
  neg : Finset Page
  sub_pos : pos ⊆ left
  sub_neg : neg ⊆ left
  size_pos : pos.card = 3
  size_neg : neg.card = 3
  disjoint : Disjoint pos neg

private theorem exists_sets : Nonempty Sets := by
  obtain ⟨s, hs, h1⟩ := exists_subset_card_eq (show 3 ≤ left.card by rw [length]; decide)
  obtain ⟨t, ht, h2⟩ := exists_subset_card_eq (show 3 ≤ (left \ s).card by
    rw [card_sdiff_of_subset hs, length, h1]; decide)
  exact ⟨⟨s, t, hs, ht.trans sdiff_subset, h1, h2,
    disjoint_left.mpr fun _ hh g => (mem_sdiff.mp (ht g)).2 hh⟩⟩

variable {s : Sets} {u w : Page → ℝ}

private theorem Sets.outside (s : Sets) : ∃ i ∈ left, i ∉ s.pos ∪ s.neg := by
  have n : (s.pos ∪ s.neg).card < left.card := by
    rw [card_union_of_disjoint s.disjoint, s.size_pos, s.size_neg, length]; decide
  exact exists_mem_notMem_of_card_lt_card n

/-! ### Two seeds, exercising the sign freedom -/

private def Signed (s : Sets) (w : Page → ℝ) : Prop :=
  (∀ i ∈ s.pos, 0 < w i) ∧ ∀ i ∈ s.neg, w i < 0

private theorem Signed.near (h : Signed s w) (u : Page → ℝ) :
    ∀ᶠ z in 𝓝 (u, w), Signed s z.2 := by
  have ev (i) : Tendsto (fun z => z.2 i) (𝓝 (u, w)) (𝓝 (w i)) :=
    tendsto_pi_nhds.mp continuous_snd.continuousAt i
  exact Eventually.and ((eventually_all_finset _).mpr fun i hi => ev i (lt_mem_nhds (h.1 i hi)))
    ((eventually_all_finset _).mpr fun i hi => ev i (gt_mem_nhds (h.2 i hi)))

private theorem trial (s : Sets) :
    ∃ u w : Page → ℝ, Function.Injective u ∧ Signed s w ∧
      Balance u w ∧ ∑ i ∈ left, w i = 0 := by
  obtain ⟨u⟩ := numbering Page
  let g (i) : ℝ := (if i ∈ s.pos then 1 else 0) - if i ∈ s.neg then 1 else 0
  obtain ⟨v, hv⟩ := realize
    (show 3 ≤ (leftᶜ.image u).card by
      rw [card_image_of_injective _ u.injective, length']; decide)
    (show (-mom (P u g) left) 2 = 0 by simp [mom_plane])
  let w := left.piecewise g v
  have l {i} (hi : i ∈ left) : w i = g i := piecewise_eq_of_mem _ _ _ hi
  refine ⟨u, w, u.injective, ⟨?_, ?_⟩, balance_iff.mpr ?_, ?_⟩
  · intro i hi
    rw [l (s.sub_pos hi)]
    simp [g, hi, disjoint_left.mp s.disjoint hi]
  · intro i hi
    rw [l (s.sub_neg hi)]
    simp [g, hi, disjoint_left.mp s.disjoint.symm hi]
  · have m : mom (P u w) left = mom (P u g) left :=
      sum_congr rfl fun i hi => congrArg (plane (u i)) (l hi)
    have n : mom (P u w) leftᶜ = mom (P u v) leftᶜ :=
      sum_congr rfl fun i hi => congrArg (plane (u i))
        (piecewise_eq_of_notMem left g v (mem_compl.mp hi))
    refine (sum_add_sum_compl left (P u w)).symm.trans ?_
    change mom _ _ + mom _ _ = _
    rw [m, n, hv, add_neg_cancel]
  · refine (sum_congr rfl fun _ hi => l hi).trans ?_
    simp [g, sum_sub_distrib, inter_eq_right.mpr s.sub_pos, inter_eq_right.mpr s.sub_neg,
      s.size_pos, s.size_neg]

private theorem physical [Planar] (s : Sets) :
    ∃ u w : Page → ℝ, Signed s w ∧ Physical u w := by
  obtain ⟨u, w, inj, sign, bal, -⟩ := trial s
  have r : 3 ≤ (univ.image u).card := by rw [card_image_of_injective _ inj]; decide
  obtain ⟨z, h, t⟩ :=
    ((Planar.physical (by decide) (by decide) bal r).and_eventually (sign.near _)).exists
  exact ⟨_, _, t, h⟩

private theorem optical [Planar] (s : Sets) :
    ∃ u w : Page → ℝ, Signed s w ∧ Optical left u w := by
  obtain ⟨u, w, inj, sign, bal, half⟩ := trial s
  have r : 3 ≤ (left.image u).card := by rw [card_image_of_injective _ inj, length]; decide
  have opt := Planar.optical (by rw [length]; decide) (by rw [length]; decide)
    (by rw [length']; decide) (by rw [length']; decide) bal half r
  obtain ⟨z, h, t⟩ := (opt.and_eventually (sign.near _)).exists
  exact ⟨_, _, t, h⟩

/-! ### Pulses on the signed triples -/

private structure Pulse (I : Finset Page) (u w f : Page → ℝ) (ε : ℝ) : Prop where
  mass : ∑ i ∈ I, w i * f i = 0
  first : ∑ i ∈ I, w i * (u i * f i) = 0
  second : ∑ i ∈ I, w i * (u i ^ 2 * f i) ≠ 0
  quad : ∑ i ∈ I, w i * f i ^ 2 = ε

variable {I : Finset Page} {ε : ℝ}

private theorem Pulse.congr {f g : Page → ℝ}
    (h : Pulse I u w f ε) (e : ∀ i ∈ I, g i = f i) : Pulse I u w g ε where
  mass := (sum_congr rfl (by intro i hi; rw [e i hi])).trans h.mass
  first := (sum_congr rfl (by intro i hi; rw [e i hi])).trans h.first
  second := (sum_congr rfl (by intro i hi; rw [e i hi])).trans_ne h.second
  quad := (sum_congr rfl (by intro i hi; rw [e i hi])).trans h.quad

private theorem pulse (hn : I.card = 3) (inj : Function.Injective u)
    (sign : ∀ i ∈ I, 0 < ε * w i) :
    ∃ f, Pulse I u w f ε := by
  have rank : 3 ≤ (I.image u).card := by rw [card_image_of_injective _ inj, hn]
  obtain ⟨g, hg⟩ := base_rank rank (Sum.elim ![0, 0, 1] 0)
  rw [board_eval] at hg
  have g0 : ∑ i ∈ I, g i = 0 := congrFun hg (.inl 0)
  have g1 : ∑ i ∈ I, g i * u i = 0 := congrFun hg (.inl 1)
  have g2 : ∑ i ∈ I, g i * u i ^ 2 = 1 := congrFun hg (.inl 2)
  have ne (i) (hi : i ∈ I) : w i ≠ 0 := right_ne_zero_of_mul (sign i hi).ne'
  let h i := g i / w i
  let d := ∑ i ∈ I, w i * h i ^ 2
  have dp : 0 < ε * d := by
    simp only [d, Finset.mul_sum, ← mul_assoc]
    refine sum_pos' (fun i hi => mul_nonneg (sign i hi).le (sq_nonneg _)) ?_
    obtain ⟨i, hi, gi⟩ : ∃ i ∈ I, g i ≠ 0 := by
      by_contra! e
      exact one_ne_zero (g2.symm.trans (sum_eq_zero fun i hi => by rw [e i hi, zero_mul]))
    exact ⟨i, hi, mul_pos (sign i hi) (sq_pos_of_ne_zero (div_ne_zero gi (ne i hi)))⟩
  have pos : 0 < ε / d := div_pos_iff.mpr (mul_pos_iff.mp dp)
  let c := Real.sqrt (ε / d)
  let f i := c * h i
  have wf (i) (hi : i ∈ I) : w i * f i = c * g i := by
    unfold f h; rw [mul_left_comm, mul_div_cancel₀ _ (ne i hi)]
  have charge (v : Page → ℝ) :
      ∑ i ∈ I, w i * (v i * f i) = c * ∑ i ∈ I, g i * v i := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_comm (v i), ← mul_assoc, wf i hi, mul_assoc]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · rw [sum_congr rfl wf, ← Finset.mul_sum, g0, mul_zero]
  · rw [charge u, g1, mul_zero]
  · rw [charge (fun i => u i ^ 2), g2, mul_one]
    exact (Real.sqrt_pos.mpr pos).ne'
  · calc
      _ = c ^ 2 * d := by
        unfold d; rw [Finset.mul_sum]
        exact sum_congr rfl fun i _ => by unfold f; rw [mul_pow, mul_left_comm]
      _ = _ := by
        unfold c
        rw [Real.sq_sqrt pos.le, div_mul_cancel₀ _ (right_ne_zero_of_mul dp.ne')]

variable {f : Page → ℝ}

/-- The three rows involving f are detected on the positive triple. -/
private theorem Pulse.separate (p : Pulse I u w f 1) {d e g : ℝ}
    (rel : ∀ i ∈ I, d * f i + e * (u i * f i) + g * f i ^ 2 = 0) :
    d = 0 ∧ e = 0 ∧ g = 0 := by
  have t : d * ∑ i ∈ I, w i * f i +
      e * ∑ i ∈ I, w i * (u i * f i) + g * ∑ i ∈ I, w i * f i ^ 2 = 0 := by
    simp only [Finset.mul_sum, ← sum_add_distrib]
    refine sum_eq_zero fun i hi => ?_
    linear_combination w i * rel i hi
  rw [p.mass, p.first, p.quad, mul_zero, mul_zero, mul_one, add_zero, zero_add] at t
  subst g
  have r : d * ∑ i ∈ I, w i * (u i * f i) + e * ∑ i ∈ I, w i * (u i ^ 2 * f i) = 0 := by
    simp only [Finset.mul_sum, ← sum_add_distrib]
    refine sum_eq_zero fun i hi => ?_
    linear_combination w i * u i * rel i hi
  rw [p.first, mul_zero, zero_add] at r
  obtain rfl := (mul_eq_zero.mp r).resolve_right p.second
  have r' : d * ∑ i ∈ I, w i * (u i ^ 2 * f i) = 0 := by
    rw [Finset.mul_sum]
    refine sum_eq_zero fun i hi => ?_
    linear_combination w i * u i ^ 2 * rel i hi
  exact ⟨(mul_eq_zero.mp r').resolve_right p.second, rfl, rfl⟩

private structure Duplex (s : Sets) (u w f : Page → ℝ) : Prop where
  plus : Pulse s.pos u w f 1
  minus : Pulse s.neg u w f (-1)
  supported (i) : i ∉ s.pos ∪ s.neg → f i = 0

private theorem duplicate (sign : Signed s w) (inj : Function.Injective u) :
    ∃ f, Duplex s u w f := by
  obtain ⟨g, pg⟩ := pulse s.size_pos inj (ε := 1) (w := w) (by simpa using sign.1)
  obtain ⟨h, ph⟩ := pulse s.size_neg inj (ε := -1) (w := w) (by simpa using sign.2)
  refine ⟨fun i => if i ∈ s.pos then g i else if i ∈ s.neg then h i else 0,
    pg.congr (fun _ hi => ite_eq_left hi), ph.congr ?_, ?_⟩
  · intro i hi
    simp [disjoint_left.mp s.disjoint.symm hi, hi]
  · simp only [mem_union, not_or]
    rintro i ⟨hi, hn⟩
    simp [hi, hn]

private theorem Duplex.cancel (p : Duplex s u w f) (v : Page → ℝ)
    (zero : ∀ i, f i = 0 → v i = 0)
    (h : (∑ i ∈ s.pos, v i) + ∑ i ∈ s.neg, v i = 0) :
    ∑ i, v i = 0 := by
  rw [← sum_subset (subset_univ (s.pos ∪ s.neg)), sum_union s.disjoint]
  · exact h
  · intro i _ hi
    exact zero i (p.supported i hi)

/-! ### Moment matrix -/

private def table (u f : Page → ℝ) : Matrix (Fin 7) Page ℝ :=
  of fun j i => ![1, u i, u i ^ 2, f i, u i * f i, f i ^ 2,
    if i ∈ left then 1 else 0] j

private theorem Duplex.rank (p : Duplex s u w f) (inj : Function.Injective u) :
    Rank (table u f) := by
  refine rank_of fun v hv => ?_
  have rel (i) := congrFun hv i
  simp [vecMul, dotProduct, Fin.sum_univ_seven, table, mul_ite] at rel
  -- First read on the right page.
  have wide : 3 ≤ (leftᶜ.image u).card := by rw [card_image_of_injective _ inj, length']; decide
  have out (i) (hi : i ∈ leftᶜ) : v 0 + v 1 * u i + v 2 * u i ^ 2 = 0 := by
    have ni := mem_compl.mp hi
    have n : i ∉ s.pos ∪ s.neg := fun e => ni (union_subset s.sub_pos s.sub_neg e)
    simpa [ni, p.supported i n] using rel i
  obtain ⟨h0, h1, h2⟩ := vandermonde wide out
  simp only [h0, h1, h2, zero_mul, zero_add] at rel
  -- Then the left page outside both triples detects the half indicator.
  obtain ⟨j, hj, nj⟩ := s.outside
  have h6 : v 6 = 0 := by simpa [hj, p.supported j nj] using rel j
  simp only [h6, ite_self, add_zero] at rel
  obtain ⟨h3, h4, h5⟩ := p.plus.separate (fun i _ => rel i)
  funext i; fin_cases i <;> assumption

private theorem values (u f w : Page → ℝ) :
    table u f *ᵥ w =
      ![∑ i, w i, ∑ i, w i * u i, ∑ i, w i * u i ^ 2,
        ∑ i, w i * f i, ∑ i, w i * (u i * f i), ∑ i, w i * f i ^ 2,
        ∑ i ∈ left, w i] := by
  funext j
  have e : (table u f *ᵥ w) j = ∑ i, w i * table u f j i :=
    dotProduct_comm _ _
  rw [e]
  fin_cases j
  · change ∑ i, w i * 1 = ∑ i, w i; simp
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change ∑ i, w i * (if i ∈ left then 1 else 0) = ∑ i ∈ left, w i
    simp

private def goal (m : Pen.Mat ℝ) (half : ℝ) : Fin 7 → ℝ :=
  ![0, 0, m 0 0, 0, m 0 1, m 1 1, half]

private abbrev vel (u f : Page → ℝ) : Pen.Velocity ℝ :=
  fun i j => if j = 0 then u i else f i

private theorem half_sum (w : Page → ℝ) : Pen.momentH w = ∑ i ∈ left, w i := by
  simp [Pen.momentH, Pen.momentA, Pen.counts, Pen.Voice.half, left, Pen.Press.left,
    sum_filter, apply_ite (Int.cast : ℤ → ℝ), ite_mul]

private theorem reads {m : Pen.Mat ℝ} {half : ℝ} (hm : mᵀ = m)
    (h : table u f *ᵥ w = goal m half) :
    Pen.Balance (vel u f) w m ∧ Pen.momentH w = half := by
  rw [values] at h
  refine ⟨⟨congrFun h 0, ?_, ?_⟩, (half_sum w).trans (congrFun h 6)⟩
  · funext j; fin_cases j
    · exact congrFun h 1
    · exact congrFun h 3
  · ext i j
    fin_cases i <;> fin_cases j
    · change (∑ i, w i * (u i * u i)) = _
      simp only [← pow_two]
      exact congrFun h 2
    · exact congrFun h 4
    · calc
        _ = ∑ i, w i * (u i * f i) :=
          sum_congr rfl fun i _ => congrArg (w i * ·) (mul_comm (f i) (u i))
        _ = m 0 1 := congrFun h 4
        _ = m 1 0 := Matrix.ext_iff.mpr hm 1 0
    · change (∑ i, w i * (f i * f i)) = _
      simp only [← pow_two]
      exact congrFun h 5

private theorem Duplex.balance (p : Duplex s u w f) (b : Balance u w) :
    Pen.Balance (vel u f) w 0 := by
  have h1 : ∑ i, w i * f i = 0 :=
    p.cancel _ (by intro i h; simp [h]) (by rw [p.plus.mass, p.minus.mass, add_zero])
  have h2 : ∑ i, w i * (u i * f i) = 0 :=
    p.cancel _ (by intro i h; simp [h]) (by rw [p.plus.first, p.minus.first, add_zero])
  have h3 : ∑ i, w i * f i ^ 2 = 0 :=
    p.cancel _ (by intro i h; simp [h]) (by rw [p.plus.quad, p.minus.quad, add_neg_cancel])
  refine (reads (half := ∑ i ∈ left, w i) transpose_zero ?_).1
  rw [values, b.mass, b.first, b.second, h1, h2, h3]
  rfl

/-- The seven moment rows suffice for both the solver and the shim. -/
private theorem inverse (rank : Rank (table u f)) (optic : Bool) :
    ∃ shim solver, Pen.Balance (vel u f) shim 0 ∧ Pen.momentH shim = 1 ∧
      Pen.Repairs (vel u f) solver optic := by
  obtain ⟨shim, hs⟩ := rank (goal 0 1)
  obtain ⟨bs, one⟩ := reads transpose_zero hs
  let P := solve (table u f)
  let solver (i) := !![P i 2, P i 4; 0, P i 5]
  have r (m) : Pen.repair solver m = P *ᵥ goal m 0 := by
    funext i
    simp [Pen.repair, solver, Pen.contract, Fin.sum_univ_two,
      mulVec, dotProduct, Fin.sum_univ_seven, goal]
  have c (m) : table u f *ᵥ Pen.repair solver m = goal m 0 := by
    rw [r]
    exact rank.solve_eq _
  exact ⟨shim, solver, bs, one,
    fun m hm => (reads hm (c m)).1, fun m hm _ => (reads hm (c m)).2⟩

/-! ### Label tests -/

private theorem label_eq {c d : Pen.Voice} {k : ℤ} (h : ∀ i, c i = d i + k) :
    c.label = d.label := by
  funext i
  simp [Pen.Voice.label, h]

private theorem vertex {c : Pen.Voice} (hne : c.label ≠ 0)
    (h : ∃ i k, ∀ j, j ≠ i → c j = k) : c.label.Vertex := by
  obtain ⟨i, k, h⟩ := h
  have e : c.label = Pen.Label.single i (c i - k) := by
    refine label_eq (k := k) (fun j => ?_)
    by_cases hj : j = i
    · subst j; rw [Pen.Voice.single_self, sub_add_cancel]
    · rw [Pen.Voice.single_ne hj, zero_add, h j hj]
  exact ⟨_, _, mt Pen.Label.single_eq_zero.mpr (e.symm.trans_ne hne), e⟩

private def side (optic : Bool) := if optic then left else ∅

private theorem label_long {optic : Bool} {c : Pen.Voice}
    (hne : c.label ≠ 0) (avoid : optic = true → ¬c.label.Half)
    (h : ∀ i j, (i ∈ side optic ↔ j ∈ side optic) → c i = c j) : False := by
  cases optic
  · apply hne
    have e : c.label = (0 : Pen.Voice).label :=
      label_eq (k := c 0) fun i => by simpa using h i 0 (by simp [side])
    exact e.trans Pen.Voice.label_zero
  · let n := c 0 - c 12
    have e : c.label = Pen.Label.half n := by
      refine label_eq (k := c 12) fun i => ?_
      by_cases hi : i.val < 12
      · simpa [Pen.Voice.half, hi, n] using h i 0 (by simp [side, left, Pen.Press.left, hi])
      · simpa [Pen.Voice.half, hi] using h i 12 (by simp [side, left, Pen.Press.left, hi])
    refine avoid rfl ⟨n, ?_, e⟩
    intro z
    apply hne
    have hz : Pen.Voice.half 0 = 0 := by funext i; simp [Pen.Voice.half]
    rw [e, z, Pen.Label.half, hz, Pen.Voice.label_zero]

private theorem disc_eq (p : Pen.Family) (v : Pen.Weights ℝ) :
    disc p.u v = p.discriminant v := by
  simp only [disc, Pen.Family.discriminant, pow_two]; rfl

private theorem family {optic : Bool}
    (h : Gaps (side optic) u w) (sign : Signed s w) :
    ∃ p : Pen.Family, p.u = u ∧ p.wt = w ∧ p.Proper optic := by
  obtain ⟨f, d⟩ := duplicate sign h.distinct
  obtain ⟨shim, solver, bs, one, repair⟩ := inverse (d.rank h.distinct) optic
  let p : Pen.Family := ⟨u, f, w, shim, solver⟩
  refine ⟨p, rfl, rfl, d.balance h.toBalance, bs, repair, ?_, fun _ => one, ?_, ?_⟩
  · intro e
    have b := h.half
    simp only [side, e, ite_true] at b
    exact (half_sum _).trans b
  · intro c ne avoid z
    exact label_long ne avoid (h.longitudinal c trivial z)
  · intro c ne avoid z
    exact avoid (vertex ne (h.transverse c trivial ((disc_eq p _).trans z)))

public theorem existence [Planar] : ∃ p : Pen.Press, @Pen.Press.Rank p := by
  obtain ⟨s⟩ := exists_sets
  obtain ⟨u, w, sign, phys⟩ := physical s
  obtain ⟨v, g, sign', opt⟩ := optical s
  obtain ⟨p, rfl, rfl, hp⟩ := family (optic := false) phys.toGaps sign
  obtain ⟨q, rfl, rfl, hq⟩ := family (optic := true) opt.toGaps sign'
  let f (optic : Bool) := if optic then q else p
  have ok (optic) : (f optic).Proper optic := by
    cases optic
    · exact hp
    · exact hq
  exact ⟨⟨f, ok⟩, @Pen.Press.Rank.mk ⟨f, ok⟩ phys opt⟩

end Bind

@[instance_reducible, expose] public def press [Planar] : Pen.Press :=
  Bind.existence.choose

public theorem pressRank [Planar] : @Pen.Press.Rank press :=
  Bind.existence.choose_spec

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Gen.Oven.press SmoothBranching.ADS.Ext.Gen.Oven.pressRank

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Oven
