module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mesh
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-! Tensoring cell systems and their pressures. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ctx.Iso

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {x y : Ctx R.Bundle} (e : x.Iso y)

private lemma rk_insert (X : x.space.Cut) : rk (e.emb.insertA (fun B => B) X) = rk X := by
  rw [Emb.insertA_iso, Sb.rk_eq, Sb.rk_eq, Length.sb_push_monic _ (IsoA.hom_monic _)]

lemma d_le_insert (X : x.space.Cut) : x.space.d X ≤ y.space.d (e.emb.insertA (fun B => B) X) := by
  apply iSup₂_le
  rintro U rfl
  have hh := y.space.deg_le_d_fiber ((e.cohObj (fun B => B)).hom.push U)
  rw [R.deg_push_of_monic (IsoA.hom_monic _), x.space.fiber_push] at hh
  rw [Emb.insertA_iso]
  exact hh

variable [Arith.Coherent R] (X : x.space.Cut) (u : ℝ)

private lemma capacity_le_insert :
    x.space.degree.capacity X u ≤
      y.space.degree.capacity (e.emb.insertA (fun B => B) X) u := by
  apply Degree.capacity_le
  intro U hU
  apply le_trans _ (Degree.reward_le_capacity _ _ (e.emb.insertA_mono _ hU))
  rw [Degree.reward, Degree.reward, rk_insert]
  exact add_le_add (e.d_le_insert U) le_rfl

lemma capacity_insert :
    y.space.degree.capacity (e.emb.insertA (fun B => B) X) u =
      x.space.degree.capacity X u := by
  apply le_antisymm _ (e.capacity_le_insert X u)
  apply (e.symm.capacity_le_insert _ u).trans
  have he : e.emb.trans e.symm.emb = .refl _ := Emb.ext (fun i => e.equiv.left_inv i)
  rw [← Emb.insertA_trans, he, Emb.insertA_refl]

end OAI.NumberTheory.Langlands.Ctx.Iso

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mesh

open ArithmeticIntersections Ctx
open scoped Ac NNReal

variable {R : Arith}

abbrev empty (R : Arith) : Mesh R := ⟨R.unit, fun _ => ⊤⟩

abbrev cons (n : ℕ) (E : R.Bundle) (J : E.Cut) (g : Mesh R) : Mesh R :=
  ⟨E.tensor g.aux,
   fun i => if i = n then (tRight _).sub J else (tLeft _).sub (g.cell i)⟩

/-- Impose one penalty through an auxiliary. -/
abbrev impose (B E : R.Bundle) (X C : B.Cut) (J : E.Cut) : (B.tensor E).Cut :=
  (tRight _).sub X ⊓ C.boxPlus J

variable [Arith.Compatible R] (g : Mesh R) (n : ℕ)
variable (B E : R.Bundle) (J : E.Cut) (X : B.Cut) (C : ℕ → B.Cut)

lemma cap_empty (u : ℝ) :
    (B.tensor R.unit).degree.capacity ((empty R).lift 0 B X C) u =
      B.degree.capacity X u := by
  have he : (Iso.runit (.leaf B)).symm.emb = Emb.inl .. := Emb.ext (fun _ => rfl)
  have h := (Iso.runit (.leaf B)).symm.capacity_insert X u
  rw [he, Emb.insertA_inl] at h
  rw [lift, Finset.range_zero, Finset.inf_empty, inf_top_eq]
  exact h

omit [Arith.Compatible R] in
lemma emb_left {x y z : Ctx R.Bundle} (e : (x.pair y).Emb z) (U : x.space.Cut) :
    e.insertA (fun B => B) ((tRight _).sub U) =
      ((Emb.inl ..).trans e).insertA (fun B => B) U := by
  rw [Emb.insertA_trans, Emb.insertA_inl]

omit [Arith.Compatible R] in
lemma emb_right {x y z : Ctx R.Bundle} (e : (x.pair y).Emb z) (U : y.space.Cut) :
    e.insertA (fun B => B) ((tLeft _).sub U) =
      ((Emb.inr ..).trans e).insertA (fun B => B) U := by
  rw [Emb.insertA_trans, Emb.insertA_inr]

private lemma cap_cons (u : ℝ) :
    (B.tensor (E.tensor g.aux)).degree.capacity
      ((cons n E J g).lift (n+1) B X C) u =
    ((B.tensor E).tensor g.aux).degree.capacity
      (g.lift n _ (impose B E X (C n) J) (fun i => (tRight _).sub (C i))) u := by
  let x := Ctx.leaf B
  let y := Ctx.leaf E
  let z := Ctx.leaf g.aux
  let e := (Iso.assoc x y z).symm
  let d := Iso.refl ((x.pair y).pair z)
  rw [← e.capacity_insert, ← d.capacity_insert (g.lift ..)]
  congr 1
  simp -index only [lift, impose, Finset.range_add_one, Finset.inf_insert, ite_true,
    Sb.boxPlus, Emb.insertA_inf, Emb.insertA_finset_inf, Emb.insertA_sup]
  rw [← inf_assoc]
  refine congrArg₂ _ ?_ (Finset.inf_congr rfl ?_)
  · rw [emb_left, emb_left, emb_right, emb_left, emb_left]
    rw [Emb.insertA_inf, Emb.insertA_sup, emb_left, emb_left, emb_right]
    rfl
  · intro i hi
    rw [ite_eq_right (Finset.mem_range.mp hi).ne, emb_left, emb_right, emb_right, emb_left, emb_left,
      emb_right]
    rfl

/-- Discrete width-smoothing sum, for error telescoping. -/
def sweep (l : ℝ≥0) (w : ℝ) (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, f (w + j * (l : ℝ))

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] {t : VTape R G}

/-- One-cell comparison estimate. -/
structure Step (t : VTape R G) (l : ℝ≥0) (w : ℝ) (m : ℕ)
    (E : R.Bundle) (J : E.Cut) : Prop where
  neutral : E.Neutral
  rank : E.rank = 1
  core : t.s.Core E J
  sharp {B : R.Bundle} (X C : B.Cut) (u r : ℝ) (hr : r = 0 ∨ (r = l ∧ C = ⊥)) :
    (B.tensor E).degree.capacity (impose B E X C J) u ≤ B.degree.capacity X (u-r)
  est {B : R.Bundle} (hB : B.Neutral) (X : B.Cut) {C : B.Cut} (hC : B.Clear C)
      (L : CutTilt B.Cut) :
    |sweep l w m (pot (B.tensor E) (impose B E X C J) (L.refMap (tRight _).sub)) -
      sweep l w m (pot B X ((l, C) :: L))| ≤
        (2 * (l : ℝ)) * B.rank

/-- Enough one-cell comparisons in infinitesimal intervals. -/
def HasSteps (t : VTape R G) : Prop :=
  ∀ (l : ℝ≥0), 0 < (l : ℝ) → ∀ (w : ℝ), 0 ≤ w → ∀ m, ∃ E J, Step t l w m E J

structure Swept (t : VTape R G) (g : Mesh R) (n : ℕ) (l : ℝ≥0) (w : ℝ) (m : ℕ) : Prop where
  neutral : g.aux.Neutral
  rank : g.aux.rank = 1
  core (i : ℕ) : t.s.Core g.aux (g.cell i)
  sharp {B : R.Bundle} (X : B.Cut) {C : ℕ → B.Cut} (u a b : ℝ)
      (hc : ∀ i, points l i ∈ Set.Ioc a b → C i = ⊥) :
    (B.tensor g.aux).degree.capacity (g.lift n B X C) u ≤
      B.degree.capacity X (u - (hits n l a b).card * l)
  est {B : R.Bundle} (hB : B.Neutral) (X : B.Cut)
      {C : ℕ → B.Cut} (hC : ∀ i, B.Clear (C i)) :
    |sweep l w m ((B.tensor g.aux).degree.capacity (g.lift n B X C)) -
      sweep l w m (pot B X (fees n l B C))| ≤
        n * (2 * (l : ℝ)) * B.rank

variable {g n B E J X C}
variable {l : ℝ≥0} {w : ℝ} {m : ℕ} (h : t.Valid)
include h

lemma swept_empty : Swept t (empty R) 0 l w m where
  neutral := Arith.NeutralTensor.unit
  rank := R.rank_unit
  core _ := h.act.core_top Arith.NeutralTensor.unit
  sharp _ _ _ _ _ := by simp [cap_empty,hits]
  est _ X C hc := by simp [sweep, cap_empty, fees]

private lemma clear_right (hB : B.Neutral) (hE : E.Neutral) (hX : B.Clear X) :
    (B.tensor E).Clear ((tRight _).sub X) := by
  have hx := h.act.core_clear hB hX
  refine h.act.clear_of_fixed (h.act.core_tRight hx hE) fun z => ?_
  rw [h.act.act_tRight hx hE, h.act.act_clear hB hX]

omit h [Arith.Compatible R] in
lemma rank_tensor (B E : R.Bundle) : (B.tensor E).rank = B.rank * E.rank :=
  R.rank_tensor ..

lemma swept_cons (hg : Swept t g n l w m) (hj : Step t l w m E J) :
    Swept t (cons n E J g) (n+1) l w m where
  neutral := hj.neutral.tensor hg.neutral
  rank := by
    change (E.tensor g.aux).rank = _
    rw [rank_tensor, hj.rank, hg.rank, one_mul]
  core i := by
    dsimp only [cons]
    split
    · exact h.act.core_tRight hj.core hg.neutral
    · exact h.act.core_tLeft (hg.core i) hj.neutral
  sharp {B} X {C} u a b hc := by
    rw [cap_cons]
    refine (hg.sharp _ u a b ?_).trans ?_
    · exact fun i hi => by rw [hc i hi,AF.sub_bot]
    · rw [hits,hits,Finset.range_add_one,Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), Nat.cast_add,Nat.cast_one,
          add_mul, one_mul, ← sub_sub]
        exact hj.sharp _ _ _ _ (Or.inr ⟨rfl,hc _ h⟩)
      · simpa [hits] using hj.sharp X (C n) (u - (hits n l a b).card * l) 0 (Or.inl rfl)
  est {B} hB X {C} hc := by
    let Y := impose B E X (C n) J
    let C' : ℕ → (B.tensor E).Cut := fun i => (tRight _).sub (C i)
    have h1 := hg.est (hB.tensor hj.neutral) Y (C := C')
      (fun i => clear_right h hB hj.neutral (hc i))
    have hf : fees n l (B.tensor E) C' = (fees n l B C).refMap (tRight _).sub := by
      simp [fees, C', CutTilt.refMap, Function.comp_def]
    rw [hf, rank_tensor, hj.rank, mul_one] at h1
    rw [show fees (n+1) l B C = (l, C n) :: fees n l B C by simp [fees,List.range_succ],
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul,
      funext (cap_cons g n B E J X C)]
    exact (abs_sub_le ..).trans (add_le_add h1 (hj.est hB X (hc n) (fees n l B C)))

lemma exists_swept (hj : Step t l w m E J) (n : ℕ) : ∃ g, Swept t g n l w m := by
  induction n with
  | zero => exact ⟨_, swept_empty h⟩
  | succ n ih =>
    obtain ⟨_,hg⟩ := ih
    exact ⟨_, swept_cons h hg hj⟩

omit h

private lemma sweep_bounds {A : R.Bundle} (D : Degree A.Cut) (X : A.Cut) :
    sweep l w m (D.capacity X) ∈ Set.Icc (m * D.capacity X w)
      (m * (D.capacity X w + m * (l : ℝ) * A.rank)) := by
  have hm : ∀ x : ℝ, (m : ℝ) * x = ∑ _j ∈ Finset.range m, x := by simp
  constructor
  · rw [hm]
    exact Finset.sum_le_sum fun j _ => D.capacity_monotone X (le_add_of_nonneg_right (by positivity))
  · rw [hm]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← sub_le_iff_le_add']
    apply (D.capacity_sub_le X (le_add_of_nonneg_right (by positivity))).trans
    rw [add_sub_cancel_left]
    apply mul_le_mul _ _ (rk_nonneg _) (by positivity)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hj).le) l.coe_nonneg
    · exact (rk_mono le_top).trans (Sb.rk_top _).le

omit [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
lemma Swept.pot_est (hg : Swept t g n l w m) (hm : 0 < (m : ℝ)) {ε : ℝ}
    (he : n * (2 * (l : ℝ)) + m * (m * (l : ℝ)) ≤ (m : ℝ) * ε)
    (hb : B.Neutral) (X : B.Cut) (hc : ∀ i, B.Clear (C i)) :
    |(B.tensor g.aux).degree.capacity (g.lift n B X C) w -
      pot B X (fees n l B C) w| ≤ ε * B.rank := by
  obtain ⟨ha, hb'⟩ := abs_le.mp (hg.est hb X hc)
  obtain ⟨hl,hu⟩ := sweep_bounds (l := l) (w := w) (m := m) (B.tensor g.aux).degree
    (g.lift n B X C)
  rw [rank_tensor, hg.rank, mul_one] at hu
  obtain ⟨hl',hu'⟩ := sweep_bounds (l := l) (w := w) (m := m)
    (B.degree + (fees n l B C).charges) X
  have hr := mul_le_mul_of_nonneg_right he (show 0 ≤ B.rank from R.rank_nonneg _)
  unfold pot at *
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hm <;> linarith

/-- Mask with a discrete pressure comparison. -/
structure Candidate (M : Mask t w) (ε : ℝ) : Prop where
  neutral : M.aux.Neutral
  rank : M.aux.rank = 1
  core (a b : ℝ) : t.s.Core M.aux (M.seed a b)
  self (a : ℝ) : M.seed a a = ⊤
  split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    M.seed a b ⊓ M.seed b c = M.seed a c
  sharp {B : R.Bundle} (X : B.Cut) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ w) :
    (B.tensor M.aux).degree.capacity (M.input B X [⟨a,b,⊥⟩]) w ≤
      B.degree.capacity X (w - (b-a) + ε)
  est {B : R.Bundle} (hB : B.Neutral) (X : B.Cut)
      {I : List (MaskJob B)} (hI : MaskJob.ValidList I w) :
    |(B.tensor M.aux).degree.capacity (M.input B X I) w - MaskJob.pressure I X w| ≤
      ε * (1 + I.length) * B.rank

include h

lemma Swept.candidate (hg : Swept t g n l w m) (hm : 0 < (m : ℝ)) {ε : ℝ}
    (he : n * (2 * (l : ℝ)) + m * (m * (l : ℝ)) ≤ (m : ℝ) * ε)
    (hl : 0 < (l : ℝ)) (hn : n = ⌊w / (l : ℝ)⌋₊) (hle : (l : ℝ) ≤ ε) :
    Candidate (g.mask n l t w) ε where
  neutral := hg.neutral
  rank := hg.rank
  core a b := h.core_finset_inf (S := hits n l a b) hg.neutral (fun i _ => hg.core i)
  self := g.seed_self n l t
  split := g.seed_split n l t
  sharp {B} X {a b} ha hab hb := by
    let j : MaskJob B := ⟨a,b,⊥⟩
    have hi : MaskJob.ValidList [j] w := by
      refine ⟨?_,by simp⟩
      rintro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨ha,hab,hb,B.degree.bot⟩
    rw [← g.lift_eq n l hi t X]
    refine (hg.sharp X w a b ?_).trans (B.degree.capacity_monotone X ?_)
    · intro i h
      exact atPoint_eq (p := j) hi (by simp) h
    · linarith [(abs_le.mp (hits_error n l hl hn ha hab hb)).1]
  est {B} hB X {I} hI := by
    rw [← g.lift_eq n l hI t X]
    have hc := clear_sampled l hI (h.clear_top hB)
    apply (abs_sub_le ..).trans ((add_le_add (hg.pot_est hm he hB X hc)
      (pressure_error n l hI hl hn X)).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ B.rank from R.rank_nonneg _)
    rw [mul_add, mul_one, mul_comm ε]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity))

lemma HasSteps.exists_candidate (hs : HasSteps t) (hw : 0 ≤ w) {ε : ℝ} (he : 0 < ε) :
    ∃ M : Mask t w, Candidate M ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (4*w/ε) 1)
  have hm1 : 1 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hm0 : 0 < (m : ℝ) := zero_lt_one.trans hm1
  let l : ℝ≥0 := ⟨ε / 2 / m, by positivity⟩
  have hl : 0 < (l : ℝ) := div_pos (by positivity) hm0
  have hlm : (m : ℝ) * l = ε / 2 := mul_div_cancel₀ _ hm0.ne'
  obtain ⟨_,_,hj⟩ := hs l hl w hw m
  obtain ⟨_,hg⟩ := exists_swept h hj ⌊w / (l : ℝ)⌋₊
  refine ⟨_, hg.candidate h hm0 ?_ hl rfl ?_⟩
  · rw [hlm]
    linarith [(div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_left ..) hm),
      (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg hw hl.le))]
  · nlinarith

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mesh
