module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Election.Concentrate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Cyl.Tensorization

/-!
# Retained cuts: lattice and cylinder closure
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace Election

section Penalty

/-! The two-reference penalty singles out either the meet or
the join, depending on the price. -/

variable {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]

private theorem pair (a b c : L) :
    size (c ⊓ a) + size (c ⊓ b) ≤ size (c ⊓ (a ⊓ b)) + size (c ⊓ (a ⊔ b)) := by
  rw [← size_inf_add_size_sup]
  exact add_le_add
    (size_mono (le_inf (le_trans inf_le_left inf_le_left) (inf_le_inf inf_le_right inf_le_right)))
    (size_mono (sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)))

def Penalizes (a b z : L) (s : ℝ) : Prop :=
  ∀ c : L, dist c z +
    (2 * size (c ⊓ a) + 2 * size (c ⊓ b) - s * size c) ≤
    2 * size (z ⊓ a) + 2 * size (z ⊓ b) - s * size z

theorem penalizes_inf (a b : L) : Penalizes a b (a ⊓ b) 3 := by
  intro c
  rw [LengthLattice.dist_eq, inf_of_le_left (inf_le_left (a := a) (b := b)),
    inf_of_le_left (inf_le_right (a := a) (b := b))]
  linarith only [pair a b c, size_mono (show c ⊓ (a ⊔ b) ≤ c from inf_le_left),
    size_inf_add_size_sup c (a ⊓ b)]

theorem penalizes_sup (a b : L) : Penalizes a b (a ⊔ b) 1 := by
  intro c
  rw [LengthLattice.dist_eq, inf_of_le_right (le_sup_left (a := a) (b := b)),
    inf_of_le_right (le_sup_right (a := a) (b := b))]
  linarith only [pair a b c, size_mono (show c ⊓ (a ⊓ b) ≤ a ⊓ b from inf_le_right),
    size_inf_add_size_sup c (a ⊔ b), size_inf_add_size_sup a b]

open scoped NNReal

theorem Penalizes.bound {a b z : L} {s : ℝ} (h : Penalizes a b z s)
    (d : Degree L) (hz : d.Rat z) (nonpos : ∀ x, d x ≤ 0)
    (w : ℝ≥0) {c}
    (win : (d.tilt [(a,2*w),(b,2*w)]).Wins (w * s) c) :
    w * dist c z ≤ -d.val z := by
  have hc := (Degree.tilt_rat ..).mp win.rat
  have k := (Degree.le_call (hz.tilt _) _).trans win.2.ge
  rw [Degree.tilt_val _ _ hz, Degree.tilt_val _ _ hc] at k
  simp only [Tilt.score_cons, Tilt.score_nil, NNReal.coe_mul, NNReal.coe_ofNat] at k
  linarith only [k, hc.ge_iff.mp (nonpos c), mul_le_mul_of_nonneg_left (h c) w.coe_nonneg]

end Penalty

namespace Setup

variable (P : Setup) {X Y : P.R}

def keep (X : P.R) : Set (P.LC X) := closure (Set.range Req.cut)

theorem closed (X : P.R) : IsClosed (P.keep X) := isClosed_closure

theorem keep_cut (i : Req P X) : i.cut ∈ P.keep X := subset_closure ⟨_,rfl⟩

theorem of_closed {a : P.LC X} (ha : a ∈ P.keep X) {q : P.LC X → Prop}
    (closed : IsClosed {b | q b}) (h : ∀ i : Req P X, q i.cut) : q a :=
  closure_minimal (Set.range_subset_iff.mpr h) closed ha

theorem of_closed₂ {a : P.LC X} {b : P.LC Y} (ha : a ∈ P.keep X) (hb : b ∈ P.keep Y)
    {q : P.LC X → P.LC Y → Prop}
    (closed : IsClosed {p : P.LC X × P.LC Y | q p.1 p.2})
    (h : ∀ (i : Req P X) (j : Req P Y), q i.cut j.cut) : q a b :=
  P.of_closed ha (q := (q · b)) (closed.preimage (continuous_id.prodMk continuous_const))
    (fun i ↦ P.of_closed hb (q := q i.cut)
      (closed.preimage (continuous_const.prodMk continuous_id)) (h i))

theorem keep_free {a : P.LC X} (ha : a ∈ P.keep X) : P.Free a :=
  P.of_closed ha (P.orth_closed ..) (fun i ↦ P.free i.key)

theorem keep_gap {a : P.LC X} {b : P.LC Y} (ha : a ∈ P.keep X) (hb : b ∈ P.keep Y) :
    P.gap a b = 0 :=
  P.of_closed ha (q := fun z ↦ P.gap z b = 0)
    (isClosed_eq (P.gap_cont ..) continuous_const)
    (fun i ↦ (P.gap_comm ..).trans (P.keep_free hb i.key trivial))

/-- Rational target of a two-reference penalty is retained. -/
theorem keep_penalty (a b : Aim P X) {z : P.LC X} {s}
    (h : Penalizes a.cut b.cut z s) (hz : (P.δ (P.base X)).Rat z) :
    z ∈ P.keep X := by
  rw [keep, Metric.mem_closure_iff]
  intro ε he
  obtain ⟨w,u⟩ := exists_gt (max 0 (- (P.δ (P.base X)).val z / ε))
  obtain ⟨hw,k⟩ := max_lt_iff.mp u
  let w' : NNReal := ⟨w,hw.le⟩
  have win := Req.form_wins (P.base X) [(a, 2*w'), (b, 2*w')] (w * s)
  have le := h.bound _ hz (P.neutral X) w' win
  exact ⟨_, ⟨_,rfl⟩, (dist_comm ..).trans_lt
    ((mul_lt_mul_iff_right₀ hw).mp (le.trans_lt ((div_lt_iff₀ he).mp k)))⟩

theorem keep_aim (a : Aim P X) {x : P.Mark X} (ha : (P.δ x).Rat a.cut) :
    a.cut ∈ P.keep X :=
  P.keep_penalty a a (s := 3) (by simpa only [inf_idem] using penalizes_inf a.cut a.cut)
    (P.δ_rat x _ ha)

theorem keep_old {x : P.Mark X} {a} (ha : (P.d x).Rat a) :
    P.old a ∈ P.keep X := by
  rw [← Aim.cut_old]
  apply P.keep_aim _ (x := x)
  rw [Aim.cut_old]
  exact P.old_rat ha

theorem keep_inf {a b : P.LC X} (ha : a ∈ P.keep X) (hb : b ∈ P.keep X) :
    a ⊓ b ∈ P.keep X :=
  P.of_closed₂ ha hb (q := fun a b ↦ a ⊓ b ∈ P.keep X)
    ((P.closed X).preimage (continuous_fst.inf continuous_snd))
    (fun i j ↦ P.keep_penalty (.direct i) (.direct j) (penalizes_inf _ _)
      ((i.rat _).inf (j.rat _)))

theorem keep_sup {a b : P.LC X} (ha : a ∈ P.keep X) (hb : b ∈ P.keep X) :
    a ⊔ b ∈ P.keep X :=
  P.of_closed₂ ha hb (q := fun a b ↦ a ⊔ b ∈ P.keep X)
    ((P.closed X).preimage (continuous_fst.sup continuous_snd))
    (fun i j ↦ P.keep_penalty (.direct i) (.direct j) (penalizes_sup _ _)
      ((i.rat _).sup (j.rat _)))

theorem rat_sum (x : P.Mark X) (y : P.Mark Y) (a : P.LC X) (b : P.LC Y) :
    (P.δ (P.D.add x y)).Rat (sumCut P.J a b) ↔ (P.δ x).Rat a ∧ (P.δ y).Rat b := by
  rw [Degree.Rat, δ, P.system.sum, WithBot.add_ne_bot]
  rfl

theorem rat_graph (f : X ⟶ Y) (z) :
    (P.δ z).Rat (graphCut P.J (P.J.map f)) := by
  rw [← P.old_graph]
  exact P.δ_rat _ _ (P.old_rat (P.ready.graph f))

theorem rat_pull (f : X ⟶ Y) (x : P.Mark X) (y : P.Mark Y) {b} (hb : (P.δ y).Rat b) :
    (P.δ x).Rat (b.pull (P.J.map f)) := by
  refine ((P.rat_sum x y _ ⊤).mp ?_).1
  rw [graph_pull]
  exact ((P.rat_sum ..).mpr ⟨(P.δ x).rat_bot, (P.δ y).rat_top⟩).sup
    ((P.rat_graph f _).inf ((P.rat_sum ..).mpr ⟨(P.δ x).rat_top, hb⟩))

theorem keep_pull (f : X ⟶ Y) {b} (hb : b ∈ P.keep Y) :
    b.pull (P.J.map f) ∈ P.keep X := by
  refine P.of_closed hb (q := fun b ↦ b.pull (P.J.map f) ∈ P.keep X)
    ((P.closed X).preimage (continuous_pull _)) (fun i ↦ ?_)
  rw [← Aim.cut_pull]
  apply P.keep_aim _ (x := P.base X)
  rw [Aim.cut_pull]
  exact P.rat_pull f _ (P.base Y) (i.rat _)

theorem keep_left (Y : P.R) {a} (ha : a ∈ P.keep X) :
    P.cyl.left Y a ∈ P.keep _ := by
  refine P.of_closed ha (q := fun a ↦ P.cyl.left Y a ∈ P.keep _)
    ((P.closed _).preimage (P.left_cont X Y)) (fun i ↦ ?_)
  rw [← Aim.cut_left]
  apply P.keep_aim _ (x := P.mul (P.base X) (P.base Y))
  rw [Aim.cut_left]
  exact Degree.rat_of_le (P.δ_left _ _ (i.rat _))

/-- The generator closure passes the tensorization test. -/
theorem retains : P.cyl.Retains P.keep where
  closed := P.closed
  bot X := by simpa [old] using! P.keep_old (P.d (P.base X)).rat_bot
  top X := by simpa [old] using! P.keep_old (P.d (P.base X)).rat_top
  sup := P.keep_sup
  inf := P.keep_inf
  pull := P.keep_pull
  left := P.keep_left
  len_unit := (P.len_J _).trans P.unit
  size_rect ha hb := sub_eq_zero.mp (P.keep_gap ha hb)

end Setup
end Election
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
