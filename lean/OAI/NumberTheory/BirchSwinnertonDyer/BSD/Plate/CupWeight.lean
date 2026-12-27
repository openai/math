module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MProducts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.TensorOps

/-!
# Weight rules and degree bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M

variable {X Y : Obj} {S : QP ℚ} {a b k : ℤ}

lemma scaleW_against (x : M X point) (Y) (r) :
    (x.against Y).scaleW r = (x.scaleW r).against Y := by
  rw [against, (Dia.pr₂ _ Y).pure_m.weight.scaleW_pre,scaleW_wr]
  rfl

lemma wt_against (x : M X point) (Y) (b) :
    (x.against Y).wt b = (x.wt b).against Y :=
  scaleW_against ..

lemma scaleW_act (t : X.Land S) (x) (r) :
    (t.act x).scaleW r = t.act (x.scaleW r) := by
  rw [t.act_eq, t.graph.pure_m.weight.scaleW_comp, scaleW_against]
  rfl

lemma wt_act (t : X.Land S) (x) (b) :
    (t.act x).wt b = t.act (x.wt b) :=
  scaleW_act ..

lemma scaleW_mult (x : M (Dia.of S) point) (r) :
    x.mult.scaleW r = (x.scaleW r).mult :=
  scaleW_act ..

lemma wt_mult (x : M (Dia.of S) point) (b) :
    x.mult.wt b = (x.wt b).mult :=
  scaleW_mult ..

lemma Deg.wt_cross {x : M X point} (hx : x.Wt b) (y : M Y point) (j) :
    (x.cross y).wt j = x.cross (y.wt (j-b)) :=
  (hx.against Y).wt_comp ..

lemma Deg.wt_cross' {y : M Y point} (hy : y.Wt b) (x : M X point) (j) :
    (x.cross y).wt j = (x.wt (j-b)).cross y := by
  rw [M.cross,hy.wt_pre,wt_against]
  rfl

lemma Deg.wt_cup {x : M (Dia.of S) point} (hx : x.Wt b) (y) (j) :
    (x.cup y).wt j = x.cup (y.wt (j-b)) :=
  hx.mult.wt_comp ..

lemma Deg.wt_cup' {y : M (Dia.of S) point} (hy : y.Wt b) (x : M (Dia.of S) point) (j) :
    (x.cup y).wt j = (x.wt (j-b)).cup y := by
  rw [M.cup,hy.wt_pre,wt_mult]
  rfl

lemma wt_cup (x y : M (Dia.of S) point) (s : Finset ℤ)
    (h : ∀ b, x.wt b ≠ 0 → b ∈ s) (j) :
    (x.cup y).wt j = ∑ b ∈ s, (x.wt b).cup (y.wt (j-b)) := by
  conv_lhs => rw [← sum_wt x s h,sum_cup,wt_sum]
  exact Finset.sum_congr rfl (fun b _ => (weight_wt x b).wt_cup y j)

lemma Deg.pull_wt {f : M X Y} (hf : f.KDeg k) (b) {y} {i} (hy : Y.BQ.Deg i y) :
    (f.wt b).pull y = X.BQ.part (i+(2*b-k)) (f.pull y) := by
  induction hf using Deg.induction with
  | zero => simp
  | add _ _ _ _ h k => simp [h,k]
  | pure c d _ hf h =>
    have : 2*d-c=k := h
    rw [hf.weight.wt_if, (hf.pull_deg hy).part]

    by_cases e : b=d
    · rw [_root_.ite_eq_left e, _root_.ite_eq_left (by omega)]
    · rw [_root_.ite_eq_right e, _root_.ite_eq_right (by omega),pull_zero]
      rfl

lemma Deg.eval_wt {x : M X point} (hx : x.KDeg k) (b) :
    (x.wt b).eval = X.BQ.part (2*b-k) x.eval := by
  simpa only [eval,zero_add] using hx.pull_wt b (QP.deg_bqOne _)

/-! ## Bounds -/

theorem Deg.zero_of_low {f : M X Y} (hf : f.Co a) {m n : ℤ}
    (hx : X.BQ.GE m) (hy : Y.BQ.LE n) (h : n+a < m) : f = 0 := by
  induction hf using Deg.induction with
  | zero => rfl
  | add _ _ _ _ h k => rw [h,k,add_zero]
  | pure c _ _ hf hc =>
    have : c=a := hc
    apply hf.zero_of_vanish
    intro i hi
    have : i ≤ n := le_of_not_gt (fun k => hi (hy k))
    exact ⟨hx (by omega), hx (by omega)⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.BQ_GE (S : QP ℚ) : S.BQ.GE 0 :=
  Sing.Betti_GE (S.pt archQ) ℚ

lemma Deg.zero_of_neg {x : M (Dia.of S) point} (hx : x.Co a) (h : a < 0) : x = 0 :=
  hx.zero_of_low S.BQ_GE QP.single_trivialBQ.le (by omega)

lemma Deg.zero_of_pos {x : M X point} (hx : x.Co a) {n} (hn : X.BQ.LE n)
    (h : n+1 < a) : x = 0 :=
  hx.zero_of_high hn QP.single_trivialBQ.ge (by omega)


/-- Co-degree lower bound grading. -/
def Scale.ge : Scale ℤ where
  atGrade a _ i := i ≤ a
  zero := le_rfl
  add := add_le_add

abbrev CoGE (f : M X Y) (n : ℤ) : Prop := f.Deg .ge n

lemma Deg.coGE {f : M X Y} (hf : f.Co a) {b} (h : b ≤ a) : f.CoGE b :=
  hf.also (by rintro _ _ rfl; exact h)

lemma Deg.coGE_k {f : M X Y} (hf : f.KDeg k) {a}
    (h : ∀ b, 2*b-k < a → f.wt b = 0) : f.CoGE a := by
  apply deg_iff_wt.mpr
  intro b
  rcases lt_or_ge (2*b-k) a with e|e
  · rw [h b e]; exact .zero
  · exact (hf.wt_pure b).co.coGE e

lemma Deg.zero_of_ge {f : M X Y} (hf : f.CoGE a) {m n : ℤ}
    (hx : X.BQ.LE m) (hy : Y.BQ.GE n) (h : m+1 < n+a) : f = 0 := by
  induction hf using Deg.induction with
  | zero => rfl
  | add _ _ _ _ h k => rw [h,k,add_zero]
  | pure c _ _ hf hc =>
    have : a ≤ c := hc
    exact hf.co.zero_of_high hx hy (by omega)

/-- Nilpotence criterion for positive operators. -/
theorem Deg.nilpotent_of_bounded {f : M X X} (hf : f.CoGE 1) {m n}
    (h : X.BQ.GE m) (k : X.BQ.LE n) : IsNilpotent f := by
  obtain ⟨t,ht⟩ := exists_nat_gt (n+1-m)
  exact ⟨t,(hf.pow t).zero_of_ge k h (by simpa using (by omega : n+1 < m+t))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M
