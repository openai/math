module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program.Small

/-!
# Gap closure

Passing to closure in fee distance preserves tensor defect zero.
No boundedness of presentations in this closure operation;
the Lipschitz constants for tensor are used separately in each factor.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program
open H.Row Mat

variable {A B : Slot} {a b : Gauge} {e : Env}
  {x x' x'' : Program e A} {y y' : Program e B}
  {r s : ℝ}

structure Near (a : Gauge) (r : ℝ) (x x' : Program e A) : Prop where
  left : x.PP a
  right : x'.PP a
  bound : fee a x x' + fee a x' x ≤ e.cash r

namespace Near

theorem fee_le (h : Near a r x x') : fee a x x' ≤ e.cash r :=
  (le_add_of_nonneg_right (fee_nonneg h.right h.left)).trans h.bound

theorem v_sub (h : Near a r x x') : x.v a - x'.v a ≤ e.cash r :=
  (sub_le_fee h.left h.right).trans h.fee_le

theorem mono (h : Near a r x x') (k : r ≤ s) : Near a s x x' :=
  ⟨h.left, h.right, h.bound.trans (e.cash_le.mpr k)⟩

theorem symm (h : Near a r x x') : Near a r x' x :=
  ⟨h.right, h.left, by rw [add_comm]; exact h.bound⟩

theorem refl (h : x.PP a) : Near a 0 x x := ⟨h, h, by simp⟩

theorem trans (h : Near a r x x') (k : Near a s x' x'') : Near a (r + s) x x'' := by
  refine ⟨h.left, k.right, ?_⟩
  apply le_trans (add_le_add (fee_triangle h.left h.right k.right)
    (fee_triangle k.right h.right h.left))
  rw [map_add]
  apply le_trans _ (add_le_add h.bound k.bound)
  exact le_of_eq (by abel)

theorem resize (h : Near a r x x') (k : e.GLe a b) :
    Near b ((e.tally b a.size).std * r) x x' := by
  refine ⟨h.left.mono k, h.right.mono k, ?_⟩
  rw [fee_resize h.left h.right k, fee_resize h.right h.left k, ← map_add, ← e.resize_cash]
  exact e.resize_mono a b h.bound

theorem push (h : Near a r x x') {f : Op B A} (hf : f.Surj) :
    Near a r (x.push f) (x'.push f) :=
  ⟨h.left.push hf, h.right.push hf, (add_le_add (fee_push_le h.left h.right hf)
    (fee_push_le h.right h.left hf)).trans h.bound⟩

theorem pull (h : Near a r x x') {f : Op A B} (hf : f.Inj) :
    Near a r (x.pull f) (x'.pull f) :=
  ⟨h.left.pull hf, h.right.pull hf, (add_le_add (fee_pull_le h.left h.right hf)
    (fee_pull_le h.right h.left hf)).trans h.bound⟩

theorem sum (h : Near a r x x') (k : Near a s y y') :
    Near a (r + s) (x.sum y) (x'.sum y') := by
  refine ⟨h.left.sum k.left, h.right.sum k.right, ?_⟩
  rw [fee_sum h.left h.right k.left k.right, fee_sum h.right h.left k.right k.left,
    add_add_add_comm, map_add]
  exact add_le_add h.bound k.bound

end Near

theorem near_ten (hy : y.PP b) (A : Slot) (a : Gauge) :
    ∃ c : ℝ, ∀ ⦃x x' : Program e A⦄ ⦃r⦄, Near a r x x' →
      Near (a * b) (c * r) (x.ten y) (x'.ten y) := by
  obtain ⟨D, -, h⟩ := exists_fee_ten_le hy A a
  refine ⟨e.mass b D, fun _ _ _ k => ⟨k.left.ten hy, k.right.ten hy, ?_⟩⟩
  apply le_trans (add_le_add (h k.left k.right) (h k.right k.left))
  rw [← map_add, ← e.weight_cash]
  exact e.weight_mono b D k.bound

theorem Small.thin (h : x.Small a) : x.Thin a :=
  ⟨h.pp, fun _ k => ⟨x, h, ((Near.refl h.pp).mono k.le).bound⟩⟩

namespace Thin
theorem pp (h : x.Thin a) : x.PP a := h.1

theorem approx (h : x.Thin a) (r) (hr : 0 < r) :
    ∃ x' : Program e A, x'.Small a ∧ Near a r x x' := by
  obtain ⟨_, k, t⟩ := h.2 r hr
  exact ⟨_, k, h.pp, k.pp, t⟩

theorem of_approx
    (h : ∀ r, 0 < r → ∃ x' : Program e A, x'.Small a ∧ Near a r x x') :
    x.Thin a := by
  refine ⟨(h 1 one_pos).choose_spec.2.left, fun r k => ?_⟩
  obtain ⟨_, k, t⟩ := h r k
  exact ⟨_, k, t.bound⟩

theorem closed
    (h : ∀ r, 0 < r → ∃ x' : Program e A, x'.Thin a ∧ Near a r x x') :
    x.Thin a := by
  refine of_approx fun _ k => ?_
  obtain ⟨_, h', t⟩ := h _ (half_pos k)
  obtain ⟨_, h'', u⟩ := h'.approx _ (half_pos k)
  exact ⟨_, h'', (t.trans u).mono (by simp)⟩

private theorem exists_eps (c : ℝ) {r} (hr : 0 < r) : ∃ s : ℝ, 0 < s ∧ c * s ≤ r := by
  obtain h | h := le_or_gt c 0
  · exact ⟨1, one_pos, by simpa using h.trans hr.le⟩
  · exact ⟨r/c, by positivity, by rw [mul_div_cancel₀ _ h.ne']⟩

theorem mono (h : x.Thin a) (k : e.GLe a b) : x.Thin b := by
  refine of_approx fun _ hr => ?_
  obtain ⟨s, hs, le⟩ := exists_eps (e.tally b a.size).std hr
  obtain ⟨_, h', t⟩ := h.approx s hs
  exact ⟨_, h'.mono k, (t.resize k).mono le⟩

theorem push (h : x.Thin a) {f : Op B A} (hf : f.Surj) : (x.push f).Thin a := by
  refine of_approx fun _ k => ?_
  obtain ⟨_, h', t⟩ := h.approx _ k
  exact ⟨_, h'.push hf, t.push hf⟩

theorem pull (h : x.Thin a) {f : Op A B} (hf : f.Inj) : (x.pull f).Thin a := by
  refine of_approx fun _ k => ?_
  obtain ⟨_, h', t⟩ := h.approx _ k
  exact ⟨_, h'.pull hf, t.pull hf⟩

theorem sum (h : x.Thin a) (k : y.Thin a) : (x.sum y).Thin a := by
  refine of_approx fun _ hr => ?_
  obtain ⟨_, h', t⟩ := h.approx _ (half_pos hr)
  obtain ⟨_, k', u⟩ := k.approx _ (half_pos hr)
  exact ⟨_, h'.sum k', (t.sum u).mono (by simp)⟩

theorem shift (hx : x.Thin a) (s) : (x.shift s).Thin a :=
  hx.push (e.lift ..).surj

theorem extend (hx : x.Thin a) (hy : y.Thin a) (f : Op B A) :
    (x.extend f y).Thin a := by
  rw [extend_eq]; exact (hx.sum hy).push ⟨_, cols_inr ..⟩

theorem cut (hx : x.Thin a) (hy : y.Thin a) (f : Op B A) :
    (x.cut f y).Thin a := by
  rw [cut_eq]; exact (hx.sum hy).pull ⟨_, fst_rows ..⟩

theorem sup (hx : x.Thin a) {w} (hw : Thin a w) : (x ⊔ w).Thin a := by
  simpa using hx.extend hw 1

theorem inf (hx : x.Thin a) {w} (hw : Thin a w) : (x ⊓ w).Thin a := by
  simpa using hx.cut hw 1

private theorem ten_closed (h : x.Thin a) (k : y.PP b)
    (hh : ∀ t : Program e A, t.Small a → (t.ten y).Thin (a * b)) :
    (x.ten y).Thin (a * b) := by
  obtain ⟨c, hc⟩ := near_ten k A a
  refine closed fun _ hr => ?_
  obtain ⟨s, hs, le⟩ := exists_eps c hr
  obtain ⟨_, h', t⟩ := h.approx s hs
  exact ⟨_, hh _ h', (hc t).mono le⟩

theorem ten (h : x.Thin a) (k : y.Thin b) : (x.ten y).Thin (a * b) := by
  refine ten_closed h k.pp fun t ht => ?_
  rw [mul_comm a b, ← ten_swap k.pp.rep ht.pp.rep]
  exact (ten_closed k ht.pp fun _ hu => (hu.ten ht).thin).push (BasisChange.perm _).surj

private theorem defect_closed (h : x.Thin a) (k : y.PP b)
    (hh : ∀ t : Program e A, t.Small a → defect a b t y = 0) :
    defect a b x y = 0 := by
  refine le_antisymm (Place.le_of_cash fun ε hε => ?_) (defect_nonneg h.pp k)
  obtain ⟨c, hc⟩ := near_ten k A a
  obtain ⟨s, hs, le⟩ := exists_eps (c + e.mass b B) hε
  obtain ⟨t, ht, p⟩ := h.approx s hs
  rw [← hh t ht, ← sub_le_iff_le_add']
  apply le_trans _ (e.cash_le.mpr le)
  rw [add_mul, map_add, ← e.weight_cash]
  apply le_trans _ (add_le_add (hc p).v_sub (e.weight_mono b B p.symm.v_sub))
  rw [defect, defect, map_sub]
  exact le_of_eq (by abel)

theorem defect_zero (h : x.Thin a) (k : y.Thin b) :
    defect a b x y = 0 := by
  refine defect_closed h k.pp fun t ht => ?_
  rw [defect_comm ht.pp k.pp]
  exact defect_closed k ht.pp fun _ hu => hu.defect_zero ht

end Thin

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program
