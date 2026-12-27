module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program.TensorSemantics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.PPVolume

/-!
# Tensoring by an atom

Tensor calculus on presentations. Exact through restriction.
Only lax through projection in general, but against an atom (generator)
it is exact, even semantically. This already gives some continuity
with either factor fixed.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program
open H.Row Mat

variable {A B C D : Slot} {a b : Gauge} {e : Env}
  {x : Program e A} {y : Program e B} {z : Program e C}

theorem Rep.pull (hx : x.Rep) {f : Op A B} (hf : f.Inj) : (x.pull f).Rep := by
  obtain ⟨_, _, _, hi, rfl⟩ := hx
  exact ⟨_, _, _, hi.mm hf, pull_pull ..⟩

theorem Rep.sum (hx : x.Rep) (hy : y.Rep) : (x.sum y).Rep := by
  obtain ⟨_, _, _, hi, rfl⟩ := hx
  obtain ⟨_, _, _, hj, rfl⟩ := hy
  rw [← pull_bidi, e.sum_gen]
  exact (Rep.gen _).pull (hi.bidi hj)

theorem ten_pull_left (hx : x.Rep) (hy : y.Rep) {f : Op A C} (hf : f.Inj) :
    (x.pull f).ten y = (x.ten y).pull (f ⍟ (1 : Op B B)) := by
  simpa using ten_pull hx hy hf .one

theorem ten_pull_right (hx : x.Rep) (hy : y.Rep) {f : Op B C} (hf : f.Inj) :
    x.ten (y.pull f) = (x.ten y).pull ((1 : Op A A) ⍟ f) := by
  simpa using ten_pull hx hy .one hf

theorem ten_sum (hx : x.Rep) (hy : y.Rep) (hz : z.Rep) :
    (x.sum y).ten z = ((x.ten z).sum (y.ten z)).push (BasisChange.distr A B C).mat := by
  have h : z.push 1 ≤ z := by simp
  apply le_antisymm
  · rw [push_change, ← push_le, le_sum, push_push, push_push,
      BasisChange.distr_inv, fst_rows, snd_rows]
    exact ⟨ten_carry hx hz (by simp) h, ten_carry hy hz (by simp) h⟩
  · rw [BasisChange.distr_mat, push_cols]
    exact sup_le (ten_carry (hx.sum hy) hz le_sup_left h)
      (ten_carry (hx.sum hy) hz le_sup_right h)

theorem ten_cut (hx : x.Rep) (hy : y.Rep) (hz : z.Rep) (f : Op B A) :
    (x.cut f y).ten z = (x.ten z).cut (f ⍟ (1 : Op C C)) (y.ten z) := by
  rw [cut_eq, ten_pull_left (hx.sum hy) hz ⟨_, fst_rows ..⟩, ten_sum hx hy hz,
    push_change, pull_pull, BasisChange.distr_rows, kron_one, ← cut_eq]

theorem ten_inf {w : Program e A} (hx : x.Rep) (hw : w.Rep) (hz : z.Rep) :
    (x ⊓ w).ten z = x.ten z ⊓ w.ten z := by
  simpa using ten_cut hx hw hz 1

theorem pull_kron_inl (x : Program e ((A + C) * D)) :
    x.pull (inl A C ℂ ⍟ (1 : Op D D)) =
      (x.push (BasisChange.distr A C D).inv).pull (inl (A * D) (C * D) ℂ) := by
  rw [← pull_change, pull_pull, BasisChange.distr_mat, cols_inl]

theorem cross_kron_inl (x : Program e ((A + C) * D)) (f : Op B A) :
    (x.pull (inl A C ℂ ⍟ (1 : Op D D))).push (f ⍟ (1 : Op D D)) =
      (x.push (f.bidi (1 : Op C C) ⍟ (1 : Op D D))).pull
        (inl B C ℂ ⍟ (1 : Op D D)) := by
  have k := BasisChange.distr_bidi f (1 : Op C C) (1 : Op D D)
  rw [kron_one] at k
  rw [pull_kron_inl, pull_kron_inl, cross_inl, push_push, push_push, ← k]
  simp

theorem gen_push_ten (G : e.Gen A) (H : e.Gen B) {f : Op C A} (hf : f.Surj) :
    (G.push hf).ten H = (G.ten H).push (hf.kron .one) := by
  simpa using G.ten_push H hf .one

theorem ten_push_le (hx : x.PP a) (hy : y.Rep) {f : Op C A} (hf : f.Surj) :
    (x.ten y).push (f ⍟ (1 : Op B B)) ≤ (x.push f).ten y :=
  ten_carry (hx.push hf).rep hy le_rfl (by simp)

theorem ten_push_atom (hx : x.PP a) (hy : y.Atom) {f : Op C A} (hf : f.Surj) :
    (x.push f).ten y = (x.ten y).push (f ⍟ (1 : Op B B)) := by
  obtain ⟨D, G, -, rfl⟩ := hx
  obtain ⟨H, rfl⟩ := hy
  rw [cross_inl, e.push_gen G (hf.bidi .one),
    ten_pull_left (.gen _) (.gen _) inj_inl,
    ten_pull_left (.gen _) (.gen _) inj_inl, ten_gen, ten_gen,
    cross_kron_inl, gen_push_ten, e.push_gen _ ((hf.bidi .one).kron .one)]

theorem value_ten (G : e.Gen A) (H : e.Gen B)
    (h : e.Fits a A) (k : e.Fits b B) :
    e.value (a * b) (G.ten H) =
      e.weight b B (e.value a G) + e.weight a A (e.value b H) := by
  simp only [RowData.value, e.law.ten, map_add, h.weight_tally, k.weight_tally,
    mul_comm b a]

/-- Tensor volume defect. The interchange theorem says this vanishes
on nice pairs. -/
@[expose] def defect (a b : Gauge) (x : Program e A) (y : Program e B) :=
  (x.ten y).v (a * b) - (e.weight b B (x.v a) + e.weight a A (y.v b))

theorem defect_zero_iff :
    defect a b x y = 0 ↔ (x.ten y).v (a * b) = e.weight b B (x.v a) + e.weight a A (y.v b) :=
  sub_eq_zero

theorem defect_comm (hx : x.PP a) (hy : y.PP b) :
    defect a b x y = defect b a y x := by
  rw [defect, defect, mul_comm b a, ← ten_swap hx.rep hy.rep, v_perm (hx.ten hy), add_comm]

theorem defect_atom (hx : x.PP a) (hy : y.Atom) (k : e.Fits b B) :
    defect a b x y = 0 := by
  obtain ⟨D, G, h, rfl⟩ := hx
  obtain ⟨H, rfl⟩ := hy
  have s := (OPair.inl (A:=A) (B:=D)).kron_right B
  rw [defect_zero_iff, v_present G h, v_gen H k,
    ten_pull_left (.gen _) (.gen _) inj_inl, ten_gen,
    v_present_orth _ (h.mul k) s, ← gen_push_ten G H surj_snd,
    value_ten _ _ h k, value_ten _ _ h.right k,
    map_sub, h.left.weight_add h.right]
  abel

variable {w : Program e A}

theorem fee_ten_of_defect (hx : x.PP a) (hw : w.PP a) (hy : y.PP b)
    (h : defect a b x y = 0) (k : defect a b (x ⊓ w) y = 0) :
    fee (a * b) (x.ten y) (w.ten y) = e.weight b B (fee a x w) := by
  rw [fee_inf (hx.ten hy) (hw.ten hy), ← ten_inf hx.rep hw.rep hy.rep,
    defect_zero_iff.mp h, defect_zero_iff.mp k, fee_inf hx hw, map_sub,
    add_sub_add_right_eq_sub]

theorem fee_ten_atom (hx : x.PP a) (hw : w.PP a) (hy : y.Atom) (k : e.Fits b B) :
    fee (a * b) (x.ten y) (w.ten y) = e.weight b B (fee a x w) :=
  fee_ten_of_defect hx hw (hy.pp k) (defect_atom hx hy k) (defect_atom (hx.inf hw) hy k)

theorem fee_ten_swap (hx : x.PP a) (hy : y.PP b) (hw : w.PP a)
    {z : Program e B} (hz : z.PP b) :
    fee (a * b) (x.ten y) (w.ten z) = fee (b * a) (y.ten x) (z.ten w) := by
  rw [← ten_swap hx.rep hy.rep, ← ten_swap hw.rep hz.rep, mul_comm b a]
  exact (fee_change (hx.ten hy) (hw.ten hz) (.perm _)).symm

/-- Separate Lipschitz estimate. Constant from size of one presentation. -/
theorem exists_fee_ten_le (hy : y.PP b) (A : Slot) (a : Gauge) :
    ∃ D, e.Fits b D ∧ ∀ ⦃x w : Program e A⦄, x.PP a → w.PP a →
      fee (a * b) (x.ten y) (w.ten y) ≤ e.weight b D (fee a x w) := by
  obtain ⟨C, G, k, rfl⟩ := hy
  refine ⟨_, k, fun x w hx hw => ?_⟩
  rw [ten_pull_right hx.rep (.gen _) inj_inl, ten_pull_right hw.rep (.gen _) inj_inl,
    ← fee_ten_atom hx hw (.gen G) k]
  exact fee_pull_le (hx.ten (.gen _ k)) (hw.ten (.gen _ k)) (.kron .one inj_inl)

theorem Same.ten_left (h : Same a x w) (hy : y.PP b) :
    Same (a * b) (x.ten y) (w.ten y) := by
  obtain ⟨D, -, k⟩ := exists_fee_ten_le hy A a
  apply Same.mk_le (h.left.ten hy) (h.right.ten hy)
  · simpa [h.lr] using k h.left h.right
  · simpa [h.rl] using k h.right h.left

theorem Same.ten_right (h : Same a x w) (hy : y.PP b) :
    Same (b * a) (y.ten x) (y.ten w) := by
  rw [mul_comm b a, ← ten_swap h.left.rep hy.rep, ← ten_swap h.right.rep hy.rep]
  exact (h.ten_left hy).push (BasisChange.perm _).surj

theorem Same.ten {z : Program e B} (h : Same a x w) (k : Same b y z) :
    Same (a * b) (x.ten y) (w.ten z) :=
  (h.ten_left k.left).trans (k.ten_right h.right)

theorem ten_change_left (hx : x.Rep) (hy : y.Rep) (u : BasisChange C A) :
    (x.push u.mat).ten y = (x.ten y).push (u.kron (.refl B)).mat := by
  simpa using ten_change hx hy u (.refl B)

theorem ten_change_right (hx : x.Rep) (hy : y.Rep) (u : BasisChange C B) :
    x.ten (y.push u.mat) = (x.ten y).push ((BasisChange.refl A).kron u).mat := by
  simpa using ten_change hx hy (.refl A) u

theorem defect_change (hx : x.PP a) (hy : y.PP b) (u : BasisChange C A) :
    defect a b (x.push u.mat) y = defect a b x y := by
  have wt : e.weight a C = e.weight a A := by simp [Place.weight, u.dim]
  rw [defect, defect, wt, ten_change_left hx.rep hy.rep, v_change hx, v_change (hx.ten hy),
    BasisChange.kron_mat, BasisChange.refl_mat, e.jac_kron u.surj .one, e.jac_one, mul_zero,
    add_zero, map_add, hy.fits.weight_tally, mul_comm b a]
  abel

private theorem defect_inl {x : Program e (C + D)} (hx : x.PP a) (hy : y.PP b) :
    defect a b (x.pull (inl C D ℂ)) y + defect a b (x.push (snd C D ℂ)) y
      - defect a b x y =
    ((x.push (snd C D ℂ)).ten y).v (a * b) -
      ((x.ten y).push (snd C D ℂ ⍟ (1 : Op B B))).v (a * b) := by
  rw [defect, defect, defect, ten_pull_left hx.rep hy.rep inj_inl,
    ← OPair.inl.grade hx, ← (OPair.inl.kron_right B).grade (hx.ten hy),
    hx.fits.left.weight_add hx.fits.right, map_add]
  abel

theorem defect_split (hx : x.PP a) (hy : y.PP b)
    {i : Op A C} {p : Op D A} (s : Splits i p) :
    defect a b (x.pull i) y + defect a b (x.push p) y - defect a b x y =
    ((x.push p).ten y).v (a * b) -
      ((x.ten y).push (p ⍟ (1 : Op B B))).v (a * b) := by
  obtain ⟨u, rfl, rfl⟩ := s
  have h := defect_inl (hx.push u.symm.surj) hy
  rw [defect_change hx hy, ten_change_left hx.rep hy.rep] at h
  rw [← pull_pull, pull_change]
  simpa [kron_mm] using h

theorem atom_defect (hx : x.Atom) (h : e.Fits a A) (hy : y.PP b) :
    defect a b x y = 0 := by
  rw [defect_comm (hx.pp h) hy, defect_atom hy hx h]

theorem defect_pull_atom (hx : x.Atom) (h : e.Fits a A) (hy : y.PP b)
    {i : Op A C} {p : Op D A} (s : Splits i p) :
    defect a b (x.pull i) y =
    ((x.push p).ten y).v (a * b) - ((x.ten y).push (p ⍟ (1 : Op B B))).v (a * b) := by
  rw [← defect_split (hx.pp h) hy s, atom_defect hx h hy,
    atom_defect (hx.push s.surj) (h.surj s.surj) hy, add_zero, sub_zero]

theorem defect_nonneg (hx : x.PP a) (hy : y.PP b) : 0 ≤ defect a b x y := by
  obtain ⟨_, G, h, rfl⟩ := hx
  rw [defect_pull_atom (.gen G) h hy .inl_snd, sub_nonneg]
  have p := PP.gen G h
  exact v_mono ((p.ten hy).push (surj_snd.kron .one)) ((p.push surj_snd).ten hy)
    (ten_push_le p hy.rep surj_snd)

theorem same_ten_push (hx : x.PP a) (hy : y.PP b)
    {i : Op A C} {p : Op D A} (s : Splits i p)
    (h : defect a b (x.pull i) y = 0) (k : defect a b (x.push p) y = 0) :
    Same (a * b) ((x.push p).ten y) ((x.ten y).push (p ⍟ (1 : Op B B))) := by
  apply Same.mk_le ((hx.push s.surj).ten hy) ((hx.ten hy).push (s.surj.kron .one))
  · rw [fee_eq (ten_push_le hx hy.rep s.surj), ← defect_split hx hy s, h, k,
      add_zero, sub_nonpos]
    exact defect_nonneg hx hy
  · exact (fee_eq_zero (ten_push_le hx hy.rep s.surj)).le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program
