module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program.Tagged
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Vessel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Finite energy and warm presentations

Before setting up any metric, study the equivalence relation of having
finite energy displacement. This allows passing freely between gauges
(upward), forming direct sums, tensor products etc.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program

open H.Row Mat MeasureTheory

variable {A B : Slot} {e : Env} {a b : Gauge}
  {x x' x'' : Program e A} {y y' : Program e B}

namespace Affordable

theorem finite (h : Affordable a x x') (hx : x.PP a) (hy : x'.PP a) :
    (fee a x x').Finite := by
  obtain ⟨_, -, k⟩ := h
  exact Place.Z.finite_of_mem Place.Z.finite_zero Place.Z.finite_cash
    (fee_nonneg hx hy) (by simpa using k 0 le_rfl)

theorem of_le (hy : x'.PP a) (h : x ≤ x') : Affordable a x x' :=
  ⟨fun _ => 0, integrable_zero .., fun _ ht => by
    rw [map_zero, fee_eq_zero]
    exact h.trans (by simpa using hy.mono_shift ht)⟩

theorem shifts (hx : x.PP a) (r s) : Affordable a (x.shift r) (x.shift s) := by
  rcases le_total r s with h | h
  · exact of_le (hx.shift _) (hx.mono_shift h)
  let f := (Set.Icc 0 (r-s)).indicator (fun _ => e.mass a A * r - e.mass a A * s)
  refine ⟨f, Integrable.integrableOn ((integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by simp))), fun t ht => ?_⟩
  rw [shift_add]
  dsimp [f]
  by_cases k : t ∈ Set.Icc 0 (r-s)
  · rw [Set.indicator_of_mem k]
    refine (fee_anti (hx.shift _) (hx.shift s) (hx.shift _)
      (hx.mono_shift (le_add_of_nonneg_left ht))).trans ?_
    rw [fee_eq (hx.mono_shift h), v_shift hx, v_shift hx, map_sub, add_sub_add_left_eq_sub]
  · rw [Set.indicator_of_notMem k, map_zero, fee_eq_zero (hx.mono_shift _)]
    exact (sub_le_iff_le_add).mp (le_of_not_ge fun z => k ⟨ht, z⟩)

theorem trans (hx : x.PP a) (hy : x'.PP a) (hz : x''.PP a)
    (h : Affordable a x x') (k : Affordable a x' x'') :
    Affordable a x x'' := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, k⟩ := k
  refine ⟨fun t => (f + g) (1/2 * t),
    (integrableOn_Ioi_comp_mul_left_iff _ _ (by norm_num)).mpr (by simpa using hf.add hg),
    fun t ht => ?_⟩
  let s := 1/2 * t
  have hs : 0 ≤ s := by unfold s; positivity
  apply le_trans (fee_triangle hx (hy.shift s) (hz.shift t))
  simp only [Pi.add_apply, map_add]
  apply add_le_add (h s hs)
  simpa only [← fee_shift hy (hz.shift s) s, shift_add, show s + s=t by unfold s; ring]
    using k s hs

theorem resize (hx : x.PP a) (hy : x'.PP a)
    (h : Affordable a x x') (k : e.GLe a b) : Affordable b x x' := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨_, Integrable.const_mul hf (e.tally b a.size).std, fun t ht => ?_⟩
  simpa [fee_resize hx (hy.shift t) k, e.resize_cash] using e.resize_mono a b (h t ht)

theorem push (hx : x.PP a) (hy : x'.PP a)
    (h : Affordable a x x') {f : Op B A} (hf : f.Surj) :
    Affordable a (x.push f) (x'.push f) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, fun t ht => by
    rw [shift_push]; exact (fee_push_le hx (hy.shift t) hf).trans (h t ht)⟩

theorem pull (hx : x.PP a) (hy : x'.PP a)
    (h : Affordable a x x') {f : Op A B} (hf : f.Inj) :
    Affordable a (x.pull f) (x'.pull f) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, fun t ht => by
    rw [shift_pull]; exact (fee_pull_le hx (hy.shift t) hf).trans (h t ht)⟩

theorem sum (hx : x.PP a) (hx' : x'.PP a) (hy : y.PP a) (hy' : y'.PP a)
    (h : Affordable a x x') (k : Affordable a y y') :
    Affordable a (x.sum y) (x'.sum y') := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, k⟩ := k
  refine ⟨_, hf.add hg, fun t ht => ?_⟩
  rw [shift_sum, fee_sum hx (hx'.shift t) hy (hy'.shift t), Pi.add_apply, map_add]
  exact add_le_add (h t ht) (k t ht)

theorem ten_left (hx : x.PP a) (hx' : x'.PP a) (hy : y.PP b)
    (h : Affordable a x x') :
    Affordable (a * b) (x.ten y) (x'.ten y) := by
  obtain ⟨D, -, k⟩ := exists_fee_ten_le hy A a
  obtain ⟨_, hf, h⟩ := h
  refine ⟨_, Integrable.const_mul hf (e.mass b D), fun t ht => ?_⟩
  rw [← shift_ten hx'.rep hy.rep]
  simpa [e.weight_cash] using (k hx (hx'.shift t)).trans (e.weight_mono b D (h t ht))

end Affordable

/-- Same finite-energy component. -/
structure Fellow (a : Gauge) (x x' : Program e A) : Prop where
  left : x.PP a
  right : x'.PP a
  lr : Affordable a x x'
  rl : Affordable a x' x

namespace Fellow

theorem refl (h : x.PP a) : Fellow a x x := ⟨h, h, .of_le h le_rfl, .of_le h le_rfl⟩

@[symm] theorem symm (h : Fellow a x x') : Fellow a x' x := ⟨h.right, h.left, h.rl, h.lr⟩

theorem trans (h : Fellow a x x') (k : Fellow a x' x'') : Fellow a x x'' :=
  ⟨h.left, k.right, .trans h.left h.right k.right h.lr k.lr,
    .trans k.right k.left h.left k.rl h.rl⟩

theorem finite_sub (h : Fellow a x x') : (x.v a - x'.v a).Finite := by
  rw [← fee_sub]
  exact (h.lr.finite h.left h.right).sub (h.rl.finite h.right h.left)

theorem mono (h : Fellow a x x') (k : e.GLe a b) : Fellow b x x' :=
  ⟨h.left.mono k, h.right.mono k, .resize h.left h.right h.lr k, .resize h.right h.left h.rl k⟩

theorem push (h : Fellow a x x') {f : Op B A} (hf : f.Surj) :
    Fellow a (x.push f) (x'.push f) :=
  ⟨h.left.push hf, h.right.push hf,
    .push h.left h.right h.lr hf, .push h.right h.left h.rl hf⟩

theorem pull (h : Fellow a x x') {f : Op A B} (hf : f.Inj) :
    Fellow a (x.pull f) (x'.pull f) :=
  ⟨h.left.pull hf, h.right.pull hf,
    .pull h.left h.right h.lr hf, .pull h.right h.left h.rl hf⟩

theorem shift (h : x.PP a) (s) : Fellow a (x.shift s) x :=
  ⟨h.shift s, h, by simpa using Affordable.shifts h s 0, by simpa using Affordable.shifts h 0 s⟩

theorem sum (h : Fellow a x x') (k : Fellow a y y') : Fellow a (x.sum y) (x'.sum y') :=
  ⟨h.left.sum k.left, h.right.sum k.right, .sum h.left h.right k.left k.right h.lr k.lr,
    .sum h.right h.left k.right k.left h.rl k.rl⟩

theorem extend (h : Fellow a x x') (k : Fellow a y y') (f : Op B A) :
    Fellow a (x.extend f y) (x'.extend f y') := by
  rw [extend_eq, extend_eq]
  exact (h.sum k).push ⟨_, cols_inr ..⟩

theorem cut (h : Fellow a x x') (k : Fellow a y y') (f : Op B A) :
    Fellow a (x.cut f y) (x'.cut f y') := by
  rw [cut_eq, cut_eq]
  exact (h.sum k).pull ⟨_, fst_rows ..⟩

theorem ten_left (h : Fellow a x x') (k : y.PP b) :
    Fellow (a * b) (x.ten y) (x'.ten y) :=
  ⟨h.left.ten k, h.right.ten k, .ten_left h.left h.right k h.lr,
    .ten_left h.right h.left k h.rl⟩

theorem ten (h : Fellow a x x') (k : Fellow b y y') :
    Fellow (a * b) (x.ten y) (x'.ten y') := by
  apply (h.ten_left k.left).trans
  rw [mul_comm a b, ← ten_swap k.left.rep h.right.rep, ← ten_swap k.right.rep h.right.rep]
  exact (k.ten_left h.right).push (BasisChange.perm _).surj

end Fellow

theorem Affordable.of_fee_zero (hx : x.PP a) (hy : x'.PP a) (h : fee a x x' = 0) :
    Affordable a x x' := by
  refine ⟨fun _ => 0, integrable_zero .., fun t ht => ?_⟩
  rw [map_zero, ← h]
  exact fee_anti hx hy (hy.shift t) (by simpa using hy.mono_shift ht)

theorem Same.fellow (h : Same a x x') : Fellow a x x' :=
  ⟨h.left, h.right, .of_fee_zero h.left h.right h.lr, .of_fee_zero h.right h.left h.rl⟩

variable [Live A] [Live B]

theorem Fellow.warm_zero (h : Fellow A.own x 0) : x.Warm := ⟨h.left, h.lr, h.rl⟩

theorem Warm.root (h : x.Warm) : Fellow A.own x 0 :=
  ⟨h.pp, .zero (e.fits_own A), h.forward, h.backward⟩

theorem Fellow.warm (h : Fellow A.own x x') (k : x'.Warm) : x.Warm :=
  (h.trans k.root).warm_zero

theorem Same.warm (h : Same A.own x x') (k : x'.Warm) : x.Warm := h.fellow.warm k

namespace Warm

theorem zero : (0 : Program e A).Warm := (Fellow.refl (.zero (e.fits_own A))).warm_zero

theorem fellow (h : x.Warm) (k : x'.Warm) : Fellow A.own x x' := h.root.trans k.root.symm

theorem affordable (h : x.Warm) (k : x'.Warm) : Affordable A.own x x' := (h.fellow k).lr

theorem pp_mono (h : x.Warm) (k : e.Fits a A) : x.PP a := h.pp.mono k.gle

theorem finite (h : x.Warm) : (x.v A.own).Finite := by
  simpa [v_zero (e.fits_own A)] using h.root.finite_sub

theorem shift (h : x.Warm) (s) : (x.shift s).Warm := (Fellow.shift h.pp s).warm h

theorem sup (h : x.Warm) (k : x'.Warm) : (x ⊔ x').Warm := by
  apply Fellow.warm_zero
  simpa using h.root.extend k.root 1

theorem inf (h : x.Warm) (k : x'.Warm) : (x ⊓ x').Warm := by
  apply Fellow.warm_zero
  simpa using h.root.cut k.root 1

theorem sum (h : x.Warm) (k : y.Warm) : (x.sum y).Warm := by
  apply Fellow.warm_zero
  have l := e.fits_own (A + B)
  simpa [e.sum_base] using (h.root.mono l.left.gle).sum (k.root.mono l.right.gle)

theorem ten (h : x.Warm) (k : y.Warm) : (x.ten y).Warm := by
  apply Fellow.warm_zero
  rw [Shape.own_mul]
  simpa using h.root.ten k.root

theorem sandwich (h : x.Warm) (k : x'.PP A.own) (l : x''.Warm)
    (le : x ≤ x') (ge : x' ≤ x'') : x'.Warm :=
  ⟨k, .trans k l.pp l.root.right (.of_le l.pp ge) l.forward,
    .trans h.root.right h.pp k h.backward (.of_le k le)⟩

theorem change (h : x.Warm) {u : BasisChange B A} (hu : e.Ready u) :
    (x.push u.mat).Warm := by
  have k := h.root.push u.surj
  rw [← u.own] at k
  exact k.warm hu

theorem extend (h : x.Warm) (k : y.Warm) {f : Op B A} (hf : e.Admits f) :
    (x.extend f y).Warm := by
  obtain ⟨p, _, _, hx, hy, le⟩ := hf
  have h := ((h.fellow hx.toWarm).mono p.fits.gle).extend (k.fellow hy.toWarm) f
  exact h.warm (by rw [Program.extend, sup_eq_right.mpr le]; exact hy.toWarm)

theorem cut (h : x.Warm) (k : y.Warm) {f : Op B A} (hf : e.Admits f) :
    (x.cut f y).Warm := by
  obtain ⟨p, _, _, hx, hy, le⟩ := hf
  have h := (h.fellow hx.toWarm).cut ((k.fellow hy.toWarm).mono p.fits'.gle) f
  rw [push_le] at le
  exact h.warm (by rw [Program.cut, inf_eq_left.mpr le]; exact hx.toWarm)

theorem push_pair (h : x.Warm) {f : Op B A} {g : Op A B}
    (hf : e.Admits f) (hg : e.Admits g) (fg : f ◆ g = 1) :
    (x.push f).Warm := by
  refine sandwich (zero.cut h hg) ((h.pp_mono hf.peers.fits).push ⟨_, fg⟩)
    (h.extend zero hf) ?_ le_sup_left
  have k : ((0 : Program e B).cut g x).push g ≤ x := (push_le ..).mpr inf_le_right
  simpa [fg] using push_mono f k

theorem pull_pair (h : y.Warm) {f : Op B A} {g : Op A B}
    (hf : e.Admits f) (hg : e.Admits g) (gf : g ◆ f = 1) :
    (y.pull f).Warm := by
  refine sandwich (zero.cut h hf) ((h.pp_mono hf.peers.fits').pull ⟨_, gf⟩)
    (h.extend zero hg) inf_le_right ?_
  apply le_trans _ le_sup_left
  simpa [gf] using push_mono g (push_pull_le f y)

end Warm

namespace Admitted

theorem zero : (0 : Program e A).Admitted := ⟨.zero, .zero (e.fits_own A)⟩

theorem nice_mono (h : x.Admitted) (k : e.Fits a A) : x.Nice a := h.nice.mono k.gle

theorem shift (h : x.Admitted) (s) : (x.shift s).Admitted := ⟨h.toWarm.shift s, h.nice.shift s⟩

theorem sup (h : x.Admitted) (k : x'.Admitted) : (x ⊔ x').Admitted :=
  ⟨h.toWarm.sup k.toWarm, h.nice.sup k.nice⟩

theorem inf (h : x.Admitted) (k : x'.Admitted) : (x ⊓ x').Admitted :=
  ⟨h.toWarm.inf k.toWarm, h.nice.inf k.nice⟩

theorem sum (h : x.Admitted) (k : y.Admitted) : (x.sum y).Admitted :=
  ⟨h.toWarm.sum k.toWarm, (h.nice_mono (e.fits_own _).left).sum
    (k.nice_mono (e.fits_own _).right)⟩

theorem ten (h : x.Admitted) (k : y.Admitted) : (x.ten y).Admitted :=
  ⟨h.toWarm.ten k.toWarm, by rw [Shape.own_mul]; exact h.nice.ten k.nice⟩

theorem change (h : x.Admitted) {u : BasisChange B A} (hu : e.Ready u) :
    (x.push u.mat).Admitted :=
  ⟨h.toWarm.change hu, by rw [u.own]; exact h.nice.push u.surj⟩

theorem extend (h : x.Admitted) (k : y.Admitted) {f : Op B A} (hf : e.Admits f) :
    (x.extend f y).Admitted :=
  ⟨h.toWarm.extend k.toWarm hf, (h.nice_mono hf.peers.fits).extend k.nice f⟩

theorem cut (h : x.Admitted) (k : y.Admitted) {f : Op B A} (hf : e.Admits f) :
    (x.cut f y).Admitted :=
  ⟨h.toWarm.cut k.toWarm hf, h.nice.cut (k.nice_mono hf.peers.fits') f⟩

theorem push_pair (h : x.Admitted) {f : Op B A} {g : Op A B}
    (hf : e.Admits f) (hg : e.Admits g) (fg : f ◆ g = 1) :
    (x.push f).Admitted :=
  ⟨h.toWarm.push_pair hf hg fg, (h.nice_mono hf.peers.fits).push ⟨_, fg⟩⟩

theorem pull_pair (h : y.Admitted) {f : Op B A} {g : Op A B}
    (hf : e.Admits f) (hg : e.Admits g) (gf : g ◆ f = 1) :
    (y.pull f).Admitted :=
  ⟨h.toWarm.pull_pair hf hg gf, (h.nice_mono hf.peers.fits').pull ⟨_, gf⟩⟩

theorem admits (h : x.Admitted) (k : y.Admitted) (p : e.Peers A B)
    {f : Op B A} (le : x.push f ≤ y) : e.Admits f :=
  ⟨p, x, y, h, k, le⟩

end Admitted

omit [Live A] [Live B] in
theorem cost_root {f : Op B A} {s} (h : e.Cost f s) :
    push f (0 : Program e A) ≤ shift s 0 := by
  rw [shift, push_change, ← push_le, push_push]
  apply e.cost_base
  simp only [Place.lift_inv, smul_mm, one_mm, Place.Cost.coin_iff, zero_sub, neg_neg]
  exact h

theorem admits_tame (p : e.Peers A B) {f : Op B A} (h : e.Tame f) : e.Admits f := by
  obtain ⟨s, h⟩ := h
  exact Admitted.zero.admits (Admitted.zero.shift s) p (cost_root h)

theorem ready_iff (u : BasisChange B A) :
    e.Ready u ↔ e.Admits u.mat ∧ e.Admits u.inv := by
  constructor
  · intro h
    have k := Admitted.zero.change h
    exact ⟨Admitted.zero.admits k (.change u.symm) le_rfl, k.admits .zero (.change u) (by simp)⟩
  · exact fun h => Warm.zero.push_pair h.1 h.2 u.mi

theorem ready_unitary {u : BasisChange B A} (h : u.Unitary) : e.Ready u :=
  (ready_iff u).mpr ⟨admits_tame (.change u.symm) (Place.Cost.unitary h).tame,
    admits_tame (.change u) (Place.Cost.unitary h.symm).tame⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program
