module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Tariff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Decays.NSeries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankApproxBan


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

open P3 Jensen Germ P4.Relative

variable {P : Probe.{0}} [P.Saturated]

/-- Chosen lane. -/
structure Cabin (P : Probe.{0}) [P.Saturated] where
  X : EntCat (Ban ℂ P)
  W : X ⟶ X
  b : X ⟶ X
  mask : Mask b W
  K : ℝ
  timely : Punctual (Real.log 2) K W
  nonneg : X.seq.toShape.Nonneg
  poly : PolyRank Ban.rank (fun _ : Unit => 0) (fun _ => X.seq.base)

namespace Cabin

variable (c : Cabin P)

lemma K_pos : 0 < c.K := c.timely.pos

/-! ### Gauges and strict margins -/

/-- Gauge and adjustments of it (factor 1 for the gauge itself). -/
def qs (t : ℝ) (p : Loft) (x : c.X.seq.ι) : ℝ :=
  t * gauge _ c.K p x

lemma qs_one (p : Loft) : c.qs 1 p = gauge _ c.K p := by funext; apply one_mul

lemma qs_mono (p : Loft) {s t : ℝ} (h : s ≤ t) : c.qs s p ≤ c.qs t p :=
  fun _ => mul_le_mul_of_nonneg_right h (div_nonneg (le_max_right ..) (by norm_num))

lemma margin (t : ℝ) (p : Loft) :
    ∃ C, ∀ x, |c.qs t p x - (t/(2*c.K)) * c.X.seq.d x| ≤ C := by
  refine ⟨|t| * p.M, fun x => ?_⟩
  rw [qs, show (t/(2*c.K)) * c.X.seq.d x =
    t * ((c.X.seq.d x : ℝ) / c.K / 2) by ring, ← mul_sub, abs_mul]
  gcongr
  have hx : 0 ≤ (c.X.seq.d x : ℝ) / c.K :=
    div_nonneg (by exact_mod_cast c.nonneg x) c.K_pos.le
  rw [gauge, clip]
  rw [max_def]
  split <;> exact abs_le.mpr ⟨by linarith [p.nonneg],by linarith [p.nonneg]⟩

lemma under {s : ℝ} (hs : 0 < s) (hs' : s < 2) {l : Label} (hk : l.K ≤ c.K) :
    (s/(2*c.K))*l.K < 1 := by
  have := c.K_pos
  rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
  exact (mul_le_mul_of_nonneg_left hk hs.le).trans_lt
    (mul_lt_mul_of_pos_right hs' this)

lemma scaled_decay (p : Loft) {a s t : ℝ}
    {f : c.X ⟶ c.X} (h : Punctual a c.K f)
    (hs : 0 < s) (hs' : s < 2) (hg : s * Real.exp (-a) < t) :
    EDecays f.mat (c.qs s p) (c.qs t p) := by
  obtain ⟨l, hl, hk, hb⟩ := h
  have := c.K_pos
  refine hb.decaysLinear c.nonneg c.nonneg (by positivity) ?_ (c.under hs hs' hk)
    (c.margin s p) (c.margin t p)
  rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hl)) hs.le).trans_lt hg

variable (p : Loft)

lemma W_decay {s t : ℝ} (hs : 0 < s) (hs' : s < 2) (hg : s/2 < t) :
    EDecays c.W.mat (c.qs s p) (c.qs t p) :=
  c.scaled_decay p c.timely hs hs'
    (by rwa [Real.exp_neg, Real.exp_log (by norm_num), ← div_eq_mul_inv])

lemma b_decay {s t : ℝ} (hs : 0 < s) (hs' : s < 2) (hg : s < t) :
    EDecays c.b.mat (c.qs s p) (c.qs t p) :=
  c.scaled_decay p (c.mask.pinned.timely _ c.K_pos) hs hs' (by simpa)

/-! ### Operators on the chosen lane -/

lemma decay : EDecays c.W.mat (c.qs 1 p) (c.qs 1 p) :=
  c.W_decay p (by norm_num) (by norm_num) (by norm_num)

/-- Perturbation at the chosen gauge. -/
def plain : stage c.X ⟶ stage c.X :=
  (c.decay p).operator

lemma plain_emits :
    Emits c.W.mat (c.qs 1 p) (c.qs 1 p) (c.plain p).series :=
  (c.decay p).emits

lemma plain_eval (z : ℂ) :
    (Entire.eval z).map (c.plain p) = packed c.W c.K p z := by
  rw [packed, ← qs_one]
  exact (c.decay p).emit_eval z

lemma plain_nuc : NSeries (c.plain p) :=
  (c.decay p).nSeries Ban.shrinkRank_id_le c.poly

lemma lower : EDecays c.W.mat (c.qs 1 p) (c.qs (3/4) p) :=
  c.W_decay p (by norm_num) (by norm_num) (by norm_num)

lemma back : EDecays c.b.mat (c.qs (3/4) p) (c.qs 1 p) :=
  c.b_decay p (by norm_num) (by norm_num) (by norm_num)

/-- Lower to ¾ gauge by W, then raise back by b. -/
def masked : stage c.X ⟶ stage c.X :=
  (c.lower p).operator ≫ (c.back p).operator

lemma masked_emits :
    Emits (c.b ≫ c.W).mat (c.qs 1 p) (c.qs 1 p) (c.masked p).series := by
  rw [c.mask.comm]
  exact (c.lower p).emits.comp (c.back p).emits

lemma higher : EDecays c.b.mat (c.qs 1 p) (c.qs (5/4) p) :=
  c.b_decay p (by norm_num) (by norm_num) (by norm_num)

/-- Fixed-space test to slightly higher gauge. -/
def test : stage c.X ⟶ stage c.X :=
  widen c.X (c.qs_mono p (show 1 ≤ (5:ℝ)/4 by norm_num)) - (c.higher p).operator

lemma test_emits :
    Emits (𝟙 _ - c.b).mat (c.qs 1 p) (c.qs (5/4) p) (c.test p).series :=
  (emits_widen (c.qs_mono p (show 1 ≤ (5:ℝ)/4 by norm_num))).sub (c.higher p).emits

lemma test_static :
    (c.test p).series = Formal.const ((c.test p).series 0) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    rw [Formal.const_apply_succ]
    refine ((c.test_emits p).coeff (n+1)).unique_of_eq Emits.zero ?_
    rw [← ((Pinned.id c.X).sub c.mask.pinned.toPinned).back]
    rfl

lemma clears : c.masked p ≫ c.test p = 0 := by
  have he : (c.b ≫ c.W) ≫ (𝟙 _ - c.b) = 0 := by
    rw [c.mask.comm, Category.assoc, Preadditive.comp_sub, Category.comp_id,
      c.mask.idem, sub_self, Limits.comp_zero]
  exact Entire.ext (((c.masked_emits p).comp (c.test_emits p)).unique_of_eq Emits.zero
    (congrArg (fun f => f.mat) he))

lemma delta : ∃ a, c.test p ≫ a = c.plain p - c.masked p := by
  have ha : EDecays c.W.mat (c.qs (5/4) p) (c.qs 1 p) :=
    c.W_decay p (by norm_num) (by norm_num) (by norm_num)
  have he : (𝟙 _ - c.b) ≫ c.W = c.W - c.b ≫ c.W := by
    rw [Preadditive.sub_comp, Category.id_comp]
  exact ⟨ha.operator, Entire.ext (((c.test_emits p).comp ha.emits).unique_of_eq
    ((c.plain_emits p).sub (c.masked_emits p)) (congrArg (fun f => f.mat) he))⟩

/-! ### Restricted pivot -/

/-- Closed subobject. -/
def fix : (stage c.X).base.Space :=
  Ban.ker ((c.test p).series 0)

abbrev lane : Entire (Ban ℂ P) := Entire.of (c.fix p).obj

def incl : c.lane p ⟶ stage c.X :=
  Entire.const (Tame.of_ocost_zero (c.fix p).ocost_ι)

lemma incl_series : (c.incl p).series = Formal.const (c.fix p).ι := rfl

lemma incl_test : c.incl p ≫ c.test p = 0 := by
  apply Entire.ext
  rw [Entire.comp_series, incl_series, test_static, ← Formal.const_comp]
  rw [show (c.fix p).ι ≫ _ = 0 from Ban.ker_ι_comp _, Formal.const_zero, Entire.zero_series]

lemma clears_coeff (n : ℕ) :
    (c.masked p).series n ≫ (c.test p).series 0 = 0 := by
  rw [← Formal.comp_const_apply, ← test_static, ← Entire.comp_series, clears]
  rfl

def lift : stage c.X ⟶ c.lane p :=
  ⟨fun n => Ban.kerLift _ _ (c.clears_coeff p n), fun a =>
    ((c.masked p).isEntire a).of_ocost_le (fun _ _ => (Ban.ocost_kerLift _ _ _ _).le)⟩

lemma lift_incl : c.lift p ≫ c.incl p = c.masked p := by
  apply Entire.ext
  funext n
  rw [Entire.comp_series, incl_series, Formal.comp_const_apply]
  exact Ban.kerLift_ι _ _ (c.clears_coeff p n)

def restricted : c.lane p ⟶ c.lane p :=
  c.incl p ≫ c.lift p

lemma restricted_incl :
    c.restricted p ≫ c.incl p = c.incl p ≫ c.plain p := by
  obtain ⟨a,ha⟩ := c.delta p
  rw [restricted, Category.assoc, lift_incl]
  symm
  rw [← sub_eq_zero, ← Preadditive.comp_sub, ← ha, ← Category.assoc,
    incl_test, Limits.zero_comp]

lemma cost_center (z r : ℂ) (n : ℕ) (t : ℝ) :
    ocost (((Entire.center z r).map (c.restricted p)).series n) t ≤
      ocost (((Entire.center z r).map (c.plain p)).series n) t := by
  have e := congrArg (Entire.center z r).map (c.restricted_incl p)
  have hi : (Entire.center z r).map (c.incl p) = c.incl p :=
    Entire.center_const z r _
  rw [Functor.map_comp, Functor.map_comp, hi] at e
  rw [← (c.fix p).ocost_comp_ι, ← Formal.comp_const_apply, ← incl_series,
    ← Entire.comp_series, e, Entire.comp_series, incl_series,
    Formal.const_comp_apply]
  exact (c.fix p).ocost_ι_comp _ _

lemma cost_eval (z : ℂ) (t : ℝ) :
    ocost ((Entire.eval z).map (c.restricted p)) t ≤ ocost (packed c.W c.K p z) t := by
  rw [← plain_eval, Entire.eval_map, Entire.eval_map,
    ← Formal.center_apply_zero _ z 1, ← Formal.center_apply_zero _ z 1]
  exact c.cost_center p z 1 0 t

lemma restricted_nuc : NSeries (c.restricted p) := by
  obtain ⟨g,hg⟩ := c.plain_nuc p
  refine ⟨g, fun n t ht => le_trans ?_ (hg n t ht)⟩
  simpa only [Entire.center_zero_one] using c.cost_center p 0 1 n (-t)

lemma restricted_seal {a T N : ℝ} {d : Tariff}
    (h : Seal a d T N p (packed c.W c.K p)) :
    Seal a d T N p (fun z => (Entire.eval z).map (c.restricted p)) where
  plane z t ht := (c.cost_eval ..).trans (h.plane z t ht)
  lit z t ht hz := (c.cost_eval ..).trans (h.lit z t ht hz)

end Cabin

/-! ### Comparison on precision germs -/

section

variable {C : Type*} [Category* C] [Preadditive C]
  {D : Type*} [Category* D] [Abelian D]

lemma rotate (F : C ⥤ D) [F.Additive] {A B : C}
    (a : A ⟶ B) (b : B ⟶ A) {r : A ⟶ A} {w : B ⟶ B}
    (hr : a ≫ b = r) (hw : b ≫ a = w) :
    SameDefect (F.map (𝟙 _ + r)) (F.map (𝟙 _ + w)) :=
  .rotate (F.map a) (F.map b)
    (by rw [← F.map_comp, hr, F.map_add, F.map_id, add_sub_cancel_left])
    (by rw [← F.map_comp, hw, F.map_add, F.map_id, add_sub_cancel_left])

end

section

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  {D : Type*} [Category* D] [Abelian D] {X : EntCat C}
  (F : EntCat C ⥤ D) [F.Additive]

/-- Adjoining identity summands preserves kernels and cokernels
under any additive realization (e.g., germ realization on
a union at a chosen growth exponent). -/
lemma Grow.defect (g : Grow X) (W : X ⟶ X) :
    SameDefect (F.map (𝟙 _ + g.enlarge W)) (F.map (𝟙 _ + W)) :=
  rotate F g.r (W ≫ g.s) rfl (by rw [Category.assoc,g.inv,Category.comp_id])

lemma Widen.defect {g : Grow X} {b : X ⟶ X} {b' : g.Y ⟶ g.Y}
    (h : Widen g b b') (W : X ⟶ X) :
    SameDefect (F.map (𝟙 _ + b' ≫ g.enlarge W)) (F.map (𝟙 _ + b ≫ W)) := by
  have he : b' ≫ g.enlarge W = g.enlarge (b ≫ W) := by
    rw [Grow.enlarge, ← Category.assoc, ← h.ret]
    rw [Grow.enlarge, Category.assoc, Category.assoc b]
  rw [he]
  exact g.defect ..

end

def Cabin.pivot (c : Cabin P) (p : Loft) : c.lane p ⟶ c.lane p :=
  𝟙 _ + c.restricted p

theorem Cabin.compare (c : Cabin P) (p : Loft) (i : Precision.Index) (B : Disk) :
    SameDefect ((O i B).map (c.pivot p))
      ((diskRealization i B).map (𝟙 _ + c.b ≫ c.W)) := by
  -- Rotate with inclusion and corestricted masked perturbation.
  refine (rotate _ (c.incl p) (c.lift p) (show _ = c.restricted p from rfl)
    (c.lift_incl p)).trans ?_
  -- Level comparison for the masked pivot.
  obtain ⟨l,hl,hk,h⟩ := c.mask.pinned.pre c.timely
  have := c.K_pos
  refine SameDefect.levelLinear i B c.nonneg ?_
    ((Real.log_pos (by norm_num)).trans_le hl) (by positivity)
    (c.under zero_lt_one (by norm_num) hk)
    (c.margin 1 p) (.add .id (c.masked_emits p))
  rwa [add_sub_cancel_left]

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
