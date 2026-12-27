module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Court
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Weak

@[expose] public noncomputable section

/-!
# Support predictions

A witness predicts zero on a disjoint blob, and a high value on a
larger blob that covers it with matching paints. Here the positive
support of the witness stays within its apertures.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Restrict.Move

open Real SharedCat P2 Primary Finset

variable {ι : Type} [Fintype ι] [LinearOrder ι] {r : Round ι}
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I : Ink ι} {g : Layout I X} {w : Showcase I}
variable {V : Type} {e : Effects X V} {η : ℝ}

namespace Court

variable (hp : Court r g w e η) (s : Stage r)

open MeasureTheory
variable {a b : Blob I}

omit [LinearOrder ι] in
lemma pred_disjoint [CompleteSpace X]
    (h : Disjoint ((g.simplex a).strict 0) ((g.simplex b).strict 0)) :
    s.pred (g.simplex a) (g.simplex b) = 0 := by
  suffices (g.simplex a).inner (g.simplex b) = 0 by rw [Stage.pred,this,zero_div]
  rw [simplex_inner_integral]
  refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) ?_).trans (by simp)
  intro v hv
  refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) ?_).trans (by simp)
  intro u hu
  dsimp only
  rw [(h.mono ((g.simplex a).level_le_strict hu.1)
    ((g.simplex b).level_le_strict hv.1)).eq_bot,size_bot]

include hp

lemma pred_level [CompleteSpace X] (ha : s.Shape a) {z}
    (h : (g.simplex a).strict 0 ≤ (g.simplex b).level z) :
    z ≤ s.pred (g.simplex a) (g.simplex b) := by
  have hs := hp.standard s ha
  have hb := simplex_L2 g b
  rw [Stage.pred, le_div_iff₀ (mul_pos hp.W_pos (hp.m_pos s)), ← hs.trace,
      ← Score.const_inner, Score.inner_comm (g.simplex a)]
  have hc : (Score.const z : Score X).L2 := .const z
  rw [Score.inner_interval hc zero_le_one hs.lo hs.hi,
      Score.inner_interval hb zero_le_one hs.lo hs.hi, zero_mul, zero_mul]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (hc.intervalIntegrable_deg zero_le_one hs.lo hs.hi)
    (hb.intervalIntegrable_deg zero_le_one hs.lo hs.hi) ?_)
  intro t ht
  rw [Score.deg_const, Score.deg]
  have hl : Score.const z ≤ (g.simplex b).restrict ((g.simplex a).level t) := by
    rw [Score.const_le_iff,Score.level_restrict]
    exact Subtype.ext (inf_eq_right.mpr (((g.simplex a).level_le_strict ht.1).trans h))
  simpa [size_Iic] using Score.trace_mono (.const z) (hb.l1.restrict _) hl

omit hp [LinearOrder ι] in
/-- Positive generators have depths less than the reciprocal slopes. -/
lemma aperture (ha : a.OK r.W) (p : a.Piece) (hv : 0 < p.val)
    (i : ι) {z} (hz : 0 < z) (hk : a.k i = z⁻¹) : p.y i ≤ z := by
  calc
    _ = z * (a.k i * p.y i) := by rw [hk,mul_inv_cancel_left₀ hz.ne']
    _ ≤ _ := by
      apply mul_le_of_le_one_right hz.le
      apply (single_le_sum (f := fun j => a.k j * p.y j)
        (fun j _ => mul_nonneg (ha.nn j) (p.cube.1 j)) (mem_univ i)).trans
      exact (sub_pos.mp hv).le.trans (sub_le_self _ (div_nonneg p.B.pos.le a.B.pos.le))

/-- Disjoint support by band. -/
lemma band_disjoint (ha : a.OK r.W) (hb : b.OK r.W)
    (hd : Disjoint a.B.band b.B.band) (h : a.B.μ + b.B.μ ≤ r.W) :
    Disjoint ((g.simplex a).strict 0) ((g.simplex b).strict 0) := by
  have le_pad {x : Blob I} (hx : x.OK r.W) : (g.simplex x).strict 0 ≤ g.pad x.tint x.B := by
    rw [g.simplex_strict hx le_rfl]
    exact iSup₂_le fun p _ => le_iSup₂_of_le p.c p.mem
      (hp.layout.rect_le_col p.c p.sub hx.usable _ p.cube)
  refine (hp.layout.pad_disjoint ha.usable hb.usable hd ?_).mono (le_pad ha) (le_pad hb)
  exact (add_le_add
    (mul_le_of_le_one_right a.B.μ_pos.le (I.frac_le_one _))
    (mul_le_of_le_one_right b.B.μ_pos.le (I.frac_le_one _))).trans h

def stripe (i : ι) (z : ℝ) (j : ι) := if j = i then z else 1

omit hp [Fintype ι] in
lemma stripe_cube (i : ι) {z} (h : 0 ≤ z) (h' : z ≤ 1) : Cube (stripe i z) := by
  constructor
  · intro j; by_cases e : j = i <;> simp [stripe,e,h]
  · intro j; by_cases e : j = i <;> simp [stripe,e,h']

lemma stripe_support (ha : a.OK r.W) {B : FreqBox} (hu : B.μ ≤ r.W) (h : a.B ≤ B)
    (i : ι) {z} (hz : 0 < z) (hz' : z ≤ 1) (hk : a.k i = z⁻¹) :
    (g.simplex a).strict 0 ≤ g.patch a.tint B a.paint (stripe i z) := by
  rw [g.simplex_strict ha le_rfl]
  refine iSup₂_le fun p hv => le_iSup₂_of_le p.c p.mem (hp.layout.rect_le p.c (p.sub.trans h)
    hu p.cube.1 ?_ (stripe_cube i hz.le hz').2 (by intros; rfl))
  intro j; obtain rfl|ne := eq_or_ne j i
  · simpa [stripe] using aperture ha p hv j hz hk
  · simpa [stripe,ne] using p.cube.2 j

lemma stripe_disjoint (ha : a.OK r.W) (hb : b.OK r.W)
    {B : FreqBox} (hu : B.μ ≤ r.W) (haB : a.B ≤ B) (hbB : b.B ≤ B)
    (ht : a.tint = b.tint) (i : ι) (hd : ∀ c ∈ a.tint, a.paint i c ≠ b.paint i c)
    {z y} (hz : 0 < z) (hy : 0 < y) (hs : z+y ≤ 1)
    (ka : a.k i = z⁻¹) (kb : b.k i = y⁻¹) :
    Disjoint ((g.simplex a).strict 0) ((g.simplex b).strict 0) := by
  have hz' : z ≤ 1 := (le_add_of_nonneg_right hy.le).trans hs
  have hy' : y ≤ 1 := (le_add_of_nonneg_left hz.le).trans hs
  apply Disjoint.mono (hp.stripe_support ha hu haB i hz hz' ka)
    (hp.stripe_support hb hu hbB i hy hy' kb)
  rw [← ht]
  let p c := bif c then a.paint else b.paint
  let d c := stripe i (bif c then z else y)
  apply Layout.Good.disjoint_of_bool (fun c => g.patch a.tint B (p c) (d c))
  apply hp.layout.patch_axis_indep _ hu i
  · rintro (_|_) _
    · exact stripe_cube i hy.le hy'
    · exact stripe_cube i hz.le hz'
  · intros _ _ _ h; simp [d,stripe,h]
  · rintro c hc (_|_) _ (_|_) _ e
    · rfl
    · exact (hd c hc e.symm).elim
    · exact (hd c hc e).elim
    · rfl
  · rw [Fintype.sum_bool]
    simpa [d,stripe]

lemma cover [CompleteSpace X] (ha : s.Shape a) (hb : b.OK r.W)
    (hab : a.B ≤ b.B) (ht : a.tint ⊆ b.tint)
    (match_ : ∀ i, 0 < b.k i → a.paint i = b.paint i)
    (hh : 1/(r.N:ℝ) ≤ b.B.h) (hk : ∀ i, b.k i ≤ r.L) :
    1-r.fee ≤ s.pred (g.simplex a) (g.simplex b) := by
  apply hp.pred_level s ha
  rw [g.simplex_strict (ha.ok hp.toOk) le_rfl]
  refine iSup₂_le fun p hv => ?_
  let d i := if 0 < b.k i then s.v i else 1
  have py : p.y ≤ d := by
    intro i
    unfold d; split
    · exact aperture (ha.ok hp.toOk) p hv i (hp.v_pos s i) (congrFun ha.slope i)
    · exact p.cube.2 i
  have d1 : d ≤ 1 := by
    intro i
    unfold d; split
    · exact hp.v_one s i
    · exact le_rfl
  let q : b.Piece := ⟨p.c,a.B,d,ht p.mem,hab,⟨p.cube.1.trans py,d1⟩⟩
  have h : g.piece p ≤ g.piece q := by
    refine hp.layout.rect_le p.c p.sub (ha.usable hp.toOk) p.cube.1 py d1 ?_
    intro i hi
    change d i < 1 at hi
    exact congrFun (match_ i (by by_contra hn; simp [d,hn] at hi)) p.c
  apply h.trans (g.piece_le hb q _)
  change 1-r.fee ≤ 1-a.B.h/b.B.h-∑ i, b.k i * d i
  rw [sub_sub,sub_le_sub_iff_left,ha.height]
  apply le_trans _ (hp.width_fee s hk)
  refine add_le_add (div_le_div_of_nonneg_left s.h_pos.le hp.floor_pos hh) (sum_le_sum ?_)
  intro i _
  unfold d; split
  · exact le_rfl
  · rename_i hi
    rw [(not_lt.mp hi).antisymm (hb.nn i), zero_mul,zero_mul]

namespace Member

variable {hp s} {S : Finset (Axis ι)}

lemma predict [CompleteSpace X] (ha : hp.Member s S a) (hb : b.OK r.W) (h : ⊥ ∉ S)
    (hab : hp.zoneBox s ≤ b.B) (ht : w.star ⊆ b.tint)
    (match_ : ∀ i, 0 < b.k i → a.paint i = b.paint i)
    (hk : ∀ i, b.k i ≤ r.L) :
    1-r.fee ≤ s.pred (g.simplex a) (g.simplex b) :=
  hp.cover s ha.toShape hb ((ha.in_zone h).trans hab) (ha.star.symm ▸ ht) match_ hab.2 hk

end Member

end Court
end BSD.H.Restrict.Move

/-!
# Constructing comparison offers
-/

namespace BSD.H.Restrict.Move

open Real SharedCat P2 Primary Finset

variable {ι : Type} [Fintype ι] [LinearOrder ι] {r : Round ι}
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I : Ink ι} {g : Layout I X} {w : Showcase I}
variable {V : Type} {e : Effects X V} {η : ℝ}

/-- The witness offer relation. -/
abbrev Near (s : Stage r) (Q : Bank X) (F a b : Score X) : Prop :=
  b = F ∧ s.Standard a ∧
    ∃ F' ∈ Q.set, r.W * s.σ^2 * (1-r.spacing) ≤ a.inner F'

/-- The test comparison offer relation. -/
abbrev Above (f g a b : Score X) : Prop :=
  a = f ∧ g ≤ b ∧ b ≤ Score.const 1

/-- The auxiliary requirement. -/
abbrev Auxiliary (s : Stage r) (e : Effects X V) (M : ℝ) (Q : Bank X) : Prop :=
  ∃ a : Score X, 0 ≤ a ∧ a ≤ Score.const 1 ∧ e.cheap a (M * r.tiny) ∧
    (∀ F ∈ Q.set, s.pred F a ≤ 0) ∧
    Offer r e (M * (1-r.fee)) (fun a' b =>
      a' = a ∧ 0 ≤ b ∧ b ≤ Score.const 1 ∧ ∀ F ∈ Q.set, 1-r.fee ≤ s.pred F b)

namespace Court

variable (hp : Court r g w e η) (s : Stage r)
include hp

lemma relax {M} (hm : 0 < M) {a : Blob I}
    (h : e.cheap (g.simplex a) (M*(1+Showcase.rel r.N η))) :
    e.cheap (g.simplex a) (M*(1+r.fee)) :=
  e.cheap_mono (g.simplex_nonneg _) (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (hp.rel.trans (div_le_self hp.fee_pos.le (by norm_num)))) hm.le) h

variable {a : Blob I} {q : ℝ} {R : Score X → Score X → Prop}

lemma offer {f : ℝ} {P : V → Blob I → Prop}
    (h : Showcase.Echo g e r.N η a f P)
    (rate : q ≤ (1-r.fee/4) * f) (nn : 0 ≤ q)
    (rel : ∀ v b, P v b →
      R (g.simplex a) (g.simplex b) ∨ R (g.simplex b) (g.simplex a)) :
    Offer r e q R := by
  obtain ⟨S,α,hS,hα⟩ := h
  refine ⟨S,α,?_,?_⟩
  · have pos := nonneg_of_mul_nonneg_right (nn.trans rate) hp.qpos
    apply (rate.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hp.rel _) pos)).trans
    linarith only [(abs_le.mp hα).1]
  · intro v hv
    obtain ⟨pos,b,hb,sim⟩ := hS v hv
    rw [Round.tiny]
    rcases rel v b hb with r'|r'
    · exact ⟨pos,_,_,r',.inl sim⟩
    · exact ⟨pos,_,_,r',.inr sim⟩

end Court

/-! ### Multiplying discounts -/

namespace Discount

lemma pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1-(x+y) ≤ (1-x)*(1-y) := by
  linear_combination (mul_nonneg hx hy)

lemma four {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1-4*x ≤ (1-x) * ((1-x) * ((1-x) * (1-x))) := by
  have xn := sub_nonneg.mpr hx'
  rw [show 4*x = x+(x+(x+x)) by ring]
  apply (pair hx (by positivity)).trans
  apply mul_le_mul_of_nonneg_left _ xn
  exact (pair hx (by positivity)).trans (mul_le_mul_of_nonneg_left (pair hx hx) xn)

end Discount

end BSD.H.Restrict.Move

/-!
# Test to move

A visit is an eligible test, in particular with positive slopes. Its
initial score is as given; after the band move its blob is reset to
the zone box and star tint, and at each subsequent move we repaint
one axis.
-/

namespace BSD.H.Restrict.Move

open Real SharedCat P2 Primary Finset

variable {ι : Type} [Fintype ι] [LinearOrder ι] {r : Round ι}
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I : Ink ι} {g : Layout I X} {w : Showcase I}
variable {V : Type} {e : Effects X V} {η : ℝ}

/-- A band comparison can be used. -/
structure OpenBand (r : Round ι) (w : Showcase I) (a : Blob I) : Prop
    extends a.OK r.W, w.Test a where
  launch : Showcase.Launch r.N a
  age : 1 / (r.N:ℝ) ≤ a.B.h
  len : 1 / (r.N:ℝ) ≤ a.B.len

structure Visit (r : Round ι) (w : Showcase I) (a : Blob I) : Prop
    extends OpenBand r w a where
  color : 0 < I.frac a.tint
  lo : ∀ i, 1 / (r.N:ℝ) ≤ a.k i
  hi : ∀ i, a.k i ≤ r.L

/-- Nominal band rate in unit currency for test comparisons. -/
def yieldBand (r : Round ι) (a : Blob I) :=
  bandRate a.B.len * (a.B.μ / r.W * I.frac a.tint)

/-- Rates are reciprocal to these slopes. -/
def slope (r : Round ι) (a : Blob I) : Axis ι → ℝ :=
  WithBot.recBotCoe (yieldBand r a)⁻¹ a.k

variable {a : Blob I}

omit [LinearOrder ι] in
lemma OpenBand.wide (hr : r.Ready) (h : OpenBand r w a) : a.Wide r.W r.N :=
  ⟨h.toOK,hr.wide_floor.trans h.age,hr.wide_floor.trans h.len⟩

namespace Visit

omit [LinearOrder ι]
variable (hr : r.Ready) (h : Visit r w a)
include hr h

lemma yield_pos : 0 < yieldBand r a :=
  mul_pos (bandRate_pos a.B.len_pos) (mul_pos (div_pos a.B.μ_pos hr.W_pos) h.color)

lemma yield_le : yieldBand r a ≤ 1 :=
  (_root_.mul_le_of_le_one_left
    (mul_nonneg (div_nonneg a.B.μ_pos.le hr.W_pos.le) h.color.le)
    (bandRate_le a.B.len_pos)).trans
    (_root_.le_trans (_root_.mul_le_of_le_one_left h.color.le ((div_le_one hr.W_pos).mpr h.usable)) (I.frac_le_one _))

lemma band_one : 1 ≤ slope r a ⊥ :=
  (one_le_inv₀ (h.yield_pos hr)).mpr (h.yield_le hr)

lemma positive (i) : 0 < a.k i := hr.floor_pos.trans_le (h.lo i)

end Visit

namespace Court

variable (hp : Court r g w e η) (s : Stage r)

def test (hp : Court r g w e η) (s : Stage r) (a : Blob I)
    (S : Finset (Axis ι)) : Blob I where
  B := hp.zoneBox s
  tint := w.star
  paint i := if (i : Axis ι) ∈ S then a.paint i else w.high i
  k := a.k

variable (h : Visit r w a)

lemma wide_zone (p : I.Pattern) {k : ι → ℝ} (hk : 0 ≤ k) :
    (Blob.mk (hp.zoneBox s) w.star p k).Wide r.W r.N := by
  refine ⟨⟨hp.zone_fit s,hk⟩,hp.wide_floor,?_⟩
  simp only [zone_len]
  exact (hp.wide_len s).trans (le_mul_of_one_le_left s.ℓ_pos.le (by norm_num))

lemma at_zone (p : I.Pattern) (k : ι → ℝ) :
    w.AtZone r.N (Blob.mk (hp.zoneBox s) w.star p k) := by
  simp only [Showcase.AtZone,zone_x, sub_right_comm w.zone, sub_self, zero_sub,abs_neg,
    abs_of_pos s.ℓ_pos]
  exact hp.zone_width s

lemma test_zone (a : Blob I) (S) :
    w.AtZone r.N (hp.test s a S) := hp.at_zone ..

lemma test_swap (a : Blob I) (S : Finset (Axis ι)) (i : ι) :
    w.swap i (hp.test s a S) = hp.test s a (S.erase i) := by
  refine Blob.ext rfl rfl ?_ rfl
  funext j
  obtain rfl|hne := eq_or_ne j i
  · simp [test,Showcase.swap]
  · simp [test,Showcase.swap,hne]

include h

lemma test_wide (S) : (hp.test s a S).Wide r.W r.N :=
  hp.wide_zone s _ h.nn

lemma test_comp [CompleteSpace X] (S) (t) :
    IsComplemented ((g.simplex (hp.test s a S)).strict t) :=
  hp.layout.simplex_strict_comp (hp.test_wide s h S).toOK t

lemma terminal [CompleteSpace X] {F} (hF : F ∈ (hp.bank s ∅).set) :
    1-r.fee ≤ s.pred F (g.simplex (hp.test s a ∅)) := by
  obtain ⟨b,hb,rfl⟩ := hp.of_mem s hF
  refine hb.predict (hp.test_wide s h ∅).toOK (by simp) le_rfl (by rfl) ?_ h.hi
  intro i _
  simpa [test] using hb.high (i:=i) (by simp)

end Court
end BSD.H.Restrict.Move

end OAI.NumberTheory.BirchSwinnertonDyer
