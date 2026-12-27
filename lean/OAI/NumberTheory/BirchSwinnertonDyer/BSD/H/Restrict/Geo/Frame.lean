module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Mesh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Patch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Pairing

/-!
# Rectangular frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

/-!
Here are some of the ingredients for the scheduling geometry.
A frame is a product region; we can represent it as a subquotient
between its rim and its cover. If the rim is absorbed into the base
of a chord, projecting into the chord can only reduce its volume.

* `Venue` collects the layout input for the geometry.
* `Frame`: column, pattern, low and high endpoints on each age axis.
* `Slab`: a cut interval lined up with a frame.

In a positive (`ι`) axis left blank in a slab, we can stack many
different labels, with varying depths, as long as they total at
most 1. See `Tube`.
-/

open P2 SharedCat Primary

variable [LinearOrder ι] [Fintype ι]

/-- Placement venue at one round. Low labels and a spare
orientation on each positive axis. -/
structure Venue [LinearOrder ι] (r : Round ι) (I : Ink ι) (X : Type)
    [CompleteLattice X] [MetricSpace X] [LengthLattice X] where
  g : Layout I X
  good : g.Good r.W
  tint : Finset I.Color
  tint_eq : r.tint = I.frac tint
  paint (i : ι) : Option (Label r i) → I.Paint i
  inj {c} (hc : c ∈ tint) (i : ι) : Function.Injective (fun l ↦ paint i l c)

/-- Region in a column. Arithmetic depths relative to column height. -/
structure Frame (I : Ink ι) where
  B : FreqBox
  P : I.Pattern
  lo : WithBot ι → ℝ
  hi : WithBot ι → ℝ

/-- A cut interval. -/
structure Chord (X : Type) where
  base : X
  tip : X

structure Slab (I : Ink ι) (X : Type) extends Chord X where
  frame : Frame I

variable {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (V : Venue r I X)

namespace Chord

/-- Absolute length. -/
def len (C : Chord X) : ℝ := size C.tip - size C.base

def Within (C D : Chord X) : Prop := D.base ≤ C.base ∧ C.tip ≤ D.tip

def Apart (C D : Chord X) : Prop := C.tip ≤ D.base ∨ D.tip ≤ C.base

end Chord

namespace Frame
variable (F : Frame I)

/-- Jacket at the upper corner. -/
def roof (F : Frame I) (V : Venue r I X) :=
  V.g.jacket V.tint F.B F.P F.hi

def edge (i : WithBot ι) : WithBot ι → ℝ :=
  Function.update F.hi i (F.lo i)

def lower (F : Frame I) (V : Venue r I X) (i) :=
  V.g.jacket V.tint F.B F.P (F.edge i)

/-- Join of jackets at lower facets of the frame. -/
def rim (F : Frame I) (V : Venue r I X) := ⨆ i, F.lower V i

def vol (F : Frame I) (V : Venue r I X) :=
  size (V.g.pad V.tint F.B) * ∏ i, (F.hi i - F.lo i)

structure Good (F : Frame I) (V : Venue r I X) : Prop where
  usable : F.B.μ ≤ r.W
  nonneg : 0 ≤ F.lo
  le : F.lo ≤ F.hi
  one : F.hi ≤ 1

def Blank (i : WithBot ι) : Prop := F.lo i = 0 ∧ F.hi i = 1

def full (B : FreqBox) (P : I.Pattern) : Frame I := ⟨B,P,0,1⟩

def slice (i : WithBot ι) (l u : ℝ) : Frame I :=
  { F with lo := Function.update F.lo i l, hi := Function.update F.hi i u }

def step (F : Frame I) (V : Venue r I X) (i : ι) (a : Option (Label r i)) (l u : ℝ) : Frame I :=
  { F.slice i l u with P := Function.update F.P i (V.paint i a) }

variable {F V}

lemma full_good {B : FreqBox} {P : I.Pattern} (h : B.μ ≤ r.W) : (full B P).Good V :=
  ⟨h, le_rfl, fun _ ↦ zero_le_one, le_rfl⟩

lemma full_vol (V : Venue r I X) (B P) : (full B P).vol V = size (V.g.pad V.tint B) := by
  simp [vol,full]

lemma Good.high (hF : F.Good V) : Cube F.hi := ⟨hF.nonneg.trans hF.le,hF.one⟩

lemma Good.edge_le (hF : F.Good V) (i) : F.edge i ≤ F.hi := by
  intro j; rw [edge]
  obtain rfl|h := eq_or_ne j i
  · rw [Function.update_self]; exact hF.le _
  · rw [Function.update_of_ne h]

lemma Good.edge (hF : F.Good V) (i) : Cube (F.edge i) := by
  refine ⟨?_,(hF.edge_le i).trans hF.one⟩
  intro j; rw [Frame.edge]
  obtain rfl|h := eq_or_ne j i
  · rw [Function.update_self]; exact hF.nonneg _
  · rw [Function.update_of_ne h]; exact hF.high.1 _

lemma lower_le_rim (F : Frame I) (V : Venue r I X) (i) : F.lower V i ≤ F.rim V :=
  le_iSup _ _

lemma Good.rim_le (hF : F.Good V) : F.rim V ≤ F.roof V :=
  iSup_le fun i ↦ V.good.jacket_le (by rfl) le_rfl hF.usable (hF.edge i).1
    (hF.edge_le i) hF.one (by simp)

/-- Lower facets at zero depth vanish. -/
lemma Good.lower_zero (hF : F.Good V) {i} (hi : F.lo i = 0) : F.lower V i = ⊥ := by
  symm
  apply eq_of_le_of_size_eq bot_le
  rw [size_bot,lower,V.good.jacket_size V.tint hF.usable F.P (hF.edge i),
    prod_eq_zero (mem_univ i) (by simp [Frame.edge,hi]),mul_zero]

lemma Good.slice (hF : F.Good V) (i) {l u : ℝ}
    (hl : 0 ≤ l) (h : l ≤ u) (hu : u ≤ 1) : (F.slice i l u).Good V := by
  refine ⟨hF.usable,?_,?_,?_⟩
  · intro j; simp only [Frame.slice]; obtain rfl|h' := eq_or_ne j i
    · rw [Function.update_self]; exact hl
    · rw [Function.update_of_ne h']; exact hF.nonneg _
  · intro j; simp only [Frame.slice]; obtain rfl|h' := eq_or_ne j i
    · simp only [Function.update_self]; exact h
    · simp only [Function.update_of_ne h']; exact hF.le _
  · intro j; simp only [Frame.slice]; obtain rfl|h' := eq_or_ne j i
    · rw [Function.update_self]; exact hu
    · rw [Function.update_of_ne h']; exact hF.one _

lemma prod_change {α : Type} [Fintype α] {f g : α → ℝ} (i : α)
    (hi : g i = 1) (h : ∀ j, j ≠ i → f j = g j) :
    ∏ j, f j = (∏ j, g j) * f i := by
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ g (mem_univ i),
    hi,mul_one]
  congr 1
  exact prod_congr rfl (fun j hj ↦ h j (mem_erase.mp hj).1)

lemma slice_vol {i} (hb : F.Blank i) (V : Venue r I X) (l u) :
    (F.slice i l u).vol V = F.vol V * (u-l) := by
  simp only [vol,slice]
  rw [prod_change (g:=fun j ↦ F.hi j - F.lo j) i (by simp [hb.1,hb.2])
    (fun j h ↦ by simp only [Function.update_of_ne h])]
  rw [Function.update_self,Function.update_self,mul_assoc]

lemma Good.step (hF : F.Good V) (i a) {l u : ℝ}
    (hl : 0 ≤ l) (h : l ≤ u) (hu : u ≤ 1) : (F.step V i a l u).Good V := by
  have hs := hF.slice i hl h hu
  exact ⟨hs.usable,hs.nonneg,hs.le,hs.one⟩

lemma step_vol {i : ι} (hb : F.Blank i) (V : Venue r I X) (a l u) :
    (F.step V i a l u).vol V = F.vol V * (u-l) := slice_vol hb V l u

/-- Prefix in a previously blank positive axis. -/
def cut (F : Frame I) (V : Venue r I X) (i : ι) (a : Option (Label r i)) (u : ℝ) :=
  (F.step V i a 0 u).roof V

lemma step_roof (F : Frame I) (V : Venue r I X) (i a l u) :
    (F.step V i a l u).roof V = F.cut V i a u := rfl

lemma step_lower (F : Frame I) (V : Venue r I X) (i a l u) :
    (F.step V i a l u).lower V i = F.cut V i a l := by
  simp [lower,step,edge,slice, cut,roof]

namespace Good

variable (hF : F.Good V) {i : ι}
include hF

lemma cut_le (hb : F.Blank i) (a) {u} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    F.cut V i a u ≤ F.roof V := by
  apply V.good.jacket_le (by rfl) le_rfl hF.usable
    (hF.step i a le_rfl hu.1 hu.2).high.1 _ hF.one
  · intro c _ j hj
    have : j ≠ i := fun e ↦ hj.ne (e ▸ hb.2)
    simp only [Frame.step,Function.update_of_ne this]
  · intro j; simp only [Frame.step,Frame.slice]; obtain rfl|h := eq_or_ne j (i:WithBot ι)
    · rw [Function.update_self,hb.2]; exact hu.2
    · rw [Function.update_of_ne h]

lemma cut_mono (i a) {u v} (hu : 0 ≤ u) (h : u ≤ v) (hv : v ≤ 1) :
    F.cut V i a u ≤ F.cut V i a v :=
  V.good.jacket_le (by rfl) le_rfl hF.usable
    (hF.step i a le_rfl hu (h.trans hv)).high.1 (Function.update_mono h)
    (hF.step i a le_rfl (hu.trans h) hv).one (by intro; intros; rfl)

lemma cut_size (hb : F.Blank i) (a) {u} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    size (F.cut V i a u) = size (F.roof V) * u := by
  have hs := hF.step i a le_rfl hu.1 hu.2
  rw [cut,roof,roof,
    V.good.jacket_size V.tint hs.usable _ hs.high,
    V.good.jacket_size V.tint hF.usable _ hF.high]
  simp only [Frame.step, Frame.slice]
  rw [prod_change (i:WithBot ι) hb.2 (fun j h ↦ Function.update_of_ne h ..),
    Function.update_self, mul_assoc]

lemma cut_zero (i a) : F.cut V i a 0 = ⊥ := by
  rw [← F.step_lower V i a 0 0]
  exact (hF.step i a le_rfl le_rfl zero_le_one).lower_zero (Function.update_self ..)

lemma rim_step (hb : F.Blank i) (a) {l u}
    (hl : 0 ≤ l) (h : l ≤ u) (hu : u ≤ 1) :
    (F.step V i a l u).rim V ≤ F.rim V ⊔ F.cut V i a l := by
  apply iSup_le; intro j
  obtain rfl|ne := eq_or_ne j (i:WithBot ι)
  · rw [step_lower]; exact le_sup_right
  apply le_trans _ ((F.lower_le_rim V j).trans le_sup_left)
  have top : F.edge j i = 1 := by rw [Frame.edge, Function.update_of_ne ne.symm,hb.2]
  apply V.good.jacket_le (by rfl) le_rfl hF.usable
    ((hF.step i a hl h hu).edge j).1 _ (hF.edge j).2
  · intro c _ k hk
    have : k ≠ i := fun e ↦ hk.ne (e ▸ top)
    simp only [Frame.step,Function.update_of_ne this]
  · intro k; simp only [Frame.step,Frame.edge,Frame.slice]
    obtain rfl | h1 := eq_or_ne k j
    · simp only [Function.update_self,Function.update_of_ne ne, le_refl]
    rw [Function.update_of_ne h1, Function.update_of_ne h1]
    obtain rfl | h2 := eq_or_ne k (i:WithBot ι)
    · rw [Function.update_self,hb.2]; exact hu
    rw [Function.update_of_ne h2]

end Good
end Frame

def dummy : FreqBox := ⟨0,1/2,1,by norm_num,by norm_num,by norm_num⟩

namespace Slab

/-- Root of all paths (dummy frame). -/
def root (V : Venue r I X) : Slab I X where
  base := ⊥
  tip := ⊤
  frame := Frame.full dummy (fun i ↦ V.paint i none)

structure Good (S : Slab I X) (V : Venue r I X) : Prop where
  frame : S.frame.Good V
  rim : S.frame.rim V ≤ S.base
  tip : S.tip = S.base ⊔ S.frame.roof V
  len : S.len = S.frame.vol V

variable {V} {S : Slab I X}

lemma Good.le (h : S.Good V) : S.base ≤ S.tip := by
  rw [h.tip]
  exact le_sup_left

lemma Good.project (h : S.Good V) (x) (hx : x ≤ S.frame.roof V) :
    x ≤ S.tip := by
  rw [h.tip]
  exact le_trans hx le_sup_right

end Slab
end BSD.H.Restrict.Geo

/-!
# Charge of a chord
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]

/-- Charge of a cut: the restriction degree of the test flag. -/
def charge (f : Score X) (x : X) := (f.restrict x).trace

lemma charge_const (a : ℝ) (x : X) : charge (Score.const a) x = a * size x :=
  Score.deg_const ..

lemma charge_bot (f : Score X) : charge f ⊥ = 0 := Score.deg_bot ..
lemma charge_top (f : Score X) : charge f ⊤ = f.trace := Score.deg_top ..

structure UnitCost (f : Score X) : Prop where
  nonneg : 0 ≤ f
  one : f ≤ Score.const 1

variable {f g : Score X}

namespace UnitCost

omit [MetricSpace X] [LengthLattice X] [CompleteSpace X] in
lemma bounded (h : UnitCost f) : f.Bounded := ⟨0,1,h.nonneg,h.one⟩

lemma mono (h : UnitCost f) : Monotone (charge f) := by
  intro a b le
  have q := Score.deg_delta_mono (Score.L1.const 0) h.bounded.l1 h.nonneg le
  rw [Score.deg_const,Score.deg_const,zero_mul,zero_mul,sub_zero] at q
  exact sub_nonneg.mp q

lemma delta (h : UnitCost f) {a b} (le : a ≤ b) :
    charge f b - charge f a ≤ size b - size a := by
  have q := Score.deg_delta_mono h.bounded.l1 (Score.L1.const 1) h.one le
  rw [Score.deg_const,Score.deg_const,one_mul,one_mul] at q
  exact q

lemma super (h : UnitCost f) (a b : X) :
    charge f a + charge f b ≤ charge f (a ⊓ b) + charge f (a ⊔ b) :=
  Score.deg_supermodular h.bounded.l1 ..

/-- In a square with parallel grade lengths equal, the later
cost increment controls the earlier one. -/
lemma square (h : UnitCost f) {a b c d}
    (hab : a ≤ b) (hac : a ≤ c) (hd : d = b ⊔ c)
    (len : size d - size c = size b - size a) :
    charge f b - charge f a ≤ charge f d - charge f c := by
  subst d
  have e : a = b ⊓ c :=
    eq_of_le_of_size_eq (le_inf hab hac) (by linarith [LengthLattice.isSize.modular b c])
  subst a
  linarith [h.super b c]

end UnitCost

namespace Chord

/-- Charge increment per unit length. -/
def value (C : Chord X) (f : Score X) :=
  (charge f C.tip - charge f C.base) / C.len

variable {C : Chord X}

lemma value_const (len : 0 < C.len) (a) : C.value (Score.const a) = a := by
  rw [value,charge_const,charge_const,div_eq_iff len.ne',← mul_sub]
  rfl

lemma value_mono (hl : C.base ≤ C.tip) (hf : f.Bounded) (hg : g.Bounded) (le : f ≤ g) :
    C.value f ≤ C.value g :=
  div_le_div_of_nonneg_right (Score.deg_delta_mono hf.l1 hg.l1 le hl)
    (sub_nonneg.mpr (size_mono hl))

lemma value_shift (len : 0 < C.len) (hf : f.Bounded) (a : ℝ) :
    C.value (f.shift a) = C.value f + a := by
  have e (x) : charge (f.shift a) x = charge f x + a * size x :=
    Score.deg_shift hf.l1 ..
  rw [value,e,e,value]
  field_simp; unfold Chord.len; ring

lemma value_scale (C : Chord X) (f : Score X) {a} (ha : 0 ≤ a) :
    C.value (f.scale a) = a * C.value f := by
  have e (x) : charge (f.scale a) x = a * charge f x := Score.deg_scale f ha _
  rw [value,e,e,← mul_sub,mul_div_assoc,value]

lemma value_mul (len : 0 < C.len) (f : Score X) :
    C.value f * C.len = charge f C.tip - charge f C.base :=
  div_mul_cancel₀ _ len.ne'

/-- Level coverage gives a lower bound on the grade. -/
lemma le_value (hl : C.base ≤ C.tip) (len : 0 < C.len) (hf : f.Bounded) {a}
    (h : C.tip ≤ C.base ⊔ f.level a) : a ≤ C.value f := by
  have : Fact (C.base ≤ C.tip) := ⟨hl⟩
  have lo : Score.const a ≤ f.grade C.base C.tip := by
    rw [Score.const_le_iff,Score.level_grade]
    exact Subtype.ext (by rw [Score.coe_gradeMap,sup_comm,← sup_inf_assoc_of_le _ hl,
      inf_eq_right.mpr h]; rfl)
  have x := Score.trace_mono (Score.L1.const _) (hf.l1.grade _ _) lo
  rw [Score.trace_const,size_Icc,← Score.deg_sub hf.l1] at x
  exact (le_div_iff₀ len).mpr x

lemma value_bounds (hl : C.base ≤ C.tip) (len : 0 < C.len) (h : UnitCost f) :
    C.value f ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (sub_nonneg.mpr (h.mono hl)) len.le,(div_le_one len).mpr (h.delta hl)⟩

end Chord

/-! ## Total cost bound -/
open MeasureTheory
variable {α : Type}

private lemma intervals (F : Finset α) (l r : α → ℝ) {a b : ℝ} (h : a ≤ b)
    (hl : ∀ i ∈ F, a ≤ l i ∧ l i ≤ r i ∧ r i ≤ b)
    (hd : (F : Set α).Pairwise (fun i j ↦ r i ≤ l j ∨ r j ≤ l i)) :
    ∑ i ∈ F, (r i - l i) ≤ b - a := by
  have sub : (⋃ i ∈ F, Set.Ioc (l i) (r i)) ⊆ Set.Ioc a b :=
    Set.iUnion₂_subset fun i m ↦ Set.Ioc_subset_Ioc (hl i m).1 (hl i m).2.2
  have sep : (F : Set α).PairwiseDisjoint (fun i ↦ Set.Ioc (l i) (r i)) := by
    intro i mi j mj ne
    apply Set.disjoint_left.mpr; intro x hx hy
    rcases hd mi mj ne with le | le
    · exact hy.1.not_ge (hx.2.trans le)
    · exact hx.1.not_ge (hy.2.trans le)
  have v {x y : ℝ} (e : x ≤ y) : volume.real (Set.Ioc x y) = y - x := by
    rw [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr e)]
  rw [← v h]
  refine le_trans ?_ (measureReal_mono sub (by simp))
  rw [measureReal_biUnion_finset sep (fun _ _ ↦ measurableSet_Ioc) (by simp)]
  exact le_of_eq (sum_congr rfl (fun i m ↦ (v (hl i m).2.1).symm))

lemma UnitCost.sum_le (hf : UnitCost f) (F : Finset α) (c : α → Chord X)
    {a b} (h : a ≤ b)
    (within : ∀ i ∈ F, a ≤ (c i).base ∧ (c i).base ≤ (c i).tip ∧ (c i).tip ≤ b)
    (len : ∀ i ∈ F, 0 < (c i).len)
    (apart : (F : Set α).Pairwise (fun i j ↦ (c i).Apart (c j))) :
    ∑ i ∈ F, ((c i).value f * (c i).len) ≤ charge f b - charge f a := by
  rw [sum_congr rfl (fun i m ↦ Chord.value_mul (len i m) f)]
  refine intervals F (fun i ↦ charge f (c i).base) (fun i ↦ charge f (c i).tip)
    (hf.mono h) ?_ ?_
  · intro i m
    obtain ⟨x,y,z⟩ := within i m
    exact ⟨hf.mono x,hf.mono y,hf.mono z⟩
  exact fun _ mi _ mj ne ↦ Or.imp (fun h ↦ hf.mono h) (fun h ↦ hf.mono h) (apart mi mj ne)

end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
