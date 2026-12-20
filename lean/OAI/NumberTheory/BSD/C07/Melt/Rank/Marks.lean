module

public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Widths.Add
public import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Mark choices for trial cards

Pick a pencil at each permissible width and a product expansion
of each entry in a triple diagonal-width piece. These choices need
no naturality. Used via their existence/defining relations.

Also the geometry of the two-step entries and room to maneuver.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Rank

open IntermediateField
-- For performance of Kalg synthesis
attribute [-instance] instSMulSubtypeMem instMulActionSubtypeMem instDistribMulActionSubtypeMem
  instSMulWithZeroSubtypeMem instMulActionWithZeroSubtypeMem instModuleSubtypeMem instAlgebraSubtypeMem

/-- Deterministically chosen pencil on a width, when one exists. -/
def pen (E : Geo) (W : Width) : Bool → MarkVal :=
  Classical.epsilon fun p => (∀ i, p i ∈ marks E W) ∧ NoBase (p false) (p true)

def Pen (E : Geo) (W : Width) : Prop :=
  (∀ i, pen E W i ∈ marks E W) ∧ NoBase (pen E W false) (pen E W true)

theorem pen_spec [MarkAPI] (E : Geo) {c : Color} {x : MarkRow}
    (hx : GoodRow c x) {q : ℚ} (hq : 0 < q) : Pen E (q • FMat.outer x) := by
  obtain ⟨p, hp, r, hr, h⟩ := exists_row_pencil E hx hq
  unfold Pen pen
  have hh : ∃ f : Bool → MarkVal, (∀ i, f i ∈ marks E (q • FMat.outer x)) ∧
      NoBase (f false) (f true) :=
    ⟨(fun | false => p | true => r), (fun | false => hp | true => hr), h⟩
  exact Classical.epsilon_spec hh

/-- One term of a decomposed entry. -/
structure Slip where
  y : MarkVal
  z : MarkVal
  p : MarkVal

def Slip.entry (s : Slip) : MarkVal := s.y * s.z * s.p

def Slip.Valid (E : Geo) (A B C : Width) (s : Slip) : Prop :=
  s.y ∈ marks E A ∧ s.z ∈ marks E B ∧ s.p ∈ marks E C

def Ink (E : Geo) (A B C : Width) (m : MarkVal) (l : List Slip) : Prop :=
  (∀ s ∈ l, Slip.Valid E A B C s) ∧ (l.map Slip.entry).sum = m

/-- Deterministically chosen decomposition, when one exists. -/
def slips (E : Geo) (A B C : Width) (m : MarkVal) : List Slip :=
  Classical.epsilon (Ink E A B C m)

variable {E : Geo} {A B C : Width}

private theorem add_ink (a b : MarkVal)
    (ha : ∃ l, Ink E A B C a l) (hb : ∃ l, Ink E A B C b l) :
    ∃ l, Ink E A B C (a + b) l := by
  obtain ⟨l, hl, rfl⟩ := ha
  obtain ⟨l', hl', rfl⟩ := hb
  refine ⟨l ++ l', fun s hs => (List.mem_append.mp hs).elim (hl s) (hl' s), ?_⟩
  rw [List.map_append, List.sum_append]

private theorem marks_pair [MarkAPI] {I J : Scope} (ha : GoodWidthIn I A)
    (hb : GoodWidthIn J B) (hd : Disjoint I J) :
    marks E (A + B) = marks E A * marks E B :=
  sections_add_of_disjoint E ha.1.toRawWidth hb.1.toRawWidth ha.2 hb.2 hd

theorem slips_spec [MarkAPI] {I J K : Scope} (ha : GoodWidthIn I A)
    (hb : GoodWidthIn J B) (hc : GoodWidthIn K C)
    (h₁ : Disjoint I J) (h₂ : Disjoint (I ∪ J) K)
    {m : MarkVal} (hm : m ∈ marks E (A + B + C)) :
    Ink E A B C m (slips E A B C m) := by
  have hab : GoodWidthIn (I ∪ J) (A + B) :=
    .add (ha.mono Finset.subset_union_left) (hb.mono Finset.subset_union_right)
  rw [marks_pair hab hc h₂, marks_pair ha hb h₁] at hm
  apply Classical.epsilon_spec
  refine Submodule.mul_induction_on hm ?_ add_ink
  intro d hd c hc
  refine Submodule.mul_induction_on hd ?_ ?_
  · intro a ha b hb
    refine ⟨[⟨a, b, c⟩], ?_, ?_⟩
    · rw [List.forall_mem_singleton]
      exact ⟨ha,hb,hc⟩
    · rw [List.map_singleton, List.sum_singleton]; rfl
  · intro a b hia hib
    rw [add_mul]
    exact add_ink _ _ hia hib

end OAI.NumberTheory.BSD.C07.Rank

namespace OAI.NumberTheory.BSD.C07.Rank

open scoped ComplexOrder

/-- Valid weight with PD margin over a reference level. -/
structure Clear (J : Scope) (L W : Width) : Prop where
  valid : GoodWidthIn J W
  pd : (W - L).PD J

/-- Valid PSD increment. -/
structure Up (J : Scope) (W : Width) : Prop where
  valid : GoodWidthIn J W
  nonneg : 0 ≤ W

variable {I J : Scope} {E : Geo} {L L' U V W : Width}

lemma Up.add (h : Up J U) (g : Up J V) : Up J (U + V) :=
  ⟨h.valid.add g.valid, add_nonneg h.nonneg g.nonneg⟩

lemma Up.mono (h : Up I U) (hij : I ⊆ J) : Up J U := ⟨h.valid.mono hij, h.nonneg⟩

lemma Clear.add (h : Clear J L U) (g : Up J W) : Clear J L (U + W) := by
  refine ⟨h.valid.add g.valid, ?_⟩
  rw [add_sub_right_comm]
  exact h.pd.add_psd g.valid.2 (FMat.nonneg_iff.mp g.nonneg)

lemma Clear.union (h : Clear I L U) (g : Clear J L' V) :
    Clear (I ∪ J) (L + L') (U + V) := by
  refine ⟨(h.valid.mono Finset.subset_union_left).add (g.valid.mono Finset.subset_union_right), ?_⟩
  rw [add_sub_add_comm]
  exact h.pd.add_union g.pd

abbrev Index₂ := Bool × Bool

/-- Two ray steps. -/
structure Spout where
  y : Width
  z : Width

namespace Spout

variable (s : Spout)

def inc : Width := s.y + s.z

/-- Two-step entry. -/
def ink (E : Geo) (β : Index₂) : MarkVal := pen E s.z β.2 * pen E s.y β.1

structure Valid (E : Geo) (J : Scope) : Prop where
  yUp : Up J s.y
  zUp : Up J s.z
  yPen : Pen E s.y
  zPen : Pen E s.z

variable {s}

lemma Valid.mono (h : s.Valid E I) (hij : I ⊆ J) : s.Valid E J :=
  ⟨h.yUp.mono hij, h.zUp.mono hij, h.yPen, h.zPen⟩

lemma Valid.up (h : s.Valid E J) : Up J s.inc := h.yUp.add h.zUp

lemma Valid.mem [MarkAPI] (h : s.Valid E J) (β : Index₂) :
    s.ink E β ∈ marks E s.inc := by
  rw [inc, add_comm]
  exact mul_mem_sections (h.zPen.1 _) (h.yPen.1 _)

/-- Ready to pour: a ray pair together with (i) intended high
width after pour and (ii) PD room to ensure row surjectivity. -/
structure Ready (s : Spout) (E : Geo) (J : Scope) (L U V : Width) : Prop extends s.Valid E J where
  sub : V - U = s.inc
  back : Clear J L (U - s.inc)

namespace Ready

variable (h : s.Ready E J L U V)
include h

lemma dst_eq : V = U + s.inc := by rw [← h.sub, add_sub_cancel]

lemma src : Clear J L U := sub_add_cancel U s.inc ▸ h.back.add h.toValid.up

lemma mid : Clear J L (U + s.y) := h.src.add h.yUp

lemma dst : Clear J L V := by rw [h.dst_eq]; exact h.src.add h.toValid.up

lemma y : Clear J L (U - s.y) := by
  simpa only [inc, ← sub_sub, sub_add_cancel] using h.back.add h.zUp

lemma z : Clear J L (U + s.y - s.z) := by
  have e : U + s.y - s.z = U - s.inc + s.y + s.y := by unfold inc; abel
  rw [e]
  exact (h.back.add h.yUp).add h.yUp

lemma add (g : Up J W) {V' : Width} (e : V' = V + W) :
    s.Ready E J L (U + W) V' := by
  refine ⟨h.toValid, ?_, ?_⟩
  · rw [e, add_sub_add_right_eq_sub, h.sub]
  · rw [add_sub_right_comm]
    exact h.back.add g

end Ready

end Spout

/-- Front ray pair and its clearing (to diagonal high) complementary pair. -/
structure Pour where
  front : Spout
  aft : Spout

namespace Pour

variable (p : Pour)

def inc : Width := p.front.inc + p.aft.inc

/-- Through-entry. -/
def ink (E : Geo) (α β : Index₂) : MarkVal := p.aft.ink E α * p.front.ink E β

structure Ready (E : Geo) (J : Scope) (L D F H : Width) : Prop where
  front : p.front.Ready E J L D F
  aft : p.aft.Valid E J
  high : H - F = p.aft.inc

variable {p} {D F H : Width}

namespace Ready

variable (h : p.Ready E J L D F H)
include h

lemma sub : H - D = p.inc := by rw [inc, ← h.high, ← h.front.sub]; abel

lemma base : Clear J L D := h.front.src

lemma step : Clear J L F := h.front.dst

lemma top : Clear J L H := by
  have : H = F + p.aft.inc := by rw [← h.high, add_sub_cancel]
  rw [this]
  exact h.step.add h.aft.up

lemma mem [MarkAPI] (α β : Index₂) : p.ink E α β ∈ marks E p.inc := by
  rw [inc, add_comm]
  exact mul_mem_sections (h.aft.mem _) (h.front.toValid.mem _)

lemma union (g : Clear I L' W) :
    p.Ready E (J ∪ I) (L + L') (D + W) (F + W) (H + W) := by
  refine ⟨⟨h.front.toValid.mono Finset.subset_union_left, ?_, ?_⟩,
    h.aft.mono Finset.subset_union_left, ?_⟩
  · rw [add_sub_add_right_eq_sub, h.front.sub]
  · rw [add_sub_right_comm]
    exact h.front.back.union g
  · rw [add_sub_add_right_eq_sub, h.high]

lemma union' (g : Clear I L' W) :
    p.Ready E (I ∪ J) (L' + L) (W + D) (W + F) (W + H) := by
  rw [Finset.union_comm, add_comm L', add_comm W, add_comm W, add_comm W]
  exact h.union g

end Ready

lemma ready {b l : ℚ}
    (hf : p.front.Valid E J) (ha : p.aft.Valid E J)
    (hd : GoodWidthIn J D) (hpd : D.PD J)
    (h : p.inc = b • D) (hlt : 0 < 1 - b - l)
    (hL : L = l • D) (hF : F = D + p.front.inc) (hH : H = (1+b) • D) :
    p.Ready E J L D F H := by
  subst L F H
  refine ⟨⟨hf, add_sub_cancel_left .., ?_⟩, ha, ?_⟩
  · have clear : Clear J (l • D) (D - p.inc) := by
      refine ⟨hd.sub (hf.up.valid.add ha.up.valid), ?_⟩
      have e : D - p.inc - l • D = (1 - b - l) • D := by
        rw [h, sub_smul, sub_smul, one_smul]
      rw [e, ← Rat.cast_smul_eq_qsmul ℝ]
      exact hpd.smul (Rat.cast_pos.mpr hlt)
    simpa only [inc, ← sub_sub, sub_add_cancel] using clear.add ha.up
  · rw [add_smul, one_smul, ← h, inc, ← add_assoc, add_sub_cancel_left]

end Pour

end OAI.NumberTheory.BSD.C07.Rank
