module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Gauge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Late
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.MeshInd
import Mathlib.Tactic.Linarith

/-!
# Prefix strength and the gauge test

A restriction flag with sections. Weighted prefix bounds on inputs.
Test arrows for preserving strength on tail projectors; proof by
mesh difference with arbitrarily small loss in delay.

A gauge presents exactly this strength if it and its inverse have
good bounds costing the corresponding prefix or tail size.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

variable {B : Cloud}
variable {X Y Z : B.N}
local notation "R" => B.R.active.wr

local notation "Δ" => B.W.Delay

lemma wr_sub (f g : B.W.Mat X Y) (Z : B.N) : R (f - g) Z = R f Z - R g Z := by
  rw [eq_sub_iff_add_eq, ← Active.wr_add, sub_add_cancel]

structure Flag (T : ℝ → B.N) where
  C (a b : ℝ) : B.W.Mat (T a) (T b)
  I (b a : ℝ) : B.W.Mat (T b) (T a)
  self {a} (ha : 0 < a) : C a a = aid _
  sec {a b} (hb : 0 < b) (ha : b ≤ a) : I b a ≫ₐ C a b = aid _
  trans {a b l} (hl : 0 < l) (hb : l ≤ b) (ha : b ≤ a) :
    C a b ≫ₐ C b l = C a l

namespace Flag
variable {T : ℝ → B.N} (F : Flag T) {a b l c d : ℝ}

def tail (a b : ℝ) : B.W.Mat (T a) (T a) :=
  aid _ - F.C a b ≫ₐ F.I b a

lemma off (hb : 0 < b) (ha : b ≤ a) : F.tail a b ≫ₐ F.C a b = 0 := by
  rw [tail, Mor.sub_seq, Mor.aid_seq, Mor.seq_assoc, F.sec hb ha, Mor.seq_aid, sub_self]

lemma clip (hl : 0 < l) (hb : l ≤ b) (ha : b ≤ a) :
    F.I b a ≫ₐ F.C a l = F.C b l := by
  rw [← F.trans hl hb ha, ← Mor.seq_assoc, F.sec (hl.trans_le hb) ha, Mor.aid_seq]

lemma mute (hl : 0 < l) (hb : l ≤ b) (ha : b ≤ a) :
    F.tail a b ≫ₐ F.C a l = 0 := by
  rw [← F.trans hl hb ha, ← Mor.seq_assoc, F.off (hl.trans_le hb) ha, Mor.zero_seq]

def Strong (c : ℝ) (x : B.W.Mat X (T a)) (d : ℝ) : Prop :=
  ∀ ⦃l⦄, 0 < l → l ≤ a → Δ (x ≫ₐ F.C a l) (d - c*l)

variable {F} {x : B.W.Mat X (T a)}

lemma Strong.all (h : F.Strong c x d) (ha : 0 < a) : Δ x (d - c*a) := by
  simpa only [F.self ha, Mor.seq_aid] using h ha le_rfl

lemma Strong.cut (h : F.Strong c x d) (hab : b ≤ a) :
    F.Strong c (x ≫ₐ F.C a b) d := by
  intro l hl hb
  rw [Mor.seq_assoc, F.trans hl hb hab]
  exact h hl (hb.trans hab)

lemma Strong.enter (h : F.Strong c x d) (hc : 0 ≤ c) (ha : 0 < a) (hb : a ≤ b) :
    F.Strong c (x ≫ₐ F.I a b) d := by
  intro l hl hbl
  rw [Mor.seq_assoc]
  rcases le_total l a with e|e
  · rw [F.clip hl e hb]
    exact h hl e
  · exact (dR (h.all ha) _).mono (by linarith [mul_le_mul_of_nonneg_left e hc])

variable [B.Central]

lemma Strong.test {z : B.W.Mat (T a) Y} (h : F.Strong c x d)
    (hc : 0 < c) (ha : 0 < a) (t : ℝ)
    (h0 : Δ z t)
    (ht : ∀ j, 0 < j → j ≤ a → Δ (F.tail a j ≫ₐ z) (t+c*j)) :
    Δ (x ≫ₐ z) (d+t) := by
  let y l := (x ≫ₐ F.C a l) ≫ₐ F.I l a
  have ya : y a = x := by
    have e := F.sec ha le_rfl
    rw [F.self ha, Mor.seq_aid] at e
    dsimp [y]; rw [F.self ha, e, Mor.seq_aid, Mor.seq_aid]
  have hy l hl hla : Δ (y l) (d-c*l) := dR (h hl hla) _
  apply B.W.delay_closed
  intro r hr
  let δ := (d+t-r)/c
  have hd : 0 < δ := div_pos (by linarith) hc
  have he : δ*c=d+t-r := div_mul_cancel₀ _ hc.ne'
  rw [← ya]
  refine mesh_ind ha.le hd (fun l => 0 < l → Δ (y l ≫ₐ z) r) (by simp) ?_ ha
  intro j l hj hjl hla hlδ ih hl
  have yl := hy l hl hla
  have few := mul_le_mul_of_nonneg_right hlδ hc.le
  rcases hj.eq_or_lt with e|hj
  · subst j
    exact (yl.seq h0).mono (by linarith)
  have hja := hjl.le.trans hla
  have yd := dSub yl ((hy j hj hja).mono (by
    linarith [mul_le_mul_of_nonneg_left hjl.le hc.le]))
  have eq : (y l-y j) ≫ₐ F.C a j = 0 := by
    dsimp [y]
    rw [Mor.sub_seq, Mor.seq_assoc, Mor.seq_assoc (_ ≫ₐ F.C a j),
      F.clip hj hjl.le hla, F.sec hj hja, Mor.seq_aid,
      Mor.seq_assoc, F.trans hj hjl.le hla, sub_self]
  have e' : (y l-y j) ≫ₐ F.tail a j = y l-y j := by
    rw [tail, Mor.seq_sub, Mor.seq_aid, ← Mor.seq_assoc, eq, Mor.zero_seq, sub_zero]
  have v := yd.seq (ht j hj hja)
  replace v := v.mono (show r ≤ _ by linarith)
  rw [← Mor.seq_assoc, e', Mor.sub_seq] at v
  simpa only [sub_add_cancel] using dAdd v (ih hj)

/-- The gauge handles the flag exactly at slope c. -/
structure Controls (F : Flag T) (c : ℝ) (G : Gauge (T a)) : Prop where
  pos : 0 < c
  size : 0 < a
  lo {l : ℝ} (hl : 0 < l) (ha : l ≤ a) : Δ (F.tail a l ≫ₐ G.g) (c*l)
  high : F.Strong c G.h G.k

variable {G : Gauge (T a)}

lemma Controls.iff (h : F.Controls c G) :
    Δ (x ≫ₐ G.g) d ↔ F.Strong c x d := by
  constructor
  · intro e l hl ha
    apply (B.W.period_scalar G.k X).reaches.delay_right G.nonneg
    have k := e.seq (h.high hl ha)
    rw [Mor.seq_assoc, ← Mor.seq_assoc G.g, G.gh, ← Mor.seq_assoc, ← B.W.scalar_seq,
      Mor.seq_assoc] at k
    exact k.mono (by linarith)
  · intro e
    have a := e.test h.pos h.size 0 (z := G.g) (Wires.delay_nonpos le_rfl)
      (fun j hj ha => by rw [zero_add]; exact h.lo hj ha)
    rwa [add_zero] at a

lemma Controls.through (h : F.Controls c G) (y : B.W.Mat X (T a)) (d : ℝ) :
    F.Strong c (y ≫ₐ G.h) (d+G.k) ↔ Δ y d := by
  rw [← h.iff, Mor.seq_assoc, G.hg]
  have t := B.W.period_scalar G.k (T a)
  exact ⟨fun e => t.reaches.delay_left rfl G.nonneg e, fun e => e.seq t.delay⟩

omit [B.Central] in
def extBy (F : Flag T) (X : B.N) : Flag (fun t => T t ⊗ₒ X) where
  C a b := R (F.C a b) X
  I b a := R (F.I b a) X
  self ha := by rw [F.self ha, Active.wr_aid]
  sec hb ha := by rw [← Active.wr_seq, F.sec hb ha, Active.wr_aid]
  trans hl hb ha := by rw [← Active.wr_seq, F.trans hl hb ha]

lemma Controls.wr (h : F.Controls c G) (X : B.N) :
    (F.extBy X).Controls c (G.extBy X) where
  pos := h.pos
  size := h.size
  lo hl ha := by
    simpa only [tail, extBy, Gauge.extBy, Active.wr_seq, wr_sub, Active.wr_aid]
      using dWr (h.lo hl ha) X
  high := by
    intro l hl ha
    simpa only [extBy, Gauge.extBy, Active.wr_seq] using dWr (h.high hl ha) X

end Flag

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
