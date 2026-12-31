module

public import OAI.NumberTheory.Langlands.PolarBasic
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Block coordinates

Coordinate calculus for split rays in P1 separation, via retracts in
the row category. Any nonempty mask of slots can be collapsed to one slot,
uniquely up to iso. We use this to project on the low speeds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open scoped Ac

variable {C : Ac} [Tensor C] [Rows C]
variable {A B : Row C}

/-- A nonempty direct summand. -/
structure Slot (A : Row C) where
  row : Row C
  same : A.Same row
  out : Mor A.obj row.obj
  inc : Mor row.obj A.obj
  retract : inc ≫ₐ out = aid _

namespace Slot
variable (p q : Slot A)

lemma like : p.row.Same q.row := p.same.symm.trans q.same
def proj : A.Proj p.row := ⟨p.out, p.same, p.inc, p.retract⟩

def e := p.out ≫ₐ p.inc

lemma e_out : p.e ≫ₐ p.out = p.out := by rw [e, Mor.seq_assoc, retract, Mor.seq_aid]
lemma inc_e : p.inc ≫ₐ p.e = p.inc := by rw [e, ← Mor.seq_assoc, retract, Mor.aid_seq]

lemma row_nonzero (A : Row C) : aid A.obj ≠ 0 := by
  intro h
  have hz {X} (f : Mor A.obj X) : f = 0 := by
    rw [← Mor.aid_seq f, h, Mor.zero_seq]
  have k := Row.Same.refl A
  have hs : aid k.sum.obj = 0 := bip.ext_out ((hz _).trans (hz _).symm) ((hz _).trans (hz _).symm)
  let i : A.Iso k.sum := ⟨⟨0, 0, by rw [h, Mor.zero_seq], by rw [hs, Mor.zero_seq]⟩, k.left⟩
  have hd := i.dim_eq
  rw [Row.dim_sum] at hd
  exact A.dim_ne_zero (by linarith)


lemma nonzero : p.e ≠ 0 := by
  intro h
  apply row_nonzero p.row
  rw [← p.retract, ← p.e_out, h, Mor.zero_seq, Mor.seq_zero]

lemma change_aux (h : p.e = q.e) :
    (p.inc ≫ₐ q.out) ≫ₐ (q.inc ≫ₐ p.out) = aid _ := by
  rw [Mor.seq_assoc, ← Mor.seq_assoc q.out, ← e, ← h, e_out, retract]

/-- Same slot up to choice of coordinates. -/
def changeIso (h : p.e = q.e) : p.row.Iso q.row :=
  ⟨⟨_, _, change_aux p q h, change_aux q p h.symm⟩, p.like q⟩

lemma change_proj (h : p.e = q.e) :
    p.proj.seq (p.changeIso q h).proj = q.proj := by
  suffices z : p.out ≫ₐ p.inc ≫ₐ q.out = q.out by
    have hx {X Y : Row C} {u v : X.Proj Y} (hh : u.hom = v.hom) : u = v := by
      cases u; cases v; congr
    exact hx z
  rw [← Mor.seq_assoc, ← e, h, e_out]

structure Apart : Prop where
  lr : p.inc ≫ₐ q.out = 0
  rl : q.inc ≫ₐ p.out = 0

variable {p q}

lemma Apart.symm (h : p.Apart q) : q.Apart p := ⟨h.rl, h.lr⟩

lemma orthogonal_iff : p.inc ≫ₐ q.out = 0 ↔ p.e ≫ₐ q.e = 0 := by
  constructor
  · intro h
    rw [e, e, Mor.seq_assoc, ← Mor.seq_assoc p.inc, h, Mor.zero_seq, Mor.seq_zero]
  · intro h
    rw [← p.inc_e, ← q.e_out, Mor.seq_assoc, ← Mor.seq_assoc p.e, h, Mor.zero_seq, Mor.seq_zero]


def Apart.sum (h : p.Apart q) : Slot A :=
  ⟨_, p.same.trans (p.like q).left, bip.lift p.out q.out, bip.desc p.inc q.inc, by
    apply bip.ext_in
    · apply bip.ext_out <;> simp [retract, h.rl]
    · apply bip.ext_out <;> simp [retract, h.lr]⟩

lemma Apart.e_sum (h : p.Apart q) : h.sum.e = p.e + q.e := bip.lift_desc ..

def Apart.fork (h : p.Apart q) (ht : p.e + q.e = aid _) : A.Fork :=
  ⟨_, _, p.like q, ⟨⟨_, _, h.e_sum.trans ht, h.sum.retract⟩, h.sum.same⟩⟩

def full (A : Row C) : Slot A := ⟨A, .rfl, aid _, aid _, Mor.aid_seq _⟩

lemma e_full (A : Row C) : (full A).e = aid _ := Mor.aid_seq _

def mul (p : Slot A) (q : Slot B) : Slot (A * B) :=
  ⟨_, p.same.mul q.same, p.out ⊗ₐ q.out, p.inc ⊗ₐ q.inc, by
    rw [tMap_seq_tMap, retract, retract, tMap_aid]; rfl⟩

lemma e_mul (p : Slot A) (q : Slot B) : (p.mul q).e = p.e ⊗ₐ q.e := tMap_seq_tMap ..

def under (p : Slot A) (q : Slot p.row) : Slot A :=
  ⟨_, p.same.trans q.same, p.out ≫ₐ q.out, q.inc ≫ₐ p.inc, by
    rw [Mor.seq_assoc, ← Mor.seq_assoc p.inc, retract, Mor.aid_seq, retract]⟩

lemma e_under (p : Slot A) (q : Slot p.row) :
    (p.under q).e = p.out ≫ₐ q.e ≫ₐ p.inc := by simp [e, under]


lemma under_same (p : Slot A) (q r : Slot p.row) :
    (p.under q).inc ≫ₐ (p.under r).out = q.inc ≫ₐ r.out := by
  simp only [under]
  rw [Mor.seq_assoc, ← Mor.seq_assoc p.inc, retract, Mor.aid_seq]

lemma Apart.under (h : p.Apart q) (r : Slot p.row) (s : Slot q.row) :
    (p.under r).Apart (q.under s) := by
  constructor
  · simp only [Slot.under]
    rw [Mor.seq_assoc, ← Mor.seq_assoc p.inc, h.lr, Mor.zero_seq, Mor.seq_zero]
    rfl
  · simp only [Slot.under]
    rw [Mor.seq_assoc, ← Mor.seq_assoc q.inc, h.rl, Mor.zero_seq, Mor.seq_zero]
    rfl

def move (f : A.Iso B) : Slot B :=
  ⟨_, f.same.symm, f.inv, f.hom, f.hom_inv⟩
def fst (h : A.Same B) : Slot h.sum :=
  ⟨_, h.left.symm, bip.fst, bip.inl, bip.inl_fst ..⟩
def snd (h : A.Same B) : Slot h.sum :=
  ⟨_, h.right.symm, bip.snd, bip.inr, bip.inr_snd ..⟩
lemma apart_sum (h : A.Same B) : (fst h).Apart (snd h) :=
  ⟨bip.inl_snd .., bip.inr_fst ..⟩

end Slot

structure Frame (A : Row C) (ι : Type*) [Fintype ι] where
  piece : ι → Slot A
  orth {i j} : i ≠ j → (piece i).inc ≫ₐ (piece j).out = 0
  total : ∑ i, (piece i).e = aid _

namespace Frame

open CategoryTheory.Langlands

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (F : Frame A ι) (G : Frame B κ)


def mask (s : Finset ι) := ∑ i ∈ s, (F.piece i).e

lemma mask_orth {s t : Finset ι} (h : Disjoint s t) : F.mask s ≫ₐ F.mask t = 0 := by
  rw [mask, mask, Mor.sum_seq]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Mor.seq_sum]
  exact Finset.sum_eq_zero fun j hj =>
    Slot.orthogonal_iff.mp (F.orth (fun hij => Finset.disjoint_left.mp h hi (hij ▸ hj)))

lemma apart {s t : Finset ι} (h : Disjoint s t)
    {p q : Slot A} (hp : p.e = F.mask s) (hq : q.e = F.mask t) :
    p.Apart q :=
  ⟨Slot.orthogonal_iff.mpr (by rw [hp, hq, F.mask_orth h]),
   Slot.orthogonal_iff.mpr (by rw [hp, hq, F.mask_orth h.symm])⟩

/-- Collapse a mask while tracking data composable under slot sum. -/
lemma collapse (P : Finset ι → Slot A → Prop)
    (one : ∀ i, P {i} (F.piece i))
    (pair : ∀ [DecidableEq ι] {i : ι} {s : Finset ι} {p : Slot A}
        (h : (F.piece i).Apart p),
      i ∉ s → p.e = F.mask s → P {i} (F.piece i) → P s p → P (insert i s) h.sum)
    {s : Finset ι} (hs : s.Nonempty) :
    ∃ p : Slot A, p.e = F.mask s ∧ P s p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    have he : (F.piece i).e = F.mask {i} := by simp [mask]
    rcases s.eq_empty_or_nonempty with rfl | h
    · rw [show insert i (∅ : Finset ι) = {i} by simp]
      exact ⟨_, he, one i⟩
    obtain ⟨p, hp, hP⟩ := ih h
    have a := F.apart (Finset.disjoint_singleton_left.mpr hi) he hp
    exact ⟨a.sum, by simp [a.e_sum, hp, mask, hi], pair a hi hp (one i) hP⟩

lemma slot {s : Finset ι} (hs : s.Nonempty) : ∃ p : Slot A, p.e = F.mask s := by
  simpa using F.collapse (fun _ _ => True) (by simp) (by simp) hs

def single (A : Row C) : Frame A Unit where
  piece _ := Slot.full A
  orth := by simp
  total := by simp [Slot.e_full]

lemma total_under (p : Slot A) (G : Frame p.row ι) :
    ∑ i, (p.under (G.piece i)).e = p.e := by
  simp_rw [Slot.e_under]
  rw [← Mor.seq_sum, ← Mor.sum_seq, G.total, Mor.aid_seq]
  rfl

def act (f : A.Iso B) : Frame B ι where
  piece i := (Slot.move f).under (F.piece i)
  orth h := (Slot.under_same ..).trans (F.orth h)
  total := (total_under (Slot.move f) F).trans f.inv_hom

lemma total_sum (h : A.Same B) :
    ∑ k, (Sum.elim (fun i => (Slot.fst h).under (F.piece i))
      (fun j => (Slot.snd h).under (G.piece j)) k).e = aid _ := by
  rw [Fintype.sum_sum_type]
  exact (congrArg₂ (· + ·) (total_under (Slot.fst h) F) (total_under (Slot.snd h) G)).trans
    (bip.total ..)


def sum (h : A.Same B) : Frame h.sum (ι ⊕ κ) where
  piece := Sum.elim (fun i => (Slot.fst h).under (F.piece i))
    (fun j => (Slot.snd h).under (G.piece j))
  orth := by
    rintro (i|i) (j|j) hij
    · exact (Slot.under_same (Slot.fst h) (F.piece i) (F.piece j)).trans
        (F.orth (fun h => hij (congrArg _ h)))
    · exact ((Slot.apart_sum h).under (F.piece i) (G.piece j)).lr
    · exact ((Slot.apart_sum h).under (F.piece j) (G.piece i)).rl
    · exact (Slot.under_same (Slot.snd h) (G.piece i) (G.piece j)).trans
        (G.orth (fun h => hij (congrArg _ h)))
  total := F.total_sum G h

lemma mask_product (s : Finset ι) (t : Finset κ) :
    ∑ k ∈ s ×ˢ t, ((F.piece k.1).mul (G.piece k.2)).e = F.mask s ⊗ₐ G.mask t := by
  simp_rw [Finset.sum_product, Slot.e_mul, mask, sum_tMap, tMap_sum]

lemma orth_mul {x y : ι × κ} (h : x ≠ y) :
    ((F.piece x.1).mul (G.piece x.2)).inc ≫ₐ ((F.piece y.1).mul (G.piece y.2)).out = 0 := by
  simp only [Slot.mul]
  erw [tMap_seq_tMap]
  by_cases h₁ : x.1 = y.1
  · rw [G.orth (fun h₂ => h (Prod.ext h₁ h₂)), tMap_zero]
    rfl
  · rw [F.orth h₁, zero_tMap]
    rfl


def mul : Frame (A * B) (ι × κ) where
  piece k := (F.piece k.1).mul (G.piece k.2)
  orth := F.orth_mul G
  total := by
    rw [← Finset.univ_product_univ, mask_product, mask, mask, F.total, G.total, tMap_aid]
    rfl

end Frame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
