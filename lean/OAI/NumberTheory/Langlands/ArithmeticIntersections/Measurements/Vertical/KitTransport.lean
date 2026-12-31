module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps

/-!
Transport and reflection of robust bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

variable [Process] [Helpers] [Finite L] [Finite L']
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {S : Set (Offer c.s p N L)} {a : Offer c.s p N L}
variable {T U : Stamp c.s p N L}
variable {J : Kit c.s p N L} {lo hi d : ℝ}

namespace Bounded

theorem rename (h : Bounded c P K J lo hi) (e : Equiv.Perm Var) :
    Bounded c P (K.rename e) (J.rename e) lo hi where
  source := h.source.rename e
  target := h.target.rename e
  sub := h.sub.rename e
  bounds g _ hg hs ha _ ht := by
    have hu := hg.union ((h.target.rename e).pull g) (ha.compat hs ((h.sub.rename e).pull g))
    rw [← total_rename hg ht e.symm, ← total_rename hu (Kit.sub_union_left.legal_stamp hg hu ht)
      e.symm, Kit.rename_union,Kit.pull_rename,Kit.rename_symm]
    have hs' := hs.rename e.symm
    have ha' := ha.rename e.symm
    simp only [Kit.pull_rename,Kit.rename_symm] at hs' ha'
    exact h.bounds g (hg.rename _) hs' ha' (ht.rename hg.toValid _)

theorem vertical (h : Bounded c P K J lo hi) (t : ℝ) :
    Bounded c (c.D.vert t P) (K.shift t) (J.shift t) lo hi where
  source := h.source.shift t
  target := h.target.shift t
  sub := h.sub.shift t
  bounds g _ hg hs ha _ ht := by
    have hu := hg.union ((h.target.shift t).pull g) (ha.compat hs ((h.sub.shift t).pull g))
    refine And.imp (c.D.vert_le_vert (-t)).mp (c.D.vert_le_vert (-t)).mp ?_
    rw [Scene.vert_shift,Scene.vert_shift,← total_vertical hg ht,
      ← total_vertical hu (Kit.sub_union_left.legal_stamp hg hu ht),
      Kit.shift_union,Kit.pull_shift,← Kit.shift_add,
      Scene.vert_pull,Scene.vert_vert, add_neg_cancel,Scene.vert_zero,Kit.shift_zero]
    have hs' := hs.shift (-t)
    have ha' := ha.shift (-t)
    simp only [Kit.pull_shift,← Kit.shift_add,add_neg_cancel,Kit.shift_zero] at hs' ha'
    exact h.bounds g (hg.shift _) hs' ha' (ht.vertical _)

/-- Independent installation: no contexts needed. -/
theorem of_empty (hg : J.Good)
    (hl : P.shift lo ≤ total c P J .one) (hh : total c P J .one ≤ P.shift hi) :
    Bounded c P Kit.empty J lo hi where
  source := Kit.good_empty
  target := hg
  sub := Kit.empty_sub
  bounds g H hH _ ha T ht := by
    rw [Kit.pull_empty,Kit.empty_apart] at ha
    have hl' := Probe.pull_mono g hl
    have hh' := Probe.pull_mono g hh
    simp only [Probe.pull_shift,total, Probe.pull_mul] at hl' hh'
    rw [total_union_one hH (hg.pull _) ha ht]
    have e : bill c (J.pull g) .one = (bill c J .one).pull g :=
      by simpa only [Stamp.pull_one] using bill_pull (c := c) hg Stamp.legal_one g
    rw [e,total,mul_right_comm,← Probe.shift_mul, ← Probe.shift_mul]
    constructor <;> gcongr

theorem empty_iff :
    Bounded c P Kit.empty J lo hi ↔
      J.Good ∧ P.shift lo ≤ total c P J .one ∧ total c P J .one ≤ P.shift hi :=
  ⟨fun h => ⟨h.target, by simpa [total_empty_one] using h.local_bounds Stamp.legal_one⟩,
   fun h => of_empty h.1 h.2.1 h.2.2⟩

end Bounded

namespace Spend

theorem rename (h : Spend c P K J d) (e : Equiv.Perm Var) :
    Spend c P (K.rename e) (J.rename e) d :=
  h.imp fun _ h => h.rename e

theorem vertical (h : Spend c P K J d) (t : ℝ) :
    Spend c (c.D.vert t P) (K.shift t) (J.shift t) d :=
  h.imp fun _ h => h.vertical t

end Spend

namespace Charge

theorem rename (h : Charge c P K S d) (e : Equiv.Perm Var) :
    Charge c P (K.rename e) ((fun a => a.rename e) '' S) d := by
  apply of_bounded (x := 0)
  rw [← Kit.rename_add]
  exact h.bounded.rename e

theorem vertical (h : Charge c P K S d) (t : ℝ) :
    Charge c (c.D.vert t P) (K.shift t) ((fun a => a.shift t) '' S) d := by
  apply of_bounded (x := 0)
  rw [← Kit.shift_add_stock]
  exact h.bounded.vertical t

omit [Process] [Helpers] in
private theorem reflect_local (h : Charge c P J S d) (hs : K.Legal S)
    (hb : Bounded c P K J lo hi) (ht : T.Legal K.osc) :
    total c P (K.add S) T ≤ (total c P K T).shift ((hi-lo+d : ℝ) : EReal) := by
  have hb' := hb.union (hb.source.add hs) Kit.sub_add (fun _ hx _ => hx)
  rw [Kit.add_union,hb.sub.union_left] at hb'
  have h₁ := (hb'.local_bounds ht).1
  have h₂ := h.local_bound (hb.sub.legal_stamp hb.source hb.target ht)
  have h₃ := (hb.local_bounds ht).2
  rw [show hi-lo+d = hi+d+(-lo) by ring,EReal.coe_add,EReal.coe_neg,
    ← Probe.shift_shift, ← Probe.shift_le_iff, EReal.coe_add, ← Probe.shift_shift]
  exact h₁.trans (h₂.trans (Probe.shift_mono h₃ le_rfl))

omit [Process] [Helpers] [Finite L] in
private theorem rename_image_self (hK : K.Good) (hs : K.Legal S) {e} (he : K.Fixes e) :
    (fun a => a.rename e) '' S = S := by
  refine Eq.trans (Set.image_congr ?_) (Set.image_id S)
  intro a ha
  refine Offer.ext rfl rfl ?_
  funext l i
  exact ((hs a ha l).dom hK.toValid i).rename_self (fun o ho => he o ho)

/-- Reflection: an old request paid for after an extension was affordable
already (add the extension budget). -/
theorem reflect {b} (h : Charge c P J S d) (hs : K.Legal S) (hb : Spend c P K J b) :
    Charge c P K S (b+d) where
  good := hb.source
  legal := hs
  bound g H hH hsH _ ht := by
    obtain ⟨x,hb⟩ := hb
    obtain ⟨e,he,ha⟩ := (K.pull g).exists_apart (J.pull g) H
    have hb' := (hb.pull g).rename e
    rw [he.rename_eq (hb.source.pull _)] at hb'
    have hu := hb'.union hH hsH ha.symm
    have h' := (h.pull g).rename e
    rw [rename_image_self (hb.source.pull _) (hs.pull g) he] at h'
    have h'' := h'.extend (ha.symm.compat hsH hb'.sub).sub_union_right hu.target
    simpa using h''.reflect_local ((hs.pull g).extend hsH (hb.source.pull _) hH) hu ht

theorem empty_iff :
    Charge c P Kit.empty S d ↔
      Kit.empty.Legal S ∧ total c P (Kit.empty.add S) .one ≤ P.shift d := by
  constructor
  · intro h
    exact ⟨h.legal, by simpa [total_empty_one] using h.local_bound Stamp.legal_one⟩
  · rintro ⟨hs,hh⟩
    refine .of_bounded (x := 0) (Bounded.of_empty (Kit.good_empty.add hs) ?_ hh)
    rw [EReal.coe_zero, Probe.shift_zero]
    exact (total_empty_one (P := P)).symm.le.trans total_add

end Charge

theorem Available.rename (h : Available c P K a) (e : Equiv.Perm Var) :
    Available c P (K.rename e) (a.rename e) := by
  simpa [Available] using h.charge.rename e

theorem Available.vertical (h : Available c P K a) (t : ℝ) :
    Available c (c.D.vert t P) (K.shift t) (a.shift t) := by
  simpa [Available] using h.charge.vertical t

variable {x : Book N} {Z : Signal p L}

theorem Supply.rename (h : Supply c P K x Z d) (e : Equiv.Perm Var) :
    Supply c P (K.rename e) x (fun l => MvPolynomial.rename e (Z l)) d := by
  simpa only [Supply,rename_full] using h.charge.rename e

theorem Supply.vertical (h : Supply c P K x Z d) (t : ℝ) :
    Supply c (c.D.vert t P) (K.shift t) (higher t x) Z d := by
  simpa only [Supply,higher,shift_full] using h.charge.vertical t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
