module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Foot

/-! # Tight pages and fees -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {G : Coef}

variable (D : Desk)

/-- Pages with markers in their reference apertures. -/
def Bound (c : D.U) : Prop := c.2 = 0

variable {D} {c d : D.U}

theorem Bound.dry (h : D.Bound c) : Dry c := fun x => by
  change (c.2 x).2 = 0
  rw [h]
  rfl

theorem Bound.frame (h : D.Bound c) (x) : D.Frame x (D.ref x) c := by
  refine ⟨h.dry,?_⟩
  change D.ref x + (c.2 x).1 = D.ref x
  rw [h,show ((0 : Q →₀ (ℝ × ℝ)) x).1 = 0 from rfl,add_zero]

theorem Bound.add (h : D.Bound c) (g : D.Bound d) : D.Bound (c+d) := by
  change c.2+d.2 = 0; rw [h,g,add_zero]

theorem Bound.sup (h : D.Bound c) (g : D.Bound d) : D.Bound (c ⊔ d) := by
  change c.2 ⊔ d.2 = 0; rw [h,g,sup_idem]

variable (D)

/-- Group on the reference apertures. -/
def tight : AddSubgroup (D.Folio G) where
  carrier := {v | ∃ c, D.Bound c ∧ v ∈ D.sheet c}
  zero_mem' := ⟨0,rfl,AddSubgroup.zero_mem _⟩
  add_mem' := by
    rintro _ _ ⟨_,h,hv⟩ ⟨_,k,hw⟩
    exact ⟨_,h.sup k,AddSubgroup.add_mem _ (D.sheet_mono le_sup_left hv)
      (D.sheet_mono le_sup_right hw)⟩
  neg_mem' := by
    rintro _ ⟨_,h,hv⟩; exact ⟨_,h,AddSubgroup.neg_mem _ hv⟩

abbrev Book (G : Coef) : Type := D.tight (G := G)

theorem spine (v : D.Book G) (x) : v.val ∈ D.initial x (D.ref x) := by
  obtain ⟨_,h,hv⟩ := v.prop
  exact (h.frame x).initial hv

/-- Operator families on this smaller group. -/
abbrev Keys := (G : Coef) → AddMonoid.End (D.Book G)

variable {D}

/-- Paying a fee, tested on reference pages only. -/
def Tone (i : ℕ) (A : D.Pool) (P : Pin) : Prop :=
  ∀ ⦃G : Coef⦄ ⦃c⦄ ⦃v⦄, D.Bound c → v ∈ D.sheet c →
    A G v ∈ D.sheet (c+D.fare i P)

variable {i : ℕ} {A B : D.Pool} {P P' : Pin}

theorem Tone.tight (h : Tone i A P) {v : D.Folio G} (hv : v ∈ D.tight) :
    A G v ∈ D.tight := by
  obtain ⟨_,hc,hv⟩ := hv
  exact ⟨_,hc.add (by rfl),h hc hv⟩

/-- Restrict under a fee guarantee. -/
def Tone.key (h : Tone i A P) : D.Keys := fun G =>
  (AddMonoidHom.codRestrict ((A G).comp D.tight.subtype) D.tight
    (fun v => h.tight v.prop))

theorem Tone.mono (h : Tone i A P) (k : P ≤ P') : Tone i A P' :=
  fun _ _ _ hc hv => D.sheet_mono (add_le_add le_rfl (D.fare_mono i k)) (h hc hv)

theorem sheet_fold {v : D.Folio G} (h : v ∈ D.sheet c) (g : v ∈ D.sheet d) :
    v ∈ D.sheet (c ⊓ d) := D.fold h g

namespace Tone

theorem inf (h : Tone i A P) (k : Tone i A P') : Tone i A (P ⊓ P') := by
  intro _ _ _ hc hv
  rw [fare_inf,add_inf]
  exact sheet_fold (h hc hv) (k hc hv)

theorem zero : Tone i (0 : D.Pool) P :=
  fun _ _ _ _ _ => AddSubgroup.zero_mem _

theorem one : Tone i (1 : D.Pool) 0 := by
  intro _ _ _ _ hv
  rw [map_zero,add_zero]
  exact hv

theorem neg (h : Tone i A P) : Tone i (-A) P :=
  fun _ _ _ hc hv => AddSubgroup.neg_mem _ (h hc hv)

theorem add (h : Tone i A P) (k : Tone i B P) : Tone i (A+B) P :=
  fun _ _ _ hc hv => AddSubgroup.add_mem _ (h hc hv) (k hc hv)

theorem mul (h : Tone i A P) (k : Tone i B P') : Tone i (A*B) (P+P') := by
  intro _ _ _ hc hv
  rw [add_comm P, map_add, ← add_assoc]
  exact h (hc.add (by rfl)) (k hc hv)

/-- Move fee test between two ambient representatives agreeing on tight. -/
theorem switch (h : Tone i A P)
    (k : ∀ G (v : D.Book G), A G v.val = B G v.val) :
    Tone i B P := by
  intro G c v hc hv
  have he : A G v = B G v := k G ⟨v,_,hc,hv⟩
  exact he ▸ h hc hv

end Tone

/-- A local ambient operator with a guaranteed fee. -/
structure Mark (i : ℕ) (A : D.Pool) (P : Pin) : Prop where
  tone : Tone i A P
  foot : ∃ S : Set Q, S.Finite ∧ (∀ x ∈ S, x.1 = i) ∧ Foot S A

/-- Descended operator. -/
def PaidKey (i : ℕ) (a : D.Keys) (P : Pin) : Prop :=
  ∃ A : D.Pool, Mark i A P ∧ ∀ G v, (a G v).val = A G v.val

namespace PaidKey

variable {a b : D.Keys}

theorem mono (h : PaidKey i a P) (k : P ≤ P') : PaidKey i a P' := by
  obtain ⟨A,h,e⟩ := h; exact ⟨A,⟨h.tone.mono k,h.foot⟩,e⟩

theorem inf (h : PaidKey i a P) (k : PaidKey i a P') : PaidKey i a (P ⊓ P') := by
  obtain ⟨A,h,e⟩ := h
  obtain ⟨_,k,g⟩ := k
  exact ⟨A,⟨h.tone.inf (k.tone.switch fun G v => (g G v).symm.trans (e G v)),h.foot⟩,e⟩

theorem zero : PaidKey i (0 : D.Keys) P :=
  ⟨0,⟨.zero,∅,Set.finite_empty,fun _ => False.elim,.zero⟩,fun _ _ => rfl⟩

theorem one : PaidKey i (1 : D.Keys) 0 :=
  ⟨1,⟨.one,∅,Set.finite_empty,fun _ => False.elim,.one⟩,fun _ _ => rfl⟩

theorem neg (h : PaidKey i a P) : PaidKey i (-a) P := by
  obtain ⟨A,⟨h,_,f,z,w⟩,e⟩ := h
  exact ⟨-A,⟨h.neg,_,f,z,w.neg⟩,fun G v => congrArg Neg.neg (e G v)⟩

theorem add (h : PaidKey i a P) (k : PaidKey i b P) : PaidKey i (a+b) P := by
  obtain ⟨A,⟨h,_,f,z,w⟩,e⟩ := h
  obtain ⟨B,⟨k,_,f',z',w'⟩,g⟩ := k
  exact ⟨A+B, ⟨h.add k,_,f.union f',fun x hx => Or.elim hx (z x) (z' x),
    (w.mono Set.subset_union_left).add (w'.mono Set.subset_union_right)⟩,
      fun G v => congrArg₂ (· + ·) (e G v) (g G v)⟩

theorem mul (h : PaidKey i a P) (k : PaidKey i b P') : PaidKey i (a*b) (P+P') := by
  obtain ⟨A,⟨h,_,f,z,w⟩,e⟩ := h
  obtain ⟨B,⟨k,_,f',z',w'⟩,g⟩ := k
  exact ⟨A*B, ⟨h.mul k,_,f.union f',fun x hx => Or.elim hx (z x) (z' x),
    (w.mono Set.subset_union_left).mul (w'.mono Set.subset_union_right)⟩,
      fun G v => (e G (b G v)).trans (congrArg (A G) (g G v))⟩

end PaidKey

/-- The ring on arithmetic axis i. -/
def keyboard (D : Desk) (i : ℕ) : Subring D.Keys where
  carrier := {a | ∃ P, PaidKey i a P}
  zero_mem' := ⟨0,.zero⟩
  one_mem' := ⟨0,.one⟩
  neg_mem' := by
    rintro _ ⟨_,h⟩
    exact ⟨_,h.neg⟩
  add_mem' := by
    rintro _ _ ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,(h.mono le_sup_left).add (k.mono le_sup_right)⟩
  mul_mem' := by
    rintro _ _ ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.mul k⟩

def paidAt (a : D.keyboard i) (P : Pin) : Prop := PaidKey i a.val P

/-- Restrict to a global key. -/
def Mark.key (h : Mark i A P) : D.keyboard i :=
  ⟨h.tone.key,P,A,h,fun _ _ => rfl⟩

theorem Mark.paid (h : Mark i A P) : paidAt h.key P :=
  ⟨A,h,fun _ _ => rfl⟩

/-- An ambient representative. -/
def Plays (a : D.keyboard i) (A : D.Pool) : Prop :=
  ∀ G v, (a.val G v).val = A G v.val

theorem Mark.plays (h : Mark i A P) : Plays h.key A := fun _ _ => rfl

theorem rep (a : D.keyboard i) : ∃ P A, Mark i A P ∧ Plays a A := a.property

namespace Plays

variable {a b : D.keyboard i}

theorem zero : Plays (0 : D.keyboard i) 0 := fun _ _ => rfl
theorem one : Plays (1 : D.keyboard i) 1 := fun _ _ => rfl

theorem add (h : Plays a A) (k : Plays b B) : Plays (a+b) (A+B) :=
  fun G v => congrArg₂ (· + ·) (h G v) (k G v)

theorem sub (h : Plays a A) (k : Plays b B) : Plays (a-b) (A-B) :=
  fun G v => congrArg₂ (· - ·) (h G v) (k G v)

theorem mul (h : Plays a A) (k : Plays b B) : Plays (a*b) (A*B) :=
  fun G v => (h G (b.val G v)).trans (congrArg (A G) (k G v))

theorem eq (h : Plays a A) (k : Plays b B)
    (e : ∀ G (v : D.Book G), A G v.val = B G v.val) : a = b :=
  Subtype.ext (funext fun G => AddMonoidHom.ext fun v =>
    Subtype.ext <| (h G v).trans ((e G v).trans (k G v).symm))

theorem paid (h : Plays a A) : paidAt a P ↔ Tone i A P := by
  constructor
  · rintro ⟨_,m,e⟩; exact m.tone.switch fun G v => (e G v).symm.trans (h G v)
  · intro t
    obtain ⟨_,B,m,e⟩ := rep a
    exact ⟨B,⟨t.switch (fun G v => (h G v).symm.trans (e G v)),m.foot⟩,e⟩

end Plays

/-- Uniform arch surcharge to reconcile an existing fee and an improved
target modulo arch. -/
theorem rebate (P P' : Pin) :
    ∃ k : ℝ, ∀ t : ℝ, P' ⊓ (P + t • Pin.H) ≤ P + k • Pin.H := by
  obtain ⟨k,h⟩ := Pin.bdd (P'-P)
  refine ⟨k,fun t x => ?_⟩
  have h' : P' x - P x ≤ k := (le_abs_self _).trans (h x)
  simp only [Voice.inf_apply,Voice.add_apply,Voice.smul_apply,Pin.H,Pin.base_apply]
  split
  · rw [mul_one,mul_one]
    exact min_le_of_left_le (by linarith)
  · rw [mul_zero,mul_zero]
    exact min_le_right ..

private theorem use_col {c d}
    (hx : D.col i ((c+D.fare i P) ⊓ d) ≤ D.col i c + D.pin P') :
    (c+D.fare i P) ⊓ d ≤ c+D.fare i P' := by
  refine ⟨fun j => ?_,inf_le_left⟩
  by_cases h : j = i
  · subst j
    change _ ≤ D.col i (c+D.fare i P')
    rwa [map_add,col_fare]
  · simp [fare,h]

/-- To pay P up to some arch cost, it suffices for a representative to map
rooms to shifted rooms. Then we can find a uniform arch cost by taking the
meet with the existing fee on tight. -/
theorem Plays.rooms {a : D.keyboard i} (h : Plays a A)
    (move : ∀ G d (v : D.Folio G), Room i d v.val → Room i (d+D.pin P) (A G v).val) :
    ∃ k : ℝ, paidAt a (P+k • Pin.H) := by
  obtain ⟨P',hp'⟩ := a.prop
  obtain ⟨k,hk⟩ := rebate P P'
  refine ⟨k,h.paid.mpr ?_⟩
  intro G c v hc hv
  obtain ⟨d,hd,hv'⟩ := move G _ v ⟨c,hc.dry.pass i,hv⟩
  obtain ⟨t,ht⟩ := hd.pole
  refine D.sheet_mono (use_col ?_)
    (sheet_fold (h.paid.mp hp' hc hv) (show A G v ∈ D.sheet d from hv'))
  change D.col i (c+D.fare i P') ⊓ D.col i d ≤ _
  apply (inf_le_inf_left _ ht).trans
  rw [map_add,col_fare,add_assoc,← add_inf]
  exact add_le_add le_rfl (by simpa only [D.pin_inf,map_add,map_smul] using D.pin_mono (hk t))

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
