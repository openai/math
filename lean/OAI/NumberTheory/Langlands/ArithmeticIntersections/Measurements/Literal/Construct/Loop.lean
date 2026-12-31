module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Env.Open
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Env.Gather

/-!
# Literal feedback with scored rows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct

open OC Filter

open scoped Ac Classical
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Ports)
variable {s : Scale} {F : Type} [CommRing F]
variable {R : Ac.{0}} [Tensor R] {g : R → Prop}
variable {N L : Type} {T U : Tag N}
variable {A B A' B' C : Bundle s}
variable (e : Env s F N R g)

variable {Z : Bundle s}

namespace Ink

abbrev negGap (p : Ink N Z) (δ : ℝ) : Ink N Z.opp where
  ink := p.ink
  tag := { p.tag with
    score := fun i => -(p.tag.score i + δ)
    ok := (p.tag.ok.add (.const _)).neg }

lemma Fine.negGap {e : Env s F N R g} {p : Ink N Z} {δ} (h : p.Fine e δ) :
    (p.negGap δ).Fine e δ where
  toPermit := transport h.toPermit (.rescore ..)
    (fun _ => Function.injective_id) (.refl _) (fun _ _ _ => .rfl) (fun _ _ => rfl)
  low := h.gap.mono fun _ k _ => by rw [Bundle.score_opp]; exact neg_le_neg (k _)
  gap := h.low.mono fun n k x => by
    rw [Bundle.score_opp]
    change _ ≤ -(p.fee n x + δ) + δ
    rw [neg_add_rev, add_comm (-δ), add_assoc, neg_add_cancel, add_zero]
    exact neg_le_neg (k _)

end Ink

lemma mask_allowed {f} (h : Allowed e.p A B f) (P : ∀ n, B.Row n → A.Row n → Prop) :
    Allowed e.p A B (fun n y x => if P n y x then f n y x else 0) :=
  ⟨h.grade,e.p.adm_mono (e.p.adm_union h.adm e.p.adm_bool)
    (.of_forall fun n z h => by
      obtain ⟨y,x,t⟩ := h
      subst z
      split
      · exact .inl ⟨y,x,rfl⟩
      · exact .inr (by simp))⟩

variable (p : Ink N A) (q : Ink N B) (r : Ink N Z) (δ : ℝ)
variable (T)
abbrev shell :=
  dye (p.pair (r.negGap δ)) (q.pair r) T

abbrev diag (j : r.tag.Val) (i : (dye p q T).Val) : (shell T p q r δ).Val :=
  ((i.1,j),i.2.1,(i.2.2,j))

variable (f : Entries F L (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z) T)

abbrev source := spot (p.pair (r.negGap δ)) (q.pair r) T f
abbrev branch (j : r.tag.Val) : Entries F L (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z) (dye p q T) :=
  fun l i => source T p q r δ f l (diag T p q r δ j i)

lemma branch_returns (h : ∀ l i, Returns e.p A B Z (f l i)) (j l i) :
    Returns e.p A B Z (branch T p q r δ f j l i) := by
  obtain ⟨M,u,v,a,b,w⟩ := h l i.2.1
  refine ⟨M,_,_,mask_allowed e a (fun n m x => p.ink n x = i.1 ∧ r.ink n m.2 = j),
    mask_allowed e b (fun n y m => q.ink n y = i.2.2 ∧ r.ink n m.2 = j),?_⟩
  filter_upwards [w] with n wn y z x t
  simp [branch,source,spot,Ink.pair,Ink.negGap,wn]

  split
  · next k => exact finsum_congr fun _ => by rw [ite_eq_left ⟨k.1.1,k.2.2⟩, ite_eq_left ⟨k.2.1,k.1.2⟩]
  · refine (finsum_eq_zero_of_forall_eq_zero fun _ => ?_).symm
    split_ifs <;> first | rfl | exfalso; tauto

open Env

lemma trace_eq {g : Entries F L A B T}
    (w : ∀ l i, ∀ᶠ n in s.U, ∀ y x, g l i n y x = traceZ Z (f l i) n y x)
    (l i) : ∀ᶠ n in s.U, ∀ y x, spot p q T g l i n y x =
      ∑ᶠ j, traceZ Z (branch T p q r δ f j l i) n y x := by
  filter_upwards [w l i.2.1] with n wn y x
  rw [spot, wn]
  unfold traceZ
  rw [flip_finsum]
  split
  · next h =>
    refine finsum_congr fun t => ?_
    rw [finsum_eq_single _ (r.ink n t)]
    · simp [branch,source,spot,Ink.pair,Ink.negGap,h]
    · exact fun _ k => by simp [branch,source,spot,Ink.pair,Ink.negGap,Ne.symm k]
  · refine (finsum_eq_zero_of_forall_eq_zero fun _ =>
      finsum_eq_zero_of_forall_eq_zero fun _ => ?_).symm
    simp [branch,source,spot,Ink.pair,Ink.negGap]
    tauto

def suppress (i : (shell T p q r δ).Val) : Option (dye p q T).Val :=
  if i.1.2 = i.2.2.2 then some (i.1.1,i.2.1,i.2.2.1) else none

lemma suppression :
    Directed.Erasure (shell T p q r δ).fmt (dye p q T).fmt (fun _ => True)
      (suppress T p q r δ) where
  drop i _ h := by
    rw [suppress] at h
    split at h
    · contradiction
    next n =>
      obtain ⟨x,hx⟩ := not_forall.mp (mt (@r.tag.fmt.sep _ _) n)
      refine ⟨x, fun j _ t => ite_eq_right (fun a => hx ?_)⟩
      have u := r.tag.fmt.equiv x
      have l : r.tag.fmt.eqAt x i.1.2 j.1.2 := t.1.2
      rw [a] at l
      exact u.trans l (u.symm t.2.2.2)
  localize i j _ _ k l u v x t := by
    rw [suppress] at u v
    split at u <;> [cases u; contradiction]
    split at v <;> [cases v; contradiction]
    exact ⟨t.1.1,t.2.1,t.2.2.1⟩

lemma suppress_fee (i t) (h : suppress T p q r δ i = some t) :
    (dye p q T).score t ≤ (shell T p q r δ).score i + δ := by
  rw [suppress] at h
  split at h
  · next eq =>
    cases h
    apply le_of_eq
    simp [Ink.pair,Ink.negGap,eq]
    ring
  · contradiction

def fiber (t) : r.tag.Val ≃ {i // suppress T p q r δ i = some t} where
  toFun j := ⟨diag T p q r δ j t, by rw [suppress, ite_eq_left (by rfl)]⟩
  invFun i := i.val.1.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨a,b⟩,c,d,j⟩,h⟩
    rw [suppress] at h
    split at h
    · next eq =>
      change b = j at eq
      subst b
      cases h
      rfl
    · contradiction

lemma Ink.Low.pair {p : Ink N A} {q : Ink N B} (hp : p.Low) (hq : q.Low) :
    (p.pair q).Low := by
  filter_upwards [hp,hq] with n a b x
  rw [Bundle.score_pair]
  exact add_le_add (a _) (b _)

variable {T f}

lemma Env.read_feedback [Finite L] {t}
    (h : Valid e.p (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z) T f)
    (k : Valid e.p A B T t)
    (u : ∀ l i, Returns e.p A B Z (f l i))
    (w : ∀ l i, ∀ᶠ n in s.U, ∀ y x, t l i n y x = traceZ Z (f l i) n y x) :
    e.reader.read A B T t ≤ e.reader.read (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z) T f := by
  refine e.read_le fun p a ap q b bq => Probe.le_of_le_shift fun ε hε => ?_
  obtain ⟨r,z⟩ := Ink.exists_fine e Z hε
  have g := a.pair z.negGap.toPermit
  have j := b.pair z.toPermit
  have v := e.valid h g j
  refine (e.feedback_sum (branch T p q r ε f) (e.valid k a b)
    (fun _ => ⟨v.grade,fun _ _ => v.runs _ _⟩)
    (branch_returns T e p q r ε f u)
    (trace_eq T p q r ε f w)).trans ?_
  refine (e.erase v _ _ (suppression ..) (by simp) ε
    (fun _ _ _ eq => .of_forall fun _ _ _ _ => suppress_fee _ _ _ _ _ _ _ eq) ?_).trans
    (Probe.shift_mono (e.low g (ap.pair z.negGap.low) j (bq.pair z.low)) le_rfl)
  intro l t n y x
  refine Eq.trans (finsum_comp_equiv (f := fun i => source T p q r ε f l i.val n y x)
    (fiber T p q r ε t)) ?_
  refine (finsum_subtype_eq_finsum_cond (f := fun i => source T p q r ε f l i n y x) _).trans ?_
  refine finsum_congr fun i => ?_
  by_cases h : suppress T p q r ε i = some t <;> simp [h,source]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct
