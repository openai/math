module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Available
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitTransport

/-!
Cost for a finite menu, taking it once (not arbitrary powers).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable [Finite L] [Finite L']

variable (c : LocalScene p N)

structure Nib (P : Probe c.D.data L) (K : Kit c.s p N L)
    (x : Book N) (A : Tray c.s p L) (r : ℝ) : Prop where
  good : K.Good
  legal : A.Legal K.osc
  bound {M : Type} [Finite M] (g : M → L) {H : Kit c.s p N M}
    (h : H.Good) (k : (K.pull g).Sub H) {T : Stamp c.s p N M} (ht : T.Legal H.osc) :
      total c (P.pull g) H (((A.pull g).stamp x).pair T) ≤
        (total c (P.pull g) H T).shift r

abbrev PriceTag (P : Probe c.D.data L) (K : Kit c.s p N L) (x : Book N)
    (b : ℝ) (v : Waves c.s p L) (r : ℝ) := Nib c P K x (Tray.option b v) r

namespace Nib

variable {c} {P : Probe c.D.data L} {K J : Kit c.s p N L}
variable {x : Book N} {b d r s : ℝ} {A B : Tray c.s p L} {v w : Waves c.s p L}
variable {a : Offer c.s p N L} {T : Stamp c.s p N L}

lemma mono (h : Nib c P K x A r) (e : r ≤ s) : Nib c P K x A s :=
  ⟨h.good,h.legal,fun _ _ hg k _ ht =>
    (h.bound _ hg k ht).trans (Probe.shift_mono le_rfl (EReal.coe_le_coe e))⟩

lemma extend (h : Nib c P K x A r) (k : K.Sub J) (g : J.Good) :
    Nib c P J x A r :=
  ⟨g,h.legal.extend k.osc h.good.toValid g.toValid,fun _ _ hg l =>
    h.bound _ hg ((k.pull _).trans l)⟩

lemma pull (h : Nib c P K x A r) (g : L' → L) :
    Nib c (P.pull g) (K.pull g) x (A.pull g) r where
  good := h.good.pull g
  legal := h.legal.pull g
  bound f _ hg k _ ht := by
    rw [← Kit.pull_comp] at k
    rw [← Probe.pull_comp]
    exact h.bound _ hg k ht

lemma context (h : Nib c P K x A r) (g : L' → L) {H} (hg : Kit.Good H)
    (k : (K.pull g).Sub H) : Nib c (P.pull g) H x (A.pull g) r :=
  (h.pull g).extend k hg


lemma local_bound (h : Nib c P K x A r) (ht : T.Legal K.osc) :
    total c P K ((A.stamp x).pair T) ≤ (total c P K T).shift r := by
  simpa [show A.pull id = A from rfl] using h.bound id h.good (by simp) ht

lemma proper (h : PriceTag c P K x b v r) : Proper K.osc v := h.legal true

lemma tag (h : Charge c P K {a} r) : PriceTag c P K a.site a.score a.val r := by
  refine ⟨h.good,Tray.legal_option.mpr (h.legal _ rfl),?_⟩
  intro _ _ g H hg k T ht
  refine le_trans total_add ((total_token_le (a := a.pull g) ?_).trans (h.bound g hg k ht))
  exact .inr ⟨a,rfl,rfl⟩

variable [Process] [Helpers]

lemma of_ready (h : ReadyTray c P K x A) : Nib c P K x A 0 :=
  ⟨h.good,h.legal,fun _ _ hg k _ ht => by
    rw [EReal.coe_zero,Probe.shift_zero]
    exact ((h.context _ hg k).paid).le ht⟩

lemma one (g : K.Good) : Nib c P K x Tray.one 0 :=
  of_ready (.one g)

lemma pair (h : Nib c P K x A r) (k : Nib c P K x B s) :
    Nib c P K x (A.pair B) (r+s) := by
  refine ⟨h.good,h.legal.pair k.legal,?_⟩
  intro _ _ g H hg l T ht
  change total _ _ _ ((((A.pull g).pair (B.pull g)).stamp _).pair T) ≤ _

  have b := (k.context g hg l).legal.stamp x
  rw [Tray.pair_stamp,total_assoc hg ((h.context g hg l).legal.stamp x) b ht,
    add_comm,EReal.coe_add,← Probe.shift_shift]
  exact (h.bound g hg l (b.pair ht)).trans (Probe.shift_mono (k.bound g hg l ht) le_rfl)

lemma produce (h : Nib c P K x A r) (k : B.Legal K.osc)
    (e : ∀ i, A.Makes c.frame (B.score i - d) (B.val i)) :
    Nib c P K x B (r+d) := by
  refine ⟨h.good,k,?_⟩
  intro _ _ g H hg l T ht
  rw [EReal.coe_add,← Probe.shift_shift]
  exact (total_makes_cost hg (h.context g hg l).legal
    ((k.pull g).extend l.osc (h.good.pull g).toValid hg.toValid) ht
    (fun i => (e i).pull g)).trans (Probe.shift_mono (h.bound g hg l ht) le_rfl)

lemma make (h : Nib c P K x A r) (k : B.Legal K.osc)
    (e : ∀ i, A.Makes c.frame (B.score i) (B.val i)) :
    Nib c P K x B r := by
  simpa using h.produce (d := 0) k (by simpa)

lemma write (h : Nib c P K x A r) (pt : A.Pointed) (k : Proper K.osc v)
    (e : A.Makes c.frame b v) : PriceTag c P K x b v r := by
  refine h.make (Tray.legal_option.mpr k) ?_
  rintro (_ | _)
  · exact pt.covers_one.makes ()
  · exact e

lemma cheaper (h : PriceTag c P K x b v r) (hd : d ≤ b) :
    PriceTag c P K x d v r :=
  h.make (Tray.legal_option.mpr h.proper) (Tray.option_mono hd (fun _ => .rfl)).makes

lemma upgrade (h : PriceTag c P K x b v r) {e : ℝ} (he : 0 ≤ e) (hd : d - e ≤ b) :
    PriceTag c P K x d v (r+e) := by
  refine h.produce (Tray.legal_option.mpr h.proper) ?_
  rintro (_ | _)
  · exact (Tray.makes_item (A := Tray.option b v) false).mono (sub_le_self _ he)
  · exact (Tray.makes_item (A := Tray.option b v) true).mono hd

lemma mul (h : PriceTag c P K x b v r) (k : PriceTag c P K x d w s) :
    PriceTag c P K x (b+d) (v*w) (r+s) :=
  (h.pair k).write (Tray.pointed_option.pair Tray.pointed_option)
    (h.proper.mul k.proper) (Tray.makes_item (A := (Tray.option b v).pair (Tray.option d w)) (true,true))

lemma pow (h : PriceTag c P K x b v r) (n : ℕ) :
    PriceTag c P K x (n*b) (v^n) (n*r) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact (one h.good).write Tray.pointed_one proper_one (Tray.makes_item ())
  | succ n ih => simpa [pow_succ,add_mul] using ih.mul h


lemma collect {ι : Type} {t : ι → ℝ} {f : ι → Waves c.s p L} {fee : ι → ℝ}
    {S : Finset ι} (g : K.Good)
    (h : ∀ i ∈ S, PriceTag c P K x (t i) (f i) (fee i)) :
    ∃ A, Nib c P K x A (∑ i ∈ S, fee i) ∧ A.Pointed ∧
      ∀ i ∈ S, ∃ j, t i ≤ A.score j ∧ f i = A.val j := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact ⟨_,one g,Tray.pointed_one,by simp⟩
  | insert i S hi ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨A,k,p,s⟩ := ih h.2
    rw [Finset.sum_insert hi]
    refine ⟨_,h.1.pair k,Tray.pointed_option.pair p,?_⟩
    rw [Finset.forall_mem_insert]
    obtain ⟨j,hj,e⟩ := p
    refine ⟨⟨(true,j),le_add_of_nonneg_right hj,?_⟩,fun i' hi' => ?_⟩
    · change f i = f i * _
      rw [e,mul_one]
    · obtain ⟨j,hj,e⟩ := s i' hi'
      exact ⟨(false,j),hj.trans (le_add_of_nonneg_left le_rfl),e.trans (one_mul _).symm⟩


lemma reflect (h : Nib c P J x A r) (l : A.Legal K.osc) (k : Spend c P K J s) :
    Nib c P K x A (s+r) where
  good := k.source
  legal := l
  bound g H hg hs T ht := by
    obtain ⟨y,k⟩ := k
    obtain ⟨e,f,a⟩ := (K.pull g).exists_apart H (J.pull g)
    have hg₀ := k.source.pull g
    have hs' := hs.rename e
    rw [f.rename_eq hg₀] at hs'
    have hg' := hg.rename e
    have ht' := ht.rename hg.toValid e
    have u := (k.pull g).union hg' hs' a
    have L := (l.pull g).stamp x
    have h₁ := (u.local_bounds ((hs'.legal_stamp hg₀ hg' L).pair ht')).1
    have h₂ := h.bound g u.target (a.compat hs' (k.sub.pull g)).sub_union_right
      (u.sub.legal_stamp hg' u.target ht')
    have h₃ := (u.local_bounds ht').2
    rw [← total_rename hg ht e,
      ← total_rename hg ((hs.legal_stamp hg₀ hg L).pair ht) e,
      Stamp.rename_pair,L.rename_self e hg₀.toValid (fun _ i => f _ i),
      show s+r = y+s+r+(-y) by ring,EReal.coe_add,EReal.coe_neg,
      ← Probe.shift_shift,← Probe.shift_le_iff,EReal.coe_add,← Probe.shift_shift]
    exact h₁.trans (h₂.trans (Probe.shift_mono h₃ le_rfl))

end Nib

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
