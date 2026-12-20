module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

variable {T V W R : Type*} {d : ℕ}

structure MDS (d : ℕ) (U : Set (T → V)) : Prop where
  ext {f g : T → V} (hf : f ∈ U) (hg : g ∈ U)
    {D : Finset T} (hd : D.card = d) (h : ∀ t ∈ D, f t = g t) : f = g
  onto {D : Finset T} (hd : D.card = d) (a : T → V) :
    ∃ f ∈ U, ∀ t ∈ D, f t = a t

lemma exists_avoiding [Infinite T] (x : T) (d : ℕ) :
    ∃ D : Finset T, D.card = d ∧ x ∉ D := by
  obtain ⟨D, h, hd⟩ := (Set.finite_singleton x).infinite_compl.exists_subset_card_eq d
  exact ⟨D, hd, fun hx => h hx rfl⟩

namespace MDS

variable {U U' : Set (T → V)}

lemma eq_of_subset [Infinite T] (m : MDS d U) (m' : MDS d U')
    (s : U ⊆ U') : U = U' := by
  refine Set.Subset.antisymm s ?_
  intro f hf
  obtain ⟨_, hd⟩ := exists_card_eq (α := T) d
  obtain ⟨g, hg, hh⟩ := m.onto hd f
  exact m'.ext (s hg) hf hd hh ▸ hg

lemma eval [Infinite T] (m : MDS d U) (hd : 0 < d) (x : T) (a : V) :
    ∃ f ∈ U, f x = a := by
  obtain ⟨D, hc, hx⟩ := exists_avoiding x (d - 1)
  have hs : (insert x D).card = d := by rw [card_insert_of_notMem hx, hc]; omega
  obtain ⟨f, hf, hh⟩ := m.onto hs (fun _ => a)
  exact ⟨f, hf, hh x (mem_insert_self ..)⟩

lemma ext_away [Infinite T] (m : MDS d U) {f g}
    (hf : f ∈ U) (hg : g ∈ U) (x : T) (h : ∀ t, t ≠ x → f t = g t) : f = g := by
  obtain ⟨D, hd, hx⟩ := exists_avoiding x d
  exact m.ext hf hg hd fun t ht => h t (ne_of_mem_of_not_mem ht hx)

lemma ext_one (m : MDS 1 U) {f g}
    (hf : f ∈ U) (hg : g ∈ U) (x : T) (h : f x = g x) : f = g :=
  m.ext hf hg (card_singleton x) (by simpa using h)

/-- Preimage under pointwise bijections. -/
lemma pre (m : MDS d U) (a : T → W → V) (ha : ∀ t, Function.Bijective (a t)) :
    MDS d {f | (fun t => a t (f t)) ∈ U} where
  ext hf hg _ hd h := by
    have e := m.ext hf hg hd (fun t ht => congrArg (a t) (h t ht))
    exact funext fun t => (ha t).1 (congrFun e t)
  onto hd f := by
    obtain ⟨g, hg, hh⟩ := m.onto hd (fun t => a t (f t))
    choose b hb using fun t => (ha t).2 (g t)
    refine ⟨b, ?_, fun t ht => (ha t).1 ((hb t).trans (hh t ht))⟩
    rwa [← funext hb] at hg

end MDS

variable [Ring R]

/-- Right multiplication on tuples. -/
def rm (f : T → R) (r : R) (t : T) := f t * r

@[simp] lemma rm_apply (f : T → R) (r : R) (t : T) :
    rm f r t = f t * r := rfl

structure Code (d : ℕ) (U : Set (T → R)) : Prop extends MDS d U where
  zero : (0 : T → R) ∈ U
  add {f g} : f ∈ U → g ∈ U → f + g ∈ U
  mul {f} : f ∈ U → ∀ r, rm f r ∈ U

variable {U V' : Set (T → R)}

/-- The tuple with Kronecker-delta data on `D`. -/
def coeff (U : Set (T → R)) (D : Finset T) (s : T) : T → R :=
  Classical.epsilon fun f => f ∈ U ∧ ∀ t ∈ D, f t = if t = s then 1 else 0

namespace Code

lemma neg (c : Code d U) {f} (hf : f ∈ U) : -f ∈ U := by
  have h : rm f (-1) = -f := funext fun _ => by simp
  exact h ▸ c.mul hf _

lemma sub (c : Code d U) {f g} (hf : f ∈ U) (hg : g ∈ U) : f - g ∈ U :=
  sub_eq_add_neg f g ▸ c.add hf (c.neg hg)

lemma sum {ι : Type*} (c : Code d U) (D : Finset ι) {f : ι → T → R}
    (hf : ∀ i ∈ D, f i ∈ U) : ∑ i ∈ D, f i ∈ U := by
  induction D using Finset.induction_on with
  | empty => simpa using c.zero
  | @insert i D h ih =>
    rw [sum_insert h]
    exact c.add (hf _ (mem_insert_self ..))
      (ih fun j hj => hf _ (mem_insert_of_mem hj))

lemma coeff_spec (c : Code d U) {D : Finset T} (hd : D.card = d) (s : T) :
    coeff U D s ∈ U ∧ ∀ t ∈ D, coeff U D s t = if t = s then 1 else 0 :=
  Classical.epsilon_spec (c.onto hd fun t => if t = s then 1 else 0)

lemma coeff_mem (c : Code d U) {D : Finset T} (hd : D.card = d) (s : T) :
    coeff U D s ∈ U := (c.coeff_spec hd s).1

lemma coeff_self (c : Code d U) {D : Finset T} (hd : D.card = d) {s : T} (hs : s ∈ D) :
    coeff U D s s = 1 := by rw [(c.coeff_spec hd s).2 s hs, ite_eq_left rfl]

/-- Computing from data supported at one site. -/
lemma by_site (c : Code d U) {f} (hf : f ∈ U) {D : Finset T} (hd : D.card = d)
    (s : T) (hz : ∀ t ∈ D, t ≠ s → f t = 0) (r : T) :
    f r = coeff U D s r * f s := by
  refine congrFun (c.ext hf (c.mul (c.coeff_mem hd _) (f s)) hd ?_) r
  intro t ht
  rw [rm_apply, (c.coeff_spec hd s).2 t ht]
  by_cases h : t = s
  · rw [ite_eq_left h, h, one_mul]
  · rw [ite_eq_right h, zero_mul, hz t ht h]

lemma interp (c : Code d U) {D : Finset T} (hd : D.card = d) (f : T → R) :
    f ∈ U ↔ ∀ t, f t = ∑ s ∈ D, coeff U D s t * f s := by
  let g := ∑ s ∈ D, rm (coeff U D s) (f s)
  have hg : g ∈ U := c.sum _ fun s _ => c.mul (c.coeff_mem hd s) _
  have h : ∀ t, g t = ∑ s ∈ D, coeff U D s t * f s := by
    intro t; exact sum_apply ..
  simp_rw [← h]
  constructor
  · intro hf
    refine congrFun (c.ext hf hg hd ?_)
    intro t ht
    rw [h]
    simp_rw [fun s => (c.coeff_spec hd s).2 t ht]
    simp [ht]
  · intro he
    rwa [funext he]

lemma coeff_back [DecidableEq T] (c : Code d U) {s t : T} {D : Finset T}
    (hd : D.card + 1 = d) (hs : s ∉ D) (ht : t ∉ D) :
    coeff U (insert s D) s t * coeff U (insert t D) t s = 1 := by
  have h1 := (card_insert_of_notMem hs).trans hd
  have h2 := (card_insert_of_notMem ht).trans hd
  rw [← c.by_site (c.coeff_mem h2 t) h1 s _ t, c.coeff_self h2 (mem_insert_self ..)]
  intro a ha ne
  have ha' := mem_of_mem_insert_of_ne ha ne
  rw [(c.coeff_spec h2 t).2 a (mem_insert_of_mem ha'), ite_eq_right (ne_of_mem_of_not_mem ha' ht)]

lemma back_one (c : Code 1 U) (s t : T) :
    coeff U {s} s t * coeff U {t} t s = 1 :=
  c.coeff_back (D := ∅) rfl (notMem_empty s) (notMem_empty t)

lemma map_of_intertwine (c : Code d U) (c' : Code d V') {D : Finset T} (hd : D.card = d)
    (p : T → R) (h : ∀ s ∈ D, ∀ t, p t * coeff U D s t = coeff V' D s t * p s) :
    ∀ f ∈ U, p * f ∈ V' := by
  intro f hf
  refine (c'.interp hd _).mpr fun t => ?_
  rw [Pi.mul_apply, (c.interp hd f).mp hf t, mul_sum]
  exact sum_congr rfl fun s hs => by rw [← mul_assoc, h s hs, mul_assoc]; rfl

lemma intertwine (c : Code d U) (c' : Code d V') (p : T → R)
    (h : ∀ f ∈ U, p * f ∈ V') {D : Finset T} (hd : D.card = d) {s} (hs : s ∈ D) (t) :
    p t * coeff U D s t = coeff V' D s t * p s := by
  have m := h _ (c.coeff_mem hd s)
  have z : ∀ a ∈ D, a ≠ s → (p * coeff U D s) a = 0 := by
    intro a ha ne
    rw [Pi.mul_apply, (c.coeff_spec hd s).2 a ha, ite_eq_right ne, mul_zero]
  simpa only [Pi.mul_apply, c.coeff_self hd hs, mul_one] using c'.by_site m hd s z t

end Code

/-- Apply a pointwise gauge. -/
def act (p : T → Rˣ) (f : T → R) (t : T) : R := (p t : R) * f t

lemma act_eq (p : T → Rˣ) (f : T → R) :
    act p f = (fun t => (p t : R)) * f := rfl

@[simp] lemma act_apply (p : T → Rˣ) (f : T → R) (t : T) :
    act p f t = (p t : R) * f t := rfl

@[simp] lemma act_one (f : T → R) : act 1 f = f := by ext; simp

lemma act_comp (p q : T → Rˣ) (f : T → R) :
    act (p * q) f = act p (act q f) := by ext; simp [mul_assoc]

@[simp] lemma act_inv (p : T → Rˣ) (f : T → R) :
    act p (act p⁻¹ f) = f := by rw [← act_comp, mul_inv_cancel, act_one]

@[simp] lemma inv_act (p : T → Rˣ) (f : T → R) :
    act p⁻¹ (act p f) = f := by rw [← act_comp, inv_mul_cancel, act_one]

/-- Remove a pointwise gauge. -/
def strip (p : T → Rˣ) (U : Set (T → R)) := {f | act p f ∈ U}

lemma mem_strip (p : T → Rˣ) (U : Set (T → R)) (f) :
    f ∈ strip p U ↔ act p f ∈ U := Iff.rfl

lemma strip_comp (p q : T → Rˣ) (U : Set (T → R)) :
    strip (p * q) U = strip q (strip p U) := by
  ext; simp [mem_strip, act_comp]

lemma Code.stripped (c : Code d U) (p : T → Rˣ) : Code d (strip p U) where
  toMDS := c.pre (fun t a => (p t : R) * a) (fun t => (p t).mulLeft_bijective)
  zero := by rw [mem_strip, act_eq, mul_zero]; exact c.zero
  add hf hg := by rw [mem_strip, act_eq, mul_add]; exact c.add hf hg
  mul {f} hf r := by
    have e : act p (rm f r) = rm (act p f) r := funext fun _ => (mul_assoc ..).symm
    rw [mem_strip, e]; exact c.mul hf _

lemma Code.eq_strip [Infinite T] (c : Code d U) (c' : Code d V') (p : T → Rˣ)
    (h : ∀ f ∈ U, act p f ∈ V') : strip p V' = U :=
  (c.eq_of_subset (c'.stripped p).toMDS (fun _ hf => h _ hf)).symm

lemma Code.coeff_strip (c : Code d U) (p : T → Rˣ)
    {D : Finset T} (hd : D.card = d) {s} (hs : s ∈ D) (t) :
    coeff (strip p U) D s t = ↑((p t)⁻¹) * coeff U D s t * ↑(p s) := by
  have h := (c.stripped p).intertwine c (fun a => ↑(p a)) (fun _ hf => hf) hd hs t
  rw [mul_assoc, ← h, Units.inv_mul_cancel_left]

end OAI.NumberTheory.BSD.RADCOM.C11.XY
