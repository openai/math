module

import OAI.NumberTheory.Langlands.LatticeModifications.Period.Foundation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Feed
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Basic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Screen
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Arena
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Voice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.WatchOps
import OAI.NumberTheory.Langlands.EN.HeatSolar
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.Solar

/-!
# Tickets; padding
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
    {A : Lab finiteKit}

variable {s : Scene ι E κ} {z : Watch s.Λ A} {B : Lab finiteKit}

namespace Scene

lemma Even.mono {p : Nat.Primes} {v : AbovePrime E p} (h : s.Even z v)
    {z' : Watch s.Λ B} (hg : z.Grows z') : s.Even z' v :=
  let ⟨_,hb,e⟩ := h
  ⟨_,hb,hg.even e⟩

lemma Fed.post (h : s.Fed z) : ∃ j : Post E, s.Good j.2 ∧ s.Even z j.2 :=
  let ⟨_,_,m⟩ := h.monitor
  ⟨⟨_,_⟩,m.1,m.even le_rfl⟩

end Scene

namespace Arena

variable (D : Arena E) [D.Good]

lemma identify (j : Post E) {x y : State D.gen A}
    (h : ∀ t : ℝ, 0 < t → D.send j t x = D.send j t y) : x = y :=
  dist_le_zero.mp (Good.recognize j x y 0 fun t ht =>
    (dist_eq_zero.mpr (h t ht)).trans (mul_zero t).symm |>.le)

lemma dist_send_zero (j : Post E) (x : State D.gen A) {t : ℝ} (ht : 0 ≤ t) :
    dist (D.send j t x) 0 = t * dist x 0 := by
  rw [send, Solar.norm, dist_dilate_zero x ht]

lemma send_push (j : Post E) (e : Gate A B) (x : State D.gen A) {t : ℝ} :
    D.send j t (push e x) = push e (D.send j t x) := by
  rw [send, ← push_dilate, Solar.map_push]

lemma send_tens (j : Post E) (t : ℝ) (x : State D.gen A) (y : State D.gen B) :
    D.send j t (x ⊗ₑ y) = D.send j t x ⊗ₑ D.send j t y := by
  rw [send, dilate_tens, Solar.map_tens]

lemma send_hot (j : Post E) (A : Lab finiteKit) {t : ℝ} (ht : 0 ≤ t) :
    D.send j t (anchor D.gen A 1) = anchor (D.loc j) A t := by
  rw [send, dilate_anchor _ _ _ ht, Solar.map_anchor, mul_one]

lemma reflects_low (j : Post E) {x : State D.gen A}
    (h : ∀ t, 0 < t → LowAll (D.send j t x) 0) :
    LowAll x 0 := by
  intro L f
  apply D.identify j
  intro t ht
  rw [D.send_push, D.send_tens]
  unfold send
  rw [ dilate_anchor _ _ _ ht.le,
    mul_zero, Solar.map_anchor]
  exact h t ht L f

lemma struck_back (j : Post E) {x : State D.gen (A.prod B)}
    (low : LowAll x 0) (hu : Struck (D.send j 1 x)) : Struck x := by
  apply le_antisymm (entropy_nonpos _ low)
  rw [← hu, send, one_dilate]
  exact Solar.entropy_le ..

/-- The padded generic state `y` returns `x` when tapping the extra slot. -/
def Returns (x : State D.gen A) (y : State D.gen (A.prod B)) : Prop :=
  Struck y ∧ tap y 1 = x ⊗ₑ anchor D.gen B 1

lemma return_at (j : Post E) {x : State D.gen A} {y : State D.gen (A.prod B)}
    (low : LowAll y 0)
    (h : ∀ t, 0 < t → Struck (D.send j t y) ∧
      tap (D.send j t y) t = D.send j t x ⊗ₑ anchor (D.loc j) B t) :
    D.Returns x y := by
  have hu := D.struck_back j low (h _ one_pos).1
  refine ⟨hu,D.identify j fun t ht => ?_⟩
  rw [D.send_tens, D.send_hot _ _ ht.le, ← (h t ht).2,
    send, tap, dilate_heat _ _ ht.le zero_le_one, mul_one]
  exact Solar.map_heat_of_eq _ _ _ ((h t ht).1.trans
    (by rw [entropy_dilate _ _ ht.le, hu, mul_zero])) _

variable {D} {x : State D.gen A} {y : State D.gen (A.prod B)} {t : ℝ}

abbrev debit {H : Geo finiteKit} (u : State H (A.prod B)) : ℝ :=
  -entropy (.snd ..) u

lemma Returns.error (h : D.Returns x y) (j : Post E) (ht : 0 ≤ t) :
    dist (tap (D.send j t y) t) (D.send j t x ⊗ₑ anchor (D.loc j) B t)
      ≤ Real.sqrt (2 * t * debit (D.send j t y)) := by
  apply Real.le_sqrt_of_sq_le
  rw [← D.send_hot _ _ ht, ← D.send_tens, ← h.2, dist_comm]
  unfold send tap
  rw [dilate_heat _ _ ht zero_le_one, mul_one]
  refine (Solar.dist_heat_map_sq_le _ _ _ ht).trans ?_
  rw [entropy_dilate _ _ ht, h.1, mul_zero, zero_sub]


lemma Returns.exact (h : D.Returns x y) (j : Post E) (ht : 0 ≤ t)
    (hu : Struck (D.send j t y)) :
    tap (D.send j t y) t = D.send j t x ⊗ₑ anchor (D.loc j) B t := by
  have k := h.error j ht
  rwa [debit, hu, neg_zero, mul_zero, Real.sqrt_zero, dist_le_zero] at k

variable [Studio]

lemma Ticket.norm (h : D.Ticket s z x) (hz : s.Fed z) :
    dist x 0 ^ 2 = D.w * s.S.total := by
  obtain ⟨j,g,e⟩ := hz.post
  have n := (D.booth j g).voice_norm e zero_le_one (h j g e 1 one_pos)
  rwa [D.dist_send_zero _ _ zero_le_one, one_mul, one_pow, one_mul] at n

lemma Ticket.unique (h : D.Ticket s z x) (hz : s.Fed z)
    {x' : State D.gen A} (h' : D.Ticket s z x') : x = x' :=
  let ⟨j,g,e⟩ := hz.post
  D.identify j fun _ ht =>
    (D.booth j g).unique ht.le (h j g e _ ht) (h' j g e _ ht)

lemma Ticket.low (h : D.Ticket s z x) (hz : s.Fed z) : LowAll x 0 :=
  let ⟨j,g,e⟩ := hz.post
  D.reflects_low j fun _ ht =>
    let ⟨_,hb,hy⟩ := h j g e _ ht
    hy.low ((D.booth j g).low ht.le hb)

lemma Ticket.returns (h : D.Ticket s z x) (hz : s.Fed z)
    {w : Watch s.Λ B} (h' : D.Ticket s (z.join w) y) :
    D.Returns x y := by
  obtain ⟨j,g,e⟩ := hz.post
  apply D.return_at j (h'.low (hz.mono (z.grows_join _)))
  intro t ht
  obtain ⟨b,hb,hy⟩ := h' j g (e.mono (z.grows_join _)) t ht
  exact hy.cash ⟨w.view b, fun _ _ => Watch.join_view ..⟩ ((D.booth j g).low ht.le hb)
    ht.le ((D.booth j g).through_heard ht.le hb (h j g e t ht))

omit [Studio] in
lemma onto (Λ : Period ι)
    {p : ℕ} [Fact p.Prime] (b : GL ι ℚ_[p]) :
    Function.Surjective (Watch.localDigit Λ b) := by
  have valid : Function.Surjective (Λ.directMark b).digit := by
    rw [directMark_eq]; exact Λ.mark_surjective _ _
  intro d
  obtain ⟨x,h⟩ := valid d
  exact ⟨Λ.coords x,h⟩

omit [Studio] in
lemma activator (s : Scene ι E κ) (j : Post E) (g : s.Good j.2) :
    ∃ (B : Lab finiteKit) (w : Watch s.Λ B), s.Even w j.2 := by
  obtain ⟨n,hn⟩ := s.exists_large_uniform 0
  let b := uniform j.1.val ι ^ n * s.Λ.fin j.1.val
  choose w hw using onto s.Λ b
  exact ⟨.ofFinite (Rel _ b),⟨w⟩,b,(hn j.2 g).screen le_rfl,Watch.even_reps hw⟩

private lemma settle {H : Geo finiteKit} [Control H] [Split H] {C : ALab finiteKit}
    {u : State H C.lab} {z : A → C} {z' : A.prod B → C} {a : State H A}
    {b : State H (A.prod B)} (ht : 0 ≤ t) (low : LowAll u 0)
    (plus : Plus C z z') (hu : Struck (listen C z u)) (hb : Heard C z' t u b)
    (cash : Struck b → tap b t = a ⊗ₑ anchor H B t) : Heard C z t u a :=
  let ⟨q,f⟩ := hb.after plus low ht hu
  (f a).mpr (cash q)

lemma Ticket.says (h : D.Ticket s z x) (hz : s.Fed z) (k : D.Seats s)
    (j : Post E) (g : s.Good j.2) (ht : 0 < t)
    (r : s.Rings D.P j.2 (D.meter j) z t) :
    D.Says s j z t (D.send j t x) := by
  obtain ⟨B,w,e⟩ := activator s j g
  obtain ⟨y,h'⟩ := k _ (hz.mono (z.grows_join w))
  obtain ⟨b,hb,hy⟩ := h' j g (e.mono (z.grows_join' _)) t ht
  have m := D.booth j g
  exact ⟨b,hb,settle ht.le (m.low ht.le hb)
    ⟨w.view b, fun _ _ => Watch.join_view ..⟩
    (m.through_ring ht.le hb r) hy ((h.returns hz h').exact j ht.le)⟩

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
