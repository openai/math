module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Space
import OAI.NumberTheory.Langlands.BlochKato.Price.Remote.Solve
import OAI.NumberTheory.Langlands.BlochKato.Price.Wire
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Perch
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Sample
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Upper
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Renew

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Remote

open scoped Classical
open Counter

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
variable {s : Set I} {p : Finset I}

/-!
## Spool. Threading an evaluation
-/

section

variable (C : Pre (o k) k s) {α : Type}

lemma note_eval_tensor (P : Pencil k I) (z : α → ℕ → C.V) (x : α → C.V) :
    C.note (fun i => C.eval P (fun j => C.t (z i j) (x i))) =
      C.note (fun i => C.eval P (z i)) * C.note x := by
  have e :
      C.note (fun i : α × ℕ => C.t (C.ink P i.2) (C.t (z i.1 i.2) (x i.1))) =
      C.note (fun i => C.t (C.t (C.ink P i.2) (z i.1 i.2)) (x i.1)) := by
    simp only [C.note_t, mul_assoc]
  rw [← C.note_t]
  apply Pre.note_lin e
  intro _ _ _ f g h i
  simp only [C.eval_ink P (Finset.Subset.refl _), map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => h (i, j)

lemma bill_eval_tensor (P : Pencil k I) (z) (x : C.V) :
    C.bill (C.eval P (fun j => C.t (z j) x)) = C.bill (C.eval P z) * C.bill x :=
  note_eval_tensor C P (fun _ => z) (fun _ => x)

end

/-!
## Gather. Weighing a reading in a larger room
-/

section

variable {C : Room k (p : Set I)} {R : Room k s}
variable (f : C.Hom R) (z : ℕ → R.V) (l : Finset ℕ)

def contract (x : ℕ → C.V) : R.V := ∑ i ∈ l, R.t (f.map (x i)) (z i)

lemma restricts {x y} (h : C.note x ≤ C.note y) :
    R.h (contract f z l x) ≤ R.h (contract f z l y) := by
  have : R.note (fun i => R.t (f.map (x i)) (z i)) ≤ R.note (fun i => R.t (f.map (y i)) (z i)) := by
    simpa only [R.note_t] using Pre.Doc.mul_mono (f.note_le h) (le_rfl : R.note z ≤ _)
  apply R.charge.bill_le
  apply Pre.bill_lin_le this
  intro _ _ _ g v h'
  simp only [contract, map_sum, h']

def gather (d : C.Doc ℕ) : ℝ := R.h (contract f z l d.rep)

lemma gather_mono : Monotone (gather f z l) :=
  fun _ _ le => restricts f z l (by simpa only [Pre.note_rep])

lemma gather_note (x) : gather f z l (C.note x) = R.h (contract f z l x) := by
  apply le_antisymm <;> apply restricts <;> simp [Pre.note_rep]

lemma gather_nn (d) : 0 ≤ gather f z l d :=
  R.nn _

lemma gather_zero : gather f z l 0 = 0 := by
  rw [← Pre.note_zero, gather_note]
  simp [contract, R.h_zero]

lemma gather_add [Finite s] (hs : Active s (Pre.patch s)) (x y) :
    gather f z l (x + y) ≤ soft (R.width (Pre.patch s)) (gather f z l x) (gather f z l y) := by
  have key (j) (v) :
      R.h (contract f z l (fun i => C.tag p j (v i))) = gather f z l (C.note v) := by
    rw [← gather_note, C.note_tag (fun _ => p) (fun _ => j), C.note_mark_const, one_mul]
  obtain ⟨x, rfl⟩ := C.note_surjective x
  obtain ⟨y, rfl⟩ := C.note_surjective y
  rw [← C.note_pair rfl, gather_note, ← key 0 x, ← key 1 y]
  simp only [contract, Pre.pair, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  apply R.add_le_soft hs <;> rw [Pre.coe_patch] <;> apply R.lives_full

lemma gather_fan (x d) :
    gather f z l (fan C.toPre ℕ x * d) = C.charge.ofBill x * gather f z l d := by
  obtain ⟨x, rfl⟩ := C.bill_surjective x
  obtain ⟨v, rfl⟩ := C.note_surjective d
  rw [fan_bill, ← C.note_t, gather_note, gather_note, C.charge.ofBill_bill]
  change _ = C.h x * _
  rw [← f.preserves, ← R.h_t]
  apply R.charge.bill_eq
  have :
      R.note (fun i => R.t (f.map (C.t x (v i))) (z i)) =
      R.note (fun i => R.t (f.map x) (R.t (f.map (v i)) (z i))) := by
    simp only [f.t, R.note_t, mul_assoc]
  apply Pre.bill_lin this
  intro _ _ _ g h e
  simp only [contract, map_sum, e]

lemma gather_ink {P : Pencil k I} (on : P.On p) (vars : P.vars ⊆ l) :
    gather f z l (C.note (C.ink P)) = R.h (R.eval P z) := by
  have :
      R.note (fun i => R.t (f.map (C.ink P i)) (z i)) =
      R.note (fun i => R.t (R.ink P i) (z i)) := by
    rw [R.note_t, R.note_t, f.note_map_ink on]
  rw [gather_note, R.eval_ink _ vars]
  apply R.charge.bill_eq
  apply Pre.bill_lin this
  intro _ _ _ g h e
  simp only [contract, map_sum, e]

lemma map_eval {P : Pencil k I} (on : P.On p) (v : ℕ → ℕ → C.V) :
    R.note (fun i => f.map (C.eval P (v i))) =
      R.note (fun i => R.eval P (fun j => f.map (v i j))) := by
  have e := Pre.note_pre (f.note_map_ink on) (Prod.snd (α := ℕ))
  simp only [Function.comp_def] at e
  have :
      R.note (fun i : ℕ × ℕ => f.map (C.t (C.ink P i.2) (v i.1 i.2))) =
      R.note (fun i => R.t (R.ink P i.2) (f.map (v i.1 i.2))) := by
    simp only [f.t, R.note_t, e]
  apply Pre.note_lin this
  intro _ _ _ g h eq i
  simp only [Pre.eval_ink _ P (Finset.Subset.refl _), map_sum]
  exact Finset.sum_congr rfl fun j _ => eq (i, j)

lemma gather_eval {P : Pencil k I} (on : P.On p) (v : ℕ → ℕ → C.V) :
    gather f z l (C.note (fun i => C.eval P (v i))) =
      R.h (R.eval P (fun j => contract f z l (fun i => v i j))) := by
  let w (i j) := R.t (f.map (v i j)) (z i)
  have e :
      R.note (fun i => R.t (f.map (C.eval P (v i))) (z i)) =
      R.note (fun i => R.eval P (w i)) := by
    unfold w
    rw [R.note_t, note_eval_tensor R.toPre P (fun i j => f.map (v i j)), map_eval f on]
  have : (fun j => contract f z l (fun i => v i j)) = ∑ i ∈ l, w i := by
    funext j
    rw [Finset.sum_apply]
    rfl
  rw [this, gather_note]
  apply R.charge.bill_eq
  apply Pre.bill_lin e
  intro _ _ _ g h eq
  rw [← R.run_apply, map_sum]
  simp only [contract, map_sum, eq, R.run_apply]

end

/-!
## Reel. Playing probe readings as powered columns
-/

section

variable {C D : Pre (o k) k (p : Set I)}
variable (t : Test k I) (ext : C.Hom D) (z : ℕ → D.V) (n : ℕ)

/-- A degree-`n` reading. -/
structure Reel where
  r : ℕ
  pos : 0 < r
  play : D.Doc Unit →+ C.Doc ℕ
  mono : Monotone play
  reads (P) : P = t.P ∨ P = t.Q → ∀ (m : ℕ) x,
    play (D.bill (D.eval P z) ^ m * push ext x) =
      if m = n then C.note (C.ink (P.power n)) * fan C _ (x * r) else 0
  env (v : ℕ → D.V) (x) : ∃ w : ℕ → ℕ → C.V, ∀ P : Pencil k I,
    play (D.bill (D.eval P v) * x) = C.note (fun i => C.eval P (w i))

theorem draws_eval (σ : D.V →ₗ[k] C.V)
    (label : ∀ m x, σ (D.label m x) = C.label m (σ x))
    (P : Pencil k I) (z : ℕ → D.V) :
    σ (D.eval P z) = C.eval P (fun j => σ (z j)) := by
  simp only [Pre.eval, Finsupp.sum, map_sum, label, map_smul]

lemma reel_of_probe (r : ℕ) (pos : 0 < r)
    (read : D.Doc Unit →+ C.Doc (Jobs n)) (mono : Monotone read)
    (p : Reads C D ext z n r read t.P)
    (q : Reads C D ext z n r read t.Q)
    (info : Draws C D read) :
    Nonempty (Reel t ext z n) := by
  obtain ⟨σ, draws, label⟩ := info
  obtain ⟨g, a, e⟩ := power_deck C n id
  simp only [id_eq] at e
  let play : D.Doc Unit →+ C.Doc ℕ := {
    toFun x := pullback C g (read x) * a
    map_zero' := by simp
    map_add' _ _ := by rw [map_add, map_add, add_mul]
  }
  refine ⟨r, pos, play, fun _ _ le => Pre.Doc.mul_mono (pullback_mono g (mono le)) le_rfl, ?_, ?_⟩
  · intro P h m x
    have reads : Reads C D ext z n r read P := by rcases h with rfl|rfl <;> assumption
    change pullback C g (read _) * a = _
    rw [reads]
    split
    · rw [map_mul, map_natCast, map_mul, pullback_fan, e, map_mul, map_natCast]
      ac_rfl
    simp
  intro v x
  obtain ⟨b, rfl⟩ := D.bill_surjective x
  let w i j := σ (g i) (D.t (v j) b)
  refine ⟨fun i j => C.t (w i j) (a.rep i), fun P => ?_⟩
  change pullback C g (read _) * a = _
  rw [note_eval_tensor, Pre.note_rep, ← bill_eval_tensor, draws, pullback_note]
  simp only [draws_eval _ (label _), w]

end

/-!
## Projection. A lower bound by readings
-/

section

variable {C : Room k (p : Set I)} {D : Pre (o k) k (p : Set I)}
variable {R : Room k s} (f : C.Hom R)
variable {t : Test k I} {ext : C.toPre.Hom D} {z : ℕ → D.V} {n : ℕ}

def roll (b : Reel t ext z n)
    (y : ℕ → R.V) (l : Finset ℕ) (v : D.Doc Unit) :=
  gather f y l (b.play v)

def gold (_ : C.Hom R) (b : Reel t ext z n)
    (y : ℕ → R.V) :=
  C.charge.ofBill (Nat.cast b.r) * R.h (R.eval (t.power n).Q y)

lemma nn (b : Reel t ext z n) (y) :
    0 ≤ gold f b y :=
  mul_nonneg (C.charge.ofBill_nn _) (R.nn _)

lemma play (b : Reel t ext z n)
    {P : Pencil k I} (piece : P = t.P ∨ P = t.Q) (on : P.On p)
    (y) {l : Finset ℕ} (vars : (P.power n).vars ⊆ l)
    (m : ℕ) (x) :
    roll f b y l (D.bill (D.eval P z) ^ m * push ext x) =
      if m = n then C.charge.ofBill x *
        (C.charge.ofBill (Nat.cast b.r) * R.h (R.eval (P.power n) y)) else 0 := by
  rw [roll, b.reads _ piece]
  split
  · rw [mul_comm (C.note _), gather_fan, gather_ink _ _ _ (on.power n) vars, map_mul, mul_assoc]
  exact gather_zero ..

lemma lower (hp : p.Nonempty) (on : t.On p)
    (b : Reel t ext z n) {l : Finset ℕ} (vars : (t.P.power n).vars ⊆ l)
    (x) {a : ℝ} (ha : 0 ≤ a)
    (le : ∀ y, roll f b y l (D.bill (D.eval t.P z) ^ n * push ext x) ≤ a * gold f b y) :
    R.profile t ^ n * C.charge.ofBill x ≤ a := by
  have here := include_on on f.incl
  rw [← R.profile_power here]
  refine R.profile_mul_le (here.power n) (C.charge.ofBill_nn x) (fun y => ?_)
  rw [Room.ratio, div_mul_eq_mul_div]
  rcases (R.nn (R.eval (t.power n).Q y)).eq_or_lt with hz | pos
  · simpa only [← hz, div_zero]
  apply (div_le_iff₀ pos).mpr
  specialize le y
  rw [play _ _ (Or.inl rfl) on.1 _ vars, ite_eq_left rfl, gold] at le
  have cop : 0 < C.charge.ofBill (Nat.cast b.r) := copies_price C hp b.pos
  apply le_of_mul_le_mul_left _ cop
  refine le_trans (le_of_eq ?_) (le.trans (le_of_eq ?_))
  · change _ * (R.h (R.eval (t.P.power n) y) * _) = _
    ac_rfl
  · ac_rfl

include f in
theorem basin_of_reels [Finite s] (hp : p.Nonempty) (on : t.On p)
    (b : ∀ n, Reel t ext z n) :
    ∃ w green, Basin R.profile t w C D ext z green := by
  let l n := (t.P.power n).vars ∪ (t.Q.power n).vars
  have hs : Active s (Pre.patch s) := by
    constructor
    · rw [← Finset.coe_nonempty, Pre.coe_patch]
      exact hp.to_set.mono f.incl
    rw [Pre.coe_patch]
  have nnw := R.width_nonneg hs
  let green (v : D.Doc Unit) (a : ℝ) :=
    0 ≤ a ∧ ∀ n y, roll f (b n) y (l n) v ≤ a * gold f (b n) y
  refine ⟨_, green, nnw, fun h => h.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨le_rfl, fun n y => ?_⟩
    simp only [roll, map_zero, gather_zero, zero_mul, le_refl]
  · intro x v a h g
    exact ⟨g.1, fun n y => le_trans (gather_mono f y _ ((b n).mono h)) (g.2 n y)⟩
  · intro x v a c h g
    refine ⟨soft_nonneg _ h.1 g.1, fun n y => ?_⟩
    rw [roll, map_add, ← soft_mul_right nnw (nn f _ y) h.1 g.1]
    exact (gather_add _ _ _ hs ..).trans
      (soft_mono nnw (gather_nn ..) (gather_nn ..) (h.2 n y) (g.2 n y))
  · intro u hu hu' v x a g
    refine ⟨g.1, fun n y => le_trans ?_ (g.2 n y)⟩
    obtain ⟨e, eq⟩ := (b n).env v x
    rw [roll, roll, eq, eq, gather_eval _ _ _ hu.1, gather_eval _ _ _ hu.2]
    exact (R.eval_le_profile (include_on hu f.incl) _).trans
      (mul_le_of_le_one_left (R.nn _) hu')
  · intro m x
    refine ⟨C.charge.ofBill_nn _, fun n y => ?_⟩
    rw [play _ _ (Or.inr rfl) on.2 _ Finset.subset_union_right]
    split
    · exact le_rfl
    · exact mul_nonneg (C.charge.ofBill_nn _) (nn f _ y)
  · intro n x a g
    exact lower f hp on (b n) Finset.subset_union_left x g.1 (g.2 n)

end

public theorem normalize [Finite s] (hp : Active s p)
    {C : Room k (p : Set I)} {R : Room k s} (f : C.Hom R)
    {t : Test k I} (on : t.On p) (ne : t.P ≠ 0) :
    ∃ E : Room k (p : Set I), Nonempty (C.Hom E) ∧ E.profile ≤ R.profile ∧
      E.profile t = R.profile t ∧ E.Attains t p := by
  obtain ⟨D, ext, z, hb⟩ := probes ladder hp.1 C.toPre t on
  have reels (n) : Nonempty (Reel t ext z n) := by
    obtain ⟨r, read, pos, mono, a, b, info⟩ := hb n
    exact reel_of_probe _ _ _ _ r pos read mono a b info
  obtain ⟨_, _, basin⟩ := basin_of_reels f hp.1 on (fun n => Classical.choice (reels n))
  obtain ⟨E, emb, le, x, num, denom⟩ := solve hp R on (f.width subset_rfl).symm basin
  have test := E.eval_le_profile on x
  have pos := E.profile_pos on ne
  have v := test.trans (mul_le_of_le_one_right pos.le denom)
  refine ⟨E, emb, le, (le t).antisymm (num.trans v), x, fun _ => E.lives_full _,
    denom.antisymm ?_, v.antisymm ((le t).trans num)⟩
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one]
  exact (le t).trans (num.trans test)

end OAI.NumberTheory.Langlands.BlochKato.Price.Remote
