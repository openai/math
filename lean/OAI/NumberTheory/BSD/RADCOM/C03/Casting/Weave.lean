module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Grading
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Section

/-!
# Grade weaving

Swap hexagon on the grade gates; identify labels via grading joins.
Also the unit, associativity, and braid naturality identities on wire
entries.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting.Grading
open OAI.NumberTheory.HeckeWeil.G C02 Wire

variable {F : Frame} (g : Grading F) {a b c d e f : g.G}

lemma rev {M : Type*} [CommMonoid M] {a b c : M} (p : a*b=c) : b*a=c :=
  (mul_comm ..).trans p

def twist (p : a*b=c) : g.R c ⟶ᵍ g.R c :=
  (g.zip p)⁻¹ᵍ ≫ᵍ F.swap _ _ ≫ᵍ g.zip (rev p)

lemma eval_parallel (p : a*b=c) (s t ω x y) :
    F.eval (parallel (g.zip p) s t) ω (g.join p x y) =
      g.join p (F.eval s ω x) (F.eval t ω y) := by
  rw [parallel,F.eval_seq,eval_zip_inv,F.eval_seq,F.eval_par,eval_zip]

lemma eval_twist (p : a*b=c) (ω x y) :
    F.eval (g.twist p) ω (g.join p x y) = g.join (rev p) y x := by
  rw [twist,F.eval_seq,eval_zip_inv,F.eval_seq,F.eval_swap,eval_zip]

lemma twist_twist (p : a*b=c) :
    g.twist p ≫ᵍ g.twist (rev p) = F.id (g.R c) := by
  apply F.faithful
  intro ω
  rw [g.forall_join p]
  intro x y
  rw [F.eval_seq,eval_twist,eval_twist,F.eval_id]

lemma hexagon {k : g.G} (p : a*b=d) (q : d*c=f) (r : b*c=e) (s : a*e=f)
    (u : a*c=k) (v : k*b=f) :
    g.twist q = parallel (g.zip s) (F.id _) (g.twist r) ≫ᵍ
      parallel (g.zip v) (g.twist u) (F.id _) := by
  apply F.faithful
  intro ω
  rw [g.forall_join q,g.forall_join p]
  intro x y z
  rw [eval_twist,F.eval_seq,join_assoc g p q r s,eval_parallel,F.eval_id,
    eval_twist,← join_assoc g u v (rev r) s,
    eval_parallel,eval_twist,F.eval_id,join_assoc g (rev u) v p (rev q)]

lemma parallel_assoc (p : a*b=d) (q : d*c=f) (r : b*c=e) (s : a*e=f)
    (x y z) :
    parallel (g.zip q) (parallel (g.zip p) x y) z =
      parallel (g.zip s) x (parallel (g.zip r) y z) := by
  apply F.faithful
  intro ω
  rw [g.forall_join q,g.forall_join p]
  intro i j k
  rw [eval_parallel,eval_parallel,join_assoc g p q r s,join_assoc g p q r s,
    eval_parallel,eval_parallel]

lemma twist_nat (p : a*b=c) (x y) :
    parallel (g.zip p) x y ≫ᵍ g.twist p =
      g.twist p ≫ᵍ parallel (g.zip (rev p)) y x := by
  apply F.faithful
  intro ω
  rw [g.forall_join p]
  intro i j
  rw [F.eval_seq,eval_parallel,eval_twist,F.eval_seq,eval_twist,eval_parallel]

lemma par_right (x y) : parallel (g.zip (mul_one a)) x y = x := by
  apply F.faithful
  intro ω
  rw [g.forall_join (mul_one a)]
  intro i j
  rw [eval_parallel,join_one,join_one]

lemma par_left (x y) : parallel (g.zip (one_mul a)) x y = y := by
  apply F.faithful
  intro ω
  rw [g.forall_join (one_mul a)]
  intro i j
  rw [eval_parallel,one_join,one_join]

lemma pair_right (x) : pair (g.zip (mul_one a)) x 1 = x := by
  rw [pair_one]
  induction x using Wire.induction with
  | gate => rw [left_bead,par_right]
  | add _ _ h k => rw [map_add,h,k]
  | smul _ _ h => rw [map_smul,h]

lemma pair_left (x) : pair (g.zip (one_mul a)) 1 x = x := by
  rw [one_pair]
  induction x using Wire.induction with
  | gate => rw [right_bead,par_left]
  | add _ _ h k => rw [map_add,h,k]
  | smul _ _ h => rw [map_smul,h]

lemma pair_twist (p : a*b=c) (x y) :
    bead (g.twist p) * pair (g.zip p) x y =
      pair (g.zip (rev p)) y x * bead (g.twist p) := by
  induction x using Wire.induction with
  | add _ _ h k => simp [mul_add,add_mul,h,k]
  | smul _ _ h => simp [h]
  | gate =>
    induction y using Wire.induction with
    | add _ _ h k => simp [mul_add,add_mul,h,k]
    | smul _ _ h => simp [h]
    | gate => rw [pair_bead,pair_bead,← bead_seq,← bead_seq,twist_nat]

lemma pair_assoc (p : a*b=d) (q : d*c=f) (r : b*c=e) (s : a*e=f)
    (x y z) :
    pair (g.zip q) (pair (g.zip p) x y) z =
      pair (g.zip s) x (pair (g.zip r) y z) := by
  induction x using Wire.induction with
  | add _ _ h k => simp [h,k]
  | smul _ _ h => simp [h]
  | gate =>
    induction y using Wire.induction with
    | add _ _ h k => simp [h,k]
    | smul _ _ h => simp [h]
    | gate =>
      induction z using Wire.induction with
      | add _ _ h k => simp only [map_add,h,k]
      | smul _ _ h => simp only [map_smul,h]
      | gate => simp [parallel_assoc g p q r s]

end OAI.NumberTheory.BSD.RADCOM.C03.Casting.Grading
