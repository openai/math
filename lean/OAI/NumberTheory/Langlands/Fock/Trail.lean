module

public import OAI.NumberTheory.Langlands.Fock.Rail
import OAI.NumberTheory.Langlands.AFExact
import Mathlib.Tactic.Choose

/-!
Belts on sequences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

namespace weightSeq

variable {x y z : Table} {k : ℝ}

lemma eq (h : ∀ n, x n = y n) : weightSeq x = weightSeq y :=
  congrArg weightSeq (funext h)

lemma le_add (a : Decent x) (b : Decent y) (c : Decent z) (h : ∀ n, x n ≤ y n + z n) :
    weightSeq x ≤ weightSeq y + weightSeq z :=
  (mono a (b.add c) h).trans_eq (add y z)

lemma le_sub (a : Decent x) (b : Decent y) (c : Decent z) (h : ∀ n, x n ≤ y n - z n) :
    weightSeq x ≤ weightSeq y - weightSeq z := by
  rw [sub_eq_add_neg, ← map_neg]
  exact le_add a b c.neg (fun n => (h n).trans_eq (sub_eq_add_neg ..))

lemma le_mul (a : Decent x) (b : Decent y) (h : ∀ n, x n ≤ k • y n) :
    weightSeq x ≤ k * weightSeq y :=
  (mono a (b.const_mul k) h).trans_eq (const_mul k y)

lemma mul_le (a : Decent x) (b : Decent y) (h : ∀ n, k • x n ≤ y n) :
    k * weightSeq x ≤ weightSeq y :=
  (const_mul k x).symm.trans_le (mono (a.const_mul k) b h)

lemma abs_le_mul (b : Decent y) (h : ∀ n, |x n| ≤ k • y n) :
    |weightSeq x| ≤ k * weightSeq y :=
  (abs_mono (b.const_mul k) h).trans_eq (const_mul k y)

lemma conv_eq (b : Decent y) (c : Decent z) (h : ∀ n, x n = conv (y n) (z n)) :
    weightSeq x = weightSeq y * weightSeq z :=
  (eq (y := fun n => conv (y n) (z n)) h).trans (convolution b c)

lemma conv_le (a : Decent x) (b : Decent y) (c : Decent z)
    (h : ∀ n, x n ≤ conv (y n) (z n)) :
    weightSeq x ≤ weightSeq y * weightSeq z :=
  (mono a (b.conv c) h).trans_eq (convolution b c)

end weightSeq

variable (C : ℕ → Ac.{0}) [∀ n, Abel (C n)]

structure Trail where
  b (n) : Bill (C n)
  ok (n) : (b n).Valid

namespace Trail

variable {C} (t : Trail C)

@[instance_reducible] def rail : Rail C where
  gauge n := (t.b n).mass
  tally n := (t.ok n).tally
  nonneg n := (t.ok n).nonneg
  ker n := (t.ok n).ker
  coker n := (t.ok n).coker

abbrev cat := t.rail.cat

abbrev rank := t.rail.table (fun n => (t.b n).rank)
abbrev deg := t.rail.table (fun n => (t.b n).deg)
abbrev mass := t.rail.table (fun n => (t.b n).mass)

lemma mass_ok (X) : Decent (t.mass X) := X.2
lemma rank_ok (X) : Decent (t.rank X) :=
  (t.mass_ok X).of_le (fun n => (t.ok n).span.nonneg _) (fun n => (t.ok n).rank_le _)
lemma deg_ok (X) : Decent (t.deg X) :=
  (t.mass_ok X).of_abs_le (fun n => (t.ok n).deg_le _)

abbrev length : Length t.cat ℝ := t.rail.length (fun n => (t.ok n).span) t.rank_ok

@[instance_reducible] def belt : Belt t.cat where
  deg X := weightSeq (t.deg X)
  mass X := weightSeq (t.mass X)
  hi u X := ∀ n, (t.b n).hi u (X.1 n)
  lo u X := ∀ n, (t.b n).lo u (X.1 n)

lemma tally : Tally t.belt.mass := t.rail.avg_tally (fun n => (t.ok n).tally)

lemma valid : t.belt.Valid t.length where
  adds := t.rail.avg_counts (fun n => (t.ok n).adds)
  mass_iso := t.tally.iso
  mass_zero := t.tally.zero
  mass_bip := t.tally.add
  rank_le X := weightSeq.mono (t.rank_ok X) (t.mass_ok X) (fun n => (t.ok n).rank_le _)
  deg_le X := weightSeq.abs_mono (f := t.deg X) (t.mass_ok X) (fun n => (t.ok n).deg_le _)
  hi_mono h p n := (t.ok n).hi_mono (h n) p
  lo_mono h p n := (t.ok n).lo_mono (h n) p
  hi_zero u n := (t.ok n).hi_zero u
  lo_zero u n := (t.ok n).lo_zero u
  hi_bip h k n := (t.ok n).hi_bip (h n) (k n)
  lo_bip h k n := (t.ok n).lo_bip (h n) (k n)
  hi_epi m h n := (t.ok n).hi_epi ((t.rail.ev_exact n).map_epic m) (h n)
  lo_monoMap m h n := (t.ok n).lo_monoMap ((t.rail.ev_exact n).map_monic m) (h n)
  hi_deg {_ X} h := weightSeq.mul_le (t.rank_ok X) (t.deg_ok X) (fun n => (t.ok n).hi_deg (h n))
  lo_deg {_ X} h := weightSeq.le_mul (t.deg_ok X) (t.rank_ok X) (fun n => (t.ok n).lo_deg (h n))
  hi_mass {X} h := weightSeq.le_add (t.mass_ok X) (t.rank_ok X) (t.deg_ok X)
    (fun n => (t.ok n).hi_mass (h n))
  lo_mass {X} h := weightSeq.le_sub (t.mass_ok X) (t.rank_ok X) (t.deg_ok X)
    (fun n => (t.ok n).lo_mass (h n))
  cut u X := by
    choose H L f g s hi lo a using fun n => (t.ok n).cut u (X.1 n)
    have p : t.rail.slow H := t.rail.of_le (t.mass_ok X) (fun n =>
      (le_add_of_nonneg_right ((t.ok n).nonneg (L n))).trans_eq (a n).symm)
    have q : t.rail.slow L := t.rail.of_le (t.mass_ok X) (fun n =>
      (le_add_of_nonneg_left ((t.ok n).nonneg (H n))).trans_eq (a n).symm)
    refine ⟨t.rail.obj H p, t.rail.obj L q, t.rail.arr f, t.rail.arr g,
      t.rail.short.mpr s, hi, lo, ?_⟩
    exact t.rail.avg_add (f := fun n => (t.b n).mass)
      (x := X) (y := t.rail.obj H p) (z := t.rail.obj L q) a

end Trail

end OAI.NumberTheory.Langlands.Fock
