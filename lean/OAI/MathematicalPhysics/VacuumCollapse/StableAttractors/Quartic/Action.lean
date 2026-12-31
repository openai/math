module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiff
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Group.TransferInstance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinPolyMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEHAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools

/-!
# Algebra of the quartic interaction (V K5–6)

Goal: an **exact** identity between *local currents* through the
focal region at fixed vertex time. It relates the wave forcing
in column three, a divergence, the quartic contact interaction
and the exchange of column two. The proof uses Einstein–Hilbert
variation over a differential ring.

* `Chord`: the truncated polynomial ring; `Chord.Van`, `Chord.Lead`
  and `vpoly` for perturbative order.
* `Frame`: reduced Ricci and gauge operators in this ring.
  Includes gauge propagation by Bianchi (`Frame.wave_C`).
* The action: `Frame.euler` (variation at complementary orders)
  and the resulting `Frame.Interaction.identity` (see the
  module `Incident` for how it's used).

## Chord

We only need bidegrees through (2, 2) in two fast generators, so
use nilpotents. Besides the y-variation marker, keep z-probe
and second-column markers for action calculations. Thus the five
generators (plus, minus, vary, probe, insert) have nilpotence
orders (3, 3, 2, 2, 2) respectively.

This lets us work with *finite* polynomial expressions, e.g.,
in the inverse metric; no per-step manual truncation necessary
and we can use `ER` polynomiality and differential identities
directly. The ring is a variant of Focus.Rows; the next module
(`Frame`) bridges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped ER.PolyRel.Tactic
section

/-- A surviving monomial; indexes a coefficient of a chord.
Degree `n` and harmonic `k` correspond to `a^n exp(i k T)`. -/
@[ext] structure Key where
  p : Fin 3
  m : Fin 3
  v : Fin 2
  e : Fin 2
  h : Fin 2
  deriving DecidableEq

instance : Finite Key :=
  Finite.of_injective (fun t => (t.p, t.m, t.v, t.e, t.h)) (by
    rintro ⟨p, m, v, e, h⟩ ⟨_, _, _, _, _⟩ he
    cases he; rfl)

-- Noncomputable enumeration to prevent reduction over all keys.

instance : Fintype Key := Fintype.ofFinite _

namespace Key

def n (t : Key) : ℕ := t.p.val + t.m.val
def k (t : Key) : ℤ := t.p.val - (t.m.val : ℤ)

theorem n_le (t : Key) : t.n ≤ 4 := by unfold n; omega

instance : Zero Key := ⟨⟨0, 0, 0, 0, 0⟩⟩

@[simp] theorem zero_p : p 0 = 0 := rfl
@[simp] theorem zero_m : m 0 = 0 := rfl
@[simp] theorem zero_v : v 0 = 0 := rfl
@[simp] theorem zero_e : e 0 = 0 := rfl
@[simp] theorem zero_h : h 0 = 0 := rfl
@[simp] theorem zero_n : n 0 = 0 := rfl
@[simp] theorem zero_k : k 0 = 0 := rfl

/-- Monomial product survives with key `t`. -/
structure Mix (a b t : Key) : Prop where
  p : a.p.val + b.p.val = t.p.val
  m : a.m.val + b.m.val = t.m.val
  v : a.v.val + b.v.val = t.v.val
  e : a.e.val + b.e.val = t.e.val
  h : a.h.val + b.h.val = t.h.val

variable {a b t : Key}

theorem Mix.n (h : Mix a b t) : a.n + b.n = t.n := by unfold Key.n; cases h; omega
theorem Mix.k (h : Mix a b t) : a.k + b.k = t.k := by unfold Key.k; cases h; omega

theorem Mix.swap (h : Mix a b t) : Mix b a t := by cases h; constructor <;> omega

@[simp] theorem zero_mix : Mix 0 b t ↔ b = t := by
  constructor
  · rintro ⟨hp, hm, hv, he, hh⟩
    simp only [zero_p, zero_m, zero_v, zero_e, zero_h, Fin.val_zero, zero_add] at *
    exact Key.ext (Fin.ext hp) (Fin.ext hm) (Fin.ext hv) (Fin.ext he) (Fin.ext hh)
  · rintro rfl; constructor <;> simp

@[simp] theorem mix_zero : Mix a 0 t ↔ a = t := ⟨fun h => zero_mix.mp h.swap,
  fun h => (zero_mix.mpr h).swap⟩

/-- Aux extension of multiplication of keys (allow wrap). -/
def joint (a b : Key) : Key := ⟨a.p+b.p, a.m+b.m, a.v+b.v, a.e+b.e, a.h+b.h⟩

private theorem sum_fin {n : ℕ} {a b c : Fin n} (h : a.val + b.val = c.val) :
    a + b = c :=
  Fin.ext (by rw [Fin.val_add, h, Nat.mod_eq_of_lt c.isLt])

theorem Mix.joint (h : Mix a b t) : a.joint b = t :=
  Key.ext (sum_fin h.p) (sum_fin h.m) (sum_fin h.v) (sum_fin h.e) (sum_fin h.h)

private theorem assoc {n : ℕ} {a b c r t : Fin n}
    (h : a.val+b.val = r.val) (g : r.val+c.val = t.val) :
    a.val + (b+c).val = t.val ∧ b.val + c.val = (b+c).val := by
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  constructor <;> omega

theorem Mix.assoc {c r : Key} (h : Mix a b r) (g : Mix r c t) :
    Mix a (b.joint c) t ∧ Mix b c (b.joint c) :=
  let ⟨p, q⟩ := Key.assoc h.p g.p
  let ⟨m, n⟩ := Key.assoc h.m g.m
  let ⟨v, w⟩ := Key.assoc h.v g.v
  let ⟨e, f⟩ := Key.assoc h.e g.e
  let ⟨h, i⟩ := Key.assoc h.h g.h
  ⟨⟨p, m, v, e, h⟩, ⟨q, n, w, f, i⟩⟩

theorem Mix.assoc' {c r : Key} (h : Mix b c r) (g : Mix a r t) :
    Mix (a.joint b) c t ∧ Mix a b (a.joint b) := by
  obtain ⟨u, v⟩ := h.swap.assoc g.swap
  rw [v.swap.joint]
  exact ⟨u.swap, v.swap⟩

open Finset

open Classical in
def splits (t : Key) : Finset (Key × Key) := univ.filter (fun z => Mix z.1 z.2 t)

@[simp] theorem mem_splits {z : Key × Key} : z ∈ t.splits ↔ Mix z.1 z.2 t := by
  classical
  simp [splits]

-- Reindexing as in Focus.Rows

theorem splits_assoc {M : Type*} [AddCommMonoid M] (f : Key → Key → Key → M) (t : Key) :
    (∑ a ∈ t.splits, ∑ b ∈ a.1.splits, f b.1 b.2 a.2) =
    ∑ a ∈ t.splits, ∑ b ∈ a.2.splits, f a.1 b.1 b.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij'
    (fun ⟨(_, c), a, b⟩ _ => ⟨(a, b.joint c), b, c⟩)
    (fun ⟨(a, _), b, c⟩ _ => ⟨(a.joint b, c), a, b⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals simp only [mem_sigma, mem_splits]
  · exact fun _ h => h.2.assoc h.1
  · exact fun _ h => h.2.assoc' h.1
  all_goals rintro _ ⟨_, h⟩; rw [h.joint]

theorem splits_swap {M : Type*} [AddCommMonoid M] (f : Key → Key → M) (t : Key) :
    (∑ z ∈ t.splits, f z.1 z.2) = ∑ z ∈ t.splits, f z.2 z.1 :=
  sum_bij' (fun z _ => z.swap) (fun z _ => z.swap)
    (fun _ h => mem_splits.mpr (mem_splits.mp h).swap)
    (fun _ h => mem_splits.mpr (mem_splits.mp h).swap)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem Mix.cancel {a b c t} (h : Mix a b t) (k : Mix a c t) : b = c := by
  cases h; cases k
  apply Key.ext <;> omega

end Key

/-- Truncated chord polynomial. -/
structure Chord (R : Type*) where
  cf : Key → R

namespace Chord

variable {R : Type*}

@[ext] theorem ext {f g : Chord R} (h : ∀ t, f.cf t = g.cf t) : f = g :=
  congrArg mk (funext h)

@[simp] theorem cf_mk (t : Key) (f : Key → R) : (mk f).cf t = f t := rfl

def mono [Zero R] (i : Key) (r : R) : Chord R :=
  ⟨fun j => if j = i then r else 0⟩

@[simp] theorem cf_mono [Zero R] (i : Key) (r : R) (t : Key) :
    (mono i r).cf t = if t = i then r else 0 := rfl

variable [CommRing R]

-- Keep these operations abstract to avoid reduction under large sums.

def AddSpec (_add : AddCommGroup (Chord R)) : Prop :=
  ∀ (f g : Chord R) t, (f+g).cf t = f.cf t + g.cf t

opaque withAdd : {a : AddCommGroup (Chord R) // AddSpec a} :=
  ⟨(⟨cf, mk, fun _ => rfl, fun _ => rfl⟩ : Chord R ≃ (Key → R)).addCommGroup,
    fun _ _ _ => rfl⟩

instance : AddCommGroup (Chord R) := withAdd.val

variable (f g : Chord R) (t : Key)

@[simp] theorem cf_add : (f+g).cf t = f.cf t + g.cf t := withAdd.property ..
@[simp] theorem cf_zero : (0 : Chord R).cf t = 0 := by
  simpa using cf_add (0 : Chord R) 0 t

def cfHom (t : Key) : Chord R →+ R where
  toFun x := x.cf t
  map_zero' := cf_zero _
  map_add' _ _ := cf_add ..

@[simp] theorem cf_neg : (-f).cf t = -f.cf t := map_neg (cfHom t) _
@[simp] theorem cf_sub : (f-g).cf t = f.cf t - g.cf t := map_sub (cfHom t) ..
@[simp] theorem cf_sum {ι : Type*} (s : Finset ι) (f : ι → Chord R) :
    (∑ i ∈ s, f i).cf t = ∑ i ∈ s, (f i).cf t :=
  map_sum (cfHom t) _ _

instance : One (Chord R) := ⟨mono 0 1⟩
def MulSpec (m : Mul (Chord R)) : Prop :=
  ∀ f g t, (m.mul f g).cf t = ∑ z ∈ t.splits, f.cf z.1 * g.cf z.2

opaque withMul : {m : Mul (Chord R) // MulSpec m} :=
  ⟨⟨fun x y => ⟨fun t => ∑ z ∈ t.splits, x.cf z.1 * y.cf z.2⟩⟩, fun _ _ _ => rfl⟩

instance : Mul (Chord R) := withMul.val

theorem cf_mul : (f*g).cf t = ∑ z ∈ t.splits, f.cf z.1 * g.cf z.2 :=
  withMul.property ..

theorem comm' : f*g = g*f := by
  ext i
  rw [cf_mul, cf_mul, Key.splits_swap (fun a b => f.cf a * g.cf b)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem cf_mono_mul {a b t} (h : Key.Mix a b t) (x : R) (f : Chord R) :
    (mono a x * f).cf t = x * f.cf b := by
  rw [cf_mul, Finset.sum_eq_single_of_mem (a, b) (Key.mem_splits.mpr h)]
  · simp
  · rintro ⟨i, j⟩ hm ne
    have hi : i ≠ a := by
      rintro rfl
      cases h.cancel (Key.mem_splits.mp hm)
      exact ne rfl
    simp [hi]

theorem cf_mono_zero_mul (r : R) : (mono 0 r * f).cf t = r * f.cf t :=
  cf_mono_mul (Key.zero_mix.mpr rfl) ..

theorem one_mul' : 1*f = f :=
  ext fun _ => (cf_mono_zero_mul ..).trans (one_mul _)

instance : CommRing (Chord R) where
  one_mul := one_mul'
  mul_one _ := (comm' ..).trans (one_mul' _)
  mul_comm := comm'
  mul_assoc x y z := by
    ext i
    simp only [cf_mul, Finset.sum_mul, Finset.mul_sum, _root_.mul_assoc]
    exact Key.splits_assoc (fun a b c => x.cf a * (y.cf b * z.cf c)) i
  zero_mul _ := by ext; simp [cf_mul]
  mul_zero _ := by ext; simp [cf_mul]
  left_distrib _ _ _ := by ext; simp only [cf_mul, cf_add, mul_add, Finset.sum_add_distrib]
  right_distrib _ _ _ := by ext; simp only [cf_mul, cf_add, add_mul, Finset.sum_add_distrib]

def C : R →+* Chord R where
  toFun := mono 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp only [cf_add, cf_mono]; split <;> simp
  map_one' := rfl
  map_mul' _ _ := by ext; rw [cf_mono_zero_mul]; simp

@[simp] theorem cf_C (r : R) : (C r).cf t = if t = 0 then r else 0 := rfl

theorem cf_C_mul (r : R) : (C r * f).cf t = r * f.cf t :=
  cf_mono_zero_mul ..

section
variable {S : Type*} [Field S] [Algebra S R]

instance : Algebra S (Chord R) where
  smul s x := ⟨fun i => s • x.cf i⟩
  algebraMap := C.comp (algebraMap S R)
  commutes' _ _ := mul_comm ..
  smul_def' _ _ := ext fun _ => (Algebra.smul_def ..).trans (cf_C_mul ..).symm

@[simp] theorem cf_smul (s : S) : (s • f).cf t = s • f.cf t := rfl

end

variable {f g t}

/-! ### Degree and projection -/

def part (d : ℕ) (f : Chord R) : Chord R :=
  ⟨fun i => if i.n = d then f.cf i else 0⟩

@[simp] theorem cf_part (d : ℕ) (f : Chord R) (i : Key) :
    (part d f).cf i = if i.n = d then f.cf i else 0 := rfl

def Supp (p : Key → Prop) (f : Chord R) : Prop :=
  ∀ i, f.cf i ≠ 0 → p i

variable {p q : Key → Prop}

theorem Supp.mono (hf : Supp p f) (h : ∀ i, p i → q i) : Supp q f :=
  fun i hi => h i (hf i hi)

theorem Supp.zero : Supp p (0 : Chord R) := fun _ h => (h (cf_zero _)).elim

theorem Supp.add (hf : Supp p f) (hg : Supp p g) : Supp p (f+g) := by
  intro i h
  rw [cf_add] at h
  by_cases he : f.cf i = 0
  · rw [he, zero_add] at h
    exact hg i h
  · exact hf i he

theorem Supp.neg (hf : Supp p f) : Supp p (-f) :=
  fun i hi => hf i (by simpa using hi)

theorem Supp.sub (hf : Supp p f) (hg : Supp p g) : Supp p (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem Supp.mul (hf : Supp p f) (hg : Supp q g) {r : Key → Prop}
    (h : ∀ i j t, Key.Mix i j t → p i → q j → r t) : Supp r (f*g) := by
  intro t ht
  rw [cf_mul] at ht
  obtain ⟨⟨i, j⟩, hm, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  exact h i j t (Key.mem_splits.mp hm) (hf i (left_ne_zero_of_mul ne))
    (hg j (right_ne_zero_of_mul ne))

theorem Supp.eq (hf : Supp p f) (h : ∀ i, p i → False) : f = 0 :=
  ext fun i => by rw [cf_zero]; exact by_contra fun ne => h i (hf i ne)

theorem Supp.monomial (a : R) {i : Key} (h : p i) : Supp p (Chord.mono i a) := by
  intro j ne
  rw [cf_mono] at ne
  split at ne
  · subst j; exact h
  · exact (ne rfl).elim

/-- Select a probe/insert marker, or none. -/
inductive Flag
  | plain | probe | insert

def Flag.get : Flag → Key → Fin 2
  | .plain => fun _ => 0
  | .probe => Key.e
  | .insert => Key.h

/-- Weighted degree: the perturbative degree, counting the selected marker as 4. -/
def Flag.deg (w : Flag) (t : Key) : ℤ :=
  t.n + 4 * (w.get t).val

theorem Flag.get_mix {i j t : Key} (w : Flag) (h : Key.Mix i j t) :
    (w.get i).val + (w.get j).val = (w.get t).val := by
  cases w
  · rfl
  · exact h.e
  · exact h.h

theorem Flag.deg_mix {i j t : Key} (w : Flag) (h : Key.Mix i j t) :
    w.deg i + w.deg j = w.deg t := by
  unfold deg
  rw [← h.n, ← w.get_mix h]
  omega

@[simp] theorem Flag.get_zero (w : Flag) : w.get 0 = 0 := by cases w <;> rfl
@[simp] theorem Flag.deg_zero (w : Flag) : w.deg 0 = 0 := by simp [deg]
@[simp] theorem Flag.deg_plain (i : Key) : plain.deg i = i.n := by simp [deg, get]

theorem Flag.deg_le (w : Flag) (t : Key) : w.deg t ≤ 8 := by
  have := t.n_le
  unfold deg
  omega

theorem Flag.deg_mono (w : Flag) (t : Key) : plain.deg t ≤ w.deg t := by
  rw [deg_plain]
  unfold deg
  omega

/-- Vanishing below given degree. -/
def Van (w : Flag) (d : ℤ) (f : Chord R) : Prop :=
  Supp (fun t => d ≤ w.deg t) f

variable {w : Flag} {d e : ℤ}

theorem Van.coeff (hf : Van w d f) (ht : w.deg t < d) : f.cf t = 0 :=
  by_contra fun ne => (hf t ne).not_gt ht

theorem Van.of_coeff (h : ∀ t, w.deg t < d → f.cf t = 0) : Van w d f :=
  fun t ne => le_of_not_gt fun ht => ne (h t ht)

theorem Van.eq (hf : Van w d f) (h : ∀ t, w.deg t < d) : f = 0 :=
  ext fun t => by rw [cf_zero]; exact hf.coeff (h t)

theorem Van.mono (hf : Van w d f) (h : e ≤ d) : Van w e f :=
  Supp.mono hf fun _ he => h.trans he

theorem Van.raise (hf : Van .plain d f) : Van w d f :=
  Supp.mono hf fun t he => he.trans (w.deg_mono t)

theorem Van.any : Van w 0 f := by
  intro t _
  unfold Flag.deg
  omega

theorem Van.zero : Van w d (0 : Chord R) := Supp.zero

theorem Van.add (hf : Van w d f) (hg : Van w d g) : Van w d (f+g) :=
  Supp.add hf hg

theorem Van.sub (hf : Van w d f) (hg : Van w d g) : Van w d (f-g) :=
  Supp.sub hf hg

theorem Van.mul (hf : Van w d f) (hg : Van w e g) : Van w (d+e) (f*g) :=
  Supp.mul hf hg fun _ _ _ h hp hq => (add_le_add hp hq).trans_eq (w.deg_mix h)

theorem Van.neg (hf : Van w d f) : Van w d (-f) := Supp.neg hf

theorem Van.right (hf : Van w d f) (g : Chord R) : Van w d (g*f) := by
  simpa only [zero_add] using (Van.any (w := w) (f := g)).mul hf

theorem Van.pow (hf : Van w d f) (k : ℕ) : Van w (k*d) (f^k) := by
  induction k with
  | zero => rw [Nat.cast_zero, zero_mul]; exact Van.any
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, pow_succ]; exact ih.mul hf

theorem part_supp (j : ℕ) (f : Chord R) : Supp (fun t => t.n = j) (part j f) := by
  intro t ne
  rw [cf_part] at ne
  split at ne
  · assumption
  · exact (ne rfl).elim

/-- Agreement with a relative margin. -/
structure Lead (w : Flag) (m d : ℤ) (f g : Chord R) : Prop where
  left : Van w d f
  right : Van w d g
  delta : Van w (d+m) (f-g)

variable {f' g' : Chord R} {m : ℤ}

theorem Van.lead (hf : Van w d f) : Lead w m d f f :=
  ⟨hf, hf, by rw [sub_self]; exact Van.zero⟩

theorem Lead.any : Lead w m 0 f f := Van.any.lead

theorem Lead.eq (h : Lead w m d f g) (hmd : 8 < d+m) : f = g :=
  sub_eq_zero.mp (h.delta.eq fun t => (w.deg_le t).trans_lt hmd)

theorem Lead.mono (h : Lead w m d f g) (he : e ≤ d) : Lead w m e f g :=
  ⟨h.left.mono he, h.right.mono he, h.delta.mono (by omega)⟩

theorem Lead.add (h : Lead w m d f f') (k : Lead w m d g g') :
    Lead w m d (f+g) (f'+g') :=
  ⟨h.left.add k.left, h.right.add k.right, by
    rw [add_sub_add_comm]; exact h.delta.add k.delta⟩

theorem Lead.mul (h : Lead w m d f f') (k : Lead w m e g g') :
    Lead w m (d+e) (f*g) (f'*g') :=
  ⟨h.left.mul k.left, h.right.mul k.right, by
    rw [← sub_add_sub_cancel (f*g) (f'*g), ← sub_mul, ← mul_sub]
    exact ((h.delta.mul k.left).mono (by omega)).add ((h.right.mul k.delta).mono (by omega))⟩

theorem Lead.symm (h : Lead w m d f g) : Lead w m d g f :=
  ⟨h.right, h.left, neg_sub f g ▸ h.delta.neg⟩

theorem Lead.of_right (hr : Van w d g) (hm : 0 ≤ m) (h : Van w (d+m) (f-g)) :
    Lead w m d f g :=
  ⟨sub_add_cancel f g ▸ (h.mono (by omega : d ≤ d+m)).add hr, hr, h⟩

theorem Lead.of_delta (h : Van w m (f-g)) : Lead w m 0 f g :=
  ⟨.any, .any, by rwa [zero_add]⟩

theorem Lead.coeff (h : Lead w m d f g) {t} (ht : w.deg t < d+m) :
    f.cf t = g.cf t :=
  sub_eq_zero.mp (by rw [← cf_sub]; exact h.delta.coeff ht)

/-- Euler variation along a marker; another way to read the derivative
coefficient of a dual number. -/
def mark (w : Flag) (f : Chord R) : Chord R :=
  ⟨fun t => if w.get t = 1 then f.cf t else 0⟩

@[simp] theorem cf_mark (w : Flag) (f : Chord R) (t : Key) :
    (mark w f).cf t = if w.get t = 1 then f.cf t else 0 := rfl

theorem mark_add (w : Flag) (f g : Chord R) : mark w (f+g) = mark w f + mark w g := by
  ext; simp only [cf_mark, cf_add]; split <;> simp

theorem mark_mul (w : Flag) (f g : Chord R) :
    mark w (f*g) = mark w f*g + f*mark w g := by
  ext t
  rw [cf_mark, cf_add, cf_mul, cf_mul, cf_mul, ← Finset.sum_add_distrib]
  split
  · refine Finset.sum_congr rfl ?_
    intro z hz
    have := w.get_mix (Key.mem_splits.mp hz)
    rw [cf_mark, cf_mark]
    split <;> split
    · exfalso; omega
    · simp
    · simp
    · exfalso; omega
  · refine (Finset.sum_eq_zero ?_).symm
    intro z hz
    have := w.get_mix (Key.mem_splits.mp hz)
    rw [cf_mark, cf_mark, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul, mul_zero, add_zero]

def marker [Algebra ℚ R] (w : Flag) : Derivation ℚ (Chord R) (Chord R) :=
  Derivation.mk'
    { toFun := mark w
      map_add' := mark_add w
      map_smul' := by
        intro q f
        ext
        rw [cf_mark, cf_smul, cf_smul, cf_mark, RingHom.id_apply]
        split <;> simp }
    (by
      intro f g
      change mark w (f*g) = f*mark w g + g*mark w f
      rw [mark_mul, mul_comm _ g, add_comm])

/-! ### Smooth coefficients on the inner face -/

def smooth : Subalgebra ℂ (X 3 → ℂ) where
  carrier := {f | ∀ x, CAt ⊤ f x}
  add_mem' hf hg x := (hf x).add (hg x)
  mul_mem' hf hg x := (hf x).mul (hg x)
  algebraMap_mem' _ _ := contDiffAt_const

/-- Smooth complex-valued functions of the three spatial variables. -/
def Smooth := ↥smooth

instance : CommRing Smooth := inferInstanceAs (CommRing ↥smooth)
instance : Algebra ℚ Smooth := inferInstanceAs (Algebra ℚ ↥smooth)
instance : Algebra ℂ Smooth := inferInstanceAs (Algebra ℂ ↥smooth)

abbrev Poly := Chord Smooth

namespace Smooth

def val (a : Smooth) : X 3 → ℂ := a.1

@[ext] theorem ext {a b : Smooth} (h : ∀ x, a.val x = b.val x) : a = b :=
  Subtype.ext (funext h)

theorem cAt (a : Smooth) (x : X 3) : CAt ⊤ a.val x := a.prop x
theorem diff (a : Smooth) (x : X 3) : DifferentiableAt ℝ a.val x :=
  (a.cAt x).diff le_top

def D (i : Fin 3) : Smooth →+ Smooth where
  toFun a := ⟨pd i a.val, fun x => (a.cAt x).pd i le_top⟩
  map_zero' := Subtype.ext (funext fun _ => pd_const ..)
  map_add' a b := Subtype.ext (funext fun x => pd_add i (a.diff x) (b.diff x))

@[simp] theorem val_D (i : Fin 3) (a : Smooth) :
    (D i a).val = pd i a.val := rfl

theorem D_mul (i : Fin 3) (a b : Smooth) :
    D i (a*b) = D i a*b + a*D i b :=
  Subtype.ext (funext fun x => pd_mul i (a.diff x) (b.diff x))

theorem D_comm (i j : Fin 3) (a : Smooth) : D i (D j a) = D j (D i a) :=
  Subtype.ext (funext fun x => pd_comm i j ((a.cAt x).lower le_top))

abbrev K : ℂ →+* Smooth := algebraMap ℂ Smooth

@[simp] theorem K_val (z : ℂ) : (K z).val = fun _ => z := rfl

@[simp] theorem D_K (i : Fin 3) (z : ℂ) : D i (K z) = 0 :=
  Subtype.ext (funext fun _ => pd_const ..)

/-- Spacetime differentiation at given harmonic key. -/
def partialAt (t : Key) : Fin 4 → Smooth →+ Smooth :=
  Fin.cases
    ⟨⟨fun a => K (Complex.I * t.k) * a, mul_zero _⟩, mul_add _⟩
    D

@[simp] theorem partialAt_zero (t : Key) (a : Smooth) :
    partialAt t 0 a = K (Complex.I * t.k) * a := rfl

@[simp] theorem partialAt_succ (t : Key) (i : Fin 3) :
    partialAt t i.succ = D i := by simp [partialAt]

theorem partialAt_mul {i j t : Key} (h : Key.Mix i j t) (s : Fin 4) (a b : Smooth) :
    partialAt t s (a*b) = partialAt i s a*b + a*partialAt j s b := by
  cases s using Fin.cases
  · rw [partialAt_zero, partialAt_zero, partialAt_zero, ← h.k]; push_cast; ring
  · simp [D_mul]

theorem partialAt_comm (t : Key) (r s : Fin 4) (a : Smooth) :
    partialAt t r (partialAt t s a) = partialAt t s (partialAt t r a) := by
  cases r using Fin.cases <;> cases s using Fin.cases
  · rfl
  · simp only [partialAt_zero, partialAt_succ, D_mul, D_K, zero_mul, zero_add]
  · simp only [partialAt_zero, partialAt_succ, D_mul, D_K, zero_mul, zero_add]
  · rw [partialAt_succ, partialAt_succ, D_comm]

@[simp] theorem partialAt_mul_K (t : Key) (s : Fin 4) (z : ℂ) (a : Smooth) :
    partialAt t s (K z*a) = K z*partialAt t s a := by
  cases s using Fin.cases
  · rw [partialAt_zero, partialAt_zero, mul_left_comm]
  · simp [D_mul]

variable (J : Fin 4 → Fin 4 → ℝ)

/-- Change frame; J maps lab vectors into sky-frame components. -/
def lab (t : Key) (s : Fin 4) : Smooth →+ Smooth where
  toFun a := ∑ r, K (J r s) * partialAt t r a
  map_zero' := by simp
  map_add' x y := by simp only [map_add, mul_add, Finset.sum_add_distrib]

theorem lab_eq (t : Key) (s : Fin 4) (a : Smooth) :
    lab J t s a = ∑ r, K (J r s) * partialAt t r a := rfl

theorem lab_mul {i j t : Key} (h : Key.Mix i j t) (s : Fin 4) (a b : Smooth) :
    lab J t s (a*b) = lab J i s a*b + a*lab J j s b := by
  simp only [lab_eq, partialAt_mul h, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lab_comm (t : Key) (r s : Fin 4) (a : Smooth) :
    lab J t r (lab J t s a) = lab J t s (lab J t r a) := by
  simp only [lab_eq, map_sum, partialAt_mul_K]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm, partialAt_comm]

theorem lab_K {t : Key} (ht : t.k = 0) (s : Fin 4) (z : ℂ) :
    lab J t s (K z) = 0 := by
  rw [lab_eq]
  apply Finset.sum_eq_zero
  intro i _
  cases i using Fin.cases <;> simp [ht]

end Smooth

section
variable (J : Fin 4 → Fin 4 → ℝ)

def derivatives : Diff (Fin 4) Poly where
  D s f := mk fun t => Smooth.lab J t s (f.cf t)
  add _ _ _ := ext fun _ => by simp
  mul s f g := by
    ext t : 1
    rw [cf_mk, cf_mul, map_sum, cf_add, cf_mul, cf_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ h => Smooth.lab_mul J (Key.mem_splits.mp h) ..
  swap _ _ _ := ext fun _ => Smooth.lab_comm ..

@[simp] theorem cf_derivatives (s : Fin 4) (f : Poly) (t : Key) :
    (derivatives J s f).cf t = Smooth.lab J t s (f.cf t) := rfl

theorem Van.derivatives {f : Poly} (hf : Van w d f) (s : Fin 4) :
    Van w d (derivatives J s f) :=
  Van.of_coeff fun t ht => by rw [cf_derivatives, hf.coeff ht, map_zero]

theorem Lead.derivatives {f g : Poly} (h : Lead w m d f g) (s : Fin 4) :
    Lead w m d (derivatives J s f) (derivatives J s g) := by
  refine ⟨h.left.derivatives J s, h.right.derivatives J s, ?_⟩
  rw [← (Chord.derivatives J).sub]
  exact h.delta.derivatives J s

theorem mark_derivatives (w : Flag) (s : Fin 4) (f : Poly) :
    mark w (derivatives J s f) = derivatives J s (mark w f) := by
  ext t : 1
  rw [cf_mark, cf_derivatives, cf_derivatives, cf_mark]
  split
  · rfl
  · exact (map_zero _).symm

/-- Embed real constants. -/
def real : ℝ →+* Poly :=
  C.comp (Smooth.K.comp Complex.ofRealHom)

@[simp] theorem derivatives_real (s : Fin 4) (x : ℝ) :
    derivatives J s (real x) = 0 := by
  ext t : 1
  simp only [real, RingHom.comp_apply, cf_derivatives, cf_C, cf_zero]
  split
  · subst t; exact Smooth.lab_K _ rfl ..
  · exact map_zero _

end

end Chord
end

/-!
## Flat perturbations in the chord ring

Algebra for [V] K5–6. Work with arbitrary constant change of frame;
later this is the frame putting the scalar wave operator in Helmholtz form.
Operators act on a perturbation H starting in degree one:

* M is full metric, inv its inverse, rho normalized volume density;
* C is gauge, R reduced Ricci, P its linear part, Q its quadratic part.
  Formula N for nonlinear remainder manifestly quadratic.
* Bianchi estimate wave_C.

Using Wave.Einstein algebraic identities. Order estimates via its
`polyrel` tactic (see `vpoly` below).
-/

section
open Chord ER ER.Raw

namespace Chord

/-! ### Order estimates on polynomials -/

variable {R : Type} [CommRing R] {w : Flag} {m d : ℤ} {f g : Chord R}
variable [Algebra ℚ R]

def leadRel (w : Flag) (m : ℤ) : PolyRel Unit (Chord R) (Chord R) where
  rel d f := Lead w m d (f ())
  zero _ := Van.zero.lead
  rat _ := Lead.any
  add := Lead.add
  mul := Lead.mul

theorem lead_iff : Lead w m d f g ↔ (leadRel w m).rel d (fun _ => f) g := Iff.rfl

theorem van_iff (m : ℤ) : Van w d f ↔ (leadRel w m).rel d (fun _ => f) f :=
  ⟨Van.lead, Lead.left⟩

/-- Estimate the perturbative order (or agreement to leading order)
of polynomial expressions. -/
scoped macro "vpoly" : tactic =>
  `(tactic| (simp only [lead_iff, van_iff 1] at *; intros; change PolyRel.rel _ _ _ _; polyrel))

end Chord

section

variable {R S : Type} [CommRing R] [CommRing S]

theorem map_isInv (f : R →+* S) {g u} (h : IsInv g u) :
    IsInv (f ∘ g) (f ∘ u) := by
  intro i j
  have e := congrArg f (h i j)
  simpa only [map_sum, map_mul, apply_ite f, map_one, map_zero] using! e

theorem matrix_mul (g u : Ten R) (h : IsInv g u) : matrix g * matrix u = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact h i j

theorem det_mul (g u : Ten R) (h : IsInv g u) : det u * det g = 1 := by
  rw [mul_comm, det, det, ← Matrix.det_mul, matrix_mul _ _ h, Matrix.det_one]

end

/-! ### Polynomial formulas -/

namespace Form

variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- A version of raising both indices keeping the raisers separate. -/
def raiseMix (u v h : Ten R) : Ten R :=
  pack fun i j => ∑ k, ∑ l, unpack u i k * unpack v j l * unpack h k l

theorem raiseMix_matrix (u v h : Ten R) :
    raiseMix u v h = pack (matrix u * matrix h * matrix v) := by
  unfold raiseMix
  congr 1
  funext i j
  rw [mul_assoc]
  simp only [Matrix.mul_apply, matrix, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    rw [unpack_swap v j, mul_assoc, mul_comm (unpack v l j)]

theorem raiseMix_inv {g u G v : Ten R} (hu : IsInv g u) (hv : IsInv G v) :
    raiseMix u v (G-g) = u-v := by
  rw [raiseMix_matrix, show matrix (G-g) = matrix G - matrix g from rfl, mul_sub, sub_mul,
    matrix_mul _ _ hu.symm, one_mul, mul_assoc, matrix_mul _ _ hv, mul_one]
  exact pack_unpack (u-v)

-- Taylor polynomials for (1 + x)⁻¹ and (1 + x)^(1/2)

def geom (x : R) := 1-x+x^2-x^3+x^4
def root (x : R) :=
  let t := half^2 * x
  1 + 2*t - 2*t^2 + 4*t^3 - 10*t^4

omit [Algebra ℚ R] in
theorem geom_ok (x : R) (h : x^5 = 0) : (1+x) * geom x = 1 := by
  calc
    _ = 1 + x^5 := by unfold geom; ring
    _ = 1 := by rw [h, add_zero]

theorem root_ok (x : R) (h : x^5 = 0) : root x ^ 2 = 1+x := by
  let t := half^2 * x
  have ht : t^5 = 0 := by unfold t; rw [mul_pow, h, mul_zero]
  calc
    _ = 1 + 4*t := by
      change (1 + 2*t - 2*t^2 + 4*t^3 - 10*t^4)^2 = _
      linear_combination (100*t^3 - 80*t^2 + 56*t - 56) * ht
    _ = 1 + x := by
      unfold t
      rw [← mul_assoc, show (4 : R) = 2^2 by ring, ← mul_pow,
        two_mul, half_add_half, one_pow, one_mul]

variable (u M : Ten R)

def delta := det u * det M - 1
def detInv := det u * geom (delta u M)
def inverse := (detInv u M) • adj M
def rho := root (delta u M)

variable (v h : Ten R) (p : Four (Ten R)) (q : Four (Four (Ten R)))

def linear := (-half : R) • wave u q
def red := quadratic u p + linear u q

/-- Nonlinear terms in red, arranged to have two perturbative inputs.
Set v = u for the bare quadratic. -/
def nonlinear :=
  quadratic v p + (half : R) • wave (raiseMix u v h) q

omit [Algebra ℚ R] in
theorem wave_sub {ι : Type} (q : Four (Four (ι → R))) :
    wave (u-v) q = wave u q - wave v q := by
  funext
  simp only [wave, unpack, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem red_decomp (g : Ten R) (hu : IsInv g u) (hv : IsInv (g+h) v) :
    red v p q = linear u q + nonlinear u v h p q := by
  have hi := raiseMix_inv hu hv
  rw [add_sub_cancel_left] at hi
  rw [nonlinear, hi, wave_sub, red, linear, linear, neg_smul, neg_smul, smul_sub]
  abel

end Form

section
variable {X R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
variable (P : PolyRel X R S)

polyweights Form.raiseMix a b c [a, b, c] : a+b+c
polyweights Form.geom [0] : 0
polyweights Form.root [0] : 0 := by simp only [Form.root]; polyrel
polyweights Form.delta [0, 0] : 0
polyweights Form.detInv [0, 0] : 0
polyweights Form.inverse [0, 0] : 0
polyweights Form.rho [0, 0] : 0
polyweights Form.linear a b [a, b] : a+b
polyweights Form.red a [0, a, 2*a] : 2*a
polyweights Form.nonlinear a [0, 0, a, a, a] : 2*a

end

/-! ### Flat-frame operators -/

/-- Constant frame for the lab derivatives. -/
structure Frame where
  g : Ten ℝ
  temporal : Temporal (unpack g)
  J : Mat 4

namespace Frame

variable (b : Frame)

def D := derivatives b.J
def flat := real ∘ b.g
def up := real ∘ invTen b.g

theorem isInv : IsInv b.flat b.up :=
  map_isInv _ (invTen_isInv_temporal b.temporal)

@[simp] theorem D_real (s : Fin 4) (x : ℝ) : b.D s (real x) = 0 :=
  derivatives_real ..

@[simp] theorem D_flat (s i) : b.D s (b.flat i) = 0 := b.D_real ..
@[simp] theorem D_up (s i) : b.D s (b.up i) = 0 := b.D_real ..

@[simp] theorem cf_D (s : Fin 4) (f : Poly) (t) :
    (b.D s f).cf t = Smooth.lab b.J t s (f.cf t) := rfl

variable (H : Ten Poly)

def M := b.flat + H
def inv := Form.inverse b.up (b.M H)
def rho := Form.rho b.up (b.M H)

abbrev grad := d4 b.D H
abbrev hess := dd4 b.D H

def jet := Inp.mk (b.M H) (b.grad H) (b.hess H) 0

/-- Reduced Ricci. -/
def R := Form.red (b.inv H) (b.grad H) (b.hess H)
def P := Form.linear b.up (b.hess H)
def N := Form.nonlinear b.up (b.inv H) H (b.grad H) (b.hess H)

/-- Quadratic part in R. -/
def Q := Form.nonlinear b.up b.up H (b.grad H) (b.hess H)

def C := lorenz (b.inv H) (b.grad H)
def C₁ := lorenz b.up (b.grad H)

def pair := deWitt b.up

/-! ### Formal inverse -/

theorem delta_flat : Form.delta b.up b.flat = 0 :=
  sub_eq_zero.mpr (det_mul _ _ b.isInv)

@[simp] theorem M_zero : b.M 0 = b.flat := add_zero _

/-- Positive-order perturbation. -/
abbrev Small (H : Ten Poly) := ∀ i, Van .plain 1 (H i)

variable {H} {K : Ten Poly} {w : Chord.Flag} {m d : ℤ}

theorem up_lead (w m) (i) : Lead w m 0 (b.up i) (b.up i) := .any

theorem M_flat (h : Small H) (i) : Lead w 1 0 (b.M H i) (b.flat i) :=
  .of_delta (by simpa only [M, Pi.add_apply, add_sub_cancel_left] using (h i).raise)

theorem van_delta (h : Small H) : Van .plain 1 (Form.delta b.up (b.M H)) := by
  have hM := b.M_flat (w := .plain) h
  have hu := b.up_lead .plain 1
  have e : Lead .plain 1 0 (Form.delta b.up (b.M H)) (Form.delta b.up b.flat) := by
    vpoly
  simpa only [b.delta_flat, sub_zero, zero_add] using e.delta

theorem nil_delta (h : Small H) : Form.delta b.up (b.M H) ^ 5 = 0 := by
  refine ((b.van_delta h).pow 5).eq fun t => ?_
  rw [Flag.deg_plain]
  have := t.n_le
  omega

theorem det_ok (h : Small H) : det (b.M H) * Form.detInv b.up (b.M H) = 1 := by
  rw [Form.detInv, ← mul_assoc, mul_comm _ (det b.up)]
  have e : det b.up * det (b.M H) = 1+Form.delta b.up (b.M H) := by
    rw [Form.delta, add_sub_cancel]
  rw [e]
  exact Form.geom_ok _ (b.nil_delta h)

theorem inv_ok (h : Small H) : IsInv (b.M H) (b.inv H) :=
  isInv_of_det _ (b.det_ok h)

theorem rho_sq (h : Small H) : b.rho H ^ 2 = det b.up * det (b.M H) := by
  rw [rho, Form.rho, Form.root_ok _ (b.nil_delta h), Form.delta, add_sub_cancel]

theorem rho_unit (h : Small H) : IsUnit (b.rho H) := by
  have h₂ := IsUnit.of_mul_eq_one _ (det_mul _ _ b.isInv)
  have h₃ := IsUnit.of_mul_eq_one _ (b.det_ok h)
  have h₄ := h₂.mul h₃
  rw [← b.rho_sq h, sq] at h₄
  exact ((Commute.refl _).isUnit_mul_iff.mp h₄).1

theorem small_zero : Small 0 := fun _ => Van.zero

@[simp] theorem inv_zero : b.inv 0 = b.up := by
  apply (b.inv_ok small_zero).unique
  rw [M_zero]
  exact b.isInv

@[simp] theorem rho_zero : b.rho 0 = 1 := by
  simp [rho, Form.rho, delta_flat, Form.root]

theorem R_eq (h : Small H) : b.R H = b.P H + b.N H :=
  Form.red_decomp _ _ _ _ _ _ b.isInv (b.inv_ok h)

/-! ### Estimates -/

theorem grad_lead (h : ∀ i, Lead w m d (H i) (K i)) (s i) :
    Lead w m d (b.grad H s i) (b.grad K s i) :=
  (h i).derivatives b.J s

theorem hess_lead (h : ∀ i, Lead w m d (H i) (K i)) (s t i) :
    Lead w m d (b.hess H s t i) (b.hess K s t i) :=
  (b.grad_lead h t i).derivatives b.J s

theorem M_lead (h : ∀ i, Lead w m 0 (H i) (K i)) (i) :
    Lead w m 0 (b.M H i) (b.M K i) :=
  Lead.any.add (h i)

theorem inv_lead (h : ∀ i, Lead w m 0 (H i) (K i)) (i) :
    Lead w m 0 (b.inv H i) (b.inv K i) := by
  have hu := b.up_lead w m
  have hm := b.M_lead h
  unfold inv
  vpoly

theorem C_lead (h : ∀ i, Lead w m d (H i) (K i)) (hd : 0 ≤ d) (i) :
    Lead w m d (b.C H i) (b.C K i) := by
  have hg := b.grad_lead h
  have hi := b.inv_lead fun j => (h j).mono hd
  unfold C
  vpoly

theorem inv_flat (h : ∀ i, Van w 1 (H i)) (i) :
    Lead w 1 0 (b.inv H i) (b.up i) := by
  rw [← b.inv_zero]
  apply b.inv_lead
  intro j
  exact .of_delta (by rw [Pi.zero_apply, sub_zero]; exact h j)

theorem rho_flat (h : Small H) : Lead w 1 0 (b.rho H) 1 := by
  rw [← b.rho_zero]
  have hu := b.up_lead w 1
  have hm := b.M_flat (w := w) h
  rw [rho, rho, M_zero]
  vpoly

theorem N_lead (h : ∀ i, Lead w m 1 (H i) (K i)) (i) :
    Lead w m 2 (b.N H i) (b.N K i) := by
  have hg := b.grad_lead h
  have hh := b.hess_lead h
  have hi := b.inv_lead fun j => (h j).mono (by decide)
  have hu := b.up_lead w m
  unfold N
  vpoly

theorem N_quad (h : ∀ i, Lead w 1 1 (H i) (K i)) (i) :
    Lead w 1 2 (b.N H i) (b.Q K i) := by
  have hg := b.grad_lead h
  have hh := b.hess_lead h
  have hi := b.inv_flat fun j => (h j).left
  have hu := b.up_lead w 1
  unfold N Q
  vpoly

theorem C_lin (h : ∀ i, Lead w 1 1 (H i) (K i)) (i) :
    Lead w 1 1 (b.C H i) (b.C₁ K i) := by
  have hg := b.grad_lead h
  have hi := b.inv_flat fun j => (h j).left
  unfold C C₁
  vpoly

theorem P_lead (h : ∀ i, Lead w m d (H i) (K i)) (i) :
    Lead w m d (b.P H i) (b.P K i) := by
  have hh := b.hess_lead h
  have hu := b.up_lead w m
  unfold P
  vpoly

theorem P_van (h : ∀ i, Van w d (H i)) (i) : Van w d (b.P H i) :=
  (b.P_lead (m := 1) (fun j => (h j).lead) i).left

theorem P_add (H K) : b.P (H+K) = b.P H + b.P K := by
  funext
  simp only [P, hess, dd4, Form.linear, wave, Pi.smul_apply, Pi.add_apply, b.D.add,
    mul_add, Finset.sum_add_distrib, smul_add]

end Frame

/-! ### No auxiliary inputs

We link with Einstein's more general operators `stress` etc.,
to use the Bianchi identity and for translation from
`Low.Solved` in the next module.
-/

namespace Form

variable {R : Type} [CommRing R] (g u : Ten R)
  (p : Four (Ten R)) (q : Four (Four (Ten R)))

theorem physD_zero : physD g p 0 = p := by
  funext
  simp [physD]

theorem physDD_zero : physDDlow g p 0 0 = 0 := by
  funext
  simp [physDDlow]

theorem mv_zero : mv g 0 = 0 := by funext; simp [mv]

theorem tr_zero : tr u 0 = 0 := by simp [tr, unpack]

theorem upper_zero : gSourceUpper u 0 = 0 := by
  funext
  exact (add_zero _).trans (tr_zero u)

theorem gSource_zero : gSource g u 0 = 0 := by
  rw [gSource, upper_zero, mv_zero]
  exact sub_self _

variable [Algebra ℚ R]

theorem dGSource_zero : dGSource g u p 0 0 = 0 := by
  funext i
  change gSource g u 0 - _ + mv _ (fun _ => tr (raiseBoth u (p i)) 0) = 0
  simp only [gSource_zero, upper_zero, mv_zero, tr_zero, sub_self, zero_add]
  exact mv_zero _

theorem C_zero : Raw.C g u p 0 = lorenz u p := by
  rw [Raw.C, gSource_zero, show z (0 : Aux R) = 0 from rfl, physD_zero, add_zero]

theorem dC_zero : dC g u p q 0 0 = dLorenz u p q := by
  change dLorenz u (physD _ _ 0) (_ + physDDlow _ _ 0 0) + _ = _
  rw [physD_zero, physDD_zero, dGSource_zero, add_zero, add_zero]

theorem pack_zero : pack 0 = (0 : Ten R) := pack_unpack (0 : Ten R)

theorem symMul_zero (c : Four R) : symMul 0 c = 0 := by
  simp only [symMul, Pi.zero_apply, zero_mul]
  exact pack_zero

theorem B_zero (c : Four R) (dc) : B g u 0 c dc = -rev g u (pack dc) := by
  change symMul (mv g 0) c - rev g u (pack dc - ∑ k, (c k) • (0 : Ten R)) = _
  simp only [mv_zero, symMul_zero, smul_zero, Finset.sum_const_zero, sub_zero, zero_sub]

theorem ric_red : ric u p q = red u p q + pack (dLorenz u p q) := by
  rw [ric, red, linear, neg_smul]
  abel

theorem stress_zero : stress g u p q 0 0 0 0 = rev g u (red u p q) := by
  change rev g u (ricPhys _ _ _ _ 0 0) + _ + _ - _ = _
  rw [sub_zero, zero_smul, add_zero, ricPhys, physD_zero, physDD_zero, add_zero, ric_red,
    (rev_linear _ _).map_add, B_zero, dC_zero, add_neg_cancel_right]

theorem reduced_zero (hu : IsInv g u) :
    reduced g u p q 0 0 0 0 = (-2 : R) • red u p q := by
  rw [reduced_eq_stress hu, stress_zero, hu.rev_rev]

end Form

namespace Frame

variable (b : Frame) (H : Ten Poly)

@[simp] theorem d4_M : d4 b.D (b.M H) = b.grad H := by
  funext
  simp only [d4, M, grad, Pi.add_apply, b.D.add, D_flat, zero_add]

@[simp] theorem dd4_M : dd4 b.D (b.M H) = b.hess H := by
  funext
  simp only [dd4, M, hess, Pi.add_apply]
  rw [b.D.add, D_flat, zero_add]

theorem jet_exact : (b.jet H).Exact b.D := by
  have e : b.jet H = Inp.metricInput b.D (b.M H) := by
    rw [Inp.metricInput, d4_M, dd4_M]
    rfl
  rw [e]
  exact Inp.exact_metricInput ..

theorem jet_C : (b.jet H).C (b.inv H) = b.C H := Form.C_zero _ _ _

theorem jet_stress :
    (b.jet H).stress (b.inv H) = rev (b.M H) (b.inv H) (b.R H) :=
  Form.stress_zero _ _ _ _

variable {H} {w : Chord.Flag} {d : ℤ}

theorem jet_inv (h : Small H) : IsInv (b.jet H).g (b.inv H) := b.inv_ok h

theorem ric (h : Small H) :
    Raw.ric (b.inv H) (b.grad H) (b.hess H) = b.R H + pack (d4 b.D (b.C H)) := by
  rw [Form.ric_red, ← b.jet_C, ← (b.jet_exact H).dC_eq (b.jet_inv h)]
  rw [← Form.dC_zero (b.M H)]
  rfl

theorem R_of_num (h : Small H) (i) (he : Van w d ((b.jet H).num i)) :
    Van w d (b.R H i) := by
  rw [Inp.num_eq_reduced (b.jet_inv h)] at he
  have hj : (b.jet H).reduced (b.inv H) = (-2 : Poly) • b.R H :=
    Form.reduced_zero _ _ _ _ (b.inv_ok h)
  rw [hj, smul_smul, Pi.smul_apply, smul_eq_mul] at he
  have hu : IsUnit (det (b.jet H).g ^ 2 * (-2)) := by
    apply IsUnit.mul
    · exact (IsUnit.of_mul_eq_one _ (b.det_ok h)).pow _
    · apply IsUnit.of_mul_eq_one (-half)
      rw [neg_mul_neg (2 : Poly) half, two_mul, half_add_half]
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at he
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using he.right ↑(u⁻¹)

/-! ### Bianchi estimate -/

theorem d4_van {ι : Type} {c : ι → Poly}
    (hv : ∀ i, Van w d (c i)) (s i) : Van w d (d4 b.D c s i) :=
  (hv i).derivatives b.J s

theorem cAux_van (h : Small H) (hv : ∀ i, Van w d (b.R H i)) (i) :
    Van w d ((b.jet H).cAux b.D (b.inv H) 1 (b.C H) i) := by
  have hs : (b.jet H).Scaled b.D 1 1 := by
    refine ⟨one_mul _, ?_⟩
    intro s
    change b.D s 1 = 2*0*1
    rw [mul_zero, zero_mul, b.D.one]
  rw [← b.jet_C, (b.jet_exact H).bianchi (b.jet_inv h) hs,
    show (b.jet H).f = 0 from rfl, add_zero, Inp.divergence,
    Pi.smul_apply, smul_eq_mul]
  · apply Van.right
    have hi : ∀ i, Van w 0 (b.inv H i) := fun _ => .any
    have ht : ∀ i, Van w d ((b.jet H).stress (b.inv H) i) := by
      have hm : ∀ i, Van w 0 (b.M H i) := fun _ => .any
      rw [jet_stress]
      vpoly
    have ht' := b.d4_van ht
    have hg : ∀ i j, Van w 0 ((b.jet H).Gamma (b.inv H) i j) :=
      fun _ _ => .any
    vpoly
  · intro s
    change b.D s 0 = _ * 0
    rw [mul_zero, b.D.zero]

theorem cLow_van (h : Small H) (hv : ∀ i, Van w d (b.C H i)) (i) :
    Van w (d+1)
      ((b.jet H).cLow (b.inv H) (b.C H) (d4 b.D (b.C H)) i) := by
  rw [Inp.cLow, Pi.add_apply]
  have hg : ∀ i, Van w 0 ((b.jet H).g i) := fun _ => .any
  have hi : ∀ i, Van w 0 (b.inv H i) := fun _ => .any
  have ha : ∀ i, Van w 1 ((b.jet H).a i) := fun _ => .zero
  refine Van.add ?_ (Van.mono (d := d+2) ?_ (by omega))
  · have hc : ∀ i, Van w 1 ((b.jet H).C (b.inv H) i) := by
      rw [jet_C]
      exact fun k => (b.C_lin (fun j => (h j).raise.lead) k).left
    have hd := b.d4_van hv
    vpoly
  · have hp : ∀ i j, Van w 1 ((b.jet H).p i j) :=
      b.d4_van fun k => (h k).raise
    have hd : ∀ i j, Van w 2 ((b.jet H).da i j) := fun _ _ => .zero
    vpoly

/-- Gauge equation to leading order by contracted Bianchi. -/
theorem wave_C (h : Small H) (hr : ∀ i, Van w (d+1) (b.R H i))
    (hc : ∀ i, Van w d (b.C H i)) (i) :
    Van w (d+1) (wave b.up (dd4 b.D (b.C H)) i) := by
  have h₁ := b.cAux_van h hr i
  rw [Inp.cAux, Inp.cF, one_smul, Pi.add_apply] at h₁
  have h₂ := h₁.sub (b.cLow_van h hc i)
  rw [add_sub_cancel_right] at h₂
  have he : Lead w 1 d (wave (b.inv H) (dd4 b.D (b.C H)) i)
      (wave b.up (dd4 b.D (b.C H)) i) := by
    clear h₁ h₂ hr
    have hi := b.inv_flat (w := w) fun k => (h k).raise
    have hv : ∀ i j k, Van w d (dd4 b.D (b.C H) i j k) :=
      fun i j k => (b.d4_van hc j k).derivatives b.J i
    vpoly
  simpa only [sub_add_cancel] using he.symm.delta.add h₂

end Frame
end

/-!
## Variational identity for V K6

In the chord ring, vary a metric using marker derivation.
Lagrangian for the reduced stress equations modulo terms small in
the relevant filtration.
-/

open Chord ER ER.Raw

namespace Form
open scoped ER.Tensor

variable {R : Type} [CommRing R] [Algebra ℚ R]

section
variable (u h k l : Ten R)

theorem deWitt_add : deWitt u h (k+l) = deWitt u h k + deWitt u h l :=
  (deWitt_linear u h).map_add ..

theorem deWitt_smul (x : R) : deWitt u h (x • k) = x * deWitt u h k :=
  (deWitt_linear u h).map_smul ..

theorem deWitt_smul_left (x : R) : deWitt u (x • h) k = x * deWitt u h k := by
  rw [deWitt_comm, deWitt_smul, deWitt_comm]

end

/-- Gauge-fixing quadratic term at flat contractions. -/
def fixer (u : Ten R) (c : Four R) := half * bil u c c

/-- Metric variation flux contribution from gauge terms. -/
def gaugeFlux (u h : Ten R) (c : Four R) (i : Fin 4) : R :=
  ∑ j, (unpack (raiseBoth u h) i j -
    half * tr u h * unpack u i j) * c j

variable {u : Ten R}

theorem div_gaugeFlux (D : Diff (Fin 4) R)
    (hu : ∀ i j, D i (u j) = 0) (h c) :
    ∑ i, D i (gaugeFlux u h c i) =
      deWitt u h (pack (d4 D c)) + bil u (lorenz u (d4 D h)) c := by
  ein_diff [gaugeFlux, deWitt, pair, tr, bil, lorenz, d4, raiseBoth_pair, hu]

theorem d_fixer (δ : Derivation ℚ R R) (hu : ∀ i, δ (u i) = 0) (c) :
    δ (fixer u c) = bil u (δ ∘ c) c := by
  ein_tensor [fixer, bil, δ.leibniz, map_sum, hu, δ.map_algebraMap,
    smul_eq_mul, Function.comp_apply]

theorem d_lorenz (δ : Derivation ℚ R R) (u p) :
    δ ∘ lorenz u p =
      lorenz u (fun i => δ ∘ p i) + lorenz (δ ∘ u) p := by
  ein_tensor [lorenz, map_sum, δ.leibniz, map_sub, δ.map_algebraMap,
    smul_eq_mul, Function.comp_apply]

/-- Scalar Lagrangian as polynomial on 2-jets. -/
def lagrangian (g u h : Ten R) (p : Four (Ten R)) (q : Four (Four (Ten R))) :=
  let v := inverse u (g+h)
  (-rho u (g+h)) * tr v (ric v p q) + fixer u (lorenz v p)

/-- Divergence term, polynomial. -/
def flux (g u h : Ten R) (p : Four (Ten R)) (k : Ten R) (r : Four (Ten R)) :=
  let v := inverse u (g+h)
  rho u (g+h) • ehFlux v p k r + gaugeFlux u k (lorenz v p)

end Form

section

variable {X R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
variable (P : PolyRel X R S)

polyweights Form.fixer [0, 0] : 0
polyweights Form.gaugeFlux [0, 0, 0] : 0
polyweights Form.lagrangian [0, 0, 0, 0, 0] : 0 := by
  simp only [Form.lagrangian]
  polyrel
polyweights Form.flux [0, 0, 0, 0, 0, 0] : 0 := by
  simp only [Form.flux]
  polyrel

end

namespace Frame

variable (b : Frame) (w : Chord.Flag) (H K : Ten Poly)

def action := Form.lagrangian b.flat b.up H (b.grad H) (b.hess H)
def flux := Form.flux b.flat b.up H (b.grad H) K (b.grad K)

theorem det_up : det b.up = real (det (invTen b.g)) := by
  symm
  polygraph real

@[simp] theorem marker_real (x) : marker w (real x) = 0 := by
  ext t : 1
  rw [cf_zero]
  change (mark w (real x)).cf t = 0
  simp only [cf_mark, real, RingHom.comp_apply, cf_C]
  by_cases e : t = 0 <;> simp [e]

@[simp] theorem marker_up (i) : marker w (b.up i) = 0 := marker_real ..

theorem marker_M : marker w ∘ b.M H = marker w ∘ H := by
  funext i
  change marker w (real (b.g i)+_) = marker w (H i)
  rw [map_add, marker_real, zero_add]

theorem marker_grad :
    (fun i => marker w ∘ b.grad H i) = b.grad (marker w ∘ H) := by
  funext i j
  exact mark_derivatives b.J w i (H j)

theorem marker_eq_mark (p : Poly) : marker w p = mark w p := rfl

theorem action_def : b.action H =
    -b.rho H * tr (b.inv H) (Raw.ric (b.inv H) (b.grad H) (b.hess H)) +
      Form.fixer b.up (b.C H) := rfl

/-- Off-shell exact variation. -/
theorem var (h : Small H) (hk : marker w ∘ H = K) :
    mark w (b.action H) =
      b.rho H * deWitt (b.inv H) K (b.R H + pack (d4 b.D (b.C H))) +
      (∑ i, b.D i (b.rho H * ehFlux (b.inv H) (b.grad H) K (b.grad K) i)) +
      bil b.up (marker w ∘ b.C H) (b.C H) := by
  have he := eh_variation b.D (b.inv_ok h) (marker w) (mark_derivatives b.J w) (b.rho H)
    (fun i => diff_dens b.D i (b.inv_ok h) (b.rho_sq h) (by rw [b.det_up, D_real])
      (b.rho_unit h))
    (deriv_dens _ (b.inv_ok h) (b.rho_sq h) (by rw [b.det_up, marker_real]) (b.rho_unit h))
  dsimp only at he
  rw [d4_M, dd4_M, pair_rev (b.inv_ok h), marker_M, hk] at he
  rw [← marker_eq_mark, action_def]
  rw [map_add, Form.d_fixer _ (b.marker_up w), he, b.ric h]

def markVan (w : Chord.Flag) (d : ℤ) : PolyRel Unit Poly Poly where
  rel _ f _ := Van w d (marker w (f ()))
  zero _ := by rw [map_zero]; exact .zero
  rat _ := by rw [Derivation.map_algebraMap]; exact .zero
  add h k := by rw [map_add]; exact h.add k
  mul h k := by rw [Derivation.leibniz]; exact (k.right _).add (h.right _)

variable {w H K} {d : ℤ}

theorem inv_mark (hk : ∀ i, Van w d (marker w (H i))) (i) :
    Van w d (marker w (b.inv H i)) := by
  have hm : ∀ i, (markVan w d).rel 0 (fun _ => b.M H i) (b.M H i) := by
    intro i
    change Van w d ((marker w ∘ b.M H) i)
    rw [marker_M]
    exact hk i
  have hu : ∀ i, (markVan w d).rel 0 (fun _ => b.up i) (b.up i) := by
    intro i
    change Van w d (marker w (b.up i))
    rw [marker_up]
    exact .zero
  exact Form.inverse.polyrel (markVan w d) (fun _ => b.up) _ hu
    (fun _ => b.M H) _ hm i

theorem C_mark (h : Small H) (ht : marker w ∘ H = K) (hk : ∀ i, Van w d (K i)) (i) :
    Lead w 1 d ((marker w ∘ b.C H) i) (b.C₁ K i) := by
  have hi := b.inv_flat (w := w) fun j => (h j).raise
  have hg : ∀ s j, Van w 1 (b.grad H s j) :=
    b.d4_van fun j => (h j).raise
  have hf : ∀ s j, Van w d (b.grad K s j) := b.d4_van hk
  have ht' : ∀ i, Van w d ((marker w ∘ b.inv H) i) :=
    b.inv_mark (show ∀ i, Van w d ((marker w ∘ H) i) from ht.symm ▸ hk)
  have h₁ : Lead w 1 d (lorenz (b.inv H) (b.grad K) i)
      (lorenz b.up (b.grad K) i) := by vpoly
  have h₂ : Van w (d+1) (lorenz (marker w ∘ b.inv H) (b.grad H) i) := by vpoly
  rw [C, Form.d_lorenz, marker_grad, ht, Pi.add_apply]
  apply Lead.of_right h₁.right (by decide)
  rw [add_sub_right_comm]
  exact h₁.delta.add h₂

/-- Reduced Euler identity. The variation `K` and the residuals
(reduced Ricci and gauge) have complementary orders: their sum
is the maximal weight eight. Thus we can evaluate contractions
and density factors at the background, replace the variation of
the gauge by the *linear* gauge on K, and replace reduced Ricci by
any leading part S. Integration by parts (adding `gaugeFlux` to
the divergence current) moves a derivative off K, thus canceling
the derivative-of-gauge term in Ricci. -/
theorem euler (h : Small H)
    (ht : marker w ∘ H = K) (hk : ∀ i, Van w (8-d) (K i))
    (hc : ∀ i, Van w d (b.C H i))
    {S : Ten Poly} (hr : ∀ i, Lead w 1 d (b.R H i) (S i)) :
    mark w (b.action H) =
      b.pair K S + ∑ i, b.D i (b.flux H K i) := by
  have hi := b.inv_flat (w := w) fun j => (h j).raise
  have hg := b.d4_van hc
  have hd := b.rho_flat (w := w) h
  have hm := b.C_mark h ht hk
  let c := pack (d4 b.D (b.C H))
  have hr' : Lead w 1 8
      (b.rho H * deWitt (b.inv H) K (b.R H + c))
      (1 * deWitt b.up K (S+c)) := by
    unfold c
    vpoly
  have hu := b.up_lead w 1
  have hm' : Lead w 1 8 (bil b.up (marker w ∘ b.C H) (b.C H))
      (bil b.up (b.C₁ K) (b.C H)) := by vpoly
  have hf (i) : b.flux H K i =
      b.rho H * ehFlux (b.inv H) (b.grad H) K (b.grad K) i +
      Form.gaugeFlux b.up K (b.C H) i := rfl
  rw [b.var w H K h ht, hr'.eq (by decide), one_mul, Form.deWitt_add, hm'.eq (by decide)]
  simp only [hf, b.D.add, Finset.sum_add_distrib,
    Form.div_gaugeFlux _ b.D_up]
  rw [pair, C₁, add_right_comm (deWitt _ _ S)]
  abel

end Frame

/-!
### Applying the variation twice

Writing V for column one with probe and Y for column two,
compare two insertions into the action:

* V+Y, marking the probe;
* V+ηY, marking η (the insertion marker).

Throughout we extract degree (2,2) with y-variation and probe:
respectively without η (`target`) or with η (`both`).
So the marking is invisible, and subtracting exactly leaves
the corresponding action coefficient on V, assuming insert-clean
inputs: terms linear in Y cancel and terms quadratic or higher in
Y cannot contribute (one degree must come from a probe). Formalized
using the auxiliary relation `Fork`. But we can also use the two
Euler identities: residual Ricci has order three in the first
case and two in the second; variation has order five and six
respectively (weights for the corresponding marker).
-/

namespace Key

def target : Key := ⟨2, 2, 1, 1, 0⟩
def both : Key := ⟨2, 2, 1, 1, 1⟩
def ins : Key := ⟨0, 0, 0, 0, 1⟩

theorem mix_target : Mix ins target both := ⟨rfl, rfl, rfl, rfl, rfl⟩

end Key

namespace Chord

variable {R : Type} [CommRing R] {f g : Chord R} {d : ℤ}

def η : Chord R := mono Key.ins 1

@[simp] theorem cf_both (f : Chord R) :
    (η * f).cf Key.both = f.cf Key.target := by
  rw [η, cf_mono_mul Key.mix_target, one_mul]

theorem van_η : Van .insert 4 (η : Chord R) :=
  Supp.monomial _ (by decide)

theorem Van.mark (hf : Van .plain d f) (w : Flag) :
    Van w (d+4) (mark w f) := by
  intro t ne
  rw [cf_mark] at ne
  split at ne
  · rename_i he
    have h := hf t ne
    simp only [Flag.deg_plain] at h
    rw [Flag.deg, he]
    omega
  · exact (ne rfl).elim

def Clear (w : Flag) (f : Chord R) : Prop := mark w f = 0

variable {w : Flag}

theorem Clear.cf (hf : Clear w f) {t} (h : w.get t = 1) : f.cf t = 0 := by
  have := congrArg (fun p : Chord R => p.cf t) hf
  simpa only [cf_mark, ite_eq_left h, cf_zero] using this

theorem Clear.of_cf (h : ∀ t, w.get t = 1 → f.cf t = 0) : Clear w f := by
  refine ext fun t => ?_
  rw [cf_mark, cf_zero]
  split
  · exact h t ‹_›
  · rfl

theorem mark_insert_η (hg : Clear .insert g) : mark .insert (η*g) = η*g := by
  have h : mark .insert (η : Chord R) = η := by
    ext
    rw [cf_mark, η, cf_mono]
    split
    · rfl
    split
    · subst_vars; contradiction
    · rfl
  rw [mark_mul, h, hg, mul_zero, add_zero]

theorem Clear.zero : Clear w (0 : Chord R) := .of_cf fun _ _ => cf_zero _

theorem Clear.add (hf : Clear w f) (hg : Clear w g) : Clear w (f+g) := by
  rw [Clear, mark_add, hf, hg, add_zero]

theorem Clear.mul (hf : Clear w f) (hg : Clear w g) : Clear w (f*g) := by
  rw [Clear, mark_mul, hf, hg, zero_mul, mul_zero, add_zero]

theorem Clear.C (x : R) : Clear w (C x) :=
  .of_cf fun t ht => by
    have he : t ≠ 0 := by rintro rfl; simp at ht
    rw [cf_C, ite_eq_right he]

/-- Degree with probe subtracted. -/
def Slack (d : ℤ) (f : Chord R) : Prop :=
  Supp (fun t => d ≤ (t.n : ℤ) - t.e.val) f

theorem Slack.zero : Slack d (0 : Chord R) := Supp.zero
theorem Slack.add (hf : Slack d f) (hg : Slack d g) : Slack d (f+g) := Supp.add hf hg
theorem Slack.sub (hf : Slack d f) (hg : Slack d g) : Slack d (f-g) := Supp.sub hf hg

theorem Slack.mul {e} (hf : Slack d f) (hg : Slack e g) : Slack (d+e) (f*g) := by
  refine Supp.mul hf hg ?_
  intro a b t h
  simp only [← h.n, ← h.e]
  omega

theorem Slack.mono {e} (hf : Slack d f) (h : e ≤ d) : Slack e f :=
  Supp.mono hf fun _ hi => h.trans hi

theorem slack_η : Slack 0 (η : Chord R) := Supp.monomial _ (by decide)

/-- Algebra comparing evaluations at V, V+Y, and V+ηY. Residual is
at least quadratic in Y and thus cannot contribute to either probe coefficient. -/
structure Fork (v a s : Chord R) : Prop where
  clear : Clear .insert v
  base : Slack 0 v
  stepA : Slack 2 (a-v)
  stepS : Slack 2 (s-v)
  residual : Slack 4 ((s-v)-η*(a-v))

variable {v a s x b t : Chord R}

theorem Fork.mkStep (hc : Clear .insert v) (hv : Slack 0 v) (hx : Slack 2 x) :
    Fork v (v+x) (v+η*x) :=
  ⟨hc, hv, by rw [add_sub_cancel_left]; exact hx,
    by rw [add_sub_cancel_left]; exact slack_η.mul hx, by
      rw [add_sub_cancel_left, add_sub_cancel_left, sub_self]; exact Slack.zero⟩

theorem Fork.C (r : R) : Fork (C r) (C r) (C r) := by
  simpa only [mul_zero, add_zero] using
    mkStep (.C r) (Supp.monomial _ (by decide)) Slack.zero

theorem Fork.add (h : Fork v a s) (k : Fork x b t) :
    Fork (v+x) (a+b) (s+t) :=
  ⟨h.clear.add k.clear, h.base.add k.base,
    add_sub_add_comm a b v x ▸ h.stepA.add k.stepA,
    add_sub_add_comm s t v x ▸ h.stepS.add k.stepS, by
      rw [add_sub_add_comm, add_sub_add_comm a, mul_add, add_sub_add_comm]
      exact h.residual.add k.residual⟩

theorem Fork.mul (h : Fork v a s) (k : Fork x b t) :
    Fork (v*x) (a*b) (s*t) := by
  have aux (y z : Chord R) :
      y*z-v*x = v*(z-x)+(y-v)*x+(y-v)*(z-x) := by ring
  have step {y z : Chord R} (hy : Slack 2 (y-v)) (hz : Slack 2 (z-x)) :
      Slack 2 (y*z-v*x) := by
    rw [aux]
    exact ((h.base.mul hz).add (hy.mul k.base)).add ((hy.mul hz).mono (by decide))
  refine ⟨h.clear.mul k.clear, h.base.mul k.base, step h.stepA k.stepA,
    step h.stepS k.stepS, ?_⟩
  rw [aux, aux, mul_add, add_sub_add_comm]
  apply Slack.add _ ((h.stepS.mul k.stepS).sub (slack_η.mul (h.stepA.mul k.stepA)))
  rw [mul_add, add_sub_add_comm, mul_left_comm η v, ← mul_assoc η, ← sub_mul, ← mul_sub]
  exact (h.base.mul k.residual).add (h.residual.mul k.base)

def forkRel : PolyRel Bool Poly Poly where
  rel _ a := Fork (a false) (a true)
  zero _ := by simpa using Fork.C (0 : Smooth)
  rat q := Fork.C (algebraMap ℚ Smooth q)
  add := Fork.add
  mul := Fork.mul

theorem Fork.read (h : Fork v a s) :
    a.cf Key.target = v.cf Key.target + s.cf Key.both := by
  have he : ((s-v)-η*(a-v)).cf Key.both = 0 := by
    by_contra ne
    have := h.residual _ ne
    revert this
    decide
  rw [cf_sub, cf_both, cf_sub, cf_sub, h.clear.cf (t := Key.both) rfl, sub_zero] at he
  rw [sub_eq_zero.mp he]
  abel

theorem Van.slack₀ (h : Van .plain 1 f) : Slack 0 f := by
  intro t ne
  have := h t ne
  simp only [Flag.deg_plain] at this
  omega

theorem Van.slack (h : Van .plain d f) (hc : Clear .probe f) : Slack d f := by
  intro t ne
  have := h t ne
  have he : t.e ≠ 1 := fun e => ne (hc.cf e)
  simp only [Flag.deg_plain] at this
  omega

end Chord

namespace Frame

variable (b : Frame)

theorem D_η (i) : b.D i η = 0 := by
  ext t : 1
  rw [cf_D, η, cf_mono, cf_zero]
  split
  · subst t
    rw [← map_one Smooth.K, Smooth.lab_K _ (by rfl)]
  · exact map_zero _

theorem D_supp {p} {f} (h : Supp p f) (i) : Supp p (b.D i f) := by
  intro t ne
  exact h t (fun e => ne (by rw [cf_D, e, map_zero]))

theorem D_clear {w f} (h : Clear w f) (i) : Clear w (b.D i f) :=
  .of_cf fun t ht => by rw [cf_D, h.cf ht, map_zero]

theorem D_fork {v a s} (h : Fork v a s) (i) : Fork (b.D i v) (b.D i a) (b.D i s) := by
  refine ⟨b.D_clear h.clear _, b.D_supp h.base _, ?_, ?_, ?_⟩
  · rw [← b.D.sub]; exact b.D_supp h.stepA _
  · rw [← b.D.sub]; exact b.D_supp h.stepS _
  · have he := b.D_supp h.residual i
    rw [b.D.sub, b.D.mul, D_η, zero_mul, zero_add, b.D.sub, b.D.sub] at he
    exact he

theorem fork_action {V A S : Ten Poly} (h : ∀ i, Fork (V i) (A i) (S i)) :
    Fork (b.action V) (b.action A) (b.action S) := by
  let z : Bool → Ten Poly := fun t => if t then A else V
  exact Form.lagrangian.polyrel forkRel
    (fun _ => b.flat) b.flat (fun i => Fork.C _)
    (fun _ => b.up) b.up (fun i => Fork.C _)
    z S h
    (fun t => b.grad (z t)) (b.grad S) (fun _ i => b.D_fork (h i) _)
    (fun t => b.hess (z t)) (b.hess S) (fun _ _ i => b.D_fork (b.D_fork (h i) _) _)

/-- Algebraic hypotheses for the action identity. H is full perturbation
through degree 3, V the degree-one wave with probe, Y and W the second
and third columns. Exact purity isn't needed here. -/
structure Interaction (H V Y W : Ten Poly) : Prop where
  small : Small H
  reduced (i) : Van .plain 4 (b.R H i)
  gauged (i) : Van .plain 3 (b.C H i)
  incident : Small V
  wave : b.P V = 0
  lorenz : b.C₁ V = 0
  clear (i) : Clear .insert (V i)
  second (i) : Van .plain 2 (Y i)
  no_probe (i) : Clear .probe (Y i)
  no_insert (i) : Clear .insert (Y i)
  third (i) : Van .plain 3 (W i)
  expansion (i) : Van .probe 4 (((V+Y)+W) i - H i)

namespace Interaction

variable {b : Frame} {H V Y W : Ten Poly} (I : b.Interaction H V Y W)

include I

theorem euler_insert :
    mark .insert (b.action (V + (η : Poly) • Y)) =
      η * b.pair Y (b.Q V) + ∑ i, b.D i (b.flux (V+(η : Poly) • Y) ((η : Poly) • Y) i) := by
  let K := (η : Poly) • Y
  have ht : marker .insert ∘ (V+K) = K := by
    funext i
    change mark _ (V i + η * Y i) = _
    rw [mark_add, I.clear, mark_insert_η (I.no_insert i), zero_add]
    rfl
  have hk (i) : Van .insert 6 (K i) := van_η.mul (I.second i).raise
  have h : Small (V+K) :=
    fun i => (I.incident i).add (((I.second i).right η).mono (by decide))
  have hl (i) : Lead .insert 1 1 ((V+K) i) (V i) := by
    refine .of_right (I.incident i).raise (by decide) ?_
    rw [Pi.add_apply, add_sub_cancel_left]
    exact (hk i).mono (by decide)
  have hc (i) : Van .insert 2 (b.C (V+K) i) := by
    have hh := (b.C_lin hl i).delta
    rw [I.lorenz, Pi.zero_apply, sub_zero] at hh
    exact hh
  have hr (i) : Lead .insert 1 2 (b.R (V+K) i) (b.Q V i) := by
    have hn := b.N_quad hl i
    rw [b.R_eq h, P_add, I.wave, zero_add, Pi.add_apply]
    refine .of_right hn.right (by decide) ?_
    rw [add_sub_assoc]
    exact ((b.P_van hk i).mono (by decide)).add hn.delta
  have he := b.euler h ht hk hc hr
  unfold K pair at he
  rw [Form.deWitt_smul_left] at he
  exact he

theorem euler_probe :
    mark .probe (b.action (V+Y)) =
      -b.pair (mark .probe ∘ V) (b.P W) +
        ∑ i, b.D i (b.flux (V+Y) (mark .probe ∘ V) i) := by
  let A := V+Y
  have ht : marker .probe ∘ A = mark .probe ∘ V := by
    funext i
    change mark _ (V i+Y i) = mark .probe (V i)
    rw [mark_add, I.no_probe, add_zero]
  have h : Small A :=
    fun i => (I.incident i).add ((I.second i).mono (by decide))
  have hw (i) : Van .probe 3 (W i) := (I.third i).raise
  have hl (i) : Lead .probe 2 1 (A i) (H i) := by
    -- A := V+Y matches H through order two in the probe weighting.
    refine .of_right (I.small i).raise (by decide) ?_
    have hs : Van .probe 4 ((A i+W i)-H i) := I.expansion i
    rw [add_sub_right_comm] at hs
    simpa only [add_sub_cancel_right] using! ((hs.mono (by decide : (3 : ℤ) ≤ 4)).sub (hw i))
  have hc (i) : Van .probe 3 (b.C A i) := by
    have h₁ := (b.C_lead hl (by decide) i).delta
    simpa only [sub_add_cancel] using! h₁.add (I.gauged i).raise
  have hp := b.P_lead (K := H) (H := A+W) fun j => Lead.of_delta (I.expansion j)
  have hr (i) : Lead .probe 1 3 (b.R A i) ((-b.P W) i) := by
    rw [Pi.neg_apply]
    refine .of_right (b.P_van hw i).neg (by decide) ?_
    rw [b.R_eq h, Pi.add_apply, sub_neg_eq_add, add_right_comm]
    -- P(A+W) + N(A) matches R(H) through order three.
    have h₁ : Van .probe 4 _ := (hp i).delta.add (b.N_lead hl i).delta
    rw [sub_add_sub_comm, ← Pi.add_apply (b.P H), ← b.R_eq I.small, b.P_add, Pi.add_apply] at h₁
    simpa only [sub_add_cancel] using! h₁.add (I.reduced i).raise
  have he := b.euler h ht (fun i => (I.incident i).mark .probe) hc hr
  rw [pair, ← neg_one_smul Poly (b.P W), Form.deWitt_smul, neg_one_mul] at he
  exact he

/-- Quartic action identity. Upon integration the last two terms, divergences
of polynomial expressions, have zero limit after extracting the target keys. -/
theorem identity :
    (b.pair (mark .probe ∘ V) (b.P W)).cf Key.target =
      -(b.action V).cf Key.target -
      (b.pair Y (b.Q V)).cf Key.target +
      (∑ i, b.D i (b.flux (V+Y) (mark .probe ∘ V) i)).cf Key.target -
      (∑ i, b.D i
        (b.flux (V+(η : Poly) • Y) ((η : Poly) • Y) i)).cf Key.both := by
  have hf : ∀ i, Fork (V i) ((V+Y) i) ((V+(η : Poly) • Y) i) :=
    fun i => Fork.mkStep (I.clear i) (I.incident i).slack₀
      ((I.second i).slack (I.no_probe i))
  have hp := congrArg (fun f : Poly => f.cf Key.target) I.euler_probe
  have hs := congrArg (fun f : Poly => f.cf Key.both) I.euler_insert
  simp only [cf_mark, cf_add, cf_neg, cf_both] at hp hs
  rw [ite_eq_left (by rfl)] at hs
  rw [ite_eq_left (by rfl), (b.fork_action hf).read, hs] at hp
  linear_combination hp

end Interaction
end Frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic
