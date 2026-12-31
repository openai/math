module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorGMetreOrient

/-!
# Finite-shift separation for probes

Here we work with an additive group of angle shifts and a finite set
of characters. We want to prove a vector-valued function `v` is a
linear combination of those characters. We don't assume an a priori
polynomial or Fourier expansion. Instead:

* Arrange to distinguish the characters at one probe point using
  distinct seventh roots of unity.
* Use a discrete Fourier coefficient at that point and its multiples
  to define the putative amplitudes.
* Show that, after applying linear functionals, there is an expansion
  (with some amplitudes). If there are sufficiently many such functionals
  to separate, conclude that `v` really has the expansion, with exactly
  those amplitudes after applying the functionals.

We include bookkeeping for products of characters and their amplitudes.
Typically the expansion after applying a linear functional is read off
from, say, bilinear interactions of fields which themselves have already
been expanded. We're interested in up to three waves, each of whose
linear responses can split into two legs. For instance, in the full
triadic interaction, besides six configurations using both legs,
there are two configurations where all three leaves go to a single
leg. But both such configurations are resonant, so give a single
amplitude.

The file has three parts:

* The algebra of characters, culminating in the `splitter` principle
  and bookkeeping of interactions in `Part.gram` (quadratic)
  and `Part.third` (cubic).
* Complexified chain rules up to `var3_comp`.
* The framework that ties them together. See `Flow`, `Lamp`, and
  `Flow.Rule` for transferring nonlinear equations, `Flow.light`
  for applicability to smooth finite-dimensional equations, and
  `Flow.Ready.one`, `Flow.Ready.two`, `Flow.Ready.gram`,
  `Flow.Ready.three` to use the kernel criterion at each order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open ZoomCalc
open scoped FastInstances FastAdd

variable [Zoom]

variable {Q : Type} [AddCommGroup Q]
variable {X Y : Type} [AddCommGroup X] [Module KC X] [AddCommGroup Y] [Module KC Y]
variable {I : Type} [Fintype I]

def amp (h : Q) (n : ℤ) (v : Q → X) : X :=
  ∑ k ∈ Finset.range 7, (KC.wave (-(k • ((n : K) / 7))) / 7) • v (k • h)

theorem wave_ne {n : ℤ} (hl : -7 < n) (hu : n < 7) (hn : n ≠ 0) :
    KC.wave ((n:K) / 7) ≠ 1 := by
  rw [Ne, KC.wave_eq_one_iff]
  intro h
  have zl : (-1:K) < n / 7 := (lt_div_iff₀ (by norm_num)).mpr (by
    rw [neg_one_mul]; exact_mod_cast hl)
  have zu : (n:K) / 7 < 1 := (div_lt_iff₀ (by norm_num)).mpr (by
    rw [one_mul]; exact_mod_cast hu)
  have lo := (IntK.one.neg.add_one_le h zl)
  have up := (h.add_one_le IntK.one zu)
  rw [neg_add_cancel] at lo
  have e : (n:K) / 7 = 0 := le_antisymm (by simpa using (le_sub_iff_add_le.mpr up)) lo
  have : (n:K) = 0 := (div_eq_zero_iff.mp e).resolve_right (by norm_num)
  exact hn (by exact_mod_cast this)

private theorem wave_nsmul (x : K) (k : ℕ) : KC.wave (k • x) = KC.wave x ^ k := by
  induction k with
  | zero => simp
  | succ k h => rw [succ_nsmul, KC.wave_add, h, pow_succ]

private theorem orthog {n m : ℤ} (hn : -3 ≤ n ∧ n ≤ 3) (hm : -3 ≤ m ∧ m ≤ 3) :
    ∑ k ∈ Finset.range 7,
        KC.wave (-(k • ((n : K) / 7))) / 7 * KC.wave (k • ((m : K) / 7)) =
      if m = n then 1 else 0 := by
  simp_rw [div_mul_eq_mul_div, ← KC.wave_add, ← smul_neg, ← smul_add,
    ← neg_div, ← add_div, ← Int.cast_neg, ← Int.cast_add, wave_nsmul]
  rw [← Finset.sum_div]
  by_cases e : m = n
  · subst m
    simp only [neg_add_cancel, Int.cast_zero, zero_div, KC.wave_zero, one_pow, Finset.sum_const,
      Finset.card_range]
    norm_num
  · have t := wave_ne (n := -n + m) (by omega) (by omega) (by omega)
    have p : KC.wave (↑(-n + m) / 7) ^ 7 = 1 := by
      rw [← wave_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num)]
      exact IntK.wave_eq_one (.intCast _)
    rw [geom_sum_eq t, p, sub_self, zero_div, zero_div, ite_eq_right e]

/-- An expansion by characters. -/
def Plays (l : I → (Q →+ K)) (v : Q → X) (a : I → X) : Prop :=
  ∀ q, v q = ∑ i, KC.wave (l i q) • a i

/-- Assignment of frequency numbers to characters, witnessed at one point. -/
structure Tuned (h : Q) (l : I → (Q →+ K)) (n : I → ℤ) : Prop where
  freq i : l i h = (n i : K) / 7
  bounds i : -3 ≤ n i ∧ n i ≤ 3
  inj : Function.Injective n

variable {h : Q} {l : I → (Q →+ K)} {v : Q → X} {a : I → X} {n : I → ℤ}

theorem Plays.get_amp (hv : Plays l v a) (hl : Tuned h l n) (i : I) :
    amp h (n i) v = a i := by
  simp_rw [Probe.amp, hv _, Finset.smul_sum, smul_smul, map_nsmul, hl.freq]
  rw [Finset.sum_comm]
  classical
  simp_rw [← Finset.sum_smul, orthog (hl.bounds _) (hl.bounds _), hl.inj.eq_iff]
  simp

theorem Plays.collapse (hv : Plays l v a) :
    v 0 = ∑ i, a i := by simpa using hv 0

theorem Plays.slide (hv : Plays l v a) (q : Q) :
    Plays l (fun r => v (r + q)) (fun i => KC.wave (l i q) • a i) := by
  intro r
  simp_rw [hv _, map_add, KC.wave_add, mul_smul]

variable {M : Submodule KC X}

theorem amp_mem (hv : ∀ q, v q ∈ M) (h) (n) : amp h n v ∈ M :=
  M.sum_mem fun _ _ => M.smul_mem _ (hv _)

theorem Plays.test_amp {f : X → Y} {b}
    (hp : Plays l (fun q => f (v q)) b) (hl : Tuned h l n)
    (hf : LinOn M f) (hv : ∀ q, v q ∈ M) (i : I) :
    f (amp h (n i) v) = b i := by
  rw [← hp.get_amp hl i]
  simp only [Probe.amp, hf.sum (fun _ _ => M.smul_mem _ (hv _)), hf.smul _ (hv _)]

theorem Plays.same {v'} (hp : Plays l v a) (e : ∀ q, v' q = v q) :
    Plays l v' a := fun q => (e q).trans (hp q)

theorem Plays.eigen (hp : Plays l v a) (hl : Tuned h l n)
    (q : Q) {f : X → X} (hf : IsLinearMap KC f)
    (e : ∀ r, f (v r) = v (r + q)) (i : I) :
    f (a i) = KC.wave (l i q) • a i := by
  have lin : LinOn ⊤ f := ⟨fun _ _ => hf.map_add .., fun _ _ => hf.map_smul ..⟩
  have g := ((hp.slide q).same e).test_amp hl lin (by simp) i
  rwa [hp.get_amp hl i] at g

/-- Vectors undetected by any linear functional after which `v` has
an expansion. -/
def Invisible (M : Submodule KC X) (l : I → (Q →+ K)) (v : Q → X) (x : X) : Prop :=
  ∀ {Y : Type} [AddCommGroup Y] [Module KC Y] {f : X → Y} {b},
    LinOn M f → Plays l (fun q => f (v q)) b → f x = 0

/-- Finite-shift separation principle. -/
theorem splitter (hl : Tuned h l n) (hv : ∀ q, v q ∈ M)
    (sep : ∀ x ∈ M, Invisible M l v x → x = 0) :
    Plays l v (fun i => amp h (n i) v) := by
  intro q
  have m i (_ : i ∈ Finset.univ) : KC.wave (l i q) • amp h (n i) v ∈ M :=
    M.smul_mem _ (amp_mem hv ..)
  apply sub_eq_zero.mp (sep _ (M.sub_mem (hv q) (M.sum_mem m)) ?_)
  intro Y _ _ f b hf hp
  rw [hf.sub (hv q) (M.sum_mem m), hf.sum m]
  simp_rw [hf.smul _ (amp_mem hv ..), hp.test_amp hl hf hv]
  exact sub_eq_zero.mpr (hp q)

theorem Invisible.one {x} (h : Invisible M l v x)
    {f : X → Y} (hf : LinOn M f) (i : I) (y : Y)
    (e : ∀ q, f (v q) = KC.wave (l i q) • y) :
    f x = 0 := by
  classical
  apply h (b := Pi.single i y) hf
  intro q
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Pi.single_eq_same]
  · exact e q
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, smul_zero]

/-! ## Basic operations -/

theorem Plays.zero (hv : ∀ q, v q = 0) : Plays l v 0 :=
  fun q => by simp [hv]

theorem Plays.add {w b} (hv : Plays l v a) (hw : Plays l w b) :
    Plays l (fun q => v q + w q) (fun i => a i + b i) :=
  fun q => by simp only [hv q, hw q, smul_add, Finset.sum_add_distrib]

theorem Plays.sum {J : Type} [Fintype J] {f : J → Q → X} {b : J → I → X}
    (hf : ∀ j, Plays l (f j) (b j)) :
    Plays l (fun q => ∑ j, f j q) (fun i => ∑ j, b j i) := by
  intro q
  simp only [hf _ q, Finset.smul_sum]
  rw [Finset.sum_comm]

open Tint (bar)
open scoped ComplexConjugate

section

variable {A : Type} [AddCommGroup A] [Tint X A]

omit [Module KC X] [Zoom] in
theorem bar_sum [Tint.Plus X A] {J : Type} (s : Finset J) (f : J → X) :
    bar (∑ j ∈ s, f j) = ∑ j ∈ s, bar (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply Tint.ext <;> simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]
    apply Tint.ext <;> simp [add_comm]

variable [Module K A] [Tint.Turns X A]

theorem bar_cmul (t : KC) (x : X) : bar (t • x) = conj t • bar x := by
  apply Tint.ext <;> simp [Tint.re_cmul, Tint.im_cmul, add_comm]

variable [Tint.Plus X A]

theorem Plays.conjugate (hv : Plays l v a) :
    Plays (fun i => -l i) (fun q => bar (v q)) (fun i => bar (a i)) := by
  intro q
  simp only [hv q, bar_sum, bar_cmul, KC.conj_wave, AddMonoidHom.neg_apply]

theorem bar_amp (h : Q) (n : ℤ) (hv : ∀ q, bar (v q) = v q) :
    bar (amp h n v) = amp h (-n) v := by
  simp only [amp, bar_sum, bar_cmul, map_div₀, KC.conj_wave, map_ofNat, Int.cast_neg, neg_div,
    smul_neg, hv]

end

/-! ## Interactions -/

/-- Combine two characters. -/
def couple {A B C : Type} [Add C] (l : A → C) (r : B → C) : A × B → C :=
  fun p => l p.1 + r p.2

/-- A play in a particular subspace, for use in multilinear operations. -/
structure Part (M : Submodule KC X) (l : I → (Q →+ K)) (v : Q → X) (a : I → X) : Prop where
  plays : Plays l v a
  mem : ∀ i, a i ∈ M

theorem splitter_part (hl : Tuned h l n) (hv : ∀ q, v q ∈ M)
    (sep : ∀ x ∈ M, Invisible M l v x → x = 0) :
    Part M l v (fun i => amp h (n i) v) :=
  ⟨splitter hl hv sep, fun _ => amp_mem hv ..⟩

namespace Part

theorem value (hv : Part M l v a) (q : Q) : v q ∈ M := by
  rw [hv.plays q]
  exact M.sum_mem (fun _ _ => M.smul_mem _ (hv.mem _))

theorem lin (hv : Part M l v a) {f : X → Y} (hf : LinOn M f) :
    Plays l (fun q => f (v q)) (fun i => f (a i)) := by
  intro q
  simp only [hv.plays q, hf.sum (fun _ _ => M.smul_mem _ (hv.mem _)), hf.smul _ (hv.mem _)]

variable {J : Type} [Fintype J] {r : J → (Q →+ K)} {w : Q → X} {b : J → X}

private theorem bind (hv : Part M l v a) {f : Q → X → Y} {g : I → J → Y}
    (hf : ∀ q, LinOn M (f q))
    (hg : ∀ i, Plays r (fun q => f q (a i)) (g i)) :
    Plays (couple l r) (fun q => f q (v q)) (fun p => g p.1 p.2) := by
  intro q
  simp only [hv.lin (hf q) q, hg _ q, Finset.smul_sum, Fintype.sum_prod_type,
    couple, AddMonoidHom.add_apply, KC.wave_add, mul_smul]

theorem bil (hv : Part M l v a) (hw : Part M r w b)
    {f : X → X → Y} (hf : Sym2On M f) :
    Plays (couple l r) (fun q => f (v q) (w q)) (fun p => f (a p.1) (b p.2)) :=
  hv.bind (fun q => hf.left (hw.value q)) (fun i => hw.lin (hf.right (hv.mem i)))

theorem tril {J' : Type} [Fintype J'] {l' : J' → (Q →+ K)} {u c}
    (hv : Part M l v a) (hw : Part M r w b) (hu : Part M l' u c)
    {f : X → X → X → Y} (hf : Sym3On M f) :
    Plays (couple l (couple r l')) (fun q => f (v q) (w q) (u q))
      (fun p => f (a p.1) (b p.2.1) (c p.2.2)) :=
  hv.bind (fun q => hf.left (hw.value q) (hu.value q)) (fun i =>
    hw.bind (fun q => hf.middle (hv.mem i) (hu.value q))
      (fun j => hu.lin (hf.right (hv.mem i) (hw.mem j))))

end Part

/-! ## Conjugate pairs -/

/-- Frequencies of the genuinely mixed interactions; `none` for soft. -/
def beats {C : Type} [Zero C] [Sub C] (l : Bool → C) : Option Bool → C
  | none => 0
  | some s => l s - l (!s)

def contract₂ (B : Bool × Bool → X) : Option Bool → X
  | none => ∑ s, B (s,s)
  | some s => B (s,!s)

private theorem Plays.contract₂ {l : Bool → (Q →+ K)} {a}
    (hv : Plays (couple l (fun s => -l s)) v a) :
    Plays (beats l) v (contract₂ a) := by
  intro q
  rw [hv q, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Fintype.sum_bool, couple, Probe.contract₂, beats, add_neg_cancel,
    AddMonoidHom.zero_apply, KC.wave_zero, one_smul, Bool.not_true, Bool.not_false,
    sub_eq_add_neg]
  abel

theorem Part.gram {A : Type} [AddCommGroup A] [Module K A] [Tint X A]
    [Tint.Turns X A] [Tint.Plus X A] {l : Bool → (Q →+ K)} {a}
    (hv : Part M l v a) (hm : ∀ x ∈ M, bar x ∈ M)
    {B : X → X → Y} (hb : Sym2On M B) :
    Plays (beats l) (fun q => B (v q) (bar (v q)))
      (contract₂ (fun p => B (a p.1) (bar (a p.2)))) :=
  (hv.bil ⟨hv.plays.conjugate, fun _ => hm _ (hv.mem _)⟩ hb).contract₂

/-! ## Triads -/

abbrev Pairs {C : Type} [Add C] (l : Fin 3 → Bool → C) (i : Fin 3) :=
  couple (l (i+1)) (l (i+2))

/-- Besides zero, the cubic frequencies are indexed by one leaf
and its leg; the other two leaves have to be on the opposite leg.
Since we assume the triad is resonant, we can use a difference. -/
def thirds {C : Type} [Zero C] [Sub C] (l : Fin 3 → Bool → C) : Option (Fin 3 × Bool) → C
  | none => 0
  | some (i,s) => l i s - l i (!s)

def contract₃ (t : (Fin 3 → Bool) → X) : Option (Fin 3 × Bool) → X
  | none => ∑ s, t (fun _ => s)
  | some (i,s) => t (Triad.split i s)

def trioForce {Z : Type} [AddCommGroup Z]
    (B : X → X → Z) (T : X → X → X → Z) (u v : Fin 3 → X) : Z :=
  T (u 0) (u 1) (u 2) + ∑ i, B (u i) (v i)

/-- Resonance condition. -/
def Chord {C : Type} [AddCommGroup C] (l : Fin 3 → Bool → C) : Prop :=
  ∀ s, ∑ i, l i s = 0

private abbrev Cells := Bool ⊕ (Fin 3 × Bool)

private def bits : Cells → Fin 3 → Bool
  | .inl s => fun _ => s
  | .inr (i,s) => Triad.split i s

private def arrange (i : Fin 3) (z : Cells) :=
  (bits z i, bits z (i+1), bits z (i+2))

omit [Zoom] in
private theorem rearrange : ∀ i, Function.Bijective (arrange i) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

section
omit [Zoom]
variable {C : Type} [AddCommGroup C]

theorem sum_rotate (u : Fin 3 → C) (i : Fin 3) :
    ∑ j, u j = u i + (u (i+1) + u (i+2)) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) u, Fin.sum_univ_three, add_assoc]
  simp

theorem Chord.pair {l : Fin 3 → Bool → C} (hl : Chord l) (i) (s) :
    l (i+1) s + l (i+2) s = -l i s :=
  eq_neg_of_add_eq_zero_right (by rw [← sum_rotate (fun i => l i s) i]; exact hl s)

private def allCells (l : Fin 3 → Bool → C) (z : Cells) :=
  ∑ i, l i (bits z i)

private theorem all_inr {l : Fin 3 → Bool → C} (hl : Chord l) (p : Fin 3 × Bool) :
    allCells l (.inr p) = thirds l (some p) := by
  rcases p with ⟨i,s⟩
  rw [allCells, sum_rotate _ i]
  simp [bits, Triad.split, thirds, hl.pair, sub_eq_add_neg]

end

section
variable {r : Fin 3 → Bool → (Q →+ K)}

private theorem Plays.rearrange (i : Fin 3) {a}
    (hv : Plays (couple (r i) (Pairs r i)) v a) :
    Plays (allCells r) v (fun z => a (arrange i z)) := by
  intro q
  rw [hv q]
  symm
  apply Fintype.sum_bijective (arrange i) (Probe.rearrange i)
  intro x
  dsimp only
  rw [allCells, sum_rotate _ i]
  rfl

private theorem Plays.contract₃ (hr : Chord r) {t : (Fin 3 → Bool) → X}
    (hv : Plays (allCells r) v (fun z => t (bits z))) :
    Plays (thirds r) v (contract₃ t) := by
  intro q
  rw [hv q, Fintype.sum_sum_type, Fintype.sum_option, thirds]
  have e s : allCells r (.inl s) = 0 := hr s
  simp only [all_inr hr, e, AddMonoidHom.zero_apply, KC.wave_zero, one_smul]
  rfl

/-- Triadic interaction including bilinear lower terms, from
already-split leaves and pairs. -/
theorem Part.third {u v : Fin 3 → Q → X} {a : Fin 3 → Bool → X}
    {b : Fin 3 → Bool × Bool → X} (hr : Chord r)
    (hu : ∀ i, Part M (r i) (u i) (a i))
    (hv : ∀ i, Part M (Pairs r i) (v i) (b i))
    {B : X → X → Y} (hb : Sym2On M B)
    {T : X → X → X → Y} (ht : Sym3On M T) :
    Plays (thirds r) (fun q => trioForce B T (fun i => u i q) (fun i => v i q))
      (contract₃ fun s =>
        trioForce B T (fun i => a i (s i)) (fun i => b i (s (i+1),s (i+2)))) := by
  apply Plays.contract₃ hr
  have p := Plays.rearrange (r := r) 0 ((hu 0).tril (hu 1) (hu 2) ht)
  exact p.add (Plays.sum fun i => Plays.rearrange i ((hu i).bil (hv i) hb))

end

/-! ## Probe tuning -/

/-- Targets to distinguish interactions by the probe shift.
Think: seventh-root exponent for each leaf's plus leg. -/
def digit : Fin 3 → ℤ := ![1,2,-3]

def notes (i : Fin 3) (s : Bool) : ℤ :=
  if s then digit i else 0

private def Checks {A : Type} (n : A → ℤ) :=
  (∀ a, -3 ≤ n a ∧ n a ≤ 3) ∧ Function.Injective n

section
omit [Zoom]

theorem digit_range : ∀ i, -3 ≤ digit i ∧ digit i ≤ 3 ∧ digit i ≠ 0 := by decide

private theorem checks_notes : ∀ i, Checks (notes i) := by
  unfold Checks Function.Injective; decide

private theorem checks_beats : ∀ i, Checks (beats (notes i)) := by
  unfold Checks Function.Injective; decide

private theorem checks_pairs : ∀ i, Checks (Pairs notes i) := by
  unfold Checks Function.Injective; decide

private theorem checks_thirds : Checks (thirds notes) := by
  unfold Checks Function.Injective; decide

end

variable {i : Fin 3} {t : Bool → (Q →+ K)}

theorem tune (ht : ∀ s, t s h = (notes i s : K) / 7) : Tuned h t (notes i) :=
  ⟨ht, (checks_notes i).1, (checks_notes i).2⟩

theorem Tuned.beat (ht : Tuned h t (notes i)) :
    Tuned h (beats t) (beats (notes i)) := by
  refine ⟨?_, (checks_beats i).1, (checks_beats i).2⟩
  rintro (_|s) <;> simp [beats, ht.freq, sub_div]

variable {r : Fin 3 → Bool → (Q →+ K)} (hr : ∀ i, Tuned h (r i) (notes i))
include hr

theorem tune_pair (i : Fin 3) :
    Tuned h (Pairs r i) (Pairs notes i) := by
  refine ⟨?_, (checks_pairs i).1, (checks_pairs i).2⟩
  intro p
  simp [Pairs, couple, (hr _).freq, add_div]

theorem tune_third :
    Tuned h (thirds r) (thirds notes) := by
  refine ⟨?_, checks_thirds.1, checks_thirds.2⟩
  rintro (_|⟨i,s⟩) <;> simp [thirds, (hr _).freq, sub_div]

end

section

/-! # Oriented chain rules

To get the equations used for splitting, we need the chain rule
through third order on Cartesian spaces, then its complexification
(giving a term of the form `trioForce`).
-/

open ZoomCalc Filter
open scoped FastAdd

variable {X Y Z : Type}

section
variable [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
variable [Zoom] [ArcTheory] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Module K Z] [Prices Z] [Arcs Z] [Cart Z]

variable {x : X}

omit [AddCommGroup Z] [Module K Z] [Prices Z] [Cart Z] in
@[elab_without_expected_type]
theorem postHol {f : X → Y} {g : Y → Z} (hf : HolAt f x) (hg : HolAt g (f x)) :
    HolAt (fun t => g (f t)) x :=
  hg.comp hf

private theorem moving {d : X → Y} (hd : HolAt d x) (F : X → Y → Z)
    (hF : HolAt (Function.uncurry F) (x,d x)) (hl : IsLinearMap K (F x)) (u : X) :
    difZ (fun t => F t (d t)) x u =
      F x (difZ d x u) + difZ (fun t => F t (d x)) x u := by
  refine (hF.difZ_comp (f := fun t => (t,d t)) (.pair .id hd) u).trans ?_
  rw [HolAt.id.difZ_pair hd, difZ_id,
    show (u,difZ d x u) = (0,difZ d x u) + (u,0) from Prod.ext (zero_add _).symm (add_zero _).symm,
    hF.difZ_dir_add]
  congr 1
  · have e : difZ (F x) (d x) (difZ d x u) = F x (difZ d x u) :=
      (HasDifZ.id.linear (hl.mk' _)).difZ
    rw [← e]
    exact difZ_congr_line (.of_forall fun t => by simp)
  · exact difZ_congr_line (.of_forall fun t => by simp)

variable {f a b : X → Y} {g : Y → Z}

private theorem moving_dif (hf : HolAt f x) (hg : HolAt g (f x)) (ha : HolAt a x) (u : X) :
    difZ (fun t => difZ g (f t) (a t)) x u =
      difZ g (f x) (difZ a x u) + difZ2 g (f x) (difZ f x u) (a x) := by
  have h0 := HolAt.id (x := (x,a x))
  rw [moving ha (fun t => difZ g (f t))
    (postHol ((postHol (g := f) h0.fst hf).pair h0.snd) (hg.holAt_difZ _))
    (hg.triadic.d1.isLinearMap (by simp)), (hg.holAt_difZ_const _).difZ_comp hf]
  rfl

private theorem hol_dif2 (hf : HolAt f x) (hg : HolAt g (f x)) (ha : HolAt a x) (hb : HolAt b x) :
    HolAt (fun t => difZ2 g (f t) (a t) (b t)) x :=
  let h : HolAt (fun t => ![a t,b t]) x := holAt_pi_iff.mpr (by
    intro i; fin_cases i; exact ha; exact hb)
  postHol (hf.pair h) (hg.holAt_iterZ 2 _)

private theorem moving_dif2 (hf : HolAt f x) (hg : HolAt g (f x)) (ha : HolAt a x)
    (hb : HolAt b x) (u : X) :
    difZ (fun t => difZ2 g (f t) (a t) (b t)) x u =
      difZ2 g (f x) (a x) (difZ b x u) +
        (difZ2 g (f x) (difZ a x u) (b x) + difZ3 g (f x) (difZ f x u) (a x) (b x)) := by
  have h0 := HolAt.id (x := (x,b x))
  have h := hol_dif2 (postHol h0.fst hf) hg (postHol h0.fst ha) h0.snd
  have lin := (hg.triadic.d2.right (v := a x) Submodule.mem_top).isLinearMap (by simp)
  rw [moving hb (fun t => difZ2 g (f t) (a t)) h lin]
  exact congrArg (_ + ·) (moving_dif hf (hg.holAt_difZ_const (b x)) ha u)

private theorem dif2_comp (hf : HolAt f x) (hg : HolAt g (f x)) (v w : X) :
    difZ2 (fun t => g (f t)) x v w =
      difZ g (f x) (difZ2 f x v w) + difZ2 g (f x) (difZ f x v) (difZ f x w) := by
  refine Eq.trans ?_ (moving_dif hf hg (hf.holAt_difZ_const w) v)
  apply difZ_congr
  filter_upwards [hf.eventually, hf.contAtZ.tendsto.eventually hg.eventually] with _ h h'
  exact h'.difZ_comp h _

private theorem swap2 (hf : HolAt f x) (v w : X) : difZ2 f x v w = difZ2 f x w v :=
  hf.triadic.d2.swap Submodule.mem_top Submodule.mem_top

private theorem dif3_comp (hf : HolAt f x) (hg : HolAt g (f x)) (u v w : X) :
    difZ3 (fun t => g (f t)) x u v w =
      difZ g (f x) (difZ3 f x u v w) +
      (difZ3 g (f x) (difZ f x u) (difZ f x v) (difZ f x w) +
       (difZ2 g (f x) (difZ f x u) (difZ2 f x v w) +
        difZ2 g (f x) (difZ f x v) (difZ2 f x w u) +
        difZ2 g (f x) (difZ f x w) (difZ2 f x u v))) := by
  have hv := hf.holAt_difZ_const v
  have hw := hf.holAt_difZ_const w
  have hvw : HolAt (fun t => difZ2 f t v w) x := hw.holAt_difZ_const _
  have hvw' : HolAt (fun t => difZ g (f t) (difZ2 f t v w)) x :=
    postHol (hf.pair hvw) (hg.holAt_difZ _)
  refine Eq.trans ?_ ((hvw'.difZ_add (hol_dif2 hf hg hv hw) u).trans ?_)
  · apply difZ_congr
    filter_upwards [hf.eventually, hf.contAtZ.tendsto.eventually hg.eventually] with _ h h'
    exact dif2_comp h h' v w
  · rw [moving_dif hf hg hvw, moving_dif2 hf hg hv hw, swap2 hf w u,
      swap2 hg (difZ f x w) (difZ2 f x u v)]
    rw [add_comm (difZ3 g ..), add_assoc, add_assoc, add_assoc]
    rfl

end

variable {A B C : Type} [Tint A X] [Tint B Y] [Tint C Z]
  [Hue X A] [Hue Y B] [Hue Z C]

theorem tint_comp (f : X → Y) (g : Y → Z) (u : A) :
    tint (fun x => g (f x)) u = tint g (tint f u) := by
  simp [tint]

variable [AddCommGroup Z]

theorem tint2_pre (f : X → Y) (g : Y → Y → Z) (u v : A) :
    tint2 (fun x y => g (f x) (f y)) u v = tint2 g (tint f u) (tint f v) := by
  simp [tint2, tint]

theorem tint3_pre (f : X → Y) (g : Y → Y → Y → Z) (u v w : A) :
    tint3 (fun x y z => g (f x) (f y) (f z)) u v w =
      tint3 g (tint f u) (tint f v) (tint f w) := by
  simp [tint3, tint]

private theorem tint3_cycle (g : X → X → X → Z) (u v w : A) :
    tint3 (fun x y z => g y z x) u v w = tint3 g v w u := by
  unfold tint3
  congr 1
  · rw [sub_right_comm, sub_right_comm (g _ _ _)]
  · rw [add_assoc, add_comm (g _ _ _)]

section
variable [Add C] [Tint.Plus C Z]

private theorem tint2_add (g h : X → X → Z) (v w : A) :
    tint2 (fun x y => g x y + h x y) v w = tint2 g v w + tint2 h v w := by
  apply Tint.ext
  · simp only [tint2, Tint.re_add, Tint.re_pack, add_sub_add_comm]
  · simp only [tint2, Tint.im_add, Tint.im_pack]
    rw [add_add_add_comm]

private theorem tint3_add (g h : X → X → X → Z) (u v w : A) :
    tint3 (fun x y z => g x y z + h x y z) u v w = tint3 g u v w + tint3 h u v w := by
  apply Tint.ext
  · simp only [tint3, Tint.re_add, Tint.re_pack, add_sub_add_comm]
  · simp only [tint3, Tint.im_add, Tint.im_pack]
    conv_lhs =>
      rw [add_add_add_comm (g _ _ _), add_add_add_comm, add_sub_add_comm]

end

variable [Zoom] [AddCommGroup Y] [Module K Y] [Module K Z]

theorem tint2_post {M : Submodule K Y} {g : Y → Z} (hg : LinOn M g)
    (f : X → X → Y) (hf : ∀ x y, f x y ∈ M) (v w : A) :
    tint2 (fun x y => g (f x y)) v w = tint g (tint2 f v w) := by
  simp only [tint2, tint, Tint.re_pack, Tint.im_pack, hg.sub (hf ..) (hf ..),
    hg.add (hf ..) (hf ..)]

theorem tint3_post {M : Submodule K Y} {g : Y → Z} (hg : LinOn M g)
    (f : X → X → X → Y) (hf : ∀ x y z, f x y z ∈ M) (u v w : A) :
    tint3 (fun x y z => g (f x y z)) u v w = tint g (tint3 f u v w) := by
  simp only [tint3, tint, Tint.re_pack, Tint.im_pack,
    hg.sub (M.sub_mem (M.sub_mem (hf ..) (hf ..)) (hf ..)) (hf ..),
    hg.sub (M.sub_mem (hf ..) (hf ..)) (hf ..),
    hg.sub (hf ..) (hf ..),
    hg.sub (M.add_mem (M.add_mem (hf ..) (hf ..)) (hf ..)) (hf ..),
    hg.add (M.add_mem (hf ..) (hf ..)) (hf ..),
    hg.add (hf ..) (hf ..)]

private theorem tint3_bi {g : Y → Y → Z}
    (hg : Sym2On (⊤ : Submodule K Y) g)
    (a : X → Y) (b : X → X → Y) (u v w : A) :
    tint3 (fun x y z => g (a x) (b y z)) u v w = tint2 g (tint a u) (tint2 b v w) := by
  simp only [tint3, tint2, tint, Tint.re_pack, Tint.im_pack,
    (hg.right Submodule.mem_top).add Submodule.mem_top Submodule.mem_top,
    (hg.right Submodule.mem_top).sub Submodule.mem_top Submodule.mem_top]
  congr 1
  · rw [sub_add_eq_sub_sub, sub_right_comm _ (g (a _) _) (g _ _)]
    abel
  · abel

variable [ArcTheory] [AddCommGroup X] [Module K X]
  [Prices X] [Arcs X] [Cart X] [Prices Y] [Arcs Y] [Cart Y] [Prices Z] [Arcs Z] [Cart Z]
  {f : X → Y} {g : Y → Z} {x : X}

theorem var1_comp (hf : HolAt f x) (hg : HolAt g (f x)) (u : A) :
    var1 (fun x => g (f x)) x u = var1 g (f x) (var1 f x u) := by
  rw [var1, funext (hg.difZ_comp hf), tint_comp]
  rfl

variable [Add C] [Tint.Plus C Z]

theorem var2_comp (hf : HolAt f x) (hg : HolAt g (f x)) (v w : A) :
    var2 (fun x => g (f x)) x v w = var1 g (f x) (var2 f x v w) +
      var2 g (f x) (var1 f x v) (var1 f x w) := by
  change tint2 (difZ2 _ _) v w = _
  rw [funext₂ (dif2_comp hf hg), tint2_add, tint2_post hg.triadic.d1 _ (by simp),
    tint2_pre (difZ f x)]
  rfl

theorem var3_comp (hf : HolAt f x) (hg : HolAt g (f x)) (u v w : A) :
    var3 (fun x => g (f x)) x u v w =
      var1 g (f x) (var3 f x u v w) +
      (var3 g (f x) (var1 f x u) (var1 f x v) (var1 f x w) +
       (var2 g (f x) (var1 f x u) (var2 f x v w) +
        var2 g (f x) (var1 f x v) (var2 f x w u) +
        var2 g (f x) (var1 f x w) (var2 f x u v))) := by
  change tint3 (difZ3 _ _) u v w = _
  let q := fun u v w => difZ2 g (f x) (difZ f x u) (difZ2 f x v w)
  rw [funext₃ (dif3_comp hf hg)]
  simp only [tint3_add]
  rw [tint3_post hg.triadic.d1 _ (by simp), tint3_pre (difZ f x), tint3_cycle q,
    tint3_cycle (fun u v w => q v w u), tint3_cycle q]
  simp only [q, tint3_bi hg.triadic.d2 (difZ f x) (difZ2 f x)]
  rfl

end

open ZoomCalc
open scoped FastAdd

variable [Zoom]

/-! # Splitting through cubic order

We can treat all our nonlinear equations uniformly. Any one of
them, after differentiation, should provide a linear operator and
two symmetric interactions, satisfying a chain rule for the responses.
After splitting, each component should satisfy an equation using
these same operators. The criterion for the splitting argument to
work is that the kernel of *all* the linear operators has trivial
intersection with the invisible vectors.
-/

/-- Operators (typically testing one equation at one point). -/
structure Lamp (R Z : Type) where
  L : R → Z
  B : R → R → Z
  T : R → R → R → Z

/-- Responses to directions from `D`, under shifts `Q`. -/
structure Flow (D Q R : Type) [AddCommGroup R] [Module KC R] where
  space : Submodule KC R
  valid : D → Prop
  one : D → Q → R
  two : D → D → Q → R
  three : (Fin 3 → D) → Q → R
  bar : R → R

/-- Lower inputs like `Feed` but on full responses, not point
observations. -/
inductive Source (R : Type)
| none
| bil (u v : R)
| gram (u : Bool → R)
| tri (u v : Fin 3 → R)
| full (u v : Bool → Fin 3 → R)

variable {D Q R Z : Type}

def Source.force [AddCommGroup Z] (bar : R → R) (g : Lamp R Z) : Source R → Z
  | .none => 0
  | .bil u v => g.B u v
  | .gram u => ∑ s, g.B (u s) (bar (u s))
  | .tri u v => trioForce g.B g.T u v
  | .full u v => ∑ s, trioForce g.B g.T (u s) (v s)

def Source.feed (p : R → Reply KC) : Source R → Feed
  | .none => .none
  | .bil u v => .bil (p u) (p v)
  | .gram u => .gram (p ∘ u)
  | .tri u v => .tri (p ∘ u) (p ∘ v)
  | .full u v => .full (fun s => p ∘ u s) (fun s => p ∘ v s)

/-- Lamp testing a variation equation, `r` the input projection
and `o` the output. Thus `L` measures the defect at order one. -/
def testing {X Y A : Type}
    [Add X] [SMul K X] [Tint A X] [Hue X A]
    [AddCommGroup Y] [SMul K Y] [Prices Y] [Tint Z Y] [Hue Y Z] [AddCommGroup Z]
    (r : R → A) (o : R → Z) (f : X → Y) (x : X) : Lamp R Z where
  L v := o v - var1 f x (r v)
  B v w := var2 f x (r v) (r w)
  T u v w := var3 f x (r u) (r v) (r w)

namespace Flow
variable [AddCommGroup R] [Module KC R]
variable (f : Flow D Q R)

/-- Sector of operators giving equations on the responses. -/
structure Lit [AddCommGroup Z] [Module KC Z] (g : Lamp R Z) : Prop where
  lin : LinOn f.space g.L
  bi : Sym2On f.space g.B
  tri : Sym3On f.space g.T
  one {v} : f.valid v → ∀ q, g.L (f.one v q) = 0
  two {v w} : f.valid v → f.valid w → ∀ q,
    g.L (f.two v w q) = g.B (f.one v q) (f.one w q)
  three {u : Fin 3 → D} : (∀ i, f.valid (u i)) → ∀ q,
    g.L (f.three u q) = trioForce g.B g.T (fun i => f.one (u i) q)
      (fun i => f.two (u (i+1)) (u (i+2)) q)

/-- Equation for the response (component) `r` with given lower inputs. -/
structure Rule (r : R) (s : Source R) : Prop where
  mem : r ∈ f.space
  eqn {Z : Type} [AddCommGroup Z] [Module KC Z] {g : Lamp R Z} :
    f.Lit g → g.L r = s.force f.bar g

theorem Rule.coeff {X Y A : Type}
    [Add X] [SMul K X] [Neg X] [Tint A X] [Hue X A]
    [AddCommGroup Y] [SMul K Y] [Prices Y] [Tint Z Y] [Hue Y Z] [AddCommGroup Z] [Module KC Z]
    {f : Flow D Q R} {r s} (hr : f.Rule r s)
    (p : R → Reply KC) (pr : Reply KC → A) (o : R → Z) {g : X → Y} {x}
    (hb : ∀ v, pr (p (f.bar v)) = Tint.bar (pr (p v)))
    (h : f.Lit (testing (pr ∘ p) o g x)) :
    (s.feed p).coeff (p r) pr g x = o r := by
  have e := hr.eqn h
  change o r - var1 g x (pr (p r)) = _ at e
  rw [sub_eq_iff_eq_add'.mp e]
  cases s with
  | none => exact (add_zero _).symm
  | gram u => simp only [Source.feed, Feed.coeff, Source.force, testing, Function.comp_apply, hb]
  | _ => rfl

section
variable [AddCommGroup Q] {I : Type} [Fintype I]

structure Ready (l : I → (Q →+ K)) (v : Q → R) : Prop where
  mem : ∀ q, v q ∈ f.space
  kernel (r : R) : f.Rule r .none → Invisible f.space l v r → r = 0

structure Split (l : I → (Q →+ K)) (v : Q → R) (a : I → R) (s : I → Source R) : Prop where
  part : Part f.space l v a
  rule : ∀ i, f.Rule (a i) (s i)

variable {f} {h : Q}

theorem Ready.start {l : I → (Q →+ K)} {v : Q → R} {s : I → Source R} {n}
    (hv : f.Ready l v) (hl : Tuned h l n)
    (src : ∀ {Z : Type} [AddCommGroup Z] [Module KC Z] {g : Lamp R Z},
      f.Lit g → Plays l (fun q => g.L (v q)) (fun i => (s i).force f.bar g)) :
    f.Split l v (fun i => amp h (n i) v) s :=
  ⟨splitter_part hl hv.mem fun r hr hr' =>
    hv.kernel r ⟨hr, fun hg => hr' hg.lin (src hg)⟩ hr',
   fun i => ⟨amp_mem hv.mem .., fun hg => (src hg).test_amp hl hg.lin hv.mem i⟩⟩

variable {l r : Bool → (Q →+ K)} {a b : Bool → R} {v w : D}

theorem Ready.one {n} (hv : f.valid v)
    (h1 : f.Ready l (f.one v)) (hl : Tuned h l n) :
    f.Split l (f.one v) (fun i => amp h (n i) (f.one v)) (fun _ => .none) :=
  h1.start hl fun hg => Plays.zero (hg.one hv)

theorem Ready.two {n} (hv : f.valid v) (hw : f.valid w)
    (ha : Part f.space l (f.one v) a) (hb : Part f.space r (f.one w) b)
    (h2 : f.Ready (couple l r) (f.two v w)) (hl : Tuned h (couple l r) n) :
    f.Split (couple l r) (f.two v w) (fun i => amp h (n i) (f.two v w))
      (fun i => .bil (a i.1) (b i.2)) :=
  h2.start hl fun hg => (ha.bil hb hg.bi).same (hg.two hv hw)

def pairSource (f : Flow D Q R) (a : Bool → R) : Option Bool → Source R
  | none => .gram a
  | some s => .bil (a s) (f.bar (a (!s)))

theorem Ready.gram {n} {A : Type} [AddCommGroup A] [Module K A] [Tint R A]
    [Tint.Turns R A] [Tint.Plus R A] (bar : f.bar = Tint.bar)
    (hv : f.valid v) (hw : f.valid w) (hc : ∀ q, f.one w q = Tint.bar (f.one v q))
    (hm : ∀ x ∈ f.space, Tint.bar x ∈ f.space)
    (ha : Part f.space l (f.one v) a)
    (h2 : f.Ready (beats l) (f.two v w)) (hl : Tuned h (beats l) n) :
    f.Split (beats l) (f.two v w) (fun i => amp h (n i) (f.two v w)) (f.pairSource a) := by
  apply h2.start hl
  intro Z _ _ g hg q
  dsimp only
  rw [hg.two hv hw, hc]
  refine (ha.gram hm hg.bi q).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i <;> simp only [pairSource, Source.force, contract₂, bar]

def thirdSource (a : Fin 3 → Bool → R) (b : Fin 3 → Bool × Bool → R) :
    Option (Fin 3 × Bool) → Source R
  | none => .full (fun s i => a i s) (fun s i => b i (s,s))
  | some (i,s) =>
    .tri (fun j => a j (Triad.split i s j))
      (fun j => b j (Triad.split i s (j+1), Triad.split i s (j+2)))

theorem Ready.three {u : Fin 3 → D} {r : Fin 3 → Bool → (Q →+ K)}
    {a : Fin 3 → Bool → R} {b : Fin 3 → Bool × Bool → R}
    {n} (hr : Chord r) (hu : ∀ i, f.valid (u i))
    (ha : ∀ i, Part f.space (r i) (f.one (u i)) (a i))
    (hb : ∀ i, Part f.space (Pairs r i) (f.two (u (i+1)) (u (i+2))) (b i))
    (h3 : f.Ready (thirds r) (f.three u)) (hl : Tuned h (thirds r) n) :
    f.Split (thirds r) (f.three u) (fun i => amp h (n i) (f.three u)) (thirdSource a b) := by
  apply h3.start hl
  intro Z _ _ g hg q
  refine (hg.three hu q).trans ((Part.third hr ha hb hg.bi hg.tri q).trans ?_)
  apply Finset.sum_congr rfl
  rintro (_|⟨i,s⟩) _ <;> rfl

end

/-! ## Making the lamps -/

structure Regular : Prop where
  one {v} : f.valid v → ∀ q, f.one v q ∈ f.space
  two {v w} : f.valid v → f.valid w → ∀ q, f.two v w q ∈ f.space
  three {u : Fin 3 → D} : (∀ i, f.valid (u i)) → ∀ q, f.three u q ∈ f.space

theorem Lit.congr [AddCommGroup Z] [Module KC Z] {f : Flow D Q R} {g k : Lamp R Z}
    (hg : f.Lit g) (h : f.Regular)
    (l : ∀ ⦃u⦄, u ∈ f.space → k.L u = g.L u)
    (b : ∀ ⦃u v⦄, u ∈ f.space → v ∈ f.space → k.B u v = g.B u v)
    (t : ∀ ⦃u v w⦄, u ∈ f.space → v ∈ f.space → w ∈ f.space → k.T u v w = g.T u v w) :
    f.Lit k where
  lin := hg.lin.congr fun _ hu => (l hu).symm
  bi := {
    left := fun hv => (hg.bi.left hv).congr fun _ hu => (b hu hv).symm
    swap := fun hu hv => by rw [b hu hv, b hv hu, hg.bi.swap hu hv] }
  tri := {
    left := fun hv hw => (hg.tri.left hv hw).congr fun _ hu => (t hu hv hw).symm
    swap12 := fun hu hv hw => by rw [t hu hv hw, t hv hu hw, hg.tri.swap12 hu hv hw]
    swap23 := fun hu hv hw => by rw [t hu hv hw, t hu hw hv, hg.tri.swap23 hu hv hw] }
  one hv q := by rw [l (h.one hv q), hg.one hv q]
  two hv hw q := by rw [l (h.two hv hw q), b (h.one hv q) (h.one hw q), hg.two hv hw q]
  three hu q := by
    rw [l (h.three hu q), hg.three hu q]
    simp only [trioForce, t (h.one (hu _) q) (h.one (hu _) q) (h.one (hu _) q),
      b (h.one (hu _) q) (h.two (hu _) (hu _) q)]

/-- Six parameters: real and imaginary directions for each leaf. -/
abbrev Six (X : Type) := Fin 3 × Bool → X

open Tint

def axis (i : Fin 3) : Six KC :=
  pack (Pi.single (i,true) 1 : Six K) (Pi.single (i,false) 1)

/-- Observing the responses by variations of `p`. -/
structure Records {X A : Type} [AddCommGroup X] [SMul K X] [Prices X] [Tint A X] [Hue X A]
    (u : Fin 3 → D) (q : Q) (r : R → A) (p : Six K → X) : Prop where
  one i : var1 p 0 (axis i) = r (f.one (u i) q)
  two i j : var2 p 0 (axis i) (axis j) = r (f.two (u i) (u j) q)
  three : var3 p 0 (axis 0) (axis 1) (axis 2) = r (f.three u q)

variable {f}
section
variable {X A Y : Type} [ArcTheory] [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Tint A X] [Hue X A] [Tint Z Y] [Hue Y Z]
  [AddCommGroup A] [Module KC A] [Plus A X] [Turns A X]
  [AddCommGroup Z] [Module KC Z] [Plus Z Y] [Turns Z Y]

/-- Obtaining a lit lamp by observing a finite-dimensional
equation. -/
theorem light {r : R → A} {o : R → Z} (hr : LinOn f.space r) (ho : LinOn f.space o)
    {g : X → Y} {x} (hg : HolAt g x)
    (links : ∀ u : Fin 3 → D, (∀ i, f.valid (u i)) → ∀ q,
      ∃ p : Six K → X, HolAt p 0 ∧ p 0 = x ∧
        f.Records u q r p ∧ f.Records u q o (fun t => g (p t))) :
    f.Lit (testing r o g x) where
  lin := {
    add := fun hv hw => by
      dsimp [testing]
      rw [ho.add hv hw, hr.add hv hw, hg.var1_linear.map_add, add_sub_add_comm]
    smul := fun t hv => by
      dsimp [testing]
      rw [ho.smul t hv, hr.smul t hv, hg.var1_linear.map_smul, smul_sub] }
  bi := {
    left := fun _ => {
      add := fun hv hw => by
        dsimp [testing]
        rw [hr.add hv hw]
        exact (hg.var2_left _).map_add ..
      smul := fun t hv => by
        dsimp [testing]
        rw [hr.smul t hv]
        exact (hg.var2_left _).map_smul .. }
    swap := fun _ _ => hg.var2_symm .. }
  tri := {
    left := fun _ _ => {
      add := fun hv hw => by
        dsimp [testing]
        rw [hr.add hv hw]
        exact (hg.var3_left _ _).map_add ..
      smul := fun t hv => by
        dsimp [testing]
        rw [hr.smul t hv]
        exact (hg.var3_left _ _).map_smul .. }
    swap12 := fun _ _ _ => hg.var3_swap12 ..
    swap23 := fun _ _ _ => hg.var3_swap23 .. }
  one {v} hv q := by
    obtain ⟨p,hp,rfl,rin,rout⟩ := links (fun _ => v) (fun _ => hv) q
    have k := rout.one 0
    rw [var1_comp hp hg, rin.one] at k
    exact sub_eq_zero.mpr k.symm
  two {v w} hv hw q := by
    obtain ⟨p,hp,rfl,rin,rout⟩ := links ![v,w,v] (by
      intro i; fin_cases i; exact hv; exact hw; exact hv) q
    have k := rout.two 0 1
    rw [var2_comp hp hg, rin.two, rin.one, rin.one] at k
    exact sub_eq_iff_eq_add'.mpr k.symm
  three {u} hu q := by
    obtain ⟨p,hp,rfl,rin,rout⟩ := links u hu q
    have k := rout.three
    rw [var3_comp hp hg, rin.three] at k
    simp only [rin.one, rin.two] at k
    rw [trioForce, Fin.sum_univ_three]
    exact sub_eq_iff_eq_add'.mpr k.symm

end

/-! ## Flow of variations -/

variable {S : Type} [AddCommGroup S] [Module K S] [Tint D S]

/-- Span the real and imaginary parts of three directions. -/
def sixMap (u : Fin 3 → D) : Six K →ₗ[K] S where
  toFun t := ∑ p, t p • (if p.2 = true then re (u p.1) else im (u p.1))
  map_add' t r := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c t := by simp [mul_smul, Finset.smul_sum]

theorem sixMap_mem (M : Submodule K S) {u : Fin 3 → D}
    (hu : ∀ i, re (u i) ∈ M ∧ im (u i) ∈ M) (t) :
    sixMap u t ∈ M := by
  simp only [sixMap, LinearMap.coe_mk, AddHom.coe_mk]
  exact M.sum_mem (fun _ _ => M.smul_mem _ (by split; exact (hu _).1; exact (hu _).2))

variable [Hue S D]

theorem sixMap_axis (u : Fin 3 → D) (i) :
    tint (sixMap u) (axis i) = u i := by
  apply Tint.ext
  · simp only [tint, re_pack, axis, sixMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single_of_mem (i,true) (Finset.mem_univ _)]
    · simp
    · intro p _ hp
      rw [Pi.single_eq_of_ne hp, zero_smul]
  · simp only [tint, im_pack, axis, sixMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single_of_mem (i,false) (Finset.mem_univ _)]
    · simp
    · intro p _ hp
      rw [Pi.single_eq_of_ne hp, zero_smul]

variable {U : Type} [AddCommGroup U] [Module K U] [Prices U] [Hue U R] [Tint R U]

def variations (space : Submodule KC R) (valid : D → Prop) (shift : Q → R → R)
    (F : S → U) (x : S) : Flow D Q R where
  space := space
  valid := valid
  one u q := shift q (var1 F x u)
  two v w q := shift q (var2 F x v w)
  three u q := shift q (var3 F x (u 0) (u 1) (u 2))
  bar := Tint.bar

variable {space : Submodule KC R} {valid : D → Prop} {shift : Q → R → R}
  {F : S → U} {x : S}

/-- An iteration rule on six parameters gives the record needed
by `light`. -/
theorem record {X A : Type} [AddCommGroup X] [Module K X] [Prices X] [Tint A X] [Hue X A]
    {u : Fin 3 → D} {q : Q}
    {p : Six K → X} {r : R → A} {J : U → X}
    {M : Submodule K U} (hj : LinOn M J)
    (hm : ∀ n v, iterZ n F x (sixMap u ∘ v) ∈ M)
    (iter : ∀ n v, iterZ n p 0 v = J (iterZ n F x (sixMap u ∘ v)))
    (through : ∀ y, tint J y = r (shift q y)) :
    (variations space valid shift F x).Records u q r p := by
  let P := ⇑(sixMap u)
  constructor
  · intro i
    have e : difZ p 0 = fun v => J (difZ F x (P v)) :=
      funext fun v => iter 1 (fun _ => v)
    rw [var1, e, tint_comp _ J, tint_comp P, sixMap_axis, through]
    rfl
  · intro i j
    let H := fun v w => difZ2 F x (P v) (P w)
    have e : difZ2 p 0 = fun v w => J (H v w) :=
      funext₂ fun v w => iter 2 ![v,w]
    change tint2 (difZ2 p 0) _ _ = _
    rw [e, tint2_post hj H (fun v w => hm 2 ![v,w]), tint2_pre P, sixMap_axis, sixMap_axis,
      through]
    rfl
  · let H := fun v w t => difZ3 F x (P v) (P w) (P t)
    have e : difZ3 p 0 = fun v w t => J (H v w t) :=
      funext₃ fun v w t => iter 3 ![v,w,t]
    change tint3 (difZ3 p 0) _ _ _ = _
    rw [e, tint3_post hj H (fun v w t => hm 3 ![v,w,t]), tint3_pre P, sixMap_axis,
      sixMap_axis, sixMap_axis, through]
    rfl

end Flow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe
