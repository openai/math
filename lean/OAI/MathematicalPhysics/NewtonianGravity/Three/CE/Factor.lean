module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.NC
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.StripSpec
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Reduction
open Pairs

/-- The pivoting requirement (a case of stable range 1). -/
def Pivot (K : Type*) [CommRing K] : Prop :=
  ∀ a b : K, ∃ t, IsUnit (a + t * (1 - b * a))

variable {d : ℕ} {K : Type*} [CommRing K]

/-- Product of root elements; list in chronological order. -/
def Built (A : Sp d K) : Prop :=
  ∃ l : List (Root d × K), (l.reverse.map (fun e => e.1.sp e.2)).prod = A

theorem Built.one : Built (1 : Sp d K) := ⟨[], rfl⟩

theorem Built.root (r : Root d) (t : K) : Built (r.sp t) :=
  ⟨[(r, t)], mul_one _⟩

theorem Built.mul {A B : Sp d K} (ha : Built A) (hb : Built B) : Built (A * B) := by
  obtain ⟨l, rfl⟩ := ha
  obtain ⟨r, rfl⟩ := hb
  exact ⟨r ++ l, by rw [List.reverse_append, List.map_append, List.prod_append]⟩

/-- A preserved row. Equivalent to fixing the corresponding (signed) partner column. -/
def Keeps (A : Sp d K) (a : Axis d) : Prop :=
  ∀ z, A z a = z a

variable {a b : Axis d} {A B : Sp d K}

theorem Keeps.mul (ha : Keeps A a) (hb : Keeps B a) : Keeps (A * B) a :=
  fun _ => (ha _).trans (hb _)

theorem Keeps.vec (h : Keeps A a) : A a.vec = a.vec := by
  refine Sp.bracket_ext fun z => ?_
  rw [← A.apply_inv_apply z, A.bracket_apply, bracket_vec_left, bracket_vec_left]
  exact (h _).symm

theorem sign (a : Axis d) : a.sign * a.sign = (1 : K) := by
  cases a
  · exact (neg_mul_neg _ _).trans (one_mul _)
  · exact one_mul _

theorem vec (a : Axis d) : a.vec a.swap = (a.sign : K) :=
  Pi.single_eq_same _ _

/-- Add into the partner coordinate (long root). -/
public theorem long_root (a : Axis d) (t : K) (z : Pairs d K) (c : Axis d) :
    (Root.long a).sp (t * a.sign) z c = z c + if c = a.swap then t * z a else 0 := by
  change z c + (t * a.sign) * (z a * a.vec c) = _
  rw [Axis.vec_apply]
  split
  · rw [mul_assoc, mul_left_comm a.sign, sign, mul_one]
  · rw [mul_zero, mul_zero]

theorem long (a : Axis d) (t : K) :
    ∃ A : Sp d K, Built A ∧ (∀ z, A z a.swap = z a.swap + t * z a) ∧
      ∀ c, c ≠ a.swap → Keeps A c := by
  refine ⟨_, Built.root (.long a) (t * a.sign), ?_, ?_⟩
  · intro z
    rw [long_root, ite_eq_left rfl]
  · intro c hc z
    rw [long_root, ite_eq_right hc, add_zero]

/-- Add into a different pair (short root), with collateral. -/
theorem short (h : a.pair ≠ b.pair) (t : K) :
    ∃ A : Sp d K, Built A ∧ (∀ z, A z b = z b + t * z a) ∧
      ∀ c, c ≠ a.swap → c ≠ b → Keeps A c := by
  let p : Axis d := b.swap
  have e : p.swap = b := Sum.swap_swap _
  have hp : a.pair ≠ p.pair := fun hh => h (hh.trans (Axis.pair_swap b))
  let A := (Root.short a p).sp (t * p.sign)
  have f (z : Pairs d K) (c : Axis d) : A z c = z c +
      (t * p.sign) * (z a * p.vec c + z p * a.vec c) := by
    unfold A
    rw [Root.sp_apply, Root.shape, Shape.step, Shape.X, ite_eq_right hp]
    rfl
  refine ⟨A, Built.root .., ?_, ?_⟩
  · intro z
    have he : p.vec b = (p.sign : K) := e ▸ vec p
    rw [f, he, Axis.vec_of_ne h, mul_zero, add_zero, mul_assoc,
      mul_left_comm p.sign, sign, mul_one]
  · intro c hc hc' z
    rw [f, Axis.vec_apply, e, ite_eq_right hc', Axis.vec_apply, ite_eq_right hc,
      mul_zero, mul_zero, add_zero, mul_zero, add_zero]

theorem ne_of_pair (h : a.pair ≠ b.pair) : a ≠ b :=
  fun e => h (congrArg _ e)

theorem swap_off (h : a.pair ≠ b.pair) : Axis.pair a.swap ≠ b.pair :=
  fun e => h ((Axis.pair_swap _).symm.trans e)

/-- Add arbitrary multiples of one coordinate into coordinates
off its pair (we don't control the partner). -/
theorem shorts (a : Axis d) (t : Pairs d K) :
    ∃ A : Sp d K, Built A ∧ Keeps A a ∧
      ∀ c : Axis d, a.pair ≠ c.pair → ∀ z, A z c = z c + t c * z a := by
  have aux (s : Finset (Axis d)) (hs : ∀ c ∈ s, a.pair ≠ c.pair) :
      ∃ A : Sp d K, Built A ∧ Keeps A a ∧
        ∀ c : Axis d, a.pair ≠ c.pair → ∀ z,
          A z c = if c ∈ s then z c + t c * z a else z c := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨_, Built.one, fun _ => rfl, fun c _ _ => (ite_eq_right (Finset.notMem_empty c)).symm⟩
    | @insert b s hn ih =>
      obtain ⟨A, gA, ha, hA⟩ := ih fun _ hc => hs _ (Finset.mem_insert_of_mem hc)
      have hb := hs _ (Finset.mem_insert_self b _)
      obtain ⟨B, gB, hB, hB'⟩ := short hb (t b)
      refine ⟨_, gB.mul gA, (hB' _ a.swap_ne_self.symm (ne_of_pair hb)).mul ha, ?_⟩
      intro c hc z
      rw [Sp.mul_apply]
      by_cases e : c = b
      · subst c
        rw [ite_eq_left (Finset.mem_insert_self ..), hB, ha, hA _ hb, ite_eq_right hn]
      · rw [hB' _ (ne_of_pair (swap_off hc)).symm e, hA _ hc]
        simp only [Finset.mem_insert, or_iff_right e]
  obtain ⟨A, g, hA, h⟩ := aux (Finset.univ.filter (fun c => a.pair ≠ c.pair))
    (fun _ hc => (Finset.mem_filter.mp hc).2)
  refine ⟨A, g, hA, fun c hc z => ?_⟩
  rw [h _ hc, ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)]

theorem cases_axis (a c : Axis d) : c = a ∨ c = a.swap ∨ a.pair ≠ c.pair := by
  by_cases h : a.pair = c.pair
  · cases a <;> cases c <;> rw [Axis.pair, Axis.pair] at h <;> cases h
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inl rfl)
    · exact .inl rfl
  · exact .inr (.inr h)

variable {x y : Pairs d K}

/-- Clear using an already-standard pivot. -/
theorem tail (hx : x a.swap = a.sign) :
    ∃ A : Sp d K, Built A ∧ Keeps A a.swap ∧ A x = a.vec ∧
      ∀ c : Axis d, a.pair ≠ c.pair → x c = 0 → Keeps A c := by
  obtain ⟨A, gA, ha, hA⟩ := shorts a.swap (fun c => -x c * a.sign)
  obtain ⟨B, gB, hB, hB'⟩ := long a.swap (-A x a * a.sign)
  rw [Sum.swap_swap] at hB hB'
  have k := (hB' _ a.swap_ne_self).mul ha
  refine ⟨_, gB.mul gA, k, ?_, ?_⟩
  · funext c
    rcases cases_axis a c with rfl | rfl | h
    · rw [Sp.mul_apply, hB, ha, hx, mul_assoc, sign, mul_one, add_neg_cancel, Axis.vec_self]
    · exact (k _).trans (hx.trans (vec _).symm)
    · rw [Sp.mul_apply, hB' _ (ne_of_pair h).symm, hA _ (swap_off h), hx, mul_assoc,
        sign, mul_one, add_neg_cancel, Axis.vec_of_ne h]
  · intro c hc h
    apply (hB' _ (ne_of_pair hc).symm).mul
    intro z
    rw [hA _ (swap_off hc), h, neg_zero, zero_mul, zero_mul, add_zero]

abbrev q (i : Fin d) : Axis d := .inl i
abbrev p (i : Fin d) : Axis d := .inr i

variable (hK : Pivot K) (i : Fin d)

include hK

/-- Move a pair to signed axes. Also respects already-cleared axes. -/
theorem pair (hy : bracket y x = 1) :
    ∃ M : Sp d K, Built M ∧
      M x = Axis.vec (.inr i) ∧ M y = Axis.vec (.inl i) ∧
      ∀ c : Axis d, i ≠ c.pair → x c = 0 → y c = 0 → Keeps M c := by
  -- Choose row p of a first operation so as to get a unit pivot.
  -- Accomplish this using the symplectic pairing and a tail.
  let a := p i
  obtain ⟨t, ht⟩ := hK (x a) (y a.swap)
  let w := a.vec + t • (y - y a.swap • a.vec)
  have hw : w a.swap = a.sign := by
    change a.vec a.swap + t * (y a.swap - y a.swap * a.vec a.swap) = _
    rw [vec, show a.sign = (1 : K) from rfl, mul_one, sub_self, mul_zero, add_zero]
  obtain ⟨A, gA, _, hA, kA⟩ := tail hw
  have hu : IsUnit (A x a) := by
    rw [← bracket_vec_left a (A x), ← hA, A.bracket_apply]
    unfold w
    rw [map_add, map_smul, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, bracket_vec_left, hy]
    exact ht
  -- A long root then tail to make x = vec p.
  obtain ⟨u, hu⟩ := hu
  obtain ⟨B, gB, hB, kB⟩ := long a ((1 - A x a.swap) * (↑(u⁻¹) : K))
  have h : ((B * A) x) a.swap = a.sign := by
    rw [Sp.mul_apply, hB, mul_assoc, ← hu, u.inv_mul, mul_one, add_sub_cancel]
    rfl
  obtain ⟨C, gC, _, hC, kC⟩ := tail h
  let M := C * (B * A)
  change M x = a.vec at hC
  -- Last tail for y.
  have h : (M y) (q i).swap = (q i).sign := by
    change M y a = -1
    rw [← bracket_vec_left a (M y), ← hC, M.bracket_apply, ← bracket_swap, hy]
  obtain ⟨D, gD, ka, hD, kD⟩ := tail h
  refine ⟨D * M, gD.mul (gC.mul (gB.mul gA)), ?_, hD, ?_⟩
  · rw [Sp.mul_apply, hC]
    exact ka.vec
  intro c hc hx0 hy0
  change a.pair ≠ c.pair at hc
  have hw0 : w c = 0 := by
    change a.vec c + t * (y c - y a.swap * a.vec c) = 0
    rw [Axis.vec_of_ne hc, hy0, mul_zero, sub_self, mul_zero, add_zero]
  have k := (kB _ (ne_of_pair (swap_off hc)).symm).mul (kA _ hc hw0)
  have kM : Keeps M c := (kC _ hc ((k _).trans hx0)).mul k
  exact (kD _ hc ((kM _).trans hy0)).mul kM

/-- Simultaneous reduction of all columns (indexed by signed axes). -/
theorem reduce (v : Axis d → Pairs d K)
    (h : ∀ a b, bracket (v a) (v b) = bracket a.vec b.vec) :
    ∃ A : Sp d K, Built A ∧ ∀ a, A (v a) = a.vec := by
  have aux (s : Finset (Fin d)) :
      ∃ A : Sp d K, Built A ∧ ∀ a : Axis d, a.pair ∈ s → A (v a) = a.vec := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, Built.one, fun _ he => (Finset.notMem_empty _ he).elim⟩
    | @insert i s _ ih =>
      obtain ⟨A, gA, hA⟩ := ih
      have hy : bracket (A (v (q i))) (A (v (p i))) = 1 := by
        rw [A.bracket_apply, h, bracket_vec_left]
        exact vec (p i)
      obtain ⟨B, gB, hp, hq, k⟩ := pair hK i hy
      refine ⟨_, gB.mul gA, ?_⟩
      intro a ha
      rcases cases_axis (q i) a with rfl | rfl | ne
      · exact hq
      · exact hp
      have e := hA a ((Finset.mem_insert.mp ha).resolve_left (Ne.symm ne))
      have off (b : Axis d) (hb : b.pair ≠ a.pair) : (A (v b)) a = 0 := by
        rw [← bracket_vec_left a (A (v b)), ← e, A.bracket_apply, h, bracket_vec_left]
        exact Axis.vec_of_ne hb
      rw [Sp.mul_apply, e]
      exact (k a ne (off _ ne) (off _ ne)).vec
  obtain ⟨A, g, hA⟩ := aux Finset.univ
  exact ⟨A, g, fun a => hA a (Finset.mem_univ _)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Reduction

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE
open Pairs Filter NC
open scoped FastNormed

variable {d n : ℕ} {α : Type} {C : Ctx α} {m : NC.Mode}

/-! ## Word bounds etc. -/

public theorem map_word {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : Fin n → Root d) (t : Fin n → R) :
    Sp.map f (word r t) = word r (fun i => f (t i)) := by
  rw [word, word, map_list_prod, List.map_reverse, List.map_ofFn]
  simp only [Function.comp_def, Sp.map_sp]

section
variable {K : Type} [RCLike K]

theorem word_nil (r : Fin 0 → Root d) (t : Fin 0 → K) :
    word r t = 1 := by
  rw [word, List.ofFn_zero]
  rfl

theorem word_cons (r : Fin (n + 1) → Root d) (t : Fin (n + 1) → K) :
    word r t = word (fun i => r i.succ) (fun i => t i.succ) * (r 0).sp (t 0) := by
  rw [word, word, List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]

public theorem norm_word (r : Fin n → Root d) {t : Fin n → K} {B : ℝ}
    (h : 2 ≤ B) (ht : ∀ i, ‖t i‖ ≤ B) :
    ‖(word r t).clm‖ ≤ (B ^ 2) ^ n := by
  induction n with
  | zero =>
    rw [word_nil, pow_zero]
    exact Sp.norm_clm_one_le
  | succ n ih =>
    rw [word_cons, pow_succ]
    apply (Sp.norm_clm_mul_le ..).trans
    refine mul_le_mul (ih _ (fun _ => ht _)) ((Root.norm_clm_sp_le ..).trans ?_)
      (norm_nonneg _) (pow_nonneg (sq_nonneg _) _)
    est [ht 0, h]

theorem sub_step {E : Type} [NormedRing E] {B p δ : ℝ} (hb : 2 ≤ B)
    {a b c d : E} (hc : ‖c‖ ≤ p) (hac : ‖a - c‖ ≤ p * δ)
    (h : ‖b‖ ≤ 1 + B) (hbd : ‖b - d‖ ≤ δ) :
    ‖a * b - c * d‖ ≤ p * (B ^ 2) * δ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (c * b) _).trans
  rw [← sub_mul, ← mul_sub]
  have h₂ : (1 + B) + 1 ≤ B ^ 2 := by est [hb]
  calc
    _ ≤ (p * δ) * (1 + B) + p * δ := add_le_add
      ((norm_mul_le ..).trans (mul_le_mul hac h (norm_nonneg _) ((norm_nonneg _).trans hac)))
      ((norm_mul_le ..).trans (mul_le_mul hc hbd (norm_nonneg _) ((norm_nonneg _).trans hc)))
    _ ≤ _ := by
      rw [mul_right_comm p (B ^ 2), ← mul_add_one]
      exact mul_le_mul_of_nonneg_left h₂ ((norm_nonneg _).trans hac)

theorem clm_mul (A D : Sp d K) : (A * D).clm = A.clm * D.clm := rfl

public theorem norm_word_sub (r : Fin n → Root d) {t u : Fin n → K} {B δ : ℝ}
    (h : 2 ≤ B) (ht : ∀ i, ‖t i‖ ≤ B) (hu : ∀ i, ‖u i‖ ≤ B)
    (hδ : 0 ≤ δ) (htu : ∀ i, ‖t i - u i‖ ≤ δ) :
    ‖(word r t).clm - (word r u).clm‖ ≤ (B ^ 2) ^ n * δ := by
  induction n with
  | zero =>
    rw [word_nil, word_nil, sub_self, norm_zero, pow_zero, one_mul]
    exact hδ
  | succ n ih =>
    rw [word_cons, word_cons, pow_succ, clm_mul, clm_mul]
    apply sub_step h (norm_word _ h (fun i => hu i.succ))
    · exact ih _ (fun i => ht i.succ) (fun i => hu i.succ) (fun i => htu i.succ)
    · exact ((r 0).norm_clm_sp_le _).trans ((add_le_add_iff_left _).mpr (ht 0))
    · exact ((r 0).norm_clm_sp_sub_le _ _).trans (htu 0)

public theorem runs_word [Coord K] [NCRCLike K] (r : Fin n → Root d)
    {t : α → Fin n → K} (ht : RunsR m C t) :
    RunsSp m C (fun a => word r (t a)) := by
  induction n with
  | zero =>
    simp only [word_nil]
    exact .one
  | succ n ih =>
    simp only [word_cons]
    exact (ih _ (RunsR.pi (fun i => ht.apply i.succ))).mul (.root (.const _) (ht.apply 0))

end

namespace Reduction

/-! ## An effective stable-range operation -/

/-- Test with tolerance; the specification here holds everywhere. -/
theorem gate {z : α → ℝ} (hz : RunsR m C z) :
    ∃ p : α → Prop, Runs m C p ∧ ∀ a, (p a → z a ≤ 3) ∧ (¬p a → 1 ≤ z a) := by
  obtain ⟨p, hp, h⟩ := hz.test (y := fun _ => 2) (by nc) (.const zero_lt_one)
  let q a := (p a ∧ z a ≤ 3) ∨ z a < 1
  refine ⟨q, hp.congr (h.mono ?_), ?_⟩
  · rintro a ⟨hp, hn⟩
    refine propext ⟨fun ha => .inl ⟨ha, ?_⟩, ?_⟩
    · est [hp ha]
    · rintro (h | h)
      · exact h.1
      · exact of_not_not fun hh => by est [hn hh, h]
  · intro a
    exact ⟨fun h => h.elim And.right (fun t => by est [t]), fun h => le_of_not_gt fun t => h (.inr t)⟩

def cap (b : ℝ) := 4 * (1 + |b|)

theorem cap_pos (b : ℝ) : 0 < cap b :=
  mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))

theorem stable {x y : α → ℝ} (hx : RunsR m C x) (hy : RunsR m C y) :
    ∃ t : α → ℝ, RunsR m C t ∧ ∀ a, |t a| ≤ 1 ∧
      (cap (y a))⁻¹ ≤ |x a + t a * (1 - y a * x a)| := by
  classical
  have hz : RunsR m C (fun a => cap (y a) * |x a|) := by unfold cap; nc
  obtain ⟨p, hp, h⟩ := gate hz
  refine ⟨fun a => if p a then 1 else 0, by nc, ?_⟩
  intro a
  rw [inv_eq_one_div, div_le_iff₀' (cap_pos _)]
  dsimp only
  split
  · rename_i ha
    refine ⟨(abs_one).le, ?_⟩
    rw [one_mul]
    have h := (h a).1 ha
    unfold cap at *
    have h' : 1 ≤ 4 * (x a + (1 - y a * x a)) := by est [h]
    est [h']
  · rename_i ha
    rw [zero_mul, add_zero, abs_zero]
    exact ⟨zero_le_one, (h a).2 ha⟩

/-! ## Universal coefficient ring -/

structure Base where
  α : Type
  C : Ctx α
  m : NC.Mode
  T : α → ℝ
  big : ∀ᶠ a in C.l, 2 ≤ T a

namespace Base
variable {I : Type 1} {s : I → Base}

abbrev Families (s : I → Base) := ∀ i, (s i).α → ℝ

/-- Ring membership: efficient in each context; polynomial cost, with an
exponent **uniform** across contexts. Like the algorithms, the bound is
required only eventually on each input filter. Nevertheless we take actual
functions (not germs), so can do algebra with exact equalities. -/
structure Nice (s : I → Base) (x : Families s) : Prop where
  runs : ∀ i, RunsR (s i).m (s i).C (x i)
  bound : ∃ k : ℕ, ∀ i, ∀ᶠ a in (s i).C.l, |x i a| ≤ (s i).T a ^ k

theorem Nice.small {x : Families s}
    (h : ∀ i, RunsR (s i).m (s i).C (x i)) (hx : ∀ i a, |x i a| ≤ 1) : Nice s x :=
  ⟨h, 0, fun i => Eventually.of_forall fun a => (hx i a).trans (pow_zero _).ge⟩

def ring (s : I → Base) : Subring (Families s) where
  carrier := {x | Nice s x}
  zero_mem' := Nice.small (fun _ => RunsR.zero) (fun _ _ => abs_zero.le.trans zero_le_one)
  one_mem' := Nice.small (fun _ => RunsR.one) (fun _ _ => abs_one.le)
  neg_mem' := by
    rintro x ⟨r, k, h⟩
    exact ⟨fun i => (r i).neg, k, fun i => (h i).mono fun _ ha => (abs_neg _).le.trans ha⟩
  mul_mem' := by
    rintro x y ⟨r, k, h⟩ ⟨r', l, h'⟩
    refine ⟨fun i => (r i).real_mul (r' i), k + l, fun i => ?_⟩
    filter_upwards [h i, h' i] with a hx hy
    change |x i a * y i a| ≤ _
    rw [abs_mul, pow_add]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  add_mem' := by
    rintro x y ⟨r, k, h⟩ ⟨r', l, h'⟩
    refine ⟨fun i => (r i).add (r' i), max k l + 1, fun i => ?_⟩
    filter_upwards [h i, h' i, (s i).big] with a hx hy ht
    change |x i a + y i a| ≤ _
    have h₁ := (one_le_two.trans ht)
    apply (abs_add_le ..).trans
    rw [pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (pow_nonneg (zero_le_one.trans h₁) _))
    rw [mul_two]
    exact add_le_add (hx.trans (pow_le_pow_right₀ h₁ (le_max_left ..)))
      (hy.trans (pow_le_pow_right₀ h₁ (le_max_right ..)))

def eval (s : I → Base) (i : I) (a : (s i).α) : ring s →+* ℝ where
  toFun x := x.val i a
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem nice (x : ring s) : Nice s x.val := x.property

theorem ext {x y : ring s} (h : ∀ i a, eval s i a x = eval s i a y) : x = y :=
  Subtype.ext (funext fun i => funext (h i))

theorem unit {x : ring s} (b : ring s) (hb : ∀ i a, 0 < b.val i a)
    (h : ∀ i a, (b.val i a)⁻¹ ≤ |x.val i a|) : IsUnit x := by
  let y : Families s := fun i a => (x.val i a)⁻¹
  have hy : Nice s y := by
    obtain ⟨k, hk⟩ := (nice b).bound
    refine ⟨fun i => ((nice x).runs i).real_inv ?_, k, fun i => (hk i).mono ?_⟩
    · have hm := ((nice b).runs i).moderate_abs
      apply (hm.guarded_inv (Eventually.of_forall fun a => abs_pos.mpr (hb i a).ne')).mono
      exact Eventually.of_forall fun a => by
        rw [abs_of_pos (hb i a)]
        exact h i a
    · intro a ha
      rw [abs_of_pos (hb i a)] at ha
      dsimp only [y]
      rw [abs_inv]
      exact ((inv_anti₀ (inv_pos.mpr (hb i a)) (h i a)).trans (inv_inv _).le).trans ha
  refine ⟨Units.mkOfMulEqOne x ⟨y, hy⟩ (ext fun i a => ?_), rfl⟩
  have h0 := abs_pos.mp ((inv_pos.mpr (hb i a)).trans_le (h i a))
  exact mul_inv_cancel₀ h0

theorem pivot (s : I → Base) : Pivot (ring s) := by
  intro x y
  choose t rt ht using (fun i => stable ((nice x).runs i) ((nice y).runs i))
  refine ⟨⟨t, Nice.small rt (fun i a => (ht i a).1)⟩, ?_⟩
  have habs : Nice s (fun i a => |y.val i a|) := by
    obtain ⟨r, k, h⟩ := nice y
    exact ⟨fun i => (r i).abs, k,
      fun i => (h i).mono fun _ ha => (abs_abs _).le.trans ha⟩
  let b : ring s := 4 * (1 + (⟨_, habs⟩ : ring s))
  exact unit b (fun i a => cap_pos (y.val i a)) (fun i a => (ht i a).2)

/-- Abstract over the subring to keep types lighter when doing algebra over it. -/
structure Algebra (s : I → Base) (K : Type 1) [CommRing K] where
  eval : ∀ i, (s i).α → K →+* ℝ
  ext {x y} : (∀ i a, eval i a x = eval i a y) → x = y
  nice (x) : Nice s (fun i a => eval i a x)
  pack {x} : Nice s x → ∃ z, ∀ i a, eval i a z = x i a
  unit {x} : (∀ i a, 1 ≤ |eval i a x|) → IsUnit x
  pivot : Pivot K

theorem algebra (s : I → Base) :
    ∃ K : Type 1, ∃ _ : CommRing K, Nonempty (Algebra s K) :=
  ⟨ring s, inferInstance, ⟨{
    eval := eval s
    ext := ext
    nice := nice
    pack := fun h => ⟨⟨_, h⟩, fun _ _ => rfl⟩
    unit := fun h => unit 1 (fun _ _ => zero_lt_one) (fun i a => inv_one.le.trans (h i a))
    pivot := pivot s
  }⟩⟩

variable {K : Type 1} [CommRing K] (R : Algebra s K)

theorem dual {x : Pairs d K} (h : ∀ i a, 1 ≤ ‖castVec (R.eval i a) x‖) :
    ∃ y, bracket y x = 1 := by
  let z : Pairs d K := ∑ c : Axis d, x c • c.vec
  have hu : IsUnit (bracket z x) := by
    apply R.unit
    intro i a
    let φ := R.eval i a
    change 1 ≤ |φ (bracket z x)|
    have he : bracket z x = ∑ c : Axis d, x c * x c := by
      unfold z
      rw [map_sum, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, bracket_vec_left, smul_eq_mul]
    rw [he, map_sum]
    simp only [map_mul]
    obtain ⟨c, hc⟩ := not_forall.mp ((pi_norm_lt_iff zero_lt_one).not.mp (not_lt.mpr (h i a)))
    change ¬ |φ (x c)| < 1 at hc
    refine le_trans (le_trans ?_ (Finset.single_le_sum ?_ (Finset.mem_univ c))) (le_abs_self _)
    · rw [← abs_mul_self, abs_mul]
      exact one_le_mul_of_one_le_of_one_le (le_of_not_gt hc) (le_of_not_gt hc)
    · exact fun _ _ => mul_self_nonneg _
  obtain ⟨u, hu⟩ := hu
  refine ⟨(↑(u⁻¹) : K) • z, ?_⟩
  rw [map_smul, LinearMap.smul_apply, ← hu]
  exact u.inv_mul

/-- Package a computable vector in this ring. -/
theorem package {x : ∀ i, (s i).α → Pairs d ℝ}
    (hx : ∀ i, RunsR (s i).m (s i).C (x i))
    (h : ∀ i, ∀ᶠ a in (s i).C.l, ‖x i a‖ ≤ (s i).T a) :
    ∃ z : Pairs d K, ∀ i a, castVec (R.eval i a) z = x i a := by
  have hn (c : Axis d) : Nice s (fun i a => x i a c) :=
    ⟨fun i => (hx i).apply c, 1, fun i => (h i).mono fun a ha =>
      (norm_le_pi_norm (x i a) c).trans (ha.trans (pow_one _).ge)⟩
  choose z hz using (fun c => R.pack (hn c))
  exact ⟨z, fun i a => funext fun c => hz c i a⟩

/-- Unpack a word from the ring, with uniform bounds. -/
theorem unpack {M : Sp d K} (h : Built M) :
    ∃ (n : ℕ) (r : Fin n → Root d) (k : ℕ), 1 ≤ k ∧
      ∀ i, ∃ t : (s i).α → Fin n → ℝ, RunsR (s i).m (s i).C t ∧
        (∀ᶠ a in (s i).C.l, ∀ j, |t a j| ≤ (s i).T a ^ k) ∧
        ∀ a, word r (t a) = Sp.map (R.eval i a) M := by
  obtain ⟨l, rfl⟩ := h
  let c (j : Fin l.length) := (l.get j).2
  choose p hp using fun j => (R.nice (c j)).bound
  let k := max 1 (Finset.univ.sup p)
  refine ⟨_, fun j => (l.get j).1, k, le_max_left .., fun i =>
    ⟨fun a j => R.eval i a (c j), RunsR.pi (fun j => (R.nice _).runs i), ?_, ?_⟩⟩
  · refine eventually_all.mpr fun j => ?_
    have hle : p j ≤ k := (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right ..)
    exact ((hp j i).and (s i).big).mono fun a ha =>
      ha.1.trans (pow_le_pow_right₀ (one_le_two.trans ha.2) hle)
  · intro a
    rw [map_list_prod, List.map_map, List.map_reverse, word]
    conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
    simp only [Function.comp_def, Sp.map_sp, c]

end Base

/-! ## Main theorems -/

/-- A template works in any computational context. Given computable
symplectic matrices, **inverse** norm bounded by `T`, factor them exactly
with computable coefficients ≤ `T^k` in absolute value. -/
@[expose] public def Factors (r : Fin n → Root d) (k : ℕ) : Prop :=
  ∀ {α : Type} {m : NC.Mode} {C : Ctx α} {T : α → ℝ} {A : α → Sp d ℝ},
    (∀ᶠ a in C.l, 2 ≤ T a) →
    RunsSp m C A → (∀ᶠ a in C.l, ‖((A a)⁻¹).clm‖ ≤ T a) →
    ∃ t : α → Fin n → ℝ, RunsR m C t ∧
      (∀ᶠ a in C.l, ∀ j, |t a j| ≤ T a ^ k) ∧ ∀ a, word r (t a) = A a

/-- Given a computable vector of norm between 1 and `T`, find a computable
symplectic matrix sending it to q axis `i`, with norm ≤ `T^k`. -/
@[expose] public def Normalizes (i : Fin d) (k : ℕ) : Prop :=
  ∀ {α : Type} {m : NC.Mode} {C : Ctx α} {T : α → ℝ} {x : α → Pairs d ℝ},
    (∀ᶠ a in C.l, 2 ≤ T a) →
    RunsR m C x → (∀ᶠ a in C.l, 1 ≤ ‖x a‖ ∧ ‖x a‖ ≤ T a) →
    ∃ A : α → Sp d ℝ, RunsSp m C A ∧
      ∀ᶠ a in C.l, ‖(A a).clm‖ ≤ T a ^ k ∧ A a (x a) = Axis.vec (.inr i)

structure Problem (d : ℕ) extends Base where
  A : α → Sp d ℝ
  runs : RunsSp m C A
  bound : ∀ᶠ a in C.l, ‖((A a)⁻¹).clm‖ ≤ T a

theorem finish {A B : Sp d ℝ} (h : ∀ c : Axis d, A (B⁻¹ c.vec) = c.vec) :
    A = B := by
  refine Sp.ext fun z => funext fun c => ?_
  rw [← bracket_vec_left c (A z), ← h c, A.bracket_apply,
    ← B.bracket_apply, B.apply_inv_apply, bracket_vec_left]

/-- Fixed root shapes for factoring symplectic matrices, with
polynomial size bounds, effectively. -/
public theorem factor (d : ℕ) : ∃ (n : ℕ) (r : Fin n → Root d) (k : ℕ), Factors r k := by
  obtain ⟨K, inst, ⟨R⟩⟩ := Base.algebra (Problem.toBase (d := d))
  -- Package inverse columns.
  have col (c : Axis d) : ∃ v : Pairs d K, ∀ i a,
      castVec (R.eval i a) v = (i.A a)⁻¹ c.vec := by
    refine Base.package R (x := fun i a => (i.A a)⁻¹ c.vec)
      (fun i => i.runs.inv c) (fun i => i.bound.mono ?_)
    intro a ha
    apply (Sp.norm_apply_le ..).trans
    rwa [Axis.norm_vec, mul_one]
  choose v hv using col
  have br (a b : Axis d) : bracket (v a) (v b) = bracket a.vec b.vec := by
    refine R.ext fun i c => ?_
    rw [← bracket_castVec, ← bracket_castVec, hv, hv, Sp.bracket_apply, castVec_vec, castVec_vec]
  obtain ⟨M, gM, hM⟩ := reduce R.pivot v br
  obtain ⟨n, r, k, _, h⟩ := Base.unpack R gM
  have hm (i) (a) : Sp.map (R.eval i a) M = i.A a := by
    apply finish
    intro c
    rw [← hv, Sp.map_castVec, hM, castVec_vec]
  refine ⟨n, r, k, ?_⟩
  intro α m C T A big runs bound
  let i : Problem d := ⟨⟨α, C, m, T, big⟩, A, runs, bound⟩
  obtain ⟨t, rt, bt, eq⟩ := h i
  exact ⟨t, rt, bt, fun a => (eq a).trans (hm i a)⟩

structure VectorProblem (d : ℕ) extends Base where
  x : α → Pairs d ℝ
  lower : ∀ a, 1 ≤ ‖x a‖
  runs : RunsR m C x
  bound : ∀ᶠ a in C.l, ‖x a‖ ≤ T a

/-- Normalize one vector by an effective polynomial-size matrix. -/
public theorem normalize (j : Fin d) : ∃ k, Normalizes j k := by
  obtain ⟨K, inst, ⟨R⟩⟩ := Base.algebra (VectorProblem.toBase (d := d))
  obtain ⟨v, hv⟩ := Base.package R (x := fun i => i.x) (fun i => i.runs) (fun i => i.bound)
  obtain ⟨y, hy⟩ := Base.dual R (x := v) fun i a => by rw [hv]; exact i.lower a
  obtain ⟨M, gM, hM, _, _⟩ := pair R.pivot j hy
  obtain ⟨n, r, k, hk, h⟩ := Base.unpack R gM
  have hm (i) (a) : Sp.map (R.eval i a) M (i.x a) = Axis.vec (.inr j) := by
    rw [← hv, Sp.map_castVec, hM, castVec_vec]
  refine ⟨k * 2 * n, ?_⟩
  intro α m C T x big runs bound
  let x' (a : α) := if 1 ≤ ‖x a‖ then x a else Axis.vec (.inr j)
  have low (a) : 1 ≤ ‖x' a‖ := by
    unfold x'
    split
    · assumption
    · exact (Axis.norm_vec _).ge
  have e : x =ᶠ[C.l] x' := bound.mono fun _ h => (ite_eq_left h.1).symm
  have b' : ∀ᶠ a in C.l, ‖x' a‖ ≤ T a :=
    (bound.and e).mono fun _ ha => by rw [← ha.2]; exact ha.1.2
  let i : VectorProblem d := ⟨⟨α, C, m, T, big⟩, x', low, runs.congr e, b'⟩
  obtain ⟨t, rt, bt, eq⟩ := h i
  change α → Fin n → ℝ at t
  change ∀ᶠ a in C.l, ∀ p, |t a p| ≤ T a ^ k at bt
  refine ⟨fun a => word r (t a), runs_word r rt, ?_⟩
  filter_upwards [big, bt, e] with a ha hb he
  rw [pow_mul, pow_mul, he]
  have h2 := ha.trans (le_self_pow₀ (one_le_two.trans ha) (Nat.ne_of_gt hk))
  refine ⟨norm_word _ h2 hb, ?_⟩
  rw [eq]
  exact hm i a

end Reduction
end OAI.MathematicalPhysics.NewtonianGravity.Three.CE
