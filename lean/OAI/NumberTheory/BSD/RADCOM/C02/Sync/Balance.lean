module
public import OAI.NumberTheory.HeckeWeil.G.Match
public import OAI.NumberTheory.HeckeWeil.G.Expand
import OAI.NumberTheory.HeckeWeil.G.Mix

/-!
# Approximate balancing by gates on powers

Variant of HeckeWeil.G.Match and HeckeWeil.G.Equip's tracks_stack proof.
We don't have trivial centering; track zero drift modulo scalars within a match.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

open Finset
open scoped BigOperators

variable {F : Frame} {W : Web F} [Lat W] {A B : F}

/-- Match with zero drift modulo scalars. -/
def DMatch (p q : Packet W) (r : ℝ) : Prop :=
  ∃ (A : F) (x y : W A), packet x = p ∧ packet y = q ∧
    dist (dev x) (dev y) ^ 2 ≤ r ∧ drift (dev x) (dev y) = 0

namespace DMatch
variable {p q u v : Packet W} {r s : ℝ}

lemma match_of (h : DMatch p q r) : Match p q r := by
  obtain ⟨A, x, y, h₁, h₂, h₃, _⟩ := h
  exact ⟨A, x, y, h₁, h₂, h₃⟩


lemma symm (h : DMatch p q r) : DMatch q p r := by
  obtain ⟨_, x, y, rfl, rfl, h, h'⟩ := h
  exact ⟨_, y, x, rfl, rfl, by rwa [dist_comm], by rwa [drift_comm]⟩

lemma refl (p : Packet W) : DMatch p p 0 := by
  cases p with
  | packet A x => exact ⟨A, x, x, rfl, rfl, by simp⟩

lemma add (h : DMatch p q r) (k : DMatch u v s) : DMatch (p + u) (q + v) (r + s) := by
  obtain ⟨_, x, y, rfl, rfl, h, h'⟩ := h
  obtain ⟨_, z, w, rfl, rfl, k, k'⟩ := k
  refine ⟨_, x ⊗ᵍ z, y ⊗ᵍ w, rfl, rfl, ?_⟩
  rw [dev_ten, dev_ten]
  have d := le_antisymm
    ((drift_ten_le (dev x) (dev y) (dev z) (dev w)).trans (by rw [h', k', add_zero]))
    (drift_nonneg ..)
  refine ⟨?_, d⟩
  have e := drift_sq_ten (dev x) (dev y) (dev z) (dev w)
  rw [d, h', k', coupling] at e
  linarith

lemma nsmul (h : DMatch p q r) (n : ℕ) : DMatch (n • p) (n • q) (n * r) := by
  induction n with
  | zero => rw [zero_smul, zero_smul, Nat.cast_zero, zero_mul]; exact .refl _
  | succ n ih => rw [succ_nsmul, succ_nsmul, Nat.cast_succ, add_mul, one_mul]; exact ih.add h

lemma cross (h : DMatch p q r) (n k : ℕ) :
    DMatch (n • p + k • q) (k • p + n • q) (|↑n - (k : ℝ)| * r) := by
  wlog e : k ≤ n generalizing k n
  · rw [abs_sub_comm]
    exact (this k n (le_of_not_ge e)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le e
  rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d), add_smul, add_smul,
    add_right_comm, ← add_assoc (k • p) (k • q)]
  simpa using (DMatch.refl (k • p + k • q)).add (h.nsmul d)

lemma sum {ι : Type*} (s : Finset ι) {a b : ι → Packet W} {e : ι → ℝ}
    (h : ∀ i, DMatch (a i) (b i) (e i)) :
    DMatch (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (DMatch.refl (0 : Packet W))
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    exact (h i).add ih

/-- Coupling two multisets, padded crosswise. -/
lemma counts {ι : Type*} [Fintype ι] (x : ι → W A) (hx : ∀ i, Center (dev (x i))) (k l : ι → ℕ) :
    DMatch ((∑ i, k i • packet (x i)) + (∑ i, l i) • packet (W.o A))
      ((∑ i, l i • packet (x i)) + (∑ i, k i) • packet (W.o A))
      (∑ i, |↑(k i) - (l i : ℝ)| * size (dev (x i)) ^ 2) := by
  rw [sum_smul, sum_smul, ← sum_add_distrib, ← sum_add_distrib]
  exact DMatch.sum _ fun i => DMatch.cross
    ⟨_, x i, 0, rfl, rfl, by simp [size, (hx i).drift_zero]⟩ _ _

end DMatch

/-- A family of points. -/
abbrev Pool (W : Web F) := ∀ A, Set (W A)

omit [Lat W] in
/-- Gate stability. -/
def Acts (P : Pool W) : Prop :=
  ∀ {A B : F} (g : A ⟶ᵍ B) {x}, x ∈ P A → g ▷ᵍ x ∈ P B

omit [Lat W] in
lemma Acts.packet {P : Pool W} (h : Acts P) {x : W A} {y : W B} (hx : x ∈ P A)
    (e : packet x = packet y) : y ∈ P B := by
  obtain ⟨g, rfl⟩ := packet_eq.mp e
  exact h g hx

/-- Basic stability. -/
structure Stable (P : Pool W) : Prop where
  zero (A : F) : 0 ∈ P A
  ten {A B : F} {x : W A} {y : W B} : x ∈ P A → y ∈ P B → x ⊗ᵍ y ∈ P _
  acts : Acts P

variable {P : Pool W}

def Stable.monoid (h : Stable P) : AddSubmonoid (Packet W) where
  carrier := {p | ∃ (A : F) (x : W A), x ∈ P A ∧ packet x = p}
  zero_mem' := ⟨_, _, h.zero _, packet_zero⟩
  add_mem' := by
    rintro _ _ ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
    exact ⟨_, _, h.ten hx hy, rfl⟩


omit [Lat W] in
lemma Stable.mem (h : Stable P) (x : W A) : packet x ∈ h.monoid ↔ x ∈ P A :=
  ⟨by rintro ⟨_, _, hy, e⟩; exact Acts.packet h.acts hy e, fun hx => ⟨_, _, hx, rfl⟩⟩

variable [Copies F] [Blocks W]

/-- Sublinear squared error when balancing against a deterministic word. -/
theorem balance (h : Stable P)
    (pad : ∀ (J : Slots) (t : J → ℝ), stack J (fun j => (anchor (t j) : W F.unit)) ∈ P _)
    (I : Slots) (x : I → W A) (hx : ∀ i, x i ∈ P _) (hc : ∀ i, Center (dev (x i)))
    (n : ℕ) :
    let N := n * Fintype.card I
    ∃ (D : F), ∃ y ∈ P _,
      dist (powPt (stack I x) N ⊗ᵍ W.o D) y ^ 2 ≤ √N * ∑ i, size (dev (x i)) ^ 2 := by
  intro N
  obtain ⟨J, B, C, y, k, e, ey, tot, var⟩ := expand_packet I x N
  let z := powPt (W.o A) N
  -- DMatch across deterministic and empirical counts, with extra zero copies z.
  have m (j : J) :
      DMatch (packet (y j ⊗ᵍ z)) (n • (∑ i, packet (x i)) + packet z)
        (∑ i, |↑(k j i) - (n : ℝ)| * size (G.dev (x i)) ^ 2) := by
    have sumN : (∑ _ : I, n) = N := by simp [N, Nat.mul_comm]
    rw [packet_ten, ey, packet_powPt, smul_sum]
    simpa only [sumN, tot] using DMatch.counts x hc (k j) (fun _ => n)
  choose w t ew dw using fun j => (m j).match_of.realize
  have hz : z = 0 := zero_powPt N
  let D := C ▣ powReg A N
  have pkt : packet (stack J (fun j => y j ⊗ᵍ z)) =
      packet (powPt (stack I x) N ⊗ᵍ W.o D) := by
    have hd : W.o D = W.o C ⊗ᵍ z := by rw [hz, Web.ten_zero]
    rw [packet_stack_ten, e, hd, packet_ten, packet_powPt (stack I x), packet_ten, add_assoc]
  obtain ⟨g, hg⟩ := packet_eq.mp pkt
  refine ⟨D, g ▷ᵍ stack J (fun j => shift (w j) (t j)), h.acts g ?_, ?_⟩
  · rw [← h.mem, packet_shift_stack _ w ew, hz]
    exact add_mem ((h.mem _).mpr (pad ..)) (add_mem
      (nsmul_mem (sum_mem (fun i _ => (h.mem _).mpr (hx i))) _)
      ((h.mem _).mpr (h.zero _)))
  · rw [← hg, Web.dist_act, dist_sq_stack]
    refine (expect_le_expect (fun j _ => dw j)).trans ?_
    rw [expect_sum_comm, mul_sum]
    have rat : (N : ℝ) / Fintype.card I = n := by
      unfold N
      rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
    rw [rat] at var
    refine sum_le_sum fun i _ => ?_
    rw [← expect_mul]
    exact mul_le_mul_of_nonneg_right (expect_abs_le_sqrt (var i)) (sq_nonneg _)

/-! ## Closing a pool under stack -/

def Mixes (P : Pool W) : Prop :=
  ∀ {A : F} (I : Slots) (g : I.GLQ) {x}, x ∈ P (F.copy I ▣ A) → mix I g x ∈ P _

def Stacks (P : Pool W) : Prop :=
  ∀ {A : F} (I : Slots) {x}, (∀ i, x i ∈ P A) → stack I x ∈ P _

def Scales [Conic W] (P : Pool W) : Prop :=
  ∀ {A : F} (s : ℝ) {x}, x ∈ P A → dil s x ∈ P A

inductive Bent (P : Pool W) : ∀ {A}, W A → Prop
  | seed {A : F} {x} : x ∈ P A → Bent P x
  | act {A B : F} (g : A ⟶ᵍ B) {x} : Bent P x → Bent P (g ▷ᵍ x)
  | remix {A : F} (I : Slots) (g : I.GLQ) {x : W (F.copy I ▣ A)} :
      Bent P x → Bent P (mix I g x)

def bend (P : Pool W) : Pool W := fun _ => {x | Bent P x}

lemma bend_acts : Acts (bend P) := fun g _ h => Bent.act g h

lemma bend_mixes : Mixes (bend P) := fun I g _ h => Bent.remix I g h

lemma bend_scales [Conic W] (h : Scales P) : Scales (bend P) := by
  intro A s x hx
  change Bent P x at hx
  induction hx with
  | seed hx => exact Bent.seed (h s hx)
  | act g _ ih => rw [← act_dil]; exact Bent.act g ih
  | remix I g _ ih => rw [← mix_dil]; exact Bent.remix I g ih

lemma le_bend : P ≤ bend P := fun _ _ h => Bent.seed h

lemma bend_le {Q : Pool W} (a : Acts Q) (m : Mixes Q) (h : P ≤ Q) : bend P ≤ Q := by
  intro A x hx
  change Bent P x at hx
  induction hx with
  | seed hx => exact h _ hx
  | act g _ ih => exact a g ih
  | remix I g _ ih => exact m I g ih

lemma Bent.ten {x : W A} (hx : Bent P x) (y : W B)
    (h : ∀ {A} {z}, z ∈ P A → Bent P (z ⊗ᵍ y)) : Bent P (x ⊗ᵍ y) := by
  induction hx with
  | seed hx => exact h hx
  | act g _ ih => simpa using Bent.act (g ⊠ᵍ F.id B) ih
  | @remix A I g x _ ih =>
    have k := Bent.remix I g (Bent.act (F.assoc _ _ _) ih)
    rw [Blocks.mix_ten] at k
    simpa using Bent.act (F.assoc _ _ _)⁻¹ᵍ k

lemma Bent.swap {x : W A} {y : W B} (h : Bent P (x ⊗ᵍ y)) :
    Bent P (y ⊗ᵍ x) := by simpa using Bent.act (F.swap _ _) h

lemma bend_stable (z : ∀ A, 0 ∈ P A)
    (t : ∀ {A B} {x y}, x ∈ P A → y ∈ P B → Bent P (x ⊗ᵍ y)) : Stable (bend P) where
  zero A := Bent.seed (z A)
  acts := bend_acts
  ten hx hy := Bent.ten hx _ (fun hx' => (Bent.ten hy _ (fun hy' => t hy' hx')).swap)

inductive Stacked (P : Pool W) : ∀ {A}, W A → Prop
  | seed {A : F} {x} : x ∈ P A → Stacked P x
  | make {A : F} (I : Slots) {x} : (∀ i, x i ∈ P A) → Stacked P (stack I x)

def stacked (P : Pool W) : Pool W := fun _ => {x | Stacked P x}

lemma stacked_scales [Conic W] (s : Scales P) : Scales (stacked P) := by
  intro A t x hx
  cases hx with
  | seed hx => exact Stacked.seed (s t hx)
  | make I hx => rw [← stack_dil]; exact Stacked.make I (fun i => s t (hx i))

lemma stack_ten_bent (h : Stable P) (I : Slots) {x} {y} (hx : ∀ i, x i ∈ P A)
    (hy : y ∈ P B) : Bent (stacked P) (stack I x ⊗ᵍ y) := by
  refine Acts.packet bend_acts (le_bend _ (Stacked.make I (fun i => h.ten (hx i) hy))) ?_
  exact packet_stack_ten I x y

lemma stable_step (h : Stable P) : Stable (bend (stacked P)) := by
  apply bend_stable (fun A => Stacked.seed (h.zero A))
  intro A B x y hx hy
  rcases hx with hw | ⟨I, hw⟩ <;> rcases hy with hz | ⟨J, hz⟩
  · exact Bent.seed (Stacked.seed (h.ten hw hz))
  · exact (stack_ten_bent h J hz hw).swap
  · exact stack_ten_bent h I hw hz
  · exact Acts.packet bend_acts (le_bend _ (Stacked.make (I.prod J)
      (fun ij => h.ten (hw ij.1) (hz ij.2)))) (packet_cross ..)

def climb (Ps : ℕ → Pool W) : Pool W := fun A => {x | ∃ n, x ∈ Ps n A}

lemma stacks_climb {Ps : ℕ → Pool W} (m : Monotone Ps)
    (h : ∀ n {A} (I : Slots) {x}, (∀ i, x i ∈ Ps n A) → stack I x ∈ climb Ps _) :
    Stacks (climb Ps) := by
  intro A I x hx
  choose n hn using hx
  exact h (univ.sup n) I (fun i => m (le_sup (f := n) (mem_univ i)) A (hn i))

omit [Lat W] [Copies F] [Blocks W] in
lemma acts_climb {Ps : ℕ → Pool W} (h : ∀ n, Acts (Ps n)) : Acts (climb Ps) := by
  rintro A B g x ⟨n, hx⟩
  exact ⟨n, h n g hx⟩

lemma mixes_climb {Ps : ℕ → Pool W} (h : ∀ n, Mixes (Ps n)) : Mixes (climb Ps) := by
  rintro A I g x ⟨n, hx⟩
  exact ⟨n, h n I g hx⟩

omit [Copies F] [Blocks W] in
lemma scales_climb [Conic W] {Ps : ℕ → Pool W} (h : ∀ n, Scales (Ps n)) :
    Scales (climb Ps) := by
  rintro A s x ⟨n, hx⟩
  exact ⟨n, h n s hx⟩

variable [Conic W]

/-- Closing under stacks within an ambient family admitting balanced growth. -/
theorem stack_pool {S Fine : Pool W}
    (zero : ∀ A, 0 ∈ S A) (ten : ∀ {A B} {x y}, x ∈ S A → y ∈ S B → x ⊗ᵍ y ∈ S _)
    (sc : Scales S) (le : S ≤ Fine) (act : Acts Fine) (mx : Mixes Fine)
    (grow : ∀ P, Stable P → S ≤ P → P ≤ Fine →
      ∀ {A} (I : Slots) {x}, (∀ i, x i ∈ P A) → stack I x ∈ Fine _) :
    ∃ P, S ≤ P ∧ P ≤ Fine ∧ Stable P ∧ Mixes P ∧ Scales P ∧ Stacks P := by
  let Ps : ℕ → Pool W := Nat.rec (bend S) (fun _ p => bend (stacked p))
  have mon : Monotone Ps := monotone_nat_of_le_succ (fun n _ _ h => Bent.seed (Stacked.seed h))
  have sl n : S ≤ Ps n := le_trans le_bend (mon (Nat.zero_le n))
  have st n : Stable (Ps n) := by
    induction n with
    | zero => exact bend_stable zero (fun hx hy => Bent.seed (ten hx hy))
    | succ n ih => exact stable_step ih
  have fl n : Ps n ≤ Fine := by
    induction n with
    | zero => exact bend_le act mx le
    | succ n ih =>
      change bend (stacked (Ps n)) ≤ Fine
      apply bend_le act mx
      intro A x hx
      cases hx with
      | seed hx => exact ih _ hx
      | make I hx => exact grow _ (st n) (sl n) ih I hx
  refine ⟨climb Ps, fun _ _ hx => ⟨0, sl 0 _ hx⟩, ?_, ?_,
    mixes_climb ?_, scales_climb ?_, stacks_climb mon ?_⟩
  · rintro A x ⟨n, hx⟩
    exact fl n _ hx
  · refine ⟨fun A => ⟨0, (st 0).zero A⟩, ?_, acts_climb (fun n => (st n).acts)⟩
    rintro A B x y ⟨n, hx⟩ ⟨m, hy⟩
    exact ⟨max n m, (st _).ten (mon (le_max_left ..) _ hx) (mon (le_max_right ..) _ hy)⟩
  · rintro (_|n) <;> exact bend_mixes
  · intro n
    induction n with
    | zero => exact bend_scales sc
    | succ n ih => exact bend_scales (stacked_scales ih)
  · exact fun n _ I _ hx => ⟨n+1, Bent.seed (Stacked.make I hx)⟩

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
