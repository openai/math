module
public import OAI.NumberTheory.HeckeWeil.Flats.StampSpec

/-!
# Stamp normalization

Split each supply edge into truly independent endpoints (even in
the presence of loops). Recover the stamp by summing against equality tests
on prescribed prefixes. As a result we have unconditional
locality of the vertex operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

/-- Logic inside a sign. -/
@[wire_rule] def check (P : Prop) : SignType := if P then 1 else 0

lemma check_yes {P : Prop} (h : P) : check P = 1 := ite_eq_left h
lemma check_no {P : Prop} (h : ¬P) : check P = 0 := ite_eq_right h

lemma check_ne {P : Prop} : check P ≠ 0 ↔ P := by simp [check]

lemma check_cast (P : Prop) [Decidable P] :
    (check P : ℚ) = if P then 1 else 0 := by by_cases h : P <;> simp [check, h]

lemma check_pair (P Q : Prop) : check P * check Q = check (P ∧ Q) := by
  by_cases h : P <;> simp [check, h]

lemma check_prod {I : Type} [Fintype I] (P : I → Prop) :
    ∏ i, check (P i) = check (∀ i, P i) := by
  by_cases h : ∀ i, P i
  · simp [check, h]
  obtain ⟨i, ni⟩ := not_forall.mp h
  rw [check_no h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (check_no ni)

@[oom_inline] abbrev Stack (A : Type) (w : ℕ) := A → Bool → Bits w

variable {D A : Type} {w b : ℕ}

@[wire_rule] def Tied (K : Key A w b) (Y : Stack A w) (a : A) : Prop :=
  ∀ i : Fin w, i.val < (K.width a).val → Y a false i = Y a true i

def double {K : Key A w b} (y : Load K) : Stack A w := fun a _ => pad y a

lemma double_inj (K : Key A w b) : Function.Injective (double (K := K)) := by
  intro y z h
  funext a i
  have eq := congrFun (congrFun (congrFun h a) false) ⟨i.val, by omega⟩
  simpa [double, pad, i.isLt] using eq

variable (M : Market)

@[wire_rule] def Trim (s : M.S) (K : Key M.A w b) (Y : Stack M.A w) : Prop :=
  ∀ a t, M.edge a t = s → ∀ i : Fin w, (K.width a).val ≤ i.val → Y a t i = false

lemma trim_double {K : Key M.A w b} (y : Load K) (s : M.S) : Trim M s K (double y) := by
  intro a t _ i le
  simp [double, pad, le]

lemma trim_range (K : Key M.A w b) (Y : Stack M.A w)
    (trim : ∀ s, Trim M s K Y) (tie : ∀ a, Tied K Y a) : ∃ y : Load K, double y = Y := by
  refine ⟨fun a i => Y a false ⟨i.val, by omega⟩, ?_⟩
  funext a t i
  unfold double pad
  split
  · cases t
    · rfl
    · exact tie a i ‹_›
  · exact (trim _ a t rfl i (by omega)).symm

@[wire_rule] def feed (s : M.S) (Y : Stack M.A w) (a : M.A) : Bits w :=
  if M.edge a false = s then Y a false
  else if M.edge a true = s then Y a true else fun _ => false

variable (r : Request M.S D) (F : Form M.S M.A r.width w b)

@[wire_rule] def demandAt (s : M.S) (x : Pins r.width) : Pins r.width :=
  fun i t => if r.edge i t = s then x i t else fun _ => false

/-- Local sign. Zero-fill outside site and check padding at site.
For a loop, both endpoints are here; use the `false` endpoint to feed
that supply input (at recovery, both agree by ties and padding). -/
def signet (s : M.S) (K : Key M.A w b) (x : Pins r.width) (Y : Stack M.A w) : SignType :=
  check (Trim M s K Y) *
    F.sign s K (demandAt M r s x) (fun a => feed M s Y a)

lemma signet_local (s : M.S) (K : Key M.A w b)
    {x x' : Pins r.width} {Y Y' : Stack M.A w}
    (hx : ∀ i t, r.edge i t = s → x i t = x' i t)
    (hy : ∀ a t, M.edge a t = s → Y a t = Y' a t) :
    signet M r F s K x Y = signet M r F s K x' Y' := by
  have ht : Trim M s K Y = Trim M s K Y' := by
    apply propext
    unfold Trim
    refine forall_congr' fun a => forall_congr' fun t => forall_congr' fun h => ?_
    rw [hy _ _ h]
  have hd : demandAt M r s x = demandAt M r s x' := by
    funext i t
    unfold demandAt
    split
    · exact hx _ _ ‹_›
    · rfl
  have hf : feed M s Y = feed M s Y' := by
    funext a
    unfold feed
    split_ifs <;> first | rfl | exact hy _ _ ‹_›
  unfold signet
  rw [ht, hd, hf]

@[oom_hint] def signetCost (w k : ℕ) :=
  2 ^ 20 * (k + (1 + Nat.card M.A) * (1 + w) * (1 + Nat.clog 2 w))

lemma signet_gates [Finite D] (s : M.S) {k : ℕ}
    (h : Gates (fun p : _ × _ × _ => F.sign s p.1 p.2.1 p.2.2) k) :
    Gates (fun p : _ × _ × _ => signet M r F s p.1 p.2.1 p.2.2) (signetCost M w k) := by
  unfold signet
  wire [h]
  oom

/-- Validity and signets. -/
def bare (K : Key M.A w b) (x : Pins r.width) (Y : Stack M.A w) :=
  check (F.valid K) * ∏ s, signet M r F s K x Y

/-- Close it up with ties. -/
def shut (K : Key M.A w b) (x : Pins r.width) (Y : Stack M.A w) :=
  bare M r F K x Y * check (∀ a, Tied K Y a)

def collect (x : Pins r.width) (K : Key M.A w b) : ℚ :=
  2 ^ K.exponent.val * ∑ Y, (shut M r F K x Y : ℚ)

variable [Fintype D] {N L H B : ℕ}
  (sound : Sound M r N L H B F)
include sound

lemma signet_double (s : M.S) {K} (v : F.valid K) (x : Pins r.width) (y : Load K) :
    signet M r F s K x (double y) = F.digit K x y s := by
  rw [signet, check_yes (trim_double M y s), one_mul]
  let z : Load K := fun a => if ∃ t, M.edge a t = s then y a else fun _ => false
  have feed_eq : (fun a => feed M s (double y) a) = pad z := by
    funext a i
    by_cases h : M.edge a false = s <;> by_cases j : M.edge a true = s <;>
      simp [feed, h, j, double, pad, z]
  rw [feed_eq]
  apply sound.locality s K v (demandAt M r s x) x z y
  · intro i t h; exact ite_eq_left h
  · intro a t h; exact ite_eq_left ⟨t, h⟩

/-- Nonzero contributions come only from doubled supplies.
There, signets recover site digits via stamp locality. -/
lemma collect_valid (x : Pins r.width) (K) (v : F.valid K) :
    collect M r F x K = F.ticket K x := by
  symm
  unfold Form.ticket collect
  congr 1
  apply Fintype.sum_of_injective double (double_inj K)
  · intro Y out
    suffices shut M r F K x Y = 0 by simp [this]
    by_contra nz
    simp only [shut, bare, signet, mul_ne_zero_iff, check_ne, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_true_left] at nz
    exact out (trim_range M K Y (fun s => (nz.1.2 s).1) nz.2)
  · intro y
    have tie : ∀ a, Tied K (double y) a := fun _ _ _ => rfl
    simp [shut, bare, check_yes tie, check_yes v,
      fun s => signet_double M r F sound s v x y, cast_sign_prod]

lemma collect_tests (x : Pins r.width) (t : Key M.A w b → ℚ) :
    ∑ K, collect M r F x K * t K = ∑ K : F.Choice, F.ticket K.val x * t K.val := by
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro K out
    have inv : ¬ F.valid K := fun h => out ⟨⟨K, h⟩, rfl⟩
    simp [collect, shut, bare, check_no inv]
  · intro K
    rw [collect_valid M r F sound x _ K.property]

lemma collect_total (x : Pins r.width) : ∑ K, collect M r F x K = ask x := by
  simpa [sound.total] using collect_tests M r F sound x (fun _ => 1)

lemma collect_balance (x : Pins r.width) :
    Balance L H (N * r.mass) (fun K => K.lo.val) (fun K => K.hi.val)
      (collect M r F x) :=
  (sound.balance x).transfer fun t =>
    collect_tests M r F sound x (fun K => t K.lo.val K.hi.val)

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
