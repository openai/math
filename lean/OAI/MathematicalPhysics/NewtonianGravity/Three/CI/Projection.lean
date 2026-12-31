module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CI.Spec

/-!
# Frozen-frequency filter: sequences and multiplicities

The shift-minus-frequency operators of `project` commute since the
frequency is frozen. We can decide on the fly which factor to
apply next. The count conditions in this file explain our choice of
the list of factors.

The `row` construction tracks a varying (non-frozen) yaw frequency
during filtering. It needs only a product rule.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CI

/-! ## Sequence transforms -/

namespace Projection

variable {R S : Type} [CommRing R] [CommRing S]

section
variable (w : ℤ → S)

theorem project_cons (a l s) :
    project w (a :: l) s = project w l (shift (w a) s) := rfl

theorem project_add (l s t) :
    project w l (s + t) = project w l s + project w l t := by
  induction l generalizing s t with
  | nil => rfl
  | cons a l ih =>
    have e : shift (w a) (s + t) = shift (w a) s + shift (w a) t :=
      funext fun _ => by
        simp only [shift, Pi.add_apply, mul_add]
        exact add_sub_add_comm ..
    rw [project_cons, e, ih]
    rfl

def projectZero (l : List ℤ) : (ℕ → S) →+ S :=
  AddMonoidHom.mk' (fun s => project w l s 0)
    (fun _ _ => congrFun (project_add ..) 0)

theorem project_perm {l l' : List ℤ} (h : l.Perm l') (s) :
    project w l s = project w l' s := by
  apply h.foldl_eq'
  intro _ _ _ _ _
  funext
  dsimp only [shift]
  ring

end

variable (A : R →+ R) (E : R →+* S) (d : R) (hat : S)

/-- Signal at order r with j powers of yaw error inserted, before
differentiating (hat frozen). -/
def row : ℕ → ℕ → R →+ S
  | 0, r => E.toAddMonoidHom.comp ((show AddMonoid.End R from A) ^ r)
  | j + 1, r =>
    (row j r).comp (.mulLeft d) -
    (AddMonoidHom.mulLeft hat).comp (row j r)

/-- Unroll the definition: observe the iterated derivative. -/
theorem row_zero (r g) :
    row A E d hat 0 r g = E (A^[r] g) := rfl

theorem row_succ (j r g) :
    row A E d hat (j + 1) r g =
      row A E d hat j r (d * g) - hat * row A E d hat j r g := rfl

theorem row_eval (j g) :
    row A E d hat j 0 g = (E d - hat) ^ j * E g := by
  induction j generalizing g with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ j ih =>
    rw [row_succ, ih, ih, map_mul, pow_succ]
    ring

private theorem row_scalar {c} (hc : ∀ x, A (c * x) = c * A x) (j r g) :
    row A E d hat j r (c * g) = E c * row A E d hat j r g := by
  induction j generalizing g with
  | zero =>
    induction r generalizing g with
    | zero => exact map_mul E c g
    | succ r ih =>
      change row A E d hat 0 r (A (c * g)) = _
      rw [hc, ih]
      rfl
  | succ j ih =>
    rw [row_succ, mul_left_comm d, ih, ih, mul_left_comm hat, ← mul_sub]
    rfl

private theorem row_next
    (hA : ∀ x, A (d * x) = d * A x + A d * x) (j : ℕ) (r g) :
    row A E d hat j (r + 1) g =
      row A E d hat j r (A g) + j • row A E d hat (j - 1) r (A d * g) := by
  induction j generalizing g with
  | zero => rw [zero_smul, add_zero]; rfl
  | succ j ih =>
    have hj (x : R) :
        j • row A E d hat j r x =
          j • (row A E d hat (j - 1) r (d * x) - hat * row A E d hat (j - 1) r x) := by
      cases j
      · rw [zero_smul, zero_smul]
      · rfl
    rw [row_succ, ih, ih, hA, map_add, mul_left_comm (A d), row_succ, succ_nsmul,
      Nat.add_sub_cancel, hj]
    ring

/-- Protocol used in filter cancellation. `test l j g` should run the
remaining list l and take a single datum (e.g. modulo tolerated errors).
One step advances a derivative or multiplies by a frozen frequency.
The identity includes two corrections, for differentiating d and for
differing actual vs estimated frequency. -/
structure Probe (A : R →+ R) (d : R) (phase : ℤ → R)
    (O : Type) [AddCommGroup O] where
  test : List ℤ → ℕ → R →+ O
  perm {l l'} : l.Perm l' → test l = test l'
  step (a l) (j : ℕ) (g) : test (a :: l) j g =
    test l j (A g - phase a * d * g) +
    j • test l (j - 1) (A d * g) +
    test l (j + 1) (phase a * g)

def seqRow (j : ℕ) : R →+ (ℕ → S) :=
  AddMonoidHom.mk' (fun g r => row A E d hat j r g)
    (fun _ _ => funext fun _ => map_add _ _ _)

private theorem seqRow_step
    (hA : ∀ x, A (d * x) = d * A x + A d * x)
    {c} (hc : ∀ x, A (c * x) = c * A x) (j : ℕ) (g) :
    shift (E c * hat) (seqRow A E d hat j g) =
      seqRow A E d hat j (A g - c * d * g) +
      j • seqRow A E d hat (j - 1) (A d * g) +
      seqRow A E d hat (j + 1) (c * g) := by
  funext r
  let b := row A E d hat
  change b j (r + 1) g - E c * hat * b j r g =
    b j r (A g - c * d * g) + j • b (j - 1) r (A d * g) + b (j + 1) r (c * g)
  dsimp only [b]
  rw [row_next _ _ _ _ hA, map_sub, row_succ, mul_left_comm d, mul_assoc c,
    row_scalar _ _ _ _ hc _ _ g]
  ring

variable (phase : ℤ → R)
  (hA : ∀ x, A (d * x) = d * A x + A d * x)
  (hc : ∀ a x, A (phase a * x) = phase a * A x)
  {O : Type} [AddCommGroup O] (π : S →+ O)

/-- Build a probe, reading the projection through any additive map π. -/
def buildProbe (hA : ∀ x, A (d * x) = d * A x + A d * x)
    (hc : ∀ a x, A (phase a * x) = phase a * A x) (π : S →+ O) :
    Probe A d phase O where
  test l j := (π.comp (projectZero (fun a => E (phase a) * hat) l)).comp
    (seqRow A E d hat j)
  perm h := by
    funext
    exact AddMonoidHom.ext fun _ =>
      congrArg π (congrFun (project_perm _ h _) 0)
  step a l j g := by
    let f := π.comp (projectZero (fun z => E (phase z) * hat) l)
    change f (shift (E (phase a) * hat) (seqRow A E d hat j g)) = _
    rw [seqRow_step _ _ _ _ hA (hc a), map_add, map_add, map_nsmul]
    rfl

theorem buildProbe_order_zero (l g) :
    (buildProbe A E d hat phase hA hc π).test l 0 g =
      π (project (fun a => E (phase a) * hat) l (fun r => E (A^[r] g)) 0) :=
  rfl

theorem buildProbe_nil (j g) :
    (buildProbe A E d hat phase hA hc π).test [] j g =
      π ((E d - hat) ^ j * E g) :=
  congrArg π (row_eval ..)

end Projection

/-! ## Counts -/

variable {m ℓ : ℕ}

theorem levels_count (t : ℕ) (b : ℤ) :
    (levels t).count b = t - max 3 (b.natAbs + 1) := by
  induction t with
  | zero => simp [levels]
  | succ t ih =>
    rw [levels, List.count_append, ih]
    split
    · rw [(Finset.nodup_toList _).count]
      simp only [Finset.mem_toList, Finset.mem_Ioo]
      split <;> omega
    · rw [List.count_nil]
      omega

theorem levels_length {t : ℕ} (ht : 3 ≤ t) :
    (levels t).length + 4 = (t - 1) ^ 2 := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [levels, ite_eq_left ht, List.length_append, Finset.length_toList, Int.card_Ioo,
      Nat.add_sub_cancel]
    have h : t ^ 2 + 1 = (t - 1) ^ 2 + 2 * t := by
      obtain _ | t := t
      · omega
      rw [Nat.add_sub_cancel]
      ring
    omega

theorem polar_count (m ℓ : ℕ) (b : ℤ) :
    (polar m ℓ).count b =
      target m ℓ - max 3 (b.natAbs + 1) -
        (if (m : ℤ) = b then 1 else 0) - (if 0 = b then 1 else 0) := by
  rw [polar, List.count_erase, List.count_erase, levels_count]
  simp

theorem polar_count_target (hm : 2 ≤ m) :
    (polar m ℓ).count (m : ℤ) = ℓ := by
  rw [polar_count, target, ite_eq_left rfl, ite_eq_right (by omega)]
  omega

theorem polar_length {D : Dim} (hm : 2 ≤ m) (h : m + ℓ ≤ D.maxMoment + 1) :
    (polar m ℓ).length < D.rmax := by
  have ht : 4 ≤ target m ℓ := by unfold target; omega
  have hn : (m : ℤ) ∈ levels (target m ℓ) := by
    rw [← List.count_pos_iff, levels_count, target]
    omega
  have hz : 0 ∈ (levels (target m ℓ)).erase (m : ℤ) := by
    rw [← List.count_pos_iff, List.count_erase, levels_count,
      ite_eq_right (by rw [beq_iff_eq]; omega)]
    omega
  rw [polar, List.length_erase_of_mem hz, List.length_erase_of_mem hn, Dim.rmax]
  have le : target m ℓ - 1 ≤ D.maxMoment + 2 := by unfold target; omega
  have e := levels_length (show 3 ≤ target m ℓ by omega)
  have b := Nat.pow_le_pow_left le 2
  rw [show (D.maxMoment + 2) ^ 2 = D.maxMoment ^ 2 + 4 * D.maxMoment + 4 by ring] at b
  omega

namespace Projection

/-- To discard a signal path, we can take out one rejector of its
current yaw charge b per step. We need enough copies to raise weight
w (true order k plus yaw-error order) to T, and to be able to
continue after any interaction that changes b.

By the charge rule $|b| < k$, after an interaction changing charge,
the new k is at least $|b_{new}|+2$. The new w is also strictly larger
than before.

If k is close enough to T (any interaction brings k up to T),
drop the requirement about charge changes. -/
structure Reservation (T : ℕ) (l : List ℤ) (k w : ℕ) (b : ℤ) : Prop where
  now : T ≤ w + l.count b
  next : k + 3 < T → ∀ z : ℤ,
    T ≤ max (z.natAbs + 2) (w + 1) + l.count z

namespace Reservation

variable {T k w : ℕ} {l : List ℤ} {b : ℤ}

theorem late (hk : T ≤ k + 3) (h : T ≤ w + l.count b) :
    Reservation T l k w b :=
  ⟨h, fun h => (not_lt.mpr hk h).elim⟩

/-- Choose which factor to process next. -/
theorem take (h : Reservation T l k w b) (hw : w < T) :
    ∃ r, l.Perm (b :: r) ∧ Reservation T (b :: r) k w b := by
  have hp := h.now
  have hb := List.perm_cons_erase (List.count_pos_iff.mp
    (show 0 < l.count b by omega))
  exact ⟨_, hb, hb.count_eq b ▸ hp,
    fun hk z => hb.count_eq z ▸ h.next hk z⟩

variable (h : Reservation T (b :: l) k w b)
include h in
theorem same {k' w' : ℕ} (hk : k ≤ k') (hw : w < w') :
    Reservation T l k' w' b := by
  have h0 := h.now
  rw [List.count_cons, ite_eq_left (beq_iff_eq.mpr rfl)] at h0
  refine ⟨by omega, fun hh z => ?_⟩
  by_cases he : b = z
  · subst z; omega
  have h1 := h.next (by omega) z
  rw [List.count_cons, ite_eq_right (by rwa [beq_iff_eq])] at h1
  omega

include h in
theorem turn {k' w' : ℕ} {b' : ℤ}
    (hk : k + 3 ≤ k') (hw : w < w') (hkw : k' ≤ w') (hb : b'.natAbs + 2 ≤ k') :
    Reservation T l k' w' b' := by
  have s := h.same (by omega : k ≤ k') hw
  by_cases he : b = b'
  · exact he ▸ s
  refine ⟨?_, s.next⟩
  by_cases ht : k + 3 < T
  · have h1 := h.next ht b'
    rw [List.count_cons, ite_eq_right (by rwa [beq_iff_eq])] at h1
    omega
  · omega

private theorem at_polar (hm : 2 ≤ m) (hk : 3 ≤ k) (z : ℤ) :
    target m ℓ ≤ max (z.natAbs + 2) (k + 1) + (polar m ℓ).count z := by
  rw [polar_count]
  split_ifs <;> omega

theorem start (hm : 2 ≤ m) (hk : 3 ≤ k) (hb : b.natAbs < k)
    (he : k = m + 1 → b ≠ m) (hz : k = 3 → b ≠ 0) :
    Reservation (target m ℓ) (polar m ℓ) k k b := by
  refine ⟨?_, fun _ => at_polar hm hk⟩
  rw [polar_count]
  split_ifs <;> omega

end Reservation

/-! ## Abstract cancellation

`q` is a small coupling parameter; `B` means bounded; `C b` means
bounded and of pure charge b. The signal in row j from $q^k$ times
a bounded amplitude has weight $k+2j$ (`w`). Even when differentiating
the frequency, losing two units of weight, we gain at least three from
the interaction. We work modulo weight T (target).
-/

variable {R O : Type} [CommRing R] [AddCommGroup O]

/-- Sum of scattered modes: an interaction changes the charge by h,
$|h|$ strictly less than the gain in order k. -/
inductive Scatter (T : ℕ) (B : R → Prop) (C : ℤ → R → Prop)
    (q : R) (b : ℤ) : R → Prop
  | zero : Scatter T B C q b 0
  | add {x y} : Scatter T B C q b x → Scatter T B C q b y →
      Scatter T B C q b (x + y)
  | low {k : ℕ} {h : ℤ} {g} : 3 ≤ k → h.natAbs < k → C (b + h) g →
      Scatter T B C q b (q ^ k * g)
  | high {k : ℕ} {g} : 3 ≤ k → T ≤ k → B g →
      Scatter T B C q b (q ^ k * g)

/-- After the spectrum-finding cancellations, the target mode is simply
propagated or multiplied by an eigenvalue difference at each step. -/
def finish (V : R → R) (d : R) (phase : ℤ → R) (b : ℤ) : List ℤ → R → R
  | [], g => g
  | a :: l, g =>
    finish V d phase b l (if a = b then V g else (phase b - phase a) * d * g)

variable {A : R →+ R} {d : R} {phase : ℤ → R}

/-- Hypotheses for cancellation. In particular:
* `A` is the drift derivative. On mode b it acts in leading order by
  multiplication with the (varying) yaw frequency d times `phase b`.
* The next-order effect is propagation, preserving charge. Here `V`
  includes the varying propagation speed.
* Remaining interactions are scattered, starting at order 3.
* Similarly `A d` is scattered.
* Differentiating a bounded signal just costs bounded amounts after
  accounting for these effects.

Think of the CI germ ring: the small parameter q is a Casimir;
terms at high order in q can be discarded. The probe is evaluated
with the frozen estimate of d accurate to order 2, giving `cut`.
-/
structure Controlled (T : ℕ) (B : R → Prop) (C : ℤ → R → Prop) (q : R)
    (V : R → R) (p : Probe A d phase O) : Prop where
  cut {g k j} : B g → T ≤ k + 2 * j → p.test [] j (q ^ k * g) = 0
  bound {b g} : C b g → B g
  mul {g h} : B g → B h → B (g * h)
  mul_mode {a b g h} : C a g → C b h → C (a + b) (g * h)
  casimir (k : ℕ) (g) : A (q ^ k * g) = q ^ k * A g
  residual {g} : B g → ∀ a, B (A g - phase a * d * g)
  phase_mode (a) : C 0 (phase a)
  eigen_mode (b a) : C 0 ((phase b - phase a) * d)
  propagate {b g} : C b g → C b (V g)
  propagate_err {b g} : C b g →
    Scatter T B C q b (A g - phase b * d * g - q * V g)
  frequency : Scatter T B C q 0 (A d)

variable {T : ℕ} {B : R → Prop} {C : ℤ → R → Prop} {q : R} {V : R → R}
  {p : Probe A d phase O}

namespace Controlled

variable (s : Controlled T B C q V p)
include s

private theorem by_zero_mode {b g t} (ht : C 0 t) (hg : C b g) :
    C b (t * g) := zero_add b ▸ s.mul_mode ht hg

private theorem step (a l j k g) :
    p.test (a :: l) j (q ^ k * g) =
      p.test l j (q ^ k * (A g - phase a * d * g)) +
      j • p.test l (j - 1) (q ^ k * (A d * g)) +
      p.test l (j + 1) (q ^ k * (phase a * g)) := by
  rw [p.step, s.casimir, mul_sub]
  simp only [mul_left_comm _ (q ^ k)]

private theorem frequency_mode {b g} (hg : C b g) :
    Scatter T B C q b (A d * g) := by
  have hs := s.frequency
  generalize A d = f at hs ⊢
  induction hs with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih ik => rw [add_mul]; exact .add ih ik
  | @low k h t hk hh ht =>
    rw [mul_assoc]
    refine .low hk hh ?_
    rw [zero_add] at ht
    rw [add_comm]
    exact s.mul_mode ht hg
  | high hk hT ht => rw [mul_assoc]; exact .high hk hT (s.mul ht (s.bound hg))

/-- Discard high-weight paths. Even when differentiating d drops
a power of yaw error, this is paid for by the order ≥3 of A d. -/
theorem high (l : List ℤ) (k j : ℕ) (hw : T ≤ k + 2 * j) {g} (hg : B g) :
    p.test l j (q ^ k * g) = 0 := by
  induction l generalizing k j g with
  | nil => exact s.cut hg hw
  | cons a l ih =>
    rw [s.step, ih k j hw (s.residual hg a), ih k (j + 1) (by omega)
      (s.mul (s.bound (s.phase_mode a)) hg), add_zero, zero_add]
    suffices p.test l (j - 1) (q ^ k * (A d * g)) = 0 by rw [this, smul_zero]
    have hs := s.frequency
    generalize A d = f at hs ⊢
    induction hs with
    | zero => rw [zero_mul, mul_zero, map_zero]
    | add _ _ h h' => rw [add_mul, mul_add, map_add, h, h', add_zero]
    | low hk _ ht =>
      rw [mul_assoc _ _ g, ← mul_assoc, ← pow_add]
      exact ih _ _ (by omega) (s.mul (s.bound ht) hg)
    | high hk _ ht =>
      rw [mul_assoc _ _ g, ← mul_assoc, ← pow_add]
      exact ih _ _ (by omega) (s.mul ht hg)

private theorem low_aux (n : ℕ) (l : List ℤ) (hl : l.length ≤ n)
    (k j : ℕ) {b g} (hg : C b g) (hb : b.natAbs < k)
    (h : Reservation T l k (k + 2 * j) b) :
    p.test l j (q ^ k * g) = 0 := by
  induction n generalizing l k j b g with
  | zero =>
    have : l = [] := by simpa using hl
    subst l
    exact s.cut (s.bound hg) (by simpa using h.now)
  | succ n ih =>
    by_cases hw : T ≤ k + 2 * j
    · exact s.high l k j hw (s.bound hg)
    -- To discard a mode, always choose (and apply by permutation)
    -- a filter root matching its current charge.
    obtain ⟨r, e, hr⟩ := h.take (by omega)
    rw [e.length_eq] at hl
    have len : r.length ≤ n := Nat.le_of_succ_le_succ hl
    -- All scattered charges still have reservation, so we may
    -- ignore the frequency variation and the propagation error.
    have noise (i : ℕ) (hi : j - 1 ≤ i) {t} (ht : Scatter T B C q b t) :
        p.test r i (q ^ k * t) = 0 := by
      induction ht with
      | zero => rw [mul_zero, map_zero]
      | add _ _ h h' => rw [mul_add, map_add, h, h', add_zero]
      | @low k' h t hk hh ht =>
        rw [← mul_assoc, ← pow_add]
        have age : (b + h).natAbs + 2 ≤ k + k' := by
          have := Int.natAbs_add_le b h
          omega
        exact ih _ len _ _ ht (by omega) (hr.turn (by omega) (by omega) (by omega) age)
      | high _ hk ht =>
        rw [← mul_assoc, ← pow_add]
        exact s.high _ _ _ (by omega) ht
    rw [p.perm e, s.step, noise _ le_rfl (s.frequency_mode hg),
      ih _ len k (j + 1) (s.by_zero_mode (s.phase_mode b) hg) hb (hr.same le_rfl (by omega)),
      smul_zero, add_zero, add_zero]
    have hp := ih _ len (k + 1) j (s.propagate hg) (by omega) (hr.same (by omega) (by omega))
    have hv := noise j (by omega) (s.propagate_err hg)
    rw [mul_sub, map_sub, ← mul_assoc _ q, ← pow_succ, hp, sub_zero] at hv
    exact hv

/-- Discard with sufficient reservation. -/
theorem low (l : List ℤ) (k j : ℕ) {b g} (hg : C b g) (hb : b.natAbs < k)
    (h : Reservation T l k (k + 2 * j) b) :
    p.test l j (q ^ k * g) = 0 :=
  s.low_aux _ _ le_rfl k j hg hb h

/-- Exactly one surviving branch at the retained order. Only needed
when trying to pick up one of the first three propagation orders:
k has to be within 3 of T.
-/
theorem lead (l : List ℤ) (k : ℕ) {b g} (hg : C b g) (hb : b.natAbs < k)
    (h : k + l.count b + 1 = T) (hk : T ≤ k + 3) :
    p.test l 0 (q ^ k * g) = p.test [] 0 (q ^ (T - 1) * finish V d phase b l g) := by
  induction l generalizing k g with
  | nil =>
    rw [List.count_nil] at h
    rw [finish, show T - 1 = k by omega]
  | cons a l ih =>
    rw [List.count_cons] at h
    simp only [beq_iff_eq] at h
    rw [s.step, zero_smul, add_zero, s.low l k 1 (s.by_zero_mode (s.phase_mode a) hg) hb
      (.late hk (by split at h <;> omega)), add_zero]
    have err := s.propagate_err hg
    have hv : p.test l 0 (q ^ k * (A g - phase b * d * g - q * V g)) = 0 := by
      generalize A g - phase b * d * g - q * V g = z at err ⊢
      induction err with
      | zero => rw [mul_zero, map_zero]
      | add _ _ h h' => rw [mul_add, map_add, h, h', add_zero]
      | low ht _ hb => rw [← mul_assoc, ← pow_add]; exact s.high _ _ _ (by omega) (s.bound hb)
      | high ht _ hb => rw [← mul_assoc, ← pow_add]; exact s.high _ _ _ (by omega) hb
    rw [mul_sub, map_sub, ← mul_assoc _ q, ← pow_succ, sub_eq_zero] at hv
    by_cases he : a = b
    · rw [finish, ite_eq_left he, he, hv]
      rw [ite_eq_left he] at h
      exact ih _ (s.propagate hg) (by omega) (by omega) (by omega)
    · rw [ite_eq_right he] at h
      rw [show A g - phase a * d * g =
          (A g - phase b * d * g) + (phase b - phase a) * d * g by
            rw [sub_mul, sub_mul, ← add_sub_assoc, sub_add_cancel],
        mul_add, map_add, hv,
        s.low l (k + 1) 0 (s.propagate hg) (by omega)
          (.late (by omega) (by omega)), zero_add, finish, ite_eq_right he]
      exact ih _ (s.by_zero_mode (s.eigen_mode b a) hg) hb (by omega) hk

end Controlled
end Projection
end OAI.MathematicalPhysics.NewtonianGravity.Three.CI
