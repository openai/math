module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonDefs
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Growth bounds and indexed contexts

Elementary polynomial/rate calculus, consequences of the computational
definitions, and the `Each` notation for uniform indexed access.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter

universe u
variable {α : Type u} {β γ : Type*} {m : Mode}

/-! ### Bit length -/

theorem size_le_self (a : ℕ) : a.size ≤ a :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem size_add (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ, mul_two]
  exact Nat.add_lt_add (Nat.size_le.mp (le_max_left ..))
    (Nat.size_le.mp (le_max_right ..))

theorem size_mul (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem size_pow (a b : ℕ) : (a ^ b).size ≤ a.size * b + 1 := by
  apply Nat.size_le.mpr
  have := Nat.pow_le_pow_left (Nat.lt_size_self a).le b
  rw [← pow_mul] at this
  exact lt_of_le_of_lt this (Nat.size_le.mp (le_of_eq Nat.size_pow))

theorem two_pow_size_le (a : ℕ) : 2 ^ a.size ≤ 2 * a + 1 := by
  cases h : a.size with
  | zero =>
    rw [pow_zero]
    exact Nat.succ_pos _
  | succ n =>
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ (Nat.lt_size.mp (by rw [h]; exact Nat.lt_succ_self _))).trans
      (Nat.le_succ _)

/-! ### Polynomial and polylogarithmic -/

variable {l : Filter α} {n f g : α → ℕ}

/-- Polynomial in bit length. -/
abbrev Polylog (l : Filter α) (n : α → ℕ) := IsPoly l (fun a => (n a).size)

theorem IsPoly.size (h : IsPoly l n f) : IsPoly l n (fun a => (f a).size) :=
  h.mono (Eventually.of_forall fun _ => size_le_self _)

theorem IsPoly.base (k : ℕ) : IsPoly l n (fun a => (n a + 2)^k) :=
  ⟨k, Eventually.of_forall fun _ => le_rfl⟩

theorem IsPoly.size_polylog (h : IsPoly l n f) : Polylog l n (fun a => (f a).size) := by
  obtain ⟨k, hk⟩ := h
  have hb : Polylog l n (fun a => (n a + 2).size) := by
    apply ((IsPoly.self.max (IsPoly.const (Nat.size 2))).add (IsPoly.const 1)).mono
    exact Eventually.of_forall fun _ => size_add _ _
  exact ((hb.mul (IsPoly.const k)).add (IsPoly.const 1)).mono
    (hk.mono fun _ ha => (Nat.size_le_size ha).trans (size_pow ..))

theorem Polylog.poly (h : Polylog l n f) : IsPoly l n f :=
  IsPoly.self.size.trans h

theorem IsPoly.polylog_trans (h : IsPoly l n f) (h' : Polylog l f g) : Polylog l n g :=
  h.size_polylog.trans h'

/-! ### Rates -/

namespace RateBound

variable {r s : ℝ}

theorem mono (h : RateBound l n r f) (hle : ∀ᶠ a in l, g a ≤ f a) : RateBound l n r g := by
  intro ε he
  obtain ⟨k, hk⟩ := h ε he
  exact ⟨k, (hk.and hle).mono fun _ h => (Nat.cast_le.mpr h.2).trans h.1⟩

theorem of_le (h : RateBound l n r f) (hle : r ≤ s) : RateBound l n s f := by
  intro ε he
  obtain ⟨k, hk⟩ := h ε he
  exact ⟨k, hk.mono fun _ h => h.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (add_le_add_left hle _) (Nat.cast_nonneg _)) _)⟩

theorem pull (h : RateBound l n r f) {l' : Filter β} {p : β → α} (hp : Tendsto p l' l) :
    RateBound l' (fun b => n (p b)) r (fun b => f (p b)) := by
  intro ε he
  obtain ⟨k, hk⟩ := h ε he
  exact ⟨k, hp.eventually hk⟩

theorem self : RateBound l n 1 n := by
  intro ε he
  refine ⟨0, Eventually.of_forall fun a => ?_⟩
  rw [add_zero, add_mul, one_mul]
  exact le_add_of_nonneg_right (mul_nonneg he.le (Nat.cast_nonneg _))

theorem const (k : ℕ) : RateBound l n 0 (fun _ => k) := by
  intro ε he
  rw [zero_add]
  exact ⟨k, Eventually.of_forall fun _ => le_add_of_nonneg_left (by positivity)⟩

theorem add (h : RateBound l n r f) (h' : RateBound l n s g) :
    RateBound l n (r+s) (fun a => f a + g a) := by
  intro ε he
  obtain ⟨k, hk⟩ := h (ε/2) (half_pos he)
  obtain ⟨i, hi⟩ := h' (ε/2) (half_pos he)
  refine ⟨k+i, (hk.and hi).mono fun a h => ?_⟩
  rw [Nat.cast_add, ← add_halves ε, add_add_add_comm r, add_mul,
    add_add_add_comm (_ * _) _ k]
  exact add_le_add h.1 h.2

theorem add_zero (h : RateBound l n r f) (h' : RateBound l n 0 g) :
    RateBound l n r (fun a => f a + g a) := by
  simpa only [_root_.add_zero] using h.add h'

theorem maximum (h : RateBound l n r f) (h' : RateBound l n r g) :
    RateBound l n r (fun a => max (f a) (g a)) := by
  intro ε he
  obtain ⟨k, hk⟩ := h ε he
  obtain ⟨i, hi⟩ := h' ε he
  refine ⟨max k i, (hk.and hi).mono fun a h => ?_⟩
  rw [Nat.cast_max]
  exact max_le (h.1.trans (add_le_add_right (le_max_left ..) _))
    (h.2.trans (add_le_add_right (le_max_right ..) _))

theorem nsmul (h : RateBound l n r f) (k : ℕ) : RateBound l n (k*r) (fun a => k * f a) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact const 0
  | succ k ih =>
    simp only [Nat.cast_succ, add_mul, one_mul]
    exact ih.add h

theorem trans (h : RateBound l n r f) (h' : RateBound l f s g) (hs : 0 ≤ s) :
    RateBound l n (s*r) g := by
  intro ε he
  have hc : Tendsto (fun δ : ℝ => (s+δ)*(r+δ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (s*r)) := by
    rw [show s*r = (s+0)*(r+0) by simp only [_root_.add_zero]]
    exact
      (((continuous_const (y := s)).add continuous_id').mul
        ((continuous_const (y := r)).add continuous_id')).continuousWithinAt
  obtain ⟨δ, hδ, hδ'⟩ := ((eventually_mem_nhdsWithin).and
    (hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)))).exists
  obtain ⟨k, hk⟩ := h δ hδ
  obtain ⟨i, hi⟩ := h' δ hδ
  refine ⟨(s+δ)*k+i, (hk.and hi).mono fun a h => ?_⟩
  refine h.2.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h.1
    (add_nonneg hs (le_of_lt hδ))) _).trans ?_)
  rw [mul_add, ← mul_assoc, add_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hδ'.le (Nat.cast_nonneg _)) _

theorem linear (h : RateBound l n r f) :
    ∃ i j : ℕ, ∀ᶠ a in l, f a ≤ i * n a + j := by
  obtain ⟨k, hk⟩ := h 1 one_pos
  obtain ⟨i, hi⟩ := exists_nat_gt (r+1)
  obtain ⟨j, hj⟩ := exists_nat_gt k
  refine ⟨i, j, hk.mono fun _ h => (Nat.cast_le (α := ℝ)).mp (h.trans ?_)⟩
  rw [Nat.cast_add, Nat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hi.le (Nat.cast_nonneg _)) hj.le

theorem poly (h : RateBound l n r f) : IsPoly l n f := by
  obtain ⟨i, j, hj⟩ := h.linear
  exact (((IsPoly.const _).mul IsPoly.self).add (IsPoly.const _)).mono hj

end RateBound

theorem Polylog.rate (h : Polylog l n f) : RateBound l n 0 f := by
  obtain ⟨k, hk⟩ := h
  intro ε he
  obtain ⟨w, hw⟩ := eventually_atTop.mp
    ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k one_lt_two).bound
      (show 0 < ε/8 by positivity))
  rw [zero_add]
  refine ⟨max (↑(w^k : ℕ)) (ε/2), hk.mono fun a h => ?_⟩
  apply (Nat.cast_le.mpr h).trans
  by_cases ha : w ≤ (n a).size+2
  · have hs : (2:ℝ)^(n a).size ≤ 2*(n a:ℝ)+1 := by
      exact_mod_cast two_pow_size_le (n a)
    have ht := hw _ ha
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      pow_add] at ht
    rw [Nat.cast_pow]
    apply ht.trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs
      (by positivity)) (by positivity)).trans
    rw [show ε/8*((2*(n a:ℝ)+1)*2^2) = ε*n a + ε/2 by ring]
    exact add_le_add_right (le_max_right ..) _
  · apply (Nat.cast_le.mpr (Nat.pow_le_pow_left (Nat.le_of_not_ge ha) k)).trans
    apply (le_max_left _ _).trans
    exact le_add_of_nonneg_left (by positivity)

/-! ### Circuit bounds -/

theorem Quick.poly {q : ℕ → ℕ → ℕ → ℕ} (hq : Quick q) {a b c : α → ℕ}
    (ha : IsPoly l n a) (hb : IsPoly l n b) (hc : IsPoly l n c) :
    IsPoly l n (fun x => q (a x) (b x) (c x)) := by
  induction hq with
  | n => exact ha
  | i => exact hb
  | j => exact hc
  | const => exact IsPoly.const _
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | sub _ _ ih₁ _ => exact ih₁.mono (Eventually.of_forall fun _ => Nat.sub_le ..)
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | div _ _ ih₁ _ => exact ih₁.mono (Eventually.of_forall fun _ => Nat.div_le_self ..)
  | size _ ih => exact ih.size
  | cut _ _ _ ih₂ =>
    apply ih₂.mono (Eventually.of_forall fun _ => ?_)
    dsimp only
    split
    · exact Nat.lt_size.mp ‹_›
    · exact Nat.zero_le _

theorem Uniform.poly {F : ℕ → Circuit} (h : Uniform F) :
    IsPoly ⊤ id (fun k => (F k).width) :=
  h.width.poly IsPoly.self (IsPoly.const 0) (IsPoly.const 0)

theorem Circuit.eval_high (c : Circuit) {j : ℕ} (h : c.width ≤ j) (x : ℕ → Bool) (d : ℕ) :
    c.eval x d j = false := by cases d <;> rw [Circuit.eval, ite_eq_right (not_lt.mpr h)]

/-! ### Elementary consequences -/

variable {C : Ctx α}

namespace Runs

variable [Encode β] {x y : α → β}

theorem encode (h : Runs m C x) : Runs m C (fun a => code (x a)) := h

theorem of_encode (h : Runs m C (fun a => code (x a))) : Runs m C x := h

theorem small (h : Runs m C x) : C.Small x := by
  cases m with
  | nc =>
    rw [Runs, Computes] at h
    obtain ⟨F, hF, hx⟩ := h
    apply (hF.poly.pull (show Tendsto C.n C.l ⊤ from tendsto_top)).mono
    exact hx.mono fun a ha =>
      Nat.size_le.mpr (Nat.lt_pow_two_of_testBit _ fun i hi =>
        (congrFun ha.symm i).trans ((F _).eval_high hi _ _))
  | rate =>
    rw [Runs, Computes] at h
    obtain ⟨_, k, _, _, _, hk⟩ := h
    exact ⟨k, hk.mono fun _ ha => ha.1⟩

/-- Transport along a map preserving sizes and operands. -/
theorem reindex (h : Runs m C x) {D : Ctx γ} {p : γ → α} {z : γ → β}
    (hp : Tendsto p D.l C.l)
    (hn : ∀ᶠ a in D.l, C.n (p a) = D.n a)
    (hi : ∀ᶠ a in D.l, C.inp (p a) = D.inp a)
    (hz : ∀ᶠ a in D.l, x (p a) = z a) :
    Runs m D z := by
  cases m with
  | nc =>
    rw [Runs, Computes] at h ⊢
    obtain ⟨F, hF, hx⟩ := h
    refine ⟨F, hF, ?_⟩
    filter_upwards [hp.eventually hx, hn, hi, hz] with a hx' hn' hi' hz'
    rw [← hn', ← hi', ← hz']
    exact hx'

  | rate =>
    rw [Runs, Computes] at h ⊢
    obtain ⟨M, k, j, w, hw, hx⟩ := h
    refine ⟨M, k, j, w ∘ p, ?_, ?_⟩
    · intro ε he
      obtain ⟨k', hk⟩ := hw ε he
      refine ⟨k', ?_⟩
      filter_upwards [hp.eventually hk, hn] with a hk' hn'
      rw [← hn']
      exact hk'
    · filter_upwards [hp.eventually hx, hn, hi, hz] with a hx' hn' hi' hz'
      rw [← hn', ← hi', ← hz']
      exact hx'

theorem congr (h : Runs m C x) (he : ∀ᶠ a in C.l, x a = y a) : Runs m C y :=
  h.reindex tendsto_id (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => rfl) he

theorem pull (h : Runs m C x) (p : γ → α) : Runs m (C.pull p) (fun b => x (p b)) :=
  h.reindex tendsto_comap (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

theorem on (h : Runs m C x) (s : Set α) : Runs m (C.on s) x :=
  h.reindex (tendsto_id.mono_left inf_le_left) (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

theorem rate_mono {r s : ℝ} (h : Runs (.rate r) C x) (hrs : r ≤ s) : Runs (.rate s) C x := by
  rw [Runs, Computes] at h ⊢
  obtain ⟨M, k, j, w, hw, hx⟩ := h
  exact ⟨M, k, j, w, hw.of_le (max_le_max le_rfl hrs), hx⟩

end Runs

/-! ### Context extension -/

theorem Ext.poly {D : Ctx β} {p : β → α} (e : Ext C D p) (h : C.Poly f) :
    D.Poly (fun b => f (p b)) := by
  have h' := h.pull e.tendsto
  rw [funext e.n] at h'
  exact h'

namespace Ctx
variable (C : Ctx α)

theorem eventually_on {s : Set α} {p : α → Prop} :
    (∀ᶠ a in (C.on s).l, p a) ↔ ∀ᶠ a in C.l, a ∈ s → p a :=
  eventually_inf_principal

theorem mem_on {s : Set α} : ∀ᶠ a in (C.on s).l, a ∈ s :=
  C.eventually_on.mpr (Eventually.of_forall fun _ => id)

/-- Fiber of the current context over a relation; new point not supplied. -/
def fiber (r : α → β → Prop) : Ctx (α × β) :=
  (C.pull Prod.fst).on {p | r p.1 p.2}

theorem eventually_fiber {r : α → β → Prop} {p : α × β → Prop} :
    (∀ᶠ a in (C.fiber r).l, p a) ↔ ∀ᶠ x in C.l, ∀ y, r x y → p (x,y) := by
  rw [fiber, eventually_on]
  refine eventually_comap.trans ⟨fun h => h.mono ?_, fun h => h.mono ?_⟩
  · exact fun x hx y => hx (x,y) rfl
  · rintro x hx ⟨x',y⟩ rfl
    exact hx y

theorem size_over {len : α → ℕ} (h : C.Small len) :
    (C.fiber (fun x j => j < len x)).Small (fun p => p.2) := by

  obtain ⟨k, hk⟩ := h
  exact ⟨k, C.eventually_fiber.mpr (hk.mono fun _ hx _ hj =>
    (Nat.size_le_size (Nat.le_of_lt hj)).trans hx)⟩

/-- Extend by a bounded index, also supplying the index as a new operand. -/
def over (len : α → ℕ) (h : C.Small len) : Ctx (α × ℕ) :=
  (C.fiber (fun x j => j < len x)).more _ (C.size_over h)

theorem eventually_over {len} {h : C.Small len} {p : α × ℕ → Prop} :
    (∀ᶠ a in (C.over len h).l, p a) ↔ ∀ᶠ x in C.l, ∀ j, j < len x → p (x,j) :=
  C.eventually_fiber (r := fun x j => j < len x) (p := p)

theorem tendsto_over {len} {h : C.Small len} {l' : Filter β} {q : β → α} {i : β → ℕ}
    (hq : Tendsto q l' C.l) (hi : ∀ᶠ b in l', i b < len (q b)) :
    Tendsto (fun b => (q b, i b)) l' (C.over len h).l :=
  tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hq, tendsto_principal.mpr hi⟩

end Ctx

/-- Random access with index below `len`, uniformly in extensions
where the index is `nc`-computable. When index lengths are polynomially
bounded, this is equivalent to access in the canonical index context
`C.over`. -/
def Each [Encode β] (m : Mode) (C : Ctx α) (len : α → ℕ) (f : α → ℕ → β) : Prop :=
  ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p →
    ∀ {i}, Runs .nc D i → (∀ᶠ a in D.l, i a < len (p a)) →
      Runs m D (fun a => f (p a) (i a))

/-! ### Encoding lemmas -/

theorem code_nat (x : ℕ) : code x = x := rfl
theorem code_bool (x : Bool) : code x = x.toNat := rfl

theorem code_prop (p : Prop) [Decidable p] : code p = code (decide p) := by
  open Classical in
    show code (@decide _ (propDecidable p)) = code (decide p)
    congr

theorem code_int_natCast (x : ℕ) : code (x : ℤ) = 2*x := rfl
theorem code_int_negSucc (x : ℕ) : code (Int.negSucc x) = 2*x+1 := rfl

theorem code_pair [Encode α] [Encode β] (x : α) (y : β) :
    code (x,y) = weave (code x) (code y) := rfl

theorem code_list [Encode α] (xs : List α) :
    code xs = packList (xs.map code) := rfl

theorem size_code_pair [Encode α] [Encode β] (x : α) (y : β) :
    (code (x,y)).size ≤ 2 * max (code x).size (code y).size :=
  size_weave _ _

theorem size_code_int (x : ℤ) :
    (code x).size ≤ x.natAbs.size + 1 :=
  Nat.size_le.mpr (by
    rw [pow_succ']
    have := Nat.lt_size_self x.natAbs
    cases x with
    | ofNat n =>
      change 2*n < 2 * 2^n.size
      exact Nat.mul_lt_mul_of_pos_left this (by decide)
    | negSucc n =>
      change 2*n+1 < _
      have hnat : n < (Int.negSucc n).natAbs := Nat.lt_succ_self _
      omega)

theorem natAbs_le_code (x : ℤ) : x.natAbs ≤ code x := by
  cases x with
  | ofNat n =>
    change n ≤ 2*n
    omega
  | negSucc n =>
    change n+1 ≤ 2*n+1
    omega

theorem both_size_le_weave (x y : ℕ) :
    max x.size y.size ≤ (weave x y).size := by
  apply max_le
  · apply Nat.size_le.mpr (Nat.lt_pow_two_of_testBit _ fun i hi => ?_)
    rw [← testBit_weave_left x y]
    exact testBit_of_size_le (hi.trans (by omega))
  · apply Nat.size_le.mpr (Nat.lt_pow_two_of_testBit _ fun i hi => ?_)
    rw [← testBit_weave_right x y]
    exact testBit_of_size_le (hi.trans (by omega))

theorem IsPoly.weave (h : IsPoly l n (fun a => (f a).size))
    (k : IsPoly l n (fun a => (g a).size)) :
    IsPoly l n (fun a => (NC.weave (f a) (g a)).size) :=
  ((IsPoly.const _).mul (h.max k)).mono (Eventually.of_forall fun _ => size_weave ..)

/-- Number of bits per plane. -/
def planeLen (l : List ℕ) : ℕ := (l.map fun x => x.size+1).sum

theorem planeLen_nil : planeLen [] = 0 := rfl
theorem planeLen_cons (x : ℕ) (xs : List ℕ) :
    planeLen (x::xs) = (x.size+1) + planeLen xs := by
  rw [planeLen, List.map_cons, List.sum_cons]
  rfl

private theorem size_pow_mul_add {a b i j : ℕ} (ha : a.size ≤ j) (hb : b.size ≤ i) :
    (2^i * a + b).size ≤ i+j := by
  rw [Nat.size_le, pow_add]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.size_le.mp hb) _)
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.size_le.mp ha))

theorem size_payload (l : List ℕ) : (payload l).size ≤ planeLen l := by
  induction l with
  | nil => exact le_refl _
  | cons x xs ih =>
    rw [payload, planeLen_cons]
    exact size_pow_mul_add ih (Nat.le_succ _)

theorem size_marks (l : List ℕ) : (marks l).size = planeLen l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [marks, planeLen_cons]
    apply Nat.le_antisymm (size_pow_mul_add ih.le (le_of_eq Nat.size_pow))
    by_cases h : marks xs = 0
    · rw [← ih, h, mul_zero, zero_add, Nat.size_pow, Nat.size_zero, add_zero]
    · apply le_trans _ (Nat.size_le_size (Nat.le_add_right ..))
      rw [mul_comm, ← Nat.shiftLeft_eq, Nat.size_shiftLeft h, ih, add_comm]

theorem size_packList (l : List ℕ) : (packList l).size ≤ 2 * planeLen l :=
  (size_weave ..).trans
    (Nat.mul_le_mul_left _ (max_le (size_payload _) (size_marks _).le))

theorem planeLen_le_size (l : List ℕ) : planeLen l ≤ (packList l).size := by
  rw [← size_marks]
  exact (le_max_right _ _).trans (both_size_le_weave _ _)

theorem size_code_list [Encode α] (l : List α) :
    (code l).size ≤ 2 * (l.map fun x => (code x).size + 1).sum := by
  simpa only [code_list, planeLen, List.map_map, Function.comp_def]
    using size_packList (l.map code)

theorem planeLen_append (l k : List ℕ) : planeLen (l ++ k) = planeLen l + planeLen k := by
  rw [planeLen, List.map_append, List.sum_append]
  rfl

theorem payload_append (l k : List ℕ) :
    payload (l ++ k) = 2 ^ planeLen l * payload k + payload l := by
  induction l with
  | nil => rw [planeLen_nil, pow_zero, one_mul, payload, add_zero, List.nil_append]
  | cons x xs ih =>
    rw [List.cons_append, payload, ih, mul_add, planeLen_cons,
      pow_add _ _ (planeLen xs), mul_assoc, add_assoc, payload]

theorem marks_append (l k : List ℕ) :
    marks (l ++ k) = 2 ^ planeLen l * marks k + marks l := by
  induction l with
  | nil => rw [planeLen_nil, pow_zero, one_mul, marks, add_zero, List.nil_append]
  | cons x xs ih =>
    rw [List.cons_append, marks, ih, mul_add, planeLen_cons,
      pow_add _ _ (planeLen xs), mul_assoc, add_assoc, marks]

theorem length_le_planeLen (l : List ℕ) : l.length ≤ planeLen l := by
  induction l with
  | nil => exact le_refl _
  | cons x xs ih =>
    rw [List.length_cons, planeLen_cons]
    omega

theorem length_le_code_size [Encode α] (l : List α) : l.length ≤ (code l).size :=
  (le_of_eq (List.length_map (f := code)).symm).trans
    ((length_le_planeLen _).trans (planeLen_le_size _))

end OAI.MathematicalPhysics.NewtonianGravity.NC
