module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Clearing.Layer

/-!
# Higher-degree shear actions (§CHwords)

Construct padded automorphisms with prescribed effect of a high shear
to leading order in the offsets, by commutators. This implements the
high-shear operation of Lemma "Positive interior", directly at group
level. We only need **some nonzero** size of shear, and only through the
first offset degree affected.

* A filtration on the Lie algebra induces one on endomorphisms. Symbols
  multiply; in particular for near-identity actions, commutators add
  orders with symbol given by the Lie bracket.
* Filter Hamiltonians by degree, except counting degree zero as 2.
  Starting from the available cubic flow, we generate higher axis
  Hamiltonians in symbol by brackets and linear symplectic conjugations.
* Thus aim an action at each positive degree (may of course act trivially);
  its difference sends the linear variation there modulo the tail.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Clearing

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/-! ## Symbols -/

/-- Decreasing filtration. -/
structure Filtration (L : Type*) [LieRing L] [LieAlgebra ℚ L] where
  level : ℕ → Submodule ℚ L
  anti : Antitone level

namespace Filtration

variable (F : Filtration L)

def Raises (n : ℕ) (A : Module.End ℚ L) : Prop :=
  ∀ ⦃i⦄, ∀ x ∈ F.level i, A x ∈ F.level (i + n)

/-- `a` has order at least `n`, with principal part given by `A`. -/
structure Symbol (n : ℕ) (a A : Module.End ℚ L) : Prop where
  order : F.Raises n A
  error : F.Raises (n + 1) (a - A)

variable {F} {a A b B : Module.End ℚ L} {m n : ℕ}

theorem Raises.zero : F.Raises n 0 :=
  fun _ _ _ => Submodule.zero_mem _

theorem Raises.one : F.Raises 0 1 :=
  fun _ _ hx => hx

theorem Raises.lower (ha : F.Raises m a) (e : n ≤ m) : F.Raises n a :=
  fun _ x hx => F.anti (Nat.add_le_add_left e _) (ha x hx)

theorem Raises.add (ha : F.Raises n a) (hb : F.Raises n b) : F.Raises n (a + b) :=
  fun _ x hx => Submodule.add_mem _ (ha x hx) (hb x hx)

theorem Raises.sub (ha : F.Raises n a) (hb : F.Raises n b) : F.Raises n (a - b) :=
  fun _ x hx => Submodule.sub_mem _ (ha x hx) (hb x hx)

theorem Raises.mul (ha : F.Raises n a) (hb : F.Raises m b) : F.Raises (n + m) (a * b) := by
  intro i x hx
  rw [Nat.add_comm n, ← Nat.add_assoc]
  exact ha _ (hb x hx)

theorem Raises.symbol (ha : F.Raises n a) : F.Symbol n a a :=
  ⟨ha, by rw [sub_self]; exact .zero⟩

theorem Symbol.raises (ha : F.Symbol n a A) : F.Raises n a :=
  sub_add_cancel a A ▸ (ha.error.lower (Nat.le_succ n)).add ha.order

theorem Symbol.add (ha : F.Symbol n a A) (hb : F.Symbol n b B) :
    F.Symbol n (a + b) (A + B) :=
  ⟨ha.order.add hb.order, by rw [add_sub_add_comm]; exact ha.error.add hb.error⟩

theorem Symbol.sub (ha : F.Symbol n a A) (hb : F.Symbol n b B) :
    F.Symbol n (a - b) (A - B) :=
  ⟨ha.order.sub hb.order, by rw [sub_sub_sub_comm]; exact ha.error.sub hb.error⟩

theorem Symbol.mul (ha : F.Symbol n a A) (hb : F.Symbol m b B) :
    F.Symbol (n + m) (a * b) (A * B) := by
  refine ⟨ha.order.mul hb.order, ?_⟩
  rw [← sub_add_sub_cancel (a * b) (a * B) (A * B), ← mul_sub, ← sub_mul]
  refine Raises.add (ha.raises.mul hb.error) ?_
  rw [Nat.add_right_comm]
  exact ha.error.mul hb.order

theorem Symbol.principal (ha : F.Symbol n (a - 1) A) (hn : 0 < n) :
    F.Symbol 0 a 1 :=
  ⟨.one, ha.raises.lower hn⟩

theorem Symbol.compose (ha : F.Symbol n (a - 1) A) (hb : F.Symbol n (b - 1) B)
    (hn : 0 < n) : F.Symbol n (a * b - 1) (A + B) := by
  have h := ha.mul (hb.principal hn)
  rw [sub_mul, one_mul, add_zero, mul_one] at h
  rw [← sub_add_sub_cancel (a * b) b 1]
  exact h.add hb

theorem Symbol.bracket (ha : F.Symbol n (a - 1) A) (hb : F.Symbol m (b - 1) B)
    {c d} (hc : F.Symbol 0 c 1) (hd : F.Symbol 0 d 1)
    (ac : a * c = 1) (bd : b * d = 1) :
    F.Symbol (n + m) (a * b * c * d - 1) (A * B - B * A) := by
  have step := (ha.mul hb).sub (Nat.add_comm m n ▸ hb.mul ha)
  have e : (a - 1) * (b - 1) - (b - 1) * (a - 1) = a * b - b * a := by
    rw [mul_sub, sub_mul, sub_mul b 1, one_mul, one_mul, mul_one, mul_sub b, mul_one]
    rw [sub_sub_sub_comm, sub_self, sub_zero, sub_sub_sub_comm, sub_self, sub_zero]
  rw [e] at step
  have h := (step.mul hc).mul hd
  rwa [sub_mul _ _ c, sub_mul _ _ d, mul_assoc b a, ac, mul_one, bd, mul_one,
    mul_one, add_zero, add_zero] at h

theorem Symbol.conj (ha : F.Symbol n (a - 1) A) {c d}
    (hc : F.Raises 0 c) (hd : F.Raises 0 d) (cd : c * d = 1) :
    F.Symbol n (c * a * d - 1) (c * A * d) := by
  have h := (hc.symbol.mul ha).mul hd.symbol
  rwa [mul_sub, mul_one, sub_mul, cd, zero_add, add_zero] at h

abbrev op (f : L ≃ₗ⁅ℚ⁆ L) : Module.End ℚ L :=
  f.toLieHom.toLinearMap

theorem op_trans (f g : L ≃ₗ⁅ℚ⁆ L) : op (f.trans g) = op g * op f :=
  LinearMap.ext fun _ => rfl

theorem symm_trans (f g : L ≃ₗ⁅ℚ⁆ L) : (f.trans g).symm = g.symm.trans f.symm :=
  rfl

theorem op_cancel (f : L ≃ₗ⁅ℚ⁆ L) : op f * op f.symm = 1 :=
  LinearMap.ext f.apply_symm_apply

variable [LieRing.IsNilpotent L] (F) (P : Submonoid (BCH.G L))

def Model (n : ℕ) (A : Module.End ℚ L) : Prop :=
  ∃ f : L ≃ₗ⁅ℚ⁆ L, Padded P f ∧ Padded P f.symm ∧
    F.Symbol n (op f - 1) A ∧ F.Symbol n (op f.symm - 1) (-A)

variable {F P}

theorem Model.zero : F.Model P n 0 := by
  have h : F.Symbol n (1 - 1) 0 := by rw [sub_self]; exact Raises.zero.symbol
  exact ⟨_, padded_refl P, padded_refl P, h, by rw [neg_zero]; exact h⟩

theorem Model.neg (ha : F.Model P n A) : F.Model P n (-A) :=
  let ⟨_, pf, pf', u, u'⟩ := ha
  ⟨_, pf', pf, u', by rw [neg_neg]; exact u⟩

theorem Model.add (ha : F.Model P n A) (hb : F.Model P n B) (hn : 0 < n) :
    F.Model P n (A + B) := by
  obtain ⟨_, pf, pf', u, u'⟩ := ha
  obtain ⟨_, pg, pg', v, v'⟩ := hb
  refine ⟨_, pg.trans pf, ?_, ?_, ?_⟩
  · rw [symm_trans]; exact pf'.trans pg'
  · rw [op_trans]; exact u.compose v hn
  · rw [symm_trans, op_trans, neg_add_rev]; exact v'.compose u' hn

theorem Model.bracket (ha : F.Model P n A) (hb : F.Model P m B)
    (hn : 0 < n) (hm : 0 < m) : F.Model P (n + m) (A * B - B * A) := by
  obtain ⟨f, pf, pf', u, u'⟩ := ha
  obtain ⟨g, pg, pg', v, v'⟩ := hb
  have x := u'.principal hn
  have y := v'.principal hm
  refine ⟨_, pg'.trans (pf'.trans (pg.trans pf)), ?_, ?_, ?_⟩
  · simp only [symm_trans, LieEquiv.symm_symm]
    exact ((pf'.trans pg').trans pf).trans pg
  · simp only [op_trans]
    exact u.bracket v x y (op_cancel f) (op_cancel g)
  · simp only [symm_trans, op_trans, LieEquiv.symm_symm, ← mul_assoc]
    rw [neg_sub, Nat.add_comm]
    exact v.bracket u y x (op_cancel g) (op_cancel f)

theorem Model.conj (ha : F.Model P n A) {g : L ≃ₗ⁅ℚ⁆ L}
    (x : F.Raises 0 (op g)) (y : F.Raises 0 (op g.symm))
    (pg : Padded P g) (pg' : Padded P g.symm) :
    F.Model P n (op g * A * op g.symm) := by
  obtain ⟨f, pf, pf', u, u'⟩ := ha
  refine ⟨_, pg'.trans (pf.trans pg), ?_, ?_, ?_⟩
  · simp only [symm_trans, LieEquiv.symm_symm]
    exact (pg'.trans pf').trans pg
  · simp only [op_trans]
    exact u.conj x y (op_cancel g)
  · simp only [symm_trans, op_trans, LieEquiv.symm_symm, ← mul_assoc]
    rw [← neg_mul, ← mul_neg]
    exact u'.conj x y (op_cancel g)

theorem Model.times (ha : F.Model P n A) (hn : 0 < n) (k : ℤ) :
    F.Model P n ((k : ℚ) • A) := by
  let U : AddSubgroup (Module.End ℚ L) :=
    { carrier := {A | F.Model P n A}
      zero_mem' := .zero
      add_mem' := fun x y => Model.add x y hn
      neg_mem' := Model.neg }
  rw [Int.cast_smul_eq_zsmul]
  exact U.zsmul_mem ha k

def Leads (F : Filtration L) (P : Submonoid (BCH.G L)) (n : ℕ) (A : Module.End ℚ L) : Prop :=
  ∃ t : ℚ, t ≠ 0 ∧ F.Model P n (t • A)

theorem Leads.zero : F.Leads P n 0 :=
  ⟨1, one_ne_zero, by rw [smul_zero]; exact .zero⟩

theorem Leads.smul (ha : F.Leads P n A) (s : ℚ) : F.Leads P n (s • A) := by
  obtain rfl | hs := eq_or_ne s 0
  · rw [zero_smul]; exact .zero
  obtain ⟨t, ht, h⟩ := ha
  exact ⟨t / s, div_ne_zero ht hs, by rwa [smul_smul, div_mul_cancel₀ _ hs]⟩

theorem Leads.add (ha : F.Leads P n A) (hb : F.Leads P n B) (hn : 0 < n) :
    F.Leads P n (A + B) := by
  obtain ⟨s, hs, a⟩ := ha
  obtain ⟨t, ht, b⟩ := hb
  let r := t / s
  have e : r.num * s = r.den * t := by
    rw [← Rat.den_mul_eq_num, mul_assoc, show r * s = t from div_mul_cancel₀ _ hs]
  refine ⟨r.den * t, mul_ne_zero (Nat.cast_ne_zero.mpr r.den_nz) ht, ?_⟩
  have h := (a.times hn r.num).add (b.times hn r.den) hn
  rwa [smul_smul, smul_smul, Int.cast_natCast, e, ← smul_add] at h

theorem Leads.bracket (ha : F.Leads P n A) (hb : F.Leads P m B)
    (hn : 0 < n) (hm : 0 < m) : F.Leads P (n + m) (A * B - B * A) := by
  obtain ⟨s, hs, a⟩ := ha
  obtain ⟨t, ht, b⟩ := hb
  refine ⟨_, mul_ne_zero hs ht, ?_⟩
  have h := a.bracket b hn hm
  rwa [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    ← smul_sub, smul_smul] at h

theorem Leads.conj (ha : F.Leads P n A) {g : L ≃ₗ⁅ℚ⁆ L}
    (x : F.Raises 0 (op g)) (y : F.Raises 0 (op g.symm))
    (pg : Padded P g) (pg' : Padded P g.symm) :
    F.Leads P n (op g * A * op g.symm) := by
  obtain ⟨t, ht, a⟩ := ha
  refine ⟨t, ht, ?_⟩
  have h := a.conj x y pg pg'
  rwa [mul_smul_comm, smul_mul_assoc] at h

omit [LieRing.IsNilpotent L] in
theorem Raises.exponential (ha : F.Raises 1 A)
    {f : L ≃ₗ⁅ℚ⁆ L} {t : ℚ} (e : BCH.FinExp (t • A) f) :
    F.Symbol 1 (op f - 1) (t • A) := by
  have h : F.Raises 1 (t • A) := fun _ _ hx => Submodule.smul_mem _ _ (ha _ hx)
  refine ⟨h, ?_⟩
  have pow (k : ℕ) : F.Raises k ((t • A) ^ k) := by
    induction k with
    | zero => rw [pow_zero]; exact .one
    | succ k ih => rw [pow_succ]; exact ih.mul h
  intro i x hx
  exact e.tail_mem (fun k => (pow _).lower (Nat.le_add_left 2 k) _ hx)

end Filtration

/-! ## Hamiltonians giving symbols -/

open MvPolynomial PolyHam Poisson Filtration

variable [LieRing.IsNilpotent L] {d : ℕ} [NeZero d]
  {R : Type*} [CommRing R] [Poisson R] [Algebra ℚ R]

namespace Setup

variable (D : Setup d R L)

/-- Order greater than `i`: monomials of degree greater than `i`;
degree zero counted as 2. -/
def above (i k : ℕ) := i < k ∨ (k = 0 ∧ i < 2)

def filtration : Filtration L where
  level i := (D.S ⊓ block (above i)).map D.q
  anti _ _ h := Submodule.map_mono (inf_le_inf_left _ (block_mono fun _ =>
    Or.imp (Nat.lt_of_le_of_lt h) (And.imp_right (Nat.lt_of_le_of_lt h))))

theorem level_tail (i : ℕ) : D.filtration.level i ≤ D.tail i :=
  Submodule.map_mono (inf_le_inf_left _ (zone_mono fun _ h => h.elim Or.inr (Or.inl ∘ And.left)))

theorem tail_level (i : ℕ) (h : i < 2) : D.tail i ≤ D.filtration.level i :=
  Submodule.map_mono (inf_le_inf_left _ (zone_mono fun _ a => a.elim
    (fun e => Or.inr ⟨e, h⟩) Or.inl))

theorem level_zero (x : L) : x ∈ D.filtration.level 0 :=
  D.tail_level 0 (by decide) (D.tail_zero.symm ▸ (show x ∈ (⊤ : Submodule ℚ L) from trivial))

/-- Hamiltonians giving rise to principal symbols. -/
def Generates (n : ℕ) (H : PolyHam d R) :=
  ∃ A, Acts D.S D.q H A ∧ D.filtration.Leads D.P n A

def generators (n : ℕ) (hn : 0 < n) : Submodule ℚ (PolyHam d R) where
  carrier := {H | D.Generates n H}
  zero_mem' := by
    refine ⟨0, ⟨fun _ _ => ?_, fun _ _ => ?_⟩, .zero⟩
    · rw [zero_pb]; exact D.S.zero_mem
    · rw [zero_pb, map_zero]; rfl
  add_mem' := by
    rintro _ _ ⟨_, a, ha⟩ ⟨_, b, hb⟩
    refine ⟨_, ⟨fun p hp => ?_, fun p hp => ?_⟩, ha.add hb hn⟩
    · rw [add_pb]; exact D.S.add_mem (a.normal p hp) (b.normal p hp)
    · rw [add_pb, map_add, a.eqn p hp, b.eqn p hp]; rfl
  smul_mem' := by
    rintro s _ ⟨_, a, ha⟩
    refine ⟨_, ⟨fun p hp => ?_, fun p hp => ?_⟩, ha.smul s⟩
    · rw [smul_pb]; exact D.S.smul_mem _ (a.normal p hp)
    · rw [smul_pb, map_smul, a.eqn p hp]; rfl

variable {D} {n m : ℕ} {H K : PolyHam d R}

theorem Generates.bracket (h : D.Generates n H) (k : D.Generates m K)
    (hn : 0 < n) (hm : 0 < m) : D.Generates (n + m) (pb H K) := by
  obtain ⟨_, a, ha⟩ := h
  obtain ⟨_, b, hb⟩ := k
  have e (p) : pb (pb H K) p = pb H (pb K p) - pb K (pb H p) := by
    rw [jacobi H, add_sub_cancel_right]
  refine ⟨_, ⟨fun p hp => ?_, fun p hp => ?_⟩, ha.bracket hb hn hm⟩
  · rw [e]
    exact D.S.sub_mem (a.normal _ (b.normal p hp)) (b.normal _ (a.normal p hp))
  · rw [e, map_sub, a.eqn _ (b.normal p hp), b.eqn _ (a.normal p hp), a.eqn p hp, b.eqn p hp]
    rfl

theorem Over.raises {f : L ≃ₗ⁅ℚ⁆ L} {g : Sp d ℚ} (h : D.Over f g) :
    D.filtration.Raises 0 (op f) :=
  fun i _ hx => h.block_mem (above i) hx

theorem Generates.of_available (h : D.Generates n H) {g : Sp d ℚ} (av : Available D.S D.q D.P g) :
    D.Generates n (push g H) := by
  obtain ⟨_, a, ha⟩ := h
  obtain ⟨f, (e : D.Over _ _), pf, pf'⟩ := av
  have step (p) : pb (push g H) p = push g (pb H (push g⁻¹ p)) := by rw [push_pb, push_push_inv]
  refine ⟨_, ⟨fun p hp => ?_, fun p hp => ?_⟩, ha.conj e.raises e.symm.raises pf pf'⟩
  · rw [step]; exact D.split.push_mem _ (a.normal _ (D.split.push_mem _ hp))
  · have x := D.split.push_mem g⁻¹ hp
    rw [step, e _ (a.normal _ x), a.eqn _ x, e.symm p hp]
    rfl

variable (D)

theorem split_generators (n) (hn) : Split (D.generators n hn) := by
  apply RootStable.split
  intro r
  obtain ⟨t, ht, av⟩ := D.root r
  exact ⟨t, ht, fun _ h => Generates.of_available h av⟩

theorem generates_cubic : D.Generates 1 (monomial (axis 3) D.c) := by
  obtain ⟨A, a, t, ht, f, pf, pf', e, e'⟩ := D.cubic
  have h : D.filtration.Raises 1 A := by
    rintro i _ ⟨p, ⟨hp, kp⟩, rfl⟩
    rw [← a.eqn p hp]
    have x : monomial (axis 3 : Index d) D.c ∈ block (· = 3) :=
      block_monomial (axis_degree 3) _
    refine ⟨_, ⟨a.normal _ hp, pb_block (F := above (i + 1)) ?_ ?_ x kp⟩, rfl⟩ <;>
      unfold above <;> omega
  exact ⟨A, a, t, ht, f, pf, pf', h.exponential e, by rw [← neg_smul]; exact h.exponential e'⟩

theorem mixed :
    D.Generates 1 (monomial (axis 2 + dual 1) D.c) :=
  (D.split_generators 1 (by decide)).move D.generates_cubic
    (by rw [map_add, axis_degree, dual_degree, axis_degree])

omit [Algebra ℚ R] in
theorem pb_pow_self (n : ℕ) (c : R) : pb (c ^ n) c = 0 := by
  induction n with
  | zero => rw [pow_zero, one_pb]
  | succ n ih => rw [pow_succ, mul_pb, ih, pb_self, zero_mul, mul_zero, add_zero]

theorem generates_axis (n : ℕ) (hn : 0 < n) :
    D.Generates n (monomial (axis (n + 2)) (D.c ^ n)) := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one]; exact D.generates_cubic
  | succ n hn ih =>
    have h := ih.bracket D.mixed hn Nat.zero_lt_one
    rw [pb_corner, pb_pow_self, map_zero, zero_sub, ← pow_succ] at h
    let M := D.generators (n + 1) (Nat.zero_lt_succ _)
    exact (M.smul_mem_iff (plus_one_ne _)).mp (M.neg_mem_iff.mp h)

/-! ## High shear test -/

variable (n)

/-- Padded action whose difference operator

* sends the tail above degree `n + 1` into itself;
* is square-zero modulo that tail;
* moves a linear slot to degree `n + 1` with coefficient multiplied by
  `c^n` and a nonzero rational (up to the tail).
-/
public structure Test (f : L ≃ₗ⁅ℚ⁆ L) : Prop where
  pad : Padded D.P f
  pad' : Padded D.P f.symm
  tail : ∀ x ∈ D.tail (n + 1), f x ∈ D.tail (n + 1)
  inverse : ∀ x ∈ D.tail (n + 1), f.symm x ∈ D.tail (n + 1)
  square : ∀ x, f (f x - x) - (f x - x) ∈ D.tail (n + 1)
  move : ∀ y,
    monomial (dual 1) y ∈ D.S → monomial (axis (n + 1)) (D.c ^ n * y) ∈ D.S →
    ∃ u : ℚ, u ≠ 0 ∧
      f (D.q (monomial (dual 1) y)) - D.q (monomial (dual 1) y) -
        u • D.q (monomial (axis (n + 1)) (D.c ^ n * y)) ∈ D.tail (n + 1)

variable {n}

theorem mem_high {A : Module.End ℚ L}
    (h : D.filtration.Raises n A)
    {x} (hx : x ∈ D.filtration.level 1) : A x ∈ D.tail (n + 1) := by
  rw [Nat.add_comm n]
  exact D.level_tail _ (h _ hx)

theorem test_tail {f : L ≃ₗ⁅ℚ⁆ L} (h : D.filtration.Raises n (op f - 1))
    (x) (hx : x ∈ D.tail (n + 1)) : f x ∈ D.tail (n + 1) := by
  have k := D.mem_high h
    (D.tail_level 1 (by decide) (D.tail_anti (Nat.succ_pos n) hx))
  exact (Submodule.sub_mem_iff_left _ hx).mp k

theorem test_square {f : L ≃ₗ⁅ℚ⁆ L} (h : D.filtration.Raises n (op f - 1))
    (hn : 0 < n) (x) : f (f x - x) - (f x - x) ∈ D.tail (n + 1) :=
  D.mem_high h (h.lower hn x (D.level_zero x))

theorem test_high (hn : 0 < n) : ∃ f, D.Test n f := by
  obtain ⟨A, a, t, ht, f, pf, pf', s, s'⟩ := D.generates_axis n hn
  refine ⟨f, pf, pf', D.test_tail s.raises, D.test_tail s'.raises,
    D.test_square s.raises hn, ?_⟩
  intro y hy ky
  let r : ℚ := -(((n + 1 : ℕ) : ℚ) + 1)
  refine ⟨t * r, mul_ne_zero ht (neg_ne_zero.mpr (plus_one_ne _)), ?_⟩
  have lead :
      A (D.q (monomial (dual 1) y)) -
        r • D.q (monomial (axis (n + 1)) (D.c ^ n * y)) ∈ D.tail (n + 1) := by
    rw [← a.eqn _ hy, ← map_smul, ← map_sub]
    refine ⟨_, ⟨D.S.sub_mem (a.normal _ hy) (D.S.smul_mem _ ky), ?_⟩, rfl⟩
    have e := pb_corner (d := d) (n + 1) 0 (D.c ^ n) y
    rw [axis_zero, zero_add, Nat.add_zero] at e
    unfold r
    rw [e, neg_smul, sub_neg_eq_add, sub_add_cancel]
    apply z_monomial
    rw [map_add, axis_degree, dual_degree]
    exact .inr (by omega)
  have err (x) : f x - x - t • A x ∈ D.tail (n + 1) := by
    have h := s.error x (D.level_zero x)
    rw [zero_add] at h
    exact D.level_tail _ h
  rw [mul_smul]
  simpa only [smul_sub, sub_add_sub_cancel] using
    (D.tail _).add_mem (err (D.q (monomial (dual 1) y))) ((D.tail _).smul_mem t lead)

theorem test_linear : ∃ f, D.Test 0 f := by
  let a : Axis d := .inr 0
  obtain ⟨t, ht, f, (e : D.Over _ _), pf, pf'⟩ := D.root (.long a)
  let s : ℚ := -t * a.sign
  have step (y) (h : monomial (dual 1) y ∈ D.S) :
      f (D.q (monomial (dual 1) y)) - D.q (monomial (dual 1) y) =
        s • D.q (monomial (axis 1) y) := by
    rw [← e _ h, dual, ← C_mul_X_eq_monomial, show Sum.inl 0 = a.swap from rfl,
      map_mul, push_C, push_long_X, mul_add, mul_smul_comm, map_add,
      add_sub_cancel_left, map_smul, C_mul_X_eq_monomial]
    rfl
  have fixed (j : Index d) (y) (h : monomial j y ∈ D.S) (k : j a.swap = 0) :
      f (D.q (monomial j y)) = D.q (monomial j y) := by
    rw [← e _ h, long_fixed]
    exact z_monomial k y
  let δ := op f - 1
  refine ⟨f, pf, pf', fun _ => e.tail, fun _ => e.symm.tail, ?_, ?_⟩
  · have tail {x} (hx : x ∈ D.tail 1) : δ x ∈ D.tail 1 :=
      (D.tail 1).sub_mem (e.tail hx) hx
    intro x
    obtain ⟨p, hp, rfl⟩ := D.onto x
    change δ (δ (D.q p)) ∈ D.tail 1
    refine D.split.induction (f := fun q => δ (δ (D.q q)) ∈ D.tail 1) hp ?_ ?_
    · intro j y h
      obtain k | ⟨i, rfl⟩ := index_cases a.swap j
      · have hz : δ (D.q (monomial j y)) = 0 := sub_eq_zero.mpr (fixed j y h k)
        rw [hz, map_zero]; exact Submodule.zero_mem _
      rcases Nat.eq_zero_or_pos i.degree with hi | hi
      · rw [(Finsupp.degree_eq_zero_iff _).mp hi, zero_add,
          show Finsupp.single a.swap 1 = dual 1 from rfl] at h ⊢
        have hz : δ (D.q (monomial (axis 1) y)) = 0 :=
          sub_eq_zero.mpr (fixed _ _ (D.split.move h (by rw [dual_degree, axis_degree]))
            (Finsupp.single_eq_of_ne (by simp [a])))
        rw [show δ _ = _ from step y h, map_smul, hz, smul_zero]
        exact Submodule.zero_mem _
      · exact tail (tail (D.monomial_tail h (.inr
          (by rw [map_add, Finsupp.degree_single]; omega))))
    · intro _ _ hx hy
      rw [map_add, map_add, map_add]; exact (D.tail 1).add_mem hx hy
  · intro y h _
    refine ⟨s, mul_ne_zero (neg_ne_zero.mpr ht) (sign_ne _), ?_⟩
    rw [step y h, pow_zero, one_mul, zero_add, sub_self]
    exact Submodule.zero_mem _

public theorem test (n : ℕ) : ∃ f, D.Test n f := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact D.test_linear
  · exact D.test_high h

end Setup
end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Clearing
