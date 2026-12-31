module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateCore
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridges
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int

/-!
# Discrete operations free of cost

Some basic operations preserving `Free`. Directly lifted from the
common NC library (`Runs` rules). Also polynomial length bounds in
the same two-level setting.

For other operations one can always fall back to the `Runs` rules
under the definition of `Free`. See `Free.rule`, `Free.rule₂`,
etc. below for convenience.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter

variable {κ α β : Type} {S : Late κ α}
variable {A B D : Type} [Encode A] [Encode B] [Encode D]

namespace Free

/-- Close under unary rules. -/
theorem rule {x : α → A} {y : α → B}
    (h : ∀ {m k}, Runs m (S.ctx k) x → Runs m (S.ctx k) y) (hx : Free S x) : Free S y :=
  fun r hr => (hx r hr).mono fun _ => h

/-- Close under binary rules. -/
theorem rule₂ {x : α → A} {y : α → B} {z : α → D}
    (h : ∀ {m k}, Runs m (S.ctx k) x → Runs m (S.ctx k) y → Runs m (S.ctx k) z)
    (hx : Free S x) (hy : Free S y) : Free S z :=
  fun r hr => ((hx r hr).and (hy r hr)).mono fun _ ⟨hx, hy⟩ => h hx hy

variable {x y : α → A}

@[nc] theorem eq : Free S x → Free S y → Free S (fun i => x i = y i) := rule₂ Runs.eq

@[nc] theorem ne : Free S x → Free S y → Free S (fun i => x i ≠ y i) := rule₂ Runs.ne

@[nc] theorem beq [BEq A] [LawfulBEq A] :
    Free S x → Free S y → Free S (fun i => x i == y i) := rule₂ Runs.beq

@[nc] theorem bne [BEq A] [LawfulBEq A] :
    Free S x → Free S y → Free S (fun i => x i != y i) := rule₂ Runs.bne

theorem finite [Finite A] (hx : Free S x) (f : A → B) : Free S (fun i => f (x i)) :=
  rule (fun h => h.finite f) hx

theorem finite_of_eq [Finite A] (h : ∀ a, Free S (fun i => x i = a)) : Free S x :=
  fun r hr => (eventually_all.mpr (fun a => h a r hr)).mono fun _ => Runs.finite_of_eq

theorem finite_bind [Finite A] {f : α → A → B} (hx : Free S x)
    (hf : ∀ a, Free S (fun i => f i a)) : Free S (fun i => f i (x i)) := by
  intro r hr
  filter_upwards [hx r hr, eventually_all.mpr (fun a => hf a r hr)] with _ hx hf
  exact hx.finite_bind hf

@[nc] theorem cond {u} (hu : Free S u) (hx : Free S x) (hy : Free S y) :
    Free S (fun i => bif u i then x i else y i) := by
  intro r hr
  filter_upwards [hu r hr, hx r hr, hy r hr] with _ hu hx hy
  exact hu.cond hx hy

end Free

namespace Free

section
variable {x y : α → Prop}

@[nc] theorem not : Free S x → Free S (fun i => ¬x i) := rule Runs.not

@[nc] theorem and : Free S x → Free S y → Free S (fun i => x i ∧ y i) := rule₂ Runs.and
@[nc] theorem or : Free S x → Free S y → Free S (fun i => x i ∨ y i) := rule₂ Runs.or
@[nc] theorem iff : Free S x → Free S y → Free S (fun i => x i ↔ y i) := rule₂ Runs.iff

end

@[nc] theorem decide {x : α → Prop} [DecidablePred x] :
    Free S x → Free S (fun i => decide (x i)) := rule Runs.decide

section
variable {x y : α → Bool}

@[nc] theorem bool_not : Free S x → Free S (fun i => !x i) := rule Runs.bool_not
@[nc] theorem bool_toNat : Free S x → Free S (fun i => (x i).toNat) := rule Runs.bool_toNat

@[nc] theorem bool_and : Free S x → Free S y → Free S (fun i => x i && y i) := rule₂ Runs.bool_and
@[nc] theorem bool_or : Free S x → Free S y → Free S (fun i => x i || y i) := rule₂ Runs.bool_or
@[nc] theorem bool_xor : Free S x → Free S y → Free S (fun i => x i ^^ y i) := rule₂ Runs.bool_xor

end

section
variable {x y : α → ℕ}

@[nc] theorem succ : Free S x → Free S (fun i => (x i).succ) := rule Runs.succ
@[nc] theorem pred : Free S x → Free S (fun i => (x i).pred) := rule Runs.pred
@[nc] theorem size : Free S x → Free S (fun i => (x i).size) := rule Runs.size
@[nc] theorem log2 : Free S x → Free S (fun i => (x i).log2) := rule Runs.log2
@[nc] theorem intNatCast : Free S x → Free S (fun i => (x i : ℤ)) := rule Runs.intNatCast

@[nc] theorem le : Free S x → Free S y → Free S (fun i => x i ≤ y i) := rule₂ Runs.le
@[nc] theorem lt : Free S x → Free S y → Free S (fun i => x i < y i) := rule₂ Runs.lt
@[nc] theorem ge : Free S x → Free S y → Free S (fun i => x i ≥ y i) := rule₂ Runs.ge
@[nc] theorem gt : Free S x → Free S y → Free S (fun i => x i > y i) := rule₂ Runs.gt
@[nc] theorem add : Free S x → Free S y → Free S (fun i => x i + y i) := rule₂ Runs.add
@[nc] theorem sub : Free S x → Free S y → Free S (fun i => x i - y i) := rule₂ Runs.sub
@[nc] theorem mul : Free S x → Free S y → Free S (fun i => x i * y i) := rule₂ Runs.mul
@[nc] theorem div : Free S x → Free S y → Free S (fun i => x i / y i) := rule₂ Runs.div
@[nc] theorem mod : Free S x → Free S y → Free S (fun i => x i % y i) := rule₂ Runs.mod
@[nc] theorem dvd : Free S x → Free S y → Free S (fun i => x i ∣ y i) := rule₂ Runs.dvd
@[nc] theorem minNat : Free S x → Free S y → Free S (fun i => min (x i) (y i)) := rule₂ Runs.minNat
@[nc] theorem maxNat : Free S x → Free S y → Free S (fun i => max (x i) (y i)) := rule₂ Runs.maxNat
@[nc] theorem land : Free S x → Free S y → Free S (fun i => x i &&& y i) := rule₂ Runs.land
@[nc] theorem lor : Free S x → Free S y → Free S (fun i => x i ||| y i) := rule₂ Runs.lor
@[nc] theorem xor : Free S x → Free S y → Free S (fun i => x i ^^^ y i) := rule₂ Runs.xor
@[nc] theorem shiftRight : Free S x → Free S y → Free S (fun i => x i >>> y i) := rule₂ Runs.shiftRight
@[nc] theorem testBit : Free S x → Free S y → Free S (fun i => (x i).testBit (y i)) := rule₂ Runs.testBit

end

section
variable {x y : α → ℤ}

@[nc] theorem intNeg : Free S x → Free S (fun i => -x i) := rule Runs.intNeg
@[nc] theorem intAbs : Free S x → Free S (fun i => |x i|) := rule Runs.intAbs
@[nc] theorem intToNat : Free S x → Free S (fun i => (x i).toNat) := rule Runs.intToNat
@[nc] theorem intNatAbs : Free S x → Free S (fun i => (x i).natAbs) := rule Runs.intNatAbs
@[nc] theorem intSign : Free S x → Free S (fun i => (x i).sign) := rule Runs.intSign

@[nc] theorem intLE : Free S x → Free S y → Free S (fun i => x i ≤ y i) := rule₂ Runs.intLE
@[nc] theorem intLT : Free S x → Free S y → Free S (fun i => x i < y i) := rule₂ Runs.intLT
@[nc] theorem intGE : Free S x → Free S y → Free S (fun i => x i ≥ y i) := rule₂ Runs.intGE
@[nc] theorem intGT : Free S x → Free S y → Free S (fun i => x i > y i) := rule₂ Runs.intGT
@[nc] theorem intAdd : Free S x → Free S y → Free S (fun i => x i + y i) := rule₂ Runs.intAdd
@[nc] theorem intSub : Free S x → Free S y → Free S (fun i => x i - y i) := rule₂ Runs.intSub
@[nc] theorem intMul : Free S x → Free S y → Free S (fun i => x i * y i) := rule₂ Runs.intMul
@[nc] theorem intDiv : Free S x → Free S y → Free S (fun i => x i / y i) := rule₂ Runs.intDiv
@[nc] theorem intMod : Free S x → Free S y → Free S (fun i => x i % y i) := rule₂ Runs.intMod
@[nc] theorem intDvd : Free S x → Free S y → Free S (fun i => x i ∣ y i) := rule₂ Runs.intDvd
@[nc] theorem intMin : Free S x → Free S y → Free S (fun i => min (x i) (y i)) := rule₂ Runs.intMin
@[nc] theorem intMax : Free S x → Free S y → Free S (fun i => max (x i) (y i)) := rule₂ Runs.intMax

end

variable {x : α → A} {o : α → Option A}

@[nc] theorem mk_some : Free S x → Free S (fun i => some (x i)) := rule Runs.mk_some
@[nc] theorem isSome : Free S o → Free S (fun i => (o i).isSome) := rule Runs.isSome
@[nc] theorem isNone : Free S o → Free S (fun i => (o i).isNone) := rule Runs.isNone
@[nc] theorem getD : Free S o → Free S x → Free S (fun i => (o i).getD (x i)) := rule₂ Runs.getD

@[nc] theorem inl : Free S x → Free S (fun i => (.inl (x i) : A ⊕ B)) := rule Runs.inl
@[nc] theorem inr : Free S x → Free S (fun i => (.inr (x i) : B ⊕ A)) := rule Runs.inr

@[nc] theorem finMk {n : ℕ} {u : α → ℕ} (hu : Free S u) {h : ∀ i, u i < n} :
    Free S (fun i => (⟨u i, h i⟩ : Fin n)) := rule (fun hx => hx.finMk) hu

@[nc] theorem finVal {n : ℕ} {u : α → Fin n} :
    Free S u → Free S (fun i => (u i).val) := rule Runs.finVal

end Free

attribute [nc_forward] Free.lift Late.Ext.trans
attribute [nc high] Late.Ext.refl

/-! ## Polynomial size -/

variable {T : Late κ β} {p : β → α}

/-- Bounded by a polynomial in n, allowed to vary with outer index. -/
@[nc_pred] def Late.Poly (S : Late κ α) (x : α → ℕ) : Prop :=
  ∀ᶠ k in S.outer, (S.ctx k).Poly x

namespace Late.Poly

variable {x y : α → ℕ}

@[nc_forward]
theorem lift (hx : S.Poly x) (e : S.Ext T p) : T.Poly (fun i => x (p i)) := by
  filter_upwards [hx.filter_mono e.outer, e.fiber] with k hx h
  change IsPoly _ T.n _
  rw [← funext e.n]
  exact hx.pull h

@[nc high]
theorem const (k) : S.Poly (fun _ => k) := Eventually.of_forall fun _ => IsPoly.const _

@[nc]
theorem n : S.Poly S.n := Eventually.of_forall fun _ => IsPoly.self

theorem mono (hx : S.Poly x) (h : ∀ᶠ i in S.l, y i ≤ x i) : S.Poly y :=
  (hx.and h).mono fun _ ⟨hx, h⟩ => hx.mono h

@[nc]
theorem add (hx : S.Poly x) (hy : S.Poly y) : S.Poly (fun i => x i + y i) :=
  (hx.and hy).mono fun _ ⟨hx, hy⟩ => hx.add hy

@[nc]
theorem mul (hx : S.Poly x) (hy : S.Poly y) : S.Poly (fun i => x i * y i) :=
  (hx.and hy).mono fun _ ⟨hx, hy⟩ => hx.mul hy

@[nc]
theorem pow (hx : S.Poly x) (k : ℕ) : S.Poly (fun i => x i ^ k) :=
  Eventually.mono hx fun _ h => h.pow k

@[nc] theorem succ (hx : S.Poly x) : S.Poly (fun i => (x i).succ) := hx.add (.const 1)

@[nc] theorem sub (hx : S.Poly x) : S.Poly (fun i => x i - y i) :=
  hx.mono (Eventually.of_forall fun _ => Nat.sub_le ..)

@[nc] theorem div (hx : S.Poly x) : S.Poly (fun i => x i / y i) :=
  hx.mono (Eventually.of_forall fun _ => Nat.div_le_self ..)

@[nc] theorem max (hx : S.Poly x) (hy : S.Poly y) : S.Poly (fun i => max (x i) (y i)) :=
  (hx.add hy).mono (Eventually.of_forall fun _ =>
    max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

end Late.Poly

namespace Free

variable {x y : α → ℕ}

@[nc] theorem pow (hx : Free S x) (hy : Free S y) (h : S.Poly y) :
    Free S (fun i => x i ^ y i) := by
  intro r hr
  filter_upwards [hx r hr, hy r hr, h] with _ hx hy h
  exact hx.pow hy h

@[nc] theorem intPow {x : α → ℤ} (hx : Free S x) (hy : Free S y) (h : S.Poly y) :
    Free S (fun i => x i ^ y i) := by
  intro r hr
  filter_upwards [hx r hr, hy r hr, h] with _ hx hy h
  exact hx.intPow hy h

@[nc] theorem shiftLeft (hx : Free S x) (hy : Free S y) (h : S.Poly y) :
    Free S (fun i => x i <<< y i) := by
  intro r hr
  filter_upwards [hx r hr, hy r hr, h] with _ hx hy h
  exact hx.shiftLeft hy h

@[nc] theorem poly_size (hx : Free S x) : S.Poly (fun i => (x i).size) :=
  hx.small

end Free

theorem Late.Poly.short {x} (hx : S.Poly x) : S.Short x := by
  refine short_iff.mpr fun r hr => ?_
  filter_upwards [hx] with k hx
  let s := r * S.rate k
  have hs : 0 < s / 2 := half_pos (mul_pos hr (S.rate_pos k))
  obtain ⟨c, h⟩ := hx.size_polylog.rate _ hs
  have hn := (tendsto_natCast_atTop_atTop.comp (S.big k)).eventually
    (eventually_ge_atTop (c / (s / 2)))
  filter_upwards [h, hn] with i h hn
  have hc : c ≤ (s / 2) * S.n i := (div_le_iff₀' hs).mp hn
  rw [zero_add] at h
  have he : ((x i).size : ℝ) ≤ (S.n i : ℝ) * s :=
    h.trans ((add_le_add le_rfl hc).trans_eq (by dsimp only [Late.ctx]; ring))
  rw [Late.L, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two he)
  rw [Real.rpow_natCast]
  exact_mod_cast (Nat.size_le.mp (le_refl (x i).size)).le

namespace Late.Ext

@[nc low] theorem free_n (e : S.Ext T p) : Free T (fun i => S.n (p i)) := Free.n.lift e

@[nc low] theorem free_inp (e : S.Ext T p) : Free T (fun i => S.inp (p i)) := e.inp

@[nc low] theorem poly_n (e : S.Ext T p) : T.Poly (fun i => S.n (p i)) := Poly.n.lift e

end Late.Ext

example (e : S.Ext T p) {x} (hx : Free S x) :
    Free T (fun i => x (p i) + 2 ^ S.n (p i) : β → ℕ) := by nc

end OAI.MathematicalPhysics.NewtonianGravity.NC
