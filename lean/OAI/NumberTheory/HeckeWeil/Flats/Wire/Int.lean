module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire.Arith

/-!
# Integers in circuits

Like naturals, but using positive and negative parts. Also `Signed m` for
a bounded integer with a finite pin set.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

instance : Bus ℤ :=
  Bus.induce (fun z => (z.toNat, (-z).toNat)) (by
    intro z w h; simp only [Prod.mk.injEq] at h; omega)

variable {σ ι : Type} {D : Deck σ} {x y : σ → ℤ} {k l m n : ℕ}

lemma cost_int :
    Cost D x k ↔ Cost D (fun s => ((x s).toNat, (-(x s)).toNat)) k :=
  Iff.rfl

@[wire_rule] lemma Gates.toNat : Gates Int.toNat 0 :=
  (cost_int.mp (Cost.own ℤ)).fst

@[wire_rule] lemma Gates.negInt : Gates (fun z : ℤ => -z) 0 := by
  apply cost_int.mpr
  simp only [neg_neg]
  have h := cost_int.mp (Cost.own ℤ)
  exact h.snd.pair h.fst

@[wire_rule] lemma Gates.castInt : Gates (fun n : ℕ => (n : ℤ)) 0 := by
  apply cost_int.mpr
  refine Cost.congr (x := fun n => (n, 0)) ?_ (by intro; exact Prod.ext (by simp) (by simp))
  wire; oom

@[oom_hint] def zspan (x : σ → ℤ) := span (fun s => (x s).natAbs)

attribute [oom_hint] Int.natAbs_neg Int.natAbs_add_le Int.natAbs_sub_le
  Int.natAbs_mul Int.natAbs_natCast Int.natAbs_zero Int.natAbs_one

@[oom_hint] lemma toNat_le (z : ℤ) : z.toNat ≤ z.natAbs := by omega

namespace Cost

variable [Finite σ]

@[wire_rule] lemma natAbs (hx : Cost D x k) :
    Cost D (fun s => (x s).natAbs) (k + 64 * (1 + zspan x)) := by
  apply hx.bind
  refine Cost.congr (x := fun s => (x s).toNat + (-x s).toNat) ?_ (by intro; omega)
  wire; oom

@[wire_rule] lemma addInt (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s + y s) (k + l + 1024 * (1 + zspan x + zspan y)) := by
  apply hx.bind₂ hy
  apply cost_int.mpr
  refine Cost.congr (x := fun s =>
    let a := (x s).toNat + (y s).toNat
    let b := (-x s).toNat + (-y s).toNat
    (a - b, b - a)) ?_ (by intro; dsimp only; congr <;> omega)
  wire; oom

@[wire_rule] lemma subInt (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s - y s) (k + l + 1024 * (1 + zspan x + zspan y)) := by
  simpa only [add_zero, zspan, Int.natAbs_neg, sub_eq_add_neg] using
    addInt hx (hy.map Gates.negInt)

@[wire_rule] lemma eqInt (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s = y s) (k + l + shield 8192 * (1 + zspan x + zspan y)) := by
  apply hx.bind₂ hy
  refine Cost.congr (x := fun s =>
    (x s).toNat + (-y s).toNat = (y s).toNat + (-x s).toNat) ?_ (by intro; apply propext; omega)
  wire; oom

@[wire_rule] lemma leInt (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s ≤ y s) (k + l + shield 8192 * (1 + zspan x + zspan y)) := by
  apply hx.bind₂ hy
  refine Cost.congr (x := fun s =>
    (x s).toNat + (-y s).toNat ≤ (y s).toNat + (-x s).toNat) ?_ (by intro; apply propext; omega)
  wire; oom

@[wire_rule] lemma ltInt (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s < y s) (k + l + shield 8192 * (1 + zspan x + zspan y)) := by
  apply hx.bind₂ hy
  refine Cost.congr (x := fun s =>
    (x s).toNat + (-y s).toNat < (y s).toNat + (-x s).toNat) ?_ (by intro; apply propext; omega)
  wire; oom

@[wire_rule] lemma iteInt {p : σ → Prop} [∀ s, Decidable (p s)]
    (hp : Cost D p k) (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if p s then x s else y s)
      (k + l + m + 128 * (1 + zspan x + zspan y)) := by
  rw [Nat.add_assoc (k + l)]
  apply hp.bind₂ hx
  apply ((hy.weaken p).weaken x).bind
  apply cost_int.mpr
  refine Cost.congr (x := fun s =>
    (if p s then (x s).toNat else (y s).toNat, if p s then (-x s).toNat else (-y s).toNat))
    ?_ (by intro; split <;> rfl)
  wire; oom

@[oom_hint] lemma ite_abs (p : Prop) [Decidable p] (a b : ℤ) :
    (if p then a else b).natAbs ≤ max a.natAbs b.natAbs := by split <;> omega

@[wire_rule] lemma mulInt (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s * y s) (k + l + shield 268435456 * (1 + zspan x + zspan y) ^ 2) := by
  apply hx.bind₂ hy
  refine Cost.congr (x := fun s =>
    let a := (x s).toNat * (y s).toNat + (-x s).toNat * (-y s).toNat
    let b := (x s).toNat * (-y s).toNat + (-x s).toNat * (y s).toNat
    (a : ℤ) - (b : ℤ)) ?_ ?_
  · wire; oom
  · intro s
    dsimp only; push_cast
    have e (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega
    conv => rhs; rw [← e (x s), ← e (y s)]
    ring

section Sum
variable (t : Finset ι)

@[oom_hint] lemma sum_abs (f : ι → ℤ) :
    (t.sum f).natAbs ≤ ∑ i ∈ t, (f i).natAbs :=
  Int.natAbs_sum_le t f

@[wire_rule] lemma sumInt {f : σ → ι → ℤ} {ks : ι → ℕ}
    (h : ∀ i, Cost D (fun s => f s i) (ks i)) :
    Cost D (fun s => t.sum (f s)) (t.sum ks +
      t.card * (1024 * (1 + 2 * span (fun s => ∑ i ∈ t, (f s i).natAbs)))) := by
  let n := span (fun s => ∑ i ∈ t, (f s i).natAbs)
  have lt : ∀ s, ∑ i ∈ t, (f s i).natAbs < 2 ^ n := span_lt _
  change Cost _ _ (_ + _ * (1024 * (1 + 2 * n)))
  clear_value n
  have zs (g : σ → ℤ) (hg : ∀ s, (g s).natAbs < 2 ^ n) : zspan g ≤ n := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    have hp : peak (fun s => (g s).natAbs) ≤ 2 ^ n - 1 :=
      peak_le (fun s => by have := hg s; omega)
    have : 0 < 2 ^ n := by positivity
    omega
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, zero_mul, add_zero]
    wire; oom
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi] at lt ⊢
    have lt' : ∀ s, ∑ j ∈ t, (f s j).natAbs < 2 ^ n :=
      fun s => (Nat.le_add_left ..).trans_lt (lt s)
    have h1 := zs (fun s => f s i) (fun s => (Nat.le_add_right ..).trans_lt (lt s))
    have h2 := zs (fun s => t.sum (f s)) (fun s => (sum_abs ..).trans_lt (lt' s))
    apply (addInt (h i) (ih lt')).le
    rw [Finset.card_insert_of_notMem hi, add_mul, one_mul]
    oom -log

end Sum
end Cost

/-- Symmetrically bounded integer. -/
@[ext] structure Signed (m : ℕ) where
  val : ℤ
  bound : val.natAbs ≤ m

namespace Signed

attribute [oom_hint] Signed.bound

def equiv (m : ℕ) : Signed m ≃ Fin (2 * m + 1) where
  toFun x := ⟨(x.val + m).toNat, by have := x.bound; omega⟩
  invFun y := ⟨(y.val : ℤ) - m, by omega⟩
  left_inv x := by ext; dsimp; have := x.bound; omega
  right_inv y := by apply Fin.ext; dsimp; omega

instance : Fintype (Signed m) := Fintype.ofEquiv _ (equiv m).symm

instance : Inhabited (Signed m) := ⟨⟨0, by simp⟩⟩

instance : Finite (Signed m) := inferInstance

instance : Bus (Signed m) := Bus.equiv (equiv m)

instance : Finite (Pin (Signed m)) :=
  inferInstanceAs (Finite (Pin (Fin (2 * m + 1))))

instance : Ready (Signed m) := Ready.equiv (equiv m)

@[oom_hint] lemma card : Nat.card (Signed m) = 2 * m + 1 := by
  rw [Nat.card_congr (equiv m), Nat.card_fin]

@[oom_hint] lemma width_eq : width (Signed m) = Nat.clog 2 (2 * m + 1) :=
  width_fin

lemma cheap_equiv : Gates (fun x => equiv m x) 0 :=
  Cost.own (Signed m)

@[wire_rule] lemma svalue :
    Gates (@Signed.val m) (shield 65536 * (1 + Nat.clog 2 m)) := by
  refine Gates.congr (f := fun x => ((equiv m x).val : ℤ) - m) ?_
    (fun x => congrArg Signed.val ((equiv m).symm_apply_apply x))
  wire [cheap_equiv]; oom

@[wire_rule] lemma build [Finite σ] (hx : Cost D x k)
    (hb : ∀ s, (x s).natAbs ≤ m) :
    Cost D (fun s => (⟨x s, hb s⟩ : Signed m))
      (k + shield 65536 * (1 + Nat.clog 2 m)) := by
  apply hx.bind
  change Cost _ (fun s => (⟨(x s + m).toNat, _⟩ : Fin _)) _
  wire; oom [hb]

end Signed

end OAI.NumberTheory.HeckeWeil.Flats
