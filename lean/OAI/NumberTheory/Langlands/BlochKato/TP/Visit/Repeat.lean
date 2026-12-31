module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Copies
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Pi

/-!
# Repeating reels and relaxing bounds
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Set
variable {E : Point} {T : Tin E} {R : Reel E} {k l : ℕ} {m n : ℝ}

theorem Tin.Cloud.stone (t : T.Cloud) : E.Stone T.X := t.choose.stone

theorem Tin.Cloud.compact (t : T.Cloud) {r} (p : 0 < r) : E.Compact (T.B r) := by
  obtain ⟨A,b⟩ := t
  rw [b _ p]
  exact A.compact _

theorem Tin.Cloud.mono (t : T.Cloud) {r s} (p : 0 < r) (l : r ≤ s) : T.B r ⊆ T.B s := by
  obtain ⟨A,b⟩ := t
  rw [b _ p,b _ (p.trans_le l)]
  exact A.mono (Real.toNNReal_le_toNNReal l)

theorem Tin.Cloud.inflate (t : T.Cloud) {r H : ℝ} (p : 0 < r) (q : 2 ≤ H) (d : k ≤ l) :
    T.B (H ^ k * r) ⊆ T.B (H ^ l * r) :=
  t.mono (mul_pos (pow_pos (by linarith) _) p)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) d) p.le)

namespace Reel

private theorem plus {u H : ℝ} (mn : m ≤ n) (p : 0 < u) (q : 2 ≤ H) :
    ENNReal.ofReal (m*u/H) ≤ ENNReal.ofReal (n*u/H) := by
  have : 0 < H := by linarith
  gcongr

theorem Price.up (a : R.Price k m) (t : R.Mists) (d : k ≤ l) (g : m ≤ n) : R.Price l n where
  cut c _ _ p q := le_trans
    (E.h_mono .rfl (preimage_mono ((t _ c.pos).inflate p q d)))
    ((a.cut c _ _ p q).trans (plus g c.pos q))
  rise pos h _ p _ x :=
    (t _ (pos.trans_le (span_mono h))).inflate p (le_refl 2) d (a.rise pos h _ p x)

theorem Stamp.up (a : R.Stamp k m) (t : R.Mists) (d : k ≤ l) (g : m ≤ n) : R.Stamp l n := by
  intro W w v e _ c ne _ _ p q
  have pos : 0 < span v := by rw [e]; exact_mod_cast (show 0 < W by omega)
  exact le_trans (E.h_mono .rfl ((t _ pos).inflate p q d))
    ((a _ w _ e _ c ne _ _ p q).trans (plus g pos q))

theorem Bottle.up (a : R.Bottle k m) (t : R.Mists) (d : k ≤ l) (g : m ≤ n) : R.Bottle l n := by
  intro v h r p
  obtain ⟨s,c,w,f⟩ := a v h r p
  exact ⟨s,c,w.trans (by gcongr),fun _ _ _ i o _ q =>
    le_trans (E.h_mono .rfl (preimage_mono ((t _ o.pos).inflate p q d)))
      ((f _ _ _ i o _ q).trans (plus g o.pos q))⟩

end Reel

theorem Spins.On.up (a : Spins.On R k m) (d : k ≤ l) (g : m ≤ n) : Spins.On R l n :=
  ⟨a.split,a.price.up a.cloud d g,a.stamp.up a.cloud d g,a.bottle.up a.cloud d g,a.cloud⟩

variable (J : Type) [Fintype J]

theorem Tin.Cloud.copies (t : T.Cloud) : (T.copies J).Cloud := by
  obtain ⟨A,b⟩ := t
  refine ⟨ACloud.pi (fun _ => A),fun r p => ?_⟩
  change {x : J → T.X | ∀ j, x j ∈ T.B r} = _
  rw [b _ p]
  rfl

namespace Reel

theorem Mists.copies (a : R.Mists) : (R.copies J).Mists := fun v h => (a v h).copies J

omit [Fintype J] in
theorem Splits.copies (a : R.Splits) : (R.copies J).Splits where
  refl _ p x := funext fun j => a.refl _ p (x j)
  transit p i h x := funext fun j => a.transit p i h (x j)
  left c x := funext fun j => a.left c (x j)
  zero c p x := by
    constructor
    · intro h
      choose y e using fun j => (a.zero c p (x j)).mp (congrFun h j)
      exact ⟨y, funext e⟩
    · rintro ⟨y,e⟩
      exact funext fun j => (a.zero c p (x j)).mpr ⟨y j, congrFun e j⟩

private theorem pay_pi {X : Type} [MulAction E.M X] {A B : Set X} {c : ℝ}
    (h : E.h A B ≤ .ofReal c) :
    E.h {x : J → X | ∀ j, x j ∈ A} {x | ∀ j, x j ∈ B} ≤ .ofReal (Fintype.card J * c) := by
  classical
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine E.h_le.mpr fun x hx => ?_
  have aux (s : Finset J) : E.cost {g | ∀ j ∈ s, g • x j ∈ B} ≤ s.card * ENNReal.ofReal c := by
    induction s using Finset.induction_on with
    | empty => exact E.payFree (by simp)
    | @insert j s nj ih =>
      rw [Finset.card_insert_of_notMem nj, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact E.payBoth ih (E.h_le.mp h _ (hx j)) fun _ l o i hi =>
        (Finset.mem_insert.mp hi).elim (fun eq => eq ▸ o) (l i)
  exact E.payMono (aux Finset.univ) fun _ l j => l j (Finset.mem_univ j)

theorem Price.copies (a : R.Price k m) :
    (R.copies J).Price k (Fintype.card J * m) where
  cut c _ _ p q := by
    rw [mul_assoc, mul_div_assoc]
    have z := pay_pi J (a.cut c _ _ p q)
    exact z
  rise h i _ p _ x j := a.rise h i _ p (x j)

theorem Stamp.copies (a : R.Stamp k m) :
    (R.copies J).Stamp k (Fintype.card J * m) := by
  intro W w v e _ c ne _ _ p q
  rw [mul_assoc, mul_div_assoc]
  refine le_trans ?_ (pay_pi J (a _ w _ e _ c ne _ _ p q))
  exact E.h_mono (fun _ h j i => h i j) .rfl

private theorem compact_pi (t : T.Cloud) {s : Set T.X} (c : E.Compact s) :
    E.Compact {x : J → T.X | ∀ j, x j ∈ s} := by
  rw [ofPred_forall]
  have k : E.Stone (J → T.X) := .pi fun _ => t.stone
  exact k.iInter fun j => k.preimage t.stone (fun _ _ => rfl) c

theorem Bottle.copies (a : R.Bottle k m) (t : R.Mists) :
    (R.copies J).Bottle k (Fintype.card J * m) := by
  intro v h r p
  obtain ⟨s,c,w,f⟩ := a v h r p
  refine ⟨_,compact_pi J (t v h) c, ?_, fun _ _ _ i o _ q => ?_⟩
  · rw [mul_assoc]
    have z := pay_pi J w
    exact z
  · rw [mul_assoc, mul_div_assoc]
    have z := pay_pi J (f _ _ _ i o _ q)
    exact z

end Reel

theorem Spins.On.copies (a : Spins.On R k m) :
    Spins.On (R.copies J) k (Fintype.card J * m) :=
  ⟨a.split.copies J, a.price.copies J, a.stamp.copies J, a.bottle.copies J a.cloud, a.cloud.copies J⟩
