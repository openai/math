module

public import OAI.Geometry.Langlands.EF.TCGrid.Defs
import OAI.Geometry.Langlands.EF.DSLClosure

/-!
# Elementary TCGrid rules

Composing Has-representations; converting to and from natural columns.
-/

public section
noncomputable section
namespace OAI.Geometry.Langlands.EF.TCGrid

variable {g : TCGrid} {γ γ' X Y Z ι ι' : Type} [Bits X] [Bits Y] [Bits Z] [Finite ι] [Finite ι']
  {enc : γ → X} {k l : ℕ}

section Budget

variable (g)

lemma cost_mono (h : k ≤ l) : g.cost k ≤ g.cost l :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _)

lemma cost_zero : g.cost 0 = 0 := by simp [cost]

lemma cost_add (k l : ℕ) : g.cost k + g.cost l ≤ g.cost (k+l) := by
  unfold cost
  rw [← Nat.mul_add, Nat.mul_add g.w]
  apply Nat.mul_le_mul_left
  generalize g.w*k = x; generalize g.w*l = y
  rw [pow_succ _ 9, pow_succ y 9, pow_succ (x+y) 9, mul_add]
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right ..) _))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left ..) _))

lemma cost_reserve (k : ℕ) :
    g.cost k + g.N * (g.w*(k+1))^9 ≤ g.cost (k+1) := by
  unfold cost
  rw [← Nat.mul_add, Nat.mul_add g.w, Nat.mul_one]
  apply Nat.mul_le_mul_left
  generalize g.w*k = x
  rw [pow_succ _ 9, pow_succ (x+g.w) 9, mul_add]
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right ..) _))
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) g.large))

lemma cost_sum (k : ι → ℕ) :
    (∑ᶠ i, g.cost (k i)) ≤ g.cost (∑ᶠ i, k i) := by
  classical
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left ih _) (g.cost_add ..)

end Budget

section Has
variable {f : γ → Y}

lemma has_id (g : TCGrid) (enc : γ → X) : g.Has enc 0 enc :=
  ⟨id, (TC.rewire .id).mono (Nat.zero_le _), fun _ => rfl⟩

lemma has_const (g : TCGrid) (enc : γ → X) (y : Y) : g.Has enc 0 (fun _ => y) :=
  ⟨fun _ => y, (TC.rewire (.const y)).mono (Nat.zero_le _), fun _ => rfl⟩

namespace Has

lemma mono (hf : g.Has enc k f) (h : k ≤ l) : g.Has enc l f :=
  let ⟨t, r, p⟩ := hf
  ⟨t, r.mono (g.cost_mono h), p⟩

lemma congr {f' : γ → Y} (hf : g.Has enc k f) (h : ∀ a, f a = f' a) :
    g.Has enc k f' := funext h ▸ hf

lemma changeFamily (hf : g.Has enc k f) (e : γ' → γ) :
    g.Has (fun a => enc (e a)) k (fun a => f (e a)) :=
  let ⟨t, r, p⟩ := hf
  ⟨t, r, fun a => p (e a)⟩

lemma pair {f' : γ → Z} (hf : g.Has enc k f) (hf' : g.Has enc l f') :
    g.Has enc (k+l) (fun a => (f a, f' a)) :=
  let ⟨_, r, p⟩ := hf
  let ⟨_, u, q⟩ := hf'
  ⟨_, (r.pair u).mono (g.cost_add ..), fun a => Prod.ext (p a) (q a)⟩

lemma thenTC_of_le {j : Y → Z} {n : ℕ} (hf : g.Has enc k f)
    (hj : TC n j) (h : g.cost k + n ≤ g.cost l) :
    g.Has enc l (fun a => j (f a)) :=
  let ⟨_, r, p⟩ := hf
  ⟨_, (hj.comp r).mono (by rwa [Nat.add_comm]), fun a => congrArg j (p a)⟩

lemma thenTC {j : Y → Z} (hf : g.Has enc k f) (hj : TC (g.cost l) j) :
    g.Has enc (k+l) (fun a => j (f a)) :=
  hf.thenTC_of_le hj (g.cost_add ..)

lemma nextTC {j : Y → Z} (hf : g.Has enc k f)
    (hj : TC (g.N * (g.w*(k+1))^9) j) :
    g.Has enc (k+1) (fun a => j (f a)) :=
  hf.thenTC_of_le hj (g.cost_reserve ..)

lemma rewire {j : Y → Z} (hf : g.Has enc k f) (hj : Rewire j) :
    g.Has enc k (fun a => j (f a)) :=
  hf.thenTC_of_le (.rewire hj) (by simp)

lemma trans {f' : γ → Z} (hf : g.Has enc k f) (hf' : g.Has f l f') :
    g.Has enc (k+l) f' :=
  let ⟨_, u, q⟩ := hf'
  (hf.thenTC u).congr q

lemma pi {A : ι → Type} [∀ i, Bits (A i)] {f : γ → ∀ i, A i} {k : ι → ℕ}
    (hf : ∀ i, g.Has enc (k i) (fun a => f a i)) :
    g.Has enc (∑ᶠ i, k i) f := by
  choose s u q using hf
  exact ⟨fun x i => s i x, (TC.pi u).mono (g.cost_sum ..), fun a => funext fun i => q i a⟩

lemma tc {f : X → Y} (hf : g.Has id k f) : TC (g.cost k) f :=
  let ⟨_, r, p⟩ := hf
  r.congr p

end Has
end Has

private lemma setWidth_rewire (m n : ℕ) :
    Rewire (BitVec.setWidth m : BitVec n → BitVec m) := by
  intro (i : Fin m)
  change Reads (fun x : BitVec n => (x.setWidth m).getLsbD i)
  simp only [BitVec.getLsbD_setWidth, i.isLt, decide_true, Bool.true_and]
  by_cases h : i.val < n
  · exact .inl ⟨(⟨i.val, h⟩ : Fin n), rfl⟩
  · exact .inr ⟨false, funext fun x => BitVec.getLsbD_of_ge x i (by omega)⟩

lemma Has.array {f : γ → ι → Y} {j : Y → Z} (hf : g.Has enc k f) (hj : Rewire j) :
    g.Has enc k (fun a i => j (f a i)) :=
  hf.rewire (j := fun x i => j (x i)) (.pi fun i => hj.comp (.eval i))

lemma Has.toNat' {n : ℕ} {f : γ → ι → BitVec n}
    (hf : g.Has enc k f) (card : Nat.card ι ≤ g.N) (width : n ≤ g.w*k) :
    g.Col enc k (fun a i => (f a i).toNat) where
  card := card
  bound a i := lt_of_lt_of_le (f a i).isLt (Nat.pow_le_pow_right (by decide) width)
  has := (hf.array (setWidth_rewire (g.w*k) n)).congr
    (fun _ => funext fun _ => (BitVec.ofNat_toNat ..).symm)

lemma Has.toNat {n : ℕ} {f : γ → ι → BitVec n}
    (hf : g.Has enc k f) (card : Nat.card ι ≤ g.N) (width : n ≤ g.w*(k+1)) :
    g.Col enc (k+1) (fun a i => (f a i).toNat) :=
  (hf.mono (Nat.le_succ k)).toNat' card width

lemma col_const' (g : TCGrid) (enc : γ → X) (f : ι → ℕ)
    (card : Nat.card ι ≤ g.N) (bound : ∀ i, f i < 2^(g.w*k)) :
    g.Col enc k (fun _ => f) where
  card := card
  bound _ := bound
  has := (g.has_const enc _).mono (Nat.zero_le _)

lemma col_const (g : TCGrid) (enc : γ → X) (f : ι → ℕ)
    (card : Nat.card ι ≤ g.N) (bound : ∀ i, f i < 2^g.w) :
    g.Col enc 1 (fun _ => f) :=
  g.col_const' enc f card (by simpa)

namespace Col

variable {f : γ → ι → ℕ}

lemma congr {f' : γ → ι → ℕ} (hf : g.Col enc k f) (h : ∀ a i, f a i = f' a i) :
    g.Col enc k f' := (funext fun a => funext (h a)) ▸ hf

lemma changeFamily (hf : g.Col enc k f) (e : γ' → γ) :
    g.Col (fun a => enc (e a)) k (fun a => f (e a)) where
  card := hf.card
  bound _ := hf.bound _
  has := hf.has.changeFamily e

lemma reindex (hf : g.Col enc k f) (p : ι' → ι) (card : Nat.card ι' ≤ g.N) :
    g.Col enc k (fun a j => f a (p j)) where
  card := card
  bound a j := hf.bound a (p j)
  has := hf.has.rewire (j := fun x j => x (p j)) (.pi fun j => .eval (p j))

lemma toBitVec (hf : g.Col enc k f) (n : ℕ) :
    g.Has enc k (fun a i => BitVec.ofNat n (f a i)) := by
  apply (hf.has.array (setWidth_rewire n _)).congr
  intro a
  funext i
  rw [← BitVec.ofNat_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hf.bound a i)]

lemma recover (hf : g.Col enc k f) (h : k ≤ l) (a i) :
    (BitVec.ofNat (g.w*l) (f a i)).toNat = f a i := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ((hf.bound a i).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)))

lemma mono (hf : g.Col enc k f) (h : k ≤ l) : g.Col enc l f :=
  (((hf.toBitVec (g.w*l)).mono h).toNat' hf.card le_rfl).congr (hf.recover h)

end Col

lemma Has.transCol {f : γ → Y} {f' : γ → ι → ℕ}
    (hf : g.Has enc k f) (hf' : g.Col f l f') : g.Col enc (k+l) f' :=
  have h := Nat.le_add_left l k
  ((hf.trans (hf'.toBitVec (g.w*(k+l)))).toNat' hf'.card le_rfl).congr (hf'.recover h)

lemma large' (g : TCGrid) (k : ℕ) : 1000 ≤ g.w*(k+1) :=
  g.large.trans (Nat.le_mul_of_pos_right _ (by omega))

lemma Has.bool {f : γ → ι → Bool} (hf : g.Has enc k f) (card : Nat.card ι ≤ g.N) :
    g.Col enc (k+1) (fun a i => (f a i).toNat) := by
  have hb : Rewire BitVec.ofBool := by
    intro (i : Fin 1)
    have : i = 0 := Subsingleton.elim ..
    subst i
    exact .inl ⟨(), funext (by decide)⟩
  exact ((hf.array hb).toNat card ((by decide : 1 ≤ 1000).trans (g.large' k))).congr
    (by intro a i; cases f a i <;> rfl)

lemma Has.of_bool {f : γ → ι → Bool}
    (h : g.Col enc k (fun a i => (f a i).toNat)) : g.Has enc k f := by
  have h0 : Rewire (fun x : BitVec 1 => x.getLsbD 0) :=
    fun _ => .inl ⟨(0 : Fin 1), rfl⟩
  apply ((h.toBitVec 1).array h0).congr
  intro a
  funext i
  cases f a i <;> rfl

lemma Has.of_bits {f : γ → Y}
    (h : g.Col enc k (fun a i => (bits (f a) i).toNat)) : g.Has enc k f :=
  ((Has.of_bool h).rewire .ofBits).congr (fun _ => Equiv.symm_apply_apply ..)

lemma Has.bits {f : γ → Y} (hf : g.Has enc k f) (hwidth : width Y ≤ g.N) :
    g.Col enc (k+1) (fun a i => (bits (f a) i).toNat) :=
  (hf.rewire .bitFunc).bool hwidth

end OAI.Geometry.Langlands.EF.TCGrid
