module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.decay.Decay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Rare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.PadLayers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Prediction

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Carry control

* Borrow and formula for subtraction across a band cut.
* Predicting borrow by ignoring little digits of one label.
* Predicting upper digits of a difference or of a compatible linear image.
-/

open Info Set

namespace Band
variable (b : Band)

def borrow (x y : b.Label) : ZMod 2 := if b.decode x < b.decode y then 1 else 0

lemma decode_sub_grid (x y : b.Label) :
    b.decode (x-y) - (b.decode x - b.decode y) ∈ dyGrid b.hi := by
  rw [← b.encode_eq (b.decode_grid _) (sub_mem (b.decode_grid _) (b.decode_grid _)),
    b.encode_sub _ (b.decode_grid _)]
  simp

lemma decode_sub (x y : b.Label) :
    b.decode (x-y) = b.decode x - b.decode y + (b.borrow x y).val * (2:ℝ)^b.hi := by
  apply dyGrid_unique _ (b.decode_box _)
  · obtain ⟨hx,hx'⟩ := b.decode_box x
    obtain ⟨hy,hy'⟩ := b.decode_box y
    rw [borrow]
    split <;> simp only [ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul] <;> constructor <;> linarith
  · rw [← sub_sub]
    exact sub_mem (b.decode_sub_grid x y) (mem_dyGrid.mpr ⟨(b.borrow x y).val, by simp⟩)

lemma stride_grid {j : ℤ} (hj : b.lo ≤ j) (z : ZMod 2) :
    b.decode (b.stride j z) - ↑z.val * (2:ℝ)^j ∈ dyGrid b.hi := by
  rw [← neg_sub]
  exact neg_mem (b.decode_encode_grid (dyGrid_anti hj
    (mem_dyGrid.mpr ⟨z.val, by simp⟩)))

variable {b c d : Band}

lemma Split.borrow_sub (h : b.Split c d) (x y : c.Label) (u v : d.Label) :
    h.equiv.symm (x,u) - h.equiv.symm (y,v) =
      h.equiv.symm (x-y,u-v - d.stride d.lo (c.borrow x y)) := by
  rw [← b.encode_decode (h.equiv.symm (x,u)), ← b.encode_decode (h.equiv.symm (y,v)),
    ← b.encode_sub _ (b.decode_grid _),
    ← b.encode_decode (h.equiv.symm (x-y,_))]
  apply b.encode_congr
  simp only [h.decode_symm, c.decode_sub, h.seam, h.hi]
  convert sub_mem (d.stride_grid le_rfl (c.borrow x y))
    (add_mem (d.decode_sub_grid u v) (d.decode_sub_grid (u-v) (d.stride d.lo (c.borrow x y))))
    using 1
  abel

def high (b : Band) (k : ℤ) (x : b.Label) : b.Label :=
  b.extract (b.upper k) ((b.upper k).extract b x)

lemma high_of_le {k} (hk : k ≤ b.lo) (x : b.Label) : b.high k x = x := by
  have : b.upper k = b := by ext <;> simp; omega
  rw [high, this, extract_self, extract_self]

variable (b)

lemma high_err (k : ℤ) (x : b.Label) :
    b.decode x - b.decode (b.high k x) ∈ Ico (0:ℝ) (2^k) := by
  by_cases hk : k ≤ b.lo
  · rw [high_of_le hk, sub_self]
    exact ⟨le_rfl, by positivity⟩
  rw [high, decode_extract (b.split k).right, ← (b.split k).decode x, add_sub_cancel_right]
  obtain ⟨h,h'⟩ := (b.lower k).decode_box ((b.lower k).extract b x)
  exact ⟨h,h'.trans_le (zpow_right_mono₀ (by norm_num) (by rw [lower_hi]; omega))⟩

lemma borrow_err (k : ℤ) (x y : b.Label) (h : b.borrow x y ≠ b.borrow (b.high k x) y) :
    b.decode (x-y) < 2^k := by
  obtain ⟨h1,h2⟩ := b.high_err k x
  rw [b.decode_sub]
  unfold borrow at *
  split_ifs at h ⊢ <;> try exact (h rfl).elim
  · linarith
  · simp; linarith

variable {X : Type*} [Finite X] {b}

lemma mis_borrow (k : ℤ) {f g : X → b.Label} (h : UniformLaw (fun x => f x - g x)) :
    prob (fun x => b.borrow (f x) (g x) ≠ b.borrow (b.high k (f x)) (g x)) ≤
      2^k / 2^b.hi := by
  rcases le_total k b.lo with hk | hk
  · simp [high_of_le hk]
    positivity
  have he := b.prob_jump (k := b.hi) le_rfl
    (neg_mem (dyGrid_anti hk (two_mem_dyGrid k)))
  rw [abs_neg, abs_of_pos (by positivity), ← h.prob] at he
  refine (prob_mono ?_).trans he
  intro x hx
  have hb := b.borrow_err _ _ _ hx
  rw [jump]
  refine (sub_neg.mpr (lt_of_lt_of_le (b := 0) ?_ ?_)).ne
  · rw [Int.floor_lt, Int.cast_zero]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  · exact Int.floor_nonneg.mpr (div_nonneg (b.decode_box _).1 (by positivity))

lemma mis_bit (j : ℤ) {t : ℝ} (ht : 0 ≤ t)
    {y z : X → b.Label} (hy : UniformLaw y)
    (ha : ∀ x, ∃ d : ℝ, |d| ≤ t ∧ b.decode (y x) - b.decode (z x) - d ∈ dyGrid b.hi) :
    prob (fun x => b.bit j (y x) ≠ b.bit j (z x)) ≤ 2*t / 2^j := by
  by_cases hj : single j ≤ b
  · have he := mispredict_label hj ht hy (z := z) (by
      intro x
      obtain ⟨d,hd,e⟩ := ha x
      exact ⟨d,hd,dyGrid_anti hj.2 e⟩)
    exact (prob_mono (fun x h e => h (by rw [bit_extract_single, bit_extract_single,e]))).trans he
  · simp [bit_absent hj]
    positivity

lemma mis_diff (k j : ℤ) {f g : X → b.Label} (h : UniformLaw (fun x => f x - g x)) :
    prob (fun x => b.bit j (f x - g x) ≠ b.bit j (b.high k (f x) - g x)) ≤
      2 * 2^k / 2^j := by
  apply mis_bit j (by positivity) h
  intro x
  obtain ⟨h1,h2⟩ := b.high_err k (f x)
  refine ⟨_, (abs_of_nonneg h1).trans_le h2.le, ?_⟩
  convert sub_mem (b.decode_sub_grid (f x) (g x))
    (b.decode_sub_grid (b.high k (f x)) (g x)) using 1
  abel

end Band

namespace Labels
variable {α : Type*} (b c : α → Band)

/-- Correction to high digits upon subtracting across a cut. -/
def borrowShift (x y : Labels b) : Labels c :=
  fun i => (c i).stride (c i).lo ((b i).borrow (x i) (y i))

/-- Truncate to ≥k. -/
def chop (k : ℤ) (x : Labels b) : Labels b := fun i => (b i).high k (x i)

lemma chop_eq (k : ℤ) (x : Labels b) :
    chop b k x = extract b (above b k) (extract (above b k) b x) := rfl

lemma chop_err (k : ℤ) (x : Labels b) (i : α) :
    decode b x i - decode b (chop b k x) i ∈ Ico (0:ℝ) (2^k) :=
  (b i).high_err k _

variable {a b c : α → Band}

lemma Split.borrow_sub (h : Split a b c) (x y : Labels b) (u v : Labels c) :
    h.equiv.symm (x,u) - h.equiv.symm (y,v) =
      h.equiv.symm (x-y,u-v - borrowShift b c x y) := by
  funext i
  exact (h i).borrow_sub (x i) (y i) (u i) (v i)

lemma uniform_diff [Finite α] (b : α → Band) (i : α) :
    UniformLaw (fun z : Labels b × Labels b => z.1 i - z.2 i) :=
  (UniformLaw.eval (fun i => (b i).Label) i).comp
    (show UniformLaw (fun z : Labels b × Labels b => z.1 - z.2) from
      UniformLaw.bindRight (f := fun y x => x-y)
        (fun y => UniformLaw.relabel (Equiv.subRight y)))

open Matrix
variable [Fintype α] {g : Matrix α α ℝ}

/-- Entry bound ⇒ coordinate sup bound. -/
lemma box_mul {β : Type*} {g : Matrix β α ℝ} {B t : ℝ} (hg : ∀ i j, |g i j| ≤ B) {x : α → ℝ}
    (hx : ∀ i, |x i| ≤ t) (i : β) :
    |(g *ᵥ x) i| ≤ Fintype.card α * (B*t) := by
  refine (Finset.abs_sum_le_sum_abs (fun j => g i j * x j) Finset.univ).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    (abs_mul ..).trans_le (mul_le_mul (hg i j) (hx j) (abs_nonneg _)
      ((abs_nonneg _).trans (hg i j))))

variable [DecidableEq α]

lemma mis_run (h : FitsBands g b c) {B : ℝ} (hg : ∀ i j, |g i j| ≤ B)
    (k j : ℤ) (i : α) :
    prob (fun x => (c i).bit j (h.map x i) ≠ (c i).bit j (h.map (chop b k x) i)) ≤
      2 * (Fintype.card α * (B * 2^k)) / 2^j := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hg i i)
  apply Band.mis_bit j (by positivity)
    ((UniformLaw.eval (fun i => (c i).Label) i).comp (UniformLaw.relabel h.map.toEquiv))
  intro x
  let y := chop b k x
  refine ⟨(g *ᵥ (decode b x - decode b y)) i, box_mul hg (fun i => ?_) _, ?_⟩
  · exact (abs_of_nonneg (chop_err b k x i).1).trans_le (chop_err b k x i).2.le
  · have m z : (g *ᵥ decode b z) i - (c i).decode (h.map z i) ∈ dyGrid (c i).hi :=
      high c (h.low.fwd.mulVec (low b z)) i
    change (c i).decode (h.map x i) - (c i).decode (h.map y i) - _ ∈ _
    rw [mulVec_sub, Pi.sub_apply]
    convert sub_mem (m y) (m x) using 1
    abel

end Labels

namespace decay

variable {X : Type*} [Finite X] [Nonempty X]

def fair (B : ℝ) := scale 2 (scale 2 (scale B (Real.log 2)⁻¹))

lemma shannon_bit {B : ℝ} (hB : 0 ≤ B) {d : ℝ}
    (p : X → Prop) (hp : prob p ≤ B * (2:ℝ)^(-d)) :
    shannon p ≤ decay (fair B) d := by
  rw [shannon_pred]
  apply entropy_le
  by_cases hd : 0 ≤ d
  · exact hp.trans ((mul_le_mul_of_nonneg_left (two_pow_le _ hd) hB).trans (mul_le ..))
  · simp [decay, max_eq_left (le_of_not_ge hd)]
    exact .inl (prob_le_one p)

private lemma bitcases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private lemma pair_cases (a b c d : ZMod 2)
    (h : (a = 0 ∧ b = 1) = (c = 0 ∧ d = 1))
    (h' : (a = 1 ∧ b = 0) = (c = 1 ∧ d = 0)) :
    (a = b ∧ c = d) ∨ (a = c ∧ b = d) := by
  rcases bitcases a with rfl|rfl <;> rcases bitcases b with rfl|rfl <;>
    rcases bitcases c with rfl|rfl <;> rcases bitcases d with rfl|rfl <;> simp_all

def mismatch (B : ℝ) := plus (fair B) (fair B)

lemma shannon_mismatch {G : Type*} [AddGroup G] {B d : ℝ} (hB : 0 ≤ B)
    (f g : X → ZMod 2) (h : prob (fun x => f x ≠ g x) ≤ B * (2:ℝ)^(-d))
    (w : ZMod 2 → G) :
    shannon (fun x => w (f x) - w (g x)) ≤ decay (mismatch B) d := by
  let p x := f x = 0 ∧ g x = 1
  let q x := f x = 1 ∧ g x = 0
  have hf : Determines (both p q) (fun x => w (f x) - w (g x)) := by
    intro x y hxy
    rcases pair_cases (f x) (g x) (f y) (g y)
      (congrArg Prod.fst hxy) (congrArg Prod.snd hxy) with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
  refine hf.le.trans ((shannon_both_le ..).trans
    ((add_le_add (shannon_bit hB p ?_) (shannon_bit hB q ?_)).trans (add_le ..)))
  · exact (prob_mono (fun x hx => by rw [hx.1,hx.2]; decide)).trans h
  · exact (prob_mono (fun x hx => by rw [hx.1,hx.2]; decide)).trans h

lemma z_diff (j k : ℤ) : (2:ℝ)^(-((j:ℝ)-k)) = 2^k / 2^j := by
  rw [neg_sub, Real.rpow_sub (by norm_num), Real.rpow_intCast, Real.rpow_intCast]

end decay

namespace Labels
variable {α : Type*}

def errorRate (α : Type*) (B : ℝ) :=
  decay.scale (Nat.card α) (decay.mismatch B)

lemma shannon_borrowShift [Finite α] (b c : α → Band)
    (j k : ℤ) (hj : ∀ i, j ≤ (b i).hi) :
    shannon (fun x : Labels b × Labels b =>
      borrowShift b c x.1 x.2 - borrowShift b c (chop b k x.1) x.2) ≤
      decay (errorRate α 1) (j-k) := by
  let := Fintype.ofFinite α
  rw [errorRate, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine (shannon_pi _).trans (decay.sum_same _ (fun i _ => ?_))
  refine decay.shannon_mismatch (by norm_num)
    (fun x : Labels b × Labels b => (b i).borrow (x.1 i) (x.2 i))
    (fun x => (b i).borrow (chop b k x.1 i) (x.2 i)) ?_
    ((c i).stride (c i).lo)
  rw [one_mul, decay.z_diff]
  exact (Band.mis_borrow k (uniform_diff b i)).trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (zpow_right_mono₀ (by norm_num) (hj i)))

lemma shannon_toggle_diff [Finite α] (b : α → Band)
    (j k : ℤ) (m : α → ZMod 2) :
    shannon (fun x : Labels b × Labels b =>
      toggle b j m (x.1 - x.2) - toggle b j m (chop b k x.1 - x.2)) ≤
      decay (errorRate α 2) (j-k) := by
  let := Fintype.ofFinite α
  rw [errorRate, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine (shannon_pi _).trans (decay.sum_same _ (fun i _ => ?_))
  refine decay.shannon_mismatch (by norm_num)
    (fun x : Labels b × Labels b => (b i).bit j (x.1 i - x.2 i))
    (fun x => (b i).bit j (chop b k x.1 i - x.2 i)) ?_ (m i * ·)
  rw [decay.z_diff, ← mul_div_assoc]
  exact Band.mis_diff k j (uniform_diff b i)

lemma shannon_toggle_map [Fintype α] [DecidableEq α]
    {b c : α → Band} {g : Matrix α α ℝ}
    (h : FitsBands g b c) {B : ℝ} (hg : ∀ i j, |g i j| ≤ B)
    (j k : ℤ) (m : α → ZMod 2) :
    shannon (fun x => toggle c j m (h.map x) -
      toggle c j m (h.map (chop b k x))) ≤
      decay (errorRate α (2 * Fintype.card α * B)) (j-k) := by
  rw [errorRate, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine (shannon_pi _).trans (decay.sum_same _ (fun i _ => ?_))
  have hB : 0 ≤ B := (abs_nonneg _).trans (hg i i)
  refine decay.shannon_mismatch (by positivity)
    (fun x => (c i).bit j (h.map x i))
    (fun x => (c i).bit j (h.map (chop b k x) i)) ?_ (m i * ·)
  rw [decay.z_diff, Finset.card_univ]
  exact (mis_run h hg k j i).trans_eq (by ring)

end Labels
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
