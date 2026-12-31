module

public import OAI.Geometry.Langlands.EF.Tag.Stock.StockOps
import OAI.Geometry.Langlands.EF.FS.FastSum
import OAI.Geometry.Langlands.EF.Rewire.Repack
import OAI.Geometry.Langlands.EF.DSLClosure

/-!
# Building the ladder

At rung `i`, the address length is `g` and the gauge parameter `q`.
Each step decreases `g` by a constant factor and increases `q` by
a **much smaller** constant factor. This maintains log efficiency,
and our exact constants allow precise tag counts all the way through.

## Stock of tags
-/

noncomputable section

@[expose] public section

namespace OAI.Geometry.Langlands.EF.Tag

/-- Stock of one tagged permutation. -/
def single (g w : ℕ) : Stock where
  Port := TagPins g w
  value := tag

/-- Stock of many tagged permutations. -/
def tags (N g w : ℕ) := (single g w).copies (Fin N)

def length (g w : ℕ) := 2 ^ g * (g + (w + w))

variable {N g w w' : ℕ}

lemma width_single : width (single g w).Port = length g w := by
  change width (TagPins g w) = _
  unfold TagPins
  rw [width_fun, Bits.card]
  simp [length]

lemma width_tags : width (tags N g w).Port = N * length g w := by
  change width (Fin N → (single g w).Port) = _
  rw [width_fun, width_single, Nat.card_fin]

private lemma extendOne (hw : w ≤ w') :
    ∃ f : TagPins g w → TagPins g w', Rewire f ∧ ∀ x, tag (f x) = tag x := by
  obtain ⟨e, re, inj⟩ : ∃ e : BitVec w → BitVec w', Rewire e ∧ Function.Injective e :=
    Rewire.exists_injective (by simpa)
  refine ⟨fun p i => ((p i).1, e (p i).2.1, e (p i).2.2), ?_, ?_⟩
  · exact .pi fun i =>
      (Rewire.fst.pair ((re.comp (Rewire.fst.comp .snd)).pair
        (re.comp (Rewire.snd.comp .snd)))).comp (.eval i)
  · intro x
    simp only [tag, inj.eq_iff]

set_option backward.isDefEq.respectTransparency.types false in
lemma extendTags {m : ℕ} (hm : m ≤ N) (hw : w ≤ w') :
    (tags N g w').Makes (N * length g w') 0 (tags m g w).value := by
  obtain ⟨f, rf, hf⟩ := extendOne (g := g) hw
  -- Append fixed unused copies.
  obtain ⟨e⟩ : Nonempty (Fin m ⊕ Fin (N - m) ≃ Fin N) :=
    Finite.card_eq.mp (by rw [Nat.card_sum, Nat.card_fin, Nat.card_fin,
      Nat.card_fin, Nat.add_sub_cancel' hm])
  let p : TagPins g w' := fun i => (i, 0, 0)
  have hi : Function.Bijective (fun i : BitVec g => i) := Function.bijective_id
  have hp : tag p = 1 := by simp [tag, p, hi]
  let k (x : Fin m → TagPins g w) := Sum.elim (fun i => f (x i)) (fun _ : Fin (N - m) => p)
  have rk (i) : Rewire (fun x => k x i) := by
    cases i with
    | inl i => exact rf.comp (.eval i)
    | inr i => exact .const p
  rw [← width_tags]
  refine ((Stock.Makes.refl _).rewire (Rewire.pi fun i => rk (e.symm i))).congr ?_
  intro x
  change (∏ᶠ i, tag (k x (e.symm i))) = ∏ᶠ i, tag (x i)
  rw [← finprod_comp_equiv e, FS.prod_sum_type]
  simp [k, hf, hp]

variable {α : Type} [Bits α] {T : α → ℤ} {v : ℕ}

/-- To get our initial stock, pad payload length and count. -/
lemma pad {b : ℕ} (ht : HasTag g w b v T)
    (hw : w ≤ w') (pw : 0 < w) (hb : b ≤ N * w * 2 ^ g) :
    (tags N g w').Makes (v + 2 * (N * length g w')) (v + 2 * (N * length g w')) T := by
  obtain ⟨m, F, hm, hF, he⟩ := ht
  have h₁ : (tags m g w).Makes v v T := Stock.makes_iff.mpr ⟨F, hF.box, he⟩
  have hm' : m ≤ N := Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right (hm.trans hb) (pow_pos (by decide) _)) pw
  have hle : width (tags m g w).Port ≤ N * length g w' := by
    rw [width_tags]
    exact Nat.mul_le_mul hm' (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add hw hw) _))
  exact (h₁.plug (extendTags hm' hw)).mono (by omega) (by omega)

/-- At small address lengths, we'll just realize tags directly. -/
lemma closeTags {h P : ℕ} (ht : (tags N g w).Makes v h T)
    (hp : TV P (tag (g := g) (w := w))) :
    TV (v + N * P + N * length g w) T := by
  rw [← width_tags]
  apply ht.tv
  have hprod := TBox.finprod₀ (fun i : Fin N => hp.box.rewire
    (Rewire.eval (A := fun _ => TagPins g w) i))
  rw [Nat.card_fin] at hprod
  exact hprod.tv

end OAI.Geometry.Langlands.EF.Tag

/-!
## Local reductions (interface)

`CellTheorem` and `RawTags` will suffice to get complete schedules.
-/

namespace OAI.Geometry.Langlands.EF.Tag

open Filter

/-- Gauge per tag (up to constant factor). -/
def weight (g : ℕ) := 2 ^ 16 * g * 2 ^ g

/-- Number of tiles per tag, when going from `g = S * u` to `u`. -/
def tiles (S g u : ℕ) := 2 ^ 16 * S * 2 ^ (g - u)

lemma split_weight {S g u : ℕ} (hS : 0 < S) (hg : g = S * u) :
    weight g = tiles S g u * (u * 2 ^ u) := by
  have le : u ≤ g := hg ▸ Nat.le_mul_of_pos_left _ hS
  have he : 2 ^ (g - u) * 2 ^ u = (2 : ℕ) ^ g := by
    rw [← pow_add, Nat.sub_add_cancel le]
  unfold weight tiles
  rw [← he]
  subst g
  ac_rfl

def CellAt (s : Scale) (k S W C f H : ℕ) (d : ℝ) : Prop :=
  ∀ (g u : ℕ), g = S * u → s.t ≤ u → g ≤ s.h →
    (∃ r : ℕ, u = 2 ^ r) →
  ∀ (q b N : ℕ), 2 ≤ q → q ≤ s.t ^ 7 → 0 < b → b ≤ s.T →
    vol s q b = C * (N * weight g) →
  ∀ {α : Type} [Bits α] (T : α → ℤ),
    Ready s q b H (tags N g (W * g)) T →
    Expands s k q b f H d T
      (tags (128 * ((f * q ^ k) * (N * tiles S g u))) u (W * u))

def CellTheorem (k : ℕ) : Prop :=
  ∀ L S : ℕ, 100 ≤ L → 1 ≤ S →
    ∃ (W a c : ℕ) (d : ℝ), 0 < W ∧ 1 + 4 * W ≤ 2 ^ a ∧ 0 < d ∧
      ∀ᶠ n in atTop, CellAt ⟨L, n⟩ k S W (2 ^ a) (2 ^ c) (100 * k) d

/-- Ordinary realization with polynomial loss. -/
def RawTags : Prop :=
  ∀ W : ℕ, ∀ᶠ g in atTop, TV (weight g * g ^ 3) (tag (g := g) (w := W * g))

end OAI.Geometry.Langlands.EF.Tag

end

/-!
## Building the schedule
-/

namespace OAI.Geometry.Langlands.EF.Tag.Ladder

def J (s : Scale) := s.n / 32

@[expose] public def S (L : ℕ) : ℕ := 2 ^ ((100 * L - 1) * 32)

def g (s : Scale) (i : ℕ) : ℕ := 2 ^ (s.n + (100 * s.L - 1) * (s.n - 32 * i))

def q (s : Scale) (i : ℕ) : ℕ := 2 ^ (s.n * 5 + 23 * i)

variable {s : Scale} {i k : ℕ}

public lemma S_pos {L : ℕ} : 0 < S L := pow_pos (by decide) _

lemma g_zero (hL : 100 ≤ s.L) : g s 0 = s.h := by
  rw [g, s.h_eq, s.b_eq, s.t_eq, ← pow_mul, ← pow_mul]
  congr 1
  rw [mul_zero, Nat.sub_zero, ← one_add_mul, Nat.add_sub_cancel' (by omega)]
  ac_rfl

lemma g_step (hi : i < J s) : g s i = S s.L * g s (i + 1) := by
  unfold J at hi
  rw [g, S, g, ← pow_add]
  have e : s.n - 32 * i = 32 + (s.n - 32 * (i + 1)) := by omega
  rw [e, mul_add]
  ac_rfl

lemma g_lo : s.t ≤ g s i := by
  rw [s.t_eq]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)

lemma g_hi (hL : 100 ≤ s.L) : g s i ≤ s.h := by
  rw [← g_zero hL]
  unfold g
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

lemma g_final : g s (J s) ≤ s.t * S s.L := by
  rw [s.t_eq, S, ← pow_add]
  have : s.n - 32 * J s ≤ 32 := by unfold J; omega
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _)

lemma q_zero : q s 0 = s.t ^ 5 := by rw [s.t_eq, q, mul_zero, add_zero, pow_mul]

lemma q_step : q s (i + 1) = ratio * q s i := by
  rw [q, q, ratio, ← pow_add]
  exact congrArg (fun n => (2 : ℕ) ^ n) (by omega)

lemma q_lo : s.t ^ 4 ≤ q s i := by
  rw [s.t_eq, ← pow_mul, q]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma q_dvd (hi : i ≤ J s) : q s i ∣ s.t ^ 7 := by
  rw [s.t_eq, ← pow_mul, q]
  exact pow_dvd_pow _ (by unfold J at hi; omega)

lemma q_hi (hi : i ≤ J s) : q s i ≤ s.t ^ 7 :=
  Nat.le_of_dvd (by rw [s.t_eq, ← pow_mul]; exact pow_pos (by decide) _) (q_dvd hi)

lemma short : J s ≤ s.n := Nat.div_le_self ..

variable {W C f H : ℕ}

/-- Replica counts survive the whole ladder: the stock of workers
is divisible enough. -/
lemma replicas (hd : s.H * (f * (s.t ^ 7) ^ k) ^ s.n ∣ s.T) :
    ∃ b m : ℕ → ℕ,
      b 0 = 1 ∧
      (∀ i, b (i + 1) = f * q s i ^ k * b i) ∧
      (∀ i ≤ J s, m i * b i = s.T) ∧
      s.H ∣ m (J s) := by
  let b : ℕ → ℕ := Nat.rec 1 (fun i v => f * q s i ^ k * v)
  let F := f * (s.t ^ 7) ^ k
  have aux (i) (hi : i ≤ J s) : b i ∣ F ^ i := by
    induction i with
    | zero => exact one_dvd _
    | succ i ih =>
      rw [pow_succ']
      have h : i ≤ J s := Nat.le_of_succ_le hi
      exact mul_dvd_mul (mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd (q_dvd h) k)) (ih h)
  have h (i) (hi : i ≤ J s) : s.H * b i ∣ s.T :=
    (mul_dvd_mul dvd_rfl ((aux i hi).trans (pow_dvd_pow _ (hi.trans short)))).trans hd
  refine ⟨b, fun i => s.T / b i, rfl, fun _ => rfl, fun i hi => Nat.div_mul_cancel
    ((dvd_mul_left _ _).trans (h i hi)), ?_⟩
  exact Nat.dvd_div_of_mul_dvd (by rw [mul_comm]; exact h _ le_rfl)

/-- Tag counts evolve as required, thanks to
`ratio = 128 * 2 ^ 16`. -/
lemma counts (hL : 100 ≤ s.L) (hd : C * weight s.h ∣ s.t ^ 5 * s.r)
    {b : ℕ → ℕ} (b₀ : b 0 = 1) (hb : ∀ i, b (i + 1) = f * q s i ^ k * b i) :
    ∃ N : ℕ → ℕ,
      (∀ i, N (i + 1) = 128 *
        ((f * (q s i) ^ k) * (N i * tiles (S s.L) (g s i) (g s (i + 1))))) ∧
      ∀ i ≤ J s, vol s (q s i) (b i) = C * (N i * weight (g s i)) := by
  obtain ⟨N₀, e⟩ := hd
  let next i n := 128 * ((f * (q s i) ^ k) * (n * tiles (S s.L) (g s i) (g s (i + 1))))
  let N : ℕ → ℕ := Nat.rec N₀ next
  refine ⟨N, fun _ => rfl, fun i hi => ?_⟩
  induction i with
  | zero =>
    rw [vol, q_zero, b₀, g_zero hL, one_mul, e]
    change _ = C * (N₀ * _)
    ac_rfl
  | succ i ih =>
    have enlarge : vol s (q s (i + 1)) (b (i + 1)) =
        ratio * (f * q s i ^ k) * vol s (q s i) (b i) := by
      rw [q_step, hb]
      unfold vol
      ac_rfl
    have step : N (i + 1) = next i (N i) := rfl
    rw [enlarge, ih (Nat.le_of_succ_le hi), split_weight S_pos (g_step hi),
      show ratio = 128 * 2 ^ 16 from rfl, step]
    unfold next weight
    ac_rfl

lemma length_le (h : 1 + 4 * W ≤ C) {g : ℕ} :
    length g (W * g) ≤ C * weight g := by
  calc
    _ = (1 + (W + W)) * (g * 2 ^ g) := by
      rw [length, ← mul_assoc, add_mul, add_mul W W g, one_mul, mul_comm]
    _ ≤ C * weight g := by
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_left _ (by decide)))

variable {α : Type} [Bits α] {T : α → ℤ} {N : ℕ}

lemma start (h : 1 + 4 * W ≤ C) (hW : 0 < W) (hH : 3 ≤ H)
    (large : C * 2 ^ 16 ≤ s.t)
    (e : vol s (s.t ^ 5) 1 = C * (N * weight s.h))
    (ht : HasTag s.h s.h (s.r * s.t ^ 4) (s.r * s.t ^ 4) T) :
    Ready s (s.t ^ 5) 1 H (tags N s.h (W * s.h)) T := by
  let v := vol s (s.t ^ 5) 1
  have t3 : 3 ≤ s.t := (show 3 ≤ C * 2 ^ 16 by
    exact le_trans (by decide : 3 ≤ 2 ^ 16) (Nat.le_mul_of_pos_left _ (by omega))).trans large
  have hv : s.t * (s.r * s.t ^ 4) = v := by
    unfold v vol
    rw [one_mul, pow_succ s.t 4]
    ac_rfl
  have enough : s.r * s.t ^ 4 ≤ N * s.h * 2 ^ s.h := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < s.t by omega)
    rw [hv]
    have : v = (C * 2 ^ 16) * (N * s.h * 2 ^ s.h) := by
      unfold v
      rw [e, weight]
      ac_rfl
    exact this.le.trans (Nat.mul_le_mul_right _ large)
  have hpos : 0 < s.h := by
    rw [s.h_eq, s.b_eq, s.t_eq, ← pow_mul, ← pow_mul]
    exact pow_pos (by decide) _
  have bill : s.r * s.t ^ 4 + 2 * (N * length s.h (W * s.h)) ≤ 3 * v := by
    rw [show 3 = 1 + 2 from rfl, add_mul]
    apply Nat.add_le_add
    · rw [one_mul, ← hv]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · unfold v
      rw [e, mul_left_comm C]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (length_le h))
  exact (pad ht (Nat.le_mul_of_pos_left _ hW) hpos enough).mono
    (bill.trans (Nat.mul_le_mul_right _ t3))
    (bill.trans (Nat.mul_le_mul_right _ hH))

lemma finish (h : 1 + 4 * W ≤ C) {g q b : ℕ}
    (hq : q ≤ s.t ^ 7)
    (e : vol s q b = C * (N * weight g))
    (tagTV : TV (weight g * g ^ 3) (tag (g := g) (w := W * g)))
    (room : s.t + g ^ 3 + 1 ≤ s.t ^ 5)
    (ht : Ready s q b H (tags N g (W * g)) T) :
    TV (b * s.r * s.t ^ 12) T := by
  apply (closeTags ht tagTV).mono
  calc
    _ ≤ (s.t + g ^ 3 + 1) * vol s q b := by
      rw [add_mul, add_mul]
      refine Nat.add_le_add (Nat.add_le_add le_rfl ?_) ?_
      · rw [e, ← mul_assoc, mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
      · rw [e, one_mul, mul_left_comm C]
        exact Nat.mul_le_mul_left _ (length_le h)
    _ ≤ s.t ^ 5 * (s.t ^ 7 * (b * s.r)) := Nat.mul_le_mul room (Nat.mul_le_mul_right _ hq)
    _ = _ := by rw [← mul_assoc, ← pow_add, mul_comm]

public theorem schedule (hL : 100 ≤ s.L)
    (h : 1 + 4 * W ≤ C) (hW : 0 < W) (hH : 3 ≤ H)
    {d : ℝ} (cell : CellAt s k (S s.L) W C f H d)
    (raw : ∀ g ≥ s.t, TV (weight g * g ^ 3) (tag (g := g) (w := W * g)))
    (ht : 2 ≤ s.t) (large : C * 2 ^ 16 ≤ s.t)
    (room : s.t + (s.t * S s.L) ^ 3 + 1 ≤ s.t ^ 5)
    (rep : s.H * (f * (s.t ^ 7) ^ k) ^ s.n ∣ s.T)
    (top : C * weight s.h ∣ s.t ^ 5 * s.r) :
    Nonempty (Schedule s k f H d) := by
  obtain ⟨b, m, b₀, hb, size, reps⟩ := replicas rep
  obtain ⟨N, step, count⟩ := counts hL top b₀ hb
  have pos : 0 < s.T := by rw [s.T_eq]; exact pow_pos (by decide) _
  have dvd (i) (hi : i ≤ J s) : b i ∣ s.T := by
    rw [← size i hi]; exact dvd_mul_left _ _
  refine ⟨{
    J := J s, q := q s, b := b, m := m
    stock i := tags (N i) (g s i) (W * g s i)
    short := short, size := size, lo := fun _ _ => q_lo, hi := fun _ => q_hi
    b₀ := b₀, replicas := reps, q_succ := fun _ _ => q_step
    b_succ := fun i _ => hb i
    m_succ := ?_, start := ?_, expand := ?_, finish := ?_
  }⟩
  · intro i hi
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos (dvd i hi.le) pos)
    rw [mul_assoc, ← hb, size i hi.le, size _ hi]
  · intro α _ R hr
    have c := count 0 (Nat.zero_le _)
    rw [q_zero, g_zero hL, b₀] at c ⊢
    exact start h hW hH large c hr
  · intro i hi α _ R hr
    have hq : 2 ≤ q s i := ht.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans q_lo)
    rw [step]
    exact cell _ _ (g_step hi) g_lo (g_hi hL) ⟨_, rfl⟩ _ _ _
      hq (q_hi hi.le) (Nat.pos_of_dvd_of_pos (dvd i hi.le) pos)
      (Nat.le_of_dvd pos (dvd i hi.le)) (count i hi.le) R hr
  · intro α _ R hr
    refine finish h (q_hi le_rfl) (count _ le_rfl) (raw _ g_lo) ?_ hr
    refine le_trans ?_ room
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.pow_le_pow_left g_final _) _) _

end OAI.Geometry.Langlands.EF.Tag.Ladder
