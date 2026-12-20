module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire.Bus

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

instance : Bus ℕ where
  Pin := ℕ
  send := Nat.testBit
  inj _ _ h := Nat.eq_of_testBit_eq (congrFun h)

variable {σ : Type} {D : Deck σ} {n k l : ℕ}

@[wire_rule] lemma Gates.testBit (i : ℕ) :
    Gates (fun x : ℕ => x.testBit i) 0 :=
  Cost.zero_bool.mpr (.inl ⟨i, rfl⟩)

lemma high_fin (x : Fin n) (i : ℕ) (h : Nat.clog 2 n ≤ i) :
    x.val.testBit i = false :=
  Nat.testBit_lt_two_pow (by oom)

lemma ext_low_fin (x y : Fin n) (b : ℕ) (hb : Nat.clog 2 n ≤ b)
    (h : ∀ i : Fin b, x.val.testBit i = y.val.testBit i) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_or_ge i b with hl | hg
  · exact h ⟨i, hl⟩
  · rw [high_fin x i (hb.trans hg), high_fin y i (hb.trans hg)]

instance : Bus (Fin n) where
  Pin := Fin (Nat.clog 2 n)
  send x i := x.val.testBit i
  inj x y h := ext_low_fin x y _ le_rfl (congrFun h)

instance : Finite (Pin (Fin n)) :=
  inferInstanceAs (Finite (Fin _))

@[oom_hint] lemma width_fin : width (Fin n) = Nat.clog 2 n :=
  Nat.card_fin _

@[wire_rule] lemma Cost.fin {x : σ → ℕ} (hf : ∀ s, x s < n) (h : Cost D x k) :
    Cost D (fun s => (⟨x s, hf s⟩ : Fin n)) k :=
  h.makes.restrict (by rintro _ ⟨i, rfl⟩; exact ⟨Fin.val i, rfl⟩)

@[wire_rule] lemma Gates.fin_val : Gates (@Fin.val n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  rcases lt_or_ge i (Nat.clog 2 n) with hl | hg
  · exact .inl ⟨⟨i, hl⟩, rfl⟩
  · exact .inr ⟨false, funext (fun x => (high_fin x i hg).symm)⟩

lemma Cost.fin_val {x : σ → Fin n} (h : Cost D x k) :
    Cost D (fun s => (x s).val) k :=
  h.map Gates.fin_val

/-- Shortest bit-length needed (assuming finite domain). -/
@[oom_hint] def span (x : σ → ℕ) : ℕ := Nat.clog 2 (peak x + 1)

lemma span_lt [Finite σ] (x : σ → ℕ) (s : σ) : x s < 2 ^ span x := by
  exact (le_peak x s).trans_lt (Nat.lt_of_succ_le (show peak x + 1 ≤ _ from by oom))

@[wire_rule] lemma Gates.bit : Gates (fun p : Bool × ℕ => Nat.bit p.1 p.2) 0 := by
  apply Makes.free
  rintro _ ⟨_ | i, rfl⟩
  · exact .inl ⟨Sum.inl (), funext (fun _ => (Nat.testBit_bit_zero ..).symm)⟩
  · exact .inl ⟨Sum.inr i, funext (fun _ => (Nat.testBit_bit_succ ..).symm)⟩

@[wire_rule 10000] lemma Gates.modTwo (n : ℕ) :
    Gates (fun x : ℕ => x % 2 ^ n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  change (fun x => (x % 2 ^ n).testBit i) ∈ _
  by_cases h : i < n
  · simp only [Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and]
    exact .inl ⟨i, rfl⟩
  · exact .inr ⟨false, funext (fun _ => by simp [Nat.testBit_mod_two_pow, h])⟩

@[wire_rule 10000] lemma Gates.divTwo (n : ℕ) :
    Gates (fun x : ℕ => x / 2 ^ n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  exact .inl ⟨i + n, funext (fun _ => (Nat.testBit_div_two_pow ..).symm)⟩

@[wire_rule 10000] lemma Gates.twoMul (n : ℕ) :
    Gates (fun x : ℕ => 2 ^ n * x) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  change (fun x => (2 ^ n * x).testBit i) ∈ _
  by_cases h : i ≥ n
  · simp only [Nat.testBit_two_pow_mul, h, decide_true, Bool.true_and]
    exact .inl ⟨i - n, rfl⟩
  · exact .inr ⟨false, funext (fun _ => by simp [Nat.testBit_two_pow_mul, h])⟩

@[wire_rule 10000] lemma Gates.mulTwo (n : ℕ) :
    Gates (fun x : ℕ => x * 2 ^ n) 0 :=
  (Gates.twoMul n).congr (fun _ => mul_comm ..)

@[wire_rule 10000] lemma Gates.half : Gates (fun x : ℕ => x / 2) 0 :=
  divTwo 1

@[wire_rule] lemma Gates.boolNat : Gates Bool.toNat 0 := by
  have h : Gates (fun b => Nat.bit b 0) 0 := by wire; oom
  exact h.congr (by decide)

namespace ALU

def low (x : ℕ) := x.testBit 0

attribute [local wire_rule] low

def maj (a b c : Bool) := a && b || (a || b) && c

attribute [local wire_rule] maj

def add (x y : ℕ) (b : Bool) : ℕ := x + y + b.toNat

-- Subtract y+b from x; borrow out is also returned so we can zero out
-- the low bit at each step in case the result is clipped.
def sub (x y : ℕ) (b : Bool) : Bool × ℕ :=
  (decide (x < y + b.toNat), x - (y + b.toNat))

lemma recLow (x : ℕ) : x = Nat.bit (low x) (x / 2) := by
  simp [low, Nat.bit]
  by_cases h : x % 2 = 1 <;> simp [h] <;> omega

lemma add_rec (x y : ℕ) (b : Bool) :
    Nat.bit (xor b (xor (low x) (low y)))
      (add (x / 2) (y / 2) (maj (low x) (low y) b)) = add x y b := by
  conv => rhs; rw [recLow x, recLow y]
  generalize x / 2 = a; generalize y / 2 = c
  cases low x <;> cases low y <;> cases b <;>
    simp [Nat.bit, add, maj] <;> omega

lemma sub_rec (x y : ℕ) (b : Bool) :
    (let z := sub (x / 2) (y / 2) (maj (!low x) (low y) b)
     (z.1, Nat.bit (xor b (xor (low x) (low y)) && !z.1) z.2)) = sub x y b := by
  conv => rhs; rw [recLow x, recLow y]
  generalize x / 2 = a; generalize y / 2 = c
  cases low x <;> cases low y <;> cases b <;>
    simp [Nat.bit, sub, maj, Bool.cond_eq_ite] <;> try split
  all_goals omega

lemma add_cost (n) {x y : σ → ℕ} {b : σ → Bool}
    (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x 0) (hy : Cost D y 0) (hb : Cost D b 0) :
    Cost D (fun s => add (x s) (y s) (b s)) (16 * n) := by
  induction n generalizing D x y b with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at fx fy
    have h : Cost D (fun s => (b s).toNat) 0 := by wire [hb]; oom
    exact h.congr (by intro s; rw [fx, fy]; cases b s <;> rfl)
  | succ n ih =>
    have hc : Cost D (fun s => maj (low (x s)) (low (y s)) (b s)) 8 := by
      wire [hx, hy, hb]; oom
    rw [show 16 * (n + 1) = 8 + (16 * n + 8) by omega]
    apply hc.bind
    have hr := ih (x := fun s => x s / 2) (y := fun s => y s / 2)
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fx s))
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fy s))
      ((hx.map Gates.half).weaken _) ((hy.map Gates.half).weaken _)
      (Cost.last _ (fun s => maj (low (x s)) (low (y s)) (b s)))
    refine Cost.congr ?_ (fun s => add_rec ..)
    wire [hr, hx, hy, hb]; oom

lemma sub_cost (n) {x y : σ → ℕ} {b : σ → Bool}
    (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x 0) (hy : Cost D y 0) (hb : Cost D b 0) :
    Cost D (fun s => sub (x s) (y s) (b s)) (16 * n) := by
  induction n generalizing D x y b with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at fx fy
    have h : Cost D (fun s => (b s, (0 : ℕ))) 0 := by wire [hb]; oom
    exact h.congr (by intro s; rw [fx, fy]; cases b s <;> rfl)
  | succ n ih =>
    have hc : Cost D (fun s => maj (!low (x s)) (low (y s)) (b s)) 8 := by
      wire [hx, hy, hb]; oom
    rw [show 16 * (n + 1) = 8 + (16 * n + 8) by omega]
    apply hc.bind
    have hr := ih (x := fun s => x s / 2) (y := fun s => y s / 2)
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fx s))
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fy s))
      ((hx.map Gates.half).weaken _) ((hy.map Gates.half).weaken _)
      (Cost.last _ (fun s => maj (!low (x s)) (low (y s)) (b s)))
    refine Cost.congr ?_ (fun s => sub_rec ..)
    wire [hr, hx, hy, hb]; oom

end ALU

namespace Cost

variable {x y : σ → ℕ}

lemma addN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s + y s) (k + l + 16 * n) := by
  apply (hx.pair hy).bind
  have h := Cost.last D (fun s => (x s, y s))
  have g := (ALU.add_cost n fx fy h.fst h.snd (Cost.const _ false))
  simpa [ALU.add] using g

@[wire_rule] lemma addNat [Finite σ] (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s + y s) (k + l + 16 * max (span x) (span y)) :=
  addN _ (fun s => by oom [span_lt x s]) (fun s => by oom [span_lt y s]) hx hy

lemma ltN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s < y s) (k + l + 16 * n) := by
  apply (hx.pair hy).bind
  have h := Cost.last D (fun s => (x s, y s))
  have g := (ALU.sub_cost n fx fy h.fst h.snd (Cost.const _ false)).fst
  exact (g.map Gates.true_eq).congr (by simp [ALU.sub])

@[wire_rule] lemma ltNat [Finite σ] (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s < y s) (k + l + 16 * max (span x) (span y)) :=
  ltN _ (fun s => by oom [span_lt x s]) (fun s => by oom [span_lt y s]) hx hy

lemma subN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s - y s) (k + l + 16 * n) := by
  apply (hx.pair hy).bind
  have h := Cost.last D (fun s => (x s, y s))
  have g := (ALU.sub_cost n fx fy h.fst h.snd (Cost.const _ false)).snd
  simpa [ALU.sub] using g

@[wire_rule] lemma subNat [Finite σ] (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s - y s) (k + l + 16 * max (span x) (span y)) :=
  subN _ (fun s => by oom [span_lt x s]) (fun s => by oom [span_lt y s]) hx hy

lemma bind₂ {α β γ : Type} [Bus α] [Bus β] [Bus γ] {a : σ → α} {b : σ → β}
    {c : σ → γ} (ha : Cost D a k) (hb : Cost D b l)
    (hc : Cost ((D.add a).add b) c n) : Cost D c (k + l + n) := by
  rw [add_assoc]; exact ha.bind ((hb.weaken _).bind hc)

section
variable {m : ℕ} {p : σ → Prop} [∀ s, Decidable (p s)]

lemma iteN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hp : Cost D p k) (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if p s then x s else y s) (k + (l + m) + 4 * n) := by
  have h := (itePin hp (fin fx hx) (fin fy hy)).fin_val
  rw [width_fin, show Nat.clog 2 (2 ^ n) = n by oom] at h
  exact h.congr (by intro s; split <;> rfl)

@[wire_rule] lemma iteNat [Finite σ] (hp : Cost D p k) (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if p s then x s else y s) (k + (l + m) + 4 * max (span x) (span y)) :=
  iteN _ (fun s => by oom [span_lt x s]) (fun s => by oom [span_lt y s]) hp hx hy

@[wire_rule] lemma diteNat [Finite σ]
    (a : (s : σ) → p s → ℕ) (b : (s : σ) → ¬p s → ℕ)
    (hp : Cost D p k)
    (ha : Cost (D.pull Subtype.val) (fun t : {s // p s} => a t.1 t.2) l)
    (hb : Cost (D.pull Subtype.val) (fun t : {s // ¬p s} => b t.1 t.2) m) :
    Cost D (fun s => dite (p s) (a s) (b s))
      (k + (l + m) + 4 * max (span (fun t : {s // p s} => a t.1 t.2))
        (span (fun t : {s // ¬p s} => b t.1 t.2))) := by
  let f := fun t : {s // p s} => a t.1 t.2
  let g := fun t : {s // ¬p s} => b t.1 t.2
  let n := max (span f) (span g)
  have hf : ∀ t, f t < 2 ^ n := fun t => by oom [span_lt f t]
  have hg : ∀ t, g t < 2 ^ n := fun t => by oom [span_lt g t]
  have h := (ditePin
    (fun s e => (⟨a s e, hf ⟨s, e⟩⟩ : Fin (2 ^ n)))
    (fun s e => (⟨b s e, hg ⟨s, e⟩⟩ : Fin (2 ^ n))) hp
    (fin hf ha) (fin hg hb)).fin_val
  rw [width_fin, show Nat.clog 2 (2 ^ n) = n by oom] at h
  exact h.congr (by intro s; split <;> rfl)

end

variable [Finite σ]

@[wire_rule] lemma leNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s ≤ y s) (k + l + (16 * max (span x) (span y) + 1)) := by
  apply hx.bind₂ hy
  refine Cost.congr (x := fun s => ¬ y s < x s) ?_ ?_
  · wire; oom
  · simp

@[wire_rule] lemma eqNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s = y s) (k + l + 64 * (1 + max (span x) (span y))) := by
  apply hx.bind₂ hy
  refine Cost.congr (x := fun s => x s ≤ y s ∧ y s ≤ x s) ?_ ?_
  · wire; oom
  · intro; simp only [le_antisymm_iff]

@[wire_rule] lemma minNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => min (x s) (y s)) (k + l + 32 * max (span x) (span y)) := by
  apply hx.bind₂ hy
  refine Cost.congr (x := fun s => if x s < y s then x s else y s) ?_ ?_
  · wire; oom
  · intro; split <;> omega

@[wire_rule] lemma maxNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => max (x s) (y s)) (k + l + 32 * max (span x) (span y)) := by
  apply hx.bind₂ hy
  refine Cost.congr (x := fun s => if x s < y s then y s else x s) ?_ ?_
  · wire; oom
  · intro; split <;> omega

attribute [wire_rule] GE.ge GT.gt

@[wire_rule] lemma succNat (hx : Cost D x k) :
    Cost D (fun s => Nat.succ (x s)) (k + 16 * max (span x) 1) := by
  apply addN (x := x) (y := fun _ => 1) _ (fun s => by oom [span_lt x s])
    (fun s => by oom) hx (const _ _)

end Cost

/-- Bit vector. -/
@[oom_inline] abbrev Bits (n : ℕ) := Fin n → Bool

/-- Take low n bits in little endian order. -/
def bits (n : ℕ) (x : ℕ) : Bits n := fun i => x.testBit i

@[oom_hint] lemma card_bits : Nat.card (Bits n) = 2 ^ n := by
  unfold Bits; rw [Nat.card_fun, Oom.card_bool, Nat.card_fin]

def bitsEquiv (n : ℕ) : Fin (2 ^ n) ≃ Bits n :=
  Equiv.ofBijective (fun x => bits n x.val) (by
    have hc : Nat.card (Fin (2 ^ n)) = Nat.card (Bits n) := by oom
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, hc⟩
    intro x y h
    exact ext_low_fin x y n (by oom) (congrFun h))

/-- Decode natural number. -/
def ofBits (b : Bits n) : ℕ := ((bitsEquiv n).symm b).val

@[oom_hint] lemma ofBits_lt (b : Bits n) : ofBits b < 2 ^ n :=
  ((bitsEquiv n).symm b).isLt

@[simp] lemma bits_ofBits (b : Bits n) : bits n (ofBits b) = b :=
  (bitsEquiv n).apply_symm_apply b

lemma ofBits_bits (x : ℕ) (h : x < 2 ^ n) : ofBits (bits n x) = x :=
  congrArg Fin.val ((bitsEquiv n).symm_apply_apply ⟨x, h⟩)

lemma ofBits_bits_mod (x n : ℕ) : ofBits (bits n x) = x % 2 ^ n := by
  have h : bits n x = bits n (x % 2 ^ n) := by
    funext i; simp [bits, Nat.testBit_mod_two_pow]
  rw [h, ofBits_bits _ (Nat.mod_lt _ (by positivity))]

@[wire_rule] lemma Gates.toBits : Gates (bits n) 0 :=
  Makes.sub (by rintro _ ⟨⟨i, _⟩, rfl⟩; exact ⟨i.val, rfl⟩)

@[wire_rule] lemma Gates.fromBits : Gates (@ofBits n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  rcases lt_or_ge i n with hl | hg
  · let j : Fin n := ⟨i, hl⟩
    exact .inl ⟨⟨j, ()⟩, funext (fun b => (congrFun (bits_ofBits b) j).symm)⟩
  · exact .inr ⟨false, funext (fun b => (Nat.testBit_lt_two_pow (by oom)).symm)⟩

instance : Ready (Fin n) := by
  by_cases he : Nat.clog 2 n = 0
  · have : IsEmpty (Pin (Fin n)) := by
      change IsEmpty (Fin (Nat.clog 2 n))
      rw [he]
      infer_instance
    exact Ready.empty
  have hn : n ≠ 0 := by rintro rfl; exact he (by simp)
  apply Ready.of_test
  rw [width_fin]
  have hv (u : Bits (Nat.clog 2 n)) :
      (¬ n - 1 < ofBits u) ↔ Valid (Fin n) u := by
    constructor
    · exact fun h => ⟨⟨ofBits u, by omega⟩, bits_ofBits u⟩
    · rintro ⟨i, rfl⟩
      change ¬ _ < ofBits (bits _ i.val)
      rw [ofBits_bits _ (by oom)]
      omega
  have c : Cost (.own (Bits (Nat.clog 2 n))) (fun u => n - 1 < ofBits u)
      (16 * Nat.clog 2 n) := by
    have hp : n ≤ 2 ^ Nat.clog 2 n := by oom
    simpa using Cost.ltN (Nat.clog 2 n) (x := fun _ => n - 1)
      (fun _ => by omega) ofBits_lt (Cost.const _ _) Gates.fromBits
  exact ((c.map Gates.notProp).congr (fun u => propext (hv u))).le (by omega)

end OAI.NumberTheory.HeckeWeil.Flats
