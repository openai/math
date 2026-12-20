module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Step

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

/-- Costs allowed: linear in volume; exponential overhead in digit count suffices. -/
@[oom_hint] def cost (k n w : ℕ) := 2 ^ (shield 2000000 * (1 + k)) * n * w

/-- Reduction from `n` to `b`, unambiguous:
ordinary check (first output of `V`) and new calls all succeeding
is equivalent to witness guessed correctly and original call valid. -/
def Reduced (n b w k count : ℕ) :=
  ∃ (p : Bank) (V : Call n w × p.α → Prop × (Fin count → Call b (4 * w)))
      (witness : Call n w → p.α),
    width p.α ≤ cost k n w ∧
    Gates V (cost k n w) ∧
    ∀ c u, ((V (c, u)).1 ∧ ∀ i, ((V (c, u)).2 i).Valid) ↔ u = witness c ∧ c.Valid

variable {t b B m n w k count : ℕ}

private def widen (c : Call b w) : Call b (4 * w) :=
  ⟨c.dst, fun i => pad _ (c.src i), fun i => pad _ (c.tgt i)⟩

/-- Already at target arity: just pad. -/
lemma base : Reduced b b w 0 1 := by
  have g : Gates (fun p : Call b w × Unit => (True, fun _ : Fin 1 => widen p.1)) (cost 0 b w) := by
    wire [widen]; oom
  refine ⟨{ α := Unit }, (fun p => (True, fun _ => widen p.1)), fun _ => (), ?_, g, ?_⟩
  · change width Unit ≤ _
    oom
  · rintro c ⟨⟩
    simp only [Call.Valid, widen, true_and, forall_const]
    simp only [(pad_inj (W := 4 * w) (α := Bits w) (by oom)).eq_iff]

@[wire_rule] def flatten {α : Type} (x : Fin n → Fin m → α) : Fin (n * m) → α :=
  fun i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

lemma flatten_all {α : Type} {P : α → Prop} (x : Fin n → Fin m → α) :
    (∀ i, P (flatten x i)) ↔ ∀ j l, P (x j l) :=
  finProdFinEquiv.symm.forall_congr_left.trans (by simp [flatten])

-- large instance terms constructing a bank on the compound witness type
set_option synthInstance.maxSize 512 in
/-- Strip one digit by `Frame.run` and recurse on child calls. -/
lemma step (f : Frame t b B m n) (ht : 256 ≤ t) (hb : b = t ^ 128)
    (hB : 0 < B) (hn : n = B * b) (hm : n = t * m) (hw : Nat.clog 2 n ≤ w)
    (h : Reduced m b w k count) :
    Reduced n b w (k + 1) (B + B + t * count) := by
  obtain ⟨p, V, wit, wide, gates, ok⟩ := h
  let W := Frame.Witness B b n w × (Fin t → p.α)
  let V' (q : Call n w × W) :=
    let first := f.run q.1 q.2.1
    let more := fun i => V (first.2.2 i, q.2.2 i)
    (first.1 ∧ (∀ i, (more i).1),
      concat first.2.1 (flatten (fun i => (more i).2)))
  have g : Gates V' (cost (k + 1) n w) := by
    unfold V'
    wire [f.run_gates ht hb hB hn hm hw, gates]
    oom [show 0 < w by oom]
  have bn : b ≤ n := by oom
  have wide' : width W ≤ cost (k + 1) n w := by
    unfold W; oom
  let wit' (c : Call n w) : W :=
    (f.witness c, fun i => wit ((f.run c (f.witness c)).2.2 i))
  have check (c : Call n w) (u : W) :
      ((V' (c, u)).1 ∧ ∀ i, ((V' (c, u)).2 i).Valid) ↔ u = wit' c ∧ c.Valid := by
    simp only [V', concat_all, flatten_all]
    constructor
    · obtain ⟨u, y⟩ := u
      rintro ⟨⟨a, b⟩, c1, c2⟩
      have child := fun i => (ok _ _).mp ⟨b i, c2 i⟩
      obtain ⟨rfl, v⟩ := (f.run_verify hw _ _).mp ⟨a, c1, fun i => (child i).2⟩
      exact ⟨Prod.ext rfl (funext (fun i => (child i).1)), v⟩
    · rintro ⟨rfl, v⟩
      obtain ⟨a, c1, ch⟩ := (f.run_verify hw _ _).mpr ⟨rfl, v⟩
      have more := fun i => (ok _ _).mpr ⟨rfl, ch i⟩
      exact ⟨⟨a, fun i => (more i).1⟩, c1, fun i => (more i).2⟩
  exact ⟨{ α := W }, V', wit', wide', g, check⟩

/-- Recurse for `k` digits. The key bound: call count linear in `k+1`
times `n/b = t^k`. -/
lemma routes (t b : ℕ) (ht : 256 ≤ t) (bt : Binary t) (hb : b = t ^ 128)
    (k : ℕ) {n : ℕ} (hn : n = t ^ k * b) (hw : Nat.clog 2 n ≤ w) :
    Reduced n b w k ((2 * k + 1) * t ^ k) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, one_mul] at hn
    rw [hn]; simpa using (base (b := b) (w := w))
  | succ k ih =>
    let B := t ^ k * t
    let m := t ^ k * b
    have tk : 0 < t ^ k := pow_pos (by oom) k
    have hB : 0 < B := by oom
    have nb : n = B * b := by rw [hn, pow_succ]
    have pb : b = t * t ^ 127 := by oom
    have nm : n = t * m := by oom
    have ms : m = B * t ^ 127 := by oom
    have bm : Binary m := (bt.pow k).mul (hb.symm ▸ bt.pow 128)
    obtain ⟨f⟩ := frame ht hb pb hB ms bm nm
    have mn : m ≤ n := by oom
    have r := step f ht hb hB nb nm hw (ih (n := m) rfl (by oom))
    rwa [show B + B + t * ((2 * k + 1) * t ^ k) = (2 * (k + 1) + 1) * t ^ (k + 1) by
      dsimp [B]; ring] at r

private lemma flag_value (v : Prop) (X : Fin count → Call b w) :
    ((if v then (1 : SignType) else 0) : SignType) * (∏ i, (X i).eval) =
      (if v ∧ ∀ i, (X i).Valid then (1 : ℚ) else 0) := by
  by_cases h : v
  · by_cases g : ∀ i, (X i).Valid
    · simp [h, g, Call.eval]
    obtain ⟨i, hi⟩ := not_forall.mp g
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Call.eval, hi])]
    simp [g]
  · simp [h]

/-- Back to sum-product formula; optionally pad call count too. -/
lemma realise {target : ℕ} (le : count ≤ target) (h : Reduced n b w k count) :
    ∃ (p : Bank)
      (f : Call n w × p.α → SignType × (Fin target → Call b (4 * w))),
      width p.α ≤ cost k n w ∧
      Gates f (256 * (1 + cost k n w)) ∧
      ∀ x, ∑ u, ((f (x, u)).1 : ℚ) * ∏ i, ((f (x, u)).2 i).eval = x.eval := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨p, V, wit, wide, gates, ok⟩ := h
  refine ⟨p, (fun q =>
    let v := V q
    (if v.1 then 1 else 0, concat v.2 (fun _ => Call.idle _ _))), wide, ?_, fun c => ?_⟩
  · wire [gates]; oom
  · simp only [flag_value, concat_all, Call.valid_idle, implies_true, and_true, ok]
    by_cases h : c.Valid <;> simp [h, Call.eval]

/-- Factor a Tag through short Tags. -/
instance radixAPI : RadixAPI where
  radix := by
    intro g d D n b w Dlarge _ dBin Dd g_eq n_eq b_eq _ wg _
    have Dpos : 1 ≤ D := by oom
    have d1024 : 1024 ≤ d := by oom
    let e := d / 128
    let t := 2 ^ e
    have ht : 256 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ e)
    have hb : b = t ^ 128 := by
      have de : d = e * 128 := (Nat.div_mul_cancel
        (Binary.dvd (by oom : Binary 128) dBin (by decide) (by oom))).symm
      oom [de]
    let k := 128 * (D - 1)
    have atpow : t ^ k = b ^ (D - 1) := by rw [hb]; exact pow_mul t 128 (D - 1)
    have hn : n = t ^ k * b := by
      rw [atpow, ← pow_succ, Nat.sub_add_cancel Dpos, b_eq, ← pow_mul, n_eq, g_eq, Nat.mul_comm D d]
    have hw : Nat.clog 2 n ≤ w := by oom
    have le : (2 * k + 1) * t ^ k ≤ radixSlots D n b := by oom
    obtain ⟨p, f, wide, gates, ev⟩ := realise le (routes t b ht (by oom) hb k hn hw)
    exact ⟨p, f, wide.trans (by oom), gates.le (by oom), ev⟩

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
