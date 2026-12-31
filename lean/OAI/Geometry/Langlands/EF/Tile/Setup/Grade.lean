module

public import OAI.Geometry.Langlands.EF.Tile.Setup
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Monomial bookkeeping for the tile proof
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

/-- Powers of D, address length u, payload multiplier V, poly-log factor mult,
and number m of addresses. All are positive. -/
structure Grade where
  d : ℕ
  a : ℕ
  b : ℕ
  t : ℕ
  s : ℕ

instance : Add Grade where
  add g h := ⟨g.d+h.d, g.a+h.a, g.b+h.b, g.t+h.t, g.s+h.s⟩

def Grade.join (g h : Grade) : Grade :=
  ⟨max g.d h.d, max g.a h.a, max g.b h.b, max g.t h.t, max g.s h.s⟩

def Grade.base : Grade := ⟨1,0,0,0,0⟩

instance : LE Grade where
  le g h := g.d ≤ h.d ∧ g.a ≤ h.a ∧ g.b ≤ h.b ∧ g.t ≤ h.t ∧ g.s ≤ h.s

instance (g h : Grade) : Decidable (g ≤ h) :=
  inferInstanceAs (Decidable (_ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _))

def mon (g : Grade) : ℕ :=
  c.D ^ g.d * c.u ^ g.a * c.V ^ g.b * c.mult ^ g.t * c.m ^ g.s

abbrev row (d : ℕ) := c.mon ⟨d,1,1,0,0⟩
abbrev total (d : ℕ) := c.mon ⟨d,1,1,0,1⟩
abbrev localTV (d : ℕ) := c.mon ⟨d,1,1,1,0⟩
abbrev fullTV (d : ℕ) := c.mon ⟨d,1,1,1,1⟩

lemma mon_base : c.mon .base = c.D := by simp [mon, Grade.base]

lemma mon_mono {g h} (e : g ≤ h) : c.mon g ≤ c.mon h := by
  rcases e with ⟨e₁,e₂,e₃,e₄,e₅⟩
  have hD : 0 < c.D := lt_of_lt_of_le (by decide) c.large
  have hu := c.upos
  have hv := c.Vpos
  have hm := c.mpos
  have ht : 0 < c.mult :=
    Nat.mul_pos (by omega) (pow_pos (by omega) _)
  unfold mon
  gcongr

lemma mon_add (g h : Grade) : c.mon (g+h) = c.mon g * c.mon h := by
  unfold mon
  change c.D ^ (g.d+h.d) * c.u ^ (g.a+h.a) * c.V ^ (g.b+h.b) *
    c.mult ^ (g.t+h.t) * c.m ^ (g.s+h.s) = _
  simp only [pow_add]
  ring

class Bound (n : ℕ) (g : outParam Grade) : Prop where
  ok : n ≤ c.mon g

instance (g) : c.Bound (c.mon g) g := ⟨le_rfl⟩

instance (priority := 100) {n m g h} [a : c.Bound n g] [b : c.Bound m h] :
    c.Bound (n*m) (g+h) where
  ok := by rw [mon_add]; exact Nat.mul_le_mul a.ok b.ok

instance (priority := 100) {n m g h} [a : c.Bound n g] [b : c.Bound m h] :
    c.Bound (n+m) (.base + g.join h) where
  ok := by
    rw [mon_add, mon_base]
    have aux : g ≤ g.join h ∧ h ≤ g.join h := by
      constructor <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [Grade.join]
    calc
      _ ≤ c.mon (g.join h) + c.mon (g.join h) :=
        Nat.add_le_add (a.ok.trans (c.mon_mono aux.1)) (b.ok.trans (c.mon_mono aux.2))
      _ ≤ _ := by rw [←two_mul]; exact Nat.mul_le_mul_right _ ((by decide : 2≤1000).trans c.large)

instance (priority := 1) (n : ℕ) :
    c.Bound n ⟨n/1000+1, 0, 0, 0, 0⟩ where
  ok := by
    simp only [mon, pow_zero, mul_one]
    have hD := c.large
    have step (t : ℕ) : t+1 ≤ c.D ^ t := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ]
        exact le_trans (by omega : t+1+1 ≤ (t+1)*2) (Nat.mul_le_mul ih (by omega))
    rw [pow_succ]
    exact le_trans (by omega : n ≤ (n/1000+1)*1000) (Nat.mul_le_mul (step _) hD)

instance {ι : Type} [Finite ι] {f : ι → ℕ} {g h}
    [a : c.Bound (Nat.card ι) g] [b : ∀ i, c.Bound (f i) h] :
    c.Bound (∑ᶠ i, f i) (g+h) where
  ok := by
    refine le_trans (FS.sum_le fun i => (b i).ok) ?_
    rw [FS.sum_const, mon_add]
    exact Nat.mul_le_mul_right _ a.ok

theorem infer_grade {n : ℕ} {g h} [a : c.Bound n g] (e : g ≤ h) : n ≤ c.mon h :=
  a.ok.trans (c.mon_mono e)

-- Tactic also simplifies zeros, widths arising often in the volume proofs.
macro "tile_grade" : tactic => `(tactic|
  (try simp only [zero_add, add_zero, finsum_zero, width_unit, width_bool,
    width_prod, width_bitVec, width_pi, zero_mul, mul_zero]
   set_option synthInstance.maxSize 1024 in apply infer_grade
   decide))

instance : c.Bound c.u ⟨0,1,0,0,0⟩ := ⟨by simp [mon]⟩
instance : c.Bound c.V ⟨0,0,1,0,0⟩ := ⟨by simp [mon]⟩
instance : c.Bound c.m ⟨0,0,0,0,1⟩ := ⟨by simp [mon]⟩
instance : c.Bound (Nat.card c.Addr) ⟨0,0,0,0,1⟩ := ⟨by simp [mon, card_addr]⟩

local macro "summand" : tactic => `(tactic|
  (rw [mon_base]
   unfold Fixed.D
   repeat first | exact Nat.le_add_left .. | apply Nat.le_add_right_of_le))

instance : c.Bound c.k .base := ⟨by summand⟩
instance : c.Bound c.Z .base := ⟨by summand⟩
instance : c.Bound c.p.A .base := ⟨by summand⟩
instance : c.Bound c.p.B .base := ⟨by summand⟩
instance : c.Bound c.p.b .base := ⟨by summand⟩
instance : c.Bound c.p.M .base := ⟨by summand⟩
instance : c.Bound c.p.H .base := ⟨by summand⟩
instance : c.Bound (2 ^ c.p.b) .base := ⟨by summand⟩
instance : c.Bound (Nat.card c.Fam) .base := ⟨by summand⟩
instance : c.Bound c.slots .base := ⟨by summand⟩
instance : c.Bound (2 ^ c.slots) .base := ⟨by summand⟩
instance : c.Bound c.compactor.c .base := ⟨by summand⟩

instance (f : c.Fam) : c.Bound (c.h f) .base where
  ok := by
    rcases c.valid f with e|e <;> rw [e] <;> tile_grade

instance {n g} [a : c.Bound n g] : c.Bound (Nat.card (Fin n)) g := ⟨by simpa using a.ok⟩
instance : c.Bound (Nat.card Bool) .base := ⟨by simp [Nat.card_eq_fintype_card]; tile_grade⟩
instance : c.Bound (Nat.card c.Key) ⟨1,0,0,0,1⟩ := ⟨by rw [Nat.card_prod]; tile_grade⟩
instance : c.Bound (Nat.card (Axis c.k)) ⟨2,0,0,0,0⟩ := ⟨by rw [Nat.card_prod]; tile_grade⟩
instance : c.Bound (Nat.card (BitVec c.slots)) .base :=
  ⟨by rw [Bits.card, width_bitVec]; tile_grade⟩

instance : c.Bound (c.K + c.v.log2) ⟨0,1,0,0,0⟩ where
  ok := by
    have hpow : c.u ^ 2 ≤ 2 ^ c.u :=
      le_trans (Nat.le_mul_of_pos_left _ (pow_pos
        (lt_of_lt_of_le (by decide) c.large) 200)) (Nat.le_of_lt c.space)
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (c.tight.trans hpow)
    simpa [mon] using this

instance : c.Bound (c.K*c.v*(1+c.v.log2)^c.K) ⟨0,1,1,1,0⟩ where
  ok := by
    have : c.K*c.v*(1+c.v.log2)^c.K ≤ (1+c.K)*c.v*(1+c.v.log2)^c.K := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
    refine this.trans (le_of_eq ?_)
    simp [mon, v, mult]
    ring

end OAI.Geometry.Langlands.EF.Tile.Setup
