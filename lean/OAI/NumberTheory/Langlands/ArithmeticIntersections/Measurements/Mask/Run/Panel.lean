module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Loads
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Batch

/-!
Request panel (caps, center steps) and stamp assembly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Run

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

open scoped NNRat

abbrev Toggle := ℕ × ℚ≥0
abbrev Line (I J W : Type) := I × Bool × J × Arm W

/-- For each request choose a cap and (for center) a step. -/
abbrev Panel (I J W : Type) := Request I J W → Toggle

def size (m : ℕ) : Request I J W → Toggle → ℚ≥0
  | .inl _, _ => step m
  | .inr (_,_,_, none), k => k.2
  | .inr (_,_,_, some _), _ => step m

def tone : Request I J W → Signal p L
  | .inl i => x.G i
  | .inr (i,s,j,_) => x.U i s j

lemma tone_poly (l h) : x.tone h l = MvPolynomial.rename x.wire (t.signal l h) := by
  rcases h with i | ⟨i,s,j,_⟩
  · exact x.G_poly ..
  · exact (MvPolynomial.rename_X ..).symm

lemma tone_live (h) : (x.station 0).Live 0 (x.tone h) := by
  rcases h with i | ⟨i,s,j,_⟩
  · exact x.live_G ..
  · exact x.live_U ..

variable (φ : I → ℕ → ℝ)

/-- One request stamp. -/
abbrev chip (h : Request I J W) (k : Toggle) : Stamp c.s p N L :=
  let P := r.price t.degree n (0 : L → ℝ) φ
  let q := size m h k
  .single (a.site (r.requestPoint h))
    (fun j : Fin (k.1+1) => j.val * (q * P.ask h : ℝ) + P.correction h j.val)
    (fun l j => power c.frame q (x.tone h) l ^ j.val)

lemma chip_special (i k) : x.chip φ (.inl i) k = (x.special i).penal (φ i) k.1 :=
  rfl

lemma chip_special_zero (i k) : x.chip 0 (.inl i) k = (x.special i).powers k.1 := by
  rw [chip_special, Offer.penal,Offer.powers]
  simp

lemma chip_side (i s j w k) :
    x.chip φ (.inr (i,s,j,some w)) k = (x.dye 0 (i,s,j,w)).powers k.1 := by
  simp only [chip,Price.correction,Sum.elim_inr,Pi.zero_apply,add_zero,dye,sub_zero]
  cases w <;> rfl

lemma chip_center (i s j k) :
    x.chip φ (.inr (i,s,j,none)) k =
      (Offer.step c.frame (0,0) (x.U i s j) (r.d i s j) k.2).powers k.1 := by
  simp only [chip,Price.correction,Sum.elim_inr,Pi.zero_apply,add_zero,
    Config.requestPoint,Apt.site_zero]
  rfl

abbrev air : Osc p L := (x.station 0).osc

lemma legal_chip (h k) : (x.chip φ h k).Legal x.air := by
  have ho : (x.station 0).Open (x.tone h) := ⟨_, (x.tone_live h).here⟩
  exact ⟨Rack.legal_nil _, fun l j => (ho.power c.frame (size m h k)).pow j.val l⟩

/-- Only special requests. -/
def hats (g : I → Toggle) :=
  batch (fun i => x.chip φ (.inl i) (g i))

lemma legal_hats (g) : (x.hats φ g).Legal x.air :=
  legal_batch _ (fun _ => x.legal_chip φ _ _)

variable (d : Panel I J W)

abbrev chips := batch (fun h => x.chip φ h (d h))

lemma legal_chips : (x.chips φ d).Legal x.air :=
  legal_batch _ (fun _ => x.legal_chip φ _ _)

variable (u : L → ℝ)

/-- Assembled stamp: ticket, records and requests. -/
abbrev pack : Stamp c.s p N L :=
  (Stamp.ticket (0,0) id u).pair
    ((batch (fun w => Stamp.record (a.site (r.w w)) id)).pair (x.chips φ d))

lemma legal_pack : (x.pack φ d u).Legal x.air :=
  (Stamp.legal_ticket _ _ _).pair
    ((legal_batch _ (fun _ => Stamp.legal_record _ _)).pair (x.legal_chips φ d))

lemma rack_pack : (x.pack φ d u).rack.Same .nil :=
  (batchRack_nil _ fun _ => rfl).join (batchRack_nil _ fun _ => rfl)

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
