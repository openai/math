module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Field

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
open Gain

variable {I : NSA.Obj.{0}}

open Classical in
@[internal] def blink (s : HFinset I) : IV I := ★(fun i => if i ∈ s then 1 else 0)

theorem blink_binary (e : Seats I) (s) : Binary (stamp e (blink s)) := by
  intro b
  rcases bank_cases e b with ⟨_,i,rfl⟩|k
  · rw [stamp_hit]; standardize; dsimp; split <;> simp
  · exact Or.inl (stamp_miss _ _ _ k)

theorem blink_valid (e : Seats I) (s) : Valid (stamp e (blink s)) := by
  intro i; rcases blink_binary e s i with h|h <;> xtrop +cash

/-- Replicate bit set in live bank. -/
def shelf (e : Seats I) (s : HFinset I) : Reads := marks live (stamp e (blink s)) N

theorem shelf_at (e : Seats I) (s j i) :
    ipair live (e (ipair j i)) ∈ shelf e s ↔ i ∈ s := by
  simp [shelf,marks_mem]
  standardize; simp

theorem blink_price (e : Seats I) (s b f i) :
    sign plus * ((jump f).val * stamp e (quant (indicator s (sign b))) i) =
      sign b * ((launch f).val * stamp e (blink s) i) := by
  rcases bank_cases e i with ⟨j,k,rfl⟩|h
  · classical
    simp only [sign_plus,one_mul,stamp_hit]
    rw [show isnd (ipair j k) = k by simp,quant_apply,
      show indicator s (sign b) k = if k ∈ s then sign b else 0 by
        generalize sign b = x; standardize; simp,
      show blink s k = if k ∈ s then 1 else 0 by standardize; simp]
    split
    · have d : (δz : ℝˢ) = δ := by xtrop +cash
      rcases signs b with rfl|rfl <;>
        simp [jump_gain,d,show δ ≠ 0 by trop]
    · simp
  · rw [stamp_miss _ _ _ h,stamp_miss _ _ _ h]; simp

namespace Deck

/-- Signed indicator field agrees with scaled base read (on
replicated set, corresponding sign); path linearity and Melt. -/
theorem Late.indicator_field {d : Deck E} {f} (l : d.Late f) (e : Seats I) (s b) :
    d.field e f (indicator s (sign b)) ≈ᵣ[aim G] (launch f).on (d.Y (shelf e s) b) := by
  have eq := l.plays.line_eq (stamp_valid e _) (blink_valid e s) (blink_price e s b f)
  refine (((l.plays.field _ _ _).trans eq).mono (by rtrop)).trans ?_
  rw [line_run,Ray.Near,Gain.d2,shelf]
  xrtrop only [l.melt.eq live _ b (blink_binary e s)]

variable {d : Deck (room Ω pos)} {f : Fuel}

theorem Late.keeps (l : d.Late f) (e : Seats I) (g : HPerm Ω) (s b)
    (h : (d.base (shelf e s) b).pull g ≈ᵣ[peak G] d.base (shelf e s) b) :
    (d.field e f (indicator s (sign b))).pull g ≈ᵣ[aim G]
      d.field e f (indicator s (sign b)) := by
  have eq := l.indicator_field e s b
  refine (eq.pull g).trans (Ray.Near.trans ?_ eq.symm)
  rw [Y,Gain.pull,Gain.pull]
  exact ((launch f).near (cool.near h)).mono (by rtrop)

theorem Late.rotates (l : d.Late f) (e : Seats I) (p : HPerm I) (g : HPerm Ω)
    (x : ∀ i, d.Spot g (ipair live (bankSpin e p i)) (ipair live i)) (v : Temp I) :
    (d.field e f (spin p v)).pull g ≈ᵣ[peak G] d.field e f v := by
  refine ((l.plays.field _ _ _).pull g).trans (Ray.Near.trans ?_ (l.plays.field _ _ _).symm)
  rw [line,line,Gain.pull]
  apply Gain.near
  apply l.plays.spin _ _ _ _ _ (bankSpin e p) x
  simp [stamp_moves]

/-- Sample permutation preserves reserve singleton waves. -/
def Rest (d : Deck (room Ω pos)) (g : HPerm Ω) :=
  ∀ i, d.Spot g (ipair spare i) (ipair spare i)

/-- Along specified action on samples: bit-index covariance of active
singleton waves and menu invariance of indicated reads, plus reserve
preservation in each case. -/
structure Accent [HFinite I] (d : Deck (room Ω pos)) (e : Seats I) (menu : Menu I)
    (act : HPerm (Packet I) → HPerm Ω) : Prop where
  rotate (p : HPerm I) (i) :
    d.Spot (act (sew p)) (ipair live (bankSpin e p i)) (ipair live i)
  plus (p) (in_menu : p ∈ menu) (s) (k : Preserves p s) :
    (d.base (shelf e s) plus).pull (act p) ≈ᵣ[peak G] d.base (shelf e s) plus
  minus (p) (in_menu : p ∈ menu) (s) (k : Preserves p (oppSet s)) :
    (d.base (shelf e s) minus).pull (act p) ≈ᵣ[peak G] d.base (shelf e s) minus
  rotate_rest (p : HPerm I) : d.Rest (act (sew p))
  menu_rest (p) (in_menu : p ∈ menu) : d.Rest (act p)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
