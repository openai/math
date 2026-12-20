module
public import OAI.NumberTheory.EllipticRank.XTR.Lanes
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Rehearse
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Spool

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Dither
variable {I R : NSA.Obj.{0}} [HFinite I] [HFinite R]

section
variable {Ω Z : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
    [HFinite Z] [Nonempty Z]

/-- Sufficient to chart samples with leftover. -/
theorem sampler (small : accuracy.Mod (hcard I)) {act : HPerm (Packet I) → HPerm Ω}
    (e : HEquiv (Lane I lanes) (Ω ×ᵢ Z))
    (rule : ∀ p x, ifst (e (relay p x)) = act p (ifst (e x))) :
    Nonempty (Sampling act) := by
  have l := laneTest small
  have o : HFinite Ω := inferInstance
  have n : Nonempty Ω := inferInstance
  have q : (hcard Z : ℝˢ) ≤ hcard (Lane I lanes) := by
    have ne : Nonempty (HEquiv (Lane I lanes) (Ω ×ᵢ Z)) := ⟨e⟩
    standardize with ne o n
    obtain ⟨e⟩ := ne
    rw [Nat.card_congr e,Nat.card_prod]
    exact_mod_cast Nat.le_mul_of_pos_left _ Nat.card_pos
  have : Testable Z := by rw [testable_iff_card] at l ⊢; trop

  refine ⟨⟨(fun x => ifst (e x)),by legal,?_,rule⟩⟩
  intro H t lt
  have k : Legal (fun a : (Ω ×ᵢ Z) => t (ifst a)) := by legal
  rw [ravg_reindex e (by legal) (HEquiv.equiv e).bijective k,ravg_prod k]
  simp

end

def rainBits := Qbits 509600000 + (Qbits 509400000 + Qbits 509050000)

theorem rain_card : hcard Rain = 2 ^ rainBits := by
  have e : hcard Rain = breadth * ((courses+1)*skips) := by standardize; simp
  rw [e,count,rainBits]
  have mul (a b : ℕˢ) : (2:ℕˢ)^(a+b) = 2^a * 2^b := by standardize; exact pow_add ..
  rw [mul,mul]; rfl

theorem rain_few : pound.Mod (rainBits : ℝˢ) := by
  unfold rainBits; push_cast; trop

theorem mist (row : (hcard R : ℝˢ) ≤ rowCap) : Fits (Tape Dot R) :=
  (fits_bit.arr (by trop)).arr (by trop)

/-- Launch sample complexity suitable. -/
theorem weather (row : (hcard R : ℝˢ) ≤ rowCap) : Cloudy (Samples (Tape Dot R)) :=
  ⟨(mist row).prod ((Fits.of (A:=Throw) (by trop)).prod
    ((Fits.of (A:=Level) (by xtrop +cash)).prod (Fits.of (A:=Jog) (by trop))))⟩

open Player.Reel

variable [Cloudy (Samples (Tape Dot R))]

/-- Twice dithered sampling by lanes, intertwining echo. -/
theorem sample (G : Scale) [Deep G] (row : (hcard R : ℝˢ) ≤ rowCap)
    (small : accuracy.Mod (hcard I)) (k : Seats I) :
    Nonempty (Sampling (fun p =>
      every (tilt G).Col (every (tilt G).Col (perform (R:=R) k p)))) := by
  let D := (tilt G).Col
  have d : pound.Mod (hcard D) := col
  have w : hcard D * (hcard D * (hcard R * J)) ≤ lanes := by
    unfold lanes; xtrop +cash
  have b : (hcard Dot * hcard R + rainBits) * hcard D * hcard D ≤ lanes := by
    unfold lanes; xtrop +cash [rain_few]
  let Ω := D ⟶ᵢ D ⟶ᵢ Samples (Tape Dot R)
  obtain ⟨Z,f,n,e,h⟩ :
      ∃ (Z : NSA.Obj.{0}), HFinite Z ∧ Nonempty Z ∧ ∃
        (e : HEquiv (Lane I lanes) (Ω ×ᵢ Z)),
        ∀ p x, ifst (e (relay p x)) =
          every D (every D (perform (R:=R) k p)) (ifst (e x)) := by
    have r : HFinite R := inferInstance
    have i : HFinite I := inferInstance
    have a := rain_card
    standardize with i r a w b
    apply Display.roll _ _ w b
    apply Display.array; apply Display.array
    exact ((display_echo _).array _).noise _ _ a
  exact sampler small e h
