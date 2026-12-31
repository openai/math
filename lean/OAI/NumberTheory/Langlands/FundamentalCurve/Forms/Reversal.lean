module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI

/-!
# Reversing the Gaussian choice in the elliptic point model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory

variable {k : Type} [Field k] (P : Points k)

/-- Reverse the quarter-turn, keeping all other data unchanged
(except the operation turning atoms). -/
abbrev Points.reverse : Points k :=
  letI := P
  { P with
    i := -Phi.i
    i_i := by intro R x; simp
    i_lcq_smul := by intros; simp [Phi.i_lcq_smul]
    map_i := by intros; simp; exact Phi.map_i ..
    turn := fun a => BillAtom.turn (BillAtom.turn (BillAtom.turn a))
    coord_turn := by
      intro n a R S f p u h
      have hh : BillAtom.Coord a f p u := h
      simpa using! hh.turn.turn.turn }

theorem Points.access_reverse [@Points.AccessAPI k _ P] :
    @Points.AccessAPI k _ P.reverse := by
  exact @Points.AccessAPI.mk k _ P.reverse
    (@Points.AccessAPI.phi_finite_supp k _ P _) (@Points.AccessAPI.coord_finite_supp k _ P _)

variable (R : CommAlgCat.{0} k)

theorem Points.picSpec_reverse (b : (P.obj R →ₗ[ℚ] P.obj R →ₗ[ℚ]
      Trop k R ⧸ Trop.principals k R)) :
    @Phi.PicSpec k _ P.reverse R b ↔ @Phi.PicSpec k _ P R b := by
  constructor
  · rintro ⟨hc, hl, hi⟩
    exact ⟨hc, hl, fun x => by
      have h : b (-Phi.i x) (-Phi.i x) = b x x := hi x
      simpa using h⟩
  · rintro ⟨hc, hl, hi⟩
    refine @Phi.PicSpec.mk k _ P.reverse R b hc hl (fun x => ?_)
    change b (-@Phi.i k _ P R x) (-@Phi.i k _ P R x) = _
    simpa using hi x

open scoped Classical in
private theorem sameChoice {A : Type*} {p q : A → Prop} {z : A} (h : ∀ a, p a ↔ q a) :
    (if hp : ∃ a, p a then hp.choose else z) = (if hq : ∃ a, q a then hq.choose else z) := by
  have := funext fun a => propext (h a)
  subst q
  rfl

theorem Points.picBil_reverse :
    @Phi.picBil k _ P.reverse R = @Phi.picBil k _ P R :=
  sameChoice (P.picSpec_reverse R)

private theorem inv_iff {E : Type*} [AddCommGroup E] [Module ℚ E]
    [Quarter E] (q : RatPSD E) :
    q.TurnInvariant ↔ ∀ x : E, q (Quarter.turn x) = q x :=
  ⟨fun h => h.1, fun h => ⟨h⟩⟩

theorem Points.q_reverse (a : Trop.Price k R) :
    @Trop.Price.q k _ P.reverse R a = @Trop.Price.q k _ P R a := by
  unfold Trop.Price.q
  refine sameChoice (fun q => and_congr ?_ Iff.rfl)
  rw [inv_iff, inv_iff]
  change (∀ x, q (-@Phi.i k _ P R x) = q x) ↔ (∀ x, q (@Phi.i k _ P R x) = q x)
  simp [RatPSD.square, -RatPSD.bil_diag]

theorem Points.height_reverse [@Points.HeightAPI k _ P] :
    @Points.HeightAPI k _ P.reverse := by
  obtain ⟨fresh, unit, lifts, pic, lift, i, bound, le⟩ := ‹@Points.HeightAPI k _ P›
  refine @Points.HeightAPI.mk k _ P.reverse fresh unit lifts ?_ ?_ ?_ ?_ ?_
  · intro R h
    rw [P.picSpec_reverse, P.picBil_reverse]
    exact pic h
  · intro R a h p D hd
    rw [P.q_reverse]
    exact lift a h hd
  · intro R a h x
    rw [P.q_reverse]
    change a.q (-@Phi.i k _ P R x) = _
    simpa [RatPSD.square, -RatPSD.bil_diag] using i a h x
  · intro n b
    obtain ⟨C, hC, hh⟩ := bound b
    refine ⟨C, hC, ?_⟩
    intro R a h x D hd
    rw [P.q_reverse]
    exact hh a h hd
  · intro R a h z x
    rw [P.q_reverse]
    exact le a h z x

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
