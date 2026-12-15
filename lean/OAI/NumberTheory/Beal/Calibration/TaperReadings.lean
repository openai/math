module

public import OAI.NumberTheory.Beal.Calibration.TaperRamp
public import OAI.NumberTheory.Beal.Calibration.Primed
public import OAI.NumberTheory.Beal.WindowPrice.Read
public import OAI.NumberTheory.Beal.Profile.Rules
import OAI.NumberTheory.Beal.Packet.Sees
import OAI.NumberTheory.Beal.WindowPrice.Local
import OAI.NumberTheory.Beal.Calibration.TaperCollect

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

open scoped Matrix

/-- Packet carrying slot τ at index x. -/
def packet (s : Input K) (x : A) (τ : Gal(K/ℚ)) : A × Letter s.m :=
  (x, .inl (.inl (s.slot τ)))

/-- Signal after transformation at the gate input. -/
def signal (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) (z : S.P.Assign) : 𝓞 K :=
  let i := packet s j.1 τ
  (S.P.stage.M *ᵥ ((S.P.leaf i).sig (z i b))) j.2

def tintWin (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) : Win K S.P.env :=
  Win.marker (S.P.angle.side b) (fun z => τ⁻¹ • signal S j τ b z)
    ((S.P.typed_proj (packet s j.1 τ) b).post
      (fun x => τ⁻¹ • (S.P.stage.M *ᵥ ((S.P.leaf _).sig x)) j.2))

/-- Read all transformed leaves through the ramp. -/
def tint (H : ℝ) : Read L.series (fun _ => S.P.env) :=
  Finset.univ.sup fun j => Finset.univ.sup fun τ => Finset.univ.sup fun b =>
    (tintWin S j τ b).read L (S.P.angle.leaf S.band) (ramp H j.2) 0

variable {L} {W : World L.series} {z : W.Val (fun _ => S.P.Assign)}

theorem realizesProfile_signal {H : ℝ} (ht : W.Sees (tint S L H) z)
    (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) :
    L.RealizesProfile W (.full (S.P.angle.side b))
      ((S.P.angle.leaf S.band).up 0 (ramp H j.2))
      (fun i w => τ⁻¹ • signal S j τ b (z i w)) := by
  simp only [tint, World.sees_finset_sup, Win.sees_read, Band.lid_zero, Finset.mem_univ,
    forall_true_left] at ht
  exact (((ht.2 j).2 τ).2 b).2

variable (L) [L.WindowLaws]

/-- The transformed readings at the original height cost nothing extra. -/
private theorem low_le (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) :
    (tintWin S j τ b).read L (S.P.angle.leaf S.band) S.top 0 ≤ S.newMarks.read L := by
  refine Read.le_iff.mpr fun W z hz => ?_
  rw [Win.sees_read, Band.lid_zero]
  refine ⟨hz.assigns, ?_⟩
  simp only [S.newMarks_eq_sum, Test.read_sum, World.sees_finset_sup,
    Packet.sees_marker, Finset.mem_univ, forall_true_left] at hz
  let x (k : Fin q) (i w) := τ⁻¹ • S.P.sig (packet s j.1 τ) b k (z i w)
  let D := S.P.angle.leaf S.band
  let c := Cut.full (S.P.angle.side b)
  have hx (k) : L.RealizesProfile W c (D.up 0 S.top) (x k) := ((hz.2 j.1).2 τ).2 b k
  have hs : L.RealizesProfile W c (D.up 0 S.top) (∑ k, (τ⁻¹ • S.P.stage.M j.2 k) • x k) :=
    .sum fun k _ => (hx k).smul (D.window_up ..).toRadial _
  refine hs.congr (.of_forall fun i => funext fun w => ?_)
  change _ = τ⁻¹ • signal S j τ b (z i w)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, signal, Matrix.mulVec,
    dotProduct, Finset.smul_sum, smul_mul']
  rfl

/-- Leaf charge to upgrade from today's markers. -/
theorem tint_ub [IsGalois ℚ K] (H : ℝ) :
    (tint S L H).UB (S.newMarks.read L)
      (Asymptotic.const L.U (∑ j : A × Fin q,
        S.P.angle.ω * charge S.P.angle S.band (Module.finrank ℚ K) H S.top j.2)) := by
  refine collect fun j => ?_
  rw [show S.P.angle.ω * charge S.P.angle S.band (Module.finrank ℚ K) H S.top j.2 =
      Fintype.card Gal(K/ℚ) * (Fintype.card Bool *
        (S.P.angle.ω * (S.P.angle.leaf S.band).len * max (ramp H j.2 - S.top) 0)) by
    rw [charge, Fintype.card_bool, ← IsGalois.card_aut_eq_finrank,
      Nat.card_eq_fintype_card]
    norm_num; ring]
  refine collect_const fun τ => collect_const fun b => ?_
  rw [show S.P.angle.ω = (tintWin S j τ b).cut.J.mass from (S.P.angle.mass_side b).symm]
  refine ((tintWin _ _ _ _).read_ub_top L (le_max_right ..) ?_).mono le_rfl
    (low_le S L j τ b)
  intro r _
  simpa only [zero_div, add_zero] using
    sub_le_iff_le_add'.mp (le_max_left (ramp H j.2 - S.top) 0)

end OAI.NumberTheory.Beal.Calibration.Taper
