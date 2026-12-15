module

public import OAI.NumberTheory.Beal.Packet.Sees
public import OAI.NumberTheory.Beal.WindowPrice.Local

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Packet
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A : Type} [Fintype A]
variable {v : FinPlace K} {κ : ℝ}
variable (P : Packet K q A) (L : ScaledModel v κ) [L.WindowLaws]
variable (a : A) (s : Slot K) {g h : ℝ}

theorem read_marker_le_tap :
    (P.marker a s h).read L ≤ Read.tap (up h) (fun _ => id) := by
  rw [P.read_marker]
  refine Finset.sup_le fun b _ => Finset.sup_le fun i _ => ?_
  refine ((P.markerWin a s b i).read_le_tap L le_rfl).trans (Read.le_iff.mpr ?_)
  intro W x hx
  rw [World.sees_tap] at hx ⊢
  exact ⟨hx.1, hx.2.map _⟩

theorem read_marker_zero :
    (P.marker a s 0).read L = ⊥ :=
  le_bot_iff.mp (by simpa using P.read_marker_le_tap L a s (h := 0))

theorem read_marker_mono (hle : g ≤ h) :
    (P.marker a s g).read L ≤ (P.marker a s h).read L := by
  rw [P.read_marker, P.read_marker]
  exact Finset.sup_mono_fun fun _ _ =>
    Finset.sup_mono_fun fun _ _ => Win.read_mono L _ hle le_rfl

theorem read_marker_ub (hle : g ≤ h) :
    ((P.marker a s h).read L).UB ((P.marker a s g).read L)
      (Asymptotic.const L.U (2 * q * P.angle.ω * (P.angle.leaf s.band).len * (h - g))) := by
  have hd : 2 * q * P.angle.ω * (P.angle.leaf s.band).len * (h - g) =
      ∑ b : Bool, ∑ _i : Fin q, (P.angle.side b).mass *
        (P.angle.leaf s.band).len * (h - g) := by
    simp only [Angle.mass_side, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
  rw [P.read_marker, P.read_marker, hd, map_sum]
  refine Read.ub_finset_sup fun b _ => ?_
  rw [map_sum]
  exact Read.ub_finset_sup fun i _ => (P.markerWin a s b i).read_ub L hle

theorem read_markers_le_tap (slots : A → Multiset (Slot K)) :
    (P.markers slots h).read L ≤ Read.tap (up h) (fun _ => id) := by
  refine Read.le_iff.mpr fun _ _ hx => P.sees_markers_iff.mpr ⟨hx.assigns,
    fun _ _ _ => hx.mono (P.read_marker_le_tap ..)⟩

end OAI.NumberTheory.Beal.Packet
