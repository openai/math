module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative.Exposed
public import OAI.NumberTheory.Langlands.Jensen.MarkMotion
import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.BLine.HarmMax
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Offer

/-!
# Locally constant harmonic references

At each perturbation, a fixed-endpoint geodesic at harmonic parameter
is marked and locally constant at classical points. If its values are
scalar bounded pointwise, this is also uniform across the parameter set.

Together with return this provides auxiliary references.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative

open Geometry.Langlands

open BLine Set Filter Topology MeasureTheory Theater

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}


section

variable (x y : S A)

private lemma disp_iff {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (c : ℝ) :
    interp x y b ≤ shift (interp x y a) c ↔ ∀ᵐ u ∂displacement x y, (b-a) * u ≤ c := by
  have := BTMetric.rankCC (S A)
  rw [← ae_displacement_le, BT.interp_eq_apt x y a,
    BT.interp_eq_apt x y b, BT.displacement_apt]
  simp only [Ramp.mix_apply _ _ ha.1 ha.2, Ramp.mix_apply _ _ hb.1 hb.2,
    Ramp.zero_apply, Ramp.id_apply, mul_zero, zero_add, ← sub_mul]
  exact ae_map_iff (by fun_prop) measurableSet_Iic

private lemma chain {X Y : S A} {c d : ℝ} (h : Between X c)
    (l : Y ≤ shift X d) (r : X ≤ shift Y d) :
    Between Y (c + d) := by
  constructor
  · rw [neg_add, ← shift_shift, shift_le_iff, neg_neg]
    exact h.1.trans r
  · rw [← shift_shift]
    exact l.trans (shift_mono_left _ h.2)

private lemma clear {X Y : S A} {c d : ℝ} (h : Between X c) (k : Between Y d) :
    Y ≤ shift X (c+d) := by
  refine k.2.trans (le_trans ?_ (shift_mono_left (c+d) h.1))
  dsimp
  rw [shift_shift, neg_add_cancel_left]


lemma interp_bounded {D : Set ℝ} (range : D ⊆ Icc 0 1)
    (h : ∀ a ∈ D, ∃ c, Between (interp x y a) c) :
    ∃ c, ∀ a ∈ D, Between (interp x y a) c := by
  rcases D.eq_empty_or_nonempty with e|⟨a, ha⟩
  · exact ⟨0, by simp [e]⟩
  obtain ⟨c, hc⟩ := h a ha
  by_cases sub : ∀ t ∈ D, t = a
  · exact ⟨c, fun t ht => (sub t ht).symm ▸ hc⟩
  push Not at sub
  obtain ⟨b, hb, ne⟩ := sub
  obtain ⟨d, hd⟩ := h b hb
  have tail : ∀ᵐ u ∂displacement x y, |u| ≤ (c+d) / |b-a| := by
    filter_upwards [(disp_iff x y (range ha) (range hb) _).mp (clear hc hd),
      (disp_iff x y (range hb) (range ha) _).mp (clear hd hc)] with u h₁ h₂
    rw [le_div_iff₀' (abs_pos.mpr (sub_ne_zero.mpr ne)), ← abs_mul, abs_le]
    exact ⟨by linarith only [h₂], h₁⟩
  have pair {r t} (hr : r ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :=
    (disp_iff x y hr ht _).mpr (tail.mono fun u hu => calc
      _ ≤ |(t-r) * u| := le_abs_self _
      _ ≤ |u| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (abs_le.mpr (by constructor <;> linarith [hr.1, hr.2, ht.1, ht.2]))
      _ ≤ _ := hu)
  exact ⟨_, fun t ht => chain hc (pair (range ha) (range ht)) (pair (range ht) (range ha))⟩

end

open Jensen

lemma Close.of_tendsto {ι : Type} {l : Filter ι} {u v : ι → S A} {a}
    (x : Tendsto u l (𝓝 a)) (y : Tendsto v l (𝓝 a)) :
    Close l u v := by
  apply High.of_tendsto
  simpa [Function.comp_def] using (BTMetric.continuous_gap.tendsto (a,a)).comp (x.prodMk_nhds y)

/-- Enough to crop an expression against. -/
structure Light (s : Stage K S) (R : ℕ × K → S A) : Prop where
  mark (n) : MarkOn S (s.T n).U ((s.T n).gens (s.T n).U) (fun z => R (n,z))
  lit (n) : (s.T n).Lit (fun z => R (n,z))
  lc (n z) : pt z ∈ (s.T n).U → z ∈ LC R n

variable {s : Stage K S} {R : ℕ × K → S A} {Q : ℕ × K → S B}

lemma Light.zero : Light s (0 : ℕ × K → S A) where
  mark _ := .const _
  lit _ := ⟨.const _, fun _ _ => ⟨0, by simp [Between]⟩⟩
  lc _ _ _ := Eventually.of_forall (fun _ => rfl)

lemma Light.tensor (x : Light s R) (y : Light s Q) :
    Light s (fun i => S.mul (R i) (Q i)) where
  mark n := (x.mark n).mul (y.mark n)
  lit n := (x.lit n).mul (y.lit n)
  lc n z hz := by
    have a := x.lc n z hz
    have b := y.lc n z hz
    simp only [LC, mem_ofPred] at *
    filter_upwards [a,b] with w aw bw
    rw [aw,bw]

lemma Light.act (x : Light s R) (j : A.Iso B) :
    Light s (fun i => S.act j (R i)) where
  mark n := (x.mark n).act j
  lit n := (x.lit n).act j
  lc n z hz := Eventually.mono (x.lc n z hz) fun _ h => congrArg (S.act j) h

lemma Pack.light_ref (P : Pack s A) (h : Light s P.moving) : Light s P.ref :=
  (Light.zero.tensor h).act P.iso

variable [IsAlgClosed K]

lemma Light.backdrop [CompleteSpace K] (g : s.Good)
    (x : Light s R) {r : s.Site → S A}
    (center : Close atTop (fun n => R (n, s.x)) (fun _ => r none))
    (bd : ∀ v, 0 < s.H (some v) → Close (s.readout v) (fun _ => r (some v)) R) :
    Backdrop s r R where
  pos n := (x.mark n).signed _
  harm n := (x.mark n).rank (g.valid n).isOpen
    ((g.valid n).joint _ (g.valid n).isOpen subset_rfl)
  center := center
  bd := bd

theorem Light.interpolation [Rack.NatTransferWorks.{0,0}] [Rack.TransferAPI.{0,0}]
    (g : s.Good) {x y : ℕ → S A} {t : ℕ × K → ℝ}
    (harm : ∀ n, HarmOn (s.T n).U (fun z => t (n,z)))
    (range : ∀ n z, pt z ∈ (s.T n).U → t (n,z) ∈ Icc 0 1)
    (bounds : ∀ n z, pt z ∈ (s.T n).U → ∃ d, Between (interp (x n) (y n) (t (n,z))) d) :
    Light s (fun i => interp (x i.1) (y i.1) (t i)) := by
  have mark (n) : MarkOn S _ ((s.T n).gens (s.T n).U)
      (fun z => interp (x n) (y n) (t (n,z))) :=
    (MarkOn.const _).interp (.const _) (harm n) (range n) (harmOn_const _)
  refine ⟨mark, fun n => ⟨(mark n).reg, ?_⟩, ?_⟩
  · obtain ⟨d, hd⟩ := interp_bounded (x n) (y n)
      (D := (fun z => t (n,z)) '' (pt ⁻¹' (s.T n).U))
      (image_subset_iff.mpr (fun z hz => range n z hz))
      (by rintro _ ⟨z,hz,rfl⟩; exact bounds n z hz)
    exact fun p hp => ⟨d, ((tendsto_pt_cn p).eventually ((g.valid n).isOpen.mem_nhds hp)).mono
      (fun z hz => hd _ ⟨z,hz,rfl⟩)⟩
  · exact fun n z hz => ((harm n _ hz).constant_pt).mono fun _ => congrArg (interp (x n) (y n))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative
