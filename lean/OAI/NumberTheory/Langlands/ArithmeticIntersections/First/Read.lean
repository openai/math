module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Console
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WideSlit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.OverlapLength

/-! # Exact slit length inputs for the Roller -/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open Digit OrdFrame Filter _root_.MeasureTheory
open scoped _root_.Topology

variable [BoxBranchAPI] [API] {F : GField} {p : Nat.Primes}

theorem single_length (o : OrdFrame) (ι : F →+* Cp p)
    {X : Profile F.G} (hx : X.Step) {H : ℝ} (hh : 0 ≤ H) :
    Tendsto (printSeries (slotIdeal ι X 0 H)) o.U.f (𝓝 (F.d * H * X.mass)) := by
  obtain ⟨U,hp,he⟩ := ((bar_good (o:=o) (ι:=ι) hx).larger hh).exists
  change Precise U (slotIdeal ι X 0 H) at he
  have h := print_tendsto hp (slotV_valid ι o.stdAxes U 0 hx hh) he
  have c (i) : (Nat.card (o.stdAxes.ι i) / (o.M i:ℝ)) = 1 := by
    change (Nat.card (Fin _) : ℝ) / _ = _
    rw [Nat.card_fin,div_self (by positivity)]
  have k := slotV_gap_std ι o.stdAxes hp hx hh (s:=0) (v:=0) (by simp) he
  rw [slotV] at k
  rw [k] at h
  have d : o.stdAxes.ρ = 1 := rfl
  simpa only [c,d,one_mul,add_zero] using h

theorem wide_length (o : OrdFrame) {X Y : Profile F.G} (hx : X.Step) (hy : Y.Step) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : F →+* Cp p) {H : ℝ}, 0 ≤ H →
      printLimit ι o X Y H = F.d * H * (X ⊓ Y).mass := by
  filter_upwards [wide_slit X Y] with p hp ι H hh
  apply Tendsto.limUnder_eq
  change Tendsto (printSeries (slotIdeal ι X 0 H ⊔ slotIdeal ι Y 0 H)) _ _
  rw [hp]
  exact single_length o ι (hx.inf hy) hh

theorem readTheory : ReadTheory where
  separates o _ _ _ hx hy := by
    obtain ⟨p,h⟩ := (wide_length o hx hy).exists
    exact ⟨p,fun ι => by simpa using h ι zero_le_one⟩
  loss o F p ι f hf t ht := by
    obtain ⟨C⟩ : Nonempty (Cover p f) := inferInstance
    filter_upwards [eventually_gt_atTop ((t + C.charge) * Real.exp C.y)] with H hh
    exact tends_overlapped ι hf C (vertical_good (o:=o) ι ht).trend hh

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
