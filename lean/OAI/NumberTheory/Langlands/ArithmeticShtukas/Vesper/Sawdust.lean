module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chirp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cashing
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-! Strike and billing lemmas -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
open Gauss _root_.Filter _root_.Topology

lemma strike_eq (v : Vesper l y) (i : Sigil) (s : (needle i).Leaf) :
    v.strike i s = (needle i).peak := by
  have e : v.price i s = 0 := by cases s <;> rfl
  rw [strike,e,add_zero,sq,mul_div_cancel_right₀ _ (Micro.peak_pos _).ne']

lemma lot_le (v : Vesper l y) (i : Sigil) :
    v.lot i ≤ (needle i).mass := by
  refine (TrimBits.lot_le ..).trans ?_
  simp [TrimBits.quota]

lemma bill_le (v : Vesper l y) (z : Badge → ℕ) (A : Badges) :
    v.bill (A.withZoom z) ≤ (A.withZoom z).mass := by
  rw [bill,Sigils.mass_withZoom,Badges.withZoom,
    Finset.prod_image (fun _ _ _ _ e => (Prod.mk.inj e).1)]
  exact Finset.prod_le_prod₀ (fun _ _ => (TrimBits.lot_pos ..).le) (fun _ _ => lot_le ..)

def Cheap (m : Micro) : Prop :=
  1 ≤ m.peak ∧ 6 * debris m < 1 ∧ toll (debris m) m.peak ≤ m.M⁻¹

variable {I : Type} {U : UFrame I}

lemma cheap {m : I → Micro} (h : BigMicro U m) : ∀ᶠ i in U.f, Cheap (m i) := by
  apply Eventually.and
  · growth unfold [Micro.peak,Micro.nu] [h.scale]
  apply Eventually.and <;>
    growth unfold [toll,debris,Micro.soot,Micro.peak,Micro.nu] [h.scale]

lemma rind_tendsto {b : I → Sigil} (h : BigMicro U (needle ∘ b)) :
    Tendsto (fun i => rind (b i)) U.f (𝓝 0) := by
  let m := needle ∘ b
  have eq i : rind (b i) = (Fintype.card (m i).Leaf : ℝ) * (m i).M⁻¹ := by
    rw [Micro.card_leaf]
    simp [rind,scraps,m]
  simp_rw [eq, Micro.card_leaf]
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  simp only [dist_zero_right,Real.norm_eq_abs]
  change BigMicro U m at h
  growth unfold [Micro.trunc] [h.scale,hp]

lemma rindSum_tendsto {z : I → Badge → ℕ} {A : Badges} {f : Face}
    (on : Terrain.On U f A z) :
    Tendsto (fun i => rindSum (A.withZoom (z i))) U.f (𝓝 0) := by
  simp_rw [rindSum,Badges.withZoom,Finset.sum_image (fun _ _ _ _ e => (Prod.mk.inj e).1)]
  rw [show (0:ℝ) = ∑ _ ∈ A, (0:ℝ) by simp]
  exact tendsto_finsetSum _ (fun b hb => rind_tendsto (on.flight.big b hb))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
