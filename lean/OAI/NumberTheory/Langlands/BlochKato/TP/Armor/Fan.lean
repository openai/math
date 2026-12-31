module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Listen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Pulse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Offset
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas

/-!
# Colored offset criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)} {x y : ℕ} {e : Seam K}

variable {L : GField} {f : Seam K} {C : Set (Paint K)}

/-- A pair of seams is guarded by payments on the displacement contact
profile. Only need some scaling. -/
def Fan (F : Fabric R (Paint K)) : Prop :=
  ∀ {x y : ℕ} {e f : Seam K}, x ≠ y → Neat e → Neat f →
    ∀ {L : GField} {U : Set (TimeGroup L.G)} (hU : IsCompact U), 1 ∉ U →
    (∀ z w : TimeGroup K, e z ≠ 0 → f w ≠ 0 →
      TimeGroup.map (GalCompact.artin K L) (z*w⁻¹) ∈ U) →
    ∃ b : ℝ, F.Guard {seam x y e, seam x y f} (tack K x (b • pulse hU))

lemma cover_pair {a b : Paint K} (ca : F.Covers {a} C) (cb : F.Covers {b} C) :
    F.Covers {a,b} C := by
  apply Covers.ofGuards
  intro c hc hn
  rcases hc with rfl|hc
  · exact ca.guard (F.guard_mem rfl hn)
  · exact cb.guard (F.guard_mem hc hn)

variable {σ τ : L.G} {v : FinPlace L}

lemma Heard.offset (hv : Heard F C x L v) (ha : Fan F)
    (hxy : x ≠ y) (he : Neat e) (hf : Neat f)
    (ce : F.Covers {seam x y (e.piece L σ)} C)
    (cf : F.Covers {seam x y (f.piece L τ)} C)
    (hp : 2 < logPrime v.p) (hu : v.ramIdx ℚ = 1)
    {j : ℕ} (hoff : Offset e f (j * logPrime v.p)) :
    σ = v.arFrob ℚ ^ j * τ := by
  rw [← mul_inv_eq_iff_eq_mul]
  let t := j * logPrime v.p
  let U : Set (TimeGroup L.G) :=
    {s : Multiplicative ℝ | s.toAdd ∈ Set.Icc (t-2) (t+2)} ×ˢ {σ * τ⁻¹}
  have mem (z) : z ∈ U ↔ |z.1.toAdd - t| ≤ 2 ∧ z.2 = σ * τ⁻¹ := by
    simp only [U, Set.mem_prod, Set.mem_ofPred, Set.mem_Icc, Set.mem_singleton_iff, abs_le]
    apply and_congr_left
    intro _
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  have force (i : ℤ) (h : |i * logPrime v.p - t| ≤ 2) : i = j :=
    pitch_unique i j (p := logPrime v.p) (by simpa using h.trans_lt hp)
  by_cases h1 : 1 ∈ U
  · obtain ⟨h,he⟩ := (mem _).mp h1
    have h0 := force 0 (by simpa using h)
    obtain rfl : j = 0 := by omega
    simpa using he.symm

  have hU : IsCompact U := by
    unfold U
    apply IsCompact.prod
    · exact isCompact_Icc (α := ℝ)
    · exact isCompact_singleton
  obtain ⟨b,gb⟩ := ha hxy (he.piece L σ) (hf.piece L τ) hU h1 (by
    intro z w hz hw
    apply (mem _).mpr
    constructor
    · change |z.1.toAdd + -w.1.toAdd - t| ≤ 2
      rw [← sub_eq_add_neg]
      exact hoff.piece σ τ z w hz hw
    · change color K L (z*w⁻¹) = _
      rw [map_mul,map_inv,e.monoHue_piece _ _ z hz,f.monoHue_piece _ _ w hw])
  obtain ⟨w,hw,hpos⟩ := hv _ ((cover_pair ce cf).guard gb)
  have hpos' : 0 < v.primeLambda U := by
    by_contra! h
    change 0 < b * pulse hU w at hpos
    rw [pulse_prime hU hw, nonpos_iff_eq_zero.mp h, ENNReal.toReal_zero, mul_zero] at hpos
    exact hpos.false
  obtain ⟨i,g,hg,hf,_⟩ := (v.primeLambda_pos U).mp hpos'
  obtain ⟨h,he⟩ := (mem _).mp hg
  change g = _ at he
  rw [← he, pitch_color v hu hf, force i h, zpow_natCast]
