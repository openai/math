module

public import OAI.NumberTheory.EllipticRank.Ambient.Pitch
public import OAI.NumberTheory.EllipticRank.Ambient.Snapshot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq StageSize

@[trop_unfold] abbrev padCount := EjN 14

theorem pad_large : padCount ≠ 0 := by
  exact_mod_cast (show (padCount : ℝˢ) ≠ 0 by trop)

namespace Soundstage
variable (z : Soundstage)

theorem degree : z.k.dg ≤ Cloud 640000000 := by
  have : hlog z.k.dg ≤ hlog (Cloud 640000000) := by trop [z.size.log_dg]
  lcash [Cloud_pos 640000000]

def padCard : ℝˢ :=
  ★[l := z.L, k := z.k, p := padCount]((Nat.card (Fin p × (l × Arch k.K)) : ℝ))

theorem pad_capacity : z.padCard ≤ Cloud 630000000 := by
  have e : z.padCard = padCount * (hcard z.L * z.k.dg) := by
    unfold padCard
    standardize
    simp only [Nat.card_prod,Nat.card_fin,Nat.cast_mul]
    rw [Nat.card_eq_fintype_card (α := Arch _), NumberField.Embeddings.card]
  trop [z.degree,z.facts]

theorem place_capacity :
    (HFinset.card z.primes : ℝˢ) * z.k.dg ≤ Cloud 630000000 := by
  trop [z.degree,U.light_mod z.primes]

theorem lane_fit {x} (h : Pitch.On x) :
    z.padCard ≤ (★(x.s))⁻¹ := by
  have hs : ★(x.s) = Pitch.s := by
    have f := h.env
    unfold Pitch.s
    standardize with f; exact congrArg Housing.Env.s f
  rw [hs]
  refine z.pad_capacity.trans ?_
  have : Slack 630000000 ≤ (Geo.N0 : ℝˢ)^40 := by trop
  unfold Cloud
  lcash [Pitch.str]

theorem pad_fit {x} (h : Pitch.On x) :
    padCount ≤ ★(x.I.G) := by
  rw [show ★(x.I.G) = Drum.G from Eq.trans (by standardize; rfl) h.drum.2.2.1]
  exact_mod_cast (show (padCount : ℝˢ) ≤ Drum.G by trop)

theorem prime_fit {x} (h : Pitch.On x) :
    HFinset.card z.primes ≤ ★(x.I.l) := by
  rw [show ★(x.I.l) = Drum.l from Eq.trans (by standardize; rfl) h.drum.2.1]
  exact_mod_cast (show (HFinset.card z.primes : ℝˢ) ≤ Drum.l by trop [U.light_mod z.primes])

theorem depth_fit {x} (h : Pitch.On x) :
    0 ≤ z.bar ∧ 2 * z.bar ≤ ★(x.I.B) := by
  rw [show ★(x.I.B) = Drum.B from Eq.trans (by standardize; rfl) h.drum.2.2.2.2.1]
  trop [z.size.bar]

end Soundstage
end OAI.NumberTheory.EllipticRank.Casting
