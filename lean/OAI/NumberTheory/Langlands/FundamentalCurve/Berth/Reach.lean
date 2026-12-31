module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Berth.Payload
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.ProfileRules

/-!
Reachability of operators via approximate lifting in large outer payloads.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Berth

open Payload Filter
open scoped Ac

variable {G : Ground} [G.Places] {A : Arena G} {k : Type} [Field k]
  {W : Wires A k} {D : W.Denoms} {C : Ac.{0}} {j : W.C → C}
  {γ : Ultrafilter G.Far} {χ : G.Pt} {v : ℝ}
  {p : Payload W j γ} {P H : Pattern G.Z} {X Y : W.C}

namespace Payload

theorem pulse_nonneg (H : Pattern G.Z) (a : G.Z) (i : G.Far) :
    0 ≤ pulse H a i :=
  mul_nonneg (i.duration_pos _).le (H.nonneg _)

theorem pulse_le (h : H ≤ P) (a : G.Z) (i : G.Far) :
    pulse H a i ≤ pulse P a i :=
  mul_le_mul_of_nonneg_left (h.2 _) (i.duration_pos _).le

theorem pulse_zero (a : G.Z) (i : G.Far) : pulse 0 a i = 0 := by simp [pulse]
theorem pulse_add (H K : Pattern G.Z) (a) (i : G.Far) :
    pulse (H + K) a i = pulse H a i + pulse K a i := by simp [pulse, mul_add]

section

variable (hp : p.Valid D P χ v)
include hp

theorem Valid.mark_zero (X) (a i) : p.mark 0 X a i = ⊤ := by
  rw [mark, pulse_zero]
  exact (hp.reads a i).age_zero X

theorem Valid.mark_le {K} (h : H ≤ K) (hk : K ≤ P) (X) (a i) :
    p.mark K X a i ≤ p.mark H X a i :=
  (hp.reads a i).older _ (pulse_nonneg ..) (pulse_le h ..) (pulse_le hk ..)

theorem Valid.grade (B K : Pattern G.Z) (h : B + K ≤ P) {r : Mor X Y} (hr : W.Strict r)
    (a i) :
    gap ((p.T a i).image ((p.cabin a i).view r) (p.mark B X a i))
      (p.mark (B + K) Y a i) =
        pulse K a i * W.score.q (A.inc i.pt) (pulse K a i) r := by
  simp only [mark, pulse_add]
  exact (hp.reads a i).grade hr (pulse_nonneg ..) (pulse_nonneg ..)
    ((pulse_add ..).symm.trans_le (pulse_le h ..))

theorem Valid.gap_ran {r : Mor X Y} (hr : W.Strict r) (h : H ≤ P) (a i) :
    gap ((p.T a i).ran ((p.cabin a i).view r)) (p.mark H Y a i) =
      pulse H a i * W.score.q (A.inc i.pt) (pulse H a i) r := by
  have e := hp.grade 0 H (by rwa [zero_add]) hr a i
  rw [hp.mark_zero, (p.T a i).image_top, zero_add] at e
  exact e

end

variable (p)

/-- Ideal far answer at lift height `H`. -/
def target (H : Pattern G.Z) (f : G.Z → G.Z → Mor X Y) :
    Fam p.T (bip (j X) (j Y)) :=
  fun a i => (p.T a i).fat (p.pose f a i) (p.mark H Y a i)

/-- A relation landing near the target with low specialized deficit. -/
structure Hit (R : p.S.pred (bip (j X) (j Y))) (H : Pattern G.Z)
    (f : G.Z → G.Z → Mor X Y) (ε : ℝ) : Prop where
  near : p.ch.Approx R (p.target H f) ε
  low : p.σ.deficit R ≤ p.σ.scale * ε

variable {p}

theorem Hit.mono {R H} {f : G.Z → G.Z → Mor X Y} {ε δ}
    (h : p.Hit R H f ε) (he : ε ≤ δ) : p.Hit R H f δ :=
  ⟨h.near.mono he, h.low.trans (mul_le_mul_of_nonneg_left he p.σ.nonneg)⟩

end Payload

omit [G.Places] in
/-- Large smooth requests. -/
def bulk (G : Ground) : Filter (Pattern G.Z) :=
  map (Subtype.val : {H : Pattern G.Z // H.IsProfile} → _) atTop

omit [G.Places] in
instance [Pattern.CylRules G.K] : (bulk G).NeBot := by
  let S := {H : Pattern G.Z // H.IsProfile}
  have : Nonempty S := ⟨⟨0, Pattern.isProfile_zero⟩⟩
  have : IsDirectedOrder S := by
    constructor
    rintro ⟨H, h⟩ ⟨K, k⟩
    exact ⟨⟨H + K, h.add k⟩, le_add_of_nonneg_right (Pattern.zero_le K),
      le_add_of_nonneg_left (Pattern.zero_le H)⟩
  exact map_neBot

omit [G.Places] in
theorem bulk_prof : ∀ᶠ P in bulk G, P.IsProfile :=
  eventually_map.mpr (.of_forall fun P => P.property)

omit [G.Places] in
theorem bulk_fits (h : H.IsProfile) : ∀ᶠ P in bulk G, Fits H P :=
  eventually_map.mpr <|
    (eventually_ge_atTop (⟨H, h⟩ : {K : Pattern G.Z // K.IsProfile})).mono
      fun _ hp => ⟨h, hp⟩

omit [G.Places] in
theorem Payload.Fits.zero [Pattern.CylRules G.K] : Fits 0 P :=
  ⟨Pattern.isProfile_zero, Pattern.zero_le P⟩

/-- Induction invariant: lift to any inner profile, to any accuracy,
in every sufficiently large outer packet. -/
def Reach (D : W.Denoms) (j : W.C → C) (γ : Ultrafilter G.Far) (χ : G.Pt) (v : ℝ)
    (f : G.Z → G.Z → Mor X Y) : Prop :=
  ∀ ⦃H : Pattern G.Z⦄, H.IsProfile → ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∀ᶠ P in bulk G, ∀ ⦃p : Payload W j γ⦄, p.Valid D P χ v → ∃ R, p.Hit R H f ε

end OAI.NumberTheory.Langlands.FundamentalCurve.Berth
