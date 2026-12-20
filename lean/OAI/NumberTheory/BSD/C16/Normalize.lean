module

public import OAI.NumberTheory.BSD.Curve
public import OAI.NumberTheory.BSD.Statement

import OAI.NumberTheory.RankCircuits.Analytic.HW.Model
import OAI.NumberTheory.RankCircuits.EC.MetricExists
import OAI.NumberTheory.RankCircuits.EC.Standard
import OAI.NumberTheory.RankCircuits.XL.Reef.LedgeProof
import OAI.NumberTheory.ShaFiniteness.Green.Defined

open OAI.NumberTheory.RankCircuits
open WeierstrassCurve

namespace OAI.NumberTheory.BSD.C16

section Factors
open XL

/-- An atlas local polynomial, even at bad places, is determined by
the matching representation data. -/
private lemma poly_unique {p q : Nat.Primes} {A B : Classic.Atlas}
    {V : Gal.GRep p} (ha : A.Here q V) (hb : B.Here q V) :
    A.poly q = B.poly q := by
  have hg : A.good q ↔ B.good q := ha.ur.trans hb.ur.symm
  have hd : A.det q = B.det q := by
    classical
    unfold Classic.Atlas.det
    exact if_congr hg rfl rfl
  have ht : A.trace q = B.trace q := by
    by_cases h : A.good q
    · exact_mod_cast (ha.good h).symm.trans (hb.good (hg.mp h))
    have h' := mt hg.mpr h
    by_cases hi : V.HasInv q
    · have ha' := ha.mult h ((ha.inv.mp hi).resolve_left h)
      have hb' := hb.mult h' ((hb.inv.mp hi).resolve_left h')
      have hmul : ((q.val : ℤ) + 1) * A.trace q = ((q.val : ℤ) + 1) * B.trace q := by
        exact_mod_cast ha'.symm.trans hb'
      exact mul_left_cancel₀ (by positivity) hmul
    have ha' : A.trace q = 0 := by
      by_contra ht
      exact hi (ha.inv.mpr (.inr ht))
    have hb' : B.trace q = 0 := by
      by_contra ht
      exact hi (hb.inv.mpr (.inr ht))
    rw [ha', hb']
  rw [Classic.Atlas.poly, hd, ht, Classic.Atlas.poly]

public theorem localFactor_variableChange
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (c : VariableChange ℚ) :
    EllipticRank.localFactor E = EllipticRank.localFactor (c • E) := by
  let := Reef.ledge
  obtain ⟨A, ha, hpa⟩ := Reef.Ledge.matchPoly E
  obtain ⟨B, hb, hpb⟩ := Reef.Ledge.matchPoly (c • E)
  funext s q
  obtain ⟨n, hn, hpr⟩ := Nat.exists_infinite_primes (q.val + 3)
  let p : Nat.Primes := ⟨n, hpr⟩
  have hodd : 2 < p.val := by change 2 < n; omega
  have hqp : q ≠ p := ne_of_apply_ne Subtype.val (by change q.val ≠ n; omega)
  obtain ⟨V, hV⟩ := Reef.Ledge.tate (c • E) p
  have hp := poly_unique (ha.change c rfl p hodd V hV q hqp) (hb p hodd V hV q hqp)
  simp only [EllipticRank.localFactor, hpa q, hpb q, hp]

public theorem isLFunction_variableChange
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (c : VariableChange ℚ) :
    EllipticRank.IsLFunction E = EllipticRank.IsLFunction (c • E) := by
  funext L
  simp only [EllipticRank.IsLFunction, localFactor_variableChange E c]

end Factors

open EC

/-- Rational points of the theta model give exactly the actual rational
points of the Weierstrass model, compatibly with the group structure. -/
public theorem geo_equiv (G : Geo) :
    Nonempty ((ShaFiniteness.Defined G ⊥) ≃+ (G.over ℚ).toAffine.Point) := by
  change Nonempty ((ShaFiniteness.Defined G ⊥) ≃+ Points G.a G.b ℚ)
  let D := standard.curve (F := ℚ) (smooth_char_zero G.disc)
  let f := D.map G.curve (algebraMap ℚ ℂ)
  have he : ShaFiniteness.Defined G ⊥ = f.range := by
    ext P
    rw [ShaFiniteness.mem_defined]
    exact (D.mem_range G.curve (algebraMap ℚ ℂ) P).symm
  rw [he]
  exact ⟨(AddMonoidHom.ofInjective (f := f) (D.map_injective ..)).symm⟩

public theorem geo_of_curve (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (G : Geo) (c : VariableChange ℚ), c • E = G.over ℚ := by
  obtain ⟨D, ⟨h₁, h₂, h₃, hd⟩, c, hc⟩ := RankCircuits.HW.exists_short E
  have h : D = shortCurve D.a₄ D.a₆ := by ext <;> simp [shortCurve, h₁, h₂, h₃]
  rw [h, shortCurve_delta, discriminant] at hd
  rw [h] at hc
  obtain ⟨_, hf⟩ := exists_fits (right_ne_zero_of_mul hd)
  obtain ⟨G, hG⟩ := hf.model.exists_geo
  refine ⟨G, c, ?_⟩
  rw [Geo.over, hG]
  exact hc

/-- Interface: Optional change of model preserving points and L-functions. -/
public theorem normalize (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ G : Geo, Nonempty ((ShaFiniteness.Defined G ⊥) ≃+ E.toAffine.Point) ∧
      EllipticRank.IsLFunction E = EllipticRank.IsLFunction (G.over ℚ) := by
  obtain ⟨G, c, hc⟩ := geo_of_curve E
  have hg := geo_equiv G
  rw [← hc] at hg
  refine ⟨G, hg.map (·.trans (RankCircuits.HW.VC.equiv E c)), ?_⟩
  rw [← hc]
  exact isLFunction_variableChange E c

end OAI.NumberTheory.BSD.C16
