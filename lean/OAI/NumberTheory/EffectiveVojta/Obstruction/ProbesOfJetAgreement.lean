module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
public import OAI.NumberTheory.EffectiveVojta.Obstruction.CertifiedProbes
import OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCongruences
import OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeBounds
import OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeDimensions
import OAI.NumberTheory.EffectiveVojta.Obstruction.ColumnRestrictions
import OAI.NumberTheory.EffectiveVojta.Obstruction.FullProbeCertificate

/-!
# Certified probes from agreeing jets

We choose helpers once. At each sufficiently large Taylor degree they yield
probes admitting certificates in arbitrarily large characteristics.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open Filter JetAgreement

private theorem gives (g : JetAgreement) [DecidableEq g.σ] (v : g.Labels) :
    v.inputs.GivesProbes := by
  obtain ⟨growth, hg⟩ := g.dimensions
  refine ⟨growth, Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop (Fintype.card g.σ), hg] with T hT ⟨hr, hc, ha⟩
  have ht : 0 < T := Fintype.card_pos.trans_le hT
  choose M tiny sim using fun i hi ↦ v.simulate T ht (i := i) hi
  let f (i) (a) : Matrix (g.Row T) (g.Col T) ℤ :=
    if h : i = v.star then (g.full T g.z₀ a).submatrix id (g.inc T)
    else g.full T (v.z i) a * M i h
  have hstar (a) : f v.star a = (g.full T g.z₀ a).submatrix id (g.inc T) := dite_eq_left rfl
  have hmix (i) (hi : i ≠ v.star) (a) :
      f i a = g.full T (v.z i) a * M i hi := dite_eq_right hi
  let d : Probes v.params T := {
    Row := g.Row T
    Col := g.Col T
    rowNe := g.row_nonempty T
    aspect := ha
    probe := f
    small := by
      simp only [show v.params.star = v.star from rfl, hstar]
      exact fun a r c ↦ g.small_target T ht a r (g.inc T c)
    tiny := by
      intro i hi a
      rw [hmix i hi]
      exact tiny i hi a
    gain := by
      simp only [show v.params.star = v.star from rfl, hstar]
      obtain ⟨e, d, ne, cost, dvd, saved⟩ := g.gain T ht
      exact ⟨e, d, ne, fun r c ↦ cost r (g.inc T c), fun r c ↦ dvd r (g.inc T c), saved⟩
    sim := by
      intro i hi r c
      simp only [show v.params.star = v.star from rfl, hstar, hmix i hi]
      exact ((sim i hi false r c).sub (sim i hi true r c)).symm.dvd
  }
  refine ⟨d, hr, hc, ?_⟩
  refine (g.full_certificate v.z v.star v.label v.at_star T hT).mono ?_
  rintro p ⟨hp, cert⟩
  refine ⟨hp, Probe.cert_columns (Int.castRingHom (ZMod p))
    (S := fun i ↦ g.full T (v.z i)) (S' := f) (target := v.star)
    (g.inc T) (g.inc_inj T) ?_ (fun i hi ↦ ⟨_, hmix i hi⟩) cert⟩
  intro a; rw [hstar, v.at_star]

/-- The one-target obstruction excludes glued data. -/
public theorem no_jet_agreement_of_probe_obstruction (h : ProbeObstruction) : NoJetAgreement := by
  classical
  intro g
  obtain ⟨v⟩ := g.labels
  exact h _ _ (gives g v)

end OAI.NumberTheory.EffectiveVojta.Obstruction
