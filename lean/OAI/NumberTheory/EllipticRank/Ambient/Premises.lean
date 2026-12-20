module

public import OAI.NumberTheory.RankCircuits.NSA.Named
public import OAI.NumberTheory.EllipticRank.Ambient.Score
public import OAI.NumberTheory.EllipticRank.Ambient.Match
public import OAI.NumberTheory.EllipticRank.Ambient.Capacity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA
open Housing
open Pitch (bell)

variable [Spectrum.WAPI]

structure Scenery.Privileges (s : Scenery) : Prop where
  score : Score s.theater.P s.K0
  house : Nonempty s.theater.House

/-- Main premises for mask preparation. -/
structure Premises (s : Hy Scenery) : Prop where
  size : StageLimits (snapshot s)
  pitch : Pitch.On ★(s.dial)
  pad : ★(s.pad) = padCount
  privileges : ★(s.Privileges)
  veto : Geo.Veto bell ★(s.dial.toEnv) ★(s.stock)

/-- Obtaining all premises. -/
theorem premises (geo : Geo.Goal) (host : Hospitality) {K0 : ℝ} (uni : Uniform K0)
    (z : Soundstage) (cost : z.K0 = ★(K0))
    (i : ★[k := z.k](∃ u : k.K, u^2 = -1)) :
    ∃ s, Premises s ∧ snapshot s = z.toStageData := by
  obtain ⟨x,h⟩ := Pitch.start
  have can : Geo.Can bell ★(x.toEnv) := by
    rw [h.env]
    exact geo _ (Geo.large_Ej _ (by decide))
  obtain ⟨S,fits,veto⟩ := can
  suffices ∃ s : Hy Scenery, (snapshot s).like z.toStageData ∧ ★(s.dial) = x ∧
      ★(s.pad) = padCount ∧ ★(s.Privileges) ∧ ★(HEq S s.stock) by
    obtain ⟨s,e,d,p,g,f⟩ := this
    have e' := StageData.match_of_like e
    refine ⟨s,⟨by rw [e']; exact z.size, d.symm ▸ h, p, g, ?_⟩,e'⟩
    have d' : ★(x.toEnv) = ★(s.dial.toEnv) := by
      standardize with d; rw [d]
    refine @veto_match _ _ _ _ _ (@veto) d' ?_
    standardize with f
    exact f
  have nz := pad_large
  have lane := z.lane_fit h
  unfold Soundstage.padCard at lane
  have pad := Soundstage.pad_fit h
  have prime := z.prime_fit h
  have depth := z.depth_fit h
  have mem := z.size.q_mem
  have fin := z.fin
  have ne := z.nonempty
  have n : ★(x.n) = z.n := h.n.trans z.size.n.symm
  simp only [StageData.like,snapshot]
  std_named [k := z.k, kit := z.kit, padCount := padCount,
      L := z.L, primes := z.primes, q := z.q, bar := z.bar]
    with fits i cost nz lane pad prime depth mem fin ne n
  obtain ⟨H⟩ := host k.K i x.d
  let s : Scenery := {
    toStationField := k
    kit := kit
    L := L
    primes := primes
    q := q
    q_mem := mem
    pad := padCount
    pad_pos := ⟨nz⟩
    bar := bar
    K0 := K0
    dial := x
    stock := S
    fits := fits
    lane_fit := lane
    pad_fit := pad
    prime_fit := prime
    depth_fit := by exact_mod_cast depth
    scene := H.scene
    costs := H.costs
    desk := H.desk
    chart := H.chart }
  have priv : s.Privileges :=
    ⟨uni k.K i H,⟨H.estate,H.spirit⟩⟩
  exact ⟨s,⟨rfl,.rfl,cost.symm,n,rfl,rfl,rfl,rfl⟩,rfl,rfl,priv,.rfl⟩

end OAI.NumberTheory.EllipticRank.Casting
