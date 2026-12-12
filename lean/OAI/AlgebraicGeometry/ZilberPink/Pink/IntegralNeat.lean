module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.DomainAction
public import OAI.AlgebraicGeometry.ZilberPink.Pink.InducedLevel
import OAI.NumberTheory.Transcendence.Groups.Arith.Levels

/-!
# Small crisp levels.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PointedDomain
variable {m : PointedDomain} {K L : m.Level}

lemma Gamma_mono (h : K.val ≤ L.val) : m.Gamma K ≤ m.Gamma L := by
  intro g hg
  rw [mem_Gamma] at hg ⊢
  obtain ⟨hm,hr,hd⟩ := hg
  exact ⟨hm,hr,h hd⟩

lemma Gamma_levelAt (m : PointedDomain) (K : m.Level) :
    m.Gamma K = m.moves ⊓ DefinedOver.levelAt K.val 1 := by
  ext g
  rw [mem_Gamma,Subgroup.mem_inf,DefinedOver.mem_levelAt]
  simp

theorem IntegralNeat.mono (hc : m.IntegralNeat L) (h : K.val ≤ L.val) : m.IntegralNeat K :=
  ⟨hc.centerless,hc.neat.mono (Gamma_mono h),(Gamma_mono h).trans hc.integral⟩

theorem exists_crisp (m : PointedDomain) (hc : m.P.Centerless) : ∃ K, m.IntegralNeat K := by
  obtain ⟨K,hN,h⟩ := QGrp.exists_small_neat
    (m.P.rational.isLevel_standard.2.mem_nhds (one_mem _))
  refine ⟨K,hc,(hN 1).mono (by rw [Gamma_levelAt]; exact inf_le_right), ?_⟩
  intro g hg
  obtain ⟨-,hr,hd⟩ := (mem_Gamma g).mp hg
  exact (m.P.rational.diagonal_mem_standardLevel ⟨g,hr⟩).mp (h hd)
