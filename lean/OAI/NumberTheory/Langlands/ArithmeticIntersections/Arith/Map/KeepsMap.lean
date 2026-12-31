module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.KeepsInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Local strength

`KeepsAt`: optimizer retention on the image of old cuts. In a
degree-preserving realization this yields strength at the bundle.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open scoped Ac

variable {R S : Arith}

def StrongAt (m : Map R S) (A : R.Bundle) : Prop :=
  ∀ (J : CutTilt A.Cut) (x : ℝ),
    (m.bundle A).tiltSup (J.refMap m.g.sub) x = A.tiltSup J x

theorem strong_iff_strongAt {m : Map R S} : m.Strong ↔ ∀ A, m.StrongAt A :=
  Iff.rfl

def KeepsAt (m : Map R S) (A : R.Bundle) : Prop :=
  (m.bundle A).KeepsOpt (Set.range m.g.sub)

variable {m : Map R S} {A B : R.Bundle}

theorem CutExact.payoff (hc : m.CutExact) (A : R.Bundle)
    (J : CutTilt A.Cut) (x) (p) :
    (m.bundle A).payoff (J.refMap m.g.sub) x (m.g.sub p) = A.payoff J x p := by
  simp only [Bundle.payoff, CutTilt.refMap, List.map_map, Function.comp_def, hc A,
    ← m.exactG.sub_inf, m.rk_g_sub]

theorem KeepsAt.strongAt (h : m.KeepsAt A) (hc : m.CutExact) : m.StrongAt A := by
  intro J x
  apply le_antisymm
  · unfold KeepsAt at h
    obtain ⟨_, ⟨p,rfl⟩, he⟩ := h.optimum (J.refMap m.g.sub)
      ((J.uses_refMap ..).mpr fun _ _ => ⟨_,rfl⟩) x
    rw [← he, hc.payoff]
    exact le_iSup (A.payoff J x) p
  · change (⨆ p, A.payoff J x p) ≤ _
    refine iSup_le fun p => ?_
    rw [← hc.payoff]
    exact le_iSup ((m.bundle A).payoff _ x) _

private theorem map_sat {f : Mor A.obj B.obj} (hf : f.SatMono) :
    (m.c.map f).SatMono := by
  let C : R.Bundle := ⟨_, _, IsoA.refl _, hf.bundle⟩
  have he : ShortExactA f f.range.proj := ⟨hf.monic, f.exact_range, Sb.proj_epic _⟩
  exact (m.bundle A).satMono_of_short (m.bundle B) (m.bundle C) (m.exactC he)

theorem KeepsAt.satMono [S.Coherent] (h : m.KeepsAt B)
    {f : Mor A.obj B.obj} (hf : f.SatMono) :
    m.KeepsAt A := by
  unfold KeepsAt at *
  have h' := Bundle.KeepsOpt.push (A := m.bundle A) h (map_sat hf)
  rw [m.bundle_map] at h'
  specialize h' ⟨_, m.exactG.sub_range _⟩
  convert h' using 1
  have hm := m.exactG.map_monic ((A.monic_map_iff B _).mpr hf.monic)
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨_, m.exactG.sub_push _ _⟩
  · rintro ⟨q,hq⟩
    exact ⟨_, (m.exactG.sub_pull _ _).trans (by rw [hq, hm.pull_push])⟩


theorem KeepsAt.epic [S.Coherent] (h : m.KeepsAt B)
    {f : Mor B.obj A.obj} (hf : f.Epic) :
    m.KeepsAt A := by
  unfold KeepsAt at *
  have h' := Bundle.KeepsOpt.pull (A := m.bundle A) h (m.exactC.map_epic hf)
  rw [m.bundle_map] at h'
  specialize h' ⟨_, m.exactG.sub_ker _⟩
  convert h' using 1
  have he := m.exactG.map_epic (B.epic_map A hf)
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨_, m.exactG.sub_pull _ _⟩
  · rintro ⟨q,hq⟩
    exact ⟨_, (m.exactG.sub_push _ _).trans (by rw [hq, he.push_pull])⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
