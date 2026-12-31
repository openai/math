module
public import OAI.MathematicalPhysics.VacuumCollapse.VIJointAF

/-!
# Helpers for compactly supported changes in Smooth AF
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.AF

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise

open SmoothBranching

variable [API] {K : Set (V 3)} {p p' : AF}
  {ι : Type} {l : Filter ι} {q q' : ι → AF}

lemma exists_change (p : AF) (hK : IsCompact K) {d : Data}
    (hv : d.SmoothVac) (he : EqOn d p.d Kᶜ) :
    ∃ p' : AF, p'.d = d ∧ p'.m = p.m := by
  obtain ⟨R, hR⟩ := compact_outside hK
  exact ⟨p.change hv fun x hx => he (hR x hx), rfl, rfl⟩

lemma tendsto_change (hK : IsCompact K) (hq : Tendsto q l (𝓝 p))
    (ht : TendsCOn ∞ l (fun i => (q' i).d) p'.d univ)
    (he : ∀ᶠ i in l, EqOn (q' i).d (q i).d Kᶜ) :
    Tendsto q' l (𝓝 p') := by
  obtain ⟨R, hR⟩ := compact_outside hK
  exact tendsto_of_eq hq (fun x => ht x trivial) (he.mono fun _ hi x hx => hi (hR x hx))

lemma exists_tendsto_change (hK : IsCompact K) (hq : Tendsto q l (𝓝 p)) (p' : AF)
    {v : ι → Data} (ht : TendsCOn ∞ l v p'.d univ)
    (he : ∀ᶠ i in l, (v i).SmoothVac ∧ EqOn (v i) (q i).d Kᶜ) :
    ∃ q' : ι → AF, Tendsto q' l (𝓝 p') ∧ ∀ᶠ i in l, (q' i).d = v i := by
  have : Nonempty AF := ⟨p⟩
  choose! q' hq' _ using fun i => exists_change (q i) hK (d := v i)
  have hd : ∀ᶠ i in l, (q' i).d = v i := he.mono fun i hi => hq' i hi.1 hi.2
  refine ⟨q', tendsto_change hK hq (fun x hx => (ht x hx).congr ?_ .rfl) ?_, hd⟩
  · filter_upwards [tendsto_fst.eventually hd] with z hz using congrFun hz.symm z.2
  · filter_upwards [hd, he] with i hi hi'
    rw [hi]
    exact hi'.2

lemma m_eq_of_compact (hK : IsCompact K) (he : EqOn p.d p'.d Kᶜ) :
    p.m = p'.m := by
  obtain ⟨R, hR⟩ := compact_outside hK
  exact m_eq fun x hx => he (hR x hx)

lemma static_of_compact (hK : IsCompact K) (he : EqOn p'.d p.d Kᶜ)
    (hp : ∃ R, p.d.StaticEnd p.m R) :
    ∃ R, p'.d.StaticEnd p'.m R := by
  rw [m_eq_of_compact hK he]
  obtain ⟨R, hR⟩ := compact_outside hK
  obtain ⟨S, hS⟩ := hp
  exact ⟨max R S, fun x hx =>
    (he (hR x ((le_max_left _ _).trans hx))).trans (hS x ((le_max_right _ _).trans hx))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.AF
