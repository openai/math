module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ClosureTools
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Hop

/-!
Near a live point we can retain liveness cheaply.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}
variable [Finite L] {c : LocalScene p N} {K : Kit c.s p N L}
  {T : Stamp c.s p N L}

open scoped Topology

variable {t u : ℝ} {M : Osc p L}

omit [Finite L] in
lemma near_hop (M : Osc p L) (t : ℝ) :
    ∀ᶠ u in 𝓝 t, t = u ∨ Hop M t u ∧ bank M t u = ∅ := by
  have ev : ∀ᶠ u in 𝓝 t, ∀ z ∈ events M, z=t ∨ z<min t u ∨ max t u<z := by
    rw [eventually_all_finset]
    intro z _
    rcases lt_trichotomy z t with h|h|h
    · filter_upwards [lt_mem_nhds h] with u hu
      exact .inr (.inl (lt_min h hu))
    · exact Eventually.of_forall fun _ => .inl h
    · filter_upwards [gt_mem_nhds h] with u hu
      exact .inr (.inr (max_lt h hu))
  filter_upwards [ev] with u hu
  refine or_iff_not_imp_left.mpr fun ne => ⟨⟨ne, ?_⟩, ?_⟩
  · intro z hz
    rcases hu z hz with rfl|h|h
    · exact (le_total z u).imp (le_min le_rfl) (max_le le_rfl)
    · exact .inl h.le
    · exact .inr h.le
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro o ho
    obtain ⟨ho, eq⟩ := Finset.mem_filter.mp ho
    have ue : u ∈ events M := by
      rw [← eq, Port.time]
      split
      · exact lo_event M ho
      · exact hi_event M ho
    rcases hu u ue with h|h|h
    · exact ne h.symm
    · exact h.not_ge (min_le_right ..)
    · exact h.not_ge (le_max_right ..)

variable [Process] [Helpers] (P : Probe c.D.data L)

theorem near (hK : K.Good) (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in 𝓝 t, ∃ S, Charge c P K S ε ∧
      ∀ Z, K.Live t Z → (K.add S).Live u Z := by
  obtain ⟨k,hk,hr⟩ := K.exists_rep (0,t)
  have ev : ∀ᶠ u in 𝓝 t, |t-u| * height L < ε :=
    (show Continuous (fun u => |t-u| * height L) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using he))
  filter_upwards [near_hop K.osc t, ev] with u hu he'
  have hc := (Charge.copy_slate (P := P) hK hk u).mono he'.le
  refine ⟨_,hc,fun Z hz => ?_⟩
  rcases hu with rfl|⟨hu,hb⟩
  · exact hz.extend Kit.sub_add hK hc.target
  constructor
  · intro l
    have y := hu.uses hK.toValid (hz.here l)
    rw [hb, Finset.coe_empty, Set.union_empty] at y
    exact y
  intro l l' e
  have eq : k l = k l' := Kit.control_add_slate e
  have old : K.Rel (0,t) l l' := (hr l).symm.trans (eq ▸ hr l')
  rcases le_total t u with h|h
  · exact (hu.control hK.toGood (by rw [min_eq_left h]; exact old) _ _).mp (hz.control old)
  · exact (hu.control hc.target.toGood (by rw [min_eq_right h]; exact e) _ _).mp (hz.control old)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
