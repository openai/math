module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Port
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Solver -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Concert -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveThaw

-- internal

/-!
# From forced solves to linearized solves

Fixed period, vacuum case. Solving for small positive multiples of
a forcing with controlled slopes gives a solution of the linearized
equation. Use ultralimit of slopes (Rellich) and the solver's smooth
secant estimate at two derivatives loss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

open scoped Dominance

open Red

-- begin internal

open scoped FastGear Matrix.Norms.Elementwise

-- Price notation: ¤ and ¤[hs] for price only (optional ¤{ids} to unfold).

open scoped Budget

lemma slope_limit {k : ℕ} {u : ℋ Cell} (hk : 0 < k) (b : Gear.O k 100 u 1)
    {e : ℝ} (s : Ev (u.Allowed true e)) :
    ∃ h : Cell, h.Allowed true e ∧ Gear.Has k 100 h ∧ Gear.o k 30 (u - h) 1 := by
  have l : (30 : ℝ) < 100 := ¤
  obtain ⟨g, bg, cg, x⟩ := Gear.thaw_cv hk ¤ l b.fst
  obtain ⟨v, bv, cv, -⟩ := Gear.thaw_cv hk ¤ l b.snd.snd.fst
  obtain ⟨f, bf, cf, y⟩ := Gear.thaw_cv hk ¤ l b.snd.snd.snd
  have n : Function.support f ⊆ cone e := by
    intro z hz
    obtain ⟨_, p, q⟩ := (s.and ((tendsto_pi_nhds.mp y z).eventually_ne hz)).exists
    exact p.2.supp q
  have z : Gear.o k 30 (u.β - 0) 1 :=
    Gear.pace_nil (s.mono fun t => t.2.noGas rfl) b.nn
  exact ⟨(g, 0, v, f),
    ⟨Met.Symm.closed.mem_of_tendsto x (s.mono fun t => t.1),
     Met.Symm.closed.mem_of_tendsto y (s.mono fun t => t.2.sym), n, fun _ => rfl⟩,
    bg.prod (Gear.has_zero.prod (bv.prod bf)), cg.prod (z.prod (cv.prod cf))⟩

-- end internal

/-- Extract linearized solvability from small actual solves of the
vacuum reduction with forcing. -/
public theorem vac_linear_lift {k : ℕ} {a : Anchor} {c : Cell}
    (hc : Entry 35 k true a c) (hc₀ : T a.ref c = 0)
    {e : ℝ} (he : a.e ≤ e) (f : Met)
    (h : ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∃ t ∈ Set.Ioc 0 ε,
      ∃ u : Cell, u.Allowed true e ∧ Gear.Bd k 100 u K ∧
        T a.ref (c + t • u) = t • f) :
    ∃ u : Cell, u.Allowed true e ∧ Gear.Has k 30 u ∧
      dT a.ref c u = f := /-impl-/ by
  -- Choose an infinitesimal chord and take ultralimit of slopes.
  obtain ⟨K, h⟩ := h
  obtain ⟨t, cv, pos, b⟩ := Gear.exists_tiny
    (fun t => ∃ u : Cell, u.Allowed true e ∧ Gear.Bd k 100 u K ∧ T a.ref (c + t • u) = t • f)
    (fun ε l => Ev.all <| by
      intro; obtain ⟨t, p, q⟩ := h ε l
      exact ⟨t, p.1, p.2, q⟩)
  simp only [Ev.exists_iff, Ev.and_iff] at b
  obtain ⟨u, s, b, solve⟩ := b
  have w : Gear.O k 100 u 1 :=
    (show Gear.O k 100 u K from Gear.pace_big b).dom (by dominance only []) (Ev.all zero_le_one)
  have hk := hc.pos
  obtain ⟨z, ok, g, close⟩ := slope_limit hk w s
  refine ⟨z, ok, g.lower ¤, ?_⟩

  -- Divide smooth secant estimate by `t`; replace slope `u` by limit `z`.
  have p := Camp.static hc
  have step : Gear.O k ((20 : ℕ) + 2) (c + t • u - c) t :=
    (((w.smul_one t).rcongr (pos.mono abs_of_pos)).lower ¤).congr
      (Ev.all (add_sub_cancel_left ..).symm)
  have diff := (p.strum le_rfl ¤
    (s.mono fun x => hc.allowed.add ((x.lower he).smul _))
    ((step.tiny cv).lower ¤)).secant_smooth step
  have lin := p.push' le_rfl ¤ (s.mono fun x => (x.sub ok).lower he) (close.lower ¤)
  have loss : Gear.o k (20 : ℕ) (f - linT k true a c z) 1 := by
    refine (((diff.smul t⁻¹).rcongr ?_).add lin).congr ?_
    · evt [pos]; rw [abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne']
    · evt [pos, solve]
      rw [solve, hc₀, sub_zero, add_sub_cancel_left, map_smul,
        ← smul_sub, inv_smul_smul₀ pos.ne', map_sub, sub_add_sub_cancel]
  rw [← linT_eq (hc.lower ¤ ¤) ⟨g.lower ¤, g.fst.lower ¤, ok.lower he⟩]
  exact (sub_eq_zero.mp (((Ev.const_iff.mp loss.has).norm_eq_zero hk).mp
    (tendsto_nhds_unique tendsto_const_nhds loss.norm_cv))).symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
