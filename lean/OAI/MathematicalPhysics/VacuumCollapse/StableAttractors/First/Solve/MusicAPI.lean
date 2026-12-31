module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Music
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Run
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Troupe

-- internal

/-!
# Validity of the macro multiplier

For `music_good` use `Troupe` directly at the wheel, for sufficiently
large `depth`, and the trial specialization principle `lastly`: keep
everything except the bank and period parameters fixed. Thus we have
a fixed regularity requirement and a divergent budget. See [V] D11.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

-- Price notation: ¤ and ¤[hs] for price only (optional ¤{ids} to unfold).

open scoped Budget -- internal

public section
noncomputable section

open scoped Dominance Price

variable [Cut]

theorem music_good :
    UsuallyT (Performance (depth / 100) per bank wheel (fun t => (anchor t).ref)
      cube levels music) := /-impl-/ by
  apply lastly
  refine ((le_depth baseReg).and wheel_bundle).mono ?_
  rintro tr ⟨hd, h⟩ b p hb hp
  have z := h b p hb hp
  obtain ⟨we, wl⟩ := z.well

  have bm : 10000 ≤ baseReg := ¤{baseReg}[Cut.hM, Cut.hm]
  have hi (s) (hs : s ∈ insert 0 levels) : 0 ≤ s ∧ s + 50 ≤ ridge depth := by
    simp only [levels, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> price only [hd, bm]
  have keys : Keys (insert 0 levels) :=
    ⟨by simp [levels], Set.mem_insert _ _, fun h => (hi _ h).1⟩
  have circuit : Circuit depth well ((well + Red.lip) / 2) (fun [Cur] => @per (last b p)) cube
      (fun t => (@wheel _ (last b p) t).frame) :=
    ⟨z.cyclic.lower (Nat.le_self_pow (by decide) _), bm.trans hd,
      Ev.all (Nat.succ_pos _), ¤[we], wl.le, ¤[wl], ¤[wl, lip_range.2]⟩
  obtain ⟨_, _, troupe⟩ := circuit.troupe keys (fun s hs => ¤[(hi s hs).2])

  have big : Huge (fun [Cur] => @bank (last b p)) := fun c =>
    (Filter.tendsto_atTop_add_const_right _ (1 : ℝ)
      (tendsto_natCast_atTop_atTop.comp hb)).eventually (Filter.eventually_ge_atTop c)
  have sub := Set.subset_insert (0 : ℝ) levels
  have result := troupe.performance (m := depth / 100)
    ((Nat.div_le_self _ _).trans ¤) sub (fun s hs => (hi s (sub hs)).2) big
  evt [result]
  apply Classical.epsilon_spec
  unfold anchor
  rw [well_last]
  exact result

omit [Cut] in
/-- Transfer finite order symbol bounds, as order tends to infinity
and constants are controlled by the gauge. -/
theorem Slow.transfer {n k : ℋ ℕ} {r : Gauge} {C : ℋ ℝ} {m : ℝ} {a : ℋ (PDO.Symb 4 ℝ)}
    (hn : ∀ j : ℕ, Ev (j ≤ n))
    (hb : r.Dom C 1)
    (h : Ev (Slow n k m C a)) :
    (DSS.standard r).S m 1 a := /-impl-/ by
  intro z hz
  refine ⟨?_, ?_⟩
  · intro j _
    evt [h, hz, hn j] with h hz l
    exact (h.smooth z hz).lower (Nat.cast_le.mpr l)
  · intro w _ _
    simp only [one_mul]
    let v : ℋ ℝ := Torus.br z.2 ^ m * (w.map ((DSS.standard r).cap z)).prod
    change r.Dom (pds w a z) v
    have l : Ev (‖pds w a z‖ ≤ C * v) := by
      evt [h, hz, hn w.length] with h hz i
      exact h.bound z hz w i
    dominance only [hb, l]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
