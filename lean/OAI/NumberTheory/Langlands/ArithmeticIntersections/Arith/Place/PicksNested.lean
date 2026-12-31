module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-! Nested sectors and their evaluations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

variable {R : Arith} {u v w : R.Place}

theorem Eval.Over.trans {e : u.Eval} {d : v.Eval} {c : w.Eval}
    (h : e.Over d) (k : d.Over c) (l : w.Under v) : e.Over c :=
  fun X hx => (h _ (l.isLocal hx)).trans (k X hx)

namespace SectorOf

variable [GroupingEval R] (h : v.SectorOf u) {e : u.Eval}

include h

theorem over_part (p : e.Picks v) : e.Over (e.part v) :=
  h.eval.over_iff_part.mpr ⟨p, rfl⟩

theorem expand_over (d : v.Eval) : (d.expand u).Over d :=
  h.eval.over_iff.mpr rfl

theorem part_expand (p : e.Picks v) : (e.part v).expand u = e :=
  (h.eval.over_iff.mp (h.over_part p)).symm

theorem expand_part (d : v.Eval) : (d.expand u).part v = d :=
  (h.eval.over_iff_part.mp (h.expand_over d)).2.symm

theorem len_part (p : e.Picks v) {X} (hx : u.IsLocal X) :
    (e.part v).len (v.part X).obj = e.len X := by
  rw [← h.eval.len_expand _ hx, h.part_expand p]

theorem picks_of_under (g : w.Under v) (p : e.Picks w) : e.Picks v := by
  by_contra q
  exact (ne_of_gt p) (h.eval.len_eq_zero q (g.isLocal (w.isLocal_window ..)))

theorem picks_under_iff (g : w.Under v) :
    e.Picks w ↔ e.Picks v ∧ (e.part v).Picks w := by
  by_cases p : e.Picks v
  · rw [and_iff_right p]
    unfold Eval.Picks
    rw [h.over_part p _ (g.isLocal (w.isLocal_window ..))]
  · exact iff_of_false (fun q => p (h.picks_of_under g q)) (fun r => p r.1)

theorem expand_expand (g : w.SectorOf v) (f : w.SectorOf u) (d : w.Eval) :
    (d.expand v).expand u = d.expand u :=
  f.eval.over_iff.mp ((h.expand_over _).trans (g.expand_over d) g.under)

end SectorOf

theorem Eval.picks_self [GroupingEval R] (e : u.Eval) : e.Picks u :=
  (u.sector_self.eval.over_iff_part.mp (show e.Over e from fun _ _ => rfl)).1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

variable {R : Arith} {u v : R.Place}

theorem Coprime.not_picks (h : u.Coprime v) (e : u.Eval) : ¬ e.Picks v := by
  intro p
  let X := v.window 0 1
  have hx : u.IsLocal X := by
    by_contra h
    exact (ne_of_gt p) (e.len_off h)
  obtain ⟨d, hd⟩ := hx
  have le : -d ≤ 0 := neg_nonpos_of_nonneg hd.1
  have m : (u.proj (-d) 0 X).Monic :=
    (u.proj_exact le X).monic_iff.mpr ((u.killed_iff_trans hd.1 (neg_add_cancel d)).mp hd)
  have z : IsZeroA (u.reduce (-d) 0 X) := (h _ _ _ _).of_iso (tBraid ..)
  have zh : IsZeroA (u.shift 0 X) :=
    m.cancel.mp ((z.eq_to _).trans (z.eq_to _).symm)
  have dz := R.deg_eq_zero_of (zh.of_iso (u.shiftUnit X).symm)
  simp [X, width, v.weight_pos.ne'] at dz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

variable {R : Arith} [Grouping R] [GroupingEval R]
  {I J : Type} {u : I → R.Place} {v : J → R.Place} {f : J → I}
  (g : ∀ i, (u i).Groups (fun j : {j // f j = i} => v j))
  (c : Pairwise fun j k => (v j).Coprime (v k))

include g c

omit [GroupingEval R] in
/-- In a grouping by fibers, a pick must be in the correct fiber. -/
theorem fiber_of_pick {i : I} {e : (u i).Eval} {j} (h : e.Picks (v j)) : f j = i := by
  by_contra bad
  have cp : (u i).Coprime (v j) := ((g i).api.coprime_iff _).mpr fun k =>
    c fun eq => bad (eq ▸ k.2)
  exact cp.not_picks e h

theorem unique_pick_fiber (i : I) (e : (u i).Eval) : ∃! j, e.Picks (v j) := by
  obtain ⟨j,h,uniq⟩ := (g i).unique_pick e
  refine ⟨j,h,fun k hk => ?_⟩
  exact congrArg Subtype.val (uniq ⟨k,fiber_of_pick g c hk⟩ hk)

theorem epsilon_eq_iff_pick [Nonempty J] (i : I) (e : (u i).Eval) (j : J) :
    Classical.epsilon (fun k => e.Picks (v k)) = j ↔ e.Picks (v j) := by
  have ex := unique_pick_fiber g c i e
  have p := Classical.epsilon_spec ex.exists
  exact ⟨fun eq => eq ▸ p, fun h => ex.unique p h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
