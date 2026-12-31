module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym

/-!
# Taylor symbols in the unit-cost case
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {E F D ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D κ] [Fintype κ]

theorem tape_evalAt_one (f : E → F) (x v : E) :
    (tape 1 f x).evalAt x (x+v) = f x + fderiv ℝ f x v := /-impl-/ by
  rw [Tape.evalAt, add_sub_cancel_left, Tape.eval, Fin.sum_univ_two, fderiv_eq_sum]
  simp only [Fin.val_zero, Fin.val_one, HTape.eval_succ (n := 0),
    HTape.eval_zero_degree _ _ Fin.elim0, Nat.cast_zero, zero_add, inv_one, one_smul]
  rfl

namespace Gauge

/-- Taylor remainder composed with base point `b` and step `v`.
Unit costs and amplitude for `f` along the segment suffice if the
two maps have unit drift amplitude. -/
theorem taylor_step {G : Gauge} {b v : ℋ (E → D)} {x : ℋ E} {f : ℋ (D → F)}
    {k : ℕ∞} {c : ℋ (ι → ℝ)} {r : ℋ ℝ} {m : Mask ι}
    (n : ℕ) (hb : G.Drift k b x c 1 m) (hv : G.Sym k v x c r m) (hd : G.Drift k v x c 1 m)
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc 0 1) → G.Sym (k + (n+1)) f (b x + t • v x) 1 1) :
    G.Sym k (fun z => f (b z + v z) - (tape n f (b z)).evalAt (b z) (b z + v z))
      x c (r^(n+1)) m := /-impl-/ by
  rw [show (fun [Cur] => r^(n+1)) = (fun [Cur] => r^(n+1)*1) by simp]
  refine sym_taylor (f := fun _ => f)
    (fun t ht => (hf t ht).uc.comp (x := (x, b x + t • v x)) (f := Prod.snd)
      (.of_ev (.all contDiffAt_snd)))
    hb.uc hv (fun t ht w hw => ?_)
  have bnd : G.Dom t 1 :=
    .of_le (ht.mono fun h => by simpa [abs_of_nonneg h.1] using h.2)
  have seg : G.Drift k (fun y => t • v y) x c 1 m := by
    simpa only [mul_one] using! hd.map (bnd.smul (.const (ContinuousLinearMap.id ℝ D)))
  apply Sym.comp (f := fun y => b y + t • v y) (g := pds w f) _ (hb.add seg).fits_one
  simpa [Pi.one_def, List.map_const'] using (hf t ht).pds (l := k) w (by simp [hw])

end Gauge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
