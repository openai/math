module
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore

/-!
# Difference estimates after smooth composition

Taylor errors for fixed smooth functions acting on symbols, especially
the two basic cases: preserve comparisons, quadratic error to linearization.
Corollaries of `sym_taylor` (for the small-difference case).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

variable {E D F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Gauge} {k : ℕ∞} {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ} {m : Mask ι}
  {u v : ℋ (E → D)} {f : D → F} {S : Set D}

/-- Taylor residual for two symbol arguments differing by a small symbol,
composed with a fixed smooth function. Safety needed only at the base. -/
theorem sub_radPoly
    (hd : G.Sym k (fun z => u z - v z) x c s m)
    (hv : G.Sym k v x c 1 m)
    (sv : G.Safe S (v x))
    (hS : IsOpen S) (hf : COn ⊤ f S)
    (hs : ¬ G.Dom (1 : ℋ ℝ) s)
    (n : ℕ) :
    G.Sym k (fun z => f (u z) - radPoly (n+1) f (v z) (u z - v z)) x c (s^(n+1)) m := by
  let := Axes.ofBasis (Module.finBasis ℝ D)
  have b : G.Dom s 1 := (Dom.total (1 : ℋ ℝ) s).resolve_left hs
  have ct {t : ℋ ℝ} (ht : Ev (t ∈ Icc 0 1)) : G.Dom t 1 :=
    Dom.of_le (ht.mono fun h => by simpa [abs_of_nonneg h.1] using h.2)
  have safe {t : ℋ ℝ} (ht : Ev (t ∈ Icc 0 1)) :
      G.Safe S (v x + t • (u x - v x)) := by
    refine sv.perturb hS (fun h => hs (h.trans ?_))
    simpa [dist_eq_norm] using ((ct ht).smul hd.val).norm
  -- Taylor with symbolic control along the moving segment.
  -- Elaborate regularity after fixing arguments via hv and hd.
  have h := sym_taylor (n := n) (f := fun _ => f) (s := 1)
    (fun _ ht => by
      apply UCAt.of_ev
      exact (safe ht).mem.mono fun hw =>
        CAt.chain (f := Prod.snd) ((hf _ hw).lower le_top) contDiffAt_snd)
    hv.uc hd
    (fun _ ht w _ => by
      have hm := hv.add (((Sym.const (ct ht)).smul hd).mono (by simpa using b))
      exact hm.smooth (fun _ h => (hf _ h).pds w le_top) (safe ht))
  simp only [add_sub_cancel, mul_one] at h
  apply h.congr
  evt [sv.mem, hv.uc.continuous] with hS' hv
  filter_upwards [hv.eventually (hS.mem_nhds hS')] with z hz
  rw [evalAt_radPoly ((hf _ hz).lower le_top)]

/-- Fixed smooth post-composition preserves comparisons (no smallness needed). -/
theorem diff_post
    (hd : G.Sym k (fun z => u z - v z) x c s m)
    (hu : G.Sym k u x c 1 m) (hv : G.Sym k v x c 1 m)
    (su : G.Safe S (u x)) (sv : G.Safe S (v x))
    (hS : IsOpen S) (hf : COn ⊤ f S) :
    G.Sym k (fun z => f (u z) - f (v z)) x c s m := by
  by_cases hs : G.Dom (1 : ℋ ℝ) s
  · have hf' : COn k f S := hf.lower le_top
    exact ((hu.smooth hf' su).sub (hv.smooth hf' sv)).mono hs
  simpa [radPoly] using hd.sub_radPoly hv sv hS hf hs 0

/-- Symbolic quadratic error for linearization (no smallness needed). -/
theorem quad_post
    (hd : G.Sym k (fun z => u z - v z) x c s m)
    (hu : G.Sym k u x c 1 m) (hv : G.Sym k v x c 1 m)
    (su : G.Safe S (u x)) (sv : G.Safe S (v x))
    (hS : IsOpen S) (hf : COn ⊤ f S) :
    G.Sym k (fun z => f (u z) - f (v z) - fderiv ℝ f (v z) (u z - v z)) x c (s^2) m := by
  by_cases hs : G.Dom (1 : ℋ ℝ) s
  · have hf' : COn k (fderiv ℝ f) S :=
      fun _ h => (hf _ h).fderiv_right (WithTop.coe_le_coe.mpr le_top)
    refine ((hd.diff_post hu hv su sv hS hf).sub ?_).mono
      (by simpa [sq] using hs.mul (Dom.refl (a := s)))
    simpa only [one_mul] using (hv.smooth hf' sv).eval hd
  simpa [sub_sub, radPoly, Finset.sum_range_succ] using hd.sub_radPoly hv sv hS hf hs 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym
