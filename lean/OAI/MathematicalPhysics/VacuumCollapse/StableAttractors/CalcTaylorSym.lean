module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMixed

/-!
# Taylor residual in symbol classes

`sym_taylor` estimates the Taylor remainder of `f z` from `b z` to
`b z + v z` when it is a function of a parameter `z` (all in a moving
family, `ℋ`). Just bound the top-order derivatives in symbol classes,
evaluated at `b z + t • v z`. In `sym_taylor_terms` one can give a
bound on each term together with its factors from `v`.

Method: do the expansion in `t ∈ [0,1]`, apply ordinary Taylor
estimate to each parameter derivative, and commute derivatives back.
Subtlety: `b`, `v` may have only as much regularity as the symbol
order sought. In `path_bound` we replace inner parameters by polynomials
with the same jet, so as not to impose unwanted regularity assumptions.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology Set
open scoped FastAdditive

variable {E F D ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [axE : Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [axD : Axes D κ]
  {n : ℕ}

/-- The unnormalized n-th coefficient of a path at a point. -/
def pathCoeff (n : ℕ) (h : ℝ → F) (t : ℝ) :=
  pds (List.ofFn fun _ : Fin n => ()) h t

/-- Residual after subtracting through degree strictly below `n`. -/
def pathRem (n : ℕ) (h : ℝ → F) :=
  h 1 - ∑ j ∈ Finset.range n, (j.factorial : ℝ)⁻¹ • pathCoeff j h 0

theorem pathCoeff_iter {h : ℝ → F} {t : ℝ} (hh : CAt n h t) :
    iteratedFDeriv ℝ n h t (fun _ => 1) = pathCoeff n h t :=
  iter_axis hh (fun _ => ())

theorem pathRem_bound {h : ℝ → F} (hh : ∀ t ∈ Icc (0:ℝ) 1, CAt n h t) :
    ∃ t ∈ Icc (0:ℝ) 1, ‖pathRem n h‖ ≤ 2 * ‖pathCoeff n h t‖ := by
  have he : pathRem n h = h 1 - radPoly n h 0 1 := by
    unfold pathRem radPoly
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [pathCoeff_iter ((hh 0 (by simp)).lower (Nat.cast_le.mpr (Finset.mem_range.mp hj).le))]
  have ht : ∀ t ∈ Icc (0:ℝ) 1, CAt n h (0+t • (1:ℝ)) := by simpa using hh
  obtain ⟨t, ht, hb⟩ := taylor_norm ht
  exact ⟨t, ht, by rw [he, ← pathCoeff_iter (hh t ht)]; simpa using hb⟩

section Path
variable {H : E × ℝ → F} {x : E}

include axE in
private theorem pathC {m : ℕ}
    (hh : ∀ t ∈ Icc (0:ℝ) 1, CAt (↑(m+n)) H (x, t)) :
    CAt m (fun z => pathRem n (fun t => H (z, t))) x :=
  ((hh 1 (by simp)).sliceR (m := m) [] (by simp)).sub
    (ContDiffAt.sum fun j hj => contDiffAt_const.fun_smul
      ((hh 0 (by simp)).sliceR _ (by simpa using (Finset.mem_range.mp hj).le)))

private theorem pure_bound (w : List ι)
    (hh : ∀ t ∈ Icc (0:ℝ) 1, CAt (↑(w.length+n)) H (x, t)) :
    ∃ t ∈ Icc (0:ℝ) 1,
      ‖pds w (fun z => pathRem n (fun u => H (z, u))) x‖ ≤
        2 * ‖pds w (fun z => pathCoeff n (fun u => H (z, u)) t) x‖ := by
  let g := fun t => pds w (fun z => H (z, t)) x
  have he (j : ℕ) (hj : j ≤ n) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      pathCoeff j g t = pds w (fun z => pathCoeff j (fun u => H (z, u)) t) x :=
    pds_mixed (hh t ht) w _ (by simpa)
  obtain ⟨t, ht, hb⟩ := pathRem_bound (n := n) (h := g)
    (fun t ht => (hh t ht).sliceL w (by omega))
  have hr : pds w (fun z => pathRem n (fun u => H (z, u))) x = pathRem n g := by
    have hc (j : ℕ) (hj : j ∈ Finset.range n) :
        CAt w.length (fun z => pathCoeff j (fun u => H (z, u)) 0) x :=
      (hh 0 (by simp)).sliceR _ (by simpa using (Finset.mem_range.mp hj).le)
    have hc' (j : ℕ) (hj : j ∈ Finset.range n) :
        CAt w.length (fun z => (j.factorial:ℝ)⁻¹ • pathCoeff j (fun u => H (z, u)) 0) x :=
      contDiffAt_const.fun_smul (hc j hj)
    have hc1 : CAt w.length (fun z => H (z, 1)) x :=
      (hh 1 (by simp)).sliceR [] (by simp)
    unfold pathRem
    rw [pds_sub w hc1 (ContDiffAt.sum hc'), pds_sum w hc']
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [he j (Finset.mem_range.mp hj).le _ (by simp)]
    exact pds_clm ((j.factorial:ℝ)⁻¹ • ContinuousLinearMap.id ℝ F) _ (hc j hj)
  exact ⟨t, ht, by rw [hr, ← he n le_rfl t ht]; exact hb⟩

end Path

include axD in
private theorem path_bound [Fintype ι] {H : D × ℝ → F} {x : E} {g : E → D}
    (w : List ι) (hg : CAt w.length g x)
    (hh : ∀ t ∈ Icc (0:ℝ) 1, CAt (↑(w.length+n)) H (g x, t)) :
    ∃ t ∈ Icc (0:ℝ) 1,
      ‖pds w (fun z => pathRem n (fun u => H (g z, u))) x‖ ≤
        2 * ‖pds w (fun z => pathCoeff n (fun u => H (g z, u)) t) x‖ := by
  let g' := (tape w.length g x).evalAt x
  have hg' (k : ℕ∞) : CAt k g' x := Tape.cAt_evalAt _ _ _
  have he : tape w.length g' x = tape w.length g x := Tape.tape_evalAt (tape_symm hg) x
  have he₀ : g' x = g x := congrArg Tape.value he
  have step (φ : D → F) (hφ : CAt w.length φ (g x)) :
      pds w (fun z => φ (g' z)) x = pds w (fun z => φ (g z)) x := by
    have h : tape w.length (fun z => φ (g' z)) x = tape w.length (fun z => φ (g z)) x := by
      rw [tape_comp (show CAt _ φ (g' x) by rwa [he₀]) (hg' _), tape_comp hφ hg, he]
    exact congrFun h ⟨w, le_rfl⟩
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      CAt (↑(w.length+n)) (fun z : E × ℝ => H (g' z.1, z.2)) (x, t) :=
    (show CAt _ H (g' x, t) by rw [he₀]; exact hh t ht).chain
      (f := fun z : E × ℝ => (g' z.1, z.2)) (x := (x, t))
      (((hg' _).chain (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd)
  obtain ⟨t, ht, hb⟩ := pure_bound w hc
  refine ⟨t, ht, ?_⟩
  rw [← step (fun y => pathRem n (fun u => H (y, u))) (pathC hh),
      ← step (fun y => pathCoeff n (fun u => H (y, u)) t)
        ((hh t ht).sliceR _ (by simp))]
  exact hb

namespace Gauge

variable {P : Gauge} {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ} {k : ℕ∞} {m : Mask ι}

include axD in
theorem sym_path [Fintype ι] {g : ℋ (E → D)} {H : ℋ (D × ℝ → F)}
    (hg : UCAt k g x)
    (hh : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) → UCAt (k+n) H (g x, t))
    (hb : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) →
      P.Sym k (fun z => pathCoeff n (fun u => H (g z, u)) t) x c s m) :
    P.Sym k (fun z => pathRem n (fun u => H (g z, u))) x c s m := by
  have he (j : ℕ) (hj : j ≤ k) :
      Ev (∀ t ∈ Icc (0:ℝ) 1, CAt (↑(j+n)) H (g x, t)) :=
    Ev.forall_imp.mpr fun t ht => hh t ht _ (by push_cast; gcongr)
  constructor
  · intro j hj
    evt [he j hj, hg j hj] with hh hg
    exact (pathC hh).chain hg
  · intro w hw hm
    obtain ⟨t, ht, he⟩ := Ev.exists_and.mp
      (((hg _ hw).and (he _ hw)).mono fun h => path_bound w h.1 h.2)
    exact (((hb t ht).bound w hw hm).norm.const_mul 2).mono_left
      (he.mono fun h => h.trans (le_abs_self _))

end Gauge

theorem pathCoeff_affine [Fintype ι] {f : E → F} {b v : E} {t : ℝ}
    (hf : CAt n f (b+t • v)) :
    pathCoeff n (fun u => f (b+u • v)) t =
      ∑ a : Fin n → ι, (∏ j, Axes.coord (a j) v) • pds (List.ofFn a) f (b+t • v) := by
  refine congrFun (htape_pre (p := fun u : ℝ => b+u • v) (x := t)
    (fun j _ => Axes.coord j v) ?_ (by unfold CAt; fun_prop) hf) (fun _ => ())
  refine Eventually.of_forall fun z i j => ?_
  exact congrArg _ (hasDerivAt_affine b v z).deriv

theorem pathRem_affine [Fintype ι] {f : E → F} {b v : E}
    (hf : CAt n f b) :
    pathRem (n+1) (fun u => f (b+u • v)) =
      f (b+v) - (tape n f b).evalAt b (b+v) := by
  unfold pathRem Tape.evalAt Tape.eval
  dsimp only
  rw [one_smul, add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pathCoeff_affine (by simpa using hf.lower (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))),
    zero_smul, add_zero]
  rfl

namespace Gauge
variable [Fintype ι] [Fintype κ]
  {P : Gauge} {x : ℋ E} {c : ℋ (ι → ℝ)} {r s : ℋ ℝ} {m : Mask ι} {k : ℕ∞}
  {b v : ℋ (E → D)} {f : ℋ (E → D → F)}

theorem sym_taylor_terms
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) →
      UCAt (k + (n+1)) (Function.uncurry f) (x, b x+t • v x))
    (hb : UCAt k b x) (hv : UCAt k v x)
    (ha : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) →
      ∀ a : Fin (n+1) → κ,
        P.Sym k (fun z => (∏ j, Axes.coord (a j) (v z)) •
          pds (List.ofFn a) (f z) (b z+t • v z)) x c s m) :
    P.Sym k (fun z => f z (b z + v z) - (tape n (f z) (b z)).evalAt (b z) (b z + v z))
      x c s m := by
  let g : ℋ (E → E × D × D) := fun z => (z, b z, v z)
  let H : ℋ ((E × D × D) × ℝ → F) :=
    fun p => f p.1.1 (p.1.2.1 + p.2 • p.1.2.2)
  have hg : UCAt k g x := (UCAt.of_ev (Ev.all contDiffAt_id)).prod (hb.prod hv)
  have hh (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 1)) :
      UCAt (k + ↑(n+1)) H (g x, t) := by
    let A : (E × D × D) × ℝ → E × D :=
      fun p => (p.1.1, p.1.2.1 + p.2 • p.1.2.2)
    rw [Nat.cast_succ]
    exact (hf t ht).comp (f := A) (x := (g x, t))
      (UCAt.of_ev (Ev.all (by unfold CAt A; fun_prop)))
  have hr (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 1)) :
      Ev (∀ᶠ z in 𝓝 x, CAt (↑(n+1)) (f z) (b z+t • v z)) := by
    evt [hf t ht (n+1) (by rw [Nat.cast_succ]; exact le_add_self),
      hb.continuous, hv.continuous] with hf hb hv
    have hc : ContinuousAt (fun z => (z, b z+t • v z)) x :=
      continuousAt_id.prodMk (hb.add (continuousAt_const.smul hv))
    filter_upwards [hc.eventually hf.ev_nat] with z hz
    exact hz.chain (f := fun y => (z, y)) (contDiffAt_const.prodMk contDiffAt_id)
  refine (sym_path hg hh (fun t ht => ?_)).congr ?_
  · refine (Sym.sum Finset.univ fun a _ => ha t ht a).congr ?_
    evt [hr t ht] with h
    filter_upwards [h] with z hz
    exact pathCoeff_affine hz
  · evt [hr 0 (Ev.all (by simp))] with h
    filter_upwards [h] with z hz
    rw [zero_smul, add_zero] at hz
    exact (pathRem_affine (hz.lower (by simp))).symm

/-- Taylor remainder with parameters. It itself obeys symbol-type bounds:
we can differentiate it with respect to the parameters, retaining the
gain `r^(n+1)` from the displacement if we have symbol bounds on the
moving top-order terms all along the segment. -/
theorem sym_taylor
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) →
      UCAt (k + (n+1)) (Function.uncurry f) (x, b x+t • v x))
    (hb : UCAt k b x) (hv : P.Sym k v x c r m)
    (ha : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) →
      ∀ w : List κ, w.length = n+1 →
        P.Sym k (fun z => pds w (f z) (b z+t • v z)) x c s m) :
    P.Sym k (fun z => f z (b z + v z) - (tape n (f z) (b z)).evalAt (b z) (b z + v z))
      x c (r^(n+1)*s) m := by
  refine sym_taylor_terms hf hb hv.uc (fun t ht a => ?_)
  have hp := Sym.prod Finset.univ fun j _ => hv.coord (a j)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  exact hp.smul (ha t ht _ List.length_ofFn)

end Gauge

theorem evalAt_radPoly [Fintype ι] {f : E → F} {x : E} (hf : CAt n f x) (y : E) :
    (tape n f x).evalAt x y = radPoly (n+1) f x (y-x) := by
  unfold radPoly Tape.evalAt Tape.eval
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iter_expansion (hf.lower (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)))]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
