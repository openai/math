module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Reading angular jets at the pole; polynomial API

Frame slot coordinates here are derivative data, **not** divided
by factorials. There are two related reconstructions:

* `Pose.model` is a triangular map with prescribed polynomial
  components (`pds_graph`, `pds_angular` for the pieces).
* `write` is a polynomial Hamiltonian ratio, fiber affine, with
  prescribed `read` (`read_write`). `read_pds` views each reading
  individually as a mixed partial in full phase-ratio space;
  `read_pure`, `read_angular` give the blocks as angular tapes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped EO Est PD

open Filter Topology Cyl

@[expose]
def Key.word {c : Config} : Key c → List (Fin 3 ⊕ Fin 2)
  | .vert => [.inl 0]
  | .pure a => a.list.map (fun i => .inl i.succ)
  | .angular i a => a.list.map (fun j => .inl j.succ) ++ [.inr i]

namespace AM
variable {n : ℕ}

@[simp] theorem length_list (a : AM n) : a.list.length = a.deg := /-impl-/ by
  simp [list, deg]

theorem deg_le (a : AM n) : a.deg ≤ n := /-impl-/
  a.bound

theorem perm_counts (w : TapeIdx (Fin 2) n) : (counts w).list.Perm w.val := /-impl-/ by
  apply List.perm_iff_count.mpr
  intro i
  fin_cases i <;> simp [list, counts, List.count_replicate]

theorem tape_eval (f : AM n → ℝ) :
    tape n (eval f) 0 = fun w => f (counts w) := /-impl-/ by
  apply Tape.tape_eval
  intro w v e
  exact congrArg f (AM.ext (e.count_eq _) (e.count_eq _))

theorem pds_list_eval (f : AM n → ℝ) (a : AM n) :
    pds a.list (eval f) 0 = f a := /-impl-/ by
  let w : TapeIdx (Fin 2) n := ⟨a.list, a.length_list ▸ a.deg_le⟩
  have hc : counts w = a := by ext <;> simp [w, counts, list, List.count_replicate]
  exact (congrFun (tape_eval f) w).trans (congrArg f hc)

theorem smooth_eval (f : AM n → ℝ) (x : X 2) :
    CAt ⊤ (Function.uncurry eval) (f, x) := /-impl-/ by
  have ht : CAt ⊤ (fun p => ((fun w => p.1 (counts w)), p.2)) (f, x) := by est
  exact ht.thenPost (Tape.cAt_eval_joint _)

theorem eval_add (f g : AM n → ℝ) : eval (f+g) = eval f + eval g := /-impl-/ by
  funext x
  simp only [eval, Tape.eval, HTape.eval, Tape.part, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem eval_smul (f : AM n → ℝ) (a : ℝ) : eval (a • f) = a • eval f := /-impl-/ by
  funext x
  simp only [eval, Tape.eval, HTape.eval, Tape.part, Pi.smul_apply, smul_comm a, Finset.smul_sum]

end AM

variable {c : Config}

namespace Pose

theorem pds_graph (z : Pose c) (a : AM (c.N+1)) :
    pds a.list z.graph 0 = z (.pure a) := /-impl-/
  AM.pds_list_eval _ a

theorem smooth_angular (z : Pose c) (x : X 2) :
    CAt ⊤ (Function.uncurry angular) (z, x) := /-impl-/ by
  apply CAt.pi_iff.mpr
  intro i
  have hf : CAt ⊤ (fun p => ((fun a => p.1 (.angular i a)), p.2)) (z, x) := by est
  exact hf.thenPost (AM.smooth_eval _ _)

theorem smooth_graph (z : Pose c) (x : X 2) :
    CAt ⊤ (Function.uncurry graph) (z, x) := /-impl-/ by
  have hf : CAt ⊤ (fun p => ((fun a => p.1 (.pure a)), p.2)) (z, x) := by est
  exact hf.thenPost (AM.smooth_eval _ _)

theorem pds_angular (z : Pose c) (a : AM c.N) (i : Fin 2) :
    pds a.list z.angular 0 i = z (.angular i a) := /-impl-/ by
  rw [← pds_apply]
  · exact AM.pds_list_eval _ a
  · exact (smooth_angular z 0).right.lower le_top

theorem smooth_axes (z : Pose c) : CAt ⊤ axes z := /-impl-/ by
  unfold axes jac
  have : CAt ⊤ (fun y => fderiv ℝ y.angular 0) z :=
    (smooth_angular z 0).fderiv contDiffAt_const (by simp)
  est

theorem smooth_model (z : Pose c) (x : X 3) :
    CAt ⊤ (Function.uncurry model) (z, x) := /-impl-/ by
  change CAt ⊤ (fun p =>
    let y := p.2 - focus
    let f := Function.uncurry angular (p.1, X.tail y)
    here (p.1.slope * y 0 +
      Function.uncurry graph (p.1, f - Function.uncurry angular (p.1, 0))) f) (z, x)
  dsimp only [here, slope]
  est [@smooth_angular, @smooth_graph]

theorem graph_add (z w : Pose c) : (z+w).graph = z.graph + w.graph := /-impl-/
  AM.eval_add (fun i => z (.pure i)) (fun i => w (.pure i))

theorem angular_add (z w : Pose c) : (z+w).angular = z.angular + w.angular := /-impl-/ by
  funext x i
  exact congrFun (AM.eval_add (fun a => z (.angular i a)) (fun a => w (.angular i a))) x

theorem graph_smul (z : Pose c) (a : ℝ) : (a • z).graph = a • z.graph := /-impl-/
  AM.eval_smul (fun i => z (.pure i)) a

theorem angular_smul (z : Pose c) (a : ℝ) : (a • z).angular = a • z.angular := /-impl-/ by
  funext x i
  exact congrFun (AM.eval_smul (fun b => z (.angular i b)) a) x

end Pose

variable {h k : Stage → ℝ}

theorem Key.word_len (i : Key c) : i.word.length ≤ c.N + 1 := /-impl-/ by
  cases i with
  | vert => simp [Key.word]
  | pure a => simpa [Key.word] using a.deg_le
  | angular i a => simpa [Key.word] using a.deg_le

/-- Angular slice through the pole. -/
@[expose] def angleSlice (θ : X 2) : Stage := (here 0 θ, 0)

@[simp] theorem angleSlice_zero : angleSlice 0 = pole := /-impl-/ by
  simp [angleSlice, here, pole]

theorem angleSlice_reg (θ : X 2) : CAt ⊤ angleSlice θ := /-impl-/ by
  unfold angleSlice here; est

theorem pd_angleSlice (θ : X 2) (i : Fin 2) :
    pd i angleSlice θ = axis Stage (.inl i.succ) := /-impl-/ by
  unfold angleSlice here
  pdiff
  simp only [zero_add, axis_inl, Prod.mk.injEq, and_true]
  funext j; cases j using Fin.cases <;> simp [Ne.symm (Fin.succ_ne_zero i)]

theorem angleSlice_pds {θ : X 2} (w : List (Fin 2)) (hh : CAt w.length h (angleSlice θ)) :
    pds w (h ∘ angleSlice) θ = pds (w.map (fun i => .inl i.succ)) h (angleSlice θ) := /-impl-/ by
  exact pds_axes _ (fun x => (angleSlice_reg x).diff (by simp)) pd_angleSlice w hh

variable (c)

theorem read_pds (hh : CAt ((c.N : ℕ∞)+1) h pole) (i : Key c) :
    read c h i = pds i.word h pole := /-impl-/ by
  have pull {n : ℕ} {f : Stage → ℝ} (a : AM n) (hf : CAt n f pole) :
      pds a.list (f ∘ angleSlice) 0 = pds (a.list.map (fun i => .inl i.succ)) f pole := by
    rw [← angleSlice_zero] at hf ⊢
    apply angleSlice_pds
    rw [a.length_list]
    exact hf.lower (by exact_mod_cast a.deg_le)
  cases i with
  | vert => rfl
  | pure a => exact pull a (hh.lower (by enat_omega))
  | angular i a =>
    rw [Key.word, pds_snoc]
    exact pull a (hh.pd _ le_rfl)

theorem read_pure (hh : CAt ((c.N : ℕ∞)+1) h pole) :
    tape (c.N+1) (fun θ => h (here 0 θ, 0)) 0 =
    fun w => read c h (.pure (AM.counts w)) := /-impl-/ by
  funext w
  apply pds_perm (AM.perm_counts w).symm
  have hw := w.property
  exact ((angleSlice_reg 0).lower le_top).thenPost (by
    rw [angleSlice_zero]; exact hh.lower (by enat_omega))

theorem read_angular (hh : CAt ((c.N : ℕ∞)+1) h pole) (i : Fin 2) :
    tape c.N (fun θ => pd (.inr i) h (here 0 θ, 0)) 0 =
    fun w => read c h (.angular i (AM.counts w)) := /-impl-/ by
  funext w
  apply pds_perm (AM.perm_counts w).symm
  have hw := w.property
  exact ((angleSlice_reg 0).lower le_top).thenPost (by
    rw [angleSlice_zero]; exact hh.pd _ (by enat_omega))

theorem read_congr (hh : h =ᶠ[𝓝 pole] k) : read c h = read c k := /-impl-/ by
  have hs : Tendsto angleSlice (𝓝 0) (𝓝 pole) :=
    angleSlice_zero ▸ (angleSlice_reg 0).continuousAt
  funext j
  cases j with
  | vert => exact pd_congr _ hh
  | pure a => exact pds_congr _ (hh.comp_tendsto hs)
  | angular i a => exact pds_congr _ ((pd_congr_ev _ hh).comp_tendsto hs)

theorem read_add (hh : CAt ((c.N : ℕ∞)+1) h pole) (hk : CAt ((c.N : ℕ∞)+1) k pole) :
    read c (h + k) = read c h + read c k := /-impl-/ by
  funext i
  have hs : CAt ((c.N : ℕ∞)+1) (h + k) pole := hh.add hk
  have hl : (i.word.length : ℕ∞) ≤ c.N + 1 := by have := i.word_len; enat_omega
  rw [Pi.add_apply, read_pds c hs, read_pds c hh, read_pds c hk]
  exact pds_add _ (hh.lower hl) (hk.lower hl)

theorem read_sub (hh : CAt ((c.N : ℕ∞)+1) h pole) (hk : CAt ((c.N : ℕ∞)+1) k pole) :
    read c (h - k) = read c h - read c k := /-impl-/ by
  have hs : CAt ((c.N : ℕ∞)+1) (h - k) pole := hh.sub hk
  rw [eq_sub_iff_add_eq, ← read_add c hs hk, sub_add_cancel]

theorem read_smul (hh : CAt ((c.N : ℕ∞)+1) h pole) (a : ℝ) :
    read c (a • h) = a • read c h := /-impl-/ by
  funext i
  have hs : CAt ((c.N : ℕ∞)+1) (a • h) pole := contDiffAt_const.smul hh
  have hl : (i.word.length : ℕ∞) ≤ c.N + 1 := by have := i.word_len; enat_omega
  rw [Pi.smul_apply, read_pds c hs, read_pds c hh]
  exact pds_clm (a • ContinuousLinearMap.id ℝ ℝ) _ (hh.lower hl)

-- begin internal

private theorem read_ev {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {f : E → Stage → ℝ}
    (hf : CAt ((c.N : ℕ∞)+1) (Function.uncurry f) (p, pole)) (i : Key c) :
    (fun q => read c (f q) i) =ᶠ[𝓝 p] fun q => pds i.word (f q) pole := by
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (hf.ev (by simp))] with q hq
  apply read_pds
  exact hq.right

-- end internal

theorem read_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {n : ℕ∞}
    {f : E → Stage → ℝ}
    (hf : CAt (n + c.N + 1) (Function.uncurry f) (p, pole)) :
    CAt n (fun q => read c (f q)) p := /-impl-/ by
  apply CAt.pi_iff.mpr
  intro i
  have hi := i.word_len
  have h := hf.pds_joint i.word (l := n) (by enat_omega)
  exact h.left.congr (read_ev c (hf.lower (by enat_omega)) i)

theorem hasDerivAt_read {t : ℝ} {f : ℝ → Stage → ℝ}
    (hf : CAt ((c.N : ℕ∞) + 2) (Function.uncurry f) (t, pole)) :
    HasDerivAt (fun s => read c (f s))
      (read c (fun u => deriv (fun s => f s u) t)) t := /-impl-/ by
  have hg : CAt ((c.N : ℕ∞)+1) (fun u => deriv (fun s => f s u) t) pole :=
    (hf.pd_fst () (by enat_omega)).right
  have hd := read_reg c (n := 1) (hf.lower (by enat_omega))
  apply hasDerivAt_pi.mpr
  intro i
  rw [read_pds c hg]
  have he : _ := pds_mixed (n := c.N+2) (hf.lower (by enat_omega)) [()] i.word
    (by simpa [Nat.add_comm 1] using Nat.add_le_add_right i.word_len 1)
  have hv := read_ev c (hf.lower (by enat_omega)) i
  have eq := he.trans (hv.deriv_eq).symm
  exact (CAt.pi_iff.mp hd i).diff1.hasDerivAt.congr_deriv eq.symm

section
open Extensions
variable {Y : X 3 → X 3}

theorem fiber_reg {u : Stage} {n : ℕ∞} (h : CAt n Y u.1) :
    CAt n (fiber Y) u := /-impl-/ by
  unfold fiber
  est

theorem fiber_zero (x : X 3) : fiber Y (x, 0) = Y x 0 := /-impl-/ by
  simp [fiber, dotProduct, Fin.sum_univ_succ]

theorem fiber_pd (u : Stage) (h : CAt 1 Y u.1) (i : Fin 2) :
    pd (.inr i) (fiber Y) u = Y u.1 i.succ := /-impl-/ by
  obtain ⟨x, p⟩ := u
  have e := (pds_right [i] (fiber_reg (u := (x, p)) h)).symm
  simp only [List.map_cons, List.map_nil, pds_cons, pds_nil] at e
  rw [e]
  unfold fiber; dsimp only; pdiff
  simp [dotProduct, Fin.sum_univ_succ]

theorem hasDerivAt_stage_vert {t : ℝ} {θ p : X 2}
    (hf : CAt 1 h (here t θ, p)) :
    HasDerivAt (fun v => h (here v θ, p)) (pd (.inl 0) h (here t θ, p)) t := /-impl-/
  hf.diff1.along_path
    (((X.hasDerivAt_time t θ).const_add focus).prodMk (hasDerivAt_const t p)) rfl

theorem fiber_vert (h : CAt 1 Y focus) :
    read c (fiber Y) .vert = deriv (fun t => Y (here t 0) 0) 0 := /-impl-/ by
  have e : (here 0 0, (0 : X 2)) = pole := angleSlice_zero
  have hf : CAt 1 (fiber Y) (here 0 0, (0 : X 2)) := e.symm ▸ fiber_reg h
  simpa only [fiber_zero, e] using! (hasDerivAt_stage_vert hf).deriv.symm

theorem fiber_pure (a : AM (c.N+1)) :
    read c (fiber Y) (.pure a) = pds a.list (fun θ => Y (here 0 θ) 0) 0 := /-impl-/ by
  simp only [read, fiber_zero]

theorem fiber_angular (h : CAt 1 Y focus) (i : Fin 2) (a : AM c.N) :
    read c (fiber Y) (.angular i a) = pds a.list (fun θ => Y (here 0 θ) i.succ) 0 := /-impl-/ by
  have ht : Tendsto (here 0) (𝓝 0) (𝓝 focus) := by
    simpa [ContinuousAt] using! (angleSlice_reg 0).fst.continuousAt
  apply pds_congr
  filter_upwards [ht.eventually (h.ev (by simp))] with θ hθ using fiber_pd _ hθ i

end

theorem target_vert (v : Rates) : (target c v).1 .vert = v.κ := /-impl-/ by
  unfold target; dsimp only
  rw [fiber_vert c (by unfold dilator; est)]
  simp [dilator, here]

theorem target_pure (v : Rates) (a : AM (c.N+1)) : (target c v).1 (.pure a) = 0 := /-impl-/ by
  unfold target; dsimp only
  rw [fiber_pure]
  simp [dilator, here]

theorem target_angular (v : Rates) (i : Fin 2) (a : AM c.N) :
    (target c v).1 (.angular i a) = if a.list = [i] then v.b i else 0 := /-impl-/ by
  unfold target; dsimp only
  rw [fiber_angular c (by unfold dilator; est)]
  simp only [dilator, here, add_sub_cancel_left, Pi.mul_apply, X.cons_succ]
  generalize a.list = l
  cases l using List.reverseRecOn with
  | nil => simp
  | append_singleton l j _ =>
    rw [pds_snoc]
    have e : pd j (fun θ : X 2 => v.b i * θ i) = fun _ => v.b i * axis (X 2) j i := by
      funext θ; pdiff; simp
    rw [e]
    cases l with
    | nil => by_cases h : j = i <;> simp [h, Ne.symm]
    | cons => rw [pds_const_of_ne_nil _ (by simp)]; simp

/-- The linear map of rate targets. -/
def targetL : Rates →L[ℝ] Frame c := /-impl-/ by
  refine LinearMap.toContinuousLinearMap {
    toFun := target c
    map_add' := ?_
    map_smul' := ?_
  }
  all_goals
    intro _ _
    refine Prod.ext ?_ rfl
    funext i
    cases i <;> simp [target_vert, target_pure, target_angular, Rates.κ, Rates.b, ite_add_ite]

theorem targetL_apply (v : Rates) : targetL c v = target c v := /-impl-/ by rfl

variable {c}

-- begin internal

private def W (z : Pose c) (x : X 3) :=
  let y := x - focus
  X.cons (z.slope * y 0 +
    Function.uncurry Pose.graph (z, X.tail y)) (Function.uncurry Pose.angular (z, X.tail y))

private theorem smooth_W (z : Pose c) (x : X 3) :
    CAt ⊤ (Function.uncurry W) (z, x) := by
  unfold Function.uncurry; unfold W
  dsimp only [Pose.slope]
  est [@Pose.smooth_graph, @Pose.smooth_angular]

-- end internal

@[simp] theorem read_write (z : Pose c) : read c (write z) = z := /-impl-/ by
  have hr : CAt ⊤ (W z) focus := (smooth_W z focus).right
  change read c (fiber (W z)) = _
  funext k
  cases k with
  | vert =>
    rw [fiber_vert c (hr.lower le_top)]
    simp [W, here, Pose.slope]
  | pure a =>
    rw [fiber_pure]
    simpa [W, here] using! z.pds_graph a
  | angular i a =>
    rw [fiber_angular c (hr.lower le_top)]
    have ha : CAt a.list.length z.angular 0 :=
      (Pose.smooth_angular z 0).right.lower le_top
    simpa [W, here] using! (pds_apply _ ha i).trans (z.pds_angular a i)

theorem smooth_write (z : Pose c) (u : Stage) :
    CAt ⊤ (Function.uncurry write) (z, u) := /-impl-/ by
  have : CAt ⊤ (fun p => X.cons 1 p.2.2 ⬝ᵥ Function.uncurry W (p.1, p.2.1)) (z, u) := by
    est [@smooth_W]
  exact this

theorem write_reg (z : Pose c) (u : Stage) : CAt ⊤ (write z) u := /-impl-/
  (smooth_write z u).right

theorem write_add (z w : Pose c) : write (z + w) = write z + write w := /-impl-/ by
  funext u
  simp only [write, fiber, Pose.graph_add, Pose.angular_add, Pose.slope, Pi.add_apply,
    ← dotProduct_add, ← X.cons_add, add_mul]
  rw [add_add_add_comm]

theorem write_smul (z : Pose c) (a : ℝ) : write (a • z) = a • write z := /-impl-/ by
  funext u
  simp only [write, fiber, Pose.graph_smul, Pose.angular_smul, Pose.slope, Pi.smul_apply,
    smul_mul_assoc, ← smul_add]
  rw [← dotProduct_smul, ← X.cons_smul]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
