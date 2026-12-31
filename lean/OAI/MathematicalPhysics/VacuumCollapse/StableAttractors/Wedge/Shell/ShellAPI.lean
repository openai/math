module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice

-- internal

/-!
# Comoving tests: basic lemmas

Most of this file concerns the algebra of the input classes: how to
arrange the hypotheses on parameters, reserves etc. There is also the
(coord-only) estimate on the chord joining the axis to our point
and `Regular.advance`, controlling the difference across the chord. See
`Shell` for motivation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open scoped Dominance EO Est

open Cyl Filter Topology Gauge

/-! ## Helpers for parameters

See also the general APIs `OnFiber`. -/

section Param
variable {P Q R F ι κ η : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [Axes Q κ]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Axes R η]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Gauge} {k : ℕ∞} {p : ℋ P} {q : ℋ Q}
  {pc : ℋ (ι → ℝ)} {qc : ℋ (κ → ℝ)} {rc : ℋ (η → ℝ)} {s : ℋ ℝ}

theorem fits_fst {m : Mask (ι ⊕ κ)} :
    G.Fits k Prod.fst (p, q) (Sum.elim pc qc) pc m := /-impl-/ Fits.fst_proj

theorem fits_snd {m : Mask (ι ⊕ κ)} :
    G.Fits k Prod.snd (p, q) (Sum.elim pc qc) qc m := /-impl-/ Fits.snd_proj

/-- Lift through dummy parameters. -/
theorem sym_lift [Fintype ι] [Fintype κ] {m : Mask (ι ⊕ κ)} {f : ℋ (Q → F)}
    (hf : G.Sym k f q qc s) :
    G.Sym k (fun z => f z.2) (p, q) (Sum.elim pc qc) s m := /-impl-/
  hf.comp (f := Prod.snd) (x := (p, q)) fits_snd

/-- Pullback with parameters passed identically. -/
theorem sym_param [Fintype ι] [Fintype κ] [Fintype η]
    {m : Mask ι} {f : ℋ (P × R → F)} (g : ℋ (Q → R))
    (hf : G.Sym k f (p, g q) (Sum.elim pc rc) s m.left)
    (hg : G.Fits k g q qc rc) :
    G.Sym k (fun z => f (z.1, g z.2)) (p, q) (Sum.elim pc qc) s m.left := /-impl-/
  hf.fiber (g := fun z => g z.2) (hg.comp (f := Prod.snd) (x := (p, q)) fits_snd)

theorem sym_freeze [Fintype ι] [Fintype κ] {f : ℋ (P × Q → F)}
    {m : Mask ι} (hf : G.Sym k f (p, q) (Sum.elim pc qc) s m.left) :
    G.Sym k (fun y => f (p, y)) q qc s := /-impl-/ hf.onFiber

end Param

/-! ## The chord -/

variable {n : ℕ} (T : Shell n)

theorem on_root : T.On T.root := /-impl-/ Ev.all (left_mem_segment ..)
theorem on_y : T.On T.y := /-impl-/ Ev.all (right_mem_segment ..)
theorem d_pos : Ev (0 < T.d) := /-impl-/ Ev.all (depth_pos ..)
theorem gain_pos : Ev (0 < T.gain) := /-impl-/
  T.d_pos.mono fun h => Real.rpow_pos_of_pos h _

variable {T}

theorem On.time {r : ℋ (X 4)} (hr : T.On r) : Ev (r 0 = T.x 0) := /-impl-/ by
  evt [hr]
  rcases hr with ⟨a, b, _, _, eq, h⟩
  rw [← h]
  simp [root, y, map, ← add_mul, eq]

theorem On.dist {r : ℋ (X 4)} (hr : T.On r) :
    Ev (dist r T.root ≤ dist T.y T.root) := /-impl-/ by
  evt [hr]
  rw [dist_comm T.y]
  exact segment_subset_closedBall_left _ _ hr

/-- Event on the chord from the axis to the image event. -/
@[expose] def chord (T : Shell n) (a : ℋ ℝ) : ℋ (X 4 → X 4) :=
  fun x => X.cons (x 0) focus + a • (T.map x - X.cons (x 0) focus)

theorem chord_reg (T : Shell n) (a : ℋ ℝ) :
    UCAt ⊤ (T.chord a) T.x := /-impl-/ by
  apply UCAt.of_ev
  evt []
  unfold chord map
  est [com_reg focus T.b T.τc T.x]

theorem chord_on {a : ℋ ℝ} (ha : Ev (a ∈ Set.Icc 0 1)) :
    T.On (T.chord a T.x) := /-impl-/ by
  evt [ha]
  rw [segment_eq_image_lineMap]
  refine ⟨a, ha, ?_⟩
  rw [AffineMap.lineMap_apply_module', chord, root, y, add_comm]

namespace Ok
variable (hT : T.Ok)
include hT

theorem weights_order : αs T.b 0 < αs T.b 1 := /-impl-/
  hT.rates.αs_order

theorem base_wt (i : Fin 3) : αs T.b 0 ≤ wt T.b i := /-impl-/ hT.rates.base_wt i

theorem base_pos : 0 < αs T.b 0 := /-impl-/ (hT.rates.weights 0).1

theorem unit_cap (i : Fin 4) : T.G.Dom (1 : ℋ ℝ) (T.cap i) := /-impl-/
  hT.reg.trans (hT.bound i)

theorem wt_dom (i : Fin 3) : T.G.Dom (T.d ^ wt T.b i) (T.d ^ αs T.b 0) := /-impl-/ by
  dominance only [hT.base_pos, hT.base_wt i, hT.depth, T.d_pos]

theorem base_dom : T.G.Dom (T.d ^ αs T.b 0) 1 := /-impl-/ by
  dominance only [hT.base_pos, hT.depth, T.d_pos]

theorem map_coord (i : Fin 3) :
    T.G.Sym ⊤ (fun x => T.map x i.succ - focus i) T.x 1 (T.d ^ wt T.b i) := /-impl-/ by
  have hp : T.G.Dom (T.x i.succ) 1 :=
    hT.position.clm (Axes.coord i)
  apply (sym_com T.b T.τc focus i hp).cost
  intro j
  exact Dom.const _

theorem map_gap :
    T.G.Sym ⊤ (fun x => T.map x - X.cons (x 0) focus) T.x 1 (T.d ^ αs T.b 0) := /-impl-/ by
  apply Sym.pi
  refine Fin.cases ?_ ?_
  · simpa only [Pi.sub_apply, map, time_com, X.cons_zero, sub_self] using Sym.zero
  · intro i
    simp only [Pi.sub_apply, X.cons_succ]
    exact (hT.map_coord i).mono (hT.wt_dom i)

/-- Evaluating along the chord fits the Regular cost at our comoving costs,
since the latter dominate the former and the map is controlled at unit cost
in all positive orders. -/
theorem chord_fits {a : ℋ ℝ} (ha : T.G.Dom a 1) :
    T.G.Fits T.k (T.chord a) T.x T.cap (fun _ => T.R) := /-impl-/ by
  have axis : T.G.Drift ⊤ (fun x : X 4 => X.cons (x 0) focus) T.x 1 1 :=
    .xcons (Drift.coord_self 0 (by simpa using Dom.refl)) (.const _)
  have h : T.G.Drift ⊤ (T.chord a) T.x 1 1 :=
    axis.add (((Sym.const ha).smul hT.map_gap).mono (by simpa using hT.base_dom)).drift
  have h' : T.G.Drift ⊤ (T.chord a) T.x T.cap T.R⁻¹ :=
    h.reprice hT.unit_cap (fun i => by
      simp only [Pi.one_apply]
      dominance only [hT.reg, hT.bound i])
  exact (h'.lower le_top).fits (fun _ => by dominance only [hT.reg])

theorem map_fits :
    T.G.Fits T.k T.map T.x T.cap (fun _ => T.R) := /-impl-/ by
  have h := hT.chord_fits Dom.refl
  unfold chord at h
  simpa only [one_smul, add_sub_cancel] using h

end Ok

theorem Ok.root_dist (hT : T.Ok) :
    T.G.Dom (dist T.y T.root) (T.d ^ αs T.b 0) := /-impl-/ by
  simpa only [dist_eq_norm, y, root] using hT.map_gap.val.norm

theorem Ok.cold {r : ℋ (X 4)} (hT : T.Ok) (hr : T.On r) (hd : ¬ T.Warm) :
    ¬ T.G.Dom (1 : ℋ ℝ) (dist r T.root) := /-impl-/ by
  have dr := hr.dist
  change ¬ T.G.Dom _ _ at hd
  dominance only [hd, hT.base_pos, T.d_pos, hT.root_dist, dr,
    Ev.all (dist_nonneg (x := r) (y := T.root))]

/-! ## Fine and regular -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f f' : ℋ (X n → X 4 → E)} {l r : ℕ} {s u : ℋ ℝ}

theorem ev_slice {k : ℕ∞} {p : ℋ (X n × X 4)}
    (h : UCAt k (Function.uncurry f) p) (j : ℕ) (hj : j ≤ k) :
    Ev (∀ᶠ z in 𝓝 p, CAt j (f z.1) z.2) := /-impl-/ by
  evt [h j hj] with reg
  filter_upwards [reg.ev_nat] with z hz
  exact hz.chain (f := fun y => (z.1, y)) (by est)

theorem map_lim (T : Shell n) :
    Ev (Tendsto (fun z : X n × X 4 => (z.1, T.map z.2))
      (𝓝 (T.p, T.x)) (𝓝 (T.p, T.y))) := /-impl-/ by
  evt []
  have h := continuousAt_fst.prodMk
    ((com_reg focus T.b T.τc _).continuousAt.comp (x := (T.p, T.x)) continuousAt_snd)
  exact h

namespace Regular

theorem lower (hf : T.Regular l f s) (hle : r ≤ l) : T.Regular r f s := /-impl-/
  ⟨fun z hz => (hf.uc z hz).lower (by enat_omega), fun z hz w hw => hf.bound z hz w (hw.trans hle)⟩

theorem mono (hf : T.Regular l f s) (hs : T.G.Dom s u) : T.Regular l f u := /-impl-/
  ⟨hf.uc, fun z hz w hw => (hf.bound z hz w hw).mono hs⟩

theorem zero : T.Regular l (fun _ _ => (0 : E)) s := /-impl-/ by
  refine ⟨fun _ _ => UCAt.const 0, fun _ _ w _ => ?_⟩
  simp only [pds_zero]
  exact Sym.zero

theorem sub (hf : T.Regular l f s) (hf' : T.Regular l f' s) : T.Regular l (f-f') s := /-impl-/ by
  refine ⟨?_, fun z hz w hw => ?_⟩
  · simp only [sub_eq_add_neg]
    exact fun z hz => (hf.uc z hz).add (hf'.uc z hz).neg
  apply ((hf.bound z hz w hw).sub (hf'.bound z hz w hw)).congr
  have len : (w.map Fin.succ).length ≤ T.k + l := by rw [List.length_map]; enat_omega
  evt [ev_slice (hf.uc z hz) _ len, ev_slice (hf'.uc z hz) _ len] with h k
  filter_upwards [h, k] with y hy ky
  exact pds_sub _ hy ky

theorem add (hf : T.Regular l f s) (hf' : T.Regular l f' s) : T.Regular l (f+f') s := /-impl-/ by
  simp only [← sub_neg_eq_add, ← zero_sub]
  exact hf.sub (zero.sub hf')

end Regular

namespace Fine

theorem lower (hf : T.Fine l f s) (hle : r ≤ l) : T.Fine r f s := /-impl-/
  ⟨hf.uc.lower (by enat_omega), fun w hw => hf.bound w (hw.trans hle)⟩

theorem mono (hf : T.Fine l f s) (hs : T.G.Dom s u) : T.Fine l f u := /-impl-/
  ⟨hf.uc, fun w hw => (hf.bound w hw).mono hs⟩

theorem zero : T.Fine l (fun _ _ => (0 : E)) s := /-impl-/ by
  refine ⟨UCAt.const 0, fun w _ => ?_⟩
  simp only [pds_zero]
  exact Sym.zero

theorem sub (hf : T.Fine l f s) (hf' : T.Fine l f' s) : T.Fine l (f-f') s := /-impl-/ by
  refine ⟨?_, fun w hw => ?_⟩
  · simp only [sub_eq_add_neg]
    exact hf.uc.add hf'.uc.neg
  apply ((hf.bound w hw).sub (hf'.bound w hw)).congr
  have len : (w.map Fin.succ).length ≤ T.k + l := by rw [List.length_map]; enat_omega
  evt [ev_slice hf.uc _ len, ev_slice hf'.uc _ len, T.map_lim] with h k lim
  filter_upwards [lim.eventually h, lim.eventually k] with y hy ky
  exact pds_sub _ hy ky

theorem add (hf : T.Fine l f s) (hf' : T.Fine l f' s) : T.Fine l (f+f') s := /-impl-/ by
  simp only [← sub_neg_eq_add, ← zero_sub]
  exact hf.sub (zero.sub hf')

end Fine

theorem Fine.sym (hf : T.Fine l f s) :
    T.FieldSym (fun p => f p ∘ T.map) s := /-impl-/ hf.bound [] (by simp)

-- begin internal

private theorem uc_aligned {k : ℕ∞}
    (h : UCAt k (fun z : X n × X 4 => f z.1 (T.map z.2)) (T.p, T.x)) :
    UCAt k (Function.uncurry f) (T.p, T.y) := by
  intro j hj
  evt [h j hj] with reg
  have eq : uncom focus T.b T.τc T.y = T.x := uncom_com ..
  rw [← eq] at reg
  simpa [map] using! reg.chain (x := (T.p, T.y))
    (f := fun z => (z.1, uncom focus T.b T.τc z.2))
    (by est [uncom_reg focus T.b T.τc T.y])

-- end internal

theorem fine_zero
    (hf : T.FieldSym (fun p => f p ∘ T.map) s) :
    T.Fine 0 f s := /-impl-/ by
  refine ⟨uc_aligned (hf.uc.lower (by simp)), fun w hw => ?_⟩
  cases w
  · exact hf
  · simp at hw

/-- Right slices inherit estimates after paying for any right derivatives.
These leave the parameter mask untouched. -/
theorem sym_right {k k' : ℕ∞} {c : ℋ (Fin n ⊕ Fin 4 → ℝ)} {z : ℋ (X n × X 4)}
    (hf : T.G.Sym k (Function.uncurry f) z c s T.M.left)
    (w : List (Fin 4)) (hle : k' + w.length ≤ k) :
    T.G.Sym k' (fun z : X n × X 4 => pds w (f z.1) z.2) z c
      (s * ((w.map Sum.inr).map c).prod) T.M.left := /-impl-/ by
  refine (hf.pds_mask (w.map Sum.inr) (by simpa using hle) ?_).congr ?_
  · intro u hu
    simpa [Mask.left, Mask.mem_via, List.filterMap_map] using hu
  · evt [hf.uc w.length (by enat_omega)] with reg
    filter_upwards [reg.ev_nat] with y hy
    exact pds_right w hy

theorem Ok.sym_depth (hT : T.Ok) (a : ℝ) :
    T.FieldSym (fun _ x => Wedge.depth T.b T.τc (x 0) ^ a) (T.d ^ a) := /-impl-/ by
  refine sym_lift (f := fun x : X 4 => Wedge.depth T.b T.τc (x 0) ^ a) (pc := T.pc) (qc := T.cap) ?_
  refine ((sym_depth_first _ _ _ _ _).lower le_top).cost fun i => ?_
  exact (Dom.const _).trans (hT.unit_cap i)

-- begin internal

private theorem pd_pull (q : X 4 → E) (b : Rates) (c : ℝ) (x : X 4) (i : Fin 3)
    (reg : CAt 1 q (com focus b c x)) :
    pd i.succ q (com focus b c x) =
      depth b c (x 0) ^ (-wt b i) • pd i.succ (fun y => q (com focus b c y)) x := by
  have pos := depth_pos b c (x 0)
  have scale (s : ℝ) : Pi.single i.succ s = s • axis (X 4) i.succ := by
    ext; simp [Pi.single_apply]
  rw [pd_chain i.succ reg.diff1 ((com_reg _ _ _ _).diff le_top),
    pd_com_succ, scale, map_smul, smul_smul, ← Real.rpow_add pos, neg_add_cancel,
    Real.rpow_zero, one_smul]
  rfl

-- end internal

/-- Derive a free aligned spatial derivative from a comoving test
with extra room (one more order; extra smallness as specified
to cover the comoving cost and spatial dilation loss). -/
theorem fine_one (hT : T.Ok)
    (hf : T.G.Sym (T.k+1) (fun z : X n × X 4 => f z.1 (T.map z.2))
      (T.p, T.x) T.costs s T.M.left)
    (hu : ∀ i : Fin 3, T.G.Dom (s * T.cap i.succ) (u * T.d ^ wt T.b i)) :
    T.Fine 1 f u := /-impl-/ by
  have uc := uc_aligned (f := f) hf.uc
  refine ⟨by simpa using uc, ?_⟩
  rintro (_|⟨i, _|⟨j, w⟩⟩) hw
  · refine (hf.lower (by enat_omega)).mono ?_
    dominance only [hu 0, hT.unit_cap (Fin.succ (0 : Fin 3)), (hT.wt_dom 0).trans hT.base_dom]
  · have h := hf.pd_fiber i.succ le_rfl
    refine (((hT.sym_depth (-wt T.b i)).smul h).mono ?_).congr ?_
    · dominance only [hu i, T.d_pos]
    · evt [ev_slice uc 1 (by enat_omega), T.map_lim] with h lim
      filter_upwards [lim.eventually h] with z hz
      exact pd_pull _ _ _ _ _ hz
  · simp at hw

theorem Regular.sym (hf : T.Regular l f s) {y : ℋ (X 4)} (hy : T.On y) :
    T.G.Sym T.k (Function.uncurry f) (T.p, y)
      (Sum.elim T.pc (fun _ => T.R)) s T.M.left := /-impl-/
  hf.bound y hy [] (by simp)

-- begin internal

private theorem boost (r : ℋ ℝ)
    (hr : T.G.Dom (1 : ℋ ℝ) r) (hr' : T.G.Dom r T.R)
    {y : ℋ (X 4)}
    (hf : T.G.Sym (T.k+l) (Function.uncurry f) (T.p, y)
      (Sum.elim T.pc (fun _ => r)) s T.M.left)
    (hu : T.G.Dom (s * r ^ l) u) (w : List (Fin 3)) (hw : w.length ≤ l) :
    T.G.Sym T.k (fun z => pds (w.map Fin.succ) (f z.1) z.2) (T.p, y)
      (Sum.elim T.pc (fun _ => T.R)) u T.M.left := by
  have sl := sym_right hf (w.map Fin.succ) (k' := T.k)
    (by rw [List.length_map]; enat_omega)
  refine (sl.mono ?_).cost ?_
  · simp only [List.map_map, Function.comp_def, Sum.elim_inr, List.map_const', List.prod_replicate]
    dominance only [hu, hr, hw]
  · rintro (i|i)
    · exact Dom.refl
    · exact hr'

-- end internal

/-! Obtain free shifts by testing the aligned symbol to higher
order, trading cost overall (shift costs r a priori). -/

-- hT kept for API stability.

set_option linter.unusedVariables false in
theorem regular_of_sym (hT : T.Ok) (r : ℋ ℝ)
    (hr : T.G.Dom (1 : ℋ ℝ) r) (hr' : T.G.Dom r T.R)
    (hf : ∀ y : ℋ (X 4), T.On y →
      T.G.Sym (T.k+l) (Function.uncurry f) (T.p, y)
        (Sum.elim T.pc (fun _ => r)) s T.M.left)
    (hu : T.G.Dom (s * r ^ l) u) :
    T.Regular l f u := /-impl-/
  ⟨fun y hy => (hf y hy).uc, fun y hy => boost r hr hr' (hf y hy) hu⟩

theorem fine_of_sym (hT : T.Ok) (r : ℋ ℝ)
    (hr : T.G.Dom (1 : ℋ ℝ) r) (hr' : T.G.Dom r T.R)
    (hf : T.G.Sym (T.k+l) (Function.uncurry f) (T.p, T.y)
      (Sum.elim T.pc (fun _ => r)) s T.M.left)
    (hu : T.G.Dom (s * r ^ l) u) :
    T.Fine l f u := /-impl-/
  ⟨hf.uc, fun w hw => sym_param T.map (boost r hr hr' hf hu w hw) hT.map_fits⟩

theorem Regular.fine (h : T.Regular l f s) (hT : T.Ok) : T.Fine l f s := /-impl-/
  ⟨h.uc _ T.on_y, fun w hw => sym_param T.map (h.bound _ T.on_y w hw) hT.map_fits⟩

theorem Regular.time (h : T.Regular l f s) :
    T.TimeSym (fun p t => f p (X.cons t focus)) s := /-impl-/ by
  apply sym_param (fun t => X.cons t focus) (h.sym T.on_root)
  exact .xcons .id (.const _)

/-- One segment step; in particular sufficient to test the lower
coefficient error in WaveInput if the lower coefficients themselves
admit a regular model plus a small comoving error and the model
is used on axis (also for differences/rescaling, as applicable). -/
theorem Regular.advance (h : T.Regular 1 f s) (hT : T.Ok) :
    T.FieldSym (fun p x => f p (T.map x) - f p (X.cons (x 0) focus))
      (s * T.d ^ αs T.b 0) := /-impl-/ by
  have center : UCAt T.k (fun z : X n × X 4 => X.cons (z.2 0) focus) (T.p, T.x) :=
    UCAt.of_ev (Ev.all (by est))
  have gap : T.FieldSym (fun _ x => T.map x - X.cons (x 0) focus) (T.d ^ αs T.b 0) :=
    sym_lift (pc := T.pc) ((hT.map_gap.lower le_top).cost hT.unit_cap)
  refine sym_difference (f := fun z => f z.1) (a := fun z : X n × X 4 => T.map z.2)
    ?_ center gap.uc ?_
  · intro a ha
    have hc := h.uc _ (T.chord_on ha)
    exact (hc.lower (by simp)).comp
      (f := fun z : (X n × X 4) × X 4 => (z.1.1, z.2))
      (x := ((T.p, T.x), T.chord a T.x)) (UCAt.of_ev (Ev.all (by est)))
  intro a ha
  refine Fin.cases ?_ ?_
  · simp only [Axes.coord_pi, Pi.sub_apply, map, time_com, X.cons_zero, sub_self, zero_smul]
    exact Sym.zero
  · intro i
    have ca : T.G.Dom a 1 := Dom.of_le (by evt [ha]; simpa [abs_of_nonneg ha.1] using ha.2)
    have sl := sym_param (T.chord a) (h.bound _ (T.chord_on ha) [i] le_rfl) (hT.chord_fits ca)
    exact ((gap.coord i.succ).smul sl).mono (by dominance only)

theorem TimeSym.field {g : ℋ (X n → ℝ → E)} (h : T.TimeSym g s) (hT : T.Ok) :
    T.FieldSym (fun p x => g p (x 0)) s := /-impl-/ by
  refine sym_param (fun x : X 4 => x 0) (f := Function.uncurry g) h ?_
  refine (Drift.coord_self (0 : Fin 4) (s := T.R⁻¹) ?_).fits
    (fun _ => by dominance only [hT.reg])
  dominance only [hT.reg, hT.bound 0]

/-! ## Metrics -/

variable {g g₀ h h₀ : ℋ (X n → GField)}

theorem aligns_of_eventually
    (ha : Ev (∀ᶠ z : X n × ℝ in 𝓝 (T.p, T.x 0),
      skew T.c T.b (fun a => g z.1 (X.cons z.2 a)) = 0)) :
    T.Aligns g := /-impl-/ by
  intro w _ _
  evt [ha]
  exact (pds_congr w ha).trans (pds_zero _)

theorem Main.input (hg : T.Main g) (l : ℕ) :
    T.Input l g g := /-impl-/ by
  refine ⟨hg, ?_, hg.tame _ T.on_y⟩
  simp only [sub_self]
  exact Fine.zero

theorem Input.pass (hg : T.Input l g g₀) (hT : T.Ok)
    (hl : l ≤ T.c.N + 2 := by omega) :
    T.Pass l g := /-impl-/ by
  have small : T.G.Dom (T.d^2) 1 := by dominance only [hT.depth]
  refine ⟨hg.precision.tame, ?_, fun _ => ⟨_, hg⟩⟩
  simpa using (hg.precision.fine.mono small).add ((hg.main.regular.lower hl).fine hT)

theorem Pair.compare (hg : T.Pair l g g₀ h h₀ s) (hT : T.Ok)
    (hl : l ≤ T.c.N + 2 := by omega) :
    T.Compare l g h s := /-impl-/ by
  refine ⟨hg.left.pass hT hl, hg.right.pass hT hl, ?_, fun _ => ⟨_, _, hg⟩⟩
  have small : T.G.Dom (s*T.d^2) s := by dominance only [hT.depth]
  have eq (a b c d : X n → GField) : a-b-(c-d)+(b-d) = a-c := by
    rw [sub_sub_sub_comm a b c d, sub_add_cancel]
  simpa only [eq] using
    (hg.fine.mono small).add ((hg.regular.lower hl).fine hT)

theorem Precision.lower (hg : T.Precision l g g₀) (hle : r ≤ l) :
    T.Precision r g g₀ := /-impl-/ ⟨hg.fine.lower hle, hg.tame⟩

theorem Input.lower (hg : T.Input l g g₀) (hle : r ≤ l) :
    T.Input r g g₀ := /-impl-/ ⟨hg.main, hg.precision.lower hle⟩

theorem Pass.lower (hg : T.Pass l g) (hle : r ≤ l) :
    T.Pass r g := /-impl-/ by
  refine ⟨hg.tame, hg.fine.lower hle, ?_⟩
  intro h
  obtain ⟨_, h'⟩ := hg.cold h
  exact ⟨_, h'.lower hle⟩

theorem Pair.lower (hg : T.Pair l g g₀ h h₀ s) (hle : r ≤ l) :
    T.Pair r g g₀ h h₀ s := /-impl-/
  ⟨hg.left.lower hle, hg.right.lower hle, hg.regular, hg.fine.lower hle⟩

theorem Compare.lower (hg : T.Compare l g h s) (hle : r ≤ l) :
    T.Compare r g h s := /-impl-/ by
  refine ⟨hg.left.lower hle, hg.right.lower hle, hg.fine.lower hle, ?_⟩
  intro hw
  obtain ⟨_, _, h'⟩ := hg.cold hw
  exact ⟨_, _, h'.lower hle⟩

section Frozen
/-! ## No parameters, regular part only -/

variable {b : ℋ GField}

theorem plainMain (hT : T.Ok)
    (hs : ∀ y : ℋ (X 4), T.On y →
      T.G.Sym (T.k + T.c.N + 2) b y 1 1 ∧
      Ev (∀ᶠ z in 𝓝 y, Temporal (b z)) ∧
      ordinary.Dom (temporalSize (b y)) 1)
    (ha : Ev (∀ᶠ t in 𝓝 (T.x 0), skew T.c T.b (fun a => b (X.cons t a)) = 0)) :
    T.Main (fun _ => b) := /-impl-/ by
  constructor
  · refine regular_of_sym (s := 1) hT 1 Dom.refl hT.reg ?_ (by rw [one_pow, mul_one]; exact Dom.refl)
    intro y hy
    have h := (hs y hy).1
    simp only [Nat.cast_add, Nat.cast_ofNat, ← add_assoc]
    exact sym_lift h
  · intro y hy
    obtain ⟨_, h, bnd⟩ := hs y hy
    refine ⟨?_, bnd⟩
    evt [h]
    exact (show ContinuousAt Prod.snd (T.p, y) from continuousAt_snd).eventually h
  · apply aligns_of_eventually
    evt [ha]
    exact (show ContinuousAt Prod.snd (T.p, T.x 0) from continuousAt_snd).eventually ha

theorem FieldSym.at_param (hf : T.FieldSym f s) :
    T.G.Sym T.k (f T.p) T.x T.cap s := /-impl-/ sym_freeze hf

theorem PhaseSym.at_param {ξ : ℋ (X 3)} {φ : ℋ (X n → X 4 × X 3 → E)}
    (hf : T.PhaseSym ξ φ s) :
    T.G.Sym T.k (φ T.p) (T.x, ξ) (Sum.elim T.cap 1) s := /-impl-/ sym_freeze hf

end Frozen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell
