module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Normalized
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Three.Buffers
import OAI.MathematicalPhysics.NewtonianGravity.Nonlinear

/-!
# Second inversion (§CK.6): analytic solution and physical realization

Now solve the normalized equations. With the estimates this is direct
Picard iteration in scaled coordinates (`linear_solve`). Linearized solution
`N⁻¹ (label variation)`; actual solution `root` with locally uniform
uniqueness and error `O(L^(-.005A))` from that prediction, even locally
on the space of larger variations in the label (in δ and tilt units).
On just the space of tiny variations (arbitrary inputs varying in
`L^(-7.5A)` units), the root itself is small; the output estimates include
the small size of z by the first inverse.

Compatibility across centerings: inverse conditioning (axis reading)
puts the two hints within o(δ) if even the orbital labels agree
(`Along.nearby`, also used for uniqueness across frames). This gives
`Along.answer`: the full terminal, defined by choosing an eligible
hint, agrees with the local answer; just translate and use uniqueness.
On smaller buffers (`Inside`) this works throughout a neighborhood,
so we can pass to analytic estimates on the full terminal.

`Snapshot`: the match gives a terminal realized physically. When
comparing solutions (symmetries, longitude laps, or uniqueness given
a box), use uniqueness of the root, transformation of the signal, and
that alignment determines the longitude modulo turns.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CKb

open Two Final Filter NC Asymptotics Terminal
open scoped Topology FastNormed FastBox FastBoxCLM FastCenter
variable {D : Dim}

section
variable {ι : Type} {l : Filter ι}

/-! ## Linearized solve -/

section

variable {U E F : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Apply a bounded family of operators. -/
theorem apply_linear {m : ι → E →L[ℝ] F} (hm : m =O[l] (1 : ι → ℝ))
    {f : ι → U → E} {a : ι → ℝ} (hf : AEst l 0 1 f a) :
    AEst l 0 1 (fun i x => m i (f i x)) a :=
  ((AEst.const (pos_one l) hm).clm_apply hf).mono (by growth)

/-- Near-linear equation with two sets of parameters u=(v, label). Resolving the
large linear part gives an iteration with small gain in translated coordinates. -/
private theorem linear_solve [CompleteSpace E]
    {g : ι → U × F → E → F} {N : ι → E →L[ℝ] F} {err : ι → ℝ}
    (hn : Regular l N)
    (he : AEst l 0 1
      (fun i (p : (U × F) × E) => g i p.1 p.2 - (N i p.2 - p.1.2)) err)
    (hs : err =o[l] (1 : ι → ℝ)) :
    let lin := fun i (u : U × F) => (N i).inverse u.2
    let sol := fun i u => rootNear (g i u) 0
    AEst l 0 1 (fun i u => sol i u - lin i u) err ∧
    ∃ d > 0, ∀ᶠ p in OAI.MathematicalPhysics.NewtonianGravity.near l (0 : ι → U × F) 1,
      g p.1 p.2 (sol p.1 p.2) = 0 ∧
      ∀ w, ‖w‖ < d → g p.1 p.2 w = 0 → w = sol p.1 p.2 := by
  intro lin sol
  let f := fun i (p : (U × F) × E) =>
    let w := lin i p.1 + p.2;
    -(N i).inverse (g i p.1 w - (N i w - p.1.2))
  have hf : AEst l 0 1 f err := by
    have hid := identity l ((U × F) × E)
    have hshift := hid.fst.prodMk ((apply_linear hn.bound_inv hid.fst.snd).add hid.snd)
    refine (apply_linear hn.bound_inv ((he.move ?_).comp hshift)).neg
    simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, map_zero, add_zero,
      Prod.mk_zero_zero, sub_zero]
    growth
  let q := fun i u => rootNear (fun z => z - f i (u, z)) 0
  have solve := hf.fix_small hs
  have hq : AEst l 0 1 q err := solve.1
  obtain ⟨d, hd, huniq⟩ := solve.2.2
  let l' := OAI.MathematicalPhysics.NewtonianGravity.near l (0 : ι → U × F) 1
  have fst : Tendsto Prod.fst l' l := tendsto_fst_near
  have qs : (fun p => q p.1 p.2) =o[l'] (fun _ => (1 : ℝ)) :=
    hq.near.isBigO.trans_isLittleO (hs.comp_tendsto fst)
  have lin_est : AEst l 0 1 lin 1 := apply_linear hn.bound_inv (identity l (U × F)).snd
  have ls : (fun p => lin p.1 p.2) =o[l'] (fun _ => (1 : ℝ)) := by
    simpa only [lin, Pi.zero_apply, Prod.snd_zero, map_zero, sub_zero, Pi.one_apply] using lin_est.littleO
  have small : ∀ᶠ p in l', 2 * ‖lin p.1 p.2 + q p.1 p.2‖ < d / 2 := by growth [ls, qs, hd]
  have small' : ∀ᶠ p in l', ‖lin p.1 p.2‖ < d / 2 := by growth [ls, hd]

  have hc : ∀ᶠ p in l',
      sol p.1 p.2 - lin p.1 p.2 = q p.1 p.2 ∧
      g p.1 p.2 (sol p.1 p.2) = 0 ∧
      ∀ w, ‖w‖ < d / 2 → g p.1 p.2 w = 0 → w = sol p.1 p.2 := by
    filter_upwards [small, small', solve.2.1, huniq, fst.eventually hn.invertible]
      with p h₁ h₂ h₃ h₄ hN
    obtain ⟨i, u⟩ := p
    change (N i).IsInvertible at hN
    change q i u = f i (u, q i u) at h₃
    change ‖lin i u‖ < d / 2 at h₂
    have calcEq (z : E) :
        z = f i (u, z) ↔ g i u (lin i u + z) = 0 := by
      change z = -(N i).inverse (g i u (lin i u + z) - (N i (lin i u + z) - u.2)) ↔ _
      rw [← neg_eq_iff_eq_neg, eq_comm, hN.inverse_apply_eq]
      have nl : N i (lin i u) = u.2 := hN.self_apply_inverse _
      rw [map_neg, map_add, nl]
      constructor <;> intro hz <;> vector [hz]
    have heq := (calcEq _).mp h₃
    have hu (w) (hw : ‖w‖ < d / 2) (hg : g i u w = 0) : w = lin i u + q i u := by
      have hz : w - lin i u = q i u := by
        apply h₄
        · change _ < d * 1
          est [hw, h₂]
        · apply (calcEq _).mpr
          rwa [add_sub_cancel]
      vector [hz]
    have eq : sol i u = lin i u + q i u := by
      apply rootNear_eq_of_ball (r := d / 2) heq
      · rw [dist_zero_right]
        exact h₁
      · simpa only [Metric.mem_ball, dist_zero_right] using hu
    dsimp only
    rw [eq]
    exact ⟨by vector, heq, hu⟩
  exact ⟨hq.congr (hc.mono fun _ h => h.1), _, half_pos hd, hc.mono fun _ h => h.2⟩

theorem restrict_left {f : ι → E × F → U} {w : ι → ℝ}
    (h : AEst l 0 1 f w) : AEst l 0 1 (fun i x => f i (x, 0)) w :=
  ((identity l E).prodMk (AEst.zero (pos_one l))).post h

theorem restrict_right {f : ι → E × F → U} {w : ι → ℝ}
    (h : AEst l 0 1 f w) : AEst l 0 1 (fun i x => f i (0, x)) w :=
  ((AEst.zero (pos_one l)).prodMk (identity l F)).post h

end

namespace Trial
variable {b : Bench D} (t : Trial b)

/-- In seam PC units as a function of the test point. -/
def pc (w : PC D.d) :=
  (b.seam t.n (t.port w)).2.2

def zoom (y : Terminal.Args D) : Trial b := t.probe (y, 0)

def zError : ℝ := scaleL t.n ^ (-0.00017 * b.k.A)

@[simp] theorem zoom_zero : t.zoom 0 = t := t.probe_zero

theorem zoom_eq (y) : t.zoom y = t.vary (t.x + t.radius • y) :=
  congrArg t.vary (show t.x + t.radius • y + _ = _ by vector)

end Trial

/-! ## The analytic solution -/

namespace Along

-- Consistent inclusion of k.Strong (for rates)
variable {b : Bench D} [b.k.Strong] {K : D.Env} {t : ι → Trial b}
  (h : Along K l t) {M N : ι → MatrixRead D}

include h

set_option linter.unusedSectionVars false in
theorem error_small : (fun i => (t i).error) =o[l] (1 : ι → ℝ) := by rates h.L

theorem root_approx (e : Estimates l t M N) :
    AEst l 0 1 (fun i u => ((t i).probe u).root - (N i).inverse u.2)
      (fun i => (t i).error) :=
  (linear_solve (g := fun i u => ((t i).probe u).G) e.regN e.eqn h.error_small).1

theorem root_est : AEst l 0 1 (fun i u => ((t i).probe u).root) 1 := by
  obtain ⟨_, N, e⟩ := h.estimates
  exact (apply_linear e.regN.bound_inv (identity l (Variation D)).snd).sub_in
    ((h.root_approx e).mono h.error_small.isBigO)

theorem root_bound : (fun i => (t i).root) =O[l] (fun i => (t i).error) := by
  obtain ⟨_, _, e⟩ := h.estimates
  simpa only [Pi.zero_apply, Trial.probe_zero, Prod.snd_zero, map_zero, sub_zero]
    using (h.root_approx e).isBigO

theorem root_small : (fun i => (t i).root) =o[l] (1 : ι → ℝ) :=
  h.root_bound.trans_isLittleO h.error_small

private theorem graph_small :
    (fun i => ((0 : Variation D), ((t i).probe 0).root) - 0) =o[l] (1 : ι → ℝ) := by
  simp only [Trial.probe_zero]
  growth [h.root_small]

private theorem graph_map :
    Tendsto (fun p => (p.1, p.2, ((t p.1).probe p.2).root))
      (OAI.MathematicalPhysics.NewtonianGravity.near l (0 : ι → Variation D) 1)
        (OAI.MathematicalPhysics.NewtonianGravity.near l 0 1) :=
  (((identity l (Variation D)).prodMk h.root_est).tendsto (pos_one l)).mono_right
    (near_move h.graph_small).le

private theorem graph {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → Test D → E} {r : ι → ℝ} (hf : AEst l 0 1 f r) :
    AEst l 0 1 (fun i u => f i (u, ((t i).probe u).root)) r :=
  ((identity l (Variation D)).prodMk h.root_est).post (hf.move h.graph_small)

theorem solve_probe :
    ∀ᶠ p in OAI.MathematicalPhysics.NewtonianGravity.near l (0 : ι → Variation D) 1,
      let v := (t p.1).probe p.2
      v.G v.root = 0 := by
  obtain ⟨_, _, e⟩ := h.estimates
  obtain ⟨_, _, h⟩ := (linear_solve (g := fun i u => ((t i).probe u).G) e.regN e.eqn h.error_small).2
  exact h.mono fun _ a => a.1

theorem solve : ∀ᶠ i in l, (t i).G (t i).root = 0 :=
  ((tendsto_center_near (pos_one l)).eventually h.solve_probe).mono fun i a => by
    change ((t i).probe 0).G ((t i).probe 0).root = _ at a
    rwa [Trial.probe_zero] at a

theorem unique_ball :
    ∃ d > 0, ∀ᶠ i in l, ∀ w, ‖w‖ < d → (t i).G w = 0 → w = (t i).root := by
  obtain ⟨_, _, e⟩ := h.estimates
  obtain ⟨d, hd, hu⟩ :=
    (linear_solve (g := fun i u => ((t i).probe u).G) e.regN e.eqn h.error_small).2
  refine ⟨d, hd, ?_⟩
  filter_upwards [(tendsto_center_near (pos_one l)).eventually hu] with i hi w hw
  have hi : ((t i).probe 0).G w = 0 → w = ((t i).probe 0).root := hi.2 _ hw
  rwa [Trial.probe_zero] at hi

theorem unique (w : ι → PC D.d) (hw : w =o[l] (1 : ι → ℝ)) :
    ∀ᶠ i in l, (t i).G (w i) = 0 → w i = (t i).root := by
  obtain ⟨d, hd, hu⟩ := h.unique_ball
  have hwd : ∀ᶠ i in l, ‖w i‖ < d := by growth [hw, hd]
  exact (hu.and hwd).mono fun i p => p.1 _ p.2

theorem valid_root :
    ∀ᶠ i in l, Path.Valid b.toKit b.a K (t i).n (t i).s ((t i).port (t i).root) := by
  have h₁ : ∀ᶠ i in l, ‖(t i).root‖ ≤ 1 := by growth [h.root_small]
  exact (h.valid.and h₁).mono fun _ q => q.1 _ q.2

theorem align_compact :
    ∃ C : Set (D.Base × D.Base), IsCompact C ∧
      (∀ y ∈ C, y.1.2 ≠ 0 ∧ Spinor.dot y.1.2 y.2.2 ≠ 0) ∧
      ∃ r > 0, ∀ᶠ i in l, ∀ w, ‖w‖ < r → ((t i).want, ((t i).read w).1) ∈ C := by
  obtain ⟨_, _, e⟩ := h.estimates
  obtain ⟨C, hC, hg, he⟩ := e.compact
  obtain ⟨r, hr, he⟩ := eventually_near.mp he
  refine ⟨_, hC, hg, _, hr, he.mono fun i hi w hw => ?_⟩
  have hb : ((0 : Variation D), w) ∈ Metric.ball (0 : Test D) (r * 1) := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    change max ‖(0 : Variation D)‖ ‖w‖ < _
    rw [norm_zero, mul_one]
    exact max_lt hr hw
  have hc : (((t i).probe 0).want, (((t i).probe 0).read w).1) ∈ C := hi (0, w) hb
  rwa [Trial.probe_zero] at hc

theorem alignment :
    ∀ᶠ i in l, (t i).want.2 ≠ 0 ∧ Spinor.dot (t i).want.2 (((t i).read (t i).root).1.2) ≠ 0 := by
  obtain ⟨C, _, hg, r, hr, he⟩ := h.align_compact
  have h₁ : ∀ᶠ i in l, ‖(t i).root‖ < r := by growth [h.root_small, hr]
  exact (he.and h₁).mono fun _ q => hg _ (q.1 _ q.2)

/-! ## Estimates for the outputs -/

theorem base_sharp :
    AEst l 0 1 (fun i u =>
      let v := (t i).probe u
      v.answer.2.1 - v.want) (fun i => scaleL (t i).n ^ (-1 + 20 * b.k.A)) := by
  obtain ⟨_, _, e⟩ := h.estimates
  obtain ⟨f, hf, he⟩ := e.sharp
  exact (h.graph hf).congr (((h.graph_map.eventually he).and h.solve_probe).mono
    fun _ q => q.1 q.2)

theorem label_approx (e : Estimates l t M N) :
    AEst l 0 1 (fun i u =>
      let v := (t i).probe u
      (b.delta (t i).n)⁻¹ • ((v.read v.root).2 - (t i).label) - M i v.root)
      (fun i => (t i).error) :=
  h.graph e.label

theorem read_est :
    AEst l 0 1 (fun i u =>
      let v := (t i).probe u
      (v.read v.root).2) 1 := by
  obtain ⟨_, _, e⟩ := h.estimates
  have hn := ((h.label_approx e).mono h.error_small.isBigO).add
    (apply_linear e.regM.bound h.root_est)
  have hd : (fun i => b.delta (t i).n) =O[l] (1 : ι → ℝ) := by rates h.L [h.tau, h.mag]
  refine ((AEst.const (pos_one l) h.label_bound).add
    (((AEst.const (pos_one l) hd).smul hn).mono (by growth))).congr ?_
  refine (tendsto_fst_near.eventually h.delta_pos).mono fun _ hp => ?_
  dsimp only
  rw [sub_add_cancel, smul_inv_smul₀ (ne_of_gt hp), add_sub_cancel]

private theorem root_zoom :
    AEst l 0 1 (fun i y => ((t i).zoom y).root) (fun i => (t i).error) := by
  obtain ⟨_, _, e⟩ := h.estimates
  simpa only [map_zero, sub_zero, Trial.zoom] using restrict_left (h.root_approx e)

theorem pc_zoom :
    AEst l 0 1 (fun i y =>
      let v := (t i).zoom y
      (t i).pc v.root) (fun i => (t i).zError) := by
  have hr := h.root_zoom
  have dx := (AEst.const (pos_one l) (isBigO_refl (fun i => b.delta (t i).n) _)).smul hr.snd
  have x := (AEst.const (pos_one l) h.X_bound).add (dx.mono (by rates h.L [h.tau, h.mag]))
  have tx := (AEst.const (pos_one l) (isBigO_refl (fun i => b.thin (t i).n) _)).smul x
  exact (hr.fst.mono (by rates h.L)).prodMk (tx.mono (by rates h.L [h.tau, h.mag]))

set_option linter.unusedSectionVars false in
theorem zError_small : (fun i => (t i).zError) =o[l] (1 : ι → ℝ) := by rates h.L

theorem seam_valid :
    ∀ᶠ i in l, Path.SeamValid b.toKit K (t i).n (t i).s
      (b.seam (t i).n ((t i).port (t i).root)) := by
  have hp : (fun i => (t i).pc (t i).root) =o[l] (1 : ι → ℝ) := by
    simpa only [Pi.zero_apply, Trial.zoom_zero]
      using h.pc_zoom.isBigO.trans_isLittleO h.zError_small
  have hu : ∀ᶠ i in l, ‖(t i).pc (t i).root‖ ≤ 2 := by growth [hp]
  exact h.base_valid.and hu

theorem z_zoom :
    AEst l 0 1 (fun i y => ((t i).zoom y).answer.1) (fun i => (t i).zError) := by
  let p := fun i y =>
    let v := (t i).zoom y
    b.seam (t i).n (v.port v.root)
  have hp : ∀ᶠ i in l, Path.SeamValid b.toKit K (t i).n (t i).s (p i 0) := by
    simpa only [p, Trial.zoom_zero] using h.seam_valid
  have hb : AMov l 0 1 (fun i y => Dim.baseData (p i y))
      (fun i => scaleL (t i).n ^ (-6.5 * b.k.A)) :=
    restrict_left (restrict_left h.port_mov.est)
  have he := (h.good.path.estimates h.env).inv (p := p) h.tendsto hp hb
    (h.pc_zoom.mov.mono h.zError_small.isBigO)
  have up : AEst l 0 1 (fun i y => (pairsPC _).symm (p i y).2.2) (fun i => (t i).zError) :=
    h.pc_zoom.clm (pairsPC _).symm.toContinuousLinearMap
  exact up.sub_in he

theorem answer_zoom :
    AEst l 0 1 (fun i y => ((t i).zoom y).answer) 1 := by
  obtain ⟨_, _, e⟩ := h.estimates
  have hb : AEst l 0 1 (fun i u => ((t i).probe u).answer.2.1) 1 :=
    (h.graph e.want).sub_in (h.base_sharp.mono (by rates h.L))
  exact (h.z_zoom.mono h.zError_small.isBigO).prodMk (restrict_left (hb.prodMk h.read_est.snd))

end Along

/-! ## Uniformity and compatibility of the centers -/

variable {b : Bench D} {K : D.Env}

namespace Trial

private theorem pow_nn (n : ℕ) (x : ℝ) : 0 ≤ scaleL n ^ x :=
  Real.rpow_nonneg (pow_nonneg zero_le_two n) _

private theorem enlarge (t : Trial b) {ν r r'}
    (h : b.result.Zone b.S b.k b.a t.n t.s K ν r t.x t.X)
    (hn : dist t.X b.a.X ≤ 0.75 * b.result.rad b.a) (hr : r ≤ r') :
    t.Zone K r' := by
  have e (x) := mul_le_mul_of_nonneg_right hr (pow_nn t.n x)
  obtain ⟨m, hm⟩ := h.window.turn
  exact ⟨h.config, h.axis, h.near.mono (Set.Subset.refl K) (e _),
    hn, h.window.orbit.trans (e _), m, hm.trans (e _)⟩

theorem widen (t : Trial b) {r r'} (h : t.Zone K r) (hr : r ≤ r') : t.Zone K r' :=
  t.enlarge h h.window.narrow hr

theorem ofPoint (t : Trial b)
    (h : b.result.Point b.S b.k b.a t.n t.s K t.x t.X)
    {r : ℝ} (hr : 1 ≤ r) : t.Zone K r :=
  t.enlarge h (by est [h.window.narrow]) hr

abbrev center (t : Trial b) (X : Rn D.d) : Trial b := { t with X }

abbrev ref (t : Trial b) := b.result.labels b.k b.a t.n t.s t.X

private def chosen (t : Trial b) :=
  t.center (b.hint b.a t.n t.s t.x.2.2)

private theorem chosen_zone (t : Trial b) (h : t.Zone K 8) : t.chosen.Zone K 8 := by
  let shell : Terminal D := ⟨b.t, b.rule, b.micro, b.ch, 0⟩
  let P := shell.Window b.k b.a t.n t.s 0.75 8 t.x.2.2
  have hp : P t.X := ⟨h.window.narrow, h.window.orbit, h.window.turn⟩
  have he : P (Classical.epsilon P) := Classical.epsilon_spec ⟨_, hp⟩
  exact ⟨h.config, h.axis, h.near, he.narrow, he.orbit, he.turn⟩

end Trial

namespace Bench

/-- The indexing filter for uniform estimates. -/
def trail (b : Bench D) (K : D.Env) (r : ℝ) : Filter (Trial b) :=
  comap Trial.n atTop ⊓ 𝓟 {t | t.Zone K r}

theorem eventually_trail {r} {P : Trial b → Prop} :
    (∀ᶠ t in b.trail K r, P t) ↔
      ∀ᶠ n in atTop, ∀ s x X,
        b.result.Zone b.S b.k b.a n s K 0.75 r x X → P ⟨n, s, x, X⟩ := by
  rw [trail, eventually_inf_principal, eventually_comap]
  exact eventually_congr (.of_forall fun n =>
    ⟨fun h s x X => h ⟨n, s, x, X⟩ rfl, fun h t e => by subst n; exact h t.s t.x t.X⟩)

theorem trail_zone (b : Bench D) (K : D.Env) (r : ℝ) :
    ∀ᶠ t in b.trail K r, t.Zone K r :=
  eventually_trail.mpr (.of_forall fun _ _ _ _ => id)

theorem Good.uniform (hg : b.Good) (hK : Dim.Bounded b.S.idx K) (r : ℝ) (hr : r ≤ 8) :
    Along K (b.trail K r) (fun t => t) :=
  ⟨hg, hK, tendsto_iff_comap.mpr inf_le_left,
   (trail_zone b K r).mono fun t ht => t.widen ht hr⟩

end Bench

namespace Along

variable [b.k.Strong] {t : ι → Trial b} (h : Along K l t)

include h

theorem ref_var (u v : ℝ) (hu : u < -0.001 * b.k.A) (hv : u + 0.002 * b.k.A < v) :
    ∀ᶠ i in l, ∀ X, dist (t i).X X ≤ scaleL (t i).n ^ u →
      dist (t i).ref.1 ((t i).center X).ref.1 ≤ scaleL (t i).n ^ v ∧
      dist (t i).ref.2 ((t i).center X).ref.2 ≤ scaleL (t i).n ^ v := by
  let r := fun i => scaleL (t i).n ^ (-0.001 * b.k.A)
  have hr : ∀ᶠ i in l, 0 < r i := by rates h.L [hu, hv]
  have h₂ : ∀ᶠ i in l, scaleL (t i).n ^ u ≤ r i / 2 := by rates h.L [hu, hv]
  have h₃ : ∀ᶠ i in l,
      scaleL (t i).n ^ (0.001 * b.k.A) / (r i / 2) * scaleL (t i).n ^ u ≤
      scaleL (t i).n ^ v := by rates h.L [hu, hv]
  filter_upwards [hr, h₂, h₃, h.patch, h.tendsto.eventually h.good.read] with i rp hr hs hp hd X dx
  have hp := interior_subset hp
  have dx' : dist (t i).loc ((t i).center X).loc ≤ scaleL (t i).n ^ u := by
    simpa only [Trial.loc, Trial.center, dist_prod_same_left] using dx
  have hb : ((t i).center X).loc ∈ Metric.closedBall (t i).loc (r i / 2) :=
    Metric.mem_closedBall.mpr ((dist_comm ..).trans_le (dx'.trans hr))
  have hl := (hd _ hp).lip (half_lt_self rp) (Metric.mem_closedBall_self (half_pos rp).le) hb
  change _ ≤ _ / (r i - r i / 2) * _ at hl
  rw [sub_half] at hl
  have he := hl.trans ((mul_le_mul_of_nonneg_left dx'
    (div_nonneg (Trial.pow_nn ..) (half_pos rp).le)).trans hs)
  rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff] at he
  refine ⟨he.1.1, ?_⟩
  change dist ((t i).s.turn b.k (t i).n b.a.out + (b.t.read b.a (t i).n (t i).loc).2)
    ((t i).s.turn b.k (t i).n b.a.out + (b.t.read b.a (t i).n ((t i).center X).loc).2) ≤ _
  rw [dist_add_left]
  exact he.2

/-- Compare two centerings using the same orbital label. -/
private theorem nearby :
    ∀ᶠ i in l, ∀ X, ((t i).center X).loc ∈ b.t.patch b.a →
      dist (t i).x.2.2.1 ((t i).center X).ref.1 ≤ 8 * scaleL (t i).n ^ (-6.8 * b.k.A) →
      dist (t i).X X ≤ scaleL (t i).n ^ (-6 * b.k.A) ∧
      dist (t i).ref.2 ((t i).center X).ref.2 ≤ scaleL (t i).n ^ (-0.999 * b.k.A) := by
  obtain ⟨C, hc⟩ := h.axis_read
  have h₁ : ∀ᶠ i in l, (|C| + 1) * (16 * scaleL (t i).n ^ (-6.8 * b.k.A))
      ≤ scaleL (t i).n ^ (-6 * b.k.A) := by rates h.L
  have hv := h.ref_var (-6 * b.k.A) (-0.999 * b.k.A) (by cost) (by cost)
  filter_upwards [hc, h₁, h.zone, h.patch, hv] with i cond hm zone hp hv X hx he
  have hp := interior_subset hp
  have dx : dist (t i).X X ≤ scaleL (t i).n ^ (-6 * b.k.A) := by
    have hcond := (cond _ hp rfl _ hx rfl).2
    simp only [TerminalSite.rootUnits, TerminalSite.axisRead, Trial.loc,
      dist_prod_same_left, dist_prod_same_right] at hcond
    change dist (t i).X X ≤ C * dist (t i).ref.1 ((t i).center X).ref.1 at hcond
    refine hcond.trans ((mul_le_mul (by est) ?_ dist_nonneg (by est)).trans hm)
    have ht := dist_triangle (t i).ref.1 (t i).x.2.2.1 ((t i).center X).ref.1
    rw [dist_comm (t i).ref.1 (t i).x.2.2.1] at ht
    have hor : dist (t i).x.2.2.1 (t i).ref.1 ≤ _ := zone.window.orbit
    est [ht, he, hor]
  exact ⟨dx, (hv X dx).2⟩

/-- Any eligible hint gives the same answer as the one chosen. -/
theorem answer :
    ∀ᶠ i in l, b.result.term b.a (t i).n (t i).s (t i).x = (t i).answer := by
  let t' := fun i => (t i).chosen
  have h' : Along K l t' :=
    ⟨h.good, h.env, h.tendsto, h.zone.mono fun _ a => Trial.chosen_zone _ a⟩
  have hx : ∀ᶠ i in l, dist (t' i).X (t i).X ≤ scaleL (t i).n ^ (-6 * b.k.A) := by
    filter_upwards [h.nearby, h'.patch, h'.zone] with i hn hp hz
    rw [dist_comm]
    exact (hn (t' i).X (interior_subset hp) hz.window.orbit).1
  let w := fun i =>
    (t' i).root + (0, (b.delta (t i).n)⁻¹ • ((t' i).X - (t i).X))
  have hw : w =o[l] (1 : ι → ℝ) := by
    have hd : (fun i => (b.delta (t i).n)⁻¹ * scaleL (t i).n ^ (-6 * b.k.A)) =o[l] (1 : ι → ℝ) :=
      by rates h.L [h.tau, h.mag]
    unfold w
    growth [h'.root_small, hx, hd]
  filter_upwards [h.unique w hw, h'.solve, h.delta_pos] with i hu hs hd
  have hp : (t i).port (w i) = (t' i).port (t' i).root := by
    have z : (t i).X + b.delta (t i).n • (w i).2 =
        (t' i).X + b.delta (t i).n • (t' i).root.2 := by
      unfold w
      vector [hd]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (add_zero _) z))
  have hg : (t i).G (w i) = 0 := by
    unfold Trial.G Trial.read
    rw [hp]
    exact hs
  rw [hu hg] at hp
  change (t' i).answer = (t i).answer
  dsimp only [Trial.answer, Trial.read]
  rw [hp]
  rfl

end Along

private theorem turn_interval {x y z w r : ℝ} {p q : ℤ}
    (hx : |x - z - laps p| ≤ r) (hy : |y - w - laps q| ≤ r) (hc : dist z w ≤ r)
    {θ : ℝ} (ht : θ ∈ Set.uIcc x (y + laps (p - q))) :
    |θ - z - laps p| ≤ 4 * r := by
  have e : laps (p - q) = laps p - laps q := by rw [laps, laps, laps, Int.cast_sub, mul_sub]
  rw [e] at ht
  rw [Real.dist_eq] at hc
  rcases Set.mem_uIcc.mp ht with h | h <;> est [h, hx, hy, hc]

theorem Bench.Good.overlap [b.k.Strong] (hg : b.Good) (hK : Dim.Bounded b.S.idx K) :
    ∀ᶠ n in atTop, ∀ s, b.result.Overlap b.S b.k b.a n s K := by
  have h := hg.uniform hK 8 le_rfl
  filter_upwards [Bench.eventually_trail.mp (h.nearby.and h.patch)] with n hn s x y X Y hx hy he
  let u : Trial b := ⟨n, s, x, X⟩
  let v : Trial b := ⟨n, s, y, Y⟩
  have ux := u.ofPoint hx (r := 4) (by est)
  have vy := v.ofPoint hy (r := 8) (by est)
  have hor := vy.window.orbit
  change dist y.2.2.1 _ ≤ _ at hor
  rw [he] at hor
  have hc := ((hn s x X (u.widen ux (by est))).1 Y
    (interior_subset (hn s y Y vy).2) hor).2
  obtain ⟨p, hp⟩ := hx.window.turn
  obtain ⟨q, hq⟩ := hy.window.turn
  rw [one_mul] at hp hq
  exact ⟨p - q, fun θ ht =>
    ⟨ux.window.narrow, ux.window.orbit, p, turn_interval hp hq hc ht⟩⟩

end

variable {b : Bench D}

/-! ## Angular and orbital equations -/

namespace Trial

variable (t : Trial b)

def Matches (w : PC D.d) : Prop :=
  (t.read w).2.1 = t.x.2.2.1 ∧ signal t.want (t.read w).1 = 0

private theorem matches_of_eq {w} (hd : 0 < b.delta t.n) (ht : 0 < b.tilt t.n)
    (h : t.G w = 0) : t.Matches w := by
  change (_, _) = (0, 0) at h
  rw [Prod.mk.injEq, smul_eq_zero, sub_eq_zero, div_eq_zero_iff] at h
  exact ⟨h.1.resolve_left (inv_ne_zero hd.ne'), h.2.resolve_right ht.ne'⟩

private theorem eq_of_matches {w} (m : t.Matches w) : t.G w = 0 := by
  rw [G, m.1, m.2, sub_self, smul_zero, zero_div]
  rfl

def term := b.result.term b.a t.n t.s
def cut := b.result.cut b.a t.n t.s t.x
def state := b.result.state b.S b.a t.n t.s

end Trial

/-! ## Pointwise consequences -/

abbrev ReadSpace (D : Dim) := D.Inputs × RayCut.Pt D

/-- A query successfully answered by the terminal, including the facts needed to
compare symmetries and different solutions. -/
structure Snapshot (K : D.Env) (J : Set (ReadSpace D)) (C d : ℝ) (t : Trial b) : Prop where
  term : t.term t.x = t.answer
  match_root : t.Matches t.root
  dot : Spinor.dot t.want.2 ((t.read t.root).1.2) ≠ 0
  small : ‖t.root‖ < d
  unique : ∀ w, ‖w‖ < d → t.Matches w → w = t.root
  valid : ∀ w, ‖w‖ < d → Path.Valid b.toKit b.a K t.n t.s (t.port w)
  path : b.path.Correct b.toKit b.a K J C t.n t.s (t.port t.root)

variable {K : D.Env} {J : Set (ReadSpace D)} {C d : ℝ}

namespace Snapshot

variable {t : Trial b} (e : Snapshot K J C d t)

include e

theorem cut :
    t.cut ∈ J ∧ t.state t.x =
      RayCut.state b.S.idx b.a.chart (b.path.cut t.n t.s (t.port t.root)) := by
  have hc : t.cut =
      (D.physical t.n t.x.1.1 t.x.1.2,
       orient t.want (t.read t.root).1, (t.read t.root).2) := by
    change (_, (t.term t.x).2.1, t.x.2.2.1, (t.term t.x).2.2) = _
    rw [e.term, ← e.match_root.1]
    rfl
  change _ ∧ RayCut.state _ _ t.cut = _
  rw [hc, orient]
  split
  · exact ⟨e.path.image, rfl⟩
  · exact ⟨e.path.deck_image, e.path.deck_state⟩

theorem realizes (hj : J ⊆ RayCut.dom b.S.idx b.a.chart) :
    b.result.Realizes b.S b.a t.n t.s (scaleL t.n ^ (100 * b.k.A)) t.x := by
  refine ⟨hj e.cut.1, ?_, ?_⟩
  · change Aligned _ _ (t.term t.x).2.1
    rw [e.term]
    exact aligned_orient e.dot e.match_root.2
  · change D.Pass _ _ _ _ _
      ((b.ch _ _).emb _ _ _ (_, (t.term t.x).1)) (t.state t.x)
    rw [e.cut.2, e.term]
    exact e.path.pass

theorem symm (g : D.Symmetry) (hg : g.Diag)
    (e' : Snapshot K J C d (t.vary (g.coords t.x))) :
    let v := t.term t.x
    t.term (g.coords t.x) = (v.1, g.base v.2.1, v.2.2) := by
  let u := t.vary (g.coords t.x)
  change Snapshot K J C d u at e'
  obtain ⟨hz, hy⟩ := e.path.symm g hg (e'.valid _ e.small)
  change u.read t.root = (g.base (t.read t.root).1, (t.read t.root).2) at hy
  have hw : u.want = g.base t.want := (g.base_yaw ..).symm
  have hr : t.root = u.root := by
    apply e'.unique _ e.small
    rw [Trial.Matches, hw, hy]
    exact ⟨e.match_root.1, (signal_base ..).trans e.match_root.2⟩
  dsimp only
  change u.term u.x = _
  rw [e'.term, e.term]
  dsimp only [Trial.answer]
  rw [← hr, hy, hw]
  exact Prod.ext hz (Prod.ext (orient_base ..) rfl)

theorem shift_solution (m : ℤ)
    (e' : Snapshot K J C d (t.vary (t.x.1, t.x.2.1, shift (laps m) t.x.2.2))) :
    let v := t.term t.x
    t.term (t.x.1, t.x.2.1, shift (laps m) t.x.2.2) = (v.1, D.yaw (laps m) v.2.1, v.2.2) := by
  let u := t.vary (t.x.1, t.x.2.1, shift (laps m) t.x.2.2)
  change Snapshot K J C d u at e'
  have hw : u.want = D.yaw (laps m) t.want := by
    change D.yaw (t.x.2.2.2 + laps m) _ = _
    rw [add_comm, D.yaw_add]
    rfl
  have hr : t.root = u.root := by
    apply e'.unique _ e.small
    rw [Trial.Matches, hw]
    exact ⟨e.match_root.1, (signal_laps ..).trans e.match_root.2⟩
  dsimp only
  change u.term u.x = _
  rw [e'.term, e.term]
  dsimp only [Trial.answer]
  rw [← hr, hw]
  exact Prod.ext rfl (Prod.ext (orient_laps _ e.dot) rfl)

theorem box_inj {y : Terminal.Args D} {Y}
    (e' : Snapshot K J C d ((t.vary y).center Y)) (hp : t.x.1 = y.1)
    (he : b.result.box b.a t.n t.s t.x = b.result.box b.a t.n t.s y) :
    ∃ m, y.2.2 = shift (laps m) t.x.2.2 := by
  let u := (t.vary y).center Y
  change Snapshot K J C d u at e'
  change (t.x.2.1, (t.term t.x).1) = (y.2.1, (u.term u.x).1) at he
  rw [e.term, e'.term, Prod.mk.injEq] at he
  have hy : t.read t.root = u.read u.root :=
    e.path.forward (e'.valid _ e'.small) (Prod.ext hp he.1) he.2
  have ho : y.2.2.1 = t.x.2.2.1 :=
    e'.match_root.1.symm.trans (by rw [← hy]; exact e.match_root.1)
  have hw : u.want = D.yaw y.2.2.2 t.x.2.1 := by rw [he.1]; rfl
  have hd := e'.dot
  have hs := e'.match_root.2
  rw [← hy, hw] at hd hs
  obtain ⟨m, hm⟩ := laps_of_aligned (θ := t.x.2.2.2) e.dot e.match_root.2 hd hs
  exact ⟨m, Prod.ext ho hm⟩

end Snapshot

theorem Trial.shift_zone (t : Trial b) {r : ℝ} (h : t.Zone K r) (m : ℤ) :
    (t.vary (t.x.1, t.x.2.1, shift (laps m) t.x.2.2)).Zone K r := by
  obtain ⟨p, hp⟩ := h.window.turn
  refine ⟨h.config, h.axis, h.near, h.window.narrow, h.window.orbit, p + m, ?_⟩
  change |t.x.2.2.2 + laps m - t.ref.2 - laps (p + m)| ≤ _
  have he : laps (p + m) = laps p + laps m := by rw [laps, laps, laps, Int.cast_add, mul_add]
  have hr : t.x.2.2.2 + laps m - t.ref.2 - laps (p + m) = t.x.2.2.2 - t.ref.2 - laps p :=
    by vector [he]
  rw [hr]
  exact hp

variable [b.k.Strong] {ι : Type} {l : Filter ι} {t : ι → Trial b}

theorem Along.snapshot (h : Along K l t) :
    ∃ J, IsCompact J ∧ J ⊆ RayCut.dom b.S.idx b.a.chart ∧
      ∃ C > 0, ∃ d, ∀ᶠ i in l, Snapshot K J C d (t i) := by
  obtain ⟨J, hJ, hj, C, hC, hp⟩ := h.good.path.correct h.env
  obtain ⟨r, hr, hu⟩ := h.unique_ball
  have hs : ∀ᶠ i in l, ‖(t i).root‖ < min r 1 := by growth [hr, h.root_small]
  refine ⟨J, hJ, hj, C, hC, min r 1, ?_⟩
  filter_upwards [h.answer, h.solve, h.delta_pos, h.tilt_pos, h.alignment, hs, hu, h.valid,
    h.tendsto.eventually hp] with i ans sol hd ht dot small uniq valid p
  exact {
    term := ans
    match_root := (t i).matches_of_eq hd ht sol
    dot := dot.2
    small := small
    unique := fun w hw m => uniq w (lt_min_iff.mp hw).1 ((t i).eq_of_matches m)
    valid := fun w hw => valid w (lt_min_iff.mp hw).2.le
    path := p _ _ (valid _ (lt_min_iff.mp small).2.le)
  }

/-! ## Buffering -/

private theorem tri {E : Type} [PseudoMetricSpace E] {x y z w : E} {u v r : ℝ}
    (h : 2 * u ≤ v) (hx : dist y x ≤ u) (hz : dist z w ≤ u)
    (hc : dist x z ≤ r * v) : dist y w ≤ (r + 1) * v := by
  rw [add_mul, one_mul]
  exact (dist_triangle y x w).trans (by est [hx, hz, hc, h, dist_triangle x z w])

theorem Along.buffer {r : ℝ} (h : Along K l t) (hz : ∀ᶠ i in l, (t i).Zone K r) :
    ∃ K', Dim.Bounded b.S.idx K' ∧
      ∀ᶠ i in l, ∀ y X,
        dist y (t i).x ≤ (t i).radius →
        dist X (t i).X ≤ (t i).radius →
        dist X b.a.X ≤ 0.75 * b.t.rad b.a →
        (((t i).vary y).center X).Zone K' (r + 1) := by
  obtain ⟨δ, hd, hK⟩ := h.env.cthickening
  refine ⟨_, hK, ?_⟩
  have hb := h.tendsto.eventually (Setup.near_buffer_add h.env hd (Set.Subset.refl _)
    (show -7.5 * b.k.A < -6.99 * b.k.A by cost) (by cost))
  have hv := h.ref_var (-7.5 * b.k.A) (-7 * b.k.A) (by cost) (by cost)
  let q := fun i => scaleL (t i).n ^ (-7 * b.k.A)
  have h₁ : ∀ᶠ i in l, (t i).radius ≤ q i := by rates h.L
  have h₂ : ∀ᶠ i in l, 2 * q i ≤ scaleL (t i).n ^ (-6.8 * b.k.A) := by rates h.L
  have h₃ : ∀ᶠ i in l, 2 * q i ≤ scaleL (t i).n ^ (-0.999 * b.k.A) := by rates h.L
  filter_upwards [hz, hb, hv, h₁, h₂, h₃] with i z near var hr ho ht y X hy hx narrow
  rw [Prod.dist_eq, max_le_iff, Prod.dist_eq (x := y.2), max_le_iff,
    Prod.dist_eq (x := y.2.2), max_le_iff] at hy
  obtain ⟨m, hm⟩ := z.window.turn
  obtain ⟨dx, dt⟩ := var X ((dist_comm ..).trans_le hx)
  refine ⟨z.config, z.axis, ?_, narrow, ?_, m, ?_⟩
  · rw [add_mul, one_mul]
    exact near z.near (by rw [Prod.dist_eq]; exact max_le hy.1 hy.2.1)
  · exact tri ho (hy.2.2.1.trans hr) dx z.window.orbit
  · rw [sub_sub, ← Real.dist_eq] at hm ⊢
    have dt' : dist ((t i).ref.2 + laps m) (((t i).center X).ref.2 + laps m) ≤ q i :=
      (dist_add_right ..).trans_le dt
    exact tri ht (hy.2.2.2.trans hr) dt' hm

/-- Families in the smaller buffer: we can still work on analytic neighborhoods,
realize the solutions there and use local identities to differentiate. -/
structure Inside (K : D.Env) (l : Filter ι) (t : ι → Trial b) : Prop
    extends Along K l t where
  inner : ∀ᶠ i in l, (t i).Zone K 4

omit [b.k.Strong] in
theorem Bench.Good.inside (hg : b.Good) (hK : Dim.Bounded b.S.idx K) :
    Inside K (b.trail K 4) (fun t => t) :=
  ⟨hg.uniform hK 4 (by est), Bench.trail_zone ..⟩

namespace Inside

variable (h : Inside K l t)
include h

set_option linter.unusedSectionVars false in
theorem pos : ∀ᶠ i in l, 0 < (t i).radius := by rates h.L

theorem ball_zone :
    ∃ K', Dim.Bounded b.S.idx K' ∧
      ∀ᶠ i in l, ∀ y, dist y (t i).x ≤ (t i).radius → ((t i).vary y).Zone K' 8 := by
  obtain ⟨K', hK, he⟩ := h.toAlong.buffer h.inner
  refine ⟨_, hK, ?_⟩
  filter_upwards [he, h.pos, h.inner] with i ee p z y hy
  exact ((t i).vary y).widen
    (ee y (t i).X hy ((dist_self _).trans_le p.le) z.window.narrow) (by est)

theorem expand :
    ∃ K', Along K' (OAI.MathematicalPhysics.NewtonianGravity.near l (fun i => (t i).x) (fun i =>
      (t i).radius))
      (fun p => (t p.1).vary p.2) := by
  obtain ⟨K', hK, he⟩ := h.ball_zone
  refine ⟨_, h.good, hK, h.tendsto.comp tendsto_fst_near,
    eventually_near.mpr ⟨1, zero_lt_one, he.mono fun i hi y hy => hi y ?_⟩⟩
  exact le_of_lt ((Metric.mem_ball.mp hy).trans_le (one_mul _).le)

theorem near_answer :
    ∀ᶠ p in OAI.MathematicalPhysics.NewtonianGravity.near l (fun i => (t i).x) (fun i => (t i).radius),
      (t p.1).term p.2 = ((t p.1).vary p.2).answer := by
  obtain ⟨_, he⟩ := h.expand
  exact he.answer

theorem realizes :
    ∀ᶠ i in l, ∀ᶠ y in 𝓝 (t i).x,
      b.result.Realizes b.S b.a (t i).n (t i).s (scaleL (t i).n ^ (100 * b.k.A)) y := by
  obtain ⟨_, he⟩ := h.expand
  obtain ⟨_, _, hj, _, _, _, hs⟩ := he.snapshot
  exact (tendsto_center_near h.pos).eventually (eventually_near_nhds
    (hs.mono fun _ e => e.realizes hj))

private theorem rescale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Trial b → E} {w : ι → ℝ} (hg : AEst l 0 1 (fun i y => g ((t i).zoom y)) w) :
    AEst l (fun i => (t i).x) (fun i => (t i).radius) (fun i y => g ((t i).vary y)) w :=
  AEst.of_rescale h.pos (hg.congr (.of_forall fun p => congrArg g ((t p.1).zoom_eq _).symm))

theorem term_est : AEst l (fun i => (t i).x) (fun i => (t i).radius)
    (fun i => (t i).term) 1 :=
  (h.rescale (g := Trial.answer) h.answer_zoom).congr h.near_answer

theorem z_est : AEst l (fun i => (t i).x) (fun i => (t i).radius)
    (fun i y => ((t i).term y).1) (fun i => (t i).zError) :=
  (h.rescale (g := fun t => t.answer.1) h.z_zoom).congr
    (h.near_answer.mono fun _ he => congrArg Prod.fst he)

theorem base_est : AEst l (fun i => (t i).x) (fun i => (t i).radius)
    (fun i y => ((t i).term y).2.1 - D.yaw y.2.2.2 y.2.1)
    (fun i => scaleL (t i).n ^ (-1 + 20 * b.k.A)) :=
  (h.rescale (g := fun t => t.answer.2.1 - t.want) (restrict_left h.base_sharp)).congr
    (h.near_answer.mono fun _ he => by rw [he]; rfl)

end Inside

end OAI.MathematicalPhysics.NewtonianGravity.Three.CKb
