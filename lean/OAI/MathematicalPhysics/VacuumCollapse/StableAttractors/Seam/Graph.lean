module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Section
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Landing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

-- internal

/-!
# Mixed-phase graph of seam-to-section transfer

Verification of the short-time phase, restricted to any null section,
as generator for a transverse FIO graph. In particular the absolute mixed
Hessian determinant exactly matches flux factors. See ESplice.5.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam

set_option autoImplicit false

open scoped Accelerate
set_option synthInstance.maxSize 512

open scoped Dominance
open Fourth

/-- Packaged hypotheses for the section graph verification of
`FIO.Setup.Good`. The set `C.D` is chosen by the caller in mixed
coordinates; the hypothesis `domain` says each point of it arises
from a landing with room on both sides in time. No shape restrictions.
The phase does not depend on `D`. -/
public structure Graph (P : FIO.Setup) (R : Scale) (σ : ℝ) (b : ℋ Slab) (B : ℋ Box)
    (s u : ℋ ℝ) : Prop where
  chart : Section R b B
  rich : Rich R P.K σ b
  opt_band : (View.of P.K B.dom).Band 0 σ 0 B.J
  cube : Ev (∀ p ∈ b.zone, ‖X.tail p‖ ≤ 3)
  opt_coord {x : ℋ (X 4)} : Optical b B x → P.K.Bd 0 x
  seam : Ev (s ∈ b.I)
  m_pos : 0 < P.m
  gap : 1000 * P.m ≤ P.x
  soft : 2 * σ ≤ P.m
  M_pos : Ev (0 < P.C.M)
  M_mag : P.K.Mag P.x P.C.M
  grid_mag (i : Fin 3) : P.K.Mag P.m (Nat.cast (R := ℝ) (P.C.grid.N i))
  phase : Ev (P.C.φ = B.phase b.g s u)
  domain {q : ℋ FIO.Phase} : Ev (q ∈ P.C.D) →
    Room P.K b (B.y (X.cons u q.1) 0) ∧
    ∃ y ξ : ℋ (X 3), Landing P.K b B s (y, q.2) (X.cons u q.1) ξ

-- begin internal

section
open Filter Topology
open Mat (col)

variable {R K : Scale} {b : ℋ Slab} {B : ℋ Box}
variable {s : ℋ ℝ} {x : ℋ (X 4)}

/-! ## The mixed derivative and flux -/

section Flux
open Extensions
open scoped Est
variable {B : Box} {G : X 4 → Mat 4} {s u : ℝ} {C : FIO.Chart} {y p : X 3}

/-- Include section phase arguments into spacetime phase arguments. -/
def mount (B : Box) (u : ℝ) (q : FIO.Phase) : Pair :=
  (B.y (X.cons u q.1), q.2)

variable (hB : B.Valid) (hx : X.cons u y ∈ B.dom) (e : C.φ = B.phase G s u)

include hB hx

lemma mount_reg : CAt ⊤ (mount B u) (y, p) := by unfold mount; est; exact hB.smooth_y _ hx

lemma in_chart : ∀ᶠ q : FIO.Phase in 𝓝 (y, p), X.cons u q.1 ∈ B.dom := by
  have h : ContinuousAt (fun q => X.cons u q.1) (y, p) :=
    continuousAt_const.xcons continuousAt_fst
  exact h (hB.open_dom.mem_nhds hx)

lemma mountD (i : Fin 3) :
    pd (.inl i) (mount B u) (y, p) = (pd i.succ B.y (X.cons u y), 0) ∧
    pd (.inr i) (mount B u) (y, p) = (0, axis _ i) := by
  have d := (mount_reg (p := p) hB hx).diff le_top
  rw [pd_inl _ d, pd_inr _ d]
  constructor
  · have g := hB.smooth_y _ hx
    rw [← pd_slice i (g.diff le_top)]
    exact pd_of i ((g.slice.diff le_top).hasFDerivAt.prodMk (hasFDerivAt_const p y))
  · exact pd_of i ((hasFDerivAt_const (𝕜 := ℝ) (B.y (X.cons u y)) p).prodMk (hasFDerivAt_id p))

include e

lemma mounted_pd {k} (hr : Root G s (B.y (X.cons u y), p) k) (i : Fin 3) :
    pd (.inr i) C.φ (y, p) = foot G s (B.y (X.cons u y), p) i ∧
    pd (.inl i) C.φ (y, p) =
      (B.J (X.cons u y)).tp.mv (cov G s p (B.y (X.cons u y))) i.succ := by
  have d (j) := pd_chain j (f := mount B u) (x := (y, p))
    (hr.smooth_φ.diff hr.one) ((mount_reg hB hx).diff le_top)
  change C.φ = fun q => φ G s (mount B u q) at e
  rw [e, d, d, (mountD hB hx i).1, (mountD hB hx i).2, mount]
  refine ⟨hr.dp i, ?_⟩
  rw [hr.phaseD, hr.cov_eq]
  change _ ⬝ᵥ 0 + _ = _
  rw [dotProduct_zero, zero_add, dotProduct_comm]; rfl

/-- Section-to-seam Jacobian at fixed seam momentum (transposed). -/
lemma mounted_hess (hr : Root G s (B.y (X.cons u y), p) ⊤) (i j : Fin 3) :
    C.hess (y, p) i j =
      fderiv ℝ (label G s p) (B.y (X.cons u y)) (col (B.J (X.cons u y)) i.succ) j := by
  have m := mount_reg (p := p) hB hx
  have g : pd (.inr j) C.φ =ᶠ[𝓝 (y, p)] fun q => foot G s (mount B u q) j := by
    filter_upwards [m.continuousAt.eventually hr.germ, in_chart hB hx] with q hq hd
    exact (mounted_pd hB hd e hq _).1
  have f : DifferentiableAt ℝ (foot G s) (mount B u (y, p)) := hr.smooth.diff le_top
  have reg : CAt ⊤ C.φ (y, p) := by
    rw [e]
    exact hr.smooth_φ.chain (x := (y, p)) (f := mount B u) m
  have d : DifferentiableAt ℝ (fun q => foot G s (mount B u q)) (y, p) := f.comp _ (m.diff le_top)
  unfold label
  rw [FIO.Chart.hess, pd_comm _ _ (reg.lower le_top), pd_congr _ g, pd_apply _ d,
    pd_chain _ f (m.diff le_top), (mountD hB hx i).1, fderiv_left (hr.smooth.diff le_top)]
  rfl

/-- Evaluate ray-coordinate volume on (velocity, section basis).
In cylinder coordinates: det J times a determinant with velocity in the first column.
In ray coordinates: velocity is axial, hence just its time component
times the mixed Hessian determinant. -/
lemma mounted_det (hr : Root G s (B.y (X.cons u y), p) ⊤) :
    (J G s p (B.y (X.cons u y))).det * (cap (B.J (X.cons u y)) (vel G s p (B.y (X.cons u y)))).det =
      vel G s p (B.y (X.cons u y)) 0 * (C.hess (y, p)).det := by
  rw [← hr.back_det, ← Mat.det_mm]
  let v := vel G s p (B.y (X.cons u y))
  let T := ((jac (back G s p) (B.y (X.cons u y))).mm (cap (B.J (X.cons u y)) v)).tp
  have t0 : T 0 = X.cons (v 0) 0 := by
    change col ((jac _ _).mm _) _ = _
    rw [mm_col, cap₀, hr.back_mv, hr.trans]
  have tc : (fun i j : Fin 3 => T i.succ j.succ) = (fun i j => C.hess (y, p) i j) := by
    ext i j
    change col ((jac _ _).mm _) _ _ = _
    rw [mm_col, cap₁, hr.back_mv, X.cons_succ, mounted_hess hB hx e hr]
  rw [← Mat.det_tp, det_row T (fun i => by rw [t0, X.cons_succ]; rfl), tc, t0]; rfl

omit hB hx in
lemma graph_identity {x : X 4} {ξ w : X 3} (hu : x 0 = u)
    (hx : Point B x (G (B.y x))) (hr : Root G s (B.y x, p) ⊤)
    (hj : 0 < (J G s p (B.y x)).det)
    (hf : foot G s (B.y x, p) = w)
    (ht : B.tangent x (tip G s (B.y x, p)) = ξ)
    (hn : ξ 0 < 0) :
    C.left (X.tail x, p) = (w, p) ∧
    C.right (X.tail x, p) = (X.tail x, ξ) ∧
    |(C.hess (X.tail x, p)).det| * mass G s p (B.y x) = B.flux x (ξ 0) := by
  obtain ⟨y, rfl⟩ : ∃ y, x = X.cons u y := ⟨X.tail x, by rw [← hu, X.cons_tail]⟩
  rw [X.tail_cons, ← hf]
  have d := mounted_pd hx.good hx.dom e hr
  refine ⟨Prod.ext (funext fun i => (d i).1) rfl, Prod.ext rfl (funext ?_), ?_⟩
  · intro i
    rw [← ht, hx.t_eq, ← hr.cov_eq]
    exact (d i).2
  have det := congrArg abs (mounted_det hx.good hx.dom e hr)
  -- normal component of velocity is a factor times section τ
  conv_lhs at det => rw [cap_det _ hx.reg, vel, hx.dU, hr.cov_eq, ← hx.tau, ht]
  simp only [abs_mul, abs_of_pos hj, abs_of_pos hr.future, abs_neg, abs_of_pos hx.pos,
    abs_of_neg hn] at det
  rw [mass, ← mul_div_assoc, div_eq_iff hj.ne', Box.flux, hx.vol]
  linear_combination - √|(G (B.y (X.cons u y))).det| * det

end Flux

/-! ## Phase derivative estimates on the section -/

variable {σ m : ℝ} {u : ℋ ℝ} {q : ℋ FIO.Phase}

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (E → F)} {v : ℋ E}

/-- Pay a doubled (positive part) exponent to treat the first derivative as free. -/
lemma soft_upgrade (gap : 2 * σ ≤ m)
    (hf : K.g.Sym ⊤ f v (fun _ => pitch K σ) 1)
    (low : ∀ i : ι, K.g.Dom (pd i f v) 1) :
    Soft K ⊤ m f v := by
  refine ⟨hf.val, hf.uc, ?_⟩
  intro w ne _ _
  match w with
  | [] => exact (ne rfl).elim
  | [i] =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      pds_cons, pds_nil]
    exact (low i).trans (by unfold pitch; dominance only)
  | i::j::w =>
    apply (hf.bound _ le_top).trans
    simp only [pitch, List.map_cons, List.map_const', List.prod_cons, List.prod_replicate, one_mul]
    dominance only [gap]

end

namespace Section
variable (h : Section R b B) (gap : 2 * σ ≤ m)
  (opt : (View.of K B.dom).Band 0 σ 0 B.J)
include h gap opt

section
variable (hk : R.Lift K)
include hk

-- tangential columns! no need for normal-normal derivatives in low bounds

lemma column (hx : Ev (x ∈ B.dom)) (j : Fin 3) :
    Soft K ⊤ m (pd j.succ B.y) x := by
  apply soft_upgrade gap
  · have q := ((band_posPart _ _).mp opt).set_sym (le_max_right ..) x hx
    simp only [Real.rpow_zero] at q
    exact .pi fun i => (q.apply i).apply j.succ
  exact fun i => hk.dom (h.col_pd hx j i)

lemma mount_pd (hx : Ev (X.cons u q.1 ∈ B.dom)) (i : Fin 3 ⊕ Fin 3) :
    Soft K ⊤ m (pd i (mount B u)) q := by
  have c : Slides K ⊤ m (fun v => X.cons u v.1) q :=
    ((Gauge.Drift.const u).prodMk (slides_id (K := K) (σ := m)).fst).clm
      (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  cases i with
  | inl i =>
    apply ((Soft.compose c (h.column gap opt hk hx i)).clm (.inl ℝ _ _)).congr
    evt [h.valid, hx] with h hx
    filter_upwards [in_chart h hx] with v hv
    exact (mountD h hv i).1
  | inr i =>
    have a : Soft K ⊤ m (fun _ => ((0 : X 4), axis (X 3) i)) q := ⟨.const _, .const _⟩
    apply a.congr
    evt [h.valid, hx] with h hx
    filter_upwards [in_chart h hx] with v hv
    exact (mountD h hv i).2

end

-- chain rule for composition of two maps with two free derivatives each

lemma phase_band (rich : Rich R K σ b) (hs : Ev (s ∈ b.I)) (hm : 0 < m)
    (D : View K FIO.Phase)
    (dom : ∀ q : ℋ FIO.Phase, D.has q → Optical b B (X.cons u q.1) ∧ K.Mag 0 q.2) :
    D.bare.Band 2 m 0 (B.phase b.g s u) := by
  apply band_two
  intro q hq
  obtain ⟨hx, hp⟩ := dom q hq
  have a : (mixed K b).has (mount B u q) := ⟨hx.core, hp⟩
  have reg : Ev (CAt ⊤ (φ b.g s) (mount B u q)) :=
    (h.root hs a.1 hp.lo.ne_zero).mono fun r => r.smooth_φ
  have r := (h.valid.and hx.dom).mono (fun a => mount_reg (p := q.2) a.1 a.2)
  have f := (rich.φ_band hs).widen (x' := m) (by linarith only [gap, hm])
  refine ⟨(r.and reg).mono (fun a => a.2.chain a.1),
    ((soft_band (mixed K b)).mp (f.lower (show 1 ≤ 2 by decide)) _ a).val, ?_⟩
  have soft := h.mount_pd gap opt (.of_le rich.r_le_k) (q := q) hx.dom
  have slides : Slides K ⊤ m (mount B u) q :=
    .of_pd_top (.of_ev r) fun i => (soft i).sym.mono (by dominance only [pitch_ne K m])
  have g := Soft.compose slides
    ((soft_band (mixed K b)).mp (f.fderiv_free (n := 1)) _ a)
  intro i
  apply (Soft.of_twin (g.twin.bilinear (soft i).twin (.id ℝ _))).congr
  evt [r, reg] with r f
  filter_upwards [(r.lower le_top).ev_nat (n := 1),
    r.continuousAt.eventually ((f.lower le_top).ev_nat (n := 1))] with v rv fv
  exact pd_chain i fv.diff1 rv.diff1

end Section
end

-- end internal

namespace Graph
open scoped EvRW

variable {P : FIO.Setup} {R : Scale} {σ : ℝ} {b : ℋ Slab} {B : ℋ Box}
variable {s u : ℋ ℝ} {x : ℋ (X 4)} {ξ : ℋ (X 3)} {z q : ℋ FIO.Phase}
variable (h : Graph P R σ b B s u)
include h

/-- Mixed derivative identities and flux at any landing. -/
public theorem mixed (hl : Landing P.K b B s z x ξ) (hu : Ev (x 0 = u)) :
    Ev (let q := (X.tail x, z.2)
        P.C.left q = z ∧
        P.C.right q = (X.tail x, ξ) ∧
        |(P.C.hess q).det| * mass b.g s z.2 (B.y x) = B.flux x (ξ 0)) := /-impl-/ by
  have H := h.chart
  evt [h.phase, hu, hl.lands, hl.output.neg, H.point hl.output.toOptical,
    H.root hl.time hl.output.core hl.input.ne,
    H.toShort.valid hl.time hl.output.core hl.input.ne,
    H.foot_endpt hl.time hl.when hl.input.near hl.input.ne] with e hu l hn a r v f
  rw [l.1] at f
  refine graph_identity e hu a r v.jac_pos f ?_ hn
  unfold tip; rw [f]; exact l.2

lemma reachable (hq : P.Collar q) :
    Room P.K b (B.y (X.cons u q.1) 0) ∧
    ∃ y ξ : ℋ (X 3), Landing P.K b B s (y, q.2) (X.cons u q.1) ξ := /-impl-/ by
  obtain ⟨q', hd, hb⟩ := hq
  obtain ⟨hr, y, ξ, hl⟩ := h.domain hd
  have c := (Close.self P.K q q').symm
  exact h.chart.perturb_mixed h.rich.r_le_k hl hr
    (((Close.rfl.cons c.fst).pair c.snd).tiny (by dominance only [hb, h.m_pos]))

/-- On the whole collar the phase generates the graph of landing. -/
public theorem landing (hq : P.Collar q) :
    Landing P.K b B s (P.C.left q) (X.cons u q.1) (P.C.right q).2 := /-impl-/ by
  obtain ⟨y, ξ, hl⟩ := (h.reachable hq).2
  have e := h.mixed hl (Ev.all rfl)
  simp only [X.tail_cons, Prod.mk.eta] at e
  evrw [e.mono (fun a => a.1), e.mono (fun a => a.2.1)]
  exact hl

public theorem room (hq : P.Collar q) : Room P.K b (B.y (X.cons u q.1) 0) := /-impl-/
  (h.reachable hq).1

lemma determinant (hq : P.Collar q) : P.K.Lo 0 (P.C.hess q).det := /-impl-/ by
  have hl := h.landing hq
  have e : Ev (|(P.C.hess q).det| * mass b.g s (P.C.left q).2 (B.y (X.cons u q.1)) =
      B.flux (X.cons u q.1) ((P.C.right q).2 0)) :=
    (h.mixed hl (Ev.all rfl)).mono (fun a => a.2.2)
  have hk := Scale.Lift.of_le h.rich.r_le_k
  have f := hk.mag (h.chart.flux_low hl.output.toOptical).1
  have m := h.chart.mass_mag h.seam h.rich.r_le_k hl.output.core hl.input.mag
  unfold Box.flux at f e
  dominance! only [e, m, f, hl.output.lo]

/-- All FIO geometry hypotheses verified (tile activity supplied separately).
In particular, the two twist conditions follow from Lipschitz landing estimates. -/
public theorem good (ha : ∀ t : ℋ P.C.Tile, Ev (t ∈ P.C.tiles) → ∃ q : ℋ FIO.Phase, P.At t q) :
    P.Good := /-impl-/ by
  let D : View P.K FIO.Phase := ⟨P.Collar, fun _ => 1⟩
  have band := h.chart.phase_band h.soft h.opt_band h.rich h.seam h.m_pos D
    (u := u) (fun q hq => ⟨(h.landing hq).output.toOptical, (h.landing hq).input.mag⟩)
  exact { h with
    active ht := ha _ ht
    bounded hq := by
      have l := h.landing hq
      have b := (h.opt_coord l.output.toOptical).dom.clm (X.tailL 3)
      exact .of_dom (b.prodMk l.input.mag.bd.dom)
    cube {q} hq := by
      have hx : Core b (X.cons s (P.C.left q).1) := ⟨h.seam, (h.landing hq).input.near⟩
      exact (h.cube.and (h.chart.zone hx)).mono (fun a => (a.1 _ a.2 : _))
    regular hq := by evrw [h.phase]; exact band.uc _ hq
    derivatives hq w := by
      evrw [h.phase]
      simpa only [zero_add, max_eq_left h.m_pos.le, mul_comm] using (band.jet w).bare_val _ hq
    det hq := h.determinant hq
    twist_left {q q'} hq hq' := by
      have c := Close.self P.K (P.C.left q) (P.C.left q')
      have out := (h.chart.lip h.rich.r_le_k (h.landing hq) (h.landing hq')).trans
        (c.pair .rfl).norm
      exact (Close.fst out).tail.pair c.snd
    twist_right {q q'} hq hq' := by
      have c := Close.self P.K (P.C.right q) (P.C.right q')
      have d : Close P.K ‖P.C.right q - P.C.right q'‖ (P.C.left q) (P.C.left q') :=
        (h.chart.lip_inv h.rich.r_le_k (h.landing hq) (h.landing hq')).trans
          ((Close.rfl.cons c.fst).pair c.snd).norm
      exact c.fst.pair d.snd }

end Graph

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam
