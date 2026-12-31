module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Thermal
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Ball


open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.RN
open VX Set Hall Kit Zone Finish
open scoped FastNormed FastVector FastPacket

/-! ## Reading the currents of a solve -/

/-- Vorticity seed for a solve on an interval. -/
structure Seed (I : Set ℝ) (l : Wind) : Prop where
  good : Good l
  closed (t) : coordDivergence (l t) = 0
  quiet : HasDtR l 0 I

def fixed (u : R3 → R3) : Wind := fun _ => u

variable [Hall]

lemma opening : sched.a ∈ sched.I := left_mem_Icc.mpr model.ab

lemma Seed.seal {u} (h : Entry.Seal c u) (I) :
    Seed I (fixed u) :=
  ⟨.of_contDiff h.smooth, fun _ => h.div, .const _ _⟩

omit [Hall] in
lemma origin {a} {m : Wind} (ha : m a = 0) (l : Wind) :
    (l + rot m) a = l a := by
  rw [Pi.add_apply, rot, ha, curl_op.zero, add_zero]

/-- The current of a vorticity evolution may include a gauge;
it disappears upon taking curl. -/
lemma Seed.grow {I : Set ℝ} {l m m' q j e : Wind}
    (h : Seed I l) (hi : I.OrdConnected)
    (hm : Good m) (hm' : Good m') (hd : HasDtR m m' I)
    (hr : Role c (l + rot m))
    (hq : Good q)
    (he : Good e) (hs : c.wall.In 1 e) (hc : Cheap e (error p))
    (halg : EqOn (m' - p.ν • gauge q) (j + e) I) :
    Evolves c I (l + rot m) j := by
  refine ⟨hr, fun t => ?_, e, he, hs, hc, ?_⟩
  · funext x
    rw [Pi.add_apply, coordDivergence_op.add_pi (h.good.diff ..) (hm.rot.diff ..),
      h.closed, rot, coordDivergence_curl ((hm.smooth t).contDiffAt.of_le (by decide))]
    exact add_zero _
  refine (h.quiet.add (HasDtR.rot hd hm hm' hi)).congr (eqOn_refl ..) ?_
  rw [zero_add, ← sub_zero (rot m'), ← gauge_rot hq, ← hm'.rot_sub
    ((gauge_good hq).const_smul _)]
  exact fun _ ht => congrArg curl (halg ht).symm

variable [Kit]

/-! ## What the nonlinear solve will provide -/

/-- An approximate base able to host further solves. -/
structure Host (X η : Wind) : Prop extends Base sched c f W loads.A X η where
  pos : X sched.a = reg.X
  init : η sched.a = reg.ξ
  spot : Spot 300 (mark 6) X (W ^ 600)⁻¹
  delta : Paid plain 300 (mark 6) rim (η - η₀) (W ^ 800)⁻¹

lemma vorticity_cost {s} {η}
    (hd : Paid plain 300 s rim (η - η₀) (W ^ 800)⁻¹) :
    Paid plain 300 s rim η (p.a 891) :=
  ((hd.add ((launch s).base.level 300)).congr
    (sub_add_cancel ..).symm).weaken (by spend [])

/-! ## The nonlinear solve -/

namespace Nonlinear

abbrev ξ := fixed reg.ξ
abbrev shift := fixed reg.d

/-- Prospective frozen density.

The trajectory equation will imply density is almost frozen on
the interior of the wall, to be used in validation. But the
solver itself just takes this density multiplier. It doesn't
depend on the trajectory state, so we can afford Lipschitz
costs even for the *differentiated* multiplier. To give
the field a favorable soft-ball estimate we take 1 before the
opening and apply `step`. -/
def ice : Scalar :=
  1 + step sched.a (density (Y + shift) - 1)

def point (z) := Y + F ⊡ z
def fluid (q) := ξ + rot q

-- Reactor defects. We use `kick` (Euler) and `chill`
-- (label componentwise heat) as leading terms; `J` and
-- `K` are what is left to pay.
def J (z q) := turn (point z) (fluid q) z
def K (z q) := tax (point z) ice q - burn (point z) ice ξ

abbrev R : Reactor :=
  ⟨rich, 300, 299, (W ^ 650)⁻¹, (W ^ 850)⁻¹ * p.V⁻¹,
    ⟨by decide, by decide⟩, by decide, by spend [], by spend []⟩

/-! ## Data and ice -/

lemma seed : Seed sched.I ξ := .seal core.sealed _

lemma shift_cost : Paid rich 300 (mark 2) rim shift (W ^ 1000)⁻¹ :=
  (Paid.ofPlus (core.d.slot chart from_entry) (.basic core.compact)).level 300

lemma diff_cost : Paid plain 300 (mark 2) rim (ξ - η₀) (W ^ 1000)⁻¹ :=
  (register_cost core.close (core.sealed.compact.sub model.launch_kept)).level 300

lemma ice_cost : Paid plain 300 (mark 2) free (ice - 1) (W ^ 990)⁻¹ := by
  have h : Spot 300 (mark 2) (Y + shift) (W ^ 1000)⁻¹ :=
    .of_offset (shift_cost.widen.congr (add_sub_cancel_left ..)) (by spend []) (mark_gap 2 3)
  rw [ice, add_sub_cancel_left]
  exact ((h.density_close le_rfl).step sched.a).weaken (by spend [])

lemma good_ice : Good ice := sub_add_cancel ice 1 ▸ ice_cost.good.add (.const _)

variable {s s' : Pass} {z q z' q' : Wind}

lemma pack {X} (hs : mark 2 ≤ s) (h : Spot 300 s X (W ^ 600)⁻¹) :
    Basin 300 s X ice :=
  ⟨h, (((ice_cost.slot hs).sub (h.reference.density_close hs)).congr
    (sub_sub_sub_cancel_right ..).symm).weaken (by spend [])⟩

lemma frozen (hs : mark 2 ≤ s) :
    Paid plain 300 s rim (ice • ξ - η₀) (W ^ 900)⁻¹ := by
  have hu := vorticity_cost (diff_cost.weaken (by spend []))
  have he := ((ice_cost.smul hu).add diff_cost).slot hs
  rw [sub_smul, one_smul, sub_add_sub_cancel] at he
  exact he.weaken (by spend [])

/-! ## Defect costs on the state set -/

lemma dock (h : R.State s z q 1) (hs : mark 2 ≤ s) (gap : Gap s s') :
    Basin 300 s (point z) ice := by
  refine pack hs (.of_offset ?_ (by spend []) gap)
  rw [point, add_sub_cancel_left]
  exact (((matrix s).level 300).act h.z_one).weaken (by spend [])

lemma change_cost (h : R.State s z q 1) (hs : mark 2 ≤ s) :
    Paid plain 300 s rim (fluid q - η₀) (W ^ 800)⁻¹ := by
  rw [fluid, add_sub_right_comm]
  exact ((diff_cost.slot hs).add h.q_one.rot).weaken (by spend [])

lemma start_source : R.Source (mark 5) (J 0 0) (K 0 0) 1 := by
  have gap := mark_gap 2 5
  have hy := pack le_rfl (.nominal (by spend []) (by spend []) (by decide))
  rw [J, K, point, act_zero, add_zero, fluid, rot_zero, add_zero,
    tax_zero model.moves good_ice, zero_sub]
  exact ⟨(turn_zero diff_cost.widen gap (by decide) gap.le).weaken (by spend []),
    (hy.mild (frozen le_rfl) gap).neg.weaken (by spend [])⟩

lemma lip : R.Lipschitz (mark 5) J K := by
  intro s s' hs₅ gap τ z q z' q' ht h h' diff
  have hs := (mark_le 2 5).trans hs₅
  have hx := dock h hs gap
  have hx' := dock h' hs gap
  have e : point z - point z' = F ⊡ (z - z') := by
    rw [point, point, add_sub_add_left_eq_sub, act_sub]
  constructor
  · have d : fluid q - fluid q' = rot (q - q') := by
      rw [fluid, fluid, add_sub_add_left_eq_sub, h.q.good.rot_sub h'.q.good]
    have hz := turn_lip hx.spot hx'.spot h.z.good h'.z.good e diff.z
      (change_cost h hs).widen (change_cost h' hs).widen
      (diff.q.rot.congr d).widen gap (by decide) (hs.trans gap.le)
    exact hz.weaken (by spend [ht])
  · have hl := (((matrix s).level 300).act diff.z).congr e
    have hq := hx.tax_cost diff.q gap
    have hc := hx.tax_change hx' hl h'.q_one gap
    have hb := hx.mild_lip hx' hl (frozen hs) gap
    refine (((hq.add hc).sub hb).congr ?_).weaken (by spend [ht])
    rw [tax_sub hx.spot.moves good_ice h.q.good h'.q.good, sub_add_sub_cancel]
    exact sub_sub_sub_comm ..

/-! ## Result of iteration -/

abbrev Solved (z q ez eq : Wind) :=
  R.Solved (mark 6) sched.a shift J K z q ez eq 1 (p.x 1.122)⁻¹

lemma exists_solved : ∃ z q ez eq, Solved z q ez eq :=
  R.run opening (mark_space 5 6)
    ((shift_cost.slot (mark_le 2 5)).widen.weaken (by spend [])) start_source lip

variable {ez eq : Wind} (h : Solved z q ez eq)
include h

lemma spot : Spot 300 (mark 6) (point z) (W ^ 600)⁻¹ :=
  (dock h.state (mark_le 2 6) (mark_gap 6 7)).spot

lemma delta : Paid plain 300 (mark 6) rim (fluid q - η₀) (W ^ 800)⁻¹ :=
  change_cost h.state (mark_le 2 6)

lemma fixtures : Fixtures c f W (point z) := by
  have hs := spot h
  exact ⟨hs.moves, hs.offset.wall,
    fun t => (hs.offset.jet_one t).weaken (by unfold discount; spend []),
    hs.offset.cheap (by unfold budget; spend [])⟩

lemma left : point z sched.a = (Y + shift) sched.a := by
  rw [point]
  funext x
  change _ + fderiv ℝ (f.Y₀ sched.a) x (z sched.a x) = _
  rw [h.left_z, model.initial, fderiv_id]
  rfl

lemma given : point z sched.a = reg.X := by
  rw [left h, Pi.add_apply, Y, model.initial]
  rfl

/-! ## Trajectories -/

lemma trajectories : Trajectories sched c (point z)
    (velocity sched (point z) (fluid q) loads.A) := by
  let v := velocity sched (point z) (fluid q) loads.A
  let z' := kick z + J z q + ez
  have gz := h.state.z.good
  refine ⟨Ydot + (dx Ydot ⊡ z + F ⊡ z'),
    model.good_t.add ((model.good_t.dx.act gz).add (model.moves.good.dx.act h.good_z)),
    model.motion.add ?_, ?_⟩
  · intro x
    have hy := model.motionF x
    have hz := h.dt_z (.const _ _) x
    exact ⟨hy.cont.clm_apply hz.cont, fun t ht => (hy.deriv t ht).clm_apply (hz.deriv t ht)⟩
  -- Now check that the trajectory equation on the interior
  -- only misses by F times final reactor error `ez`.
  have he := (((matrix (mark 6)).level 300).act h.error.z).cheap
    (B := error p) (by unfold error; spend [])
  intro t x hx
  refine (he t x trivial).congr ?_
  apply Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx)
  intro y hy
  let u := v - Ydot - dx Ydot ⊡ z
  have e : z' = taper • (invT F ⊡ u) + ez := by
    rw [show z' = kick z + (taper • (invT F ⊡ u) - kick z) + ez from rfl, add_sub_cancel]
  rw [e, act_add]
  have r : (F ⊡ (taper • (invT F ⊡ u))) t y = u t y := by
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [act, Pi.smul_apply', Pi.smul_apply', taper, Wall.taper_one wall_pos t hy.le, one_smul]
    exact congrFun (congrFun (right_image u) t) y
  change Ydot t y + ((dx Ydot ⊡ z) t y + (_ + _)) - v t y = _
  rw [r]
  simp only [u, Pi.sub_apply]
  abel

/-! ## Heat current -/

lemma ice_eq {t} (ht : t ∈ sched.I) :
    ice t = density (point z) sched.a := by
  rw [ice, Pi.add_apply, step_eq _ ht.1]
  funext x
  change 1 + ((fderiv ℝ ((Y + shift) sched.a) x).det⁻¹ - 1) = _
  rw [add_sub_cancel, ← left h]
  rfl

omit h [Hall] [Kit] in
lemma tension_eq {ρ σ : Scalar} {t} (e : ρ t = σ t) (X u) :
    tension X ρ u t = tension X σ u t := by
  have eb : body X ρ u t = body X σ u t := by
    rw [body, body, Pi.smul_apply', Pi.smul_apply', e]
  funext x
  simp only [tension, act, curlFrame, Finset.sum_apply, wedge, dx, eb]

lemma ice_burn (u) :
    EqOn (-burn (point z) ice u) (flux sched (point z) u loads.A) sched.I := by
  intro t ht
  rw [flux, burn, Pi.neg_apply, Pi.neg_apply, Pi.smul_apply', Pi.smul_apply',
    tension_eq (t := t) (σ := fun _ => density (point z) sched.a) (ice_eq h ht)]

lemma evolves : Evolves c sched.I (fluid q) (flux sched (point z) (fluid q) loads.A) := by
  have hv := vorticity_cost (delta h)
  have hq := h.state.q.good
  have he := h.error.q.order (show 299 ≤ R.j from le_rfl)
  refine seed.grow ordConnected_Icc hq h.good_q h.dt_q (hv.role (by spend [])) hq he.good
    (he.inside.relax wall_pos (mark 6).ok.2) (he.cheap (by unfold error; spend [])) ?_
  have e : f.chill p q + K z q + eq - p.ν • gauge q =
      - burn (point z) ice (fluid q) + eq := by
    rw [K, tax, fluid, burn_add (spot h).moves good_ice seed.good hq.rot]
    abel
  rw [e]
  exact fun _ ht => congrArg (· + _) (ice_burn h _ ht)

lemma host : Host (point z) (fluid q) :=
  ⟨⟨fixtures h,
      fun t x => ((delta h).val t x).trans (by unfold discount; spend []),
      trajectories h, evolves h⟩,
    given h, origin h.left_q _, spot h, delta h⟩

end Nonlinear

/-- Nonlinear solve with costs and equations for tangent solves. -/
theorem start : ∃ X η, Host X η := by
  obtain ⟨_, _, _, _, h⟩ := Nonlinear.exists_solved
  exact ⟨_, _, Nonlinear.host h⟩

end PressureFeedback.ChamberPackets.RN

end

end OAI.MathematicalPhysics.NavierStokes
