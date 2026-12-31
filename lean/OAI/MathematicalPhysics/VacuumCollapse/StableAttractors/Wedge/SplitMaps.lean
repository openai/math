module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitGood
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ComFits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ComFlip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.OffsetFits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.BoxBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Sound -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailFlat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Moving among canonical and other comoving charts

Geometry of the zone/active/under regions in each drum; transport of
anisotropic symbol estimates including cap changes and comoving labels.
For labels, an aligned derivative can be bought at the crude R/ρ price
without losing label caps: change variables in the partial, then use the
product rule; see `box_pds_plot`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology

namespace Drum
variable (D : Drum) (x : X 4)

@[simp]
theorem time_boxMap (z : X 4) : D.boxMap x z 0 = z 0 := /-impl-/
  time_com ..

@[simp]
theorem time_boxPt : D.boxPt x 0 = x 0 := /-impl-/
  time_uncom ..

@[simp]
theorem boxMap_boxPt : D.boxMap x (D.boxPt x) = x := /-impl-/
  com_uncom ..

end Drum

section TwoCap
variable (b : Cyl.Rates) (d R l : ℝ) (i : Fin 2)

@[simp]
theorem twoCap_zero : twoCap b d R l 0 = R := /-impl-/ by
  rfl

@[simp]
theorem twoCap_one : twoCap b d R l 1 = R := /-impl-/ by
  rfl

@[simp]
theorem twoCap_succ_succ : twoCap b d R l i.succ.succ = min (R/tVec b d i) l⁻¹ := /-impl-/ by
  simp [twoCap, X.cons]

end TwoCap

variable {G : Gauge} {S T : ℋ Slow} {x y : ℋ (X 4)}

namespace GoodSlow
open scoped Dominance EvRW
variable (h : GoodSlow G S)
include h

/-! ## Zone geometry -/

theorem sound : Ev S.toDrum.Sound := /-impl-/
  h.toTidy.sound

theorem zone : Ev (S.zone = S.cove S.tail) := /-impl-/
  h.radi.mono fun k ↦ congrArg _ k

theorem zone_axis : Ev (∀ t, S.axis t ∈ interior S.zone) := /-impl-/ by
  evt [h.zone, h.sound] with k s
  intro t
  rw [k]
  exact s.axis_interior_cove t s.tail_pos

theorem active_axis : Ev (∀ t, S.axis t ∈ S.active) := /-impl-/
  h.zone_axis.mono fun k t ↦ ⟨interior_subset (k t), by simp⟩

theorem under_axis : Ev (∀ t, S.axis t ∈ S.under) := /-impl-/
  h.zone_axis.mono fun k t ↦ ⟨interior_subset (k t), by simp⟩

theorem under : Ev (S.under = S.zone ∩ S.core) := /-impl-/ by
  evt [h.zone, h.sound] with k s
  ext x
  exact and_congr_right (fun hx ↦ (s.core_cove (k ▸ hx)).symm)

theorem active : Ev (S.active = S.band S.tail) := /-impl-/ by
  evt [h.zone, h.sound] with k s
  unfold Slow.active
  rw [k]
  ext x
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
    fun h ↦ ⟨s.strip_subset_cove h, h.2⟩⟩

theorem under_wedge : Ev (S.under ⊆ S.wedge) := /-impl-/ by
  evt [h.under, h.sound] with k s
  rw [k]
  exact inter_subset_right.trans s.core_subset_wedge

theorem active_wedge : Ev (S.active ⊆ S.wedge) := /-impl-/ by
  evt [h.active, h.sound] with k s
  rw [k]
  exact s.strip_subset_wedge

theorem active_pos : Ev (∀ x ∈ S.active ∩ S.punct, S.ρ x ∈ Ioc (0:ℝ) 1) := /-impl-/ by
  evt [h.active, h.sound] with k s
  rw [k]
  intro x hx
  exact Ioo_subset_Ioc_self (s.strip_ρ hx.1 hx.2)

theorem cover : Ev (S.wedge ∩ S.zone = S.under ∪ S.active) := /-impl-/ by
  evt [h.zone, h.sound, h.under_wedge, h.active_wedge] with k s a b
  refine Subset.antisymm ?_
    (union_subset (subset_inter a (fun _ h ↦ h.1)) (subset_inter b (fun _ h ↦ h.1)))
  rintro x ⟨hx, hz⟩
  rcases le_total (S.v x) (S.lo (S.θ x)) with u | u
  · exact .inl ⟨hz, u⟩
  · exact .inr ⟨hz, u, (s.wedge_on_cove
      (s.cove_mono (by linarith [s.tail_pos]) (k ▸ hz))).mp hx⟩

theorem segment_zone : Ev (∀ x ∈ S.zone, segment ℝ (S.axis (x 0)) x ⊆ S.zone) := /-impl-/ by
  evt [h.zone, h.sound] with k s
  rw [k]
  rintro x hx y ⟨a, b, ha, hb, e, he⟩
  obtain rfl : a = 1 - b := by linarith
  have rel : S.rel y = b • S.rel x := by
    ext i
    simp only [← he, Drum.rel, Pi.sub_apply, X.tail, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Drum.axis, X.cons, Fin.cons_succ]
    ring
  have size (i : Fin 3) : |S.rel y i| ≤ |S.rel x i| := by
    rw [rel, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hb]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  exact ⟨(Weights.rho_mono s.weights (fun i ↦ size i.succ)).trans hx.1, (size 0).trans hx.2⟩

theorem under_dense : Ev (S.under ⊆ closure (interior S.under)) := /-impl-/ by
  evt [h.sound, h.zone, h.under] with s k u
  rw [u, k]
  exact fun _ hx ↦ closure_mono (interior_mono inter_subset_left) (s.core_thick_punct hx)

theorem wedge_dense : Ev (S.wedge ⊆ closure (interior S.wedge)) := /-impl-/ by
  obtain ⟨δ, hδ⟩ := h.sturdy
  evt [hδ]
  rw [((hδ.hCones .wedge).lip hδ.pos).closure_interior]
  exact subset_closure

/-! ## Radius estimates and choice of box -/

private theorem rates {b : Cyl.Rates} (hb : Ev (S.b = b)) : ∀ i, αs b i ∈ Ioo 0 0.01 := /-impl-/ by
  have e : Ev (Weights b) := by
    evt [h.sound, hb] with s hb
    rw [← hb]
    exact s.weights
  exact Ev.const_iff.mp e

private theorem far_rho : G.Dom (1 : ℋ ℝ) (S.ρ x) ↔ G.Dom (1 : ℋ ℝ) ‖S.θ x‖ := /-impl-/ by
  obtain ⟨b, hb⟩ := h.fixed
  unfold Drum.ρ
  evrw [hb]
  exact Weights.one_dom_rho (h.rates hb)

theorem in_zone (hx : ¬ G.Dom (1 : ℋ ℝ) ‖S.rel x‖) : Ev (x ∈ interior S.zone) := /-impl-/ by
  have eq : Ev (‖S.rel x‖ = max |S.v x| ‖S.θ x‖) := .all (Drum.norm_rel ..)
  have hr : ¬ G.Dom (1 : ℋ ℝ) (S.ρ x) := by rw [h.far_rho]; dominance only [hx, eq]
  have pos := h.sound.mono (·.tail_pos)
  have hj : Ev (S.ρ x < S.tail) := by dominance only [hr, pos, h.tail]
  have hk : Ev (|S.v x| < S.tail) := by dominance only [hx, pos, h.tail, eq]
  evt [h.sound, h.zone, hj, hk] with s z j k
  rw [z]
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [s.ρ_reg.continuous.continuousAt.eventually (ge_mem_nhds j),
    S.v_reg.continuous.abs.continuousAt.eventually (ge_mem_nhds k)]
    with y hyr hyv
  exact ⟨hyr, le_trans hyv (le_mul_of_one_le_left s.tail_pos.le (by linarith only [s.width_pos]))⟩

theorem rho_le (hx : Ev (x ∈ S.zone)) : Ev (S.ρ x ≤ 1) := /-impl-/ by
  evt [h.zone, h.sound, hx] with k s hx
  rw [k] at hx
  exact hx.1.trans s.tail_lt_one.le

theorem v_dom (hx : Ev (x ∈ S.active)) : G.Dom (S.v x) (S.ρ x) := /-impl-/ by
  apply h.toTidy.strip_v
  evt [h.active, hx] with e hx
  rw [e] at hx
  exact hx

theorem rho_large (hx : Ev (x ∈ S.active)) (hfar : G.Dom (1 : ℋ ℝ) ‖S.rel x‖) :
    G.Dom (1 : ℋ ℝ) (S.ρ x) := /-impl-/ by
  by_contra hlo
  have k := mt h.far_rho.mpr hlo
  dominance only [hlo, k, h.v_dom hx, hfar,
    show Ev (‖S.rel x‖ = max |S.v x| ‖S.θ x‖) from .all (Drum.norm_rel ..)]

private theorem com_eq (c : ℋ ℝ) (x : ℋ (X 4)) :
    Ev (S.ρ (com S.o S.b c x) =
      depth S.b c (x 0) * rho S.b (X.tail (X.tail x))) := /-impl-/ by
  evt [h.sound] with s
  rw [Drum.ρ, Drum.θ, Drum.rel, tail_com, add_sub_cancel_left, tail_dil]
  exact Weights.rho_adil s.weights (depth_pos ..).le

theorem com_rho (c : ℋ ℝ) (hx : G.Dom (X.tail x) 1) :
    G.Dom (S.ρ (com S.o S.b c x)) (depth S.b c (x 0)) := /-impl-/ by
  obtain ⟨b, hb⟩ := h.fixed
  have a : G.Dom (rho S.b (X.tail (X.tail x))) 1 := by
    evrw [hb]
    exact (Weights.rho_dom_one (h.rates hb)).mpr hx.tail
  dominance only [a, h.com_eq c x]

theorem com_unit (c : ℋ ℝ) (hx : G.Dom (1 : ℋ ℝ) ‖X.tail (X.tail x)‖) :
    G.Dom (depth S.b c (x 0)) (S.ρ (com S.o S.b c x)) := /-impl-/ by
  obtain ⟨b, hb⟩ := h.fixed
  have a : G.Dom (1 : ℋ ℝ) (rho S.b (X.tail (X.tail x))) := by
    evrw [hb]
    exact (Weights.one_dom_rho (h.rates hb)).mpr hx
  dominance only [a, h.com_eq c x]

private theorem wid_pos (x : ℋ (X 4)) : Ev (0 < S.wid x) := /-impl-/
  h.pos.mono fun k ↦ k _ _

section
variable (hx : Ev (x ∈ S.active ∩ S.punct))
include hx

theorem rho_pos : Ev (0 < S.ρ x) := /-impl-/ by
  evt [h.active_pos, hx] with k hx
  exact (k x hx).1

theorem offset : Ev (depth S.b (S.offset x) (x 0) = S.ρ x) := /-impl-/ by
  evt [h.sound, h.rho_pos hx] with s k
  exact s.depth_shift k _

theorem box : G.Dom (X.tail (S.boxPt x)) 1 := /-impl-/
  (Drum.box_bounds h.sound h.fixed (h.offset hx) (h.v_dom (hx.mono (·.1)))).1

theorem box_unit : G.Dom (1 : ℋ ℝ) ‖X.tail (X.tail (S.boxPt x))‖ := /-impl-/
  (Drum.box_bounds h.sound h.fixed (h.offset hx) (h.v_dom (hx.mono (·.1)))).2

/-! ## Cap estimates -/

private theorem raw : Ev (0 < S.ρ x) ∧ Ev (S.ρ x ≤ 1) ∧ Ev (1 ≤ S.R) ∧ Ev (0 < S.R) := /-impl-/
  ⟨h.rho_pos hx, h.rho_le (hx.mono (·.1.1)), h.one_le, h.one_le.mono (zero_lt_one.trans_le ·)⟩

private theorem caps (i : Fin 4) :
    G.Dom S.R (S.cap x i) ∧ G.Dom (S.cap x i) (S.R / Real.sqrt (S.ρ x)) ∧
      G.Dom (S.cap x i) (S.wid x)⁻¹ ∧
      G.Dom (1 : ℋ ℝ) (S.cost x i) ∧
      G.Dom (S.cap x i * S.cost x i) (S.R / S.ρ x) := /-impl-/ by
  have hw : G.Dom (S.R * S.wid x) 1 := h.small _ _
  obtain ⟨b, hb⟩ := h.fixed
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
  · simp only [Slow.cap, twoCap_zero, Drum.cost, X.cons, Fin.cons_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dominance only [h.raw hx, hw, h.wid_pos x]
  · simp only [Slow.cap, Fin.succ_zero_eq_one, twoCap_one, Drum.cost, X.cons, Fin.cons_one, wt_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dominance only [h.raw hx, hw, h.wid_pos x]
  simp only [Slow.cap, twoCap_succ_succ, tVec, Drum.cost, X.cons, Fin.cons_succ, wt_succ]
  evrw [hb]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    dominance +defeq only [h.raw hx, hw, h.wid_pos x, (h.rates hb k).1, (h.rates hb k).2]

theorem cap_lo (i : Fin 4) : G.Dom S.R (S.cap x i) := /-impl-/
  (h.caps hx i).1

theorem cap_hi (i : Fin 4) : G.Dom (S.cap x i) (S.R / Real.sqrt (S.ρ x)) := /-impl-/
  (h.caps hx i).2.1

theorem cap_stripe (i : Fin 4) : G.Dom (S.cap x i) (S.wid x)⁻¹ := /-impl-/
  (h.caps hx i).2.2.1

private theorem cap_raise
    {d l R : ℋ ℝ} (hd : Ev (0 < d)) (hsmall : G.Dom d (S.ρ x))
    (hl : Ev (0 < l)) (hl' : G.Dom l (S.wid x)) (hp : Ev (0 < R)) (hr : G.Dom S.R R)
    (i : Fin 4) : G.Dom (S.cap x i) (twoCap S.b d R l i) := /-impl-/ by
  refine Fin.cases hr (fun j ↦ Fin.cases hr (fun k ↦ ?_) j) i
  obtain ⟨b, hb⟩ := h.fixed
  simp only [Slow.cap, twoCap_succ_succ, tVec]
  evrw [hb]
  dominance +defeq only [h.raw hx, h.wid_pos x, (h.rates hb k).2, hd, hsmall, hl, hl', hp, hr]

theorem cap_change
    {d l : ℋ ℝ} (hd : Ev (0 < d)) (hsmall : G.Dom d (S.ρ x))
    (hl : Ev (0 < l)) (hl' : G.Dom l (S.wid x)) (i : Fin 4) :
    G.Dom (S.cap x i) (twoCap S.b d S.R l i) := /-impl-/
  h.cap_raise hx hd hsmall hl hl' (h.raw hx).2.2.2 (by dominance only) i

theorem cost_lo (i : Fin 4) : G.Dom (1 : ℋ ℝ) (S.cost x i) := /-impl-/
  (h.caps hx i).2.2.2.1

theorem cost_hi (i : Fin 4) : G.Dom (S.cost x i) (S.ρ x)⁻¹ := /-impl-/ by
  dominance only [h.caps hx i, h.raw hx]

end

theorem le (ht : GoodSlow G T) (hs : Ev (S.toDrum = T.toDrum))
    (hr : G.Dom S.R T.R)
    (hl : ∀ x : ℋ (X 4), Ev (x ∈ S.active ∩ S.punct) → G.Dom (T.wid x) (S.wid x)) :
    SlowLE G S T := /-impl-/ by
  refine ⟨hs, ?_, hr, ?_⟩
  · evt [hs, h.radi, ht.radi] with k a b
    rw [a, b, k]
  intro x hx i
  unfold Slow.cap
  evrw [← hs]
  exact h.cap_raise hx (h.rho_pos hx) (by dominance only) (ht.wid_pos x)
    (hl x hx) (ht.one_le.mono (zero_lt_one.trans_le ·)) hr i

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : ℋ ℝ} {k : ℕ∞}

/-! ## Symbol transfers -/

variable {a : ℕ} {pc p : ℋ (X a)} {M : Mask (Fin a)}

variable (hx : Ev (x ∈ S.active ∩ S.punct))
include hx

-- begin internal

private theorem comFits :
    G.Fits k (S.boxMap x) (S.boxPt x) (fun _ ↦ S.R) (fun i ↦ S.R * S.cost x i) := by
  -- com fits from unit to natural aligned prices; raise both sides by R.
  obtain ⟨b, hb⟩ := h.fixed
  have u := com_fits S.o b (S.offset x) (x := S.boxPt x) (fun i ↦ (h.box hx).coord i)
  evrw [← hb] at u
  simp only [Drum.time_boxPt] at u
  evrw [h.offset hx] at u
  change G.Fits ⊤ (S.boxMap x) _ 1 (S.cost x) at u
  refine ⟨u.uc.lower le_top, fun w i hn _ _ ↦ ?_⟩
  have bnd := u.bound w i hn le_top
  have hw : 1 ≤ w.length := List.length_pos_iff.mpr hn
  simp only [Pi.one_def, List.map_const', List.prod_replicate, one_pow] at bnd ⊢
  dominance only [bnd, hw, h.one_le]

omit h hx in
private theorem pull {c d : ℋ (Fin 4 → ℝ)} {φ : ℋ (X 4 → X 4)}
    {g : ℋ (X a × X 4 → E)}
    (hf : G.Sym k g (p, x) (Sum.elim pc c) A M.left)
    (hφ : G.Fits k φ y d c) (e : Ev (φ y = x)) :
    G.Sym k (fun z : X a × X 4 ↦ g (z.1, φ z.2)) (p, y)
      (Sum.elim pc d) A M.left := by
  evrw [← e] at hf
  exact hf.fiber (g := fun z ↦ φ z.2) (hφ.comp (f := Prod.snd) .snd_proj)

omit h hx in
private theorem dummy {f : ℋ (X 4 → E)} {c : ℋ (Fin 4 → ℝ)} :
    G.Sym k (fun z : X 0 × X 4 ↦ f z.2) (0, x) (Sum.elim 0 c) A
      (⊤ : Mask (Fin 0)).left ↔ G.Sym k f x c A := by
  exact ⟨fun hf => hf.comp (f := fun y ↦ (0, y)) (.prodMk (.const _) .id),
    fun hf => hf.comp (f := Prod.snd) .snd_proj⟩

-- end internal

/-- Aligned symbol at anisotropic costs → plain cap in canonical comoving chart. -/
theorem to_box_plot {f : ℋ (X a → X 4 → E)}
    (hf : G.Sym k (Function.uncurry f) (p, x)
      (Sum.elim pc fun i ↦ S.R * S.cost x i) A M.left) :
    G.Sym k (fun z : X a × X 4 ↦ f z.1 (S.boxMap x z.2)) (p, S.boxPt x)
      (Sum.elim pc fun _ ↦ S.R) A M.left := /-impl-/
  pull hf (h.comFits hx) (.all (Drum.boxMap_boxPt ..))

theorem to_box {f : ℋ (X 4 → E)}
    (hf : G.Sym k f x (fun i ↦ S.R * S.cost x i) A) :
    G.Sym k (f ∘ S.boxMap x) (S.boxPt x) (fun _ ↦ S.R) A := /-impl-/
  dummy.mp (h.to_box_plot hx (f := fun _ ↦ f) (dummy.mpr hf))

/-- Canonical shell to any shell of at most comparable depth, no change of caps. -/
theorem box_change_plot {f : ℋ (X a → X 4 → E)}
    (hf : G.Sym k (fun z : X a × X 4 ↦ f z.1 (S.boxMap x z.2)) (p, S.boxPt x)
      (Sum.elim pc (S.cap x)) A M.left)
    {c : ℋ ℝ} (hc : Ev (com S.o S.b c y = x))
    (hd : G.Dom (depth S.b c (y 0)) (S.ρ x)) :
    G.Sym k (fun z : X a × X 4 ↦ f z.1 (com S.o S.b c z.2)) (p, y)
      (Sum.elim pc (S.cap x)) A M.left := /-impl-/ by
  have e : Ev (uncom S.o S.b (S.offset x) (com S.o S.b c y) = S.boxPt x) := by
    evt [hc]; rw [hc]; rfl
  have le : G.Dom (depth S.b c (y 0)) (depth S.b (S.offset x) (y 0)) :=
    hd.congr_right (by
      evt [hc, h.offset hx] with k q
      rw [← q, ← k, time_com])
  have fit : G.Fits k (uncom S.o S.b (S.offset x) ∘ com S.o S.b c) y (S.cap x) (S.cap x) := by
    obtain ⟨b, hb⟩ := h.fixed
    evrw [hb] at le
    evrw [hb]
    exact uncom_com_fits (fun j ↦ Ioc_subset_Icc_self (Weights.wt_mem (h.rates hb) j)) le
  simpa only [Function.comp_apply, Drum.boxMap, com_uncom] using pull hf fit e

theorem box_change {f : ℋ (X 4 → E)}
    (hf : G.Sym k (f ∘ S.boxMap x) (S.boxPt x) (S.cap x) A)
    {c : ℋ ℝ} (hc : Ev (com S.o S.b c y = x))
    (hd : G.Dom (depth S.b c (y 0)) (S.ρ x)) :
    G.Sym k (f ∘ com S.o S.b c) y (S.cap x) A := /-impl-/
  dummy.mp (h.box_change_plot hx (f := fun _ ↦ f) (dummy.mpr hf) hc hd)

/-- An aligned derivative costs `R/ρ` *in* the label symbol class. -/
theorem box_pds_plot {f : ℋ (X a → X 4 → E)}
    (hf : G.Sym ⊤ (fun z : X a × X 4 ↦ f z.1 (S.boxMap x z.2)) (p, S.boxPt x)
      (Sum.elim pc (S.cap x)) A M.left) (l : List (Fin 4)) :
    G.Sym ⊤ (fun z : X a × X 4 ↦ pds l (f z.1) (S.boxMap x z.2)) (p, S.boxPt x)
      (Sum.elim pc (S.cap x)) (A * (S.R / S.ρ x)^l.length) M.left := /-impl-/ by
  refine com_flip.cross_row (f := f) (β := S.cost x) hf ?_ ?_ l le_top
  · intro i j
    have hc (j : Fin 4) : G.Dom (1 : ℋ ℝ) (S.cap x j) := by
      dominance only [h.cap_lo hx j, h.one_le]
    refine (sym_pd_uncom (o := S.o) (c := S.offset x) h.fixed (h.box hx)
      hc (h.cost_lo hx) ?_ i j).comp (x := (p, S.boxPt x)) (f := Prod.snd) .snd_proj
    intro r
    simp only [Drum.time_boxPt]
    evrw [h.offset hx]
    simp only [Drum.cost, X.cons, Fin.cons_succ]
    exact .refl
  · intro i
    dominance only [h.caps hx i]

theorem box_pds {f : ℋ (X 4 → E)}
    (hf : G.Sym ⊤ (f ∘ S.boxMap x) (S.boxPt x) (S.cap x) A)
    (l : List (Fin 4)) :
    G.Sym ⊤ (pds l f ∘ S.boxMap x) (S.boxPt x)
      (S.cap x) (A * (S.R / S.ρ x)^l.length) := /-impl-/
  dummy.mp (h.box_pds_plot hx (f := fun _ ↦ f) (dummy.mpr hf) l)

-- begin internal
-- Apply box_pds to each centered label. This already bounds its aligned
-- derivatives at x (just evaluate, no more label derivatives).

private theorem backFits :
    G.Fits k (uncom S.o S.b (S.offset x)) x (fun _ ↦ S.R / S.ρ x) (S.cap x) := by
  refine Gauge.Fits.of_inv fun i => ?_
  let g : ℋ (X 4 → ℝ) := fun y => uncom S.o S.b (S.offset x) y i
  have hf : G.Sym ⊤ ((fun y => g y - g x) ∘ S.boxMap x) (S.boxPt x) (S.cap x)
      (S.cap x i)⁻¹ := by
    simp only [Function.comp_def, g, Drum.boxMap, uncom_com]
    refine (Gauge.Drift.coord_self (x := S.boxPt x) i ?_).center
    dominance only [h.cap_lo hx i, h.one_le]
  have s : G.Sym k (fun y => g y - g x) x (fun _ => S.R / S.ρ x) (S.cap x i)⁻¹ := by
    refine ⟨UCAt.of_ev ?_, fun w _ _ => ?_⟩
    · apply Ev.all
      exact (contDiffAt_pi.mp ((uncom_reg _ _ _ _).lower le_top) i).sub contDiffAt_const
    · simpa using (h.box_pds hx hf w).val
  simpa only [sub_add_cancel] using! s.drift.add (.const (g x))

-- end internal

/-- Pure comoving symbol → aligned at crude cost. -/
theorem of_box_plot {f : ℋ (X a → X 4 → E)}
    (hf : G.Sym k (fun z : X a × X 4 ↦ f z.1 (S.boxMap x z.2)) (p, S.boxPt x)
      (Sum.elim pc (S.cap x)) A M.left) :
    G.Sym k (Function.uncurry f) (p, x)
      (Sum.elim pc fun _ ↦ S.R / S.ρ x) A M.left := /-impl-/ by
  simpa only [Drum.boxMap, com_uncom] using! pull hf (h.backFits hx) (.all rfl)

theorem of_box {f : ℋ (X 4 → E)}
    (hf : G.Sym k (f ∘ S.boxMap x) (S.boxPt x) (S.cap x) A) :
    G.Sym k f x (fun _ ↦ S.R / S.ρ x) A := /-impl-/
  dummy.mp (h.of_box_plot hx (f := fun _ ↦ f) (dummy.mpr hf))

end GoodSlow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
