module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.StageOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Slot bounds and transport weights

Jet estimates for the pointwise symbol and transport formulas,
pointwise in a joint parameter and space cell.

* Reduction of synthetic linear estimates (`Rates`, `Sails`) to the
  two lower-order coefficients.
* Reading weights (`RideCell`) for ray transport.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra _root_.Matrix _root_.Filter _root_.Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "D" => Mat 10 10
local notation "N" => V 3

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {I : Type} [TopologicalSpace I]
  {b : Budget} {K : Hy (Set I)} {t : Hy I}
  {l α A : Hy ℝ} {p : Hy P} {z : Hy X}

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : Hy E}

lemma Cell.const {v : Hy F} (hv : ‖v‖ ≲[b] A) :
    Cell b l A (fun _ _ => v) p z :=
  AllJetAt.const hv

lemma Cell.post {g : Hy (P → X → E)} {v : Hy (E → F)}
    (hg : Cell b l 1 g p z) (hv : AllJetAt b A v (g p z)) :
    Cell b l A (fun q y => v (g q y)) p z :=
  hg.comp_left (hv.congr_point (.of_forall (by simp)))

lemma Cell.inv {g : Hy (P → X → ℝ)}
    (hg : Cell b l A g p z) (hn : Ev (g p z ≠ 0)) (hl : A ≲[b] g p z) :
    Cell b l A⁻¹ (fun q y => (g q y)⁻¹) p z := by
  have h : Ev (g p (z+l • 0) ≠ 0) := by simpa
  have e : A ≐[b] g p (z+l • 0) := by simpa using (show A ≐[b] g p z from
    ⟨hl,by ugrow [hg.val]⟩)
  pjet [hg,h,e]

lemma Cell.sqrt {g : Hy (P → X → ℝ)}
    (hg : Cell b l A g p z) (hn : Ev (0 < g p z)) (hl : A ≲[b] g p z) :
    Cell b l (√(g p z)) (fun q y => √(g q y)) p z := by
  simpa only [smul_zero,add_zero] using jet_sqrt hg (by simpa) (by simpa)

lemma jet_abs {f : Hy (E → ℝ)} (hf : AllJetAt b A f x) (hn : Ev (f x ≠ 0)) :
    AllJetAt b A (fun y => |f y|) x := by
  rcases ev_or.mp (hn.mono fun h => h.lt_or_gt) with h|h
  · exact hf.neg.congr ((h.and (hf 0).cd).mono fun h =>
      (h.2.continuousAt.eventually (gt_mem_nhds h.1)).mono fun _ => abs_of_neg)
  · exact hf.congr ((h.and (hf 0).cd).mono fun h =>
      (h.2.continuousAt.eventually (lt_mem_nhds h.1)).mono fun _ => abs_of_pos)

lemma Cell.abs {g : Hy (P → X → ℝ)}
    (hg : Cell b l A g p z) (hn : Ev (g p z ≠ 0)) :
    Cell b l A (fun q y => |g q y|) p z := by
  exact jet_abs hg (by simpa)

end

lemma lead_plane (S : M) (ξ : X) :
    lead S ξ =
      ∑ i, ∑ j, ((S⁻¹ᵀ *ᵥ ξ) i * (S⁻¹ᵀ *ᵥ ξ) j) • Pulse.principal 1 i j := by
  rw [principal_sum (by simp)]
  simp [lead]

namespace Sturdy

variable {S : Hy (P → Co)} (hs : Sturdy b l α S p z)

include hs

lemma inverse : Cell b l α⁻¹ (fun q x => (S q x)⁻¹) p z :=
  jet_minv hs.cell (by simpa using hs.det) (by simpa using hs.inv)

lemma lead_cell {ξ : Hy (P → X → X)} (hξ : Cell b l A ξ p z) :
    Cell b l (A^2 / α^2) (fun q x => lead (S q x) (ξ q x)) p z := by
  simp only [lead_plane]
  refine AllJetAt.sum fun i _ => AllJetAt.sum fun j _ => ?_
  pjet [hs.inverse,hξ]

lemma principal_cell (i j : Ix) :
    Cell b l (α^2)⁻¹ (fun q x => Pulse.principal (S q x) i j) p z := by
  have h (c : X) : Cell b l (1^2 / α^2) (fun q x => lead (S q x) c) p z :=
    hs.lead_cell (.const (by ugrow []))
  simp only [Pulse.principal]
  pjet [h (Pi.single i 1), h (Pi.single j 1), h (Pi.single i 1 + Pi.single j 1)]

lemma flux_cell {ξ : Hy (P → X → X)} (hξ : Cell b l A ξ p z) (i : Ix) :
    Cell b l (A / α^2) (fun q x => flux (S q x) (ξ q x) i) p z := by
  simp only [flux]
  have h : Cell b l (A / α^2) (fun q x => ∑ j, ξ q x j • Pulse.principal (S q x) i j) p z := by
    refine AllJetAt.sum fun j _ => ?_
    pjet [hξ,hs.principal_cell i j]
  pjet [h]

lemma density_cell : Cell b l (α^4) (fun q x => density (S q x)) p z :=
  Cell.abs (jet_det hs.cell) hs.det

lemma density_size : density (S p z) ≐[b] α^4 := by
  have hu := hs.density_cell.val
  have hl : Cell b l (α⁻¹ ^ 4) (fun q x => ((S q x)⁻¹).det) p z :=
    jet_det hs.inverse
  have h := hl.val
  simp only [density,Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at *
  ugrow [hu,h,hs.det,hs.size]

variable {w : Hy (P → X → N)} (hw : Cell b l 1 w p z) (ha : Ev (TracksRay (S p z) (w p z)))

include hw
lemma stretch_cell : Cell b l α⁻¹ (fun q x => stretch (S q x) (w q x)) p z := by
  unfold stretch wick
  pjet [hs.inverse,hw]

lemma stride_cell : Cell b l α⁻¹ (fun q x => stride (S q x) (w q x)) p z := by
  unfold stride ray
  pjet [hs.inverse,hw]

lemma speed_cell : Cell b l (α^2)⁻¹ (fun q x => speed (S q x) (w q x)) p z := by
  unfold speed
  pjet [hs.stretch_cell hw,hs.stride_cell hw]

include ha

lemma stretch_size : stretch (S p z) (w p z) ≐[b] α⁻¹ := by
  have h : Cell b l α (fun q x => ((S q x)ᵀ *ᵥ wick (w q x)) 0) p z := by
    unfold wick
    pjet [hs.cell,hw]
  have e : Ev (stretch (S p z) (w p z) * ((S p z)ᵀ *ᵥ wick (w p z)) 0 = 1) := by
    refine ha.mono fun a => ?_
    have eq := covector_back a.det (wick (w p z))
    rw [a.cov,mulVec_smul] at eq
    exact congrFun eq 0
  ugrow [(hs.stretch_cell hw).val,h.val,e,hs.size]

lemma stride_size : stride (S p z) (w p z) ≐[b] α⁻¹ := by
  have h : Cell b l α (fun q x => (S q x *ᵥ ray (w q x)) 0) p z := by
    unfold ray
    pjet [hs.cell,hw]
  have e : Ev (stride (S p z) (w p z) * (S p z *ᵥ ray (w p z)) 0 = 1) := by
    refine ha.mono fun a => ?_
    have eq : S p z *ᵥ (S p z)⁻¹ *ᵥ ray (w p z) = ray (w p z) := by
      rw [mulVec_mulVec,mul_inv_mat a.det,one_mulVec]
    rw [a.dir,mulVec_smul] at eq
    exact congrFun eq 0
  ugrow [(hs.stride_cell hw).val,h.val,e,hs.size]

lemma speed_size : speed (S p z) (w p z) ≐[b] (α^2)⁻¹ := by
  unfold speed
  ugrow [hs.stretch_size hw ha,hs.stride_size hw ha]

end Sturdy

lemma jet_sphere {w : Hy N} (hw : Ev (w ⬝ᵥ w = 1))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : N → F} (hf : ∀ y : N, y ⬝ᵥ y = 1 → ContDiffAt ℝ ∞ f y) :
    AllJetAt b 1 f w := by
  refine .of_compact (s := {y | y ⬝ᵥ y = 1}) ?_ hf hw
  refine (isCompact_closedBall (0:N) 1).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) fun y h => ?_
  simpa [rad_eq_one.mpr h] using norm_le_rad y

namespace Sturdy

variable {S : Hy (P → Co)} (hs : Sturdy b l α S p z)

include hs

lemma side_cell {w : Hy (P → X → N)} (hw : Cell b l 1 w p z)
    (ha : Ev (TracksRay (S p z) (w p z))) :
    Cell b l (α^2) (fun q x => sidecar (S q x) (w q x)) p z := by
  have h := (hs.stretch_cell hw).inv (ha.mono fun a => a.stretch_pos.ne')
    (hs.stretch_size hw ha).2
  have k : Cell b l 1 (fun q x => uncross (w q x)) p z :=
    hw.post (jet_sphere (ha.mono fun a => a.unit) fun _ e => uncross_cd contDiffAt_id e)
  simp only [sidecar,← inv_pow]
  pjet [h,k]

end Sturdy

lemma Cell.near_cd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (P → X → F)} (hf : Cell b l A f p z) (hl : Ev (0 < l)) (n : ℕ) :
    Ev (∀ᶠ y in 𝓝 (p,z), ContDiffAt ℝ n (f y.1) y.2) :=
  (hf.cd hl n).mono fun h =>
    (h.eventually (by simp)).mono fun y g =>
      g.comp (f := fun x => (y.1,x)) _ (contDiffAt_const.prodMk contDiffAt_id)

lemma Sturdy.near_sound {S : Hy (P → Co)} (hs : Sturdy b l α S p z) :
    Ev (∀ᶠ y in 𝓝 (p,z), Sound (S y.1) y.2) := by
  filter_upwards [hs.cell.near_cd hs.width 3,hs.cell.cd hs.width 0,hs.det] with i h c d
  filter_upwards [h,c.matrix_det.continuousAt.eventually_ne d] with y hy e
  exact ⟨hy,e⟩

lemma Sturdy.sublead_close
    {S : Hy (P → Co)} (hs : Sturdy b l α S p z)
    (h1 : ∀ i : Ix, Cell b l (α^2 * l)⁻¹ (fun q => lowerOne (S q) i) p z)
    {s : Hy (P → X → ℝ)} (hf : Cell b l A s p z) :
    Cell b l (A / (α^2 * l^2)) (fun q => sublead (S q) (s q)) p z := by
  unfold sublead
  refine AllJetAt.sub (.neg (.sum fun i _ => .sum fun j _ => ?_)) (.sum fun i _ => ?_)
  · pjet [(hf.pd hs.width j).pd hs.width i,hs.principal_cell i j]
  · pjet [hf.pd hs.width i,h1 i]

lemma Sturdy.close_rates [Gravity.API]
    {S : Hy (P → Co)} (hs : Sturdy b l α S p z)
    (h1 : ∀ i : Ix, Cell b l (α^2 * l)⁻¹ (fun q => lowerOne (S q) i) p z)
    (h0 : Cell b l (α^2 * l^2)⁻¹ (fun q => lowerZero (S q)) p z) :
    Rates b l α S p z := by
  have hl := hs.width
  have lin {A : Hy ℝ} {f : Hy (P → Fabric)} (hf : Cell b l A f p z) :
      Cell b l (A / (α^2 * l^2)) (fun q => Lin (S q) (f q)) p z := by
    refine Cell.congr (f := fun q x =>
      -(∑ i, ∑ j, Pulse.principal (S q x) i j *ᵥ pd i (pd j (f q)) x) -
      (∑ i, lowerOne (S q) i x *ᵥ pd i (f q) x) -
      lowerZero (S q) x *ᵥ f q x) ?_ ?_
    · refine AllJetAt.sub (.sub (.neg (.sum fun i _ => .sum fun j _ => ?_))
        (.sum fun i _ => ?_)) ?_
      · pjet [hs.principal_cell i j,(hf.pd hl j).pd hl i]
      · pjet [h1 i,hf.pd hl i]
      · pjet [h0,hf]
    · filter_upwards [hs.near_sound,hf.near_cd hl 2] with i a b
      filter_upwards [a,b] with y c d using lin_expand c d
  refine ⟨hs.principal_cell,h1,h0,lin,?_,hs.lead_cell,hs.flux_cell,hs.side_cell⟩
  intro A B f s hg hf
  have hξ : Cell b l (B/l) (fun q => covector (s q)) p z :=
    AllJetAt.pi fun i => hg.pd hl i
  unfold TOp
  refine AllJetAt.add (.sum fun i _ => ?_) ?_
  · pjet [hs.flux_cell hξ i,hf.pd hl i]
  · pjet [hs.sublead_close h1 hg,hf]

/-! ## Continuity rules -/

namespace Arrives
open SmoothBranching.Rig.Pulse.Arrives

variable {g : Hy (I → P → ℝ)}

lemma quotient {f : Hy (I → P → ℝ)} (hf : Arrives K f t p)
    (hg : Arrives K g t p) (hn : Ev (g t p ≠ 0)) :
    Arrives K (fun u q => f u q / g u q) t p := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hn)

lemma trace {f : Hy (I → P → D)} (hf : Arrives K f t p) :
    Arrives K (fun u q => (f u q).trace) t p :=
  hf.map ((Matrix.traceLinearMap _ _ _).toContinuousLinearMap)

variable {w : Hy (I → P → N)}

lemma tt_map (hw : Arrives K w t p) : Arrives K (fun u q => tt (w u q)) t p :=
  hw.smooth _ (.of_forall (smooth_tt contDiffWithinAt_id))

lemma ray_map (hw : Arrives K w t p) : Arrives K (fun u q => ray (w u q)) t p :=
  hw.smooth _ (.of_forall (ray_cd contDiffAt_id))

lemma wick_map (hw : Arrives K w t p) : Arrives K (fun u q => wick (w u q)) t p :=
  hw.smooth _ (.of_forall (wick_cd contDiffAt_id))

lemma spin_map (hw : Arrives K w t p) : Arrives K (fun u q => spin (w u q)) t p :=
  hw.smooth _ (.of_forall (spin_cd _))

lemma rot_map (hw : Arrives K w t p) (hg : Arrives K g t p) :
    Arrives K (fun u q => rot (w u q) (g u q)) t p :=
  (hg.cos.smul hw.tt_map).add (hg.sin.smul hw.spin_map)

variable {S : Hy (I → P → M)} (hs : Arrives K S t p) (hd : Ev ((S t p).det ≠ 0))

include hs hd

lemma stretch_map (hw : Arrives K w t p) :
    Arrives K (fun u q => stretch (S u q) (w u q)) t p :=
  ((hs.minv hd).transpose.mv hw.wick_map).apply 0

lemma speed_map (hw : Arrives K w t p) :
    Arrives K (fun u q => speed (S u q) (w u q)) t p :=
  (hs.stretch_map hd hw).mul (((hs.minv hd).mv hw.ray_map).apply 0)

omit hd in
lemma side_map (hw : Arrives K w t p) (ha : Ev (TracksRay (S t p) (w t p))) :
    Arrives K (fun u q => sidecar (S u q) (w u q)) t p :=
  (((hs.stretch_map (ha.mono fun a => a.det) hw).pow 2).inv
    (ha.mono fun a => pow_ne_zero _ a.stretch_pos.ne')).smul
      (hw.smooth _ (ha.mono fun a => uncross_cd contDiffAt_id a.unit))

lemma principal_map (i j : Ix) :
    Arrives K (fun u q => Pulse.principal (S u q) i j) t p :=
  hs.smooth _ (hd.mono fun d => principal_cd contDiffAt_id d i j)

variable {ξ : Hy (I → P → X)}

lemma lead_map (hξ : Arrives K ξ t p) :
    Arrives K (fun u q => lead (S u q) (ξ u q)) t p := by
  simp only [lead_plane]
  have h := (hs.minv hd).transpose.mv hξ
  exact .sum fun i _ => .sum fun j _ => ((h.apply i).mul (h.apply j)).smul (.constant _)

lemma flux_map (hξ : Arrives K ξ t p) (i : Ix) :
    Arrives K (fun u q => flux (S u q) (ξ u q) i) t p := by
  unfold flux
  exact .smul (.constant _) (.sum fun j _ => (hξ.apply j).smul (hs.principal_map hd i j))

end Arrives

namespace Both
open SmoothBranching.Rig.Pulse.Both

lemma near_cd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (I → P → X → F)} (hf : Both K f t p z) (n : ℕ) :
    Ev (∀ᶠ y in 𝓝[K] t ×ˢ 𝓝 (p,z), ContDiffAt ℝ n (f y.1 y.2.1) y.2.2) :=
  (hf n).mono fun h => (h.eventually_contDiffAt le_rfl (by simp)).mono fun y g =>
    g.comp (f := fun x => (y.2.1,x)) _ (contDiffAt_const.prodMk contDiffAt_id)

variable {S : Hy (I → P → Co)} (hs : Both K S t p z) (hd : Ev ((S t p z).det ≠ 0))

include hs hd

lemma near_sound : Ev (∀ᶠ y in 𝓝[K] t ×ˢ 𝓝 (p,z), Sound (S y.1 y.2.1) y.2.2) := by
  filter_upwards [hs.near_cd 3,hs.det 0,hd] with i h c d
  filter_upwards [h,c.tendsto.eventually (compl_singleton_mem_nhds d)] with y hy e
  exact ⟨hy,e⟩

variable (h1 : ∀ i : Ix, Both K (fun u q => lowerOne (S u q) i) t p z)

include h1

lemma sublead_close {s : Hy (I → P → X → ℝ)} (hg : Both K s t p z) :
    Both K (fun u q => sublead (S u q) (s u q)) t p z := by
  unfold sublead
  exact Arrives.sub
    (.neg (.sum fun i _ => .sum fun j _ =>
      ((hg.pd j).pd i).smul (hs.principal_map hd i j)))
    (.sum fun i _ => (hg.pd i).smul (h1 i))

lemma close_sails [Gravity.API]
    (h0 : Both K (fun u q => lowerZero (S u q)) t p z)
    (ht : Ev (t ∈ K)) : Sails K S t p z where
  principal' := hs.principal_map hd
  one := h1
  zero := h0
  lead' h := hs.lead_map hd h
  flux' h := hs.flux_map hd h
  side h := hs.side_map h
  top hg hf := by
    unfold TOp
    have hc := Arrives.pi (fun i => hg.pd i)
    exact Arrives.add (.sum fun i _ => (hs.flux_map hd hc i).mv (hf.pd i))
      ((hs.sublead_close hd h1 hg).mv hf)
  lin {f} hf := by
    refine Both.congr (f := fun u q x =>
      -(∑ i, ∑ j, Pulse.principal (S u q x) i j *ᵥ SmoothBranching.pd i (SmoothBranching.pd j (f u q)) x) -
      (∑ i, lowerOne (S u q) i x *ᵥ SmoothBranching.pd i (f u q) x) -
      lowerZero (S u q) x *ᵥ f u q x) ?_ ht ?_
    · exact Arrives.sub (.sub
        (.neg (.sum fun i _ => .sum fun j _ =>
          (hs.principal_map hd i j).mv ((hf.pd j).pd i)))
        (.sum fun i _ => (h1 i).mv (hf.pd i))) (h0.mv hf)
    · filter_upwards [hs.near_sound hd,hf.near_cd 2] with i a b
      filter_upwards [a,b] with y c d using (lin_expand c d).symm

end Both

/-! ## Transport weights -/

lemma jet_trig {g : Hy (P → ℝ)}
    (hg : AllJetAt b 1 (fun q => g q - g p) p) :
    AllJetAt b 1 (fun q => Real.sin (g q)) p ∧
    AllJetAt b 1 (fun q => Real.cos (g q)) p := by
  have he : Ev (g p - g p = 0) := .of_forall (sub_self _)
  have hs := jet_post hg he Real.contDiff_sin.contDiffAt
  have hc := jet_post hg he Real.contDiff_cos.contDiffAt
  have absSin : Ev (|Real.sin (g p)| ≤ 1) := .of_forall (Real.abs_sin_le_one _)
  have ac : Ev (|Real.cos (g p)| ≤ 1) := .of_forall (Real.abs_cos_le_one _)
  have h : AllJetAt b 1 (fun q => Real.sin (g q - g p + g p)) p ∧
      AllJetAt b 1 (fun q => Real.cos (g q - g p + g p)) p := by
    simp only [Real.sin_add,Real.cos_add]
    constructor <;> pjet [hs,hc,absSin,ac]
  simpa only [sub_add_cancel] using h

lemma jet_rot {w : Hy (P → N)} {g : Hy (P → ℝ)}
    (hw : AllJetAt b 1 w p) (hu : Ev (w p ⬝ᵥ w p = 1))
    (hg : AllJetAt b 1 g p) :
    AllJetAt b 1 (fun q => rot (w q) (g q)) p := by
  obtain ⟨hs,hc⟩ := jet_trig (hg.sub (.const hg.val))
  have ht := hw.comp_left (jet_sphere (f := tt) hu fun _ _ => smooth_tt contDiffWithinAt_id)
  have hj := hw.comp_left (jet_sphere hu fun _ _ => spin_cd _)
  unfold rot
  pjet [hs,hc,ht,hj]

/-- Inputs to transport estimates at scale `l` and area scale `c`. -/
structure RideCell (b : Budget) (l α c : Hy ℝ) (f : Hy (P → Front)) (S : Hy (P → Co))
    (p : Hy P) (z : Hy X) : Prop extends Sturdy b l α S p z where
  ride : Ev ((f p).Ride (S p) z)
  w : Cell b l 1 (fun q => (f q).w) p z
  phase : Cell b l l (fun q => (f q).phase) p z
  area : Cell b l c (fun q => (f q).area) p z
  area_floor : c ≲[b] (f p).area z

namespace RideCell

variable {c : Hy ℝ} {f : Hy (P → Front)} {S : Hy (P → Co)} (h : RideCell b l α c f S p z)
include h

lemma unit : Ev ((f p).w z ⬝ᵥ (f p).w z = 1) := h.ride.mono fun a => a.unit

lemma patch_tt : Cell b l 1 (fun q x => tt ((f q).w x)) p z :=
  h.w.post (jet_sphere h.unit fun _ _ => smooth_tt contDiffWithinAt_id)

lemma patch_spin : Cell b l 1 (fun q x => spin ((f q).w x)) p z :=
  h.w.post (jet_sphere h.unit fun _ _ => spin_cd _)

lemma patch_wick : Cell b l 1 (fun q x => wick ((f q).w x)) p z := by
  unfold wick
  pjet [h.w]

lemma rate : Cell b l (α^2)⁻¹ (fun q => (f q).rate (S q)) p z :=
  h.speed_cell h.w

lemma rate_size : (f p).rate (S p) z ≐[b] (α^2)⁻¹ := by
  simp only [Front.rate]
  exact h.speed_size (w := fun q => (f q).w) h.w (h.ride.mono fun a => a.tracks)

lemma inv_rate : Cell b l (α^2) (fun q x => ((f q).rate (S q) x)⁻¹) p z := by
  simpa only [inv_inv] using h.rate.inv (h.ride.mono fun a => a.rate_pos.ne') h.rate_size.2

lemma area_size : (f p).area z ≐[b] c := by ugrow [h.area_floor,h.area.val]

lemma area_scale : Ev (c ≠ 0) := by ugrow [h.area_size,h.ride.mono fun a => a.good.positive]

private lemma prod_pos : Ev (0 < density (S p z) * (f p).rate (S p) z) :=
  h.ride.mono fun a => mul_pos a.density_pos a.rate_pos

lemma mass_size : (f p).mass (S p) z ≐[b] α*c := by
  unfold Front.mass
  ugrow [h.prod_pos,h.density_size,h.rate_size,h.area_size,h.size]

lemma mass : Cell b l (α*c) (fun q => (f q).mass (S q)) p z := by
  have v : Cell b l (α^2) (fun q x => density (S q x) * (f q).rate (S q) x) p z := by
    pjet [h.density_cell,h.rate,h.size]
  have w := v.sqrt h.prod_pos (by ugrow [h.density_size,h.rate_size,h.size])
  unfold Front.mass
  pjet [w,h.prod_pos,h.density_size,h.rate_size,h.size,h.area]

lemma inv_mass : Cell b l (α*c)⁻¹ (fun q x => ((f q).mass (S q) x)⁻¹) p z :=
  h.mass.inv (h.ride.mono fun a => a.mass_pos.ne') h.mass_size.2

lemma skin : Cell b l (α*c)⁻¹ (fun q => (f q).skin (S q)) p z := by
  unfold Front.skin
  pjet [h.inv_mass,h.patch_tt]

/-- The twist estimate, also usable with an improvement `d` if the
subleading term and differentiated skin have that improvement. -/
lemma twist_of {d : Hy ℝ}
    (h1 : Cell b l (d / (α^2 * l)) (fun q => sublead (S q) (f q).phase) p z)
    (h2 : ∀ i, Cell b l (d / (l * α*c)) (fun q => pd i ((f q).skin (S q))) p z) :
    Cell b l (d / l) (fun q => (f q).twist (S q)) p z := by
  have g : Cell b l (d / (α^3*c*l))
      (fun q x => ∑ i, flux (S q x) (wick ((f q).w x)) i * pd i ((f q).skin (S q)) x) p z := by
    refine AllJetAt.sum fun i _ => ?_
    pjet [h.flux_cell h.patch_wick i,h2 i]
  have v : Cell b l (d / l)
      (fun q x => spin ((f q).w x) * (f q).potential (S q) x) p z := by
    simp only [Front.potential,div_eq_mul_inv]
    pjet [h.patch_spin,h.patch_tt,h.skin,h.mass,h.inv_rate,g,h1,h.area_scale,h.size]
  have tr : Cell b l (d / l)
      (fun q x => (spin ((f q).w x) * (f q).potential (S q) x).trace) p z :=
    v.map ((Matrix.traceLinearMap _ _ _).toContinuousLinearMap)
  unfold Front.twist
  pjet [tr]

lemma twist [Calibrated] : Cell b l (1 / l) (fun q => (f q).twist (S q)) p z :=
  h.twist_of ((h.sublead_close h.toSturdy.rates.one h.phase).mono (by ugrow [h.width]))
    (fun i => (h.skin.pd h.width i).mono (by ugrow []))

variable {θ : Hy (P → X → ℝ)} (ht : Cell b l 1 θ p z)
include ht

lemma patch_rot : Cell b l 1 (fun q x => rot ((f q).w x) (θ q x)) p z :=
  jet_rot h.w (by simpa using h.unit) ht

variable {g : Hy (P → Fabric)} (hg : Cell b l A g p z)
include hg

lemma play : Cell b l (A / (α*c)) (fun q => (f q).play (S q) (θ q) (g q)) p z := by
  have t : Cell b l 1 (fun q x => -θ q x) p z := ht.neg
  unfold Front.play
  pjet [h.inv_mass,h.patch_rot t,hg]

lemma postmark : Cell b l (A * (α^3*c)) (fun q => (f q).postmark (S q) (θ q) (g q)) p z := by
  unfold Front.postmark
  simp only [div_eq_mul_inv]
  pjet [h.mass,h.inv_rate,h.patch_rot ht,hg]

end RideCell

structure RideBoth (K : Hy (Set I)) (f : Hy (I → P → Front)) (S : Hy (I → P → Co))
    (t : Hy I) (p : Hy P) (z : Hy X) : Prop where
  mem : Ev (t ∈ K)
  ride : Ev ((f t p).Ride (S t p) z)
  co : Both K S t p z
  w : Both K (fun u q => (f u q).w) t p z
  phase : Both K (fun u q => (f u q).phase) t p z
  area : Both K (fun u q => (f u q).area) t p z

namespace RideBoth

variable {f : Hy (I → P → Front)} {S : Hy (I → P → Co)} (h : RideBoth K f S t p z)
include h

lemma det : Ev ((S t p z).det ≠ 0) := h.ride.mono fun a => a.sound.det

lemma rate : Both K (fun u q => (f u q).rate (S u q)) t p z :=
  h.co.speed_map h.det h.w

lemma mass : Both K (fun u q => (f u q).mass (S u q)) t p z :=
  (((h.co.det.abs h.det).mul h.rate).sqrt
    (h.ride.mono fun a => (mul_pos a.density_pos a.rate_pos).ne')).mul h.area

lemma inv_mass : Both K (fun u q x => ((f u q).mass (S u q) x)⁻¹) t p z :=
  h.mass.inv (h.ride.mono fun a => a.mass_pos.ne')

lemma factor : Both K
    (fun u q x => (f u q).mass (S u q) x / (f u q).rate (S u q) x) t p z :=
  h.mass.quotient h.rate (h.ride.mono fun a => a.rate_pos.ne')

lemma skin : Both K (fun u q => (f u q).skin (S u q)) t p z :=
  h.inv_mass.smul h.w.tt_map

lemma twist [Calibrated] : Both K (fun u q => (f u q).twist (S u q)) t p z := by
  have sl := h.co.sublead_close h.det (h.co.sails h.mem h.det).one h.phase
  have tt' := h.w.tt_map
  have v : Both K (fun u q => (f u q).potential (S u q)) t p z := by
    unfold Front.potential
    refine h.factor.smul ((tt'.mm (.add (.sum fun i _ => ?_) (sl.mm h.skin))).mm tt')
    exact (h.co.flux_map h.det h.w.wick_map i).mm (h.skin.pd i)
  exact (h.w.spin_map.mm v).trace.neg.quotient (.constant 2) (.of_forall two_ne_zero)

variable {θ : Hy (I → P → X → ℝ)} {g : Hy (I → P → Fabric)}
  (ht : Both K θ t p z) (hg : Both K g t p z)
include ht hg

lemma play : Both K (fun u q => (f u q).play (S u q) (θ u q) (g u q)) t p z :=
  h.inv_mass.smul ((h.w.rot_map ht.neg).mv hg)

lemma postmark : Both K (fun u q => (f u q).postmark (S u q) (θ u q) (g u q)) t p z :=
  (h.w.rot_map ht).mv (h.factor.smul hg)

end RideBoth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
