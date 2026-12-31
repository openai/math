module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueBrush
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEModePath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTrimBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus

/-!
# Optical strip coordinates

Proof of the `Brush` criterion for continuing the optical levels
launched near the separating front on the fold. See also
`World.CylinderAPI` for the eventual extended-cylinder conclusion
once we have this strip.

* Clock: choose a longitudinal coordinate with suitable regularity
  and endpoint normalizations, using blending and the relative
  smoothing lemma (see `Glue.Clock`).
* Fold matching: from assembled optical data beyond the panel, extend
  the label up to saturation over the upper sector. Show compatibility
  with chamber labels and determine launch positions by radial inversion.
  The active band is compact and carries a clock as above.
* Flow through the resulting geometric strip: normalized direction is C¹,
  local barriers and compactness let the ODE continue through
  both ends, and from launch we sweep the band. Read off coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue

set_option autoImplicit false

noncomputable section

open Set Filter World World.Panel
open scoped Topology ContDiff Matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-! ## Blending increasing clocks -/

variable {M : Mfd 4}

@[expose] public section

def rate (M : Mfd 4) (V : M → SmoothBranching.V 4) (f : M → ℝ) (x : M) :=
  (jac M line f x *ᵥ V x) 0

def Rises (M : Mfd 4) (r : ℕ∞ω) (V : M → SmoothBranching.V 4) (f : M → ℝ) (x : M) :=
  CdAt M line r f x ∧ 0 < rate M V f x

/-- Change clocks over an interval. -/
def blend {X : Type*} (f g h : X → ℝ) (a b : ℝ) (x : X) : ℝ :=
  f x + Real.smoothTransition ((h x - a)/(b - a)) * (g x - f x)

end

section

variable {r : ℕ∞ω} {f g h : M → ℝ} {x : M} {a b : ℝ} {V W : M → SmoothBranching.V 4}

public theorem rate_congr (e : f =ᶠ[𝓝 x] g) :
    rate M V f x = rate M V g x := by rw [rate, rate, jac_congr e]

public theorem Rises.congr (hg : Rises M r V g x) (e : f =ᶠ[𝓝 x] g) :
    Rises M r V f x :=
  ⟨hg.1.congr_of_eventuallyEq e, (rate_congr e).symm ▸ hg.2⟩

public theorem rate_smul (f : M → ℝ) (e : W x = a • V x) :
    rate M W f x = a * rate M V f x := by
  rw [rate, e, Matrix.mulVec_smul]
  rfl

public theorem rate_comp {s : ℝ → ℝ} (hc : CdAt M line 1 f x)
    (hs : ContDiffAt ℝ 1 s (f x)) :
    rate M V (s ∘ f) x = deriv s (f x) * rate M V f x := by
  have he : (jac line line s (f x) *ᵥ (fun _ => 1)) 0 = deriv s (f x) := by
    rw [jac_mulVec]; rfl
  rw [rate, rate, jac_comp x ((cdAt_iff_contDiffAt line line).mpr hs) hc,
    ← Matrix.mulVec_mulVec, ← he]
  simp [Matrix.mulVec, dotProduct]

public theorem rises_comp {s : ℝ → ℝ} (hr : 1 ≤ r) (hf : CdAt M line r f x)
    (hs : ContDiffAt ℝ r s (f x)) (hd : 0 < deriv s (f x) * rate M V f x) :
    Rises M r V (s ∘ f) x := by
  refine ⟨((cdAt_iff_contDiffAt line line).mpr hs).comp x hf, ?_⟩
  rwa [rate_comp (hf.of_le hr) (hs.of_le hr)]

open Real

public theorem blend_left (f g : M → ℝ) (hc : ContinuousAt h x)
    (hx : h x < a) (hab : a < b) :
    blend f g h a b =ᶠ[𝓝 x] f := by
  filter_upwards [hc.eventually (gt_mem_nhds hx)] with y hy
  rw [blend, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) (sub_nonneg.mpr hab.le)),
    zero_mul, add_zero]

public theorem blend_right (f g : M → ℝ) (hc : ContinuousAt h x)
    (hx : b < h x) (hab : a < b) :
    blend f g h a b =ᶠ[𝓝 x] g := by
  filter_upwards [hc.eventually (lt_mem_nhds hx)] with y hy
  rw [blend, smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right hy.le a)),
    one_mul, add_sub_cancel]

theorem blend_lower {x y z t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : z < x) (hy : z < y) :
    z < x + t * (y - x) := by
  rcases le_total x y with h | h
  · exact hx.trans_le (le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr h)))
  · linarith only [hy, mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]

theorem trans_mem (s : ℝ) : smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

public theorem blend_gt {d : ℝ} (hf : d < f x) (hg : d < g x) :
    d < blend f g h a b x :=
  blend_lower (trans_mem _) hf hg

public theorem blend_lt {d : ℝ} (hf : f x < d) (hg : g x < d) :
    blend f g h a b x < d := by
  unfold blend
  linarith only [blend_lower (trans_mem ((h x - a)/(b - a)))
    (neg_lt_neg hf) (neg_lt_neg hg)]

public theorem rises_blend (hr : 1 ≤ r) (hr' : r ≤ ∞) (hab : a < b) (hle : f x ≤ g x)
    (hf : Rises M r V f x) (hg : Rises M r V g x) (hh : Rises M r V h x) :
    Rises M r V (blend f g h a b) x := by
  let s (u : ℝ) := smoothTransition ((u - a)/(b - a))
  have hs : ContDiff ℝ r s :=
    (smoothTransition.contDiff.of_le hr').comp
      ((contDiff_id.sub contDiff_const).div_const _)
  have ht : CdAt M line r (s ∘ h) x :=
    ((cdAt_iff_contDiffAt line line).mpr hs.contDiffAt).comp x hh.1
  refine ⟨hf.1.add (ht.mul (hg.1.sub hf.1)), ?_⟩
  have hm : Monotone s := fun _ _ hu => smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hu _) (sub_nonneg.mpr hab.le))
  have hd : 0 ≤ rate M V (s ∘ h) x := by
    rw [rate_comp (hh.1.of_le hr) (hs.of_le hr).contDiffAt]
    exact mul_nonneg hm.deriv_nonneg hh.2.le
  have hp := blend_lower (trans_mem ((h x - a)/(b - a))) hf.2 hg.2
  have he : rate M V (blend f g h a b) x = rate M V f x +
      ((s ∘ h) x * (rate M V g x - rate M V f x) +
        (g x - f x) * rate M V (s ∘ h) x) := by
    have hf' := hf.1.hasJacAt hr
    rw [rate, show blend f g h a b = fun y => f y + (s ∘ h) y * (g y - f y) from rfl,
      (hf'.add ((ht.hasJacAt hr).mul ((hg.1.hasJacAt hr).sub hf'))).jac]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec]
    rfl
  rw [he, ← add_assoc]
  exact add_pos_of_pos_of_nonneg hp (mul_nonneg (sub_nonneg.mpr hle) hd)

end

/-! ### The normalized optical direction -/

def vector (g : Lor M) (u t : M → ℝ) (x : M) :=
  (rate M (g.optRay u) t x)⁻¹ • g.optRay u x

section

variable {g : Lor M} {u t : M → ℝ} {x : M}

lemma cd_rate (ht : CdAt M line 2 t x) {h : Reg M 2} {V : M → SmoothBranching.V 4}
    (hv : CdAt M (M.TM h) 1 (fun y => ⟨y, V y⟩) x) :
    CdAt M line 1 (rate M V t) x := by
  have hc := (ht.tangentMap (k := 1) (p := ⟨x, V x⟩) h reg_line).comp x hv
  have hd := (cdAt_pi.mp (hc.tangentCoord (line.mem _))) 0
  apply hd.congr_of_eventuallyEq
  exact .of_forall fun y =>
    congrFun (Tangent.coord_self (tangentMap M line t ⟨y, V y⟩)) 0 |>.symm

/-- Normalizing by the clock gives a regular representative, and positivity
of testing along the direction persists. -/
theorem vector_cd (hd : g.DirAt u x)
    (ht : Rises M 2 (g.optRay u) t x) (h : Reg M 2) :
    CdAt M (M.TM h) 1 (fun y => ⟨y, vector g u t y⟩) x ∧
    ∀ᶠ y in 𝓝 x, 0 < rate M (g.optRay u) t y := by
  obtain ⟨V, ⟨_, hv⟩, he⟩ := hd
  have hp : 0 < rate M V t x := by
    obtain ⟨_, hc, he⟩ := he.self_of_nhds
    exact pos_of_mul_pos_right ((rate_smul t he) ▸ ht.2) hc.le
  have hr := cd_rate ht.1 hv
  constructor
  · refine ((hr.inv hp.ne').tangentSMul hv).congr_of_eventuallyEq ?_
    filter_upwards [he] with y hy
    obtain ⟨c, hc, he⟩ := hy
    have hv : vector g u t y = (rate M V t y)⁻¹ • V y := by
      rw [vector, rate_smul t he, he, smul_smul, mul_inv_rev, mul_assoc,
        inv_mul_cancel₀ hc.ne', mul_one]
    exact congrArg (Tangent.mk y) hv
  · filter_upwards [he, hr.continuousAt.eventually (lt_mem_nhds hp)] with y hy hp
    obtain ⟨c, hc, he⟩ := hy
    rw [rate_smul t he]
    exact mul_pos hc hp

end

/-! ## Active strip -/

section

def band (w : Workspace) (u : w.N → ℝ) (ε : ℝ) :=
  {x ∈ w.Upper | |u x| ≤ ε}

/-- Label geometry, on a closed working band. -/
structure Tint (w : Workspace) (r : ℕ) (G : RadGraph)
    (Ω u : w.N → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  cont : ContinuousOn u w.Upper
  mem_D : ∀ x ∈ w.Upper, u x ≤ ε → x ∈ w.D
  leg : ∀ x ∈ w.leg, u x < -ε
  comparable : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ w.E ∩ w.Upper,
    ∃ a ∈ Icc C⁻¹ C, cap ε (u x) = a * G.gap (w.ec x)

  /-- Launch positions, also at the saturation levels. -/
  launch : ∃ p : ℝ × sph 2 → w.N,
    (∀ z : ℝ × sph 2, |z.1| ≤ ε →
      CdAt (line ×ᵐ sph 2) w.N 1 p z ∧ p z ∈ w.E ∩ w.Upper ∧ u (p z) = z.1 ∧
        angle (sp (w.ec (p z))) = z.2.val) ∧
    (∀ x ∈ band w u ε, x ∈ w.E → ∃ z : ℝ × sph 2, |z.1| ≤ ε ∧ p z = x)

  compact : IsCompact (band w u ε)
  optical : ∀ x ∈ band w u ε, ∀ᶠ y in 𝓝 x, w.h.OpticAt u y
  dir : ∀ x ∈ band w u ε, w.h.DirAt u x
  local_mem : ∀ x ∈ band w u ε, ∀ᶠ y in 𝓝 x, y ∈ w.D ↔ 0 ≤ Ω y
  phys : ∀ x ∈ band w u ε, x ∈ w.P ↔ 0 < Ω x
  cont_omega : ∀ x, ContinuousAt Ω x
  terminal : ∀ x ∈ band w u ε, Ω x = 0 →
    CdAt w.N line r Ω x ∧ rate w.N (w.h.optRay u) Ω x < 0

/-- A clock with endpoint normalizations; in the physical portion it is
actually smooth, not just at the target order. -/
structure TintClock (w : Workspace) (r : ℕ) (Ω u : w.N → ℝ)
    (ε : ℝ) (T : w.N → ℝ) : Prop where
  rises : ∀ x ∈ band w u ε, Rises w.N r (w.h.optRay u) T x
  bottom : ∀ x ∈ band w u ε, x ∈ w.E → T =ᶠ[𝓝 x] w.t
  top : ∀ x ∈ band w u ε, Ω x = 0 → T x = 1
  smooth : ∀ x ∈ band w u ε,
    (Ω x = 0 → ∀ᶠ y in 𝓝 x, CdAt w.N line ∞ Ω y) →
    ∀ᶠ y in 𝓝 x, CdAt w.N line ∞ T y

end

namespace Tint

variable {w : Workspace} {r : ℕ} {G : RadGraph} {Ω u τ : w.N → ℝ} {ε : ℝ}
variable (h : Tint w r G Ω u ε) (hw : w.Frame)
variable {x : w.N}
include h

theorem mem_dom (hx : x ∈ band w u ε) : x ∈ w.D :=
  h.mem_D _ hx.1 (abs_le.mp hx.2).2

theorem nonneg (hx : x ∈ band w u ε) : 0 ≤ Ω x :=
  (h.local_mem _ hx).self_of_nhds.mp (h.mem_dom hx)

theorem bot_pos (hw : w.Frame) (hx : x ∈ band w u ε) (he : x ∈ w.E) :
    0 < Ω x :=
  (h.phys _ hx).mp (hw.e_phys ⟨he, h.mem_dom hx⟩)

omit h in
lemma cd_t (hw : w.Frame) (hx : x ∈ w.E) :
    ∀ᶠ y in 𝓝 x, CdAt w.N line ∞ w.t y := by
  filter_upwards [w.ec.open_source.mem_nhds (hw.ebox.source hx)] with y hy
  exact cdAt_pi.mp (hw.ebox.chart.cdAt hy) _

omit h in
lemma t_bottom (hw : w.Frame) (hx : x ∈ band w u ε) (he : x ∈ w.E) :
    w.t x = 0 :=
  (hw.fold_e he).mp (le_antisymm (hw.fold_of_E he) hx.1.2)

include hw

omit h hw in
lemma fin (r : ℕ) : (r : ℕ∞ω) < ∞ :=
  WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top r)

lemma rises_near {f : w.N → ℝ} (hr : 2 ≤ (r : ℕ∞ω)) (hx : x ∈ band w u ε)
    (hf : Rises w.N r (w.h.optRay u) f x) :
    ∀ᶠ y in 𝓝 x, Rises w.N r (w.h.optRay u) f y :=
  (hf.1.eventually (hw.reg.of_le (fin r).le) reg_line (by simp)).and
    (vector_cd (h.dir x hx) ⟨hf.1.of_le hr, hf.2⟩ (hw.reg.of_le (by decide))).2

open Real

/-- Start the clock as chamber time, transitioning to a reparameterization
of the supplied increasing parameter while still near the bottom. -/
lemma first_clock (hr : 2 ≤ (r : ℕ∞ω))
    (ht : ∀ x ∈ band w u ε, Rises w.N r (w.h.optRay u) τ x ∧
        0 ≤ τ x ∧ (τ x = 0 ↔ x ∈ w.E)) :
    ∃ f : w.N → ℝ, ∀ x ∈ band w u ε,
      Rises w.N r (w.h.optRay u) f x ∧ f x < 1 ∧
      (x ∈ w.E → f =ᶠ[𝓝 x] w.t) := by
  have hr1 := (by decide : (1:ℕ∞ω) ≤ 2).trans hr
  let s (t : ℝ) := 1/2 - exp (-t) / 4
  have hs : ContDiff ℝ (r : ℕ∞ω) s :=
    contDiff_const.sub (contDiff_id.neg.exp.div_const _)
  let g := s ∘ τ
  have hg x (hx : x ∈ band w u ε) : Rises w.N r (w.h.optRay u) g x := by
    refine rises_comp hr1 (ht x hx).1.1 hs.contDiffAt (mul_pos ?_ (ht x hx).1.2)
    have hd : HasDerivAt s (exp (-τ x) / 4) (τ x) := by
      simpa [neg_div] using (((hasDerivAt_id' (τ x)).neg.exp.div_const 4).const_sub (1/2))
    rw [hd.deriv]
    exact div_pos (exp_pos _) (by norm_num)
  have hgle x : g x < 1 := by
    dsimp [g, s]
    linarith only [exp_pos (-τ x)]

  let P y := Rises w.N r (w.h.optRay u) w.t y ∧ w.t y < g y
  have near x (hx : x ∈ band w u ε) (hx0 : τ x ≤ 0) : ∀ᶠ y in 𝓝 x, P y := by
    have hz := hx0.antisymm (ht x hx).2.1
    have he := (ht x hx).2.2.mp hz
    have ho := (h.optical x hx).self_of_nhds
    have hc : Rises w.N r (w.h.optRay u) w.t x :=
      ⟨(cd_t hw he).self_of_nhds.of_le (fin _).le,
       (hw.temporal_t x he).pos _ ho.causal ho.ne⟩
    have hlt : w.t x < g x := by
      rw [t_bottom hw hx he]
      norm_num [g, s, hz]
    exact (h.rises_near hw hr hx hc).and
      (hc.1.continuousAt.eventually_lt (hg x hx).1.continuousAt hlt)
  obtain ⟨b, hb, hb'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
    (nhdsWithin_le_nhds (tighten h.compact
      (fun x hx => (ht x hx).1.1.continuousAt.continuousWithinAt) near))).exists
  obtain ⟨a, ha, hab⟩ := exists_between (show 0 < b from hb)
  refine ⟨blend w.t g τ a b, fun x hx => ?_⟩
  have hc := (ht x hx).1.1.continuousAt
  have bot := fun he => blend_left w.t g hc
    (((ht x hx).2.2.mpr he).trans_lt ha) hab
  by_cases hy : τ x ≤ b
  · obtain ⟨hp, hlt⟩ := hb' x hx hy
    exact ⟨rises_blend hr1 (fin _).le hab hlt.le hp (hg x hx) (ht x hx).1,
      blend_lt (hlt.trans (hgle x)) (hgle x), bot⟩
  · have he := blend_right w.t g hc (not_le.mp hy) hab
    exact ⟨(hg x hx).congr he, he.self_of_nhds.trans_lt (hgle x), bot⟩

/-- Adjust at the terminal end to `1 - Ω`. -/
lemma second_clock (hr : 2 ≤ (r : ℕ∞ω)) {f : w.N → ℝ}
    (hf : ∀ x ∈ band w u ε,
      Rises w.N r (w.h.optRay u) f x ∧ f x < 1 ∧
      (x ∈ w.E → f =ᶠ[𝓝 x] w.t)) :
    ∃ t : w.N → ℝ, ∀ x ∈ band w u ε,
      Rises w.N r (w.h.optRay u) t x ∧
      (x ∈ w.E → t =ᶠ[𝓝 x] w.t) ∧
      (Ω x = 0 → t =ᶠ[𝓝 x] fun y => 1 - Ω y) := by
  have hr1 := (by decide : (1:ℕ∞ω) ≤ 2).trans hr
  let g x := 1 - Ω x
  let P y := Rises w.N r (w.h.optRay u) g y ∧ f y < g y ∧ y ∉ w.E
  have near x (hx : x ∈ band w u ε) (hx0 : Ω x ≤ 0) : ∀ᶠ y in 𝓝 x, P y := by
    have hz := hx0.antisymm (h.nonneg hx)
    obtain ⟨hc, hd⟩ := h.terminal x hx hz
    have hg : Rises w.N r (w.h.optRay u) g x := by
      apply rises_comp (s := fun y => 1 - y) hr1 hc (contDiffAt_const.sub contDiffAt_id)
      rw [((hasDerivAt_id' _).const_sub _).deriv, neg_one_mul]
      exact neg_pos.mpr hd
    have hlt : f x < g x := by simpa [g, hz] using (hf x hx).2.1
    exact (h.rises_near hw hr hx hg).and
      (((hf x hx).1.1.continuousAt.eventually_lt hg.1.continuousAt hlt).and
      (hw.ebox.closed.isOpen_compl.eventually_mem (show x ∉ w.E from
        fun he => (h.bot_pos hw hx he).not_ge hx0)))
  obtain ⟨b, hb, hb'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
    (nhdsWithin_le_nhds (tighten h.compact
      (fun x _ => (h.cont_omega x).continuousWithinAt) near))).exists
  obtain ⟨a, ha, hab⟩ := exists_between (show 0 < b from hb)
  have hab' := sub_lt_sub_left hab 1
  refine ⟨blend f g g (1 - b) (1 - a), fun x hx => ?_⟩
  have hc : ContinuousAt g x := continuousAt_const.sub (h.cont_omega x)
  have top := fun hz => blend_right f g hc (sub_lt_sub_left
    (show Ω x < a from Eq.trans_lt hz ha) _) hab'
  by_cases hy : Ω x ≤ b
  · obtain ⟨hp, hlt, hn⟩ := hb' x hx hy
    exact ⟨rises_blend hr1 (fin _).le hab' hlt.le (hf x hx).1 hp hp,
      fun he => (hn he).elim, top⟩
  · have he := blend_left f g hc (sub_lt_sub_left (not_le.mp hy) _) hab'
    exact ⟨(hf x hx).1.congr he, fun hm => he.trans ((hf x hx).2.2 hm), top⟩

lemma clock [ClockAPI] (hr : 2 ≤ (r : ℕ∞ω))
    (ht : ∀ x ∈ band w u ε, Rises w.N r (w.h.optRay u) τ x ∧
        0 ≤ τ x ∧ (τ x = 0 ↔ x ∈ w.E)) :
    ∃ T, TintClock w r Ω u ε T := by
  obtain ⟨_, hf⟩ := h.first_clock hw hr ht
  obtain ⟨t, h'⟩ := h.second_clock hw hr hf
  have hr1 := (by decide : (1:ℕ∞ω) ≤ 2).trans hr
  -- Compact direction constraint
  let V (x : w.N) : Tangent w.N := ⟨x, vector w.h u t x⟩
  have hv : ContinuousOn V (band w u ε) := fun x hx =>
    (vector_cd (h.dir _ hx) ⟨(h' x hx).1.1.of_le hr, (h' x hx).1.2⟩
      (hw.reg.of_le (by decide))).1.continuousAt.continuousWithinAt
  have hp {T : w.N → ℝ} {x} (hx : x ∈ band w u ε) :
      0 < (jac w.N line T (V x).base *ᵥ (V x).vec) 0 ↔
        0 < rate w.N (w.h.optRay u) T x := by
    change 0 < rate w.N (vector w.h u t) T x ↔ _
    rw [rate_smul T (show vector w.h u t x = _ from vector.eq_1 ..),
      mul_pos_iff_of_pos_left (inv_pos.mpr (h' x hx).1.2)]

  -- Keep values at both ends; even keep germs where the clock
  -- there is already smooth (in particular at the bottom).
  let B := band w u ε ∩ (w.E ∪ {x | Ω x = 0})
  have hb : IsClosed B :=
    h.compact.isClosed.inter (hw.ebox.closed.union
      (isClosed_eq (continuous_iff_continuousAt.mpr h.cont_omega) continuous_const))
  obtain ⟨T, hc, hT, he, -, he', hs⟩ := ClockAPI.smooth_clock hw.reg hr1 (fin _) h.compact
    (fun x hx => (h' x hx).1.1) (h.compact.image_of_continuousOn hv)
    (by rintro _ ⟨x, hx, rfl⟩; exact hx)
    (by rintro _ ⟨x, hx, rfl⟩; exact (hp hx).mpr (h' x hx).1.2)
    hb inter_subset_left
  have bottom {x} (hx : x ∈ band w u ε) (hxe : x ∈ w.E) : T =ᶠ[𝓝 x] w.t := by
    have eq := (h' x hx).2.1 hxe
    refine (he' _ ⟨hx, .inl hxe⟩ ?_).trans eq
    filter_upwards [eq.eventually_nhds, cd_t hw hxe] with _ he hc
    exact hc.congr_of_eventuallyEq he
  refine ⟨T, fun x hx => ⟨hc x hx, (hp hx).mp (hT _ (mem_image_of_mem _ hx))⟩,
    fun _ hx => bottom hx, ?_, ?_⟩
  · intro x hx hz
    rw [he ⟨hx, .inr hz⟩, ((h' x hx).2.2 hz).self_of_nhds]
    simp [hz]
  intro x hx smooth
  by_cases hxb : x ∈ B
  · rcases hxb.2 with hxe | hz
    · filter_upwards [(bottom hx hxe).eventually_nhds, cd_t hw hxe] with _ he hc
      exact hc.congr_of_eventuallyEq he
    · have st : ∀ᶠ y in 𝓝 x, CdAt w.N line ∞ t y := by
        filter_upwards [((h' x hx).2.2 hz).eventually_nhds, smooth hz] with _ he hc
        exact (cdAt_const.sub hc).congr_of_eventuallyEq he
      filter_upwards [(he' x hxb st).eventually_nhds, st] with _ he hc
      exact hc.congr_of_eventuallyEq he
  exact hs x ⟨hx, hxb⟩

end Tint

/-! ## Fold matching -/

namespace Outline

variable {u : Under} {Y : Tab} {o : Outline u Y}
  {t : Trim} {G : RadGraph} {U τ : Y.N → ℝ}
  {A : V 3 → ℝ} {δ hi a Λ : ℝ}
  {r : ℕ} {k : ℕ∞ω} {gi ge : Metric}

/-- Working before saturating down to the final width, but already on
a width `a` so small that the active levels launch clear of the bump. -/
structure Prep (o : Outline u Y) (t : Trim) (G : RadGraph)
    (U τ : Y.N → ℝ) (A : V 3 → ℝ) (δ hi a : ℝ)
    (Λ : ℝ) (r : ℕ) (k : ℕ∞ω) (gi ge : Metric) : Prop where
  br : o.Brush r t G U τ δ
  ok : o.Ok Λ k gi ge t
  frame : (o.world t).Frame
  front : FrontLabel G A hi
  pos : 0 < a
  width : a < δ/2
  small : a < hi
  seam : ∀ z ∈ topics u t.ann, cap a (U (o.mark z)) = cap a (A z)
  saturated : ∀ z, -1 ≤ radClock z → A z < -a

open Classical in
def color (o : Outline u Y) (a : ℝ) (U : Y.N → ℝ) (x : Y.N) : ℝ :=
  if x ∈ o.bTile.W then -a else cap a (U x)

def sectionPt (o : Outline u Y) (z : V 3) :=
  o.ec.symm (tx 0 z)

namespace Prep
open SmoothBranching.Extensions

variable (h : o.Prep t G U τ A δ hi a Λ r k gi ge)
include h
variable {x : Y.N} {z : V 3}

lemma width' : a < δ := h.width.trans (half_lt_self h.br.pos)

lemma seam_iff (hx : x ∈ o.foliage) :
    x ∈ o.kernel t ↔ x ∈ o.inner.entry := by
  rw [h.ok.inner_entry, ← h.ok.seam]
  exact and_iff_left_of_imp (fun hk =>
    hx.resolve_right (disjoint_left.mp h.ok.disjoint hk)) |>.symm

lemma ann (hz : tx 0 z ∈ t.ann) : z ∈ annulus :=
  (tx_mem_eCoords.mp (h.frame.ann_sub hz)).2

lemma ec (hz : tx 0 z ∈ t.ann) :
    (o.world t).ec (o.sectionPt z) = tx 0 z :=
  o.ec.right_inv (h.ok.ebox.target hz)

lemma section_in (hz : tx 0 z ∈ t.ann) :
    o.sectionPt z ∈ (o.world t).E ∩ (o.world t).Upper := by
  have he := h.frame.ebox.mapsTo_symm hz
  have hf := (h.frame.fold_e he).mpr (show (o.world t).t (o.sectionPt z) = 0 from by
    erw [Workspace.t, h.ec hz]; rfl)
  exact ⟨he, ⟨.slab, he⟩, hf.ge⟩

omit h in
lemma e_kernel (he : x ∈ (o.world t).E) : x ∈ o.kernel t := by
  obtain ⟨q, hq, rfl⟩ := he
  exact .inr ⟨q, core_of_switch hq, rfl⟩

lemma section_out (hx : x ∈ (o.world t).E ∩ (o.world t).Upper) :
    ∃ z, tx 0 z ∈ t.ann ∧ o.sectionPt z = x := by
  have he : o.ec x 0 = 0 :=
    (h.frame.fold_e hx.1).mp (le_antisymm (h.frame.fold_of_E hx.1) hx.2.2)
  have hz : tx 0 (sp (o.ec x)) = o.ec x := by simpa only [he] using tx_sp (o.ec x)
  refine ⟨sp (o.ec x), ?_, ?_⟩
  · rw [hz]
    exact h.frame.ebox.mapsTo hx.1
  · rw [sectionPt, hz]
    exact o.ec.left_inv (h.frame.ebox.source hx.1)

lemma section_match (hz : z ∈ labels t.ann) (hr : radClock z < -1) :
    z ∈ topics u t.ann ∧ tx 0 (invert z) ∈ t.ann ∧
      1 < radClock (invert z) ∧ o.sectionPt (invert z) = o.mark z := by
  have hl := (radClock_of_mem_labels t.ann_subset hz).le
  have hd : z ∈ baseDisk := hr.le.trans (by norm_num)
  have ha := invert_of_mem_labels t.ann_subset hz (hr.trans (by norm_num))
  refine ⟨h.ok.under.topic hz hd, ha, ?_, ?_⟩
  · rw [radClock_invert ⟨hl, hr.le.trans (by norm_num)⟩, lt_neg]
    exact hr
  · rw [sectionPt, h.ok.ec_symm ha, h.ok.mark_disk hd, mark_top hl (hr.le.trans (by norm_num))]

/-- Deep on this section, we are in the foliage and exactly matched via inversion. -/
lemma deep (hz : tx 0 z ∈ t.ann) (hr : 1 < radClock z) :
    o.sectionPt z ∈ o.foliage ∧
      cap a (U (o.sectionPt z)) = cap a (A (invert z)) := by
  have hb := Ioo_subset_Icc_self (radClock_annulus (h.ann hz))
  have hl := invert_mem_labels hz
  have hi' : radClock (invert z) < -1 := by rw [radClock_invert hb]; exact neg_lt_neg hr
  obtain ⟨ht, -, -, eq⟩ := h.section_match hl hi'
  rw [invert_invert hb] at eq
  rw [eq]
  exact ⟨.inl ((h.ok.seam.symm.subset (mem_image_of_mem _ ht)).2), h.seam _ ht⟩

lemma deep_avoids (hz : tx 0 z ∈ t.ann) (hr : 1 < radClock z) :
    o.sectionPt z ∉ o.bTile.W ∧ o.sectionPt z ∉ o.past := by
  rw [sectionPt, h.ok.ec_symm hz]
  have hc := switch_core hz
  constructor
  · rintro ⟨q, hq, eq⟩
    obtain rfl := h.ok.inj (bump_core _ hq) hc eq
    have hb := hq.2.2.2
    rw [radius, sp_switch, sp_tx] at hb
    exact hr.not_ge (hb.trans (by norm_num))
  · rw [h.ok.past_iff hc]
    change time (tx 0 z) ≠ 0
    rw [time_tx, sub_zero]
    exact (one_pos.trans hr).ne'

/-- Conversely on the seam a high enough label must launch deep. -/
lemma high (hx : x ∈ o.foliage) (hk : x ∈ o.kernel t) (hu : -a < U x) :
    ∃ z, tx 0 z ∈ t.ann ∧ 1 < radClock z ∧ o.sectionPt z = x := by
  obtain ⟨z, hz, rfl⟩ := h.ok.inner_entry.subset ((h.seam_iff hx).mp hk)
  replace hu := (rim_cap h.pos).mpr hu
  rw [h.seam z hz, rim_cap h.pos] at hu
  have hr := lt_of_not_ge fun he => (h.saturated z he).not_ge hu.le
  obtain ⟨-, ha, hri, eq⟩ := h.section_match hz.1 hr
  exact ⟨_, ha, hri, eq⟩

/-- Agreement of the saturated labels in the overlap with the bump. -/
lemma color_eq (hx : x ∈ o.foliage) : o.color a U x = cap a (U x) := by
  unfold color
  split
  next hb =>
    refine (cap_lo (not_lt.mp fun hu => ?_)).symm
    have hk : x ∈ o.kernel t := .inr (image_mono (bump_core _) hb)
    obtain ⟨z, hz, hr, rfl⟩ := h.high hx hk hu
    exact (h.deep_avoids hz hr).1 hb
  next => rfl

omit h in
lemma color_bump (hx : x ∈ o.bTile.W) : o.color a U x = -a := ite_eq_left hx

variable [LowerAPI] [Lor.PathTheory]

lemma foliage_or (hx : x ∈ (o.world t).Upper) :
    x ∈ o.bTile.W ∨ x ∈ o.foliage :=
  h.ok.upper_eq.subset hx

/-- Exact capped label on E's top. When that point doesn't touch
the foliage (the fold has been rounded there), the launch label
formula gives the same saturated value as on the bump. -/
lemma color_section (hz : tx 0 z ∈ t.ann) :
    o.color a U (o.sectionPt z) = cap a (A (invert z)) := by
  by_cases hr : 1 < radClock z
  · obtain ⟨hf, he⟩ := h.deep hz hr
    exact (h.color_eq hf).trans he
  · have hr' : -1 ≤ radClock (invert z) := by
      rw [radClock_invert (Ioo_subset_Icc_self (radClock_annulus (h.ann hz)))]
      exact neg_le_neg (le_of_not_gt hr)
    rw [cap_lo (h.saturated _ hr').le]
    have hx := h.section_in hz
    rcases h.foliage_or hx.2 with hb | hf
    · exact color_bump hb
    rw [h.color_eq hf]
    refine cap_lo (not_lt.mp fun hu => ?_)
    obtain ⟨z', hz', hd, eq⟩ := h.high hf (e_kernel hx.1) hu
    have he := congrArg (sp ∘ (o.world t).ec) eq
    erw [Function.comp_apply, Function.comp_apply, h.ec hz, h.ec hz', sp_tx, sp_tx] at he
    exact hr (he ▸ hd)

lemma color_cont : ContinuousOn (o.color a U) (o.world t).Upper := by
  rw [h.ok.upper_eq]
  exact (continuousOn_const.congr (fun _ hx => color_bump hx)).union_of_isClosed
    (((continuous_cap a).comp_continuousOn h.br.cont).congr (fun _ hx => h.color_eq hx))
    h.ok.closed_b (h.ok.inner_closed.union h.ok.outer_closed)

lemma color_leg (hx : x ∈ (o.world t).leg) : o.color a U x = -a := by
  rcases h.foliage_or hx.2 with hb|hf
  · exact color_bump hb
  rw [h.color_eq hf]
  have hp := h.ok.past_eq.subset hx.1
  refine cap_lo (not_lt.mp fun hu => ?_)
  obtain ⟨z, hz, hr, rfl⟩ := h.high hf (.inl hp) hu
  exact (h.deep_avoids hz hr).2 hp

lemma color_domain (hx : x ∈ (o.world t).Upper) (hu : o.color a U x < a) :
    x ∈ (o.world t).D := by
  rcases h.foliage_or hx with hb|hf
  · exact ⟨.bump, hb⟩
  · rw [h.color_eq hf, cap_rim h.pos] at hu
    exact h.br.mem_D x hf (hu.trans h.width')

variable {ε : ℝ} (he : ε < a)
include he

lemma band_eq : band (o.world t) (o.color a U) ε = o.paint U ε := by
  ext x
  constructor
  · rintro ⟨hx, hu⟩
    rcases h.foliage_or hx with hb|hf
    · rw [color_bump hb, abs_neg, abs_of_pos h.pos] at hu
      exact (he.not_ge hu).elim
    · rw [h.color_eq hf] at hu
      rw [cap_eq (abs_cap_lt_iff.mp (hu.trans_lt he)).le] at hu
      exact ⟨hf, hu⟩
  · rintro ⟨hf, hu⟩
    refine ⟨h.ok.upper_eq.symm.subset (.inr hf), ?_⟩
    rwa [h.color_eq hf, cap_eq (hu.trans he.le)]

lemma band_sub (hx : x ∈ band (o.world t) (o.color a U) ε) :
    x ∈ o.paint U (δ/2) := by
  obtain ⟨hf, hu⟩ := (h.band_eq he).subset hx
  exact ⟨hf, hu.trans (he.trans h.width).le⟩

lemma band_compact : IsCompact (band (o.world t) (o.color a U) ε) :=
  h.br.compact.of_isClosed_subset
    (h.color_cont.abs.preimage_isClosed_of_isClosed h.frame.closed_upper isClosed_Iic)
    fun _ hx => h.band_sub he hx

lemma band_entry (hx : x ∈ band (o.world t) (o.color a U) ε) :
    x ∈ o.inner.entry ↔ x ∈ (o.world t).E := by
  obtain ⟨hf, hu⟩ := (h.band_eq he).subset hx
  rw [← h.seam_iff hf]
  constructor
  · intro hk
    obtain ⟨z, hz, -, rfl⟩ := h.high hf hk (abs_lt.mp (hu.trans_lt he)).1
    exact (h.section_in hz).1
  · exact e_kernel

lemma band_germ (hx : x ∈ band (o.world t) (o.color a U) ε) :
    o.color a U =ᶠ[𝓝 x] U := by
  have hn : x ∉ o.bTile.W := by
    intro hb
    have hu := hx.2
    rw [color_bump hb, abs_neg, abs_of_pos h.pos] at hu
    exact he.not_ge hu
  have hc := (h.br.optical x (h.band_sub he hx)).self_of_nhds.cd.continuousAt.abs
  filter_upwards [h.ok.closed_b.isOpen_compl.mem_nhds hn, hc.eventually
    (gt_mem_nhds (((h.band_eq he).subset hx).2.trans_lt he))] with y hy hy'
  exact (ite_eq_right hy).trans (cap_eq hy'.le)

lemma ray_eq (hx : x ∈ band (o.world t) (o.color a U) ε) :
    Y.h.optRay (o.color a U) x = Y.h.optRay U x :=
  Lor.optRay_congr rfl (h.band_germ he hx)

lemma band_dir (hx : x ∈ band (o.world t) (o.color a U) ε) :
    Y.h.DirAt (o.color a U) x := by
  have hx' := h.band_sub he hx
  have hd : x ∈ (o.world t).D := h.color_domain hx.1 ((abs_le.mp hx.2).2.trans_lt he)
  have hn := (h.br.local_mem _ hx').self_of_nhds.mp hd
  have hu : Y.h.DirAt U x := by
    rcases hn.eq_or_lt with he | hp
    · exact (h.br.terminal _ hx' he.symm).2.2
    -- In the physical part the direction comes also from a regular metric.
    have hg : Y.g.Regular 1 (o.world t).P := h.frame.regular.of_le (by decide)
    have hm := h.ok.region.symm.subset ⟨hd, hp⟩
    refine ⟨_, ⟨_, hg.optRay_cd hm (h.br.optical x hx').self_of_nhds.cd⟩, ?_⟩
    filter_upwards [hg.isOpen.eventually_mem hm] with y hy
    have hp := h.ok.pos hy
    have hg' : Y.g.cone y = (Y.h.cone y).scale (Y.Ω y ^ 2)⁻¹ := by
      rw [Tab.g_cone, ite_eq_left hp]
    have hc := inv_pos.mpr (sq_pos_of_pos hp)
    refine ⟨_, hc, ?_⟩
    rw [Lor.optRay_scale (h.ok.ok.good.good _ (mem_univ y)) hc hg', smul_inv_smul₀ hc.ne']
  obtain ⟨V, hc, hv⟩ := hu
  refine ⟨V, hc, ?_⟩
  filter_upwards [hv, (h.band_germ he hx).eventually_nhds] with _ hv he'
  rwa [Lor.optRay_congr rfl he']

open World.Panel.FrontLabel

lemma tint (hp : 0 < ε) (hl : ∀ s : ℝ, |s| ≤ ε → Level t A s) :
    Tint (o.world t) r G Y.Ω (o.color a U) ε where
  pos := hp
  cont := h.color_cont
  mem_D _ hx hu := h.color_domain hx (hu.trans_lt he)
  leg _ hx := (h.color_leg hx).trans_lt (neg_lt_neg he)
  comparable := by
    obtain ⟨C, hc, hb⟩ := h.front.comparable hp (he.trans h.small)
    refine ⟨C, hc, fun x hx => ?_⟩
    obtain ⟨z, hz, rfl⟩ := h.section_out hx
    rw [h.color_section hz, cap_cap he.le, h.ec hz]
    exact hb z (h.ann hz)
  launch := by
    let p (y : ℝ × sph 2) := o.sectionPt (FrontLabel.launch A (y.1, y.2.val))
    refine ⟨p, ?_, ?_⟩
    · rintro ⟨s, θ⟩ hs
      have l := hl s hs
      have hθ : rad θ.val = 1 := sph.rad_incl θ
      have hz := t.phys_subset (l.phys hθ)
      refine ⟨?_, h.section_in hz, ?_, ?_⟩
      · have hc : CdAt (line ×ᵐ sph 2) (line ×ᵐ flat 3) 1
            (fun y => (y.1, y.2.val)) (s, θ) :=
          (cdAt_fst (reg_line _)).prodMk ((sph.cd_incl _ _).comp _
            (cdAt_snd (sph.reg _ _ _)))
        have hlaunch := (cdAt_iff_contDiffAt (line ×ᵐ flat 3) (flat 4)).mpr
          (contDiffAt_const (c := (0 : ℝ)) |>.tx (l.cd hθ))
        exact ((h.ok.ebox.chart.symm_cdAt (h.ok.ebox.target hz)).of_le (by decide)).comp _
          (hlaunch.comp _ hc)
      · exact (h.color_section hz).trans
          ((congrArg (cap a) (l.eq hθ)).trans (cap_eq (hs.trans he.le)))
      · rw [show (o.world t).ec (p (s, θ)) = _ from h.ec hz, sp_tx]
        exact l.angle hθ
    · intro x hx hxE
      obtain ⟨z, hz, rfl⟩ := h.section_out ⟨hxE, hx.1⟩
      have hu := hx.2
      rw [h.color_section hz] at hu
      have hlt := abs_cap_lt_iff.mp (hu.trans_lt he)
      rw [cap_eq hlt.le] at hu
      let θ : sph 2 := ⟨angle z, rad_eq_one.mp (rad_angle _)⟩
      exact ⟨(A (invert z), θ), hu, congrArg o.sectionPt (h.front.recover (h.ann hz)
        ((abs_le.mp hlt.le).2.trans h.small.le) rfl)⟩
  compact := h.band_compact he
  optical x hx := by
    filter_upwards [h.br.optical _ (h.band_sub he hx), (h.band_germ he hx).eventually_nhds]
      with _ ho he'
    exact ho.congr rfl he'
  dir _ := h.band_dir he
  local_mem _ hx := h.br.local_mem _ (h.band_sub he hx)
  phys _ hx := by
    rw [h.ok.region]
    exact and_iff_right (h.color_domain hx.1 ((abs_le.mp hx.2).2.trans_lt he))
  cont_omega x := (h.ok.ok.cd x (mem_univ x)).continuousAt
  terminal x hx hz := by
    obtain ⟨hc, hd, -⟩ := h.br.terminal _ (h.band_sub he hx) hz
    refine ⟨hc, ?_⟩
    change rate Y.N (Y.h.optRay _) _ _ < 0
    erw [rate, h.ray_eq he hx]
    exact hd

lemma start [ClockAPI] (hr : 2 ≤ (r : ℕ∞ω)) (hp : 0 < ε)
    (hl : ∀ s : ℝ, |s| ≤ ε → Level t A s) :
    ∃ f T : Y.N → ℝ,
      Tint (o.world t) r G Y.Ω f ε ∧ TintClock (o.world t) r Y.Ω f ε T ∧
      ∀ x ∈ o.foliage, cap ε (f x) = cap ε (U x) := by
  have hf := h.tint he hp hl
  obtain ⟨T, hT⟩ := hf.clock (τ := τ) h.frame hr (by
    intro x hx
    have hx' := h.band_sub he hx
    obtain ⟨h1, h2⟩ := h.br.start _ hx'
    refine ⟨⟨h.br.cd _ hx', ?_⟩, h1, h2.trans (h.band_entry he hx)⟩
    change 0 < rate Y.N (Y.h.optRay _) _ _
    erw [rate, h.ray_eq he hx]
    exact h.br.advance _ hx')
  exact ⟨_, _, hf, hT, fun x hx =>
    (congrArg (cap ε) (h.color_eq hx)).trans (cap_cap he.le _)⟩

end Prep

/-- From the optical data, for sufficiently small apertures we get a
fully matched tint with the normalized clock. The ODE argument will
then be intrinsic to this geometry on the upper sector. -/
theorem Brush.tint [LowerAPI] [Lor.PathTheory] [ClockAPI]
    (hb : o.Brush r t G U τ δ) (hr : 2 ≤ r)
    (ho : o.Ok Λ k gi ge t) (hw : (o.world t).Frame) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ f T : Y.N → ℝ,
      Tint (o.world t) r G Y.Ω f ε ∧ TintClock (o.world t) r Y.Ω f ε T ∧
      ∀ x ∈ o.foliage, cap ε (f x) = cap ε (U x) := by
  obtain ⟨A, hi, hf, he⟩ := hb.entry
  have hn : Tendsto (fun a : ℝ => -a) (𝓝[>] 0) (𝓝 0) := by
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).neg)
  obtain ⟨a, ⟨hpos, hwid⟩, ⟨_, hsmall⟩, hsat⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (half_pos hb.pos))).and
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hf.pos)).and (hn.eventually hf.rear))).exists
  have hp : o.Prep t G U τ A δ hi a Λ r k gi ge :=
    ⟨hb, ho, hw, hf, hpos, hwid, hsmall,
      fun z hz => cap_mono (hwid.trans (half_lt_self hb.pos)).le (he z hz), hsat⟩
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp (hf.levels ho.trim hb.covers)
  filter_upwards [Ioo_mem_nhdsGT hpos, Ioo_mem_nhdsGT hd] with ε hε hε'
  exact hp.start hε.2 (by exact_mod_cast hr) hε.1
    (fun s hs => h (by simpa using hs.trans_lt hε'.2))

end Outline

/-! ## The optical flow -/

/-- Bundle the setup. -/
structure Painting (w : Workspace) where
  r : ℕ
  hr : 2 ≤ (r : ℕ∞ω)
  G : RadGraph
  Ω : w.N → ℝ
  u : w.N → ℝ
  T : w.N → ℝ
  ε : ℝ
  frame : w.Frame
  tint : Tint w r G Ω u ε
  clock : TintClock w r Ω u ε T

namespace Painting

variable {w : Workspace} (p : Painting w)
variable {x : w.N} {s t : ℝ}

def K := band w p.u p.ε

def V := vector w.h p.u p.T

include p in
lemma reg₁ : Reg w.N 1 := p.frame.reg.of_le (by decide)
include p in
lemma reg₂ : Reg w.N 2 := p.frame.reg.of_le (by decide)

def valid :=
  interior {x |
    w.h.OpticAt p.u x ∧
    Rises w.N 2 (w.h.optRay p.u) p.T x ∧
    CdAt w.N (w.N.TM p.reg₂) 1 (fun y => ⟨y, p.V y⟩) x}

/-- Use the autonomous ODE where all the identities and regularity
hold; in particular, always near the band. -/
def evo := mode w.N (Prod.snd ⁻¹' p.valid) (p.V ∘ Prod.snd)

lemma opt (hx : x ∈ p.valid) : w.h.OpticAt p.u x :=
  (interior_subset hx).1
lemma rate_pos (hx : x ∈ p.valid) : 0 < rate w.N (w.h.optRay p.u) p.T x :=
  (interior_subset hx).2.1.2
lemma cdT (hx : x ∈ p.valid) : CdAt w.N line 2 p.T x :=
  (interior_subset hx).2.1.1

lemma valid_K (hx : x ∈ p.K) : x ∈ p.valid := by
  obtain ⟨hc, hp⟩ := p.clock.rises x hx
  obtain ⟨hV, hp⟩ := vector_cd (p.tint.dir x hx) ⟨hc.of_le p.hr, hp⟩ p.reg₂
  exact mem_interior_iff_mem_nhds.mpr
    ((p.tint.optical x hx).and
      ((((hc.of_le p.hr).eventually p.reg₂ reg_line (by decide)).and hp).and
        (hV.eventually p.reg₁ (reg_TM p.reg₂ p.reg₂) (by decide))))

lemma field (hx : x ∈ p.valid) (t : ℝ) (y : w.N)
    (hy : x ∈ (w.N.chart y).source) :
    ContDiffAt ℝ 1 (modeField w.N (p.V ∘ Prod.snd) (w.N.chart y)) (t, w.N.chart y x) := by
  let e := w.N.chart y
  have hc := (interior_subset hx).2.2.tangentCoord hy
  rw [← e.left_inv hy] at hc
  have hc' := hc.comp _ (cdAt_chart_symm (p.reg₁ x) hy)
  exact ((cdAt_flat_iff.mp hc').comp (t, e x) contDiffAt_snd)

lemma good : p.evo.Good :=
  mode_good_of_contDiffAt (isOpen_interior.preimage continuous_snd)
    fun z hz => p.field hz z.1 _ (w.N.mem _)

lemma cd_flow (hl : p.evo.Lives s x t) :
    CdAt (line ×ᵐ w.N ×ᵐ line) w.N 1 p.evo.flowMap (s, x, t) :=
  p.good.cdAt_flowMap hl le_rfl (by decide)
    (fun _ ht => p.field (p.good.finish (p.good.uIcc_life hl ht)) _)
    (fun _ _ => p.reg₁ _)

lemma vel (hl : p.evo.Lives s x t) :
    HasVelAt w.N (p.evo.flow s x) (p.V (p.evo.flow s x t)) t :=
  p.good.hasVelAt hl

lemma end_valid (hl : p.evo.Lives s x t) : p.evo.flow s x t ∈ p.valid :=
  p.good.finish hl

lemma rate_V (f : w.N → ℝ) :
    rate w.N p.V f x = (rate w.N (w.h.optRay p.u) p.T x)⁻¹ *
      rate w.N (w.h.optRay p.u) f x :=
  rate_smul _ rfl

lemma rate_T (hx : x ∈ p.valid) : rate w.N p.V p.T x = 1 := by
  rw [rate_V, inv_mul_cancel₀ (p.rate_pos hx).ne']

lemma rate_u (hx : x ∈ p.valid) : rate w.N p.V p.u x = 0 := by
  rw [rate_V, show rate w.N _ p.u x = 0 from (p.opt hx).vel, mul_zero]

lemma deriv (hl : p.evo.Lives s x t) {f : w.N → ℝ}
    (hf : CdAt w.N line 1 f (p.evo.flow s x t)) :
    HasDerivAt (f ∘ p.evo.flow s x) (rate w.N p.V f (p.evo.flow s x t)) t :=
  hasVelAt_line_iff.mp ((hf.hasJacAt le_rfl).comp_hasVelAt _ (p.vel hl))

lemma constant (hl : p.evo.Lives s x t) (f : ℝ → ℝ)
    (hd : ∀ u, p.evo.Lives s x u → HasDerivAt f 0 u) :
    f t = f s :=
  (p.good.isOpen_life s x).is_const_of_deriv_eq_zero
    (p.good.isPreconnected_life s x)
    (fun _ hu => (hd _ hu).differentiableAt.differentiableWithinAt)
    (fun _ hu => (hd _ hu).deriv) hl (p.good.lives_refl (p.good.start hl))

lemma T_flow (hl : p.evo.Lives s x t) (hx : p.T x = s) :
    p.T (p.evo.flow s x t) = t := by
  have he := p.constant hl (fun u => p.T (p.evo.flow s x u) - u) (by
    intro u hu
    have hd := (p.deriv hu ((p.cdT (p.end_valid hu)).of_le (by decide))).sub (hasDerivAt_id' u)
    rw [p.rate_T (p.end_valid hu), sub_self] at hd
    exact hd)
  rwa [Evolution.flow_self, hx, sub_self, sub_eq_zero] at he

lemma u_flow (hl : p.evo.Lives s x t) : p.u (p.evo.flow s x t) = p.u x := by
  have he := p.constant hl (fun u => p.u (p.evo.flow s x u)) (by
    intro u hu
    have hd := p.deriv hu ((p.opt (p.end_valid hu)).cd.of_le (by decide))
    rw [p.rate_u (p.end_valid hu)] at hd
    exact hd)
  rwa [Evolution.flow_self] at he

lemma rate_Ω (hx : x ∈ p.K) (hz : p.Ω x = 0) : rate w.N p.V p.Ω x < 0 := by
  rw [rate_V]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (p.rate_pos (p.valid_K hx)))
    (p.tint.terminal _ hx hz).2

/-! ### Propagate exactly to both ends -/

lemma bottom (hx : x ∈ p.K) (he : x ∈ w.E) : p.T x = 0 :=
  (p.clock.bottom _ hx he).self_of_nhds.trans (Tint.t_bottom p.frame hx he)

/-- Friendliness of the bottom edge. The active band lies away
from the past and I. Near its bottom we need only test the sign
of the clock (there, chamber time) within the workspace. -/
lemma near_upper (hx : x ∈ p.K) :
    ∀ᶠ y in 𝓝 x, 0 ≤ p.Ω y → (x ∈ w.E → 0 ≤ p.T y) → y ∈ w.Upper := by
  have hp : x ∉ w.Past := fun hp =>
    (p.tint.leg x ⟨hp, hx.1⟩).not_ge (abs_le.mp hx.2).1
  have hi : x ∉ w.I := fun hi => hp (p.frame.corner.mp ⟨hi, hx.1⟩).1
  have he : ∀ᶠ y in 𝓝 x, y ∈ w.E → x ∈ w.E ∧ p.T y = w.t y := by
    by_cases h : x ∈ w.E
    · filter_upwards [p.clock.bottom _ hx h] with _ he _ using ⟨h, he⟩
    · filter_upwards [p.frame.ebox.closed.isOpen_compl.mem_nhds h] with _ he h using (he h).elim
  filter_upwards [he, p.tint.local_mem x hx,
    p.frame.closed_past.isOpen_compl.mem_nhds hp,
    p.frame.ibox.closed.isOpen_compl.mem_nhds hi] with y he hm hp hi hy ht
  have h := p.frame.cover (p.frame.DW (hm.mpr hy))
  rcases (h.resolve_left hp).resolve_left hi with he' | hu
  · obtain ⟨hb, eq⟩ := he he'
    exact (p.frame.upper_iff he').mpr (le_antisymm (p.frame.t_nonpos he')
      ((ht hb).trans_eq eq))
  exact hu

lemma near_top (hl : p.evo.Lives s x t) (hs : p.T x = s)
    (hk : p.evo.flow s x t ∈ p.K) :
    ∀ᶠ v in 𝓝 t, (p.Ω (p.evo.flow s x t) = 0 → v ≤ 1) → 0 ≤ p.Ω (p.evo.flow s x v) := by
  rcases (p.tint.nonneg hk).eq_or_lt with hz | hp
  · have hd := p.deriv hl ((p.tint.terminal _ hk hz.symm).1.of_le
      ((by decide : (1:ℕ∞ω) ≤ 2).trans p.hr))
    filter_upwards [eventually_nhdsWithin_iff.mp
      (hd.tendsto_slope.eventually (gt_mem_nhds (p.rate_Ω hk hz.symm)))] with v hv h
    have ht := (p.T_flow hl hs).symm.trans (p.clock.top _ hk hz.symm)
    rcases ((h hz.symm).trans_eq ht.symm).eq_or_lt with rfl | hvt
    · exact hz.le
    specialize hv hvt.ne
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, ← hz, sub_zero,
      div_lt_iff_of_neg (sub_neg.mpr hvt), zero_mul] at hv
    exact hv.le
  · filter_upwards [((p.tint.cont_omega _).comp
      (p.good.continuousAt_flow hl)).eventually (lt_mem_nhds hp)] with _ h _ using h.le

lemma near_K (hl : p.evo.Lives s x t) (hs : p.T x = s)
    (hk : p.evo.flow s x t ∈ p.K) :
    ∀ᶠ v in 𝓝 t, (p.evo.flow s x t ∈ w.E → 0 ≤ v) →
      (p.Ω (p.evo.flow s x t) = 0 → v ≤ 1) →
        p.evo.Lives s x v ∧ p.evo.flow s x v ∈ p.K := by
  filter_upwards [p.near_top hl hs hk, (p.good.isOpen_life s x).mem_nhds hl,
    (p.good.continuousAt_flow hl).eventually (p.near_upper hk)] with v hv hl' hu hb ht
  refine ⟨hl', hu (hv ht) (fun he => (hb he).trans_eq (p.T_flow hl' hs).symm), ?_⟩
  rw [p.u_flow hl', ← p.u_flow hl]
  exact hk.2

lemma near_start (hx : x ∈ p.K) :
    ∀ᶠ v in 𝓝 (p.T x), (x ∈ w.E → 0 ≤ v) → (p.Ω x = 0 → v ≤ 1) →
      ∃ y ∈ p.K, p.T y = v := by
  have hk : p.evo.flow (p.T x) x (p.T x) ∈ p.K := (p.evo.flow_self ..).symm ▸ hx
  have h := p.near_K (p.good.lives_refl (p.valid_K hx)) rfl hk
  simp only [Evolution.flow_self] at h
  filter_upwards [h] with v hv hb ht
  exact ⟨_, (hv hb ht).2, p.T_flow (hv hb ht).1 rfl⟩

lemma min_bottom (hx : x ∈ p.K) (hm : IsMinOn p.T p.K x) : x ∈ w.E := by
  by_contra hn
  obtain ⟨v, hv, h⟩ := ((eventually_mem_nhdsWithin (s := Iio (p.T x))).and
    ((p.near_start hx).filter_mono nhdsWithin_le_nhds)).exists
  change v < p.T x at hv
  obtain ⟨y, hy, eq⟩ := h (fun he => (hn he).elim)
    (fun hz => hv.le.trans_eq (p.clock.top x hx hz))
  exact hv.not_ge ((hm hy).trans_eq eq)

lemma max_top (hx : x ∈ p.K) (hm : IsMaxOn p.T p.K x) : p.Ω x = 0 := by
  by_contra hn
  obtain ⟨v, hv, h⟩ := ((eventually_mem_nhdsWithin (s := Ioi (p.T x))).and
    ((p.near_start hx).filter_mono nhdsWithin_le_nhds)).exists
  change p.T x < v at hv
  obtain ⟨y, hy, eq⟩ := h (fun he => (p.bottom hx he).symm.trans_le hv.le)
    (fun hz => (hn hz).elim)
  exact hv.not_ge (eq.symm.trans_le (hm hy))

lemma range (hx : x ∈ p.K) : p.T x ∈ Icc 0 1 := by
  have hc : ContinuousOn p.T p.K :=
    fun _ hy => (p.cdT (p.valid_K hy)).continuousAt.continuousWithinAt
  obtain ⟨_, hy, hm⟩ := p.tint.compact.exists_isMinOn ⟨_, hx⟩ hc
  obtain ⟨_, hz, hM⟩ := p.tint.compact.exists_isMaxOn ⟨_, hx⟩ hc
  exact ⟨(p.bottom hy (p.min_bottom hy hm)).symm.trans_le (hm hx),
    (hM hx).trans_eq (p.clock.top _ hz (p.max_top hz hM))⟩

lemma bottom_iff (hx : x ∈ p.K) : x ∈ w.E ↔ p.T x = 0 :=
  ⟨p.bottom hx, fun he => p.min_bottom hx fun _ hy => he.trans_le (p.range hy).1⟩

lemma top_iff (hx : x ∈ p.K) : p.Ω x = 0 ↔ p.T x = 1 :=
  ⟨p.clock.top _ hx, fun he => p.max_top hx fun _ hy => (p.range hy).2.trans_eq he.symm⟩

/-- Both ways to both ends. -/
lemma travel (hx : x ∈ p.K) (hs : p.T x = s) (ht : t ∈ Icc 0 1) :
    p.evo.Lives s x t ∧ p.evo.flow s x t ∈ p.K := by
  let P v := p.evo.Lives s x v ∧ p.evo.flow s x v ∈ p.K
  refine Evolution.induction_clopen isPreconnected_Icc
    (show s ∈ Icc 0 1 by rw [← hs]; exact p.range hx) P
    ⟨p.good.lives_refl (p.valid_K hx), (p.evo.flow_self ..).symm ▸ hx⟩ ?_ ?_ t ht
  · rintro y - ⟨hl, hk⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [p.near_K hl hs hk] with _ h hz using h (fun _ => hz.1) (fun _ => hz.2)
  · intro y _ hf
    let l := 𝓝[{z | P z}] y
    have : l.NeBot := frequently_mem_iff_neBot.mp (hf.filter_mono nhdsWithin_le_nhds)
    have he : ∀ᶠ z in l, P z := self_mem_nhdsWithin
    have hl := p.good.lives_of_frequently_isCompact (he.mono fun _ h => h.1)
      (show Tendsto id l (𝓝 y) from nhdsWithin_le_nhds)
      p.tint.compact (fun _ hk => p.valid_K hk) (he.mono fun _ h => h.2).frequently
    exact ⟨hl, p.tint.compact.isClosed.mem_of_tendsto
      ((p.good.continuousAt_flow hl).mono_left nhdsWithin_le_nhds)
      (he.mono fun _ h => h.2)⟩

/-! ### Coordinates -/

def base := p.tint.launch.choose

variable {z : ℝ × sph 2}

lemma base_cd (hz : |z.1| ≤ p.ε) :
    CdAt (line ×ᵐ sph 2) w.N 1 p.base z :=
  (p.tint.launch.choose_spec.1 z hz).1

lemma base_props (hz : |z.1| ≤ p.ε) :
    p.base z ∈ p.K ∧ p.T (p.base z) = 0 ∧ p.u (p.base z) = z.1 ∧
      angle (sp (w.ec (p.base z))) = z.2.val := by
  obtain ⟨-, hx, hu, ha⟩ := p.tint.launch.choose_spec.1 z hz
  have hk : p.base z ∈ p.K := ⟨hx.2, (congrArg _ hu).trans_le hz⟩
  exact ⟨hk, p.bottom hk hx.1, hu, ha⟩

def mark (w : Workspace) (x : w.N) : sph 2 :=
  ⟨angle (sp (w.ec x)), rad_eq_one.mp (rad_angle _)⟩

include p in
lemma mark_cd (hx : x ∈ w.E) : CdAt w.N (sph 2) 1 (mark w) x := by
  have hm := p.frame.ann_sub (p.frame.ebox.mapsTo hx)
  have hn : sp (w.ec x) ≠ 0 :=
    rad_pos_iff.mp (rim_pos.trans_le hm.2.1)
  exact sph.cdAt_iff_incl.mpr
    ((cdAt_flat_iff.mpr ((contDiffAt_angle hn).comp _ contDiff_sp.contDiffAt)).comp x
      ((p.frame.ebox.chart.cdAt (p.frame.ebox.source hx)).of_le (by decide)))

def arg (q : Strip.model) : ℝ × w.N × ℝ := (0, p.base (q.1, q.2.2), q.2.1)

def strip : Strip w.N where
  ε := p.ε
  u := cap p.ε ∘ p.u
  T := p.T
  L x := mark w (p.evo.flow (p.T x) x 0)
  F := p.evo.flowMap ∘ p.arg

/-- Dummy indexing data; only Ω, aperture and the launch label are used. -/
def sky : Sky w.N where
  Ω := p.Ω
  top := p.ε + 1
  e z := p.base (cap p.ε z.1, z.2)
  lapse _ := 0

variable {q : Strip.model}

/-- Ambient hypotheses to work in the strip chart. -/
def Here (q : Strip.model) : Prop :=
  |q.1| < p.ε ∧ p.evo.Lives 0 (p.base (q.1, q.2.2)) q.2.1

lemma travel_q (hq : q ∈ p.strip.dom) :
    p.evo.Lives 0 (p.base (q.1, q.2.2)) q.2.1 ∧ p.strip.F q ∈ p.K := by
  obtain ⟨hk, ht, -⟩ := p.base_props (z := (q.1, q.2.2)) hq.1.le
  exact p.travel hk ht hq.2

lemma here (hq : q ∈ p.strip.dom) : p.Here q := ⟨hq.1, (p.travel_q hq).1⟩

lemma F_K (hq : q ∈ p.strip.dom) : p.strip.F q ∈ p.K := (p.travel_q hq).2

lemma F_valid (hq : p.Here q) : p.strip.F q ∈ p.valid := p.end_valid hq.2

lemma F_u (hq : p.Here q) : p.u (p.strip.F q) = q.1 :=
  (p.u_flow hq.2).trans (p.base_props hq.1.le).2.2.1

lemma F_T (hq : p.Here q) : p.T (p.strip.F q) = q.2.1 :=
  p.T_flow hq.2 (p.base_props hq.1.le).2.1

lemma arg_cd (hq : p.Here q) :
    CdAt Strip.model (line ×ᵐ w.N ×ᵐ line) 1 p.arg q := by
  have hc : CdAt Strip.model Strip.model 1 id q :=
    reg_line.prod (reg_line.prod (sph.reg _ _)) q
  exact cdAt_const.prodMk
    (((p.base_cd (z := (q.1, q.2.2)) hq.1.le).comp q
      (hc.fst.prodMk hc.snd.snd)).prodMk hc.snd.fst)

lemma nhds (hq : p.Here q) : ∀ᶠ z in 𝓝 q, p.Here z :=
  (continuousAt_fst.abs.eventually (gt_mem_nhds hq.1)).and
    ((p.arg_cd hq).continuousAt (p.good.isOpen_flowSet.mem_nhds hq.2))

lemma left_inv (hq : p.Here q) : p.strip.coord (p.strip.F q) = q := by
  change (cap p.ε (p.u (p.strip.F q)), p.T (p.strip.F q),
    mark w (p.evo.flow (p.T (p.strip.F q)) (p.strip.F q) 0)) = q
  have he : p.evo.flow q.2.1 (p.strip.F q) 0 = p.base (q.1, q.2.2) := p.good.flow_back hq.2
  have hm : mark w (p.base (q.1, q.2.2)) = q.2.2 :=
    Subtype.ext (p.base_props hq.1.le).2.2.2
  rw [p.F_u hq, p.F_T hq, cap_eq hq.1.le, he, hm]

lemma F_cd (hq : p.Here q) :
    CdAt Strip.model w.N 1 p.strip.F q := by
  change CdAt _ _ _ (p.evo.flowMap ∘ p.arg) q
  exact (p.cd_flow hq.2).comp _ (p.arg_cd hq)

lemma cap_germ (hq : p.Here q) :
    p.strip.u =ᶠ[𝓝 (p.strip.F q)] p.u := by
  have hx := p.opt (p.F_valid hq)
  have he : |p.u (p.strip.F q)| < p.ε := by rw [p.F_u hq]; exact hq.1
  filter_upwards [hx.cd.continuousAt.abs.eventually (gt_mem_nhds he)] with _ h using cap_eq h.le

lemma coord_cd (hq : q ∈ p.strip.dom) :
    CdAt w.N Strip.model 1 p.strip.coord (p.strip.F q) := by
  let x := p.strip.F q
  have hk : x ∈ p.K := p.F_K hq
  have hx := p.valid_K hk
  obtain ⟨hl, hb⟩ := p.travel hk rfl (t := 0) ⟨le_rfl, zero_le_one⟩
  have he := (p.bottom_iff hb).mpr (p.T_flow hl rfl)
  have ht := (p.cdT hx).of_le (by decide : (1:ℕ∞ω) ≤ 2)
  have hc : CdAt w.N (line ×ᵐ w.N ×ᵐ line) 1 (fun x => (p.T x, x, 0)) x :=
    ht.prodMk ((p.reg₁ _).prodMk cdAt_const)
  have hd := (p.cd_flow hl).comp x hc
  have hd' := (p.mark_cd he).comp x hd
  exact (((p.opt hx).cd.of_le (by decide)).congr_of_eventuallyEq
    (p.cap_germ (p.here hq))).prodMk (ht.prodMk hd')

lemma image :
    p.strip.F '' p.strip.dom = {x ∈ w.Upper | |p.strip.u x| < p.strip.ε} := by
  ext x
  rw [mem_ofPred, show (|p.strip.u x| < p.strip.ε) = (|p.u x| < p.ε) from
    propext abs_cap_lt_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [p.F_u (p.here hq)]
    exact ⟨(p.F_K hq).1, hq.1⟩
  · rintro ⟨hu, ha⟩
    have hk : x ∈ p.K := ⟨hu, ha.le⟩
    obtain ⟨hl, hb⟩ := p.travel hk rfl (t := 0) ⟨le_rfl, zero_le_one⟩
    obtain ⟨z, hz, he⟩ := p.tint.launch.choose_spec.2 _ hb
      ((p.bottom_iff hb).mpr (p.T_flow hl rfl))
    change p.base z = _ at he
    have hz' : |z.1| < p.ε := by
      rw [← (p.base_props hz).2.2.1, he, p.u_flow hl]
      exact ha
    refine ⟨(z.1, p.T x, z.2), ⟨hz', p.range hk⟩, ?_⟩
    change p.evo.flow 0 (p.base z) (p.T x) = x
    rw [he, p.good.flow_back hl]

lemma eq_vel (hq : p.Here q) :
    p.strip.vel q = p.V (p.strip.F q) :=
  (p.vel hq.2).vel

lemma causal (hq : p.Here q) :
    w.h.causal (p.strip.F q) (p.strip.vel q) := by
  rw [p.eq_vel hq]
  have hx := p.F_valid hq
  exact Cone.causal.smul (p.opt hx).causal (inv_pos.mpr (p.rate_pos hx)).le

lemma central {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (θ : sph 2) :
    (0, t, θ) ∈ p.strip.dom :=
  ⟨(abs_zero (α := ℝ)).trans_lt p.tint.pos, ht⟩

lemma isStrip : w.IsStrip p.G p.sky p.strip where
  pos := p.tint.pos
  continuousOn := (continuous_cap _).comp_continuousOn p.tint.cont
  bound _ _ := abs_cap p.tint.pos.le _
  mem_D _ hx h := p.tint.mem_D _ hx ((cap_rim p.tint.pos).mp h).le
  image := p.image
  cd _ hq := p.F_cd (p.here hq)
  cd_coord _ := p.coord_cd
  left _ hq := (p.nhds (p.here hq)).mono fun _ => p.left_inv
  causal _ hq := p.causal (p.here hq)
  optical q hq := by
    have hx := p.F_valid (p.here hq)
    refine ⟨_, p.rate_pos hx, fun v => ?_⟩
    rw [p.eq_vel (p.here hq), jac_congr (p.cap_germ (p.here hq)),
      Lor.optRay_eq (p.opt hx).good, V, vector, bil_smul_left,
      neg_mul, mul_inv_cancel_left₀ (p.rate_pos hx).ne']
  bottom q hq := by rw [p.bottom_iff (p.F_K hq), p.F_T (p.here hq)]
  label q hq ht := by
    have he : p.strip.F q = p.base (q.1, q.2.2) := by
      change p.evo.flow 0 (p.base (q.1, q.2.2)) q.2.1 = _
      rw [ht, Evolution.flow_self]
    rw [he]
    exact (p.base_props hq.1.le).2.2.2
  comparable := p.tint.comparable
  leg _ hx := cap_lo (p.tint.leg _ hx).le
  phys q hq := by
    have hk := p.F_K hq
    rw [p.tint.phys _ hk, (p.tint.nonneg hk).lt_iff_ne, ne_comm,
      hq.2.2.lt_iff_ne, ne_eq, (p.top_iff hk).not, p.F_T (p.here hq)]
  transverse q hq ht := by
    rw [p.eq_vel (p.here hq)]
    exact p.rate_Ω (p.F_K hq)
      ((p.top_iff (p.F_K hq)).mpr ((p.F_T (p.here hq)).trans ht))
  top := lt_add_one _
  label_scri q _ := by
    change cap p.ε (p.u (p.base (cap p.ε q.1, q.2))) = cap p.ε q.1
    rw [(p.base_props (z := (cap p.ε q.1, q.2)) (abs_cap p.tint.pos.le _)).2.2.1]
    exact cap_cap le_rfl _
  smooth_T t ht θ := by
    have hq := p.central ⟨ht.1, ht.2.le⟩ θ
    have hk := p.F_K hq
    have hn := (p.top_iff hk).not.mpr ((p.F_T (p.here hq)).trans_lt ht.2).ne
    exact (p.clock.smooth _ hk fun h => (hn h).elim).self_of_nhds
  clock θ :=
    have hq := p.central ⟨le_rfl, zero_le_one⟩ θ
    have hk := p.F_K hq
    p.clock.bottom _ hk ((p.bottom_iff hk).mpr (p.F_T (p.here hq)))

lemma through : w.Through p.r p.Ω p.strip := by
  have hq := p.central ⟨zero_le_one, le_rfl⟩
  refine ⟨fun θ => (p.nhds (p.here (hq θ))).mono fun _ => p.causal, fun θ => ?_,
    fun θ => (p.clock.rises _ (p.F_K (hq θ))).1,
    fun θ h => p.clock.smooth _ (p.F_K (hq θ)) (fun _ => h)⟩
  filter_upwards [p.tint.optical _ (p.F_K (hq θ)),
    (p.cap_germ (p.here (hq θ))).eventually_nhds] with _ ho he
  exact (ho.congr rfl he).wTimeAt

end Painting

public theorem makeBrushAPI [LowerAPI] [Lor.PathTheory] [ClockAPI] : BrushAPI where
  launch {u Y o r t G U τ δ} h hr Λ k gi ge ho hw := by
    filter_upwards [h.tint hr ho hw] with ε hε
    obtain ⟨f, T, hf, hc, he⟩ := hε
    let p : Painting (o.world t) := ⟨r, by exact_mod_cast hr, G, Y.Ω, f, T, ε, hw, hf, hc⟩
    exact ⟨p.strip, rfl, he, ⟨p.sky, rfl, p.isStrip⟩, p.through⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Glue.makeBrushAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue
