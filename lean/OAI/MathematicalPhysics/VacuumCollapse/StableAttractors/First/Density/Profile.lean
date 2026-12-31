module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin.CalcSphereSpin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.DensitySimilarity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore

/-!
# Radial profiles

Taking profiles of colored fields and reconstructing fields from
profiles, in stress and metric conventions. `Ctx.einLin`, application
of dE to colored fields.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density

set_option autoImplicit false
set_option synthInstance.maxSize 512

open scoped Accelerate FastCLM

open Mat Filter Set Topology

/-! ## Field predicates -/

namespace Color

variable (c : Color)

/-- Family of two-index tensor fields, parametrized by color.
We take linearity and regularity as predicates so Einstein etc.
can be defined by applying the operator separately to each field;
the definition need not use the theorem preserving linearity. -/
abbrev Field := c.V → Met

/-- Requirements on a field (stress or metric convention). -/
structure IsField (k : ℕ∞) (f : c.Field) : Prop where
  lin : Linear f
  zero (v) : f v 0 = 0
  symm (v x) : (f v x).Symm
  reg (v) {x} (hx : x ≠ 0) : CAt k (f v) x
  scale (r : ℝ) (v x) : f v (Real.exp (-r) • x) = f (c.phase r v) x
  rotates {q x : X 4} (hq : len q = 1) (hx : x ∈ through) (v) :
    (f v (Spin.actT q x)).pull (rot q) = f (c.act q v) x

variable {c} {k j : ℕ∞} {f g : c.Field}

namespace IsField
variable (hf : c.IsField k f)
include hf

theorem lower (le : j ≤ k) : c.IsField j f :=
  {hf with reg := fun v _ hx => (hf.reg v hx).lower le}

theorem combo (hg : c.IsField k g) (r t : ℝ) : c.IsField k (r • f + t • g) where
  lin u v a b := by
    simp only [Pi.add_apply, Pi.smul_apply, hf.lin u v a b, hg.lin u v a b]
    module
  zero v := by simp [hf.zero, hg.zero]
  symm _ _ := ((hf.symm _ _).smul r).add ((hg.symm _ _).smul t)
  reg v _ hx := ((contDiffAt_const (c := r)).smul (hf.reg v hx)).add
    ((contDiffAt_const (c := t)).smul (hg.reg v hx))
  scale _ _ _ := by simp only [Pi.add_apply, Pi.smul_apply, hf.scale, hg.scale]
  rotates hq hx v := by
    simp only [Pi.add_apply, Pi.smul_apply, add_pull, smul_pull,
      hf.rotates hq hx, hg.rotates hq hx]

theorem sub (hg : c.IsField k g) : c.IsField k (f - g) := by
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using hf.combo hg 1 (-1)

end IsField

theorem isField_zero : c.IsField k 0 where
  lin := by intro u v a b; simp
  zero _ := rfl
  symm _ _ := fun _ _ => rfl
  reg _ _ _ := contDiffAt_const
  scale _ _ _ := rfl
  rotates _ _ _ := zero_pull _

end Color

/-!
## Reconstruction from Cartesian samples

The formula in `recOp_apply` is forced by the equivariances (see
`stress_profile`); independence of rotation choice uses stability.
Local sections for the action on directions then give regularity.
-/

namespace Ctx
variable (s : Ctx) {c : Color} {k : ℕ∞}

/-- Cartesian samples, bundled as a function of color. -/
def samples (f : c.Field) (y : ℝ) : c.Prof := liftL fun v => f v (s.sample y)

theorem samples_apply {f : c.Field} (hf : c.IsField k f) (y) (v) :
    s.samples f y v = f v (s.sample y) :=
  liftL_apply (fun _ _ _ _ => congrFun (hf.lin ..) _) v

theorem samples_reg {f : c.Field} (hf : c.IsField k f) (hk : k ≤ s.k 30) :
    Reg k (s.samples f) :=
  regL fun v => by
    simp_rw [s.samples_apply hf]
    exact reg_of fun y =>
      (hf.reg v (s.sample_ne y)).comp y (s.sampleReg.lower hk).at'

theorem samples_stable {f : c.Field} (hf : c.IsField k f) {y} (hy : y ≤ s.p.d) :
    c.Stable (s.samples f y) where
  symm v := by rw [s.samples_apply hf]; exact hf.symm _ _
  rotates hq hp v := by
    have e := hf.rotates hq ((s.through_sample _).mpr hy) v
    rw [s.act_sample hp] at e
    rwa [s.samples_apply hf, s.samples_apply hf]

theorem exists_event {x : X 4} (hx : x.tail ≠ 0) :
    ∃ q : X 4, len q = 1 ∧ ∃ r y, x = s.p.event r y (Spin.act q pole) := by
  obtain ⟨q, hq, e⟩ := Spin.act_transitive len_pole (len_ang hx)
  exact ⟨q, hq, s.p.sCoord x, s.p.yCoord x, by rw [e, s.chart.event_coords hx]⟩

theorem turn_exists {n} (hn : len n = 1) :
    ∃ q : X 4, len q = 1 ∧ Spin.act q pole = n := Spin.act_transitive len_pole hn

/-- Reconstruction map using a rotation q from pole to direction at x. -/
def recOp (q x : X 4) : c.Prof →L[ℝ] c.Prof :=
  cl (fun F => cl
    (fun v => (F (c.act q (c.phase (s.p.sCoord x) v))).pull (rot q).tp)
    (by intro u v a b; simp only [map_add, map_smul, add_pull, smul_pull])) (by
      intro F G a b
      apply ContinuousLinearMap.ext; intro v
      simp only [cl_apply, add_apply, smul_apply, add_pull, smul_pull])

theorem recOp_apply (q x : X 4) (F : c.Prof) (v) :
    s.recOp q x F v = (F (c.act q (c.phase (s.p.sCoord x) v))).pull (rot q).tp := rfl

theorem recOp_reg (c : Color) (Q : X 4 → X 4) {x} (hx : x.tail ≠ 0)
    (hQ : CAt (s.k 30) Q x) :
    CAt (s.k 30) (fun z => s.recOp (c := c) (Q z) z) x := by
  refine atL fun F => atL fun v => ?_
  have a := c.smooth_act.comp_contDiffAt x hQ
  have p := (c.smooth_phase.comp_contDiffAt x (s.sReg hx)).clm_apply (contDiffAt_const (c := v))
  have r := CAt.tp (smooth_rot.comp_contDiffAt x hQ)
  exact CAt.pull (F.contDiff.comp_contDiffAt x (a.clm_apply p)) r

variable {q x : X 4}

theorem recOp_indep {p} (hp : len p = 1) (hq : len q = 1)
    (eq : Spin.act p pole = Spin.act q pole) {F : c.Prof} (hF : c.Stable F) :
    s.recOp p x F = s.recOp q x F := by
  let r := Spin.mul (Spin.conj q) p
  have hr : len r = 1 := Spin.mul_mem (Spin.conj_mem hq) hp
  have e : Spin.act r pole = pole := by
    rw [Spin.act_mul, eq, ← Spin.act_mul, Spin.conj_mul_of_mem hq, Spin.act_one]
  have ep : Spin.mul q r = p := by
    rw [← Spin.mul_assoc', Spin.mul_conj_of_mem hq, Spin.one_mul']
  apply ContinuousLinearMap.ext; intro v
  rw [← ep, recOp_apply, recOp_apply, c.mul hq hr, ← hF.rotates hr e,
    rot_mul q r, tp_mm, ← pull_mm, ← mm_assoc, rot_right hr, one_mm]

open Classical in
/-- At x off-center: reconstruction operator on stable profiles; identity
on the complementary subspace. This trick makes cart smooth (off-center,
with our finite regularity) as an operator on *all* profiles, equal to the
identity at samples. At center: zero. -/
def cart (x : X 4) : c.Prof →L[ℝ] c.Prof :=
  if h : x.tail ≠ 0 then
    (s.recOp (turn_exists (len_ang h)).choose x).comp c.project +
      (.id ℝ _ - c.project)
  else 0

theorem cart_formula (hx : x.tail ≠ 0)
    (hq : len q = 1) (eq : Spin.act q pole = ang x.tail) (F : c.Prof) :
    s.cart x F = s.recOp q x (c.project F) + (F - c.project F) := by
  have h := (turn_exists (len_ang hx)).choose_spec
  rw [cart, dite_eq_left hx, add_apply, ContinuousLinearMap.comp_apply,
    s.recOp_indep h.1 hq (h.2.trans eq.symm) (c.project_stable F)]
  rfl

theorem cart_sample (y : ℝ) (F : c.Prof) : s.cart (s.sample y) F = F := by
  have e : s.recOp Spin.one (s.sample y) (c.project F) = c.project F := by
    apply ContinuousLinearMap.ext; intro v
    rw [recOp_apply, sample, s.s_event _ _ len_pole, c.phase_zero, c.one,
      rot_one, tp_one, pull_one]
  rw [s.cart_formula (s.sample_tail y) Spin.one_mem (by
    rw [Spin.act_one, sample, s.ang_event _ _ len_pole]), e, add_sub_cancel]

theorem ev_tail (hx : x.tail ≠ 0) : ∀ᶠ z : X 4 in 𝓝 x, z.tail ≠ 0 :=
  (show Continuous (X.tail : X 4 → _) by fun_prop).continuousAt.eventually_ne hx

theorem ang_tail_reg (hx : x.tail ≠ 0) : CAt k (fun z => ang z.tail) x := by
  unfold CAt
  fun_prop (disch := assumption)

theorem cart_reg (c : Color) (hx : x.tail ≠ 0) :
    CAt (s.k 30) (s.cart (c := c)) x := by
  have hn := len_ang hx
  obtain ⟨f, h, e⟩ := Spin.exists_section len_pole hn
  have ha : ang x.tail ≠ -ang x.tail :=
    fun eq => len_pos.mp (hn.symm ▸ zero_lt_one) (neg_eq_self.mp eq.symm)
  have hr := ang_tail_reg (k := s.k 30) hx
  have hOp := s.recOp_reg c _ hx (((h _ ha).1.of_le le_top).comp x hr)
  refine atL fun F => ?_
  refine ((hOp.clm_apply (contDiffAt_const (c := c.project F))).add
    (contDiffAt_const (c := F - c.project F))).congr_of_eventuallyEq ?_
  filter_upwards [ev_tail hx, hr.continuousAt.eventually_ne ha] with z hz hz'
  exact s.cart_formula hz (h _ hz').2 (e _ (len_ang hz) hz') F

/-- Field from Cartesian samples. -/
def reconstruct (F : ℝ → c.Prof) : c.Field :=
  fun v x => s.cart x (F (s.p.yCoord x)) v

variable {F : ℝ → c.Prof}

theorem reconstruct_event (r y : ℝ) (hF : c.Stable (F y)) (hq : len q = 1) (v) :
    s.reconstruct F v (s.p.event r y (Spin.act q pole)) =
      (F y (c.act q (c.phase r v))).pull (rot q).tp := by
  have hn := Spin.act_mem hq len_pole
  rw [reconstruct, s.y_event _ _ hn,
    s.cart_formula (s.tail_event _ _ hn) hq (s.ang_event _ _ hn).symm,
    c.project_fixed hF, sub_self, add_zero, recOp_apply, s.s_event _ _ hn]

theorem reconstruct_center (hx : x.tail = 0) (v) :
    s.reconstruct F v x = 0 := by rw [reconstruct, cart, dite_eq_right (not_not.mpr hx)]; rfl

theorem reconstruct_scale (hF : ∀ y, c.Stable (F y)) (t : ℝ) (v) :
    s.reconstruct F v (Real.exp (-t) • x) = s.reconstruct F (c.phase t v) x := by
  by_cases hc : x.tail = 0
  · rw [s.reconstruct_center (by rw [X.tail_smul, hc, smul_zero]), s.reconstruct_center hc]
  · obtain ⟨p, hp, r, y, rfl⟩ := s.exists_event hc
    rw [← event_add, s.reconstruct_event _ _ (hF _) hp,
      s.reconstruct_event _ _ (hF _) hp, add_comm t, c.phase_add]

theorem reconstruct_rot (hF : ∀ y, c.Stable (F y)) (hq : len q = 1) (v) :
    (s.reconstruct F v (Spin.actT q x)).pull (rot q) =
      s.reconstruct F (c.act q v) x := by
  by_cases hc : x.tail = 0
  · rw [s.reconstruct_center (by rw [Spin.actT_tail, hc, Spin.act_zero]),
      s.reconstruct_center hc, zero_pull]
  obtain ⟨p, hp, r, y, rfl⟩ := s.exists_event hc
  rw [act_event, ← Spin.act_mul, s.reconstruct_event _ _ (hF _) (Spin.mul_mem hq hp)]
  rw [s.reconstruct_event _ _ (hF _) hp, c.mul hq hp, c.act_phase hq,
    ← pull_mm, rot_mul, tp_mm, mm_assoc, rot_left hq, mm_one]

theorem reconstruct_past {a} (h : ∀ y ≤ a, F y = 0) (hx : x ∈ s.past a) (v) :
    s.reconstruct F v x = 0 := by
  by_cases hc : x.tail = 0
  · exact s.reconstruct_center hc _
  · rw [reconstruct, h _ ((s.past_iff hc).mp hx), map_zero]; rfl

theorem reconstruct_future {b} (h : ∀ y, b ≤ y → F y = 0) (hx : x ∉ s.past b) (v) :
    s.reconstruct F v x = 0 := by
  by_cases ht : x.tail = 0
  · exact s.reconstruct_center ht _
  · rw [s.past_iff ht, not_le] at hx
    rw [reconstruct, h _ hx.le, map_zero]; rfl

theorem reconstruct_ev_center (h : Compact F) (hx : x ≠ 0)
    (ht : x.tail = 0) (v) :
    s.reconstruct F v =ᶠ[𝓝 x] fun _ => 0 := by
  rcases lt_or_gt_of_ne (center_ne hx ht) with hn | hn
  · obtain ⟨a, ha⟩ := h.1
    filter_upwards [(s.open_earlier a).mem_nhds ((s.earlier_center ht).mpr hn)] with y hy
    exact s.reconstruct_past ha (s.earlier_past hy) _
  · obtain ⟨b, hb⟩ := h.2
    filter_upwards [(s.closed_past b).isOpen_compl.mem_nhds
      (show x ∉ s.past b from fun i => hn.not_ge ((s.past_center ht).mp i))] with y hy
    exact s.reconstruct_future hb hy _

theorem isField_reconstruct (hk : k ≤ s.k 30) (h : Reg k F) (hc : Compact F)
    (hs : ∀ y, c.Stable (F y)) :
    c.IsField k (s.reconstruct F) where
  lin u v a b := by
    funext x
    rw [reconstruct, map_add, map_smul, map_smul]
    rfl
  zero _ := s.reconstruct_center rfl _
  symm v x := by
    by_cases ht : x.tail = 0
    · rw [s.reconstruct_center ht]; intro _ _; rfl
    · obtain ⟨q, hq, r, y, rfl⟩ := s.exists_event ht
      rw [s.reconstruct_event _ _ (hs _) hq]
      exact ((hs _).symm _).pull _
  reg v x hx := by
    by_cases ht : x.tail = 0
    · exact contDiffAt_const.congr_of_eventuallyEq (s.reconstruct_ev_center hc hx ht v)
    · exact (((s.cart_reg c ht).lower hk).clm_apply
        (h.comp_contDiffAt x ((s.yReg ht).lower hk))).clm_apply (contDiffAt_const (c := v))
  scale _ _ _ := s.reconstruct_scale hs _ _
  rotates hq _ _ := s.reconstruct_rot hs hq _

/-! ## Changing conventions -/

def pullOp (a : Mat 4) (w : ℝ) : Mat 4 →L[ℝ] Mat 4 :=
  cl (fun m => w • m.pull a) (by
    intro m n r t; dsimp; rw [add_pull, smul_pull, smul_pull]; module)

def pullPro (a : Mat 4) (w : ℝ) : c.Prof →L[ℝ] c.Prof :=
  c.post (pullOp a w)

theorem pullPro_apply (a : Mat 4) (w : ℝ) (f : c.Prof) (v) :
    pullPro a w f v = w • (f v).pull a := rfl

theorem pullPro_reg (c : Color) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : G → Mat 4} {w : G → ℝ}
    (ha : Reg k a) (hw : Reg k w) :
    Reg k (fun y => pullPro (c := c) (a y) (w y)) :=
  c.post_reg (regL fun m => reg_of fun _ =>
    hw.at'.smul (CAt.pull (contDiffAt_const (c := m)) ha.at'))

/-- In the commutant of the angular orthogonal group (basis changes
of this form preserve stability). -/
def Good (a : Mat 4) : Prop :=
  ∀ r, Fixed r → r.mm a = a.mm r

theorem pullPro_stable {a} (ha : Good a) (w : ℝ) {f : c.Prof} (hf : c.Stable f) :
    c.Stable (pullPro a w f) where
  symm v := ((hf.symm v).pull _).smul _
  rotates hq hp v := by
    rw [pullPro_apply, pullPro_apply, smul_pull, ← hf.rotates hq hp, ← pull_mm,
      ← ha _ (rot_fixed hq hp), pull_mm]

private theorem swap_inv {a b c : Mat 4} (e : a.mm b = b.mm a)
    (h : b.mm c = one 4) (k : c.mm b = one 4) : a.mm c = c.mm a := by
  calc
    _ = c.mm ((b.mm a).mm c) := by rw [mm_assoc, ← mm_assoc c, k, one_mm]
    _ = _ := by rw [← e, mm_assoc, h, mm_one]

theorem Good.tp {a} (ha : Good a) : Good a.tp := by
  intro r hr
  have e := swap_inv (ha _ hr).symm hr.right hr.left
  rw [← tp_tp r, ← tp_mm, e, tp_mm]

theorem basisGood (y) : Good (s.basis y) :=
  fun _ hr => s.basis_comm hr.fix _

theorem ibasisGood (y) : Good (s.basis y).inv :=
  fun _ hr => swap_inv (s.basisGood y _ hr) (mm_inv (s.basisNe _)) (inv_mm_self (s.basisNe _))

theorem ibasisReg : Reg (s.k 30) (fun y => (s.basis y).inv) :=
  reg_of fun _ => s.basisReg.at'.matInv (s.basisNe _)

/-!
### Stress profiles

To change from Cartesian samples to the stress profile: with
`B = basis y` (a polar-coordinate Jacobian), apply the inverse B
to both indices and multiply by the weight det B / |x|².
-/

def weight (y : ℝ) := (len (s.sample y))⁻¹ ^ 2 * (s.basis y).det

theorem sample_pos (y) : 0 < len (s.sample y) := len_pos.mpr (s.sample_ne _)

theorem weight_pos (y) : 0 < s.weight y :=
  mul_pos (pow_pos (inv_pos.mpr (s.sample_pos _)) _) (s.basisPos _)

theorem lenSampleReg : Reg (s.k 30) (fun y => len (s.sample y)) :=
  reg_of fun y => (contDiffAt_len (s.sample_ne y)).comp y s.sampleReg.at'

theorem weight_reg : Reg (s.k 30) s.weight :=
  ((s.lenSampleReg.inv fun y => (s.sample_pos y).ne').pow 2).mul
    (reg_of fun _ => s.basisReg.at'.det)

def toStress (y : ℝ) : c.Prof →L[ℝ] c.Prof :=
  pullPro (s.basis y).inv.tp (s.weight y)

def fromStress (y : ℝ) : c.Prof →L[ℝ] c.Prof :=
  pullPro (s.basis y).tp (s.weight y)⁻¹

theorem toStressReg (c : Color) : Reg (s.k 30) (s.toStress (c := c)) :=
  pullPro_reg _ (reg_of fun _ => s.ibasisReg.at'.tp) s.weight_reg

theorem fromStressReg (c : Color) : Reg (s.k 30) (s.fromStress (c := c)) :=
  pullPro_reg _ (reg_of fun _ => s.basisReg.at'.tp)
    (s.weight_reg.inv fun y => (s.weight_pos y).ne')

theorem from_to (y) (f : c.Prof) : s.fromStress y (s.toStress y f) = f := by
  apply ContinuousLinearMap.ext; intro v
  rw [fromStress, toStress, pullPro_apply, pullPro_apply, smul_pull,
    inv_smul_smul₀ (s.weight_pos _).ne', ← pull_mm, ← tp_mm, mm_inv (s.basisNe _),
    tp_one, pull_one]

/-- The profile in contravariant density convention. We project samples
onto stable profiles; through CH (y ≤ d), they're already stable. -/
def profile (f : c.Field) (y : ℝ) : c.Prof :=
  s.toStress y (c.project (s.samples f y))

/-- The evolution components of the profile. -/
def panel (f : c.Field) (y : ℝ) : c.Panel := c.extract (s.profile f y)

variable {f g : c.Field}

theorem profile_apply (hf : c.IsField k f) {y} (hy : y ≤ s.p.d) (v) :
    s.profile f y v =
      s.weight y • (f v (s.sample y)).pull (s.basis y).inv.tp := by
  rw [profile, toStress, c.project_fixed (s.samples_stable hf hy), pullPro_apply,
    s.samples_apply hf]

theorem profile_reg (hf : c.IsField k f) (hk : k ≤ s.k 30) :
    Reg k (s.profile f) :=
  ((s.toStressReg _).lower hk).clm_apply (c.project.contDiff.comp (s.samples_reg hf hk))

theorem panel_reg (hf : c.IsField k f) (hk : k ≤ s.k 30) :
    Reg k (s.panel f) :=
  c.extract.contDiff.comp (s.profile_reg hf hk)

theorem profile_stable (f : c.Field) (y) : c.Stable (s.profile f y) :=
  pullPro_stable (s.ibasisGood y).tp _ (c.project_stable _)

theorem panel_val (f : c.Field) (y) (v) :
    c.val (s.panel f y) v = evol (s.profile f y v) :=
  c.val_extract _ (s.profile_stable f y)

theorem panel_combo (hf : c.IsField k f) (hg : c.IsField k g) (r t : ℝ) (y) :
    s.panel (r • f + t • g) y = r • s.panel f y + t • s.panel g y := by
  have e : s.samples (r • f + t • g) y = r • s.samples f y + t • s.samples g y := by
    apply ContinuousLinearMap.ext; intro v
    rw [add_apply, smul_apply, smul_apply, s.samples_apply (hf.combo hg r t),
      s.samples_apply hf, s.samples_apply hg]
    rfl
  simp only [panel, profile, e, map_add, map_smul]

theorem panel_sub (hf : c.IsField k f) (hg : c.IsField k g) (y) :
    s.panel (f - g) y = s.panel f y - s.panel g y := by
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using s.panel_combo hf hg 1 (-1) y

/-- Field vanishes up through radial level a. -/
def Quiet (a : ℝ) (f : c.Field) : Prop :=
  ∀ ⦃x⦄, x ∈ s.past a → ∀ v, f v x = 0

section
variable {s} {a : ℝ}

theorem Quiet.profile (h : s.Quiet a f) {y} (hy : y ≤ a) : s.profile f y = 0 := by
  rw [Ctx.profile, samples]
  simp only [h ((s.past_sample _).mpr hy)]
  have e : liftL (fun _ : c.V => (0 : Mat 4)) = 0 := by
    apply ContinuousLinearMap.ext; intro v
    rw [liftL_apply (by intro _ _ _ _; simp)]; rfl
  rw [e, map_zero, map_zero]

theorem Quiet.panel (h : s.Quiet a f) {y} (hy : y ≤ a) : s.panel f y = 0 := by
  rw [Ctx.panel, h.profile hy, map_zero]

theorem Quiet.mono (h : s.Quiet a f) {b} (le : b ≤ a) : s.Quiet b f :=
  fun _ hx => h (s.past_mono le hx)

theorem Quiet.combo (h : s.Quiet a f) (h' : s.Quiet a g) (r t : ℝ) :
    s.Quiet a (r • f + t • g) :=
  fun _ hx v => by simp [h hx, h' hx]

theorem Quiet.sub (h : s.Quiet a f) (h' : s.Quiet a g) : s.Quiet a (f - g) :=
  fun _ hx v => by simp [h hx, h' hx]

end

/-! ### Stress reconstruction -/

/-- Reconstruct stress from profile. -/
def stress (F : ℝ → c.Prof) : c.Field :=
  s.reconstruct fun y => s.fromStress y (F y)

theorem fromStress_stable {y} {G : c.Prof} (h : c.Stable G) :
    c.Stable (s.fromStress y G) :=
  pullPro_stable (s.basisGood y).tp _ h

theorem stress_reg (hk : k ≤ s.k 30) (h : Reg k F) (hc : Compact F)
    (hs : ∀ y, c.Stable (F y)) : c.IsField k (s.stress F) :=
  s.isField_reconstruct hk (((s.fromStressReg _).lower hk).clm_apply h)
    (hc.of fun y hy => by rw [hy, map_zero])
    (fun y => s.fromStress_stable (hs y))

theorem stress_rot (hs : ∀ y, c.Stable (F y)) (hq : len q = 1) (v) :
    (s.stress F v (Spin.actT q x)).pull (rot q) = s.stress F (c.act q v) x :=
  s.reconstruct_rot (fun y => s.fromStress_stable (hs y)) hq v

theorem stress_quiet {a} (h : ∀ y ≤ a, F y = 0) : s.Quiet a (s.stress F) :=
  fun _ hx => s.reconstruct_past (fun y hy => by rw [h y hy, map_zero]) hx

theorem stress_future {b} (h : ∀ y, b ≤ y → F y = 0)
    (hx : x ∉ s.past b) (v) : s.stress F v x = 0 :=
  s.reconstruct_future (fun y hy => by rw [h y hy, map_zero]) hx v

/-- A field is reconstructed through CH from any profile which
agrees with its profile through d. Here, center excluded. -/
theorem stress_profile (hf : c.IsField k f) (hx : x.tail ≠ 0)
    (hd : x ∈ s.past s.p.d)
    (h : F (s.p.yCoord x) = s.profile f (s.p.yCoord x)) (v) :
    s.stress F v x = f v x := by
  obtain ⟨q, hq, r, y, rfl⟩ := s.exists_event hx
  rw [s.y_event _ _ (Spin.act_mem hq len_pole)] at h
  rw [s.past_iff hx, s.y_event _ _ (Spin.act_mem hq len_pole)] at hd
  have hy : c.Stable (F y) := h ▸ s.profile_stable f y
  rw [stress, s.reconstruct_event _ _ (s.fromStress_stable hy) hq, h, profile, from_to,
    c.project_fixed (s.samples_stable hf hd), s.samples_apply hf,
    ← hf.rotates hq ((s.through_sample _).mpr hd), ← pull_mm, rot_right hq, pull_one,
    ← hf.scale, ← event_rot]

/-!
### Metric reconstruction

Instead of the contravariant density convention above,
the metric profile just stores the ordinary pullback by B.
-/

def fromMetric (y : ℝ) : c.Panel →L[ℝ] c.Prof :=
  (pullPro (s.basis y).inv 1).comp c.val

theorem fromMetricReg (c : Color) : Reg (s.k 30) (s.fromMetric (c := c)) :=
  (pullPro_reg _ s.ibasisReg contDiff_const).clm_comp contDiff_const

theorem fromMetric_apply (y) (u : c.Panel) (v) :
    s.fromMetric y u v = (c.val u v).pull (s.basis y).inv := by
  rw [fromMetric, ContinuousLinearMap.comp_apply, pullPro_apply, one_smul]

theorem fromMetric_stable (y) (u : c.Panel) : c.Stable (s.fromMetric y u) :=
  pullPro_stable (s.ibasisGood y) _ (c.onPanel u).toStable

/-- Gauge-fixed metric perturbation from panel profile. -/
def wave (H : ℝ → c.Panel) : c.Field :=
  s.reconstruct fun y => s.fromMetric y (H y)

variable {H : ℝ → c.Panel}

theorem wave_reg (hk : k ≤ s.k 30) (h : Reg k H) (hc : Compact H) :
    c.IsField k (s.wave H) :=
  s.isField_reconstruct hk (((s.fromMetricReg _).lower hk).clm_apply h)
    (hc.of fun y hy => by rw [hy, map_zero]) fun _ => s.fromMetric_stable _ _

theorem wave_quiet {a} (h : ∀ y ≤ a, H y = 0) : s.Quiet a (s.wave H) :=
  fun _ hx => s.reconstruct_past (fun y hy => by rw [h y hy, map_zero]) hx

theorem wave_event (H : ℝ → c.Panel) (hq : len q = 1) (r y : ℝ) (v) :
    s.wave H v (s.p.event r y (Spin.act q pole)) =
      (c.val (H y) (c.act q (c.phase r v))).pull
        ((s.basis y).inv.mm (rot q).tp) := by
  rw [wave, s.reconstruct_event _ _ (s.fromMetric_stable y _) hq,
    fromMetric_apply, ← pull_mm]

def waveOp (x : X 4) : c.Panel →L[ℝ] c.Prof :=
  (s.cart x).comp (s.fromMetric (s.p.yCoord x))

theorem wave_apply (H : ℝ → c.Panel) (v) (x) :
    s.wave H v x = s.waveOp x (H (s.p.yCoord x)) v := rfl

theorem waveOp_reg (c : Color) (hx : x.tail ≠ 0) :
    CAt (s.k 30) (s.waveOp (c := c)) x :=
  (s.cart_reg c hx).clm_comp ((s.fromMetricReg c).at'.chain (s.yReg hx))

end Ctx

/-! ## Linearized Einstein on color fields -/

namespace Ctx
open Tay
variable (s : Ctx) {c : Color} {x : X 4}

/-- Linearization of Einstein on colored metric perturbations. -/
def einLin (h : c.Field) : c.Field :=
  fun v => Red.dE s.g (h v)

private theorem dE_congr {g g' h h' : Met}
    (eg : g =ᶠ[𝓝 x] g') (eh : h =ᶠ[𝓝 x] h') :
    Red.dE g h x = Red.dE g' h' x := by
  have e (t : ℝ) : Red.E (g + t • h) x = Red.E (g' + t • h') x := by
    have a : g + t • h =ᶠ[𝓝 x] g' + t • h' := by
      filter_upwards [eg, eh] with y hy hy'
      simp only [Pi.add_apply, Pi.smul_apply, hy, hy']
    rw [Red.E, Red.E, Red.dens, Red.dens, a.eq_of_nhds, ein_congr a]
  simp only [Red.dE, e]

private theorem dE_zero (g : Met) : Red.dE g 0 x = 0 := by simp [Red.dE]

private theorem dE_origin (g h : Met) : Red.dE g h 0 = 0 := by
  simp [Red.dE, Red.E, Red.dens]

theorem metric2 (hx : x ≠ 0) : MetricAt 2 s.g x :=
  {s.metric hx with reg := (s.metric hx).reg.lower (s.low 2 _)}

private theorem atxDet (hx : x ≠ 0) : (met (atx s.g x)).det ≠ 0 := by
  rw [atx, met_jet (s.metric hx).symm.self_of_nhds]
  exact (s.metric hx).det

theorem E_reg (hx : x ≠ 0) : CAt 0 (Red.E s.g) x := by
  rw [show Red.E s.g = _ from funext (fun _ => Red.E_atx s.metric2)]
  exact ((E_smooth (s.atxDet hx)).lower le_top).chain
    (atx_smooth hx (s.metric2 hx).reg)

variable {h : c.Field} (hh : c.IsField (s.k 8) h)
include hh

theorem hreg2 (v) (hx : x ≠ 0) : CAt 2 (h v) x := (hh.reg v hx).lower (s.low 2 _)

private theorem einEq (v) (x) :
    s.einLin h v x = dE (atx s.g x) (atx (h v) x) :=
  Red.dE_atx s.metric2 (s.hreg2 hh v) fun _ => Eventually.of_forall (hh.symm v)

private theorem einReg (v) (hx : x ≠ 0) : CAt (s.k 6) (s.einLin h v) x := by
  rw [funext (s.einEq hh v)]
  have a := (dE_smooth (s.atxDet hx) (atx (h v) x)).lower (show s.k 6 ≤ _ from le_top)
  exact a.chain (f := fun y => (atx s.g y, atx (h v) y))
    ((atx_smooth (k := s.k 6) hx ((s.metric hx).reg.lower (s.le 8 30))).prodMk
      (atx_smooth (k := s.k 6) hx (hh.reg v hx)))

private theorem einScale (v) (x) (r) :
    s.einLin h v (Real.exp (-r) • x) = s.einLin h (c.phase r v) x := by
  have pos := Real.exp_pos (-r)
  rw [s.einEq hh, s.einEq hh, ← atx_dilate' pos, ← atx_dilate' pos]
  simp_rw [hh.scale, s.g_css _ pos]

section
open Similarity

variable {q : X 4} (hq : len q = 1)
include hq

private theorem rotatesEarlier (hx : x ≠ 0) (he : x ∈ s.earlier s.p.d) (v) :
    (s.einLin h v (Spin.actT q x)).pull (rot q) =
      s.einLin h (c.act q v) x := by
  have ev : ∀ᶠ y in 𝓝 x, y ∈ through := by
    rw [s.through_eq]
    exact ((s.open_earlier _).eventually_mem he).mono fun _ hy => s.earlier_past hy
  have eg : pullG (R q) s.g =ᶠ[𝓝 x] s.g :=
    ev.mono fun y hy => by rw [pullG, P_R_mv]; exact s.g_rot hq hy
  have eh : pullG (R q) (h v) =ᶠ[𝓝 x] h (c.act q v) :=
    ev.mono fun y hy => by rw [pullG, P_R_mv]; exact hh.rotates hq hy v
  have ne : (P (R q)).mv x ≠ 0 := by rw [P_R_mv]; exact act_ne hq hx
  have sq := spin hq
  rw [einLin, einLin, ← dE_congr eg eh, dE_pull sq (s.metric2 ne) (s.hreg2 hh v ne)
    (Eventually.of_forall (hh.symm v)), pullS, P_R_mv, sq.P_inv_tp, sq.ratio_one hx, det_P,
    sq.abs_det, one_pow, one_pow, one_mul, one_smul]

private theorem einRot (he : x ∈ through) (v) :
    (s.einLin h v (Spin.actT q x)).pull (rot q) =
      s.einLin h (c.act q v) x := by
  by_cases hx : x = 0
  · rw [hx, ← rot_mv, mv_zero, einLin, einLin, dE_origin, dE_origin, zero_pull]
  have hqact : CAt (s.k 6) (Spin.actT q) x := by unfold CAt; fun_prop
  have lhs := ((s.einReg hh v (act_ne hq hx)).chain hqact).pull (CAt.const (rot q))
  rw [s.through_eq] at he
  exact s.pastEq he lhs.continuousAt (s.einReg hh _ hx).continuousAt
    ((eventually_ne_nhds hx).mono fun _ hn hu => s.rotatesEarlier hh hq hn hu v)

end

private theorem ein_combo {k l : c.Field} (hk : c.IsField (s.k 8) k) (hl : c.IsField (s.k 8) l)
    {u v w} {r t : ℝ} (e : l w = r • h u + t • k v) :
    s.einLin l w = r • s.einLin h u + t • s.einLin k v := by
  funext x
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, s.einEq hh, s.einEq hk, s.einEq hl, e,
    atx_add, atx_smul (s.hreg2 hh _), atx_smul (s.hreg2 hk _)]
  · simp only [← fderiv_E, map_add, map_smul]
  · exact fun hx => contDiffAt_const.smul (s.hreg2 hh u hx)
  · exact fun hx => contDiffAt_const.smul (s.hreg2 hk v hx)

theorem einLin_reg : c.IsField (s.k 6) (s.einLin h) where
  zero _ := dE_origin _ _
  reg v _ hx := s.einReg hh v hx
  scale r v x := s.einScale hh v x r
  rotates hq hx v := s.einRot hh hq hx v
  symm v x := by rw [s.einEq hh, ← sym_eq_iff, sym_dE]
  lin _ _ _ _ := s.ein_combo hh hh hh (hh.lin ..)

theorem einLin_quiet {a} (hq : s.Quiet a h) : s.Quiet a (s.einLin h) := by
  intro x hx v
  by_cases hn : x = 0
  · rw [hn]; exact dE_origin _ _
  refine s.pastEq hx (s.einReg hh v hn).continuousAt
    (f := s.einLin h v) (g := fun _ => 0) continuousAt_const ?_
  refine Eventually.of_forall fun y hy => ?_
  have e : h v =ᶠ[𝓝 y] 0 :=
    ((s.open_earlier a).eventually_mem hy).mono fun _ hu => hq (s.earlier_past hu) v
  rw [einLin, dE_congr (EventuallyEq.refl _ _) e, dE_zero]

theorem einLin_combo {k} (hk : c.IsField (s.k 8) k) (r t : ℝ) :
    s.einLin (r • h + t • k) = r • s.einLin h + t • s.einLin k :=
  funext fun _ => s.ein_combo hh hk (hh.combo hk r t) rfl

end Ctx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density
