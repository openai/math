module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Ops
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Stability

/-!
# Laws for the joint system

* Gas conservation contract, and Bianchi identities.
* `Harmony` and `Tune`: classical gates at low order for such identities
  as well as linearity and dilation covariance.
* `Climate`: local models as a criterion for the gates.
* `SystemAPI`: estimates at general finite orders. In addition
  to global mapping properties this includes locality in the
  sense of preserving agreement to infinitesimals on all fixed windows;
  the locality is nontrivial due to gas transport. Also, growth
  with the log-radius as used in the low-frequency twist argument.
* Consequences at stations or along slowly varying configurations.

Cf. V.C1, Zb of the branching manuscript.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Damping Filter Ultra Set
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut SystemCache

theorem dilate_prod_mk {E F : Type*} [AddCommGroup E] [Module ℝ E] [Dilate E]
    [AddCommGroup F] [Module ℝ F] [Dilate F] (a : ℝ) (x : E) (y : F) :
    dilate a (x, y) = (dilate a x, dilate a y) := rfl

theorem cd_of_mem {n j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V n → E} {k : WithTop ℕ∞} (h : (cdGauge j).mem f) (hk : k ≤ j) :
    IsCd k f :=
  h.choose_spec.1.of_le hk

theorem deriv_rj1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → V 4 → E} {g : V 4 → E} {x : V 4} {t : ℝ}
    (h : HasDerivAt (fun y => f y x) (g x) t)
    (h' : HasDerivAt (fun y => fderiv ℝ (f y) x) (fderiv ℝ g x) t) :
    HasDerivAt (fun y => rj1 (f y) x) (rj1 g x) t := by
  refine h.prodMk (hasDerivAt_pi.mpr fun i => ?_)
  exact ((ContinuousLinearMap.apply ℝ _ (Pi.single i (1 : ℝ))).hasFDerivAt.comp_hasDerivAt
    t h').const_smul (rad x)

/-! ## Conservation -/

namespace Gas

class Conservation : Prop where
  divert_stressField {k : ℕ} {g : Tensor} {B : Launch}
    (h : Sound k g) (hB : (phaseGauge 2 1).mem B) :
    divert g (stressField g B) = 0

namespace Sound
export Conservation (divert_stressField)

variable [Conservation] {k ℓ : ℕ} {d e : Seed}

theorem divert_stressSeed (h : Sound k d.1) (hd : (phaseGauge 1 8).mem d.2) :
    divert d.1 (stressSeed d) = 0 := by
  apply h.divert_stressField
  obtain ⟨_, hd⟩ := phase_mem_lower hd (show 1 ≤ 8 by decide)
  rw [sq]
  exact ⟨_, PhaseBall.mul hd hd⟩

theorem divert_output (h : Sound k d.1) (hℓ : ℓ = 1 ∨ ℓ = 2) (hd : (phaseGauge ℓ 8).mem d.2) :
    divert d.1 (output ℓ d).2 = 0 := by
  rcases hℓ with rfl|rfl
  · exact h.divert_stressSeed hd
  · exact h.divert_stressField (phase_mem_lower hd (by decide))

theorem divert_dOutput (h : Sound k d.1) (hℓ : ℓ = 1 ∨ ℓ = 2)
    (hd : (phaseGauge ℓ 8).mem d.2) (he : (srcG ℓ 8).mem e) :
    divert d.1 (dOutput ℓ d e).2 + divertLin d.1 e.1 (output ℓ d).2 = 0 := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨he₁, he₂⟩ := srcG_mem.mp he
  have det := det_ne_of_good h.base.good hx
  have hder := divert_deriv hx (g := fun t => d.1 + t • e.1) (z := 0)
    (by simpa only [zero_smul, add_zero])
    (rj1_linear.deriv_line (cd_of_mem h.cd (by norm_num)) (cd_of_mem he₁ (by norm_num)))
    (deriv_rj1 ((h.law hℓ hd).deriv_snd he x) ((h.law hℓ hd).deriv_fderiv_snd he x hx))
  rw [zero_smul, add_zero, zero_smul, add_zero] at hder
  refine hder.unique ((hasDerivAt_const (0 : ℝ) (0 : V 4)).congr_of_eventuallyEq ?_)
  filter_upwards [h.eventually_add_smul he₁] with t ht
  exact congrFun (divert_output (d := d + t • e) ht hℓ
    (phaseGauge_valid.add_mem hd (phaseGauge_valid.smul_mem t he₂))) x

theorem divert_dStressSeed (h : Sound k d.1)
    (hd : (phaseGauge 1 8).mem d.2) (he : (srcG 1 8).mem e) :
    divert d.1 (dStressSeed d e) + divertLin d.1 e.1 (stressSeed d) = 0 := by
  simpa only [output_one, dOutput_one] using h.divert_dOutput (.inl rfl) hd he

end Sound
end Gas

variable {c : Mode} {p k n m D : ℕ}

theorem seedC_srcG : Drop (seedC c n) (Gas.srcG 1 n) :=
  .of_ball seedC_solid.valid Gas.srcG_valid (fun _ _ h => ⟨h.1, h.2.2⟩)

theorem seedC_eq_vac (hc : c.gas = false) {y : Seed} (h : (seedC c n).mem y) :
    y = (y.1, 0) :=
  Prod.ext rfl (h.choose_spec.2.1 hc)

/-! ## Qualitative system laws -/

structure Harmony (c : Mode) (y : Seed) : Prop where
  mem : (seedC c 8).mem y
  good : Good y.1
  sound : c.gas = true → Gas.Sound 8 y.1

structure Tune (c : Mode) (d : Data) : Prop where
  mem : (dataC c 8).mem d
  harmony : Harmony c d.1

section
variable {d : Data} {y z : Seed} {x x' : Ctrl} {a : ℝ}

private theorem order3 : (3 : WithTop ℕ∞) ≤ (8 : ℕ) := by norm_num
private theorem order2 : (2 : WithTop ℕ∞) ≤ (8 : ℕ) := by norm_num
private theorem order1 : (1 : WithTop ℕ∞) ≤ (8 : ℕ) := by norm_num

theorem cd_metric (hy : (seedC c n).mem y) {j : WithTop ℕ∞} (hj : j ≤ n) : IsCd j y.1 :=
  cd_of_mem (mem_seedC.mp hy).1 hj

namespace Harmony

variable (h : Harmony c y)
include h

theorem src : (Gas.srcG 1 8).mem y := seedC_srcG.mem h.mem

theorem law (hc : c.gas = true) : Gas.OutputLaw 8 1 y :=
  (h.sound hc).law_seed (Gas.srcG_mem.mp h.src).2

theorem stressSeed_cd : IsCd 1 (Gas.stressSeed y) := by
  cases hc : c.gas
  · rw [seedC_eq_vac hc h.mem, Gas.stressSeed_zero]
    exact .zero
  · have hm := (h.law hc).reg (j := 1) (by decide)
      (h.src.imp fun _ => Gas.srcG_lower (by decide))
    exact cd_of_mem (Gas.outG_mem.mp hm).2 le_rfl

theorem dStressSeed_cd (hz : (seedC c 8).mem z) : IsCd 1 (Gas.dStressSeed y z) := by
  cases hc : c.gas
  · rw [seedC_eq_vac hc h.mem, Gas.dStressSeed_zero]
    exact .zero
  · have hm := (h.law hc).d_reg (seedC_srcG.mem hz) (j := 1) (by decide)
      (h.src.imp fun _ => Gas.srcG_lower (by decide))
      ((seedC_srcG.mem hz).imp fun _ => Gas.srcG_lower (by decide))
    exact cd_of_mem (Gas.outG_mem.mp hm).2 le_rfl

theorem grav_cd : IsCd 1 (grav y.1) :=
  grav_isCd h.good (cd_metric h.mem order3)

theorem gravLin_cd (hz : (seedC c 8).mem z) : IsCd 1 (gravLin y.1 z.1) :=
  gravLin_isCd h.good (cd_metric h.mem order3) (cd_metric hz order3)

theorem stressOp_cd : IsCd 1 (stressOp y) := by
  rw [stressOp]
  exact h.grav_cd.sub h.stressSeed_cd

theorem stressLin_cd (hz : (seedC c 8).mem z) : IsCd 1 (stressLin y z) := by
  rw [stressLin]
  exact (h.gravLin_cd hz).sub (h.dStressSeed_cd hz)

theorem gas_linear : LinOn (seedC c 8) (Gas.dStressSeed y) where
  src := seedC_solid.valid
  add z z' hz hz' := by
    cases hc : c.gas
    · rw [seedC_eq_vac hc h.mem]
      simp
    · exact congrArg Prod.snd ((h.law hc).add (seedC_srcG.mem hz) (seedC_srcG.mem hz'))
  smul t z hz := by
    cases hc : c.gas
    · rw [seedC_eq_vac hc h.mem]
      simp
    · exact congrArg Prod.snd ((h.law hc).smul (seedC_srcG.mem hz) t)

theorem stressLin_linear : LinOn (seedC c 8) (stressLin y) where
  src := seedC_solid.valid
  add z z' hz hz' := by
    unfold stressLin
    rw [Prod.fst_add, (gravLin_linear _).add (cd_metric hz order2) (cd_metric hz' order2),
      h.gas_linear.add hz hz', add_sub_add_comm]
  smul t z hz := by
    unfold stressLin
    rw [Prod.smul_fst, (gravLin_linear _).smul, h.gas_linear.smul t hz, smul_sub]

theorem stressOp_dilate (ha : 0 < a) :
    stressOp (dilate a y) = dilate a (stressOp y) := by
  have he : dilate a (Gas.stressSeed y) = Gas.stressSeed (dilate a y) := by
    cases hc : c.gas
    · rw [seedC_eq_vac hc h.mem, dilate_prod_mk]
      simp
    · exact congrArg Prod.snd ((h.law hc).dilate_output ha)
  rw [stressOp, stressOp, dilate_fst, grav_dilate ha, map_sub, he]

theorem stressLin_dilate (hz : (seedC c 8).mem z) (ha : 0 < a) :
    stressLin (dilate a y) (dilate a z) = dilate a (stressLin y z) := by
  have he : dilate a (Gas.dStressSeed y z) =
      Gas.dStressSeed (dilate a y) (dilate a z) := by
    cases hc : c.gas
    · rw [seedC_eq_vac hc h.mem, dilate_prod_mk]
      simp
    · exact congrArg Prod.snd ((h.law hc).dilate_dOutput ha (seedC_srcG.mem hz))
  rw [stressLin, stressLin, dilate_fst, dilate_fst, gravLin_dilate ha, map_sub, he]

theorem stressLin_scroll (hz : (seedC c 8).mem z) (i : ℤ) :
    stressLin (scroll i y) (scroll i z) = scroll i (stressLin y z) :=
  h.stressLin_dilate hz (by positivity)

variable [Gravity.API] [Gas.Conservation]

theorem bianchi : divert y.1 (stressOp y) = 0 := by
  rw [stressOp, (divert_linear _).sub h.grav_cd h.stressSeed_cd,
    Gravity.API.bianchi h.good (cd_metric h.mem order3)]
  cases hc : c.gas
  · rw [seedC_eq_vac hc h.mem, Gas.stressSeed_zero, (divert_linear _).zero, sub_self]
  · rw [(h.sound hc).divert_stressSeed (Gas.srcG_mem.mp h.src).2, sub_self]

theorem bianchi_lin (hz : (seedC c 8).mem z) :
    divert y.1 (stressLin y z) + divertLin y.1 z.1 (stressOp y) = 0 := by
  have hgrav := Gravity.API.bianchi_lin h.good (cd_metric h.mem order3) (cd_metric hz order3)
  rw [stressLin, stressOp, (divert_linear _).sub (h.gravLin_cd hz) (h.dStressSeed_cd hz),
    (divertLin_linear_right ..).map_sub, sub_add_sub_comm, hgrav]
  cases hc : c.gas
  · rw [seedC_eq_vac hc h.mem, Gas.dStressSeed_zero, Gas.stressSeed_zero,
      (divert_linear _).zero, (divertLin_linear_right ..).map_zero, zero_add, sub_self]
  · rw [(h.sound hc).divert_dStressSeed (Gas.srcG_mem.mp h.src).2 (seedC_srcG.mem hz), sub_self]

end Harmony

theorem driver_linear (d : Data) : LinOn (ctrlC c 8) (driver d) where
  src := ctrlC_solid.valid
  add x x' hx hx' := by
    simp only [driver, Prod.fst_add, Prod.snd_add]
    rw [(gaugeC_linear _).add
      (cd_metric (mem_ctrlC.mp hx).1 order1) (cd_metric (mem_ctrlC.mp hx').1 order1),
      add_sub_add_comm]
  smul t x _ := by
    simp only [driver, Prod.smul_fst, Prod.smul_snd, (gaugeC_linear _).smul, smul_sub]

theorem driver_dilate (d : Data) (x : Ctrl) (ha : 0 < a) :
    driver (dilate a d) (dilate a x) = dilate a (driver d x) := by
  simp only [driver, dilate_fst, dilate_snd, gaugeC_dilate ha, map_sub]

namespace Tune
variable (h : Tune c d)
include h

theorem driver_cd (hx : (ctrlC c 8).mem x) : IsCd 1 (driver d x) := by
  rw [driver]
  exact (gaugeC_isCd
    (cd_of_mem (mem_dataC.mp h.mem).2.2 order2)
    (cd_metric (mem_ctrlC.mp hx).1 order2)).sub
    (cd_of_mem (mem_ctrlC.mp hx).2.2 order1)

theorem linOp_linear : LinOn (ctrlC c 8) (linOp d) where
  src := ctrlC_solid.valid
  add x x' hx hx' := by
    obtain ⟨hy, hs, -⟩ := mem_ctrlC.mp hx
    obtain ⟨hy', hs', -⟩ := mem_ctrlC.mp hx'
    simp only [linOp, Prod.fst_add, Prod.snd_add]
    rw [h.harmony.stressLin_linear.add hy hy', (driver_linear _).add hx hx',
      (gaugeZ_linear _).add (h.driver_cd hx) (h.driver_cd hx'),
      (divert_linear _).add (cd_of_mem (mem_capG.mp hs).2 order1)
        (cd_of_mem (mem_capG.mp hs').2 order1),
      (divertLin_linear ..).add (cd_metric hy order1) (cd_metric hy' order1),
      add_sub_add_comm, add_add_add_comm, add_add_add_comm (divert _ _)]
    rfl
  smul t x hx := by
    simp only [linOp, Prod.smul_fst, Prod.smul_snd]
    rw [h.harmony.stressLin_linear.smul t (mem_ctrlC.mp hx).1, (driver_linear _).smul t hx,
      (gaugeZ_linear _).smul, (divert_linear _).smul, (divertLin_linear ..).smul,
      ← smul_sub, ← smul_add, ← smul_add]
    rfl

theorem modOp_linear (j : Tensor) : LinOn (ctrlC c 8) (modOp d j) where
  src := ctrlC_solid.valid
  add x x' hx hx' := by
    have hu := cd_metric (mem_ctrlC.mp hx).1 order2
    have hu' := cd_metric (mem_ctrlC.mp hx').1 order2
    simp only [modOp, Prod.fst_add, (gravPrin_linear _).add hu hu']
    rw [h.linOp_linear.add hx hx', add_sub_add_comm,
      add_add_add_comm (linOp d x) _ (linOp d x'),
      add_right_inj, Prod.mk_add_mk, zero_add]
  smul t x hx := by
    simp only [modOp, Prod.smul_fst, (gravPrin_linear _).smul]
    rw [h.linOp_linear.smul t hx, ← smul_sub, smul_add, add_right_inj, Prod.smul_mk, smul_zero]

theorem linOp_dilate (hx : (ctrlC c 8).mem x) (ha : 0 < a) :
    linOp (dilate a d) (dilate a x) = dilate a (linOp d x) := by
  simp only [linOp, dilate_prod_mk, dilate_fst, dilate_snd,
    h.harmony.stressLin_dilate (mem_ctrlC.mp hx).1 ha,
    driver_dilate _ _ ha, gaugeZ_dilate ha, divert_dilate ha, divertLin_dilate ha, map_add, map_sub]

theorem linOp_scroll (hx : (ctrlC c 8).mem x) (i : ℤ) :
    linOp (scroll i d) (scroll i x) = scroll i (linOp d x) :=
  h.linOp_dilate hx (by positivity)

theorem modOp_dilate (hx : (ctrlC c 8).mem x) (ha : 0 < a) (j : Tensor) :
    modOp (dilate a d) (dilate a j) (dilate a x) = dilate a (modOp d j x) := by
  rw [modOp, modOp, h.linOp_dilate hx ha, map_add, add_right_inj]
  simp only [dilate_prod_mk, dilate_fst, ← map_add, gravPrin_dilate ha, map_sub, map_zero]

theorem modOp_scroll (hx : (ctrlC c 8).mem x) (i : ℤ) (j : Tensor) :
    modOp (scroll i d) (scroll i j) (scroll i x) = scroll i (modOp d j x) :=
  h.modOp_dilate hx (by positivity) j

theorem residual_dilate (ha : 0 < a) :
    residual (dilate a d) = dilate a (residual d) := by
  simp only [residual, dilate_prod_mk, dilate_fst, dilate_snd,
    h.harmony.stressOp_dilate ha, divert_dilate ha, map_sub]

theorem incOp_dilate (hy : Harmony c (d.1 + x.1)) (ha : 0 < a) :
    incOp (dilate a d) (dilate a x) = dilate a (incOp d x) := by
  simp only [incOp, dilate_prod_mk, dilate_fst, dilate_snd,
    ← map_add, h.harmony.stressOp_dilate ha, hy.stressOp_dilate ha,
    driver_dilate _ _ ha, gaugeZ_dilate ha, divert_dilate ha, ← map_sub]

theorem remainder_dilate (hx : (ctrlC c 8).mem x) (hy : Harmony c (d.1 + x.1)) (ha : 0 < a) :
    remainder (dilate a d) (dilate a x) = dilate a (remainder d x) := by
  simp only [remainder, dilate_fst, h.incOp_dilate hy ha, h.modOp_dilate hx ha, map_sub]

theorem remainder_scroll (hx : (ctrlC c 8).mem x) (hy : Harmony c (d.1 + x.1)) (i : ℤ) :
    remainder (scroll i d) (scroll i x) = scroll i (remainder d x) :=
  h.remainder_dilate hx hy (by positivity)

end Tune
end

/-! ## Support -/

variable {α : ℝ}

protected theorem Cap.divergence {s : Tensor} (hs : Cap α s) (g : Tensor) :
    Cap α (divert g s) := by
  intro x hx
  rw [divert_congr (.refl _ _) (hs.eventuallyEq hx), (divert_linear _).zero]
  rfl

protected theorem Cap.divergenceLin {s : Tensor} (hs : Cap α s) (g h : Tensor) :
    Cap α (divertLin g h s) := by
  intro x hx
  rw [divertLin_congr (.refl _ _) (.refl _ _) (hs.eventuallyEq hx),
      (divertLin_linear_right _ _).map_zero]
  rfl

section
variable {d : Data} {x : Ctrl}

theorem cap_residual (hd : Cap α d.2.1) :
    Cap α (residual d).2 := by
  rw [residual]
  exact hd.divergence _

theorem cap_linOp (hd : Cap α d.2.1) (hx : Cap α x.2.1) :
    Cap α (linOp d x).2 := by
  rw [linOp]
  exact (hx.divergence _).add (hd.divergenceLin _ _)

theorem cap_modOp (hd : Cap α d.2.1) (hx : Cap α x.2.1) (j : Tensor) :
    Cap α (modOp d j x).2 := by
  rw [modOp]
  exact (cap_linOp hd hx).add .zero

theorem cap_incOp (hd : Cap α d.2.1) (hx : Cap α x.2.1) :
    Cap α (incOp d x).2 := by
  rw [incOp]
  exact ((hd.add hx).divergence _).sub (hd.divergence _)

theorem cap_remainder (hd : Cap α d.2.1) (hx : Cap α x.2.1) :
    Cap α (remainder d x).2 := by
  rw [remainder]
  exact (cap_incOp hd hx).sub (cap_modOp hd hx _)

end

theorem cap_of_dataC {d : Data} (h : (dataC c n).mem d) : Cap c.α d.2.1 :=
  h.choose_spec.2.1.1

theorem cap_of_ctrlC {x : Ctrl} (h : (ctrlC c n).mem x) : Cap c.α x.2.1 :=
  h.choose_spec.2.1.1

/-! ## Climate -/

/-- Order `n` only matters in gas mode; it is a gentleness budget. -/
structure Climate (c : Mode) (n : ℕ) (g : Hy Tensor) : Prop where
  base : Modeled Base g
  gentle : c.gas = true → Modeled (Gentle n) g

namespace Climate

variable {g g' : Hy Tensor} (h : Climate c n g)
include h

theorem drop' (hm : c.gas = true → m ≤ n) : Climate c m g :=
  ⟨h.base, fun hc => Gas.lower_modeled (h.gentle hc) (hm hc)⟩

theorem drop (hm : m ≤ n) : Climate c m g :=
  h.drop' fun _ => hm

theorem perturb (hg : g' - g ≺₀g[cdGauge 2] 1) : Climate c n g' :=
  ⟨Gas.modeled_of_close h.base hg, fun hc => Gas.modeled_of_close (h.gentle hc) hg⟩

theorem add_tiny (hg : g' ≺₀g[cdGauge 2] 1) : Climate c n (g + g') :=
  h.perturb (hg.congr (.of_forall (add_sub_cancel_left g g').symm))

variable [TransferAPI]

theorem ev_good : Ev (Good g) :=
  h.base.ev_base.mono fun hb => hb.1.good

omit h in
theorem harmony [Gas.StabilityAPI] {y : Hy Seed} (hy : Climate c n y.1) (hn : 8 ≤ n)
    (hm : Ev ((seedC c 8).mem y)) : Ev (Harmony c y) := by
  have hs : Ev (c.gas = true → Gas.Sound 8 y.1) :=
    ev_imp.mpr fun hc =>
      Gas.StabilityAPI.sound le_rfl ((hy.drop hn).gentle (ev_const.mp hc))
        (hm.mono fun hm => (mem_seedC.mp hm).1)
  filter_upwards [hm, hy.ev_good, hs] with _ hm hg hs using ⟨hm, hg, hs⟩

omit h in
theorem tune [Gas.StabilityAPI] {d : Hy Data} (hd : Climate c n d.1.1) (hn : 8 ≤ n)
    (hm : Ev ((dataC c 8).mem d)) : Ev (Tune c d) := by
  have hh := hd.harmony (y := d.1) hn (hm.mono fun hm => (mem_dataC.mp hm).1)
  filter_upwards [hm, hh] with _ hm hh using ⟨hm, hh⟩

end Climate

section
variable [TransferAPI]

theorem Tracks.models {S : Set Tensor} {g : Hy Tensor} (h : Tracks p (cdGauge n) S g)
    (hn : 2 < n) (hp : 0 < p)
    {P : Tensor → Prop} (hs : StableRecenter P) (hP : ∀ a ∈ S, P a) :
    Modeled P g := by
  apply Modeled.of_step hs hp
  intro i
  obtain ⟨a, ha, na⟩ := h.shadow i
  exact ⟨a, hP _ ha, cd_ascoli_ultra (cdGauge_solid.gbound_scroll h.bound _) na hn⟩

/-- Echo-model special case. -/
theorem Tracks.modeled {S : Set Tensor} {g : Hy Tensor} (h : Tracks p (cdGauge n) S g)
    (hn : 2 < n) (hp : 0 < p) (_he : ∀ a ∈ S, Echo p a)
    {P : Tensor → Prop} (hs : StableRecenter P) (hP : ∀ a ∈ S, P a) :
    Modeled P g :=
  h.models hn hp hs hP

theorem Climate.echo {g : Tensor} (hm : (cdGauge 2).mem g) (hp : 0 < p) (he : Echo p g)
    (hb : Base g) (hg : c.gas = true → Gentle n g) : Climate c n g := by
  have hcd := cd_of_mem hm le_rfl
  have ht : (cdGauge 2).Tendsto (fun _ => g) uf g := (cdGauge_valid _).tendsto_uf_iff.mpr (by
    simp only [sub_self]
    exact (cdGauge_valid _).evValid.zero)
  exact ⟨Modeled.of_cdGauge stableBase hb hp he hcd ht,
    fun hc => Modeled.of_cdGauge stableGentle (hg hc) hp he hcd ht⟩

variable {K : Set Data}

namespace Setup

variable (h : Setup c p k K) {d : Hy Data}
include h

theorem modeled (hn : 2 < n) (hd : Tracks p (dataC c n) K d)
    {P : Tensor → Prop} (hs : StableRecenter P) (hP : ∀ a ∈ K, P a.1.1) :
    Modeled P d.1.1 :=
  hd.fst.fst.models hn h.hp hs
    (by rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact hP _ ha)

theorem modeled_damped (hn : 2 < n) (hd : Tracks p (dataC c n) K d) :
    Modeled (Damped (k + 5)) d.1.1 :=
  h.modeled hn hd stableDamped (fun _ ha => h.damped ha)

theorem climate (hn : 2 < n) (hd : Tracks p (dataC c n) K d) :
    Climate c (gasBudget k) d.1.1 :=
  ⟨h.modeled hn hd stableBase (fun _ ha => h.base ha),
   fun hc => h.modeled hn hd stableGentle (fun _ ha => h.gentle ha hc)⟩

omit [TransferAPI] in
theorem le_budget : 1100 + baseLevel ≤ gasBudget k :=
  le_trans (by have := h.hk; rw [densityLevel_eq'] at this; omega) (le_gasBudget _)

theorem climate_near (hd : NearData c p k K d) : Climate c (gasBudget k) d.1.1 :=
  h.climate (by have := h.le_baseReg; omega) hd

variable [Gas.StabilityAPI]

theorem tune (hn : 8 ≤ n) (hd : Tracks p (dataC c n) K d) : Ev (Tune c d) :=
  (h.climate (by omega) hd).tune (by have := h.le_budget; omega)
    ((dataC_drop hn).gbound hd.bound).mem

theorem tune_near (hd : NearData c p k K d) : Ev (Tune c d) :=
  h.tune (by have := h.le_baseReg; omega) hd

theorem tune_station {a : Data} (ha : a ∈ K) : Tune c a :=
  ev_const.mp (h.tune_near (h.near (.of_forall ha)))

end Setup

omit [TransferAPI] in
theorem large_base : 1000000 ≤ baseLevel := by rw [baseLevel_eq]; decide

namespace Baseline

variable {d : Data} (h : Baseline c p d)
include h

theorem climate : Climate c (gasBudget coreLevel) d.1.1 :=
  .echo ((cdGauge_drop (by have := large_base; omega)).mem
    (mem_seedC.mp (mem_dataC.mp h.mem).1).1) h.hp h.loops.fst.fst.echo h.damped.ma.base h.gentle

theorem tune [Gas.StabilityAPI] : Tune c d :=
  ev_const.mp (h.climate.tune
    (le_trans (by have := large_base; rw [coreLevel_eq]; omega) (le_gasBudget _))
    (.of_forall ((dataC_drop (by have := large_base; omega)).mem h.mem)))

end Baseline
end

/-! ## Estimates API -/

def LogBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : V 4 → E) (r : ℝ) : Prop :=
  ∀ x, x ≠ 0 → cnorm n f x ≤ r * (1 + |ell x|)

structure LogCtrl (n : ℕ) (u : Ctrl) (r : ℝ) : Prop where
  metric : LogBound n u.1.1 r
  launch (x p : V 3) : x ≠ 0 → Gas.pnorm n u.1.2 x p ≤ r * (1 + |ell x|)
  stress : LogBound n u.2.1 r
  gauge : LogBound n u.2.2 r

structure LogForce (n : ℕ) (f : Force) (r : ℝ) : Prop where
  first : LogBound n f.1 r
  second : LogBound n f.2 r

/-! ### An abstraction of the three main estimates

Instead of writing each of smoothness, boundedness and locality separately,
we combine them into a single composable mapping property. -/

section Couples

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
 [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
 [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]

/-- Bounded, and equal in shadow. -/
structure Matched (u : Gauge E) (x y : Hy E) : Prop where
  left : x ≲g[u] 1
  right : y ≲g[u] 1
  close : Near (𝓝 0) (x - y)

/-- At the level of eventually finite inputs, carries smoothness at
the first. And carries matches. In particular (take two equal arguments)
takes bounded inputs to bounded outputs.

At least one degree of smoothness for ease of composition. -/
structure Couples (D : ℕ) (u : Gauge E) (v : Gauge F)
    (f : E → F) (x y : Hy E) : Prop where
  tgt : v.Valid
  smooth' : Ev (u.mem x) → Ev (u.SmoothNear v (max 1 D) f x)
  matched : Matched u x y → Matched v (f x) (f y)

variable {u : Gauge E} {v : Gauge F} {w : Gauge G} {x y : Hy E}

namespace Matched

omit [Module ℝ E] in
theorem refl (hx : x ≲g[u] 1) : Matched u x x :=
  ⟨hx, hx, by simpa only [sub_self, Near] using tendsto_const_nhds⟩

theorem prod {a b : Hy F} (h : Matched u x y) (h' : Matched v a b)
    (hu : u.Valid) (hv : v.Valid) :
    Matched (u.prod v) (x, a) (y, b) :=

  ⟨(hu.evValid.prod_iff hv.evValid).mpr ⟨h.left, h'.left⟩,
   (hu.evValid.prod_iff hv.evValid).mpr ⟨h.right, h'.right⟩,
   h.close.tendsto.prodMk_nhds h'.close⟩

omit [Module ℝ E] in
theorem constant [IsTopologicalAddGroup E] {a : E} (h : Matched u x a) :
    Near (𝓝 a) x := by
  simpa only [zero_add, sub_add_cancel, Near] using
    h.close.tendsto.add (tendsto_const_nhds (x := a))

theorem of_near [IsTopologicalAddGroup E] (hu : u.Valid)
    (hx : x ≲g[u] 1) {a : E} (ha : u.mem a) (hna : Near (𝓝 a) x) :
    Matched u x a :=
  ⟨hx, hu.bound_const ha, by
    simpa only [sub_self, Near] using hna.tendsto.sub (tendsto_const_nhds (x := a))⟩

omit [Module ℝ E] in
theorem congr (h : Matched u x y) {x' y' : Hy E}
    (hx : Ev (x = x')) (hy : Ev (y = y')) : Matched u x' y' :=
  ⟨h.left.congr hx, h.right.congr hy, h.close.tendsto.congr' (by
    filter_upwards [hx, hy] with _ hx hy using congrArg₂ _ hx hy)⟩

end Matched

namespace Couples

variable {f : E → F}

theorem smooth (h : Couples D u v f x y) (hx : Ev (u.mem x)) :
    Ev (u.SmoothNear v D f x) :=
  (h.smooth' hx).mono fun hf => hf.of_le (le_max_right ..)

theorem bound (h : Couples D u v f x x) (hx : x ≲g[u] 1) :
    f x ≲g[v] 1 :=
  (h.matched (.refl hx)).left

theorem congr (h : Couples D u v f x y) {g : E → F}
    (he : ∀ z, u.mem z → f z = g z) : Couples D u v g x y where
  tgt := h.tgt
  smooth' hx := (h.smooth' hx).mono fun hf =>
    hf.congr ((hf.src.around_mem hf.mem).mono he)
  matched hm := (h.matched hm).congr (hm.left.mem.mono fun hx => he _ hx)
    (hm.right.mem.mono fun hy => he _ hy)

theorem comp {g : F → G} (hg : Couples D v w g (f x) (f y))
    (hf : Couples D u v f x y) : Couples D u w (fun z => g (f z)) x y where
  tgt := hg.tgt
  smooth' hx := by
    have hf' := hf.smooth' hx
    have hg' := hg.smooth' (hf'.mono fun h => h.apply_mem)
    filter_upwards [hf', hg'] with _ hf hg using hg.comp hf (le_max_left ..)
  matched hm := hg.matched (hf.matched hm)

theorem pair {g : E → G} (hf : Couples D u v f x y) (hg : Couples D u w g x y) :
    Couples D u (v.prod w) (fun z => (f z, g z)) x y where
  tgt := hf.tgt.prod hg.tgt
  smooth' hx := by
    filter_upwards [hf.smooth' hx, hg.smooth' hx] with _ hf hg using hf.pair hg
  matched hm := (hf.matched hm).prod (hg.matched hm) hf.tgt hg.tgt

theorem linear (hf : BoundOp u v f) (hc : ContinuousAt f 0) :
    Couples D u v f x y where
  tgt := hf.tgt
  smooth' hx := hx.mono fun hx => hf.smoothNear hx _
  matched hm := by
    refine ⟨hf.gbound hm.left, hf.gbound hm.right, ?_⟩
    rw [← hf.zero]
    exact (hm.close.map hc).tendsto.congr' (by
      filter_upwards [hm.left.mem, hm.right.mem] with _ hx hy using hf.sub hx hy)

theorem id (hu : u.Valid) :
    Couples D u u (fun x => x) x y :=
  linear (.of_drop (.refl hu)) continuousAt_id

theorem drop (h : Couples D u v f x y) {v' : Gauge F} (hd : Drop v v') :
    Couples D u v' f x y :=
  (linear (.of_drop hd) continuousAt_id).comp h

theorem fst {f : E → F × G} (h : Couples D u (v.prod w) f x y) (hv : v.Valid) :
    Couples D u v (fun z => (f z).1) x y :=
  (linear (.of_ball h.tgt hv (LinearMap.fst ..) (fun _ _ h => h.1))
    continuous_fst.continuousAt).comp h

theorem snd {f : E → F × G} (h : Couples D u (v.prod w) f x y) (hw : w.Valid) :
    Couples D u w (fun z => (f z).2) x y :=
  (linear (.of_ball h.tgt hw (LinearMap.snd ..) (fun _ _ h => h.2))
    continuous_snd.continuousAt).comp h

theorem restrict {s : F → Prop} (h : Couples D u v f x y)
    (hv : (v.pullOn s _root_.id).Valid) (hs : ∀ z, u.mem z → s (f z)) :
    Couples D u (v.pullOn s _root_.id) f x y where
  tgt := hv
  smooth' hx := (h.smooth' hx).mono fun hf =>
    hf.pullOn hv ((hf.src.around_mem hf.mem).mono hs)
  matched hm :=
    let hr := h.matched hm
    ⟨gbound_restrict.mpr ⟨hm.left.mem.mono (fun hx => hs _ hx), hr.left⟩,
     gbound_restrict.mpr ⟨hm.right.mem.mono (fun hy => hs _ hy), hr.right⟩, hr.close⟩

theorem unrestrict {s : F → Prop} (h : Couples D u (v.pullOn s _root_.id) f x y)
    (hv : v.Valid) : Couples D u v f x y :=
  h.drop (.of_ball h.tgt hv (fun _ _ h => h.2))

theorem const (hu : u.Valid) (hv : v.Valid) {a : F} (ha : v.mem a) :
    Couples D u v (fun _ => a) x y :=
  ⟨hv, fun hx => hx.mono (fun hx => .const hu hv hx ha),
    fun _ => .refl (hv.bound_const ha)⟩

theorem zero (hu : u.Valid) (hv : v.Valid) : Couples D u v (fun _ => 0) x y :=
  const hu hv hv.zero_mem

theorem add [ContinuousAdd F] {g : E → F} (hf : Couples D u v f x y)
    (hg : Couples D u v g x y) : Couples D u v (fun z => f z + g z) x y where
  tgt := hf.tgt
  smooth' hx := by
    filter_upwards [hf.smooth' hx, hg.smooth' hx] with _ hf hg using hf.add hg

  matched hm := by
    have hv := hf.tgt.evValid
    have h := hf.matched hm
    have l := hg.matched hm
    refine ⟨hv.add h.left l.left, hv.add h.right l.right, ?_⟩
    simp only [add_sub_add_comm (f _) (g _)]
    simpa only [zero_add, Near] using h.close.tendsto.add l.close.tendsto

theorem neg [ContinuousNeg F] (hf : Couples D u v f x y) :
    Couples D u v (fun z => -f z) x y :=
  (linear (.of_ball hf.tgt hf.tgt (-LinearMap.id) (fun _ _ h => hf.tgt.neg h))
    continuousAt_id.neg).comp hf

theorem sub [IsTopologicalAddGroup F] {g : E → F} (hf : Couples D u v f x y)
    (hg : Couples D u v g x y) : Couples D u v (fun z => f z - g z) x y := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Couples
end Couples

/-! ### System estimates

Here the source order `n` can be (10 + m + D) for target order `m`.
The climate order `n` (gentleness cost) has no effect in vacuum. -/

/-- C-scale system operators. -/
class SystemAPI : Prop where
  /- Geometric auxiliaries -/
  canonical_couples {D n m : ℕ} {x y : Hy Tensor} (hn : m + 4 ≤ n)
    (hx : Modeled Base x) (hy : Modeled Base y) :
    Couples D (cdGauge n) (cdGauge m) canonical x y

  divert_couples {D n m : ℕ} {x y : Hy (Tensor × Tensor)} (hn : m + 4 ≤ n)
    (hx : Modeled Base x.1) (hy : Modeled Base y.1) :
    Couples D ((cdGauge n).prod (cdGauge n)) (cdGauge m)
      (fun z => divert z.1 z.2) x y

  driver_mem {c : Mode} {d : Data} {x : Ctrl}
    (hd : (dataC c 8).mem d) (hx : (ctrlC c 8).mem x) :
    (cdGauge 3).mem (driver d x)

  /- Stress and system -/
  stressOp_couples {c : Mode} {D n m : ℕ} {x y : Hy Seed}
    (hn : 10 + m + D ≤ n) (hx : Climate c n x.1) (hy : Climate c n y.1) :
    Couples D (seedC c n) (cdGauge m) stressOp x y

  stressLin_couples {c : Mode} {D n m : ℕ} {x y : Hy (Seed × Seed)}
    (hn : 10 + m + D ≤ n) (hx : Climate c n x.1.1) (hy : Climate c n y.1.1) :
    Couples D ((seedC c n).prod (seedC c n)) (cdGauge m)
      (fun z => stressLin z.1 z.2) x y

  modOp_couples {c : Mode} {D n m : ℕ} {x y : Hy (Data × Tensor × Ctrl)}
    (hn : 10 + m + D ≤ n) (hx : Climate c n x.1.1.1) (hy : Climate c n y.1.1.1)
    (hx' : Modeled Base (x.1.1.1 + x.2.1)) (hy' : Modeled Base (y.1.1.1 + y.2.1)) :
    Couples D ((dataC c n).prod ((cdGauge n).prod (ctrlC c n))) (forceC c m)
      (fun z => modOp z.1 z.2.1 z.2.2) x y

  remainder_couples {c : Mode} {D n m : ℕ} {x y : Hy (Data × Ctrl)}
    (hn : 10 + m + D ≤ n) (hx : Climate c n x.1.1.1) (hy : Climate c n y.1.1.1)
    (hx' : Climate c n (x.1.1.1 + x.2.1.1)) (hy' : Climate c n (y.1.1.1 + y.2.1.1)) :
    Couples D ((dataC c n).prod (ctrlC c n)) (forceC c m)
      (fun z => remainder z.1 z.2) x y

  lin_growth {c : Mode} {p k : ℕ} {K} (h : Setup c p k K) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃d⦄, d ∈ K → ∀ ⦃x⦄, (ctrlC c (100 + baseLevel)).mem x →
      ∀ ⦃r⦄, LogCtrl (100 + baseLevel) x r → LogForce (50 + baseLevel) (linOp d x) (C * r)

namespace SystemAPI

section
variable [SystemAPI]

theorem linOp_couples {x y : Hy (Data × Ctrl)}
    (hn : 10 + m + D ≤ n) (hx : Climate c n x.1.1.1) (hy : Climate c n y.1.1.1) :
    Couples D ((dataC c n).prod (ctrlC c n)) (forceC c m)
      (fun z => linOp z.1 z.2) x y := by
  have hv := (dataC_solid (c := c) (k := n)).valid.prod ctrlC_solid.valid (q := ctrlC c n)
  have hi := Couples.id (D := D) (x := x) (y := y) hv
  have hp := (hi.fst dataC_solid.valid).pair
    ((Couples.zero hv (cdGauge_valid (E := EAlg.Ten ℝ) (n := 4) n)).pair
      (hi.snd ctrlC_solid.valid))
  simpa only [modOp_zero_metric] using
    (modOp_couples hn hx hy (by simpa only [add_zero] using hx.base)
      (by simpa only [add_zero] using hy.base)).comp hp

theorem smooth_modOp {d : Hy Data} {j : Hy Tensor} {x : Hy Ctrl}
    (hn : 10 + m + D ≤ n) (hc : Climate c n d.1.1) (hc' : Modeled Base (d.1.1 + j))
    (hd : Ev ((dataC c n).mem d)) (hj : Ev ((cdGauge n).mem j)) (hx : Ev ((ctrlC c n).mem x)) :
    Ev (Gauge.SmoothNear ((dataC c n).prod ((cdGauge n).prod (ctrlC c n))) (forceC c m)
      D (fun z => modOp z.1 z.2.1 z.2.2) (d, j, x)) := by
  apply (modOp_couples (x := (d, j, x)) (y := (d, j, x)) hn hc hc hc' hc').smooth
  filter_upwards [hd, hj, hx] with _ hd hj hx using
    (mem_prod dataC_solid.valid ((cdGauge_valid n).prod ctrlC_solid.valid)).mpr
      ⟨hd, (mem_prod (cdGauge_valid n) ctrlC_solid.valid).mpr ⟨hj, hx⟩⟩

theorem smooth_remainder {d : Hy Data} {x : Hy Ctrl}
    (hn : 10 + m + D ≤ n) (hc : Climate c n d.1.1) (hc' : Climate c n (d.1.1 + x.1.1))
    (hd : Ev ((dataC c n).mem d)) (hx : Ev ((ctrlC c n).mem x)) :
    Ev (Gauge.SmoothNear ((dataC c n).prod (ctrlC c n)) (forceC c m)
      D (fun z => remainder z.1 z.2) (d, x)) := by
  apply (remainder_couples (x := (d, x)) (y := (d, x)) hn hc hc hc' hc').smooth
  filter_upwards [hd, hx] with _ hd hx using
    (mem_prod dataC_solid.valid ctrlC_solid.valid).mpr ⟨hd, hx⟩

end
end SystemAPI

theorem BoundOp.of_smooth {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {u : Gauge E} {v : Gauge F} {f : E → F} (hf : LinOn u f)
    (hs : u.SmoothNear v D f 0) (hD : 1 ≤ D) : BoundOp u v f := by
  have h := hs.around hD
  rw [hf.zero] at h
  exact .of_near hf hs.tgt (r := 1) (by
    simpa only [sub_zero] using h.eventually (hs.tgt.around_ball one_pos))

theorem Couples.boundOp {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    {u : Gauge E} {v : Gauge F} {w : Gauge G} {f : E → F → G} {a : Hy E}
    (hc : Couples D (u.prod v) w (fun z => f z.1 z.2) (a, 0) (a, 0))
    (hu : u.Valid) (ha : Ev (u.mem a)) (hf : Ev (LinOn v (f a))) :
    Ev (BoundOp v w (f a)) := by
  have hs := hc.smooth' (by
    filter_upwards [ha, hf] with _ ha hf using
      (mem_prod hu hf.src).mpr ⟨ha, hf.src.zero_mem⟩)
  filter_upwards [ha, hf, hs] with _ ha hf hs
  apply BoundOp.of_smooth hf _ (le_max_left 1 D)
  have hi := Gauge.SmoothNear.const (d := max 1 D) hf.src hu hf.src.zero_mem ha
  exact hs.comp (hi.pair (.id hf.src hf.src.zero_mem)) (le_max_left ..)

section
variable [SystemAPI] [TransferAPI] [Gas.StabilityAPI]

namespace Climate

theorem stressLin_boundOp {y : Hy Seed} (hc : Climate c n y.1) (hn : 10 + m ≤ n)
    (hy : Ev ((seedC c n).mem y)) : Ev (BoundOp (seedC c n) (cdGauge m) (stressLin y)) := by
  apply (SystemAPI.stressLin_couples (D := 0) (x := (y, 0)) (y := (y, 0)) hn hc hc).boundOp
    seedC_solid.valid hy
  have hl := seedC_drop (c := c) (show 8 ≤ n by omega)
  have hh := hc.harmony (y := y) (by omega) (hy.mono fun hy => hl.mem hy)
  exact hh.mono fun h => h.stressLin_linear.pre hl.src (fun _ => hl.mem)

theorem linOp_boundOp {d : Hy Data} (hc : Climate c n d.1.1) (hn : 10 + m ≤ n)
    (hd : Ev ((dataC c n).mem d)) : Ev (BoundOp (ctrlC c n) (forceC c m) (linOp d)) := by
  apply (SystemAPI.linOp_couples (D := 0) (x := (d, 0)) (y := (d, 0)) hn hc hc).boundOp
    dataC_solid.valid hd
  have h8 : 8 ≤ n := by omega
  have ht := hc.tune (d := d) h8 (hd.mono fun hd => (dataC_drop h8).mem hd)
  exact ht.mono fun h => h.linOp_linear.pre ctrlC_solid.valid (fun _ => (ctrlC_drop h8).mem)

theorem modOp_boundOp {d : Hy Data} {j : Hy Tensor}
    (hc : Climate c n d.1.1) (hc' : Modeled Base (d.1.1 + j)) (hn : 11 + m ≤ n)
    (hd : Ev ((dataC c n).mem d)) (hj : Ev ((cdGauge n).mem j)) :
    Ev (BoundOp (ctrlC c n) (forceC c m) (modOp d j)) := by
  have hs := SystemAPI.smooth_modOp (x := 0) (m := m) (D := 1) (by omega) hc hc' hd hj
    (.of_forall ctrlC_solid.valid.zero_mem)
  have h8 : 8 ≤ n := by omega
  have ht := hc.tune (d := d) h8 (hd.mono fun hd => (dataC_drop h8).mem hd)
  filter_upwards [hd, hj, hs, ht] with i hd hj hs ht
  have hv := ctrlC_solid (c := c) (k := n) |>.valid
  exact BoundOp.of_smooth ((ht.modOp_linear _).pre hv (fun _ => (ctrlC_drop h8).mem))
    (hs.comp (f := fun x => (d, j, x))
      ((Gauge.SmoothNear.const hv dataC_solid.valid hv.zero_mem hd).pair
      ((Gauge.SmoothNear.const hv (cdGauge_valid _) hv.zero_mem hj).pair (.id hv hv.zero_mem)))
      le_rfl) le_rfl

end Climate

namespace Baseline
variable {d : Data} (h : Baseline c p d)
include h

theorem stressLin_boundOp : BoundOp (seedC c (900 + baseLevel)) (cdGauge (700 + baseLevel))
    (stressLin d.1) := by
  have := large_base
  have hk : 900 + baseLevel ≤ gasBudget coreLevel :=
    le_trans (by rw [coreLevel_eq]; omega) (le_gasBudget _)
  exact ev_const.mp ((h.climate.drop hk).stressLin_boundOp (by omega)
    (.of_forall ((seedC_drop (by omega)).mem (mem_dataC.mp h.mem).1)))

theorem linOp_boundOp : BoundOp (ctrlC c (600 + baseLevel)) (forceC c (200 + baseLevel))
    (linOp d) := by
  have := large_base
  have hk : 600 + baseLevel ≤ gasBudget coreLevel :=
    le_trans (by rw [coreLevel_eq]; omega) (le_gasBudget _)
  exact ev_const.mp ((h.climate.drop hk).linOp_boundOp (by omega)
    (.of_forall ((dataC_drop (by omega)).mem h.mem)))

omit [SystemAPI] in
theorem stressLin_scroll {x : Seed} (hx : (seedC c (900 + baseLevel)).mem x) :
    stressLin d.1 (scroll p x) = scroll p (stressLin d.1 x) := by
  simpa only [h.loops.fst.eq] using
    h.tune.harmony.stressLin_scroll ((seedC_drop (by omega)).mem hx) p

omit [SystemAPI] in
theorem bianchi_lin [Gravity.API] [Gas.Conservation]
    {x : Seed} (hx : (seedC c (900 + baseLevel)).mem x) :
    divert d.1.1 (stressLin d.1 x) + divertLin d.1.1 x.1 d.2.1 = 0 := by
  rw [← h.exactData]
  exact h.tune.harmony.bianchi_lin ((seedC_drop (by omega)).mem hx)

end Baseline

namespace Setup

variable {K : Set Data} (h : Setup c p k K)
include h

theorem linOp_near {d : Hy Data} (hd : NearData c p k K d) :
    Ev (BoundOp (ctrlC c (100 + baseLevel)) (forceC c (50 + baseLevel)) (linOp d)) :=
  ((h.climate_near hd).drop (by have := h.le_budget; omega)).linOp_boundOp (by omega)
    ((dataC_drop (by have := h.le_baseReg; omega)).gbound hd.bound).mem

theorem linOp_station {a : Data} (ha : a ∈ K) :
    BoundOp (ctrlC c (100 + baseLevel)) (forceC c (50 + baseLevel)) (linOp a) :=
  ev_const.mp (h.linOp_near (h.near (.of_forall ha)))

omit [Gas.StabilityAPI]

theorem linOp_local {d d' : Hy Data}
    (hd : NearData c p k K d) (hd' : NearData c p k K d') (hc : Near (𝓝 0) (d - d'))
    {x x' : Hy Ctrl} (hx : Matched (ctrlC c (260 + baseLevel)) x x') :
    Matched (forceC c (240 + baseLevel)) (linOp d x) (linOp d' x') := by
  have h₁ := dataC_drop (c := c)
    (show 260 + baseLevel ≤ baseReg c k by have := h.le_baseReg; omega)
  have h₂ : 260 + baseLevel ≤ gasBudget k := by have := h.le_budget; omega
  have hm : Matched (dataC c (260 + baseLevel)) d d' :=
    ⟨h₁.gbound hd.bound, h₁.gbound hd'.bound, hc⟩
  exact (SystemAPI.linOp_couples (D := 0) (by omega)
    ((h.climate_near hd).drop h₂) ((h.climate_near hd').drop h₂)).matched
    (hm.prod hx dataC_solid.valid ctrlC_solid.valid)

end Setup
end

/-! ## Uniform determinant bound -/

theorem uniform_constant {A : Type*} (P : Hy (ℝ → A → Prop))
    (h : ∀ x : Hy A, ∃ C : ℝ, Ev (∀ r ≥ C, P r x)) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ x, P C x) := by
  obtain ⟨N, hN⟩ := uniformize (fun n x => ∀ r ≥ (n : ℝ), P r x)
    (.of_forall fun x _ _ hnm h r hr => h r ((Nat.cast_le.mpr hnm).trans hr))
    (fun x =>
      let ⟨C, hC⟩ := h x
      let ⟨n, hn⟩ := exists_nat_gt C
      ⟨n, hC.mono fun h r hr => h r (hn.le.trans hr)⟩)
  exact ⟨N + 1, by positivity, hN.mono fun h x => h x _ (lt_add_one _).le⟩

theorem dy_band_near {x : Hy (V n)} (hx : Ev (x ≠ 0)) {p : ℤ} (hp : 0 < p) :
    ∃ j : Hy ℤ, ∃ y : V n, y ≠ 0 ∧ Near (𝓝 y) (dy (j * p) x) := by
  obtain ⟨j, hj⟩ := ev_exists.mp (hx.mono fun hx => exists_dy_mem_band hx 0 hp)
  obtain ⟨y, hy, hy'⟩ := compact_near (isCompact_band ..) hj
  exact ⟨j, y, hy.1, hy'⟩

theorem modeled_value {P : Tensor → Prop} {g : Hy Tensor} (h : Modeled P g)
    {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    ∃ a : Tensor, P a ∧ ∃ y : V 4, y ≠ 0 ∧ Near (𝓝 (a y)) (g x) := by
  obtain ⟨j, y, hy, ht⟩ := dy_band_near hx one_pos
  obtain ⟨a, ha, hc⟩ := h (-(j * 1))
  refine ⟨a, ha, y, hy, ?_⟩
  exact ((hc y hy).tendsto.comp (tendsto_id.prodMk ht.tendsto)).congr'
    (.of_forall (by intro; simp only [Function.comp_apply, id_eq, recenter_apply, dy_neg_dy]))

theorem det_bound_modeled {g : Hy Tensor} (h : Modeled Base g) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ x, x ≠ 0 → 1 ≤ C * |(EAlg.mat (g x)).det|) := by
  apply uniform_constant
  intro x
  by_cases hx : Ev (x ≠ 0)
  · obtain ⟨a, ha, y, hy, ht⟩ := modeled_value h hx
    have hd := abs_pos.mpr (det_ne_of_good ha.good hy)
    have hc : Continuous (fun v => |(EAlg.mat v).det|) :=
      EAlg.mat.continuous.matrix_det.abs
    refine ⟨1 / (|(EAlg.mat (a y)).det| / 2), ?_⟩
    filter_upwards [(ht.map hc.continuousAt).tendsto.eventually (le_mem_nhds (half_lt_self hd))]
      with _ ht r hr _
    exact le_trans ((div_le_iff₀ (half_pos hd)).mp hr)
      (mul_le_mul_of_nonneg_left ht ((by positivity : (0 : ℝ) ≤ _).trans hr))
  · exact ⟨0, (ev_not.mpr hx).mono fun h _ _ hx => (h hx).elim⟩

theorem incOp_zero (d : Data) : incOp d 0 = 0 := by
  simp [incOp, driver, (gaugeC_linear _).zero, (gaugeZ_linear _).zero]

theorem Tune.remainder_zero {d : Data} (h : Tune c d) : remainder d 0 = 0 := by
  rw [remainder, incOp_zero, (h.modOp_linear _).zero, sub_self]

/-! ## Removal of the gauge term -/

theorem Triker.physical {g u s : Tensor} {b : BlockField} {z : VField} (ht : Triker g b)
    (hz : (cdGauge 3).mem z) (hu : IsCd 1 u) (hs : IsCd 1 s)
    (he : gaugeZ b z = s - u) (hd : divert g s = divert g u) : u = s := by
  have h0 : z = 0 := ht hz (by rw [he, (divert_linear _).sub hs hu, hd, sub_self])
  rw [h0, (gaugeZ_linear _).zero] at he
  exact (sub_eq_zero.mp he.symm).symm

section
variable [SystemAPI] [Gravity.API] [Gas.Conservation] {d : Data} {x : Ctrl}

/-- For conserved targets (conservation may even hold only off the cap),
linearized solvability in the joint system recovers the intrinsic equation. -/
theorem Tune.cap_of_lin (h : Tune c d) (he : ExactData d) (ht : Triker d.1.1 d.2.2)
    (hx : (ctrlC c 8).mem x) {R : Tensor} (hR : IsCd 1 R)
    (hl : linOp d x = (R, -divert d.1.1 R)) :
    Cap c.α (stressLin d.1 x.1 - R) := by
  obtain ⟨hy, hs, -⟩ := mem_ctrlC.mp hx
  obtain ⟨hc, hs⟩ := mem_capG.mp hs
  rw [linOp, Prod.mk.injEq] at hl
  have hu := h.harmony.stressLin_cd hy

  suffices stressLin d.1 x.1 - R = x.2.1 by rwa [this]
  apply ht.physical (SystemAPI.driver_mem h.mem hx) (hu.sub hR) (cd_of_mem hs order1)
  · rw [← hl.1]; abel
  · have hb := h.harmony.bianchi_lin hy
    rw [he] at hb
    rw [(divert_linear _).sub hu hR, sub_eq_add_neg, ← hl.2, add_left_comm, hb, add_zero]

/-- Joint solution removes gauge even off base, using persistence of the
trivial kernel property. -/
theorem exact_of_inc (hd : (dataC c 8).mem d) (hx : (ctrlC c 8).mem x)
    (hy : Harmony c (d.1 + x.1)) (ht : Triker (d.1.1 + x.1.1) d.2.2)
    (hl : incOp d x + residual d = 0) : ExactSeed c.α (d.1 + x.1) := by
  obtain ⟨hc, hs⟩ := mem_capG.mp (mem_dataC.mp hd).2.1
  obtain ⟨hc', hs'⟩ := mem_capG.mp (mem_ctrlC.mp hx).2.1
  suffices stressOp (d.1 + x.1) = d.2.1 + x.2.1 by
    rw [ExactSeed, this]
    exact hc.add hc'
  rw [incOp, residual, Prod.mk_add_mk, ← Prod.mk_zero_zero, Prod.mk.injEq] at hl
  apply ht.physical (SystemAPI.driver_mem hd hx) hy.stressOp_cd
    ((cd_of_mem hs order1).add (cd_of_mem hs' order1))
  · rw [← sub_eq_zero]
    refine Eq.trans ?_ hl.1
    abel
  · refine Eq.trans ?_ hy.bianchi.symm
    simpa only [sub_add_cancel] using hl.2

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
