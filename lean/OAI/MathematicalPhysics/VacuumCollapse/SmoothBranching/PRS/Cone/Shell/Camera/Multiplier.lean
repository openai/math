module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DCloseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.MusicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.PRSVacuumConeShellMask

/-!
# Cylinder multipliers on slots and penalties

The quiet-hole construction uses a different statistical experiment
on each patch in log radius. To splice the estimates for these
experiments we have to work on both sides: cutting off the inputs
and cutting off the propagation and residual costs of the outputs.
Here we develop the cost calculus that lets us do both.

A key check for both is the commutator of a slowly varying cylinder
multiplier with the linear equation. We derive this for the cylinder
versions CStamp and CSlip of the prices, as in D.Production.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Camera

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 40000

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Stat Stat.D Cyl Render Set Filter
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ultra Micro EAlg

/-! ## Commuting a cylinder multiplier with a jet -/

section

abbrev Mask := V 4 → ℝ

def cross (η : Mask) (u : Tensor) : DiffSlot → Tensor
  | .val => 0
  | .grad i => rpd i η • u
  | .hess i j => rpd i (rpd j η) • u + rpd j η • rpd i u + rpd i η • rpd j u -
      (fun x => dir x i • (rpd j η • u) x)

variable {η : Mask} {u : Tensor}

theorem cross_eq (hc : IsCd 2 η) (hu : IsCd 2 u) (x : V 4) (i : DiffSlot) :
    cross η u i x = (jPhys (η • u) x - η x • jPhys u x).part i := by
  change _ = (jPhys (η • u) x).part i - η x • (jPhys u x).part i
  rw [← physSlot_eq (hc.smul hu), ← physSlot_eq hu]
  have hc1 : IsCd 1 η := hc.of_le (by norm_num)
  have hu1 : IsCd 1 u := hu.of_le (by norm_num)
  cases i with
  | val => exact (sub_self (η x • u x)).symm
  | grad i =>
    rw [physSlot, physSlot, rpd_smul _ hc1 hu1, Pi.add_apply]
    exact (add_sub_cancel_right _ (η x • rpd i u x)).symm
  | hess i j =>
    have hcj : IsCd 1 (rpd j η) := hc.rpd j (by norm_num)
    have huj : IsCd 1 (rpd j u) := hu.rpd j (by norm_num)
    simp only [cross, physSlot, rpd_smul j hc1 hu1, rpd_add i (hcj.smul hu1) (hc1.smul huj),
      rpd_smul i hcj hu1, rpd_smul i hc1 huj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply']
    rw [smul_add, smul_sub, smul_comm (dir x i) (η x)]
    abel

theorem comm_eq (d : Core) (η : Mask) (u : Tensor) :
    lhs d (η • u) - η • lhs d u = fun x =>
      tensor₁ ℝ (d.linField x) (jPhys (η • u) x - η x • jPhys u x) := by
  funext x
  rw [Pi.sub_apply, Pi.smul_apply', lhs_field, lhs_field, map_sub,
    tensor₁_act, tensor₁_act, act₁_smul]

end

variable [Freq]
local notation "N" => Freq.N

section
variable [Later]
variable {α : Prop} {q A : Hy ℝ} {u : Hy Tensor} {η : Hy Mask} {d d' : Hy Core}

abbrev FilterMask (η : Hy Mask) := CStamp False 1 η 1

section

variable [BridgeAPI] [PacketAPI]

private theorem dr (h : FilterMask η) (i : Ix) : FilterMask (rpd i η) := by
  simpa only [one_mul] using h.rpd i

theorem comm_stamp (hu : CStamp α q u A) (hc : FilterMask η) (hd : Background d) :
    CStamp α q (lhs d (η • u) - η • lhs d u) (q * A) := by
  have hv := hu.trans (show A ≲ₛ q * A by fgrow [hu.scale.lower]) (hu.scale.tame.mul hu.tame)
  have hj (i : DiffSlot) : CStamp α q (cross η u i) (q * A) := by
    cases i with
    | val => exact CStamp.zero hv.scale hv.tame
    | grad i => exact hv.times₁ (dr hc i)
    | hess i j =>
      exact (((hv.times₁ (dr (dr hc j) i)).add ((hu.rpd i).times₁ (dr hc j))).add
        ((hu.rpd j).times₁ (dr hc i))).sub
        ((hv.times₁ (dr hc j)).times₁ ((cnice_dir.stamp .one .one).apply i))
  simp only [comm_eq]
  refine CStamp.pack₁ ?_ (tensor₁ ℝ) ((hd.linField.mono_budget sharp_le).stamp .one .one)
  refine .pi hv.scale hv.tame fun ⟨i, j⟩ => ((hj i).apply j).congr ?_
  filter_upwards [hc.low.reg.cd (.of_forall one_ne_zero) 2,
    hu.low.reg.cd (.of_forall one_ne_zero) 2]
    with _ hc hu
  exact funext fun x => congrFun (cross_eq hc hu x i) j

variable [SliceFeeAPI]

theorem comm_slip (hu : CSlip α q u A) (hc : FilterMask η) (hd : Background d) :
    CSlip α q (lhs d (η • u) - η • lhs d u) (q * A) := by
  have hv := hu.trans (show A ≲ₛ q * A by fgrow [hu.scale.lower]) (hu.scale.tame.mul hu.tame)
  have hj (i : DiffSlot) : CSlip α q (cross η u i) (q * A) := by
    cases i with
    | val => exact CSlip.zero hv.scale hv.tame
    | grad i => exact hv.times₁ (dr hc i)
    | hess i j =>
      exact (((hv.times₁ (dr (dr hc j) i)).add ((hu.rpd i).times₁ (dr hc j))).add
        ((hu.rpd j).times₁ (dr hc i))).sub
        ((hv.times₁ (dr hc j)).times₁ ((cnice_dir.stamp .one .one).apply i))
  simp only [comm_eq]
  refine CSlip.pack₁ ?_ (tensor₁ ℝ) ((hd.linField.mono_budget sharp_le).stamp .one .one)
  refine .pi hv.scale hv.tame fun ⟨i, j⟩ => ((hj i).apply j).congr ?_
  filter_upwards [hc.low.reg.cd (.of_forall one_ne_zero) 2,
    hu.low.reg.cd (.of_forall one_ne_zero) 2]
    with _ hc hu
  exact funext fun x => congrFun (cross_eq hc hu x i) j

end

/-! ## Multiplier comparison of two backgrounds -/

structure Gate (η : Hy Mask) (d d' : Hy Core) : Prop where
  mask : FilterMask η
  l : Background d
  r : Background d'
  row ⦃x : Hy (V 4)⦄ : Ev (η x ≠ 0) → Tiny (dist (d.row x) (d'.row x))

namespace Gate

omit [Later] in
theorem refl (hc : FilterMask η) (hd : Background d) : Gate η d d :=
  ⟨hc, hd, hd, fun _ _ => Tiny.of_zero (.of_forall (dist_self _))⟩

omit [Later] in
theorem symm (h : Gate η d d') : Gate η d' d :=
  ⟨h.mask, h.r, h.l, fun _ he => (h.row he).of_eq (.of_forall (dist_comm ..))⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : Hy (V 4 → E)}

omit [Later] in
theorem mask_fuzz (hc : FilterMask η)
    (h : ∀ x : Hy (V 4), Ev (η x ≠ 0) → Tiny (dist (f x) (g x))) :
    η • f ≋ η • g := by
  intro x
  simp only [Pi.smul_apply', dist_smul₀]
  by_cases he : Ev (η x = 0)
  · exact Tiny.of_zero (he.mono fun he => by rw [he, norm_zero, zero_mul])
  exact (h x (ev_not.mpr he)).mul_left (hc.low.reg.val x)

omit [Later] in
private theorem times (hc : FilterMask η) (hf : CReg f) : CReg (η • f) := by
  simpa only [one_mul] using! hc.low.reg.smul hf

private def cell (ξ : Mask) (d : Core) : V 4 → RowArg := fun x =>
  (Jets.ofWJ (rj2 (ξ • d.g) x), rj2 (ξ • d.block) x, dir x, (ξ • d.stress) x)

omit [Freq] [Later] in
private theorem patch {ξ : Mask} {x : V 4} (he : ξ =ᶠ[𝓝 x] 1) (d : Core) :
    cell ξ d x = d.row x := by
  delta cell
  simp only [Core.row, Pi.smul_apply', he.self_of_nhds, Pi.one_apply, one_smul]
  rw [rj2_congr (g := d.g) (he.mono fun _ h => by rw [Pi.smul_apply', h, Pi.one_apply, one_smul]),
    rj2_congr (g := d.block) (he.mono fun _ h => by rw [Pi.smul_apply', h, Pi.one_apply, one_smul])]

/-- To compare through a mask it suffices to have negligible
value differences (no jet required) on a slightly larger mask. -/
theorem from_near (hc : FilterMask η) (hd : Background d) (hd' : Background d')
    {ξ : Hy Mask} (hk : FilterMask ξ) (hwide : Ev (∀ x, η x ≠ 0 → ξ =ᶠ[𝓝 x] 1))
    (hnear : ∀ x : Hy (V 4), Ev (ξ x ≠ 0) →
      Tiny (dist (d.g x) (d'.g x)) ∧ Tiny (dist (d.block x) (d'.block x)) ∧
      Tiny (dist (d.stress x) (d'.stress x))) :
    Gate η d d' := by
  have hg : ξ • d.g ≋ ξ • d'.g := mask_fuzz hk fun x he => (hnear x he).1
  have hb : ξ • d.block ≋ ξ • d'.block := mask_fuzz hk fun x he => (hnear x he).2.1
  have ht : ξ • d.stress ≋ ξ • d'.stress := mask_fuzz hk fun x he => (hnear x he).2.2
  have hr : cell ξ d ≋ cell ξ d' :=
    ((hg.rj2 (times hk hd.g.reg_sharp) (times hk hd'.g.reg_sharp)).clm_pres
      (Jets.wjEquiv (K := ℝ)).symm.toContinuousLinearMap).pair_pres
      ((hb.rj2 (times hk hd.block.reg_sharp) (times hk hd'.block.reg_sharp)).pair_pres
        ((Fuzz.refl (dir (n := 4))).pair_pres ht))
  refine ⟨hc, hd, hd', fun x he => (hr x).of_eq ?_⟩
  filter_upwards [he, hwide] with _ he hw
  rw [patch (hw x he), patch (hw x he)]

variable (h : Gate η d d')
include h

open scoped ContDiff in
private theorem coeff {F : RowArg → E} (hf : ∀ y, y.Admissible → ContDiffAt ℝ ∞ F y) :
    η • puncture (fun x => F (d.row x)) ≋ η • puncture (fun x => F (d'.row x)) := by
  refine mask_fuzz h.mask fun x he => ?_
  have hx : Ev (x ≠ 0) := by
    filter_upwards [he, h.mask.low.zero] with _ he hz he' using he (he' ▸ hz)
  refine ((h.row he).image_halo (h.l.row_halo hx) hf).of_eq (hx.mono fun hx => ?_)
  rw [puncture_eq _ hx, puncture_eq _ hx]

theorem lin_fuzz (hu : CReg u) :
    η • lhs d u ≋ η • lhs d' u := by
  have hc : η • d.linField ≋ η • d'.linField :=
    h.coeff (F := D.lin) fun _ hy => hy.lin_cd
  have hj := hu.phys_one
  have hv := Fuzz.refl (jPhys u)
  intro x
  have ht := hc.act₁ hv (times h.mask h.l.linField.reg_sharp) hj x
  simpa only [Pi.smul_apply', lhs_field, smul_act₁] using ht

theorem quad_fuzz (hu : CReg u) :
    η • quadOp d u u ≋ η • quadOp d' u u := by
  have hc : η • d.quadField ≋ η • d'.quadField :=
    h.coeff (F := fun y => D.quad y.g) fun _ hy => hy.quad_cd
  have hj := hu.phys_one
  have hv := Fuzz.refl (jPhys u)
  intro x
  have ht := hc.act₂ hv hv (times h.mask h.l.quadField.reg_sharp) hj hj x
  simpa only [Pi.smul_apply', quadOp_field, smul_act₂] using ht

theorem cubic_fuzz (hu : CReg u) :
    η • cubicOp d u u u ≋ η • cubicOp d' u u u := by
  have hc : η • d.cubicField ≋ η • d'.cubicField :=
    h.coeff (F := fun y => D.cubic y.g) fun _ hy => hy.cubic_cd
  have hj := hu.phys_one
  have hv := Fuzz.refl (jPhys u)
  intro x
  have ht := hc.act₃ hv hv hv (times h.mask h.l.cubicField.reg_sharp) hj hj hj x
  simpa only [Pi.smul_apply', cubicOp_field, smul_act₃] using ht

variable [BridgeAPI] [PacketAPI]

theorem stamp (hu : CStamp α q u A) :
    CStamp α q (lhs d (η • u) - η • lhs d' u) (q * A) :=
  (comm_stamp hu h.mask h.l).fuzz
    ((((hu.times₁ h.mask).lhs h.l).low.reg).sub ((hu.lhs h.r).times₁ h.mask).low.reg)
    ((Fuzz.refl _).sub (h.lin_fuzz hu.low.reg))

theorem slip [SliceFeeAPI] (hu : CSlip α q u A) :
    CSlip α q (lhs d (η • u) - η • lhs d' u) (q * A) :=
  (comm_slip hu h.mask h.l).fuzz
    ((((hu.times₁ h.mask).lhs h.l).low.reg).sub ((hu.lhs h.r).times₁ h.mask).low.reg)
    ((Fuzz.refl _).sub (h.lin_fuzz hu.low.reg))

end Gate

/-! ## Pullback of penalties -/

variable {B : Hy ℝ}

namespace Gate

section
variable [BridgeAPI] [PacketAPI] [SliceFeeAPI]

/-- The cost of one commutator fits the residual charge. -/
theorem charge (h : Gate η d d') (hA : Tame A)
    (hu : CSlip α q u (A * q ^ (-1-sExp))) :
    CSlip α q (lhs d (η • u) - η • lhs d' u) (A * q ^ (-sExp)) :=
  (h.slip hu).trans (by fgrow [hu.scale.pos])
    (hA.mul (hu.scale.tame.rpow_posBase hu.scale.pos _))

/-- Transfer residual costs from the other background by pulling
back the penalty. The product rule handles both the gradient
and the packet splitting. -/
def pull (h : Gate η d d') (π : Penalty d B) : Penalty d' B where
  Cost := fun (f : Hy Tensor) (A : Hy ℝ) => π.Cost (η • f) A
  zero := π.congr π.zero (.of_forall (smul_zero _).symm)
  congr hf he := π.congr hf (he.mono fun he => congrArg (η • ·) he)
  add hf hg := π.congr (π.add hf hg) (.of_forall (smul_add ..).symm)
  trans hf he := π.trans hf he
  smul ha hf := π.congr (π.smul ha hf) (.of_forall (smul_comm ..))
  sum {_ _ _ f _} hk hf := π.congr (π.sum (f := fun i => η • f i) hk hf)
    (.of_forall (Finset.smul_sum ..).symm)
  direct {q A f} hq hb hA hl hs :=
    let hu : CSlip False q f (A * q ^ (-sExp)) :=
      ⟨hq, hA.mul (hq.tame.rpow_posBase hq.pos _), hl.bundle, hs⟩
    π.direct hq hb hA (hu.times₁ h.mask).low (hu.times₁ h.mask).slice
  gradient {A f} hA hl hs hd := by
    have hu : CSlip False N f A := ⟨Freq.scale, hA, hl.bundle, hs⟩
    apply π.gradient hA (hu.times₁ h.mask).low (hu.times₁ h.mask).slice
    intro i
    have hv : CSlip False N (rpd i f) A := ⟨Freq.scale, hA, (hu.rpd i).bundle, hd i⟩
    refine (((hu.times₁ (dr h.mask i)).add (hv.times₁ h.mask)).congr ?_).slice
    filter_upwards [h.mask.low.reg.cd (.of_forall one_ne_zero) 1,
      hl.reg.cd (.of_forall one_ne_zero) 1] with _ hc hf using (rpd_smul i hc hf).symm
  packet {q A f b} hq hb hA hf hs hl ht he hw := by
    have hT (x : ℝ) := hA.mul (hq.tame.rpow_posBase hq.pos x)
    have hu : CSlip True q f (A * q ^ dExp) := ⟨hq.scale, hT _, hf.bundle, hs⟩
    have hv : CSlip False q b (A * q ^ (-1-sExp)) := ⟨hq.scale, hT _, hl.bundle, ht⟩
    have hz : CSlip False q (f - lhs d' b) (A * q ^ (-sExp)) :=
      ⟨hq.scale, hT _, he.bundle, hw⟩
    have hr : CSlip False q (η • f - lhs d (η • b)) (A * q ^ (-sExp)) :=
      ((hz.times₁ h.mask).sub (h.charge hA hv)).congr (.of_forall (by
        intro _
        change (η • (f - lhs d' b)) - _ = _
        rw [smul_sub, sub_sub_sub_cancel_right]))
    exact π.packet hq hb hA ((hu.times₁ h.mask).bundle.packet trivial hq) (hu.times₁ h.mask).slice
      (hv.times₁ h.mask).low (hv.times₁ h.mask).slice hr.low hr.slice

end
end Gate

/-! ## Input transfer -/

abbrev Cap := V 3 → ℝ

def clip (η : Mask) (ζ : Cap) : Parts →ₗ[ℝ] Parts where
  toFun p := (fun i => η • p.1 i, ζ • p.2)
  map_add' _ _ := Prod.ext (funext fun _ => smul_add ..) (smul_add ..)
  map_smul' c p := Prod.ext (funext fun i => smul_comm η c (p.1 i)) (smul_comm ζ c p.2)

omit [Freq] [Later] in
theorem through_clip (η : Mask) (ζ : Cap) (n r : ℝ) (p : Parts) :
    Parts.through n r (clip η ζ p) = η • Parts.through n r p := by
  rw [Parts.through_apply, Parts.through_apply, Finset.smul_sum]
  rfl

def FilterCap (ζ : Hy Cap) := ∀ k : ℕ, ζ ≲g[subpow, cdGauge k] 1

variable {ζ : Hy Cap}

omit [Later] in
theorem FilterCap.cost (hz : FilterCap ζ) {F : Hy Launch} (hf : LightCost subpow F A) :
    LightCost subpow (ζ • F) A := by
  intro k
  obtain ⟨s, hs, hs'⟩ := hz k
  obtain ⟨r, hr, hr'⟩ := hf k
  refine ⟨_, (hs.and hr).mono (fun h => Gas.PhaseBall.lmul h.2 h.1), ?_⟩
  fgrow [hs', hr']

variable {δ : ℝ} [BridgeAPI] [PacketAPI] [SliceFeeAPI]

theorem Gate.slot (h : Gate η d d') (hq : Scale q) (hu : Slot d' δ q u) :
    Slot d δ q (η • u) := by
  have hT (x : ℝ) := (radius_tame δ).mul (hq.tame.rpow_posBase hq.pos x)
  have hv : CSlip True q u (radius N δ * q ^ (-1-sExp)) :=
    ⟨hq, hT _, hu.bundle, hu.slice⟩
  have hz : CSlip True q (lhs d' u) (radius N δ * q ^ dExp) :=
    ⟨hq, hT _, (hv.lhs h.r).bundle, hu.eqn⟩
  have hc := (h.charge (radius_tame δ) hv).trans (by dgrow [hq.lower, hq.pos]) (hT dExp)
  exact ⟨(hv.times₁ h.mask).bundle, (hv.times₁ h.mask).slice,
    ((hc.add (hz.times₁ h.mask)).congr (.of_forall (sub_add_cancel ..))).slice⟩

theorem Gate.allowed (h : Gate η d d') (hz : FilterCap ζ) {p : Hy Parts}
    (hp : Allowed d' δ B p) : Allowed d δ B (clip η ζ p) where
  launch := hz.cost hp.launch
  slot _ hi := h.slot (block_scale hi) (hp.slot hi)
  stop := hp.stop.mono fun hh i hi => by
    change η • p.1 i = _
    rw [hh i hi, smul_zero]

end

/-! ## Gluing waves

A layer is a wave good enough at **one input**. It has
the size and cancellation conditions, and pays for the residue with
a specified fog. There is also a dark layer where no wave is needed
and one pays directly for the bare (pure slot) errors; it doesn't
need an experiment or noise.
-/

variable {ag δ : ℝ} {B : Hy ℝ} {d d' : Hy Core}
variable {p : Hy Parts} {u v w x x' a a' : Hy Tensor}

structure Single (d : Hy Core) (x a : Hy Tensor) : Prop where
  lead : CStamp True N a N⁻¹
  law : CStamp False N (lhs d a) 1
  rest : CStamp False N (x-a) (N ^ (-1.6 : ℝ))

theorem Single.add (h : Single d x a) (h' : Single d x' a') :
    Single d (x+x') (a+a') where
  lead := h.lead.add h'.lead
  law := (h.law.add h'.law).congr (.of_forall (lhs_add ..).symm)
  rest := (h.rest.add h'.rest).congr (.of_forall (add_sub_add_comm ..).symm)

theorem Single.reg (h : Single d x a) : CReg x := by
  simpa only [sub_add_cancel] using h.rest.low.reg.add h.lead.low.reg

variable {η : Hy Mask}

theorem Single.transfer [Later] [BridgeAPI] [PacketAPI]
    (h : Single d' x a) (hg : Gate η d d') :
    Single d (η • x) (η • a) := by
  have ha : CStamp False N a N⁻¹ :=
    ⟨Freq.scale, h.lead.tame, h.lead.low.bundle, h.lead.sup⟩
  have he := (hg.stamp ha).trans (by fgrow []) (.one)
  exact ⟨h.lead.times₁ hg.mask,
    ((he.add (h.law.times₁ hg.mask)).congr (.of_forall (sub_add_cancel ..))),
    (h.rest.times₁ hg.mask).congr (.of_forall (smul_sub η x a))⟩

/-- The bill at a field x, metric v from slots, and fog w. -/
def bill (d : Core) (v w x : Tensor) : Tensor :=
  w + lhs d x + quadOp d (v+x) (v+x) + cubicOp d (v+x) (v+x) (v+x)

def Pay (δ : ℝ) (d : Hy Core) (B : Hy ℝ) (f : Hy Tensor) : Prop :=
  ∀ π : Penalty d B, π.Cost f (radius N δ * N ^ (-δ/2))

/-- A wave on one background where we pay for the specified fog. -/
structure Layer (δ : ℝ) (d : Hy Core) (B : Hy ℝ) (v w x : Hy Tensor) : Prop where
  reg : CReg w
  single : ∃ a : Hy Tensor, Single d x a
  fade : LineFade x
  pay : Pay δ d B (bill d v w x)

theorem Layer.day [PacketAPI] (h : Yield d ag δ B p x a a') (hx : LineFade x)
    (hw : CLow N (fog N ag d p)) :
    Layer δ d B (Parts.v N p) (fog N ag d p) x :=
  ⟨hw.reg, ⟨a,
      ⟨Freq.scale, Freq.scale.tame.inv, h.packet.bundle, h.amplitude.val⟩,
      h.eqn.stamp Freq.scale .one,
      h.rest.stamp Freq.scale (freq_tame _)⟩,
    hx, h.pass hw⟩

structure Exposure (ag δ : ℝ) (d : Hy Core) (B : Hy ℝ) (p : Hy Parts) : Prop where
  good : GoodAg ag
  delta : GoodDelta ag δ
  bg : Background d
  cut : SlotCut δ B
  input : Allowed d δ B p

namespace Exposure

open Stat.D.Err

variable [Later] [PacketAPI] [BridgeAPI] [SliceFeeAPI]
variable (h : Exposure ag δ d B p)
include h

theorem regular : CReg (Parts.v N p) :=
  let ⟨_, ho, hc⟩ := cut_order h.good h.delta h.cut
  (crest_v h.input ho (hc.loud (Err.delta h.good h.delta)).span).stamp.low.reg

/-- Direct payment at the dark layer.
Exactly the checks in Err.Ledger ("slots" estimate, and just
the bare cube from "highCubes"); no trajectory assumptions. -/
theorem night : Layer δ d B (Parts.v N p) 0 0 := by
  refine ⟨?_, ⟨0, ?_⟩, ?_, ?_⟩
  · exact (CStamp.zero (α := False) Freq.scale .one).low.reg
  · refine ⟨.zero Freq.scale Freq.scale.tame.inv, ?_, ?_⟩
    · exact (CStamp.zero Freq.scale .one).congr (.of_forall (lhs_zero ..).symm)
    · simpa only [sub_zero] using (CStamp.zero Freq.scale (freq_tame _))
  · intro _ _ _ _ _ _ _ _
    simp only [rpd_zero, Pi.zero_apply, MeasureTheory.integral_zero, norm_zero]
    fgrow []
  intro π
  obtain ⟨t, ho, hc⟩ := cut_order h.good h.delta h.cut
  have hδ := Err.delta h.good h.delta
  have quad : Paid d t (Q d (Parts.v N p) (Parts.v N p)) (target δ) := by
    have price (i j : Hy ℕ) (hi : Inside B i) (hj : Inside B j)
        (he : rate j ≤ rate i) : Paid d t (Q d (p.1 i) (p.1 j)) (target δ) := by
      have hcost := (strip_slot h.input hi.dyad).quad (crest_slot h.input hj.dyad) h.bg
      rw [max_eq_left he] at hcost
      exact hcost.pay (hi.le ho) (by fees [hδ, hc, hi.le ho])
    refine .mixed (Few.inside _) (v_sum h.input) fun i hi => ?_
    refine .quadSum (Few.inside _) (v_sum h.input) fun j hj => ?_
    rcases le_total (rate j) (rate i) with he|he
    · exact price i j hi hj he
    · exact (price j i hj hi he).swap
  have cube : Paid d t (cube d (Parts.v N p)) (target δ) := by
    have hs := (hc.loud hδ).span
    have hs₀ := ord_le (Npow.order 0.39) ho (by fees [hc])
    have hv := (crest_v h.input ho hs).mono (by fees [hδ] : -1 - δ ≤ -1)
    have hvw := (strip_between h.input (Npow.order 0.39) ho hs).congr (v_sub_sum h.input hs₀)
    have hw := (crest_o h.input).mono (by fees [hδ] : -1 - δ ≤ -1)
    have hd : Paid d t (cube d (cool N p)) (target δ) :=
      (hw.strip.cubic hw hw h.bg).pay (by fees [hc]) (by fees [hδ])
    have he := (cube_step hv (hw.wide hs (by fees [hc])) (hvw.mono (by fees [hδ]))
      h.bg hδ hc).add hd
    simpa only [sub_add_cancel] using he
  simp only [bill, lhs_zero, add_zero, zero_add]
  exact (quad.add cube).finish π ho

theorem pay_fuzz (hu : Pay δ d B u) (hr : CReg (v-u)) (hf : v ≋ u) :
    Pay δ d B v := by
  obtain ⟨t, ho, hc⟩ := cut_order h.good h.delta h.cut
  have hd : Paid d t (v-u) (target δ) :=
    .fuzz (by fees [hc]) hr (Fuzz.sub_zero_iff.mpr hf)
  exact fun π => π.congr (π.add (hd.finish π ho) (hu π)) (.of_forall (sub_add_cancel ..))

end Exposure

theorem Pay.congr (h : Pay δ d B u) (he : Ev (u = v)) : Pay δ d B v :=
  fun π => π.congr (h π) he

variable {v' w' : Hy Tensor}

theorem bill_reg [Later] (hd : Background d) (hv : CReg v) (hw : CReg w) (hx : CReg x) :
    CReg (bill d v w x) := by
  have hh := hv.add hx
  have hb := sharp_le.trans subpow_le_poly
  have hl := hd.lhs hb .rfl hx
  have hq := hd.quadOp hb .rfl hh hh
  have ht := hd.cubicOp hb .rfl hh hh hh
  simp only [one_pow, mul_one] at hl hq ht
  exact ((hw.add hl).add hq).add ht

theorem Gate.bill_fuzz [Later] (hg : Gate η d d') (hv : CReg v) (hx : CReg x)
    (hw : η • w ≋ η • w') :
    η • bill d v w x ≋ η • bill d' v w' x := by
  simp only [bill, smul_add]
  exact ((hw.add (hg.lin_fuzz hx)).add (hg.quad_fuzz (hv.add hx))).add
    (hg.cubic_fuzz (hv.add hx))

def lens (z : V 4) : Set (V 4) :=
  {y | y ≠ 0 ∧ |ell y - ell z| < 1}

omit [Freq] in
theorem lens_self {z : V 4} (hz : z ≠ 0) : z ∈ lens z := ⟨hz, by simp⟩

omit [Freq] in
theorem lens_open {z y : V 4} (hy : y ∈ lens z) : lens z ∈ 𝓝 y := by
  have hc : ContinuousAt ell y :=
    continuous_rad.continuousAt.log (rad_eq_zero.not.mpr hy.1)
  exact inter_mem (compl_singleton_mem_nhds hy.1)
    ((hc.sub_const _).abs (gt_mem_nhds hy.2))

/-- On this patch x coincides exactly with a layer. -/
def Patch (δ : ℝ) (d : Hy Core) (B : Hy ℝ) (v w x : Hy Tensor) (η : Hy Mask) : Prop :=
  ∃ (d' : Hy Core) (v' w' x' : Hy Tensor),
    Gate η d d' ∧ Layer δ d' B v' w' x' ∧
      Ev (∀ z, η z ≠ 0 → EqOn v v' (lens z) ∧ EqOn x x' (lens z)) ∧
      η • w ≋ η • w'

section
variable [Later] [PacketAPI] [SliceFeeAPI] [BridgeAPI]

omit [SliceFeeAPI] in
theorem Patch.single (h : Patch δ d B v w x η) :
    ∃ a : Hy Tensor, Single d (η • x) a := by
  obtain ⟨_, _, _, x', hg, hl, he, -⟩ := h
  obtain ⟨a, ha⟩ := hl.single
  have hs := ha.transfer hg
  refine ⟨_, hs.lead, hs.law, hs.rest.congr ?_⟩
  filter_upwards [he, hg.mask.low.zero] with _ he hz
  funext z
  simp only [Pi.sub_apply, Pi.smul_apply']
  by_cases h : η z = 0
  · rw [h, zero_smul, zero_smul, zero_smul]
  rw [(he z h).2 (lens_self (fun g => h (g ▸ hz)))]

theorem Patch.pay (h : Patch δ d B (Parts.v N p) w x η) (he : Exposure ag δ d B p)
    (hw : CReg w) (hx : CReg x) :
    Pay δ d B (η • bill d (Parts.v N p) w x) := by
  obtain ⟨d', v', w', x', hg, hl, hclose, hf⟩ := h
  have hp : Pay δ d B (η • bill d' v' w' x') := fun π => hl.pay (hg.pull π)
  have hv := he.regular
  refine he.pay_fuzz (hp.congr ?_)
    ((Gate.times hg.mask (bill_reg hg.l hv hw hx)).sub
      (Gate.times hg.mask (bill_reg hg.r hv hl.reg hx))) (hg.bill_fuzz hv hx hf)
  filter_upwards [hclose, hg.mask.low.zero] with _ h hz
  funext z
  simp only [Pi.smul_apply']
  by_cases hn : η z = 0
  · rw [hn, zero_smul, zero_smul]
  have hmem := lens_open (lens_self (show z ≠ 0 from fun g => hn (g ▸ hz)))
  have h1 := (h z hn).1.eventuallyEq_of_mem hmem
  have h2 := (h z hn).2.eventuallyEq_of_mem hmem
  simp only [bill, Pi.add_apply, lhs_field, quadOp_field, cubicOp_field,
    jPhys_congr h2, jPhys_congr (show Parts.v N p + x =ᶠ[𝓝 z] v' + x' from h1.add h2)]

end

omit [Freq] in
theorem line_mem {z r : V 4} (hz : z ≠ 0) (hr : ‖r‖ ≤ 1/8) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    z + (t * rad z) • r ∈ lens z := by
  have hp := rad_pos_iff.mpr hz
  have hr' : rad r ≤ 1/4 := (rad_le r).trans (by
    have he : Real.sqrt (↑(4 : ℕ) : ℝ) = 2 := by
      rw [show (↑(4 : ℕ) : ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [he]; linarith only [hr])
  set y := z + (t * rad z) • r
  have hd : |rad y - rad z| ≤ rad z * (1/4) := by
    refine (abs_rad_sub_rad_le y z).trans ?_
    rw [show y-z = _ from add_sub_cancel_left .., rad_smul, abs_of_pos (mul_pos ht.1 hp)]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right ht.2 hp.le).trans (one_mul _).le) hr'
      (rad_nonneg _) hp.le
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  have hq : 0 < rad y := by linarith only [hl, hp]
  have hl := Real.log_lt_log hp (show rad z < 2 * rad y by linarith only [hl, hp])
  have hu := Real.log_lt_log hq (show rad y < 2 * rad z by linarith only [hu, hp])
  rw [Real.log_mul (by norm_num) hq.ne'] at hl
  rw [Real.log_mul (by norm_num) hp.ne'] at hu
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  refine ⟨rad_pos_iff.mp hq, abs_lt.mpr ?_⟩
  unfold ell
  constructor <;> linarith only [h, hl, hu]

open MeasureTheory in
theorem Patch.fade (h : Patch δ d B v w x η) {b : ℝ} (hb : 0 < b) (hb' : b < gap)
    (i : Fin 4) {z r : Hy (V 4)} (hz : Ev (z ≠ 0)) (hr : ‖r‖ ≐ₛ N ^ (-1 + b))
    (he : Ev (η z ≠ 0)) :
    ‖∫ t in Ioc (0 : ℝ) 1, rpd i x (z + (t * rad z) • r)‖ ≺ₛ 1 := by
  obtain ⟨_, _, _, x', -, hl, hclose, -⟩ := h
  have hu : N ^ (-1+b) ≺ₛ N ^ (0:ℝ) := freq_lt (by unfold gap at hb'; linarith only [hb'])
  simp only [Real.rpow_zero] at hu
  have hv : Ev (‖r‖ ≤ 1/8) := by fgrow [hu, hr]
  have heq : Ev ((∫ t in Ioc (0 : ℝ) 1, rpd i x (z + (t * rad z) • r)) =
      ∫ t in Ioc (0 : ℝ) 1, rpd i x' (z + (t * rad z) • r)) := by
    filter_upwards [he, hz, hv, hclose] with _ he hz hv hclose
    exact setIntegral_congr_fun measurableSet_Ioc fun _ ht =>
      rpd_congr i ((hclose z he).2.eventuallyEq_of_mem (lens_open (line_mem hz hv ht)))
  fgrow [hl.fade b hb hb' i z r hz hr, heq.mono (fun h => congrArg norm h)]

/-- The gluing pattern: three layers, partition of unity
away from zero, exact agreement around lens centers on
active patches. No assumption that the layers came from
the same noise, or even the same engine. -/
structure Spread (ag δ : ℝ) (d : Hy Core) (B : Hy ℝ) (p : Hy Parts)
    (x : Hy Tensor) (η₁ η₂ η₃ : Hy Mask) : Prop where
  exposure : Exposure ag δ d B p
  first : Patch δ d B (Parts.v N p) (fog N ag d p) x η₁
  second : Patch δ d B (Parts.v N p) (fog N ag d p) x η₂
  third : Patch δ d B (Parts.v N p) (fog N ag d p) x η₃
  cover : Ev (∀ z, z ≠ 0 → η₁ z + η₂ z + η₃ z = 1)
  zero : Ev (x 0 = 0)

namespace Spread

variable {η₁ η₂ η₃ : Hy Mask} (h : Spread ag δ d B p x η₁ η₂ η₃)
include h

theorem fade : LineFade x := by
  intro b hb hb' i z r hz hr
  by_cases h₁ : Ev (η₁ z ≠ 0)
  · exact h.first.fade hb hb' i hz hr h₁
  by_cases h₂ : Ev (η₂ z ≠ 0)
  · exact h.second.fade hb hb' i hz hr h₂
  refine h.third.fade hb hb' i hz hr ?_
  filter_upwards [ev_not.mpr h₁, ev_not.mpr h₂, h.cover, hz] with _ h₁ h₂ hc hz
  simpa only [not_not.mp h₁, not_not.mp h₂, zero_add] using
    ((hc z hz).trans_ne one_ne_zero)

theorem reunite (hv : Ev (v 0 = 0)) :
    Ev (η₁ • v + η₂ • v + η₃ • v = v) := by
  filter_upwards [h.cover, hv] with _ hc hv
  funext z
  simp only [Pi.add_apply, Pi.smul_apply', ← add_smul]
  by_cases hz : z = 0
  · rw [hz, hv, smul_zero]
  rw [hc z hz, one_smul]

theorem deliver [Later] [PacketAPI] [BridgeAPI] [SliceFeeAPI] :
    ∃ a a' : Hy Tensor, Yield d ag δ B p x a a' := by
  obtain ⟨a₁, ha₁⟩ := h.first.single
  obtain ⟨a₂, ha₂⟩ := h.second.single
  obtain ⟨a₃, ha₃⟩ := h.third.single
  let a : Hy Tensor := a₁ + a₂ + a₃
  have hs : Single d x a :=
    let s := (ha₁.add ha₂).add ha₃
    ⟨s.lead, s.law, s.rest.congr ((h.reunite h.zero).mono fun e => by rw [e])⟩
  refine ⟨a, a, hs.lead.bundle.packet trivial Freq.high, hs.lead.nice, hs.law.nice, hs.rest.nice,
    ?_, fun hm π => ?_⟩
  · simp only [sub_self]
    exact (CStamp.zero (α := False) Freq.scale (freq_tame _)).nice
  have hr := hs.reg
  exact π.congr (π.add (π.add (h.first.pay h.exposure hm.reg hr π)
    (h.second.pay h.exposure hm.reg hr π)) (h.third.pay h.exposure hm.reg hr π))
    (h.reunite (bill_reg h.exposure.bg h.exposure.regular hm.reg hr).zero)

end Spread

/-! ## Sampling the layers

We work across two backgrounds: the actual one has a calendar
and is where we iterate the solution; the other has a quiet studio
wave. Over the actual background we know that the inputs in the
iteration lie in the batch specified by CloseAPI. We clip this
batch to get a batch over the studio background, and also
saturate it under echoes so the quiet readout applies.
See also D.Catalog for closely related arguments on using Quiet
and Music (in the periodic case).
-/

theorem slot_scroll (q : Hy ℝ) (hu : Slot d δ q u)
    {j : Hy ℤ} (hd : Ev (scroll j d = d)) : Slot d δ q (scroll j u) where
  bundle := hu.bundle.recenter j
  slice := hu.slice.recenter j
  eqn := (hu.eqn.recenter j).congr (hd.mono fun he => by
    change scroll j (lhs d u) = _
    rw [← lhs_scroll, he])

theorem allowed_scroll (hp : Allowed d δ B p)
    {j : Hy ℤ} (hd : Ev (scroll j d = d)) : Allowed d δ B (scroll j p) where
  launch := hp.launch.scroll j
  slot _ hi := slot_scroll _ (hp.slot hi) hd
  stop := hp.stop.mono fun he i hi => by
    change scroll j (p.1 i) = _
    rw [he i hi, map_zero]

/-- Conditions licensing a run. -/
structure Pass (ag δ : ℝ)
    (C : Hy Calendar) (d d' : Hy Core) (P : Hy ℕ)
    (a : Family (Core → Seed → NoiseSlot → Tensor)) (M : Family (Master NoiseSlot))
    (η : Hy Mask) (ζ : Hy Cap) : Prop where
  calendar : Calendar.Good C
  good : GoodAg ag
  delta : GoodDelta ag δ
  mem : Ev (d ∈ C.K)
  regime : Regime {d'} P
  quiet : Quiet {d'} P ag δ a M
  spectral : Spectral (a d' 0)
  loops : Ev (∀ i, Loops P (a d' 0 i))
  gate : Gate η d d'
  launch : FilterCap ζ

namespace Pass

def orbit (P : ℕ) (c : Parts → Parts) (t : ℤ × Parts) : Parts :=
  scroll (t.1 * P) (c t.2)

omit [Freq] in
theorem orbit_loops (P : Hy ℕ) (c : Hy (Parts → Parts)) : BatchLoops P (orbit P c) :=
  .of_forall (by
    rintro _ j ⟨k, rfl⟩ t
    exact ⟨(k+t.1, t.2), by rw [mul_comm _ k]; simp only [orbit, add_mul, scroll_add]⟩)

open Classical in
def retract (S : Set Parts) (p : Parts) : Parts := if p ∈ S then p else 0

private theorem odds_le (D : Hy ℝ) : odds ≤ gauss NoiseSlot D := by
  intro S hs q
  obtain ⟨s, h, hs⟩ := hs q
  refine ⟨s, h.mono (fun h => ?_), hs⟩
  exact le_trans h (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (by simp) (Nat.cast_nonneg _))))

variable {C : Hy Calendar} {P : Hy ℕ} {lead : Family (Core → Seed → NoiseSlot → Tensor)}
  {M : Family (Master NoiseSlot)} {ζ : Hy Cap}
  (h : Pass ag δ C d d' P lead M η ζ)
variable [Later] [YSpaceAPI] [PacketAPI] [BridgeAPI] [SliceFeeAPI]

include h

theorem canUse (hp : Ev (p ∈ batch N C.l δ d)) :
    CanUse d' δ (clip η ζ p) :=
  h.gate.symm.allowed h.launch
    (YSpaceAPI.batch_allowed h.calendar h.good h.delta h.mem hp)

/-- The high-probability readout on all inputs from the actual batch. -/
theorem read :
    ∀ᶠ g : Family Dice in odds, ∀ p : Hy Parts, Ev (p ∈ batch N C.l δ d) →
      Readout ag δ M d' (clip η ζ p) g := by
  classical
  let S : Hy (Set Parts) := batch N C.l δ d
  let f : Hy (Parts → Parts) := fun p => clip η ζ (retract S p)
  let D : Hy ℝ := Real.log N
  have hD : Real.log N ≲ max 1 D :=
    .of_le (Freq.huge.log.pos.mono le_of_lt) (.of_forall (le_max_right ..))
  filter_upwards [(gaussNet.all (.singleton D (d', orbit P f))
    (h.quiet.readout (ℤ × Parts) hD Freq.huge.log_subpow)).filter_mono (odds_le D)]
    with g hg p hp
  let R : Hy (Parts → Parts) := if p ∈ S then retract S else id
  have he : Ev (R = retract S) := hp.mono fun hp => ite_eq_left hp
  have hm : Ev (∀ p, R p ∈ S) := by
    filter_upwards [he, Freq.huge.one_lt] with _ he hn p
    rw [he, retract]
    split
    · assumption
    exact zero_in_batch hn.le
  let c : Hy (Parts → Parts) := fun p => clip η ζ (R p)
  have z : (clip η ζ p : Hy Parts) = (orbit P c (0, p) : Hy Parts) := by
    funext _
    simp only [orbit, c, zero_mul, scroll_zero, R]
    split
    · rw [retract, ite_eq_left (by assumption)]
    · rfl
  rw [z]
  have hd : Ev (d' ∈ ({d'} : Set Core)) := .of_forall (mem_singleton _)
  refine hg (d', orbit P c) ?_ hd ?_ (orbit_loops P c) (0, p)
  · filter_upwards [he] with _ he
    exact Finset.mem_singleton.mpr (by simp only [c, f, he])
  · intro t
    exact allowed_scroll (h.canUse (hm.mono fun hm => hm t.2))
      ((h.regime.loops hd).mono fun hl => hl.scroll_mul _)

variable [MusicAPI] [WickTheory]

/-- Supply of studio layers. The fog band estimate on that side
will come from macro gas estimates. -/
theorem issue (hB : SlotCut δ B) :
    ∀ᶠ g : Family Dice in odds, ∀ p : Hy Parts,
      Ev (p ∈ batch N C.l δ d) →
      Allowed d' δ B (clip η ζ p) → CLow N (fog N ag d' (clip η ζ p)) →
      Layer δ d' B (Parts.v N (clip η ζ p)) (fog N ag d' (clip η ζ p))
        ((M d' (clip η ζ p)).X N g) := by
  filter_upwards [h.read, gaussNet.fix (lead d' 0) (MusicAPI.realize (.refl 1))]
    with g hr hg p hp hallowed hfog
  have hy := (hr p hp).yield hB hallowed
  let a : Hy Tensor := Mass.combo (lead d' 0) g
  have he : Ev ((M d' 0).readA g = a) := by
    filter_upwards [h.quiet.origin] with _ ho
    rw [Pieces.readA, wick1_apply, (ho d' (mem_singleton _) _).A, map_zero]
    rfl
  have hm : Music a := by
    refine hg h.spectral ?_ ?_
    · refine ⟨P, h.regime.small.1.mono subpow_le_poly, ?_⟩
      filter_upwards [h.regime.huge.pos, h.loops] with _ hp hh
      refine ⟨by exact_mod_cast hp, ?_⟩
      rw [Loops, Mass.combo, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, (hh i).eq]
    · refine (hy.amplitude.sub (hy.jump.mono (by dgrow [freq_hints, h.delta.powers]))).congr ?_
      exact he.mono fun e => (sub_sub_cancel _ _).trans e
  refine Layer.day hy (MusicAPI.fade hm (half_pos h.delta.1) ?_) hfog
  refine CNice.congr ((hy.rest.mono (by
    dgrow [freq_hints, h.good.powers, h.delta.powers])).add hy.jump) ?_
  exact he.mono fun e => by rw [e, sub_add_sub_cancel]

end Pass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Camera
