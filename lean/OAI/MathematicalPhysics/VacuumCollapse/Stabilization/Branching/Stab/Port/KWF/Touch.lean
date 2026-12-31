module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Operations

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF.Direct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Node
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Liaison
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Contact
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF

/-!
# Tuning near contact

Hi2, Xn2, V.I4.2. Construct crossing coordinates at an exact contact,
then apply `Distr.ContactSigns` to obtain signed arbitrarily large
gains by adjusting just the first node (`Terrain.tune`).

Both rays use the spot normalization (`cap`).
Each `Arm` has injective differential in sky by the arena's lens
condition (we use it via the local inverse, `aim`). On the sending
side, also varying launch point and elapsed time gives an invertible
ray chart by the contact identity. A shear in the launch parameters
arranges that the receiving ray always has sending chart angle zero
(`Aligned`). Then
* the angle projection has a timelike direction in its kernel
  (`elliptic`);
* its restriction to a receiving sky variation still has rank two
  (`cross`);
* launching with nonzero angle gives no meeting (`free`).

Finally we identify the angular test with the mixed test at a nearby
node (`gain_eq`). In `localize` the kernel identity for this test,
modulo smooth term, is passed through the ray chart by change of
variables; this is the last ingredient needed to use the sign theorem
(`Aligned.contact`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Filter _root_.Set MeasureTheory
open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Geometry Branching.EAlg SmoothBranching.EAlg SmoothBranching.Distr Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Distr.FastFD

sb_fix_matrix
attribute [local instance] calculus_thm parameters_thm

local notation "G" => Ten ℝ

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

attribute [local instance] Node.makeTheory

/-! ## Smooth coordinates -/

section
variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Smooth pointed germ. -/
structure Arr (x : E) (y : F) (f : E → F) : Prop where
  sm : Sm f x
  eq : f x = y

variable {x : E} {y : F} {z : H} {f : E → F}

namespace Arr

lemma of (h : Sm f x) : Arr x (f x) f := ⟨h, rfl⟩

lemma tends (h : Arr x y f) : Tendsto f (𝓝 x) (𝓝 y) :=
  h.eq ▸ h.sm.cd.continuousAt

lemma diff (h : Arr x y f) : DifferentiableAt ℝ f x := h.sm.diff

lemma trans {g : F → H} (h : Arr x y f) (k : Arr y z g) :
    Arr x z (fun a => g (f a)) := by
  obtain rfl := h.eq
  exact ⟨k.sm.comp h.sm, k.eq⟩

lemma chain {g : F → H} (h : Arr x y f) (k : Arr y z g) (v : E) :
    fderiv ℝ (fun a => g (f a)) x v = fderiv ℝ g y (fderiv ℝ f x v) := by
  obtain rfl := h.eq
  rw [fderiv_fun_comp x k.diff h.diff]
  rfl

lemma prod {g : E → H} (h : Arr x y f) (k : Arr x z g) :
    Arr x (y,z) (fun a => (f a, g a)) :=
  ⟨h.sm.prodMk k.sm, Prod.ext h.eq k.eq⟩

lemma const (y : F) : Arr x y (fun _ => y) := of (.const _)

lemma id (x : E) : Arr x x (fun a => a) := of (Eventually.of_forall fun _ => contDiffAt_id)

lemma fst (w : E × F) : Arr w w.1 Prod.fst :=
  of (Eventually.of_forall fun _ => contDiffAt_fst)

lemma snd (w : E × F) : Arr w w.2 Prod.snd :=
  of (Eventually.of_forall fun _ => contDiffAt_snd)

lemma left {w : F × H} {f : E → F × H} (h : Arr x w f) :
    Arr x w.1 (fun a => (f a).1) := h.trans (fst w)

lemma right {w : F × H} {f : E → F × H} (h : Arr x w f) :
    Arr x w.2 (fun a => (f a).2) := h.trans (snd w)

end Arr

structure GermIso (x : E) (y : F) (f : E → F) (g : F → E) : Prop where
  fwd : Arr x y f
  bwd : Arr y x g
  left : ∀ᶠ a in 𝓝 x, g (f a) = a
  right : ∀ᶠ b in 𝓝 y, f (g b) = b

namespace GermIso

variable {g : F → E} (h : GermIso x y f g)
include h

lemma symm : GermIso y x g f := ⟨h.bwd, h.fwd, h.right, h.left⟩

lemma trans {u : F → H} {v} (k : GermIso y z u v) :
    GermIso x z (fun a => u (f a)) (fun c => g (v c)) where
  fwd := h.fwd.trans k.fwd
  bwd := k.bwd.trans h.bwd
  left := (h.left.and (h.fwd.tends.eventually k.left)).mono fun _ he =>
    (congrArg g he.2).trans he.1
  right := (k.right.and (k.bwd.tends.eventually h.right)).mono fun _ he =>
    (congrArg u he.2).trans he.1

lemma d_left (v : E) : fderiv ℝ g y (fderiv ℝ f x v) = v := by
  rw [← h.fwd.chain h.bwd, (show (fun a => g (f a)) =ᶠ[𝓝 x] id from h.left).fderiv_eq,
    fderiv_id]
  rfl

lemma eventually : ∀ᶠ a in 𝓝 x, GermIso a (f a) f g := by
  filter_upwards [h.fwd.sm.eventually, h.fwd.tends.eventually h.bwd.sm.eventually,
    h.left.eventually_nhds, h.fwd.tends.eventually h.right.eventually_nhds]
    with a sm sm' l r
  exact ⟨.of sm, ⟨sm', l.self_of_nhds⟩, l, r⟩

end GermIso

lemma GermIso.cle (L : E ≃L[ℝ] F) (x : E) : GermIso x (L x) L L.symm :=
  ⟨.of (Eventually.of_forall fun _ => L.contDiff.contDiffAt),
   ⟨Eventually.of_forall fun _ => L.symm.contDiff.contDiffAt, L.symm_apply_apply x⟩,
   Eventually.of_forall L.symm_apply_apply, Eventually.of_forall L.apply_symm_apply⟩

lemma GermIso.det [FiniteDimensional ℝ E] {y : E} {f g : E → E} (h : GermIso x y f g) :
    (fderiv ℝ f x).det ≠ 0 :=
  (Delta.invert fun v hv => (h.d_left v).symm.trans (by rw [hv, map_zero])).1

lemma Arr.iso [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : Arr x y f) (dim : Module.finrank ℝ E = Module.finrank ℝ F)
    (inj : ∀ v, fderiv ℝ f x v = 0 → v = 0) : ∃ g, GermIso x y f g := by
  obtain rfl := h.eq
  let L := (fderiv ℝ f x).toLinearMap.linearEquivOfInjective
    ((injective_iff_map_eq_zero _).mpr inj) dim
  obtain ⟨g, sm, l, r⟩ := Delta.sm_inverse h.sm
    ⟨L.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  exact ⟨g, h, ⟨sm, l.self_of_nhds⟩, l, r⟩

end

/-! ## Ray coordinates -/

variable {a c : Node} {r s t : ℝ}

lemma spotSm (ha : a.Good b.g) :
    Sm (fun q : Node × Desk => q.1.spot b.g q.2) (a, 0) := by
  have h : ∀ᶠ q : Node × Desk in 𝓝 (a, 0), rad q.2.2 < 1 :=
    (continuous_rad.comp continuous_snd.snd).continuousAt.eventually
      (gt_mem_nhds (show rad (0 : V 2) < 1 by simp))
  exact (((continuousAt_fst.prodMk continuousAt_snd.fst).eventually ha.axis_joint).and h).mono
    fun _ hp => hp.1.cd_spot hp.2

abbrev cap (b : Scope e n) (a : Node) (u : V 2) : Sky :=
  a.spot b.g (0, u)

lemma spotArr (ha : a.Good b.g) : Arr 0 (cap b a 0) (a.spot b.g) :=
  ((Arr.const a).prod (Arr.id 0)).trans (.of (spotSm ha))

lemma capArr (ha : a.Good b.g) : Arr 0 (cap b a 0) (cap b a) :=
  ((Arr.const 0).prod (Arr.id 0)).trans (spotArr ha)

lemma cap_fst (b : Scope e n) (a : Node) (u) : (cap b a u).1 = a.event :=
  a.center_zero b.g

lemma cap_t_eq (b : Scope e n) (a : Node) (u) : (cap b a u).t = (cap b a 0).t :=
  congrFun ((cap_fst ..).trans (cap_fst ..).symm) 0

/-- Observation at absolute time. -/
abbrev obs (b : Scope e n) (a : Node) (u : V 2) (t : ℝ) :=
  ((cap b a u).atTime b.g t).1

lemma sky_contact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E} {g : Met} {z : E → Sky} {t : E → ℝ}
    (hz : DifferentiableAt ℝ z q) (ht : DifferentiableAt ℝ t q)
    (l : (z q).LivesTo g (t q)) (v : E) :
    let w := fun p => (z p).atTime g (t p)
    (w q).cov g ⬝ᵥ fderiv ℝ (fun p => (w p).1) q v =
      (z q).cov g ⬝ᵥ fderiv ℝ (fun p => (z p).1) q v := by
  have a := hz.fst
  have dt : DifferentiableAt ℝ (fun p => (z p).1 0) q := differentiableAt_pi.mp a 0
  have de := a.sp.prodMk hz.snd
  refine (Lives.contact_comp l dt de ht v).trans ?_
  have h : HasFDerivAt (fun p => sp (z p).1)
      ((spCLM 3).comp (fderiv ℝ (fun p => (z p).1) q)) q :=
    (spCLM 3).hasFDerivAt.comp q a.hasFDerivAt
  rw [cov, tx_sp, fderiv_apply a 0,
    (h.prodMk hz.snd.hasFDerivAt).fderiv]
  exact congrArg (_ ⬝ᵥ ·) (tx_sp _)

private def readSky (b : Scope e n) (a : Node) (p : V 3) : V 2 :=
  skyDrop (dir (-((a.mat b.g 0)ᵀ *ᵥ p)))

open _root_.Matrix in
private lemma read_dir (ha : a.Good b.g) {u} (hu : rad u ≤ 1)
    (hn : (cap b a u).2 ≠ 0) :
    readSky b a (dir (cap b a u).2) = u ∧
      DifferentiableAt ℝ (readSky b a) (dir (cap b a u).2) := by
  have h : -((a.mat b.g 0)ᵀ *ᵥ (cap b a u).2) = skyDir u := by
    change -(_ *ᵥ -(_ *ᵥ _)) = _
    rw [mulVec_neg, neg_neg, mulVec_mulVec, ← transpose_mul,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha.origin.mat_det), transpose_one, one_mulVec]
  have hd := rad_skyDir hu
  have r := inv_pos.mpr (rad_pos_iff.mpr hn)
  constructor
  · unfold readSky
    nth_rw 2 [dir]
    rw [mulVec_smul, ← smul_neg, h,
      dir_smul r, dir_eq hd, skyDrop_skyDir]
  · have ne : -((a.mat b.g 0)ᵀ *ᵥ dir (cap b a u).2) ≠ 0 := by
      rw [dir, mulVec_smul, ← smul_neg, h]
      exact smul_ne_zero r.ne' (rad_pos_iff.mp (hd.symm ▸ zero_lt_one))
    have S : ContDiffAt ℝ ∞ (readSky b a) _ := cd_skyDrop.contDiffAt.comp _
      ((contDiffAt_dir ne).comp (f := fun p => -((a.mat b.g 0)ᵀ *ᵥ p)) _
        (contDiffAt_const.matrix_mulVec contDiffAt_id).neg)
    exact S.differentiableAt (by simp)

/-- Either side of a crossing. -/
structure Arm (b : Scope e n) (a : Node) (r : ℝ) : Prop where
  good : a.Good b.g
  mem : cap b a 0 ∈ b.O
  through : (cap b a 0).ThroughTo b.g b.warm r
  ne : r ≠ (cap b a 0).t
  rail : b.sheet.Rail b.shell.fi Sector.R (sp (cap b a 0).1)

lemma obsSm (ha : a.Good b.g) (l : (cap b a 0).ThroughTo b.g b.warm r) :
    Sm (Function.uncurry (obs b a)) (0,r) :=
  ((((Arr.fst (0,r)).trans (capArr ha)).prod (Arr.snd _)).trans
    (.of (Terrain.flight l))).left.sm

namespace Arm

variable (h : Arm b a r)

local notation "F" => fun u => obs b a u r
local notation "z" => cap b a 0

include h

lemma arr : Arr 0 (obs b a 0 r) (F) :=
  ((Arr.id 0).prod (Arr.const r)).trans (.of (obsSm h.good h.through))

lemma cov (v : V 2) :
    ((z).atTime b.g r).cov b.g ⬝ᵥ fderiv ℝ (F) 0 v = 0 :=
  (sky_contact (capArr h.good).diff (differentiableAt_const r)
    h.through.livesTo v).trans (by rw [show (fun u => (cap b a u).1) = _ from
      funext (cap_fst b a), fderiv_fun_const]; simp)

lemma time (v : V 2) : fderiv ℝ (F) 0 v 0 = 0 :=
  (congrArg (· v) (fderiv_apply h.arr.diff 0).symm).trans
    (by change fderiv ℝ (fun _ => r) 0 v = _; simp)

variable [Tracks] [Cal.SiteCore] (p : Terrain b)
include p

local notation "g" => b.shell.fi
local notation "R" => Sector.R

lemma incidence {d : ℝ} (hd : 0 ≤ d * (r - (z).t)) :
    ∀ᶠ u in 𝓝 0, Incidence g R d (z).1 (dir (cap b a u).2) (obs b a u r) := by
  filter_upwards [((capArr h.good).tends.prodMk_nhds tendsto_const_nhds).eventually
    (h.through.eventually p.geom.warm_open)] with u through
  have eq : (cap b a u).1 = (z).1 := (cap_fst ..).trans (cap_fst ..).symm
  rw [← eq]
  have patch : b.Patch (cap b a u).1 := by rw [eq]; exact h.mem.1
  exact (p.fake patch through.livesTo.start.2).mpr
    ⟨by rw [cap_t_eq]; exact hd, through.mono warm_chamber, rfl⟩

omit p [Tracks] [Cal.SiteCore] in
lemma moves {d p'} {x : V 4} (i : Incidence g R d (z).1 p' x) (ne : x 0 ≠ (z).t) :
    sp x ≠ sp (z).1 := by
  have v : b.sheet.Vertex g R (z).1 := tx_sp (z).1 ▸ h.rail ((z).1 0)
  rw [← i.pos]
  exact v.no_self _ i.unit _ ne i.through

lemma inj (v : V 2) (hv : fderiv ℝ (F) 0 v = 0) : v = 0 := by
  let := p.arena_api
  obtain ⟨d, hd, he⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ 0 ≤ d * (r - (z).t) :=
    (le_total (z).t r).elim (fun le => ⟨1, .inl rfl, by simpa using le⟩)
      fun le => ⟨-1, .inr rfl, by simpa using le⟩
  have i := h.incidence p he
  let y := fun u => (sp (z).1, obs b a u r)
  let aim' := fun q : V 3 × V 4 => aim g R d q.1 q.2
  let U : Set (V 3 × V 4) := univ ×ˢ b.sheet.recvRegion R d
  have im : ∀ᶠ u in 𝓝 0, y u ∈ U :=
    i.mono fun _ hu => ⟨trivial, p.arena.recv hd h.rail hu⟩
  have ae : ∀ᶠ u in 𝓝 0, aim' (y u) = dir (cap b a u).2 :=
    i.mono fun _ hu => p.arena.aim_eq hd h.rail hu fun eq => h.ne (congrFun eq 0)
  have da : DifferentiableWithinAt ℝ aim' U (y 0) :=
    (p.arena.emit_cd 2 (by exact p.arena.setting.cd) hd h.rail im.self_of_nhds.2
      (h.moves i.self_of_nhds h.ne)).snd.differentiableWithinAt (by norm_num)
  have rd : ∀ᶠ u in 𝓝 0, readSky b a (aim' (y u)) = u ∧
      DifferentiableAt ℝ (readSky b a) (aim' (y u)) := by
    have ne := p.zone.isOpen.mem_nhds h.mem
    filter_upwards [ae, (capArr h.good).tends.eventually ne,
      continuous_rad.continuousAt.eventually
        (ge_mem_nhds (show rad (0 : V 2) < 1 by simp))] with u eq hu le
    rw [eq]
    exact read_dir h.good le (p.ne hu)
  have dy := (hasFDerivAt_const (sp (z).1) 0).prodMk h.arr.diff.hasFDerivAt
  have chain := da.hasFDerivWithinAt.comp_hasFDerivAt 0 (f := y) dy im
  have dr := rd.self_of_nhds.2.hasFDerivAt
  have de := (dr.comp 0 (f := aim' ∘ y) chain).fderiv
  rw [(show readSky b a ∘ (aim' ∘ y) =ᶠ[𝓝 0] id from rd.mono fun _ => And.left).fderiv_eq,
    fderiv_id] at de
  simpa [hv, Prod.mk_zero_zero] using congrArg (· v) de

end Arm

variable [Tracks] [Cal.SiteCore]

structure Crossing (b : Scope e n) (a c : Node) (r s : ℝ) : Prop where
  terrain : Terrain b
  fst : Arm b a r
  snd : Arm b c r
  order : Ordered b.shell b.O (cap b a 0) (cap b c 0)
  trip : Trip b (cap b a 0) s
  meet : Meet b (cap b a 0) (cap b c 0) r

abbrev Q := Desk × ℝ

def outgoing (b : Scope e n) (a : Node) (q : Q) : V 4 :=
  b.path (a.spot b.g q.1) q.2

local notation "z" => cap b a 0
local notation "z'" => cap b c 0
local notation "z₁" => Sky.atTime b.g z r
local notation "z₂" => Sky.atTime b.g z' r
local notation "X" => obs b c
local notation "x₀" => X 0 r
local notation "τ" => (r - Sky.t z)
local notation "q₀" => ((0 : Desk), τ)
local notation "V₁" => Prod.fst (Sky.rayGen b.g z₁)
local notation "V₂" => Prod.fst (Sky.rayGen b.g z₂)
local notation "ξ₁" => Sky.cov b.g z₁
local notation "ξ₂" => Sky.cov b.g z₂

namespace Crossing

variable (m : Crossing b a c r s)
include m

lemma warm : x₀ ∈ b.warm := m.snd.through.finish

lemma time : r < (z').t := m.meet.right.lt_of_ne m.snd.ne

lemma elapsed : (τ) ∈ Ioo 0 s :=
  let h := m.terrain.meet_mem m.order m.meet m.trip
  ⟨sub_pos.mpr h.1, (sub_lt_iff_lt_add').mpr h.2⟩

lemma elapsed' : τ ∈ Icc 0 s := Ioo_subset_Icc_self m.elapsed

lemma sliced : Sliced (b.g x₀) := m.terrain.sliced m.warm

lemma ne₁ : (z₁).2 ≠ 0 := m.fst.through.livesTo.finish.2

lemma ne₂ : (z₂).2 ≠ 0 := m.snd.through.livesTo.finish.2

lemma null₁ : bil (b.g x₀) V₁ V₁ = 0 := by
  rw [Sky.fst_rayGen, m.meet.eq]
  exact tang_null m.sliced m.ne₁

lemma null₂ : bil (b.g x₀) V₂ V₂ = 0 := by
  rw [Sky.fst_rayGen]; exact tang_null m.sliced m.ne₂

lemma cov₂ : ξ₂ ⬝ᵥ V₂ = 0 := Sky.cov_dot_gen (show Sliced (b.g (z₂).1) from m.sliced) m.ne₂

omit m [Tracks] [Cal.SiteCore] in
lemma time₁ : V₁ 0 = 1 := by rw [Sky.fst_rayGen, tang_time]

omit m [Tracks] [Cal.SiteCore] in
lemma time₂ : V₂ 0 = 1 := by rw [Sky.fst_rayGen, tang_time]

lemma strict : bil (b.g x₀) V₁ V₂ < 0 :=
  null_strict m.sliced m.null₁ m.null₂ (time₁.trans time₂.symm)
    (m.terrain.meet_tangents m.order m.meet).symm

lemma timelike : bil (b.g x₀) (V₁+V₂) (V₁+V₂) < 0 := by
  rw [bil_add_left, bil_add_right, bil_add_right, m.null₁, m.null₂, zero_add, add_zero,
    bil_comm m.sliced.isSymm V₂]
  exact add_neg m.strict m.strict

lemma transverse : ξ₁ ⬝ᵥ V₂ ≠ 0 := by
  have h := m.strict
  rw [Sky.fst_rayGen _ z₁, m.meet.eq] at h
  rw [Sky.cov, m.meet.eq, wav_dot m.sliced m.ne₁]
  exact mul_ne_zero (aff_neg m.sliced m.ne₁).ne h.ne

lemma transverse' : ξ₂ ⬝ᵥ V₁ ≠ 0 := by
  have h := m.strict
  rw [Sky.fst_rayGen _ z₂, bil_comm m.sliced.isSymm] at h
  rw [Sky.cov, wav_dot m.sliced m.ne₂]
  exact mul_ne_zero (aff_neg m.sliced m.ne₂).ne h.ne

lemma coupling : b.emitCoef z r ⬝ᵥ b.receiveCoef z' r ≠ 0 := by
  have x := m.fst.through.finish
  have y := m.terrain.sliced m.snd.through.finish
  refine coef_ne m.meet.eq (m.terrain.decode x) (m.terrain.good x)
    (Sky.cov_wav (m.terrain.sliced x) m.ne₁) (Sky.cov_wav y m.ne₂) ?_
  rw [Sky.nullVec_eq y m.ne₂, dotProduct_smul]
  exact smul_ne_zero (Sky.nullVec_pos y m.ne₂).ne' m.transverse

lemma recv : Arr r x₀ (X 0) :=
  ((Arr.const 0).prod (Arr.id r)).trans (.of (obsSm m.snd.good m.snd.through))

lemma drecv : fderiv ℝ (X 0) r 1 = V₂ :=
  let h := (ContinuousLinearMap.fst ℝ (V 4) (V 3)).hasFDerivAt.comp_hasDerivAt r
    m.snd.through.livesTo.deriv
  h.deriv

lemma launch : Arr q₀ z (fun q => a.spot b.g q.1) :=
  (Arr.fst q₀).trans (spotArr m.fst.good)

lemma send : Arr q₀ x₀ (outgoing b a) := by
  refine (m.launch.prod (Arr.snd _)).trans (g := Function.uncurry b.path)
    ⟨m.terrain.pathSm m.trip τ m.elapsed', ?_⟩
  change ((z).atTime b.g ((z).t+τ)).1 = x₀
  rw [add_sub_cancel]
  exact m.meet.eq

open _root_.Matrix in
lemma frame (v : Q) :
    (z).cov b.g ⬝ᵥ fderiv ℝ (fun q => (a.spot b.g q.1).1) q₀ v = v.1.1 := by
  have h := m.fst.good.origin
  have d := h.center_velocity.hasFDerivAt.comp q₀ (f := fun q : Q => q.1.1)
    (hasFDerivAt_fst.fst)
  change _ ⬝ᵥ fderiv ℝ (a.center b.g ∘ (fun q => q.1.1)) q₀ v = _
  rw [d.fderiv]
  change _ ⬝ᵥ v.1.1 • _ = _
  have e := h.frame_tx v.1.1 0
  rw [mulVec_zero, show (tx 0 (0 : V 3)) = 0 from map_zero (txCLE 3), add_zero] at e
  have w : (a.frame b.g 0)ᵀ *ᵥ (z).cov b.g = tx 1 (-skyDir 0) :=
    h.frame_wav (rad_skyDir (by simp))
  rw [← e, dotProduct_mulVec, ← mulVec_transpose, w, dot_tx, tx_zero,
    dotProduct_zero, add_zero, one_mul]

lemma dsend_cov (v : Q) : ξ₁ ⬝ᵥ fderiv ℝ (outgoing b a) q₀ v = v.1.1 := by
  let w : Q → Sky := fun q : Q => a.spot b.g q.1
  let f := fun q => (w q).t + q.2
  have eq : f q₀ = r := add_sub_cancel ..
  have l : (w q₀).LivesTo b.g (f q₀) := by rw [eq]; exact m.fst.through.livesTo
  have dt : DifferentiableAt ℝ f q₀ :=
    (differentiableAt_pi.mp m.launch.diff.fst 0).add differentiableAt_snd
  have h := (sky_contact m.launch.diff dt l v).trans (m.frame v)
  dsimp only at h
  rw [eq] at h
  exact h

lemma dsend_ray : fderiv ℝ (outgoing b a) q₀ (0,1) = V₁ := by
  have h := (m.send.diff.hasFDerivAt.comp_hasDerivAt τ
    (f := fun t => (0,t)) ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv.symm
  refine h.trans ((m.trip.deriv m.elapsed').trans ?_)
  change (((z).atTime b.g ((z).t+τ)).rayGen b.g).1 = _
  rw [add_sub_cancel]

lemma dsend_sky (v : V 2) : fderiv ℝ (outgoing b a) q₀ ((0,v),0) =
    fderiv ℝ (fun u => obs b a u r) 0 v := by
  have eq : (fun u => obs b a u r) = outgoing b a ∘ fun u => ((0,u),τ) := by
    funext u
    change _ = ((cap b a u).atTime b.g ((cap b a u).t+τ)).1
    rw [cap_t_eq, add_sub_cancel]
  rw [eq, (m.send.diff.hasFDerivAt.comp 0 (f := fun u => ((0,u),τ))
    (((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)).prodMk
      (hasFDerivAt_const _ _))).fderiv]
  rfl

lemma iso : ∃ E, GermIso q₀ x₀ (outgoing b a) E := by
  refine m.send.iso pack.toLinearEquiv.finrank_eq ?_
  rintro ⟨⟨t,v⟩,u⟩ h
  have g := m.dsend_cov ((t,v),u)
  rw [h, dotProduct_zero] at g
  obtain rfl : 0 = t := g
  have e : (((0,v),u) : Q) = ((0,v),0) + u • (0,1) := by simp
  rw [e, map_add, map_smul, m.dsend_sky, m.dsend_ray] at h
  have j := congrFun h 0
  rw [Pi.add_apply, m.fst.time, zero_add, Pi.smul_apply, time₁, smul_eq_mul, mul_one] at j
  obtain rfl : u = 0 := j
  rw [zero_smul, add_zero] at h
  rw [m.fst.inj m.terrain _ h]
  rfl

end Crossing

/-! ## Align the incoming ray -/

section
omit [Tracks] [Cal.SiteCore]

def shear (h : ℝ → V 2) (u : Desk) : Desk := (u.1, u.2 + h u.1)

lemma shear_arr {h : ℝ → V 2} (hh : Arr 0 0 h) : Arr 0 0 (shear h) :=
  ⟨(Arr.fst 0).sm.prodMk ((Arr.snd 0).sm.add ((Arr.fst 0).trans hh).sm),
    Prod.ext rfl ((zero_add _).trans hh.eq)⟩

lemma shear_undo (h : ℝ → V 2) (u : Desk) : shear (-h) (shear h u) = u :=
  Prod.ext rfl (add_neg_cancel_right ..)

lemma shear_redo (h : ℝ → V 2) (u : Desk) : shear h (shear (-h) u) = u :=
  Prod.ext rfl (neg_add_cancel_right ..)

lemma neg_arr {h : ℝ → V 2} (hh : Arr 0 0 h) : Arr 0 0 (-h) :=
  ⟨hh.sm.neg, by rw [Pi.neg_apply, hh.eq, neg_zero]⟩

lemma shear_iso {h : ℝ → V 2} (hh : Arr 0 0 h) (v : ℝ) :
    GermIso (0,v) (0,v) (fun q => (shear h q.1, q.2)) (fun q => (shear (-h) q.1, q.2)) :=
  ⟨((Arr.fst _).trans (shear_arr hh)).prod (Arr.snd _),
   ((Arr.fst _).trans (shear_arr (neg_arr hh))).prod (Arr.snd _),
   Eventually.of_forall fun _ => Prod.ext (shear_undo ..) rfl,
   Eventually.of_forall fun _ => Prod.ext (shear_redo ..) rfl⟩

def source (b : Scope e n) (a : Node) (h : ℝ → V 2) (u : Desk) : Sky :=
  a.spot b.g (shear h u)

def grid (b : Scope e n) (a : Node) (h : ℝ → V 2) (q : Q) : V 4 :=
  b.path (source b a h q.1) q.2

end

section
variable (b a c r s)

structure Aligned (h : ℝ → V 2) (E : V 4 → Q) : Prop extends Crossing b a c r s where
  shearOk : Arr 0 0 h
  iso : GermIso q₀ x₀ (grid b a h) E
  straight : ∀ᶠ t in 𝓝 r, (E (X 0 t)).1.2 = 0 ∧ ((E (X 0 t)).1 = 0 → t = r)

end

/-- The launch-time coordinate of the sending chart has nonzero
derivative along the receiving ray, by `dsend_cov`. Hence we may
align that ray to angle zero by a shear. -/
lemma Crossing.align (m : Crossing b a c r s) : ∃ h E, Aligned b a c r s h E := by
  obtain ⟨F, i⟩ := m.iso
  have d := m.recv.trans i.bwd
  let u := fun t => (F (X 0 t)).1
  have dt : fderiv ℝ (fun t => (u t).1) r 1 ≠ 0 := by
    have w := m.dsend_cov (fderiv ℝ F x₀ V₂)
    rw [i.symm.d_left] at w
    have e := m.recv.chain i.bwd 1
    rw [m.drecv] at e
    rw [← e] at w
    dsimp only [u]
    rw [fderiv.fst d.left.diff, fderiv.fst d.diff]
    exact fun e => m.transverse (w.trans e)
  obtain ⟨v, j⟩ : ∃ v, GermIso r 0 (fun t => (u t).1) v := by
    refine d.left.left.iso rfl fun w hw => ?_
    exact (smul_eq_zero.mp (show w • fderiv ℝ (fun t => (u t).1) r 1 = 0 by
      rw [← map_smul, smul_eq_mul, mul_one]; exact hw)).resolve_right dt
  let h := fun t => (u (v t)).2
  have hh : Arr 0 0 h := j.bwd.trans d.left.right
  refine ⟨h, _, m, hh, (shear_iso hh τ).trans i, ?_⟩
  exact j.left.mono fun t ht => ⟨by
    change (u t).2 + -(u (v (u t).1)).2 = _
    rw [ht, add_neg_cancel], fun e => by
    have e' : (u t).1 = 0 := congrArg Prod.fst e
    rw [e', j.bwd.eq] at ht
    exact ht.symm⟩

variable {h : ℝ → V 2} {E : V 4 → Q}

local notation "Y" => grid b a h
local notation "src" => source b a h
local notation "DE" => fderiv ℝ E x₀

namespace Aligned

variable (w : Aligned b a c r s h E)
include w

lemma start : Arr 0 z src := (shear_arr w.shearOk).trans (spotArr w.fst.good)

lemma d₁ : DE V₁ = (0,1) := by
  have d := (w.iso.fwd.diff.hasFDerivAt.comp_hasDerivAt τ
    (f := fun t => (0,t)) ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv
  have e : (Y ∘ fun t => (0,t)) = b.path z :=
    show b.path (src 0) = _ from congrArg b.path w.start.eq
  rw [e, w.trip.deriv w.elapsed'] at d
  change (((z).atTime b.g ((z).t+τ)).rayGen b.g).1 = _ at d
  rw [add_sub_cancel] at d
  rw [d, w.iso.d_left]

lemma d₂ : (DE V₂).1.2 = 0 := by
  have f := w.recv.trans w.iso.bwd
  have eq : (fun t => (E (X 0 t)).1.2) =ᶠ[𝓝 r] fun _ => 0 :=
    w.straight.mono fun _ => And.left
  have d := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv.snd f.left.diff, fderiv.fst f.diff, fderiv_fun_const] at d
  rw [← w.drecv, ← w.recv.chain w.iso.bwd]
  exact congrArg (· 1) d

lemma ker {v} (dt : (DE v).1.1 = 0) (dp : (DE v).1.2 = 0)
    (cov : ξ₂ ⬝ᵥ v = 0) : v = 0 := by
  have h : DE v = (DE v).2 • DE V₁ := by
    rw [w.d₁]
    exact Prod.ext ((Prod.ext dt dp).trans (smul_zero _).symm)
      (mul_one _).symm
  have e := congrArg (fderiv ℝ Y q₀) h
  rw [map_smul, w.iso.symm.d_left, w.iso.symm.d_left] at e
  rw [e, dotProduct_smul] at cov
  rw [e, (smul_eq_zero.mp cov).resolve_right w.transverse', zero_smul]

lemma dt₂ : (DE V₂).1.1 ≠ 0 := fun ne => w.transverse (by
  rw [w.ker ne w.d₂ w.cov₂, dotProduct_zero])

lemma ker' {v} (time : v 0 = 0) (dp : (DE v).1.2 = 0)
    (cov : ξ₂ ⬝ᵥ v = 0) : v = 0 := by
  let t := (DE v).1.1 / (DE V₂).1.1
  have e : v = t • V₂ := by
    apply sub_eq_zero.mp
    apply w.ker
    · rw [map_sub, map_smul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ w.dt₂).symm
    · rw [map_sub, map_smul]
      exact sub_eq_zero.mpr (show _ = t • (DE V₂).1.2 by rw [dp, w.d₂, smul_zero])
    · rw [dotProduct_sub, dotProduct_smul, cov, w.cov₂, smul_zero, sub_self]
  rw [e, Pi.smul_apply, Crossing.time₂, smul_eq_mul, mul_one] at time
  rw [e, time, zero_smul]

lemma cross : Function.Surjective (fderiv ℝ (fun u => (E (X u r)).1.2) 0) := by
  change Function.Surjective (fderiv ℝ _ _).toLinearMap
  refine LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).mpr fun u hu => ?_)
  have f := w.snd.arr.trans w.iso.bwd
  exact w.snd.inj w.terrain _ (w.ker' (w.snd.time _) (by
    rw [← w.snd.arr.chain w.iso.bwd]
    rw [fderiv.snd f.left.diff, fderiv.fst f.diff] at hu
    exact hu) (w.snd.cov _))

omit w in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF.Terrain.elliptic (p : Terrain b) {x} (hx : x ∈ b.warm)
    {v ξ} (hv : bil (b.g x) v v < 0) (ne : ξ ≠ 0) (orth : ξ ⬝ᵥ v = 0) :
    ξ ⬝ᵥ ((b.lc x).a *ᵥ ξ) ≠ 0 := by
  have g := p.sliced hx
  rw [p.principal hx, Matrix.smul_mulVec, dotProduct_smul]
  refine smul_ne_zero (inv_ne_zero (neg_ne_zero.mpr g.inv_neg.ne)) ?_
  change bil (b.g x)⁻¹ ξ ξ ≠ 0
  rw [← g.bil_raise]
  exact (g.perp_pos hv (by rw [g.bil_raise_right, orth]) (fun e => ne (by
    rw [← mv_inv g.det_ne ξ, e, Matrix.mulVec_zero]))).ne'

omit w [Tracks] [Cal.SiteCore] in
private lemma symbol {x q} (i : GermIso x q E Y) (p : V 2) (v : Q) :
    grad (fun y => p ⬝ᵥ (E y).1.2) x ⬝ᵥ fderiv ℝ Y q v = p ⬝ᵥ v.1.2 := by
  have d := (dotDual p).hasFDerivAt.comp x i.fwd.diff.hasFDerivAt.fst.snd
  rw [dotProduct_comm]
  refine (fderiv_apply_eq_sum_pd (fun y => dotDual p (E y).1.2) x _).symm.trans ?_
  rw [show (fun y => dotDual p (E y).1.2) =
    (dotDual p) ∘ (fun y => (E y).1.2) from rfl, d.fderiv]
  exact congrArg (fun a => dotDual p a.1.2) (i.symm.d_left v)

lemma elliptic : ∀ᶠ x in 𝓝 x₀, ∀ p : V 2, p ≠ 0 →
    let ξ := grad (fun y => p ⬝ᵥ (E y).1.2) x
    ξ ⬝ᵥ ((b.lc x).a *ᵥ ξ) ≠ 0 := by
  let v := DE (V₁+V₂)
  let f := fun x => fderiv ℝ Y (E x) v
  have cf : ContinuousAt f x₀ :=
    (w.iso.bwd.trans (.of w.iso.fwd.sm.fderiv)).sm.cd.continuousAt.clm_apply continuousAt_const
  have h0 : f x₀ = V₁+V₂ := by
    change fderiv ℝ Y (E x₀) v = _
    rw [w.iso.bwd.eq]
    exact w.iso.symm.d_left _
  have time : ∀ᶠ x in 𝓝 x₀, bil (b.g x) (f x) (f x) < 0 :=
    (w.warm.2.2.1.cd.continuousAt.bil cf cf).eventually
      (gt_mem_nhds (by dsimp only; rw [h0]; exact w.timelike))
  filter_upwards [w.terrain.geom.warm_open.mem_nhds w.warm, w.iso.symm.eventually, time]
    with x hx i t p ne
  dsimp only
  refine w.terrain.elliptic hx t ?_ ((symbol i p v).trans ?_)
  · intro e
    have d : p ⬝ᵥ p = 0 := (symbol i p ((0,p),0)).symm.trans (by rw [e, zero_dotProduct])
    exact ne (dotProduct_self_eq_zero.mp d)
  · simp [v, w.d₁, w.d₂]

lemma trip_src : ∀ᶠ u in 𝓝 0, Trip b (src u) s :=
  w.start.tends.eventually (w.terrain.trip_ev w.trip)

/-- If we miss in aligned coordinates, then we are free. -/
lemma free : ∀ᶠ u in 𝓝 (0 : Desk), u.2 ≠ 0 → Free b.shell b.O (src u) z' := by
  have ct : Tendsto (fun q => (q.1, q.2 - (src q.1).t)) (𝓝 (0,r)) (𝓝 q₀) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.sub
      ((Sky.continuous_t.tendsto z).comp (w.start.tends.comp continuousAt_fst)))
  obtain ⟨U, hU, I, hI, sub⟩ := mem_nhds_prod_iff.mp ((ct.eventually w.iso.left).and
    (continuousAt_snd.eventually w.straight))
  have near := w.terrain.meet_near w.order (P := fun _ _ t => t ∈ I) fun t m => by
    rw [w.terrain.meet_unique w.order w.meet m]
    exact continuousAt_snd.eventually hI
  filter_upwards [hU, (w.start.tends.prodMk_nhds tendsto_const_nhds).eventually
    ((w.terrain.floor.ordered_nhds w.order).and near)] with u hu h ne
  refine ⟨h.1, fun hc => ?_⟩
  obtain ⟨t,m⟩ := w.terrain.meet_of h.1 hc
  obtain ⟨l,d,_⟩ := sub (mk_mem_prod hu (h.2 t m))
  have e : Y (u, t - (src u).t) = X 0 t := by
    change ((src u).atTime b.g (_+(_-_))).1 = _
    rw [add_sub_cancel]
    exact m.eq
  rw [e] at l
  rw [l] at d
  exact ne d

/-! ## Localized testing -/

local notation "Yp" => (Y ∘ pack.symm)

/-- Emission amplitude, with Jacobian factor for change of variables. -/
lemma amp : ∃ A : V 4 → G,
    Sm A x₀ ∧ A x₀ ⬝ᵥ b.receiveCoef z' r ≠ 0 ∧
    ∀ᶠ q in 𝓝 q₀, |(fderiv ℝ Yp (pack q)).det| • A (Y q) =
      b.emitCoef (src q.1) ((src q.1).t + q.2) := by
  have j := (GermIso.cle pack q₀).symm.trans w.iso
  let J := fun q => |(fderiv ℝ Yp (pack q)).det|
  have ne : J q₀ ≠ 0 := abs_ne_zero.mpr j.det
  have sm : Sm J q₀ :=
    ((GermIso.cle pack q₀).fwd.trans (.of (Delta.sm_jac j.fwd.sm j.det))).sm
  have ev := sm.cd.continuousAt.eventually (eventually_ne_nhds ne)
  have si : Sm (fun q => (J q)⁻¹) q₀ :=
    (sm.and ev).mono fun _ k => k.1.inv k.2
  let B := fun q : Q => b.emitCoef (src q.1) ((src q.1).t + q.2)
  have f : Arr q₀ (b.emitCoef z r) B := by
    have d : Arr (z,τ) (b.emitCoef z r) (fun q => b.emitCoef q.1 (q.1.t+q.2)) :=
      ⟨w.terrain.emitSm w.trip w.elapsed', by dsimp only; rw [add_sub_cancel]⟩
    exact (((Arr.fst q₀).trans w.start).prod (Arr.snd q₀)).trans d
  refine ⟨fun x => (J (E x))⁻¹ • B (E x),
    (w.iso.bwd.trans (.of (si.smul f.sm))).sm, ?_, ?_⟩
  · dsimp only
    rw [w.iso.bwd.eq, f.eq, smul_dotProduct]
    exact smul_ne_zero (inv_ne_zero ne) w.coupling
  · exact (w.iso.left.and ev).mono fun q k => by
      dsimp only
      rw [k.1]; exact smul_inv_smul₀ k.2 (B q)

end Aligned

def nearK (b : Scope e n) (a c : Node) (h : ℝ → V 2) (u : Desk) (v : V 2) : ℝ :=
  kernel b (source b a h u) (cap b c v)

def nearLine (b : Scope e n) (a c : Node) (s : ℝ) (h : ℝ → V 2)
    (χ : V 4 → ℝ) (u : Desk) (v : V 2) : ℝ :=
  Distr.line (Icc 0 s) (fun x => χ x • b.testerR (cap b c v) x)
    (b.path (source b a h u)) (b.weight (source b a h u))

local notation "K" => nearK b a c h
local notation "L" => nearLine b a c s h
local notation "Z" => (fun x => Prod.fst (E x))

namespace Aligned

variable (w : Aligned b a c r s h E)
include w

lemma nearK_sm : ∀ᶠ u in 𝓝 (0 : Desk), u.2 ≠ 0 → Sm (Function.uncurry K) (u, 0) :=
  (w.start.sm.eventually.and w.free).mono fun u hu ne =>
    ((((Arr.fst (u,0)).trans (.of hu.1)).prod ((Arr.snd _).trans
      (capArr w.snd.good))).trans (.of (w.terrain.kernel_sm (hu.2 ne)))).sm

lemma error_sm {χ} (hc : ∀ x, Sm χ x) (e : χ =ᶠ[𝓝 x₀] 1) :
    Sm (Function.uncurry (L (1-χ))) (0,0) := by
  have g : ∀ x, Sm (1-χ) x := fun x => (Sm.const 1).sub (hc x)
  have d := w.terrain.window_sm g w.order w.trip (by
    intro t m
    rw [w.terrain.meet_unique w.order w.meet m, w.meet.eq]
    exact e.mono fun _ eq => sub_eq_zero.mpr eq.symm)
  exact ((((Arr.snd (0,0)).trans (capArr w.snd.good)).prod
    ((Arr.fst _).trans w.start)).trans (.of d)).sm

lemma error_sub {χ} (hc : ∀ x, Sm χ x) {u v} (t : Trip b (src u) s)
    (f : Free b.shell b.O (src u) (cap b c v)) :
    K u v - L (1-χ) u v = L χ u v := by
  have d := w.terrain.shoots f t
  unfold nearK nearLine
  rw [w.terrain.kernel_eq f t]
  apply sub_eq_iff_eq_add'.mpr
  apply (eq_sub_iff_add_eq.mp ?_).symm
  rw [← d.line_sub (shoots_mul d (fun _ _ => hc _)) (fun _ => (w.terrain.weightSm t).sm)]
  congr 1
  ext; simp [sub_mul]

lemma cv {χ} (hc : ∀ x, Sm χ x)
    {B D U S} (fam : Family b B src s χ D U S pack (Y ∘ pack.symm))
    (free : ∀ u ∈ U, Free b.shell b.O (src u) z') :
    ∀ᶠ v in 𝓝 0, (∫ u, B u * (K u v - L (1-χ) u v)) =
      dotPair (b.testerR (cap b c v)) D := by
  have g : ∀ᶠ v in 𝓝 0, ∀ u ∈ U, Free b.shell b.O (src u) (cap b c v) :=
    fam.compact.eventually_forall_of_forall_eventually fun u hu =>
      ((((Arr.snd (0,u)).trans (.of (fam.sky u hu))).prod
        ((Arr.fst _).trans (capArr w.snd.good))).tends).eventually
          (w.terrain.floor.free_nhds (free _ hu))
  refine g.mono fun v f => ?_
  rw [fam.cv w.terrain (fun u hu =>
    shoots_mul (w.terrain.shoots (f u hu) (fam.trip u hu)) (fun _ _ => hc _))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  by_cases ne : B u = 0
  · rw [ne, zero_mul, zero_mul]
  have hu := fam.support ne
  rw [w.error_sub hc (fam.trip u hu) (f u hu)]
  rfl

lemma localize {Ω} (hΩ : Ω ∈ 𝓝 x₀) :
    ∃ C : V 4 → G, Test C Ω ∧ C x₀ ⬝ᵥ b.receiveCoef z' r ≠ 0 ∧
    ∃ err : Desk → V 2 → ℝ, Sm (Function.uncurry err) (0,0) ∧
      ∃ N ∈ 𝓝 (0 : Desk), ∀ B : Desk → ℝ, Test B {u ∈ N | u.2 ≠ 0} →
        ∀ᶠ v in 𝓝 0, (∫ u, B u * (K u v - err u v)) =
          dotPair (b.testerR (cap b c v)) (fun x => B (Z x) • C x) := by
  obtain ⟨A, sm, ne, amp⟩ := w.amp
  -- Box of invertibility.
  obtain ⟨U,hU,I',hI',sub⟩ := mem_nhds_prod_iff.mp (w.iso.eventually.and amp)
  obtain ⟨I,hI,oI,mI⟩ := mem_nhds_iff.mp
    (inter_mem hI' (Icc_mem_nhds w.elapsed.1 w.elapsed.2))
  -- Smaller target and launch neighborhoods: contributing times automatically in I.
  have tend : Tendsto (fun q => q.2 0 - (src q.1).t) (𝓝 (0,x₀)) (𝓝 τ) :=
    ((continuous_apply _).continuousAt.tendsto.comp continuousAt_snd).sub
      ((Sky.continuous_t.tendsto z).comp (w.start.tends.comp continuousAt_fst))
  obtain ⟨U',hU',W,hW,clip⟩ := mem_nhds_prod_iff.mp (tend.eventually (oI.mem_nhds mI))
  -- Localize.
  have tiny : ∀ᶠ x in 𝓝 x₀, x ∈ Ω ∧ Sm A x ∧ x ∈ W ∧ Y (E x) = x ∧ (E x).2 ∈ I :=
    Eventually.and hΩ (sm.eventually.and (Eventually.and hW (w.iso.right.and
      (w.iso.bwd.right.tends.eventually (oI.mem_nhds mI)))))
  obtain ⟨χ,hχ,e⟩ := exists_cutoff (isCompact_singleton (x := x₀)) (by
    rintro _ rfl; exact tiny)
  have eq := e _ rfl
  have near : ∀ᶠ u in 𝓝 0, u ∈ U ∧ u ∈ U' ∧ Sm src u ∧ Trip b (src u) s ∧
      (u.2 ≠ 0 → Free b.shell b.O (src u) z') :=
    Eventually.and hU (Eventually.and hU'
      (w.start.sm.eventually.and (w.trip_src.and w.free)))
  refine ⟨fun x => χ x • A x, (hχ.smul_right (fun _ g => g.2.1)).mono fun _ g => g.1,
    by simpa [eq.self_of_nhds], L (1-χ), w.error_sm (fun _ => hχ.sm) eq, _, near,
    fun B hB => ?_⟩
  -- Use family change of variables.
  have h₁ {u} (hu : u ∈ tsupport B) := (hB.support hu).1
  have h₂ {q} (hq : q ∈ tsupport B ×ˢ I) := sub (show q ∈ _ from
    ⟨(h₁ hq.1).1, (hI hq.2).1⟩)
  have h₃ {x} (hx : χ x ≠ 0) := hχ.support (subset_tsupport χ hx)
  refine w.cv (fun _ => hχ.sm) (U := tsupport B) (S := tsupport B ×ˢ I) ?_
    (fun _ hu => (h₁ hu).2.2.2.2 (hB.support hu).2)
  refine {
    compact := hB.compact
    cd := hB.cd
    support := subset_tsupport _
    sky := fun _ hu => (h₁ hu).2.2.1
    trip := fun _ hu => (h₁ hu).2.2.2.1
    sub := fun _ hq => ⟨hq.1, (hI hq.2).2⟩
    meas := hB.compact.measurableSet.prod oI.measurableSet
    pack := pack_volume
    emb := pack.toHomeomorph.measurableEmbedding
    diff := fun q hq => ((GermIso.cle pack q).symm.trans (h₂ hq).1).fwd.diff
    path := fun q _ => congrArg Y (pack.symm_apply_apply q)
    inj := fun _ g _ g' e =>
      (h₂ g).1.bwd.eq.symm.trans ((congrArg E e).trans (h₂ g').1.bwd.eq)
    density := ?_
    outside := ?_
    cover := ?_ }
  · intro q hq
    change _ • B (E (Y q)).1 • χ (Y q) • A (Y q) = _
    rw [(h₂ hq).1.bwd.eq, smul_comm _ (B _), smul_comm _ (χ _), (h₂ hq).2]
    rfl
  · intro q hq nz
    refine ⟨hq.1, ?_⟩
    have g := clip (mk_mem_prod (h₁ hq.1).2.1 (h₃ nz).2.2.1)
    change (src q.1).t + q.2 - (src q.1).t ∈ I at g
    rwa [add_sub_cancel_left] at g
  · intro x hx
    have nz : B (Z x) • χ x • A x ≠ 0 := hx
    have g := (h₃ (left_ne_zero_of_smul (right_ne_zero_of_smul nz))).2.2.2
    exact ⟨E x, ⟨subset_tsupport _ (left_ne_zero_of_smul nz), g.2⟩, g.1⟩

end Aligned

/-! ## Tuning -/

def node (b : Scope e n) (a : Node) (h : ℝ → V 2) (u : Desk) :=
  a.slide b.g (shear h u)

def turn (b : Scope e n) (a : Node) (h : ℝ → V 2) (u : Desk) (v : V 2) :=
  shear (-h) (u.1, a.turn b.g (shear h u) v)

local notation "T" => turn b a h
local notation "N" => node b a h

namespace Aligned

variable (w : Aligned b a c r s h E)
include w

lemma nodes : Arr 0 a N :=
  (shear_arr w.shearOk).trans (g := a.slide b.g)
    ⟨w.fst.good.slide_germs.mono fun _ g => g.1, w.fst.good.slide_zero⟩

lemma turn_sm : Sm (Function.uncurry T) (0,0) := by
  have f := ((Arr.fst (0,0)).trans (shear_arr w.shearOk)).prod (Arr.snd (0,(0 : V 2)))
  have d : Arr 0 0 (Function.uncurry (a.turn b.g)) :=
    ⟨w.fst.good.turn_germs.mono fun _ g => g.1, w.fst.good.turn_base 0⟩
  exact (((Arr.fst (0,0)).left.prod (f.trans d)).trans
    (shear_arr (neg_arr w.shearOk))).sm

lemma turn_zero : ∀ᶠ u in 𝓝 0, T u 0 = u :=
  ((shear_arr w.shearOk).tends.eventually w.fst.good.slide_germs).mono fun u g => by
    rw [turn, g.2.2]
    exact shear_undo _ _

lemma turn_center (v) : (T 0 v).2 = v := by
  rw [turn, (shear_arr w.shearOk).eq, w.fst.good.turn_base]
  simp [shear, w.shearOk.eq]

lemma turn_nodes : ∀ᶠ u in 𝓝 0, ∀ᶠ v in 𝓝 0, cap b (N u) v = src (T u v) := by
  have f := ((Arr.fst (0,0)).trans (shear_arr w.shearOk)).prod (Arr.snd (0,(0 : V 2)))
  have g := f.tends.eventually w.fst.good.turn_germs
  rw [nhds_prod_eq] at g
  exact g.curry.mono fun u hu => hu.mono fun v hv => by
    rw [source, turn, shear_redo]
    exact hv.2

lemma gain_eq :
    ∀ᶠ u in 𝓝 0,
      Control.mixed (fun y => Control.mixed (fun v => K (T u v) y)) = gain b.shell (kernel b) (N u) c := by
  refine w.turn_nodes.mono fun u hu => congrArg Control.mixed (funext fun y => ?_)
  have e : (fun v => K (T u v) y) =ᶠ[𝓝 0] fun v =>
      kernel b (cap b (N u) v) (cap b c y) :=
    hu.mono fun _ hv => congrArg (fun q => kernel b q (cap b c y)) hv.symm
  exact congrArg (· (fun i => Pi.single i 1)) (e.iteratedFDeriv ℝ 2).self_of_nhds

lemma contact : Nonempty (Distr.Contact SymIx K T) := by
  have pc := capArr w.snd.good
  have rr := pc.tends.eventually (w.terrain.zone.isOpen.mem_nhds w.snd.mem)
  have ev : ∀ᶠ y in 𝓝 0, cap b c y ∈ b.recv := rr.mono fun _ hy => w.terrain.geom.O_recv hy
  have rc := ev.self_of_nhds
  obtain ⟨d,wave⟩ := w.terrain.testing.R_wave
  obtain ⟨d',hd,js⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (w.straight.and (ge_mem_nhds w.time))
  let J := Metric.closedBall r d'
  have jn : J ∈ 𝓝 r := Metric.closedBall_mem_nhds _ hd
  have jc := isCompact_closedBall r d'
  have inc := fun t (ht : t ∈ J) => w.terrain.incoming rc (js ht).2
  obtain ⟨Ω,sub,op,mem⟩ := mem_nhds_iff.mp (w.elliptic.and
    (w.iso.bwd.left.sm.eventually.and (Eventually.and
      ((continuous_apply 0).continuousAt.eventually jn)
      (w.terrain.geom.warm_open.mem_nhds w.warm))))
  have warm : Ω ⊆ b.warm := fun _ hx => (sub hx).2.2.2
  obtain ⟨C,hC,ne,err,sm,k⟩ := w.localize (op.mem_nhds mem)
  refine ⟨{
    Ω := Ω
    u := fun y => b.testerR (cap b c y)
    l := b.lc
    J := J
    t₀ := r
    «X» := X
    D := fun y => b.receiveCoef (cap b c y)
    b := fun y => d (cap b c y)
    «Z» := Z
    C := C
    err := err
    isOpen := op
    weak := ev.mono fun _ hy x _ => (w.terrain.testing.R hy).weak x
    tested := fun f hf => (w.terrain.testing.R_test rc (hf.mono (subset_univ _))).comp pc.sm
    sm_l := fun _ hx => w.terrain.testing.lc_sm (warm hx)
    compact := jc
    mem := jn
    sm_X := fun t ht => obsSm w.snd.good (inc t ht)
    sm_D := fun t ht => ((((Arr.fst (0,t)).trans pc).prod (Arr.snd _)).trans
      (.of (w.terrain.recvSm (inc t ht)))).sm
    sm_b := fun x hx => ((((Arr.fst (0,x)).trans pc).prod (Arr.snd _)).trans
      (.of ((wave _ rc).1 _ (warm hx)))).sm
    wave := ?_
    test_C := hC
    sm_Z := fun _ hx => (sub (hC.support hx)).2.1
    elliptic := fun _ hx => (sub (hC.support hx)).1
    center := w.iso.bwd.left.eq
    cross := w.cross
    couples := ne
    shape := fun _ ht _ => (js ht).1
    sm_turn := w.turn_sm
    turn_zero := w.turn_zero
    turn_center := Eventually.of_forall w.turn_center
    sm_err := sm
    sm_K := w.nearK_sm
    kernel := k }⟩
  refine fun f hf => ev.mono fun y hy => ((wave _ hy).2 _ (hf.mono warm)).trans
    (congrArg (· + _) ?_)
  unfold Scope.incoming
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
    (fun _ ht => show _ ≤ (cap b c y).t from (js ht).2.trans_eq (cap_t_eq b c y).symm) ?_
  rintro t ⟨_,nt⟩
  have eq : f (X y t) = 0 := by
    by_contra nz
    exact nt (sub (hf.support (subset_tsupport _ nz))).2.2.1
  exact (congrArg (· ⬝ᵥ _) eq).trans (zero_dotProduct _)

end Aligned

omit [Tracks] [Cal.SiteCore] in
lemma cap_dir (ha : a.Good b.g) :
    (cap b a 0).1 = a.event ∧ dir (cap b a 0).2 = dir a.p := by
  obtain ⟨_,hp,e⟩ := ha.spot_zero
  refine ⟨cap_fst .., ?_⟩
  rw [cap, Prod.mk_zero_zero, e]
  exact dir_smul hp a.p

lemma Aligned.tune [ContactSigns] (w : Aligned b a c r s h E)
    (M : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ᶠ a' in 𝓝 a, Free b.shell b.O a'.ray c.ray ∧ M < σ * gain b.shell (kernel b) a' c := by
  obtain ⟨d⟩ := w.contact
  intro bad
  obtain ⟨u,⟨ban,fr,eq⟩,ne,lt⟩ := d.signs
    ((w.nodes.tends.eventually bad).and (w.free.and w.gain_eq)) hσ M
  rw [eq] at lt
  apply ban
  refine ⟨?_, lt⟩
  obtain ⟨e,j⟩ := cap_dir w.snd.good
  change Free _ _ _ (c.event, c.p)
  rw [← e]
  exact w.terrain.floor.only_dir (dir_smul w.fst.good.amount_pos (src u).2).symm j (fr ne)

/-- Arbitrarily large mixed gain of either sign near contact. -/
theorem Terrain.tune [ContactSigns] (p : Terrain b)
    (ha : Admitted b.shell b.O a) (hc : Admitted b.shell b.O c)
    (ear : Earlier b.shell a.event c.event) (co : Control.Contact b.shell a.ray c.ray)
    (M : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ᶠ a' in 𝓝 a, Free b.shell b.O a'.ray c.ray ∧ M < σ * gain b.shell (kernel b) a' c := by
  have order : Ordered b.shell b.O z z' :=
    ⟨(p.floor.spot_mem ha).self_of_nhds, (p.floor.spot_mem hc).self_of_nhds,
      by rwa [cap_fst, cap_fst]⟩
  have con : Control.Contact b.shell z z' := by
    have i := cap_dir (b := b) ha.good
    have j := cap_dir (b := b) hc.good
    rw [Control.Contact, i.1, i.2, j.1, j.2]; exact co
  obtain ⟨t,m⟩ := p.meet_of order con
  obtain ⟨u,g⟩ := p.trip order.src
  obtain ⟨_,l,r,_⟩ := p.meet_spec order m
  have d := p.floor.pair order
  have cross : Crossing b a c t u :=
    ⟨p, ⟨ha.good, order.src, g.warm.sub (Icc_subset_uIcc
        (Ioo_subset_Icc_self (p.meet_mem order m g))), l.ne', d.first⟩,
      ⟨hc.good, order.dst, p.incoming (p.geom.O_recv order.dst) m.right, r.ne, d.second⟩,
      order, g, m⟩
  obtain ⟨_,_,w⟩ := cross.align
  exact w.tune M hσ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF
