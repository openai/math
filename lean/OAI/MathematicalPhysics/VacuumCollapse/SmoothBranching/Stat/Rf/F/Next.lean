module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Slots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.CompilerAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Next order on gravity waves

Compute the projected WKB action, using the composition law for `act`
throughout. In particular we must check terms differentiating the outer
(output) symbols; these drop in projection thanks to the leading-order
constraints of the gravity wave and the form of the extraction. The
spatial derivatives of the feedback-extended amplitude are
needed — not just derivatives of its spatial restriction.

First work one polarization at a time; the connections entering this
calculation are arbitrary. We get again a pure gravity wave:
no mixing with the auxiliary modes, and only the exterior-covariant
derivative in the kinetic block contributes.

Then test this identity in effective geometry. The torsion equation
kicks in here. The transport read on a polarization held constant (then
projected pointwise) satisfies precisely the expansion law, in symmetric
part, by the Cartan wave transport identity. This is what is needed to
close the compiler contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix VRing

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

open Ultra Filter CEFE.Wave

local notation "ii" => Complex.I

/-! ## WKB rules -/

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma chain_lin [FiniteDimensional ℝ X]
    {f : PS 3 → X} {z} (df : DifferentiableAt ℝ f z)
    {L : X → Y} (h : Lin L) (i) :
    px i (fun x => L (f x)) z = L (px i f z) :=
  chain_cl h.cl df _

lemma d_eq {g : PS 3 → Y} {z} {f : PS 3 → Y} (e : f =ᶠ[𝓝 z] g) (v : PS 3) :
    fderiv ℝ f z v = fderiv ℝ g z v :=
  DFunLike.congr_fun e.fderiv_eq v

end

section
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {a : Sym ι κ} {z : PS 3} {f : PS 3 → Arr ι}

lemma act_mute (da : DifferentiableAt ℝ a z) (df : DifferentiableAt ℝ f z)
    (L : Matrix μ κ ℂ)
    (h : ∀ᶠ y in 𝓝 z, ∀ᶠ x in 𝓝 z, L *ᵥ a y *ᵥ f x = L *ᵥ a z *ᵥ f x) :
    L *ᵥ act a 0 f z = 0 := by
  rw [act, Pi.zero_apply, Matrix.zero_mulVec, zero_add, Matrix.mulVec_smul,
      Matrix.mulVec_sum,Finset.sum_eq_zero, smul_zero]
  intro i _
  have e : (fun y => L *ᵥ a y *ᵥ px i f z) =ᶠ[𝓝 z] fun _ => L *ᵥ a z *ᵥ px i f z := by
    filter_upwards [h] with y hy
    simp only [Matrix.mulVec_mulVec] at hy ⊢
    have d (M) := chain_mv (differentiableAt_const (L * a M)) df (Pi.single i 1,0)
    simpa only [d,fderiv_fun_const,Pi.zero_apply,zero_apply, Matrix.zero_mulVec, add_zero]
      using! d_eq hy (Pi.single i 1,0)
  have rule := chain_mv (differentiableAt_const L)
    (diff_mv da (differentiableAt_const (px i f z))) (0,Pi.single i 1)
  rw [chain_mv da (differentiableAt_const _), d_eq e] at rule
  simpa only [fderiv_fun_const,Pi.zero_apply,zero_apply, Matrix.zero_mulVec, Matrix.mulVec_zero,
    add_zero,zero_add] using! rule.symm

lemma act_position (da : DifferentiableAt ℝ a z)
    (h : ∀ ξ, a (z.1,ξ) = a z) (f) :
    act a 0 f z = 0 := by
  rw [act, Pi.zero_apply, Matrix.zero_mulVec, zero_add, Finset.sum_eq_zero, smul_zero]
  intro i _
  have d : HasFDerivAt (𝕜 := ℝ) (fun ξ => a (z.1,ξ)) 0 z.2 := by
    rw [funext h]; exact hasFDerivAt_const ..
  have d' := da.hasFDerivAt.comp z.2 (f := fun ξ => (z.1,ξ))
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  rw [show pξ i a z = 0 from DFunLike.congr_fun (d'.unique d) (Pi.single i 1),
    Matrix.zero_mulVec]

end

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

lemma d_nab :
    Differentiable ℝ (nabSym (X := X)) :=
  lin_nab.cl.differentiable.comp differentiable_snd

lemma pξ_nab (i z) :
    pξ i (nabSym (X := X)) z = nab (Pi.single i 1) :=
  DFunLike.congr_fun (lin_nab.cl.hasFDerivAt.comp z (hasFDerivAt_snd)).fderiv (0, Pi.single i 1)

lemma lin_probe (c) : Lin (probe (X := X) c) := ⟨probe_add c, fun _ _ => probe_smul ..⟩

lemma probe_act_nab {f : PS 3 → CV X} {z} (df : DifferentiableAt ℝ f z) (c) :
    probe c (act nabSym 0 f z) = fun i => px i (fun x => probe c (f x)) z := by
  funext i
  rw [act,Pi.zero_apply,Matrix.zero_mulVec,zero_add,probe_csmul,probe_sum]
  simp only [pξ_nab,probe_nab,mul_assoc,inv_mul_cancel₀ Complex.I_ne_zero,mul_one,
    Finset.sum_apply,long3,Pi.single_apply,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,chain_lin df (lin_probe c)]

lemma probe_nab_chain {a : Sym I (Idx X)} {f : PS 3 → Arr I} {z}
    (da : DifferentiableAt ℝ a z) (df : DifferentiableAt ℝ f z) (c) :
    probe c (act (chain nabSym a) (behind nabSym 0 a 0) f z) =
      long3 z.2 (probe (c*ii) (act a 0 f z)) +
        fun i => px i (fun x => probe c (a x *ᵥ f x)) z := by
  unfold chain
  rw [act_comp (d_nab z) da df,probe_add,probe_act_nab (diff_mv da df),nabSym,probe_nab]

end

/-! ## Frozen listens -/

namespace Pixel
variable (p q : Pixel) (r : Reply) (σ : Bool)

/-- Gravity lift. -/
def solo (v : Pol) := lifted p.m p.b.bg.I σ p.ξ (p.long σ) v

def bundle (a : Frm LorAlg) : HighFields := (0,a,0)

lemma lin_bundle : Lin bundle := lin_zero.pair (lin_id.pair lin_zero)

set_option backward.isDefEq.respectTransparency.types false in
lemma high_grav (v) : p.waveHigh r σ (v,0) = bundle (p.a σ v) := by
  simp only [waveHigh,(p.lin_mo ..).zero,bundle]

lemma solo_play [LiftAPI] (v) : p.solo σ v = p.play r σ *ᵥ enc (v, (0:V 4)) :=
  (p.play_grav ..).symm

lemma solo_pot (v c) : (probe c (p.solo σ v)).1.potential = 0 := by
  rw [solo,lifted,probe_add,probe_smul,probe_csmul,probe_enc,probe_enc]
  change _ • _ • (0:V 4) + _ • (0:V 4) = _
  simp

variable [FeedbackAPI]

set_option backward.isDefEq.respectTransparency.types false in
lemma send_listen {r} (hr : Reply.Law r) (e f) :
    p.listen r σ *ᵥ q.V₁ *ᵥ enc ((e,f,0) : Out₁) = 0 := by
  refine probe_ext fun c => ?_
  simp only [probe_listen _ _ hr, listenR,shade,V₁,Matrix.smul_mulVec,probe_smul,probe_easy₁,
    probe_enc,probe_zero]
  change (p.left σ (q.r • 0), p.listenAux r σ (_ • _ • _ • 0)
    (_ • -contract3 _ (tail (_ • (0 : Current))))) = _
  simp only [smul_zero,(p.lin_left σ).zero]
  rw [show contract3 q.unit (tail (0:Current)) = 0 by vring, neg_zero,smul_zero]
  exact Prod.ext rfl (p.lin_listenAux σ hr).zero

omit [FeedbackAPI] in
set_option backward.isDefEq.respectTransparency.types false in
lemma send_clean (x) :
    p.V₀ *ᵥ enc ((0,(x,0),0) : Out₀) = enc (sendA (-x)) := by
  rw [V₀,Matrix.add_mulVec,← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    mtx_enc lin_hp]
  rw [show Out₀.hp (0,(x,0),0) = 0 from rfl,enc_zero,Matrix.mulVec_zero,Matrix.mulVec_zero,add_zero]
  refine probe_ext fun c => ?_
  simp only [probe_easy₀,probe_enc]
  vring

variable {p r}

lemma Valid.probe_solve (hp : Valid p) (hr : Reply.Law r) (x y c) :
    probe c (p.listen r σ *ᵥ (p.V₁ *ᵥ x + p.V₀ *ᵥ y)) =
      p.echo r σ (probe c x) (probe (c * -ii) y) := by
  have h := hp.ok.shade_solve (c*ii) x y
  rw [shade_csmul, neg_mul, mul_assoc, mul_assoc,
    mul_neg, Complex.I_mul_I, neg_neg,mul_one,mul_neg_one,neg_neg, ← mul_neg] at h
  rw [probe_listen _ _ hr,h,hp.listen_solve]
  rfl

section
variable [LiftAPI] (hp : Valid p)
include hp

lemma Valid.low_solo (r : Reply) (v) :
    p.L *ᵥ p.solo σ v = enc (p.waveLow σ (v,0)) := by
  rw [solo_play _ r, hp.L_play]

lemma Valid.high_solo (r : Reply) (v) :
    p.H *ᵥ p.solo σ v = ii • enc (bundle (p.a σ v)) := by
  rw [solo_play _ r, hp.H_play, high_grav]

lemma Valid.first_solo (o : Pixel) (hr : Reply.Law r) (v) :
    o.listen r σ *ᵥ q.V₁ *ᵥ p.first r p.b *ᵥ p.solo σ v = 0 := by
  rw [solo_play _ r, first, ← Matrix.mulVec_mulVec, hp.M_play,Matrix.mulVec_smul,
    mtx_enc (p.b.lin_PM hr), hp.ok.PM_mid, p.move_zero hr,Matrix.mulVec_smul,Matrix.mulVec_smul,
    send_listen _ _ _ hr,smul_zero]

lemma Valid.second_solo [MaxwellAPI] (r : Reply) (o : Pixel) (v) :
    q.V₀ *ᵥ p.second p.b *ᵥ p.solo σ v =
      o.V₀ *ᵥ p.second p.b *ᵥ p.solo σ v := by
  rw [solo_play _ r, second, ← Matrix.mulVec_mulVec, hp.N_play,Matrix.mulVec_neg,
    mtx_enc p.b.lin_RT, hp.ok.RT_top,Matrix.mulVec_neg,Matrix.mulVec_neg,send_clean,send_clean]

end

end Pixel

/-! ## Gravity transport read -/

namespace Pixel
variable (p : Pixel) (r : Reply) (σ : Bool)

abbrev SpGrad := Sp3 (Frm LorAlg)
def along (d : SpGrad) : TopSlot := fun i => bundle (d i)

def screenRead (k : Two LorAlg) :=
  p.left σ (EA p.m (hWedge p.b.e k))

def covariant (v : Pol) (d : Frm (Frm LorAlg)) :=
  p.screenRead σ (d₁ d + w11 TAlg.op p.b.U (p.a σ v))

variable [FeedbackAPI]

lemma lin_screenRead : Lin (p.screenRead σ) :=
  (p.lin_left σ).comp (Lin.comp (FeedbackAPI.linear_EA p.m) (bi_hWedge.right p.b.e))

omit [FeedbackAPI] in
lemma curls_ea (w k) :
    p.left σ (p.b.curls w k).ea = p.screenRead σ k := by
  rw [Backdrop.curls,ea_proj]
  change _ = p.left σ (EA p.m _)
  rw [show p.m = p.b.cof from rfl]

omit [FeedbackAPI] in
lemma along_ea (d : SpGrad) :
    p.left σ (p.b.RT (along d)).ea = p.screenRead σ (d₁ (join 0 d)) := by
  have e : (fun i => (join 0 (along d) i).a) = join 0 d := by
    funext i; fin_cases i <;> rfl
  rw [Backdrop.RT,Backdrop.RG,e,curls_ea]

lemma Valid.reject {p} (hp : Valid p) {h : HighFields} (e : tail h.a = 0) :
    p.left σ (p.b.RT (long3 p.ξ h)).ea = 0 := by
  rw [rt_long,wedge_add_time _ (p.φ σ), e,smul_zero,
    show ((0,0) : Two LorAlg) = 0 from rfl,sub_zero,← p.k_eq,← hp.ok.freq]
  rw [curls_ea,screenRead,show p.b.e = colegs p.m from rfl,← kin]
  exact FeedbackAPI.left_kin hp.adapt _ (hp.ok.normal σ) _

variable {r} (hr : Reply.Law r)
include hr

omit [FeedbackAPI] in
lemma rm_force (v : Pol) :
    (p.b.RM r (p.mid r σ (v,0))).force = p.b.conn (p.a σ v) (p.b.hold r).2 := by
  simp only [Backdrop.RM,Out₀.force,p.move_zero hr,Prod.snd_zero,p.b.lin_pushForce.zero,zero_add]
  rfl

omit [FeedbackAPI] in
lemma rm_ea (v : Pol) :
    p.left σ (p.b.RM r (p.mid r σ (v,0))).ea =
    p.screenRead σ (w11 TAlg.op p.b.U (p.a σ v)) := by
  have eb : (p.mid r σ (v,0)).h.b = 0 := rfl
  simp only [Backdrop.RM,Backdrop.hRow,resH,eb,p.move_zero hr,Prod.snd_zero,
    (bi_hTarget.right _).zero, add_zero,sub_zero,ea_proj]
  rfl

variable [MaxwellAPI] {p} (hp : Valid p)

include hp in
lemma echo_unit (D : SplitD) (v) (d) :
    p.echo r σ
      (p.b.dPL r D (p.waveLow σ (v,0)))
      (p.b.RM r (p.mid r σ (v,0)) + p.b.RT (along d)) =
    (-p.covariant σ v (join 0 d),0) := by
  unfold echo
  rw [ea_add,(p.lin_left σ).map_add,rm_ea _ _ hr, along_ea, add_comm,
    ← (p.lin_screenRead σ).map_add]
  unfold Out₁.potential Out₁.flux
  rw [Backdrop.dPL_end hr hp.regular,force_add,
    show (p.b.RT _).force = 0 from rfl,add_zero,rm_force _ _ hr]
  exact Prod.ext rfl (hp.cross_self σ hr (v,0) (w := p.b.request) hp.regular.symmetric)

omit hr [FeedbackAPI] [MaxwellAPI] in
lemma end_add (x y : Out₁) : (x+y).2.2 = x.2.2+y.2.2 := rfl

include hp

omit [MaxwellAPI] in
lemma echo_gap (x y) {m : Mid} (hm : m.request = 0)
    {h : HighFields} (eh : tail h.a = 0) :
    p.echo r σ (x + p.b.PM r m) (y + p.b.RT (long3 p.ξ h)) = p.echo r σ x y := by
  have e : (p.b.PM r m).2.2 = 0 := (show p.b.move r m = 0 from by
    rw [Backdrop.move,hm,(hr.lin _).zero])
  simp only [echo,ea_add,(p.lin_left σ).map_add,hp.reject σ eh,force_add,
    show (p.b.RT (long3 p.ξ h)).force = 0 from rfl, Out₁.potential,Out₁.flux,end_add,e,add_zero]

lemma echo_next (D : SplitD) (v) (d) (c : ℝ) {m : Mid} (hm : m.request = 0)
    {h : HighFields} (eh : tail h.a = 0) :
    p.echo r σ
      (p.b.port₀ r D 0 (c • p.waveLow σ (v,0),m))
      (p.b.port₁ r D 0 ((0,c • p.mid r σ (v,0)),long3 p.ξ h + c • along d)) =
    c • (-p.covariant σ v (join 0 d), (0:V 4)) := by
  rw [hp.regular.port₀_zero D hr,Backdrop.port₁_zero]
  dsimp only
  rw [map_smul,(p.b.lin_RM hr).map_smul, add_comm (long3 _ h),
    p.b.lin_RT.map_add,p.b.lin_RT.map_smul,← add_assoc,← smul_add,
    echo_gap σ hr hp _ _ hm eh,echo_smul σ hr,echo_unit σ hr hp]

end Pixel

/-! ## At a WKB test point -/

namespace Canvas

variable (c : Canvas) (σ : Bool) (v : Pol)

def song := fun t z => (c.pixel t z).solo σ v
def noteA := fun t z => (c.pixel t z).a σ v
def gradA (t : ℝ) (z : PS 3) : Pixel.SpGrad := fun i => px i (c.noteA σ v t) z

structure Point (r : Reply) (c : Canvas) (d t : ℝ) (z : PS 3) : Prop where
  law : r.Law
  pos : 0 < d
  ne : z.2 ≠ 0
  valid : ∀ t z, z.2 ≠ 0 → (c.pixel t z).Valid
  pix : DifferentiableAt ℝ (fun y => c.pixel y.1 y.2) (t,z)
  low : DifferentiableAt ℝ (c.low t) z
  high : DifferentiableAt ℝ (c.high t) z
  grad : DifferentiableAt ℝ (c.grad t) z
  mid : DifferentiableAt ℝ (c.mid t) z
  highest : DifferentiableAt ℝ (c.highest t) z
  v₁ : DifferentiableAt ℝ (c.v₁.top t) z
  v₀ : DifferentiableAt ℝ (c.v₀.top t) z
  u₀ : DifferentiableAt ℝ (c.u₀.top t) z
  u₁ : DifferentiableAt ℝ (c.u₁.top t) z
  c₀ : DifferentiableAt ℝ (c.c₀ r d t 0) z
  c₁ : DifferentiableAt ℝ (c.c₁ r d t 0) z

end Canvas

lemma Checked.point [FeedbackAPI] [LiftAPI] [MaxwellAPI] [QTAPI]
    {c : Hy Canvas} {r : Reply} {d : Hy ℝ} (h : Checked r c d) :
    Ev (∀ t z, z.2 ≠ 0 → Canvas.Point r c d t z) := by
  filter_upwards [h.aperture.pos,h.ok.pixel_valid,h.ok.cd_pixel 1,
    dif h.ok.low_second.top,dif h.ok.high_second.top,dif h.ok.grad_second.top,
    dif h.ok.mid_second.top,dif h.ok.highest_second.top,dif h.ok.v₁_second.top,
    dif h.ok.v₀_second.top,dif h.ok.u₀_second.top,dif h.ok.u₁_second.top,
    dif (h.c₀.freeze 0).hom,dif (h.c₁.freeze 0).hom]
    with _ hp hv cd l g dg m k v w u s a b t z ne
  exact ⟨h.law,hp,ne,hv,(cd (t,z) ne).differentiableAt (by simp),
    l t z ne,g t z ne,dg t z ne,m t z ne,k t z ne,v t z ne,w t z ne,u t z ne,s t z ne,
    a t z ne,b t z ne⟩

namespace Pixel

lemma lin_I : Lin (fun p : Pixel => p.b.bg.I) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

variable [LiftAPI] {p : Pixel} (hp : p.Ok) (σ : Bool)
include hp

lemma Ok.cd_solo (v) : ContDiffAt ℝ ∞ (fun q => q.solo σ v) p :=
  cd_lifted σ (lin_m.cd cd_self) (lin_I.cd cd_self) (lin_ξ.cd cd_self)
    ((lin_long σ).cd cd_self) hp.frame hp.ne contDiffAt_const

end Pixel

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev Joint (f : ℝ → PS 3 → X) (t) (z) :=
  DifferentiableAt ℝ (fun y => f y.1 y.2) (t,z)

namespace Joint
variable {f : ℝ → PS 3 → X} {t z} (df : Joint f t z)
include df

lemma through {g : X → Y} (dg : ContDiffAt ℝ ∞ g (f t z)) :
    Joint (fun s y => g (f s y)) t z :=
  (dg.differentiableAt (by decide)).comp (t,z) df

lemma fixed : DifferentiableAt ℝ (f t) z :=
  df.comp z ((differentiableAt_const t).prodMk differentiableAt_id)

lemma time : DifferentiableAt ℝ (fun s => f s z) t :=
  df.comp t (f := fun s => (s,z)) (differentiableAt_id.prodMk (differentiableAt_const z))

end Joint
end

lemma probe_duo {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (c) (x : CV X) (y : CV Y) :
    probe c (duo x y) = (probe c x, probe c y) := by
  rw [duo,probe_add,probe_in₁,probe_in₂,Prod.mk_add_mk,add_zero,zero_add]

lemma lin_pot : Lin Low.potential := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

namespace Canvas.Point

variable {r : Reply} {c : Canvas} {d t : ℝ} {z : PS 3}
  (h : Point r c d t z) (σ : Bool) (v : Pol)
local notation "p" => c.pixel t z
local notation "f" => c.song σ v t
local notation "ear" => Pixel.listen (c.pixel t z) r σ

include h

lemma hp : (p).Valid := h.valid _ _ h.ne

lemma near : ∀ᶠ y in 𝓝 z, (c.pixel t y).Valid :=
  (continuousAt_snd.eventually_ne h.ne).mono fun _ => h.valid _ _

lemma joint : Joint c.pixel t z := h.pix

variable [LiftAPI]

lemma dsong : Joint (c.song σ v) t z := h.joint.through (h.hp.ok.cd_solo σ v)

lemma da : Joint (c.noteA σ v) t z :=
  h.joint.through (Pixel.cd_a σ cd_self h.hp.ok contDiffAt_const)

variable [FeedbackAPI]

lemma act_high (a) : (probe a (act (c.high t) 0 f z)).spatial = 0 := by
  have e := act_mute h.high (h.dsong σ v).fixed (mtx HighFields.spatial)
    (.of_forall fun y => .of_forall fun x => by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,Canvas.high,Canvas.high,
        Pixel.spatial_H,Pixel.spatial_H])
  rw [← probe_mtx lin_highSpatial,e,probe_zero]

omit h in
lemma low_cross (x y a) : (probe a (c.low t y *ᵥ f x)).potential = 0 := by
  have e : (probe a (c.low t y *ᵥ f x)).spatial =
      (c.pixel t y).r⁻¹ • (probe a (f x)).1 := by
    rw [← probe_mtx lin_lowSpatial, Matrix.mulVec_mulVec, Canvas.low,Pixel.spatial_L,
      Matrix.smul_mulVec,probe_smul]
    exact congrArg (_ • ·) (probe_mtx lin_fst ..)
  apply Eq.trans (congrArg LoSp.potential e)
  change _ • (probe a ((c.pixel t x).solo σ v)).1.potential = _
  rw [Pixel.solo_pot,smul_zero]

lemma act_low (a) : (probe a (act (c.low t) 0 f z)).potential = 0 := by
  have e := act_mute h.low (h.dsong σ v).fixed (mtx Low.potential)
    (.of_forall fun y => .of_forall fun x => probe_ext fun _ => by
      rw [probe_mtx lin_pot,probe_mtx lin_pot, low_cross,low_cross])
  rw [← probe_mtx lin_pot,e,probe_zero]

lemma act_grad (a i) : (probe a (act (c.grad t) (c.grad' t) f z) i).potential = 0 := by
  have df := (lin_probe a).cl.differentiableAt.comp z (diff_mv h.low (h.dsong σ v).fixed)
  rw [Function.comp_def] at df
  change DifferentiableAt ℝ (fun x => probe a (c.low t x *ᵥ f x)) z at df
  unfold Canvas.grad Canvas.grad'
  rw [probe_nab_chain h.low (h.dsong σ v).fixed,Pi.add_apply, long3,
    lin_pot.map_add,lin_pot.map_smul,h.act_low,smul_zero,zero_add,← chain_lin df lin_pot]
  simp only [low_cross,px,fderiv_fun_const,Pi.zero_apply,zero_apply]

lemma act_mid (a) : (probe a (act (c.mid t) (c.mid' t) f z)).request = 0 := by
  -- pairing lands in the product underlying Mid
  have e : probe a (act (c.mid t) (c.mid' t) f z) =
      (probe a (act (c.grad t) (c.grad' t) f z),probe a (act (c.high t) 0 f z)) :=
    (congrArg (probe a) (act_pair h.grad h.high _ 0 f)).trans (probe_duo ..)
  rw [e]
  exact Prod.ext rfl (Prod.ext (funext (h.act_grad σ v a))
    (congrArg HiSp.momentum (h.act_high σ v a)))

omit h in
lemma probe_H (r : Reply) (a) {y} (hy : (c.pixel t y).Valid) :
    probe (a * -ii) (c.high t y *ᵥ f y) = a.re • Pixel.bundle (c.noteA σ v t y) := by
  rw [Canvas.high,song,hy.high_solo σ r,probe_csmul,mul_assoc, neg_mul,Complex.I_mul_I,
    neg_neg,mul_one,probe_enc]; rfl

lemma act_top (a) :
    probe (a * -ii) (act (c.highest t) (c.highest' t) f z) =
      long3 (p).ξ (probe a (act (c.high t) 0 f z)) + a.re • Pixel.along (c.gradA σ v t z) := by
  unfold Canvas.highest Canvas.highest'
  rw [probe_nab_chain h.high (h.dsong σ v).fixed,mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,mul_one]
  refine congrArg (_ + ·) (funext fun i => ?_)
  exact (d_eq (h.near.mono fun _ hy => probe_H σ v r a hy) _).trans
    (chain_lin (h.da σ v).fixed (Pixel.lin_bundle.smul a.re) i)

lemma act_in₀ (a) :
    probe a (act (c.u₀.top t) (c.u₀' t) f z) =
      (a.re • (p).waveLow σ (v,0), probe a (act (c.mid t) (c.mid' t) f z)) := by
  refine (congrArg (probe a) (act_pair (differentiableAt_const 0) h.mid (c.low t) (c.mid' t) f)).trans ?_
  rw [probe_duo,act_const,Canvas.low,song,h.hp.low_solo σ r,probe_enc]

lemma probe_in₀ (a) :
    probe (a * -ii) (c.u₀.top t z *ᵥ f z) =
      (0,a.re • (p).mid r σ (v,0)) := by
  rw [c.u₀_top, ← Matrix.mulVec_mulVec,probe_in₂,song,Pixel.solo_play _ r,h.hp.M_play,probe_csmul,
    mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,mul_one,probe_enc]

lemma act_in₁ (a) :
    probe (a * -ii) (act (c.u₁.top t) (c.u₁' t) f z) =
      ((0,a.re • (p).mid r σ (v,0)),
        long3 (p).ξ (probe a (act (c.high t) 0 f z)) + a.re • Pixel.along (c.gradA σ v t z)) := by
  refine (congrArg (probe _) (act_pair (differentiableAt_const 0) h.highest
    (c.u₀.top t) (c.highest' t) f)).trans ?_
  rw [probe_duo,act_const,h.probe_in₀,h.act_top]

omit [LiftAPI] [FeedbackAPI] in
lemma dP : DifferentiableAt ℝ (c.rowP r d t 0) z := diff_mm h.c₀ h.u₀

omit [LiftAPI] [FeedbackAPI] in
lemma dR : DifferentiableAt ℝ (c.rowR r d t 0) z := diff_mm h.c₁ h.u₁

omit [FeedbackAPI] in
lemma actP (a) :
    probe a (act (c.rowP r d t 0) (c.p' r d t) f z) =
      (p).b.port₀ r (c.dataD t z.1) 0 (probe a (act (c.u₀.top t) (c.u₀' t) f z)) := by
  unfold rowP chain p'
  have e : c.c₀ r d t 0 z = (p).b.row₀ r (c.dataD t z.1) 0 :=
    congrArg ((p).b.row₀ r (c.dataD t z.1)) (tilt_zero h.pos)
  rw [act_comp h.c₀ h.u₀ (h.dsong σ v).fixed,act_position h.c₀ (fun _ => rfl),add_zero,e,
    Backdrop.row₀,probe_mtx ((p).b.lin_port₀ _ _ h.law)]

variable [MaxwellAPI]

omit [FeedbackAPI] in
lemma actR (a) :
    probe a (act (c.rowR r d t 0) (c.r' r d t) f z) =
      (p).b.port₁ r (c.dataD t z.1) 0 (probe a (act (c.u₁.top t) (c.u₁' t) f z)) := by
  unfold rowR chain r'
  have e : c.c₁ r d t 0 z = (p).b.row₁ r (c.dataD t z.1) 0 :=
    congrArg ((p).b.row₁ r (c.dataD t z.1)) (tilt_zero h.pos)
  rw [act_comp h.c₁ h.u₁ (h.dsong σ v).fixed,act_position h.c₁ (fun _ => rfl),add_zero,e,
    Backdrop.row₁,probe_mtx ((p).b.lin_port₁ _ _ h.law)]

omit [MaxwellAPI] in
lemma act_left :
    ear *ᵥ act (c.wingP r d t) (c.wingP' r d t) f z =
    ear *ᵥ (p).V₁ *ᵥ act (c.rowP r d t 0) (c.p' r d t) f z := by
  unfold wingP chain wingP'
  rw [act_comp h.v₁ h.dP (h.dsong σ v).fixed,Matrix.mulVec_add,
    act_mute h.v₁ (diff_mv h.dP (h.dsong σ v).fixed),add_zero]
  · rfl
  · refine .of_forall fun y => h.near.mono fun x hx => ?_
    rw [c.P_eq d h.law,tilt_zero h.pos,Backdrop.leanBy_zero]
    exact (hx.first_solo (c.pixel t y) σ _ h.law v).trans (hx.first_solo (p) σ _ h.law v).symm

lemma act_right :
    ear *ᵥ act (c.wingR r d t) (c.wingR' r d t) f z =
    ear *ᵥ (p).V₀ *ᵥ act (c.rowR r d t 0) (c.r' r d t) f z := by
  unfold wingR chain wingR'
  rw [act_comp h.v₀ h.dR (h.dsong σ v).fixed,Matrix.mulVec_add,
    act_mute h.v₀ (diff_mv h.dR (h.dsong σ v).fixed),add_zero]
  · rfl
  · refine .of_forall fun y => h.near.mono fun x hx => ?_
    rw [c.R_eq d h.law,tilt_zero h.pos,Backdrop.leanBy_zero]
    exact congrArg _ (hx.second_solo (c.pixel t y) σ r _ v)

lemma act_song :
    ear *ᵥ act ((c.system r d).G t 0) (c.sublead r d t) f z =
    enc (-(p).covariant σ v (join 0 (c.gradA σ v t z)), (0:V 4)) := by
  have d₁ : DifferentiableAt ℝ (c.wingP r d t) z := diff_mm h.v₁ h.dP
  have d₂ : DifferentiableAt ℝ (c.wingR r d t) z := diff_mm h.v₀ h.dR
  unfold sublead
  rw [wings, act_add d₁ d₂,Matrix.mulVec_add,h.act_left,h.act_right, ← Matrix.mulVec_add]
  refine probe_ext fun a => ?_
  rw [h.hp.probe_solve σ h.law,h.actP,h.actR,h.act_in₀,h.act_in₁,probe_enc]
  exact Pixel.echo_next σ h.law h.hp _ _ _ _ (h.act_mid σ v a)
    (congrArg HiSp.a (h.act_high σ v a))

end Canvas.Point

/-! ## The temporal derivative and phase jet -/

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (φ : ℝ → PS 3 → ℝ) (t : ℝ) (z : PS 3)

def tiltFreq := fun i => px i (φ t) z

def staff (s : V 4) :=
  (s 0, sp s, z.2 + (s 0 - t) • tiltFreq φ t z)

def lineOf (a : ℝ → PS 3 → X) (s) := a (staff φ t z s).1 (staff φ t z s).2

def jetOf (a : ℝ → PS 3 → X) :=
  join (phaseDt φ a t z) (fun i => px i (a t) z)

lemma base_staff : staff φ t z (tx t z.1) = (t,z) := by simp [staff]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma line_here (a : ℝ → PS 3 → X) : lineOf φ t z a (tx t z.1) = a t z := by
  rw [lineOf,base_staff]

lemma staff_has (x) :
    DifferentiableAt ℝ (staff φ t z) x ∧
    ∀ v, fderiv ℝ (staff φ t z) x v = (v 0,sp v,v 0 • tiltFreq φ t z) := by
  have h := (txCLE 3).symm.hasFDerivAt (x := x)
  have d := h.fst.prodMk (h.snd.prodMk
    (((h.fst.sub_const t).smul_const (tiltFreq φ t z)).const_add z.2))
  exact ⟨d.differentiableAt, fun v => DFunLike.congr_fun d.fderiv v⟩

def direct (a : ℝ → PS 3 → X) (t : ℝ) (z : PS 3) :=
  fderiv ℝ (fun y => a y.1 y.2) (t,z)

namespace Joint

variable {t z} {a : ℝ → PS 3 → X} (da : Joint a t z)
include da

lemma tick : deriv (fun s => a s z) t = direct a t z (1,0) :=
  DFunLike.congr_fun (da.hasFDerivAt.comp t (f := fun s => (s,z))
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const z t))).fderiv 1

lemma partials (v) : fderiv ℝ (a t) z v = direct a t z (0,v) :=
  DFunLike.congr_fun (da.hasFDerivAt.comp z (f := fun y => (t,y))
    ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))).fderiv v

lemma tick' : phaseDt φ a t z = direct a t z (1,0,tiltFreq φ t z) := by
  simp only [phaseDt,pξ,da.tick,da.partials, ← map_smul, ← map_sum, ← map_add]
  apply congrArg
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum]
  · simp [Prod.fst_sum,Prod.snd_sum]
  · funext i
    simp [Pi.single_apply, tiltFreq,Prod.snd_sum]

lemma phase_lin [FiniteDimensional ℝ X] {g : X → Y} (hg : Lin g) :
    phaseDt φ (fun s y => g (a s y)) t z = g (phaseDt φ a t z) := by
  rw [(da.through (hg.cd cd_self)).tick',da.tick']
  exact chain_cl hg.cl da _

lemma at_base :
    DifferentiableAt ℝ (fun y => a y.1 y.2) (staff φ t z (tx t z.1)) :=
  (base_staff φ t z).symm ▸ da

lemma on_line : DifferentiableAt ℝ (lineOf φ t z a) (tx t z.1) :=
  (da.at_base φ).comp _ (staff_has φ t z _).1

lemma parts_line : parts (lineOf φ t z a) (tx t z.1) = jetOf φ t z a := by
  funext i
  have d := ((da.at_base φ).hasFDerivAt.comp _ (staff_has φ t z _).1.hasFDerivAt).fderiv
  refine (DFunLike.congr_fun d (Pi.single i 1)).trans ?_
  rw [base_staff, ContinuousLinearMap.comp_apply,(staff_has φ t z _).2]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Pi.single_eq_same,one_smul,show sp (Pi.single 0 1 : V 4) = 0 by
      funext j; simp [sp]]
    exact (da.tick' φ).symm
  · rw [show (Pi.single i.succ 1 : V 4) 0 = 0 by simp,
        show sp (Pi.single i.succ 1 : V 4) = Pi.single i 1 by
          funext j; simp [sp, Pi.single_apply],zero_smul]
    fin_cases i <;> exact (da.partials _).symm
end Joint
end

lemma jet_closed {φ : ℝ → PS 3 → ℝ} {t z} (dφ : Joint φ t z) :
    d₁ (jetOf φ t z (fun s y => tx (φ s y) y.2)) = 0 := by
  let L := txCLE 3
  let h := fun s (y : PS 3) => tx (φ s y) y.2
  have d := L.hasFDerivAt.comp (t,z) (dφ.hasFDerivAt.prodMk
    (hasFDerivAt_snd.comp (t,z) hasFDerivAt_snd))
  have dh : Joint h t z := d.differentiableAt
  have val (v) : direct h t z v = tx (direct φ t z v) v.2.2 :=
    DFunLike.congr_fun d.fderiv v
  have spatial (i) : px i (h t) z = tx (tiltFreq φ t z i) 0 := by
    rw [tiltFreq,px,dh.partials,val,px,dφ.partials]
  change d₁ (jetOf φ t z h) = 0
  rw [jetOf,dh.tick',val,funext spatial]
  have close (b : ℝ) (g : V 3) : d₁ (join (tx b g) (fun i => tx (g i) 0)) = 0 := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i <;> exact sub_self _
    · fin_cases i <;> exact sub_self _
  exact close _ _

/-! ## Left transport -/

namespace Pixel
variable [FeedbackAPI] (p q : Pixel) (σ : Bool)

def earA (a : Frm LorAlg) : CV Voice := enc (p.left σ (tail a),(0:V 4))

lemma lin_earA : Lin (p.earA σ) :=
  lin_enc.comp (((p.lin_left σ).comp (show Lin tail from
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩)).pair lin_zero)

lemma hear_solo {r : Reply} (hr : r.Law) (v) :
    p.listen r σ *ᵥ q.solo σ v = p.earA σ (q.a σ v) := by
  rw [solo,lifted]
  refine probe_ext fun c => ?_
  rw [p.probe_listen _ hr,earA,probe_enc]
  simp only [listenR,shade,probe_add,probe_smul,probe_csmul,probe_enc,mul_assoc,
    neg_mul,Complex.I_mul_I,neg_neg,mul_one]
  refine Prod.ext ?_ ?_
  · change p.left σ (_ • _ • (0:MaxA) + c.re • tail (q.a σ v)) = c.re • _
    rw [smul_zero,smul_zero,zero_add,(p.lin_left σ).map_smul]
  · change p.listenAux r σ (_ • (_ • _ • 0 + _ • 0)) (_ • _ • 0 + _ • 0) = c.re • (0:V 4)
    simp only [smul_zero, add_zero]
    exact (p.lin_listenAux σ hr).zero

lemma Ok.covariant_join [MaxwellAPI] {p} (hp : Ok p) (v d a) :
    p.covariant σ v (join a d) =
      p.left σ (tail a) + p.covariant σ v (join 0 d) := by
  have e : d₁ (join a d) = (tail a,0) + d₁ (join 0 d) := by vring
  rw [covariant,e,add_assoc,(p.lin_screenRead σ).map_add]
  rw [screenRead,show p.b.e = colegs p.m from rfl, EA_hWedge hp.frame]
  rfl

end Pixel

namespace Canvas
variable (c : Canvas) (r : Reply) (d : ℝ) (σ : Bool) (t : ℝ) (z : PS 3)

def rateA (v) :=
  (c.pixel t z).covariant σ v
    (jetOf (c.phase σ) t z (c.noteA σ v))

def event (v) :=
  phaseDt (c.phase σ) (c.song σ v) t z -
    act ((c.system r d).G t 0) (c.sublead r d t) (c.song σ v t) z

end Canvas

namespace Canvas.Point

variable {r : Reply} {c : Canvas} {d t : ℝ} {z : PS 3}
  (h : Point r c d t z) (σ : Bool) (v : Pol)
local notation "p" => c.pixel t z
local notation "φ" => c.phase σ
local notation "ear" => Pixel.listen (c.pixel t z) r σ
include h
variable [FeedbackAPI] [LiftAPI]

lemma hear_t :
    ear *ᵥ phaseDt φ (c.song σ v) t z =
    (p).earA σ (phaseDt φ (c.noteA σ v) t z) := by
  rw [← (h.dsong σ v).phase_lin φ (bi_apply.right _),
    ← (h.da σ v).phase_lin φ ((p).lin_earA σ)]
  simp only [song,noteA,(p).hear_solo _ σ h.law]

variable [MaxwellAPI]

lemma hear_event :
    ear *ᵥ c.event r d σ t z v = enc (c.rateA σ t z v,(0:V 4)) := by
  rw [event,Matrix.mulVec_sub,h.act_song,h.hear_t,Pixel.earA,sub_eq_add_neg, ← enc_neg,
    ← enc_add,Prod.neg_mk,Prod.mk_add_mk,neg_neg,neg_zero,add_zero, rateA, jetOf,
    ← h.hp.ok.covariant_join]
  rfl

lemma project_event :
    (c.system r d).wave σ t 0 z *ᵥ c.event r d σ t z v =
    c.song σ (c.rateA σ t z v) t z := by
  rw [Canvas.wave_base h.hp h.law h.pos,Pixel.wave,← Matrix.mulVec_mulVec,h.hear_event,
    song,Pixel.solo_play _ r]

end Canvas.Point

/-! ## Transport in the effective coframe -/

def gamma (A : Frm TAlg) := fun i => (A i).γ

lemma op_eq {A : Frm TAlg} (h : ∀ i, (A i).lam = 0) (a : Frm LorAlg) :
    w11 TAlg.op A a = w11 LorAlg.br (gamma A) a := by
  simp only [w11,TAlg.op,h,zero_smul,sub_zero,gamma]

lemma br_leg {A : Frm TAlg} (h : ∀ i, (A i).lam = 0) (i j) :
    ((A i).br (A j)).e = (A i).γ.act (A j).e - (A j).γ.act (A i).e := by
  simp only [TAlg.br,h,zero_smul,add_zero,sub_zero,TAlg.e]

lemma tor_F {A : Frm TAlg} (h : ∀ i, (A i).lam = 0)
    (I₀ : Tcr) (r) (d : Frm (Frm TAlg)) :
    map₂ TAlg.e (resF I₀ A r (d₁ d)) =
    d₁ (fun i => legs (d i)) + w11 LorAlg.act (gamma A) (legs A) := by
  have e (i j) (M : LorAlg) :
      (d i j - d j i + (A i).br (A j) - insertJ I₀ M).e =
      (legs (d i) j - legs (d j) i) +
        ((gamma A i).act (legs A j) - (gamma A j).act (legs A i)) := by
    change (d i j - d j i).e + ((A i).br (A j)).e - 0 = _
    rw [sub_zero,br_leg h]
    rfl
  refine Prod.ext (funext fun i => e 0 i.succ _) (funext fun i => ?_)
  fin_cases i <;> exact e _ _ _

lemma Canvas.Effective.torsion {r c x} (h : Canvas.Effective (r := r) c x)
    (dc : DifferentiableAt ℝ c.base x) :
    d₁ (parts (fun y => (c.base y).e) x) + w11 LorAlg.act (gamma (c.base x).U) (c.base x).e = 0 := by
  have hU : Lin Backdrop.U := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have dU : DifferentiableAt ℝ (fun y => (c.base y).U) x :=
    hU.cl.differentiableAt.comp x dc
  have e : parts (fun y => (c.base y).e) x =
      fun i => legs (parts (fun y => (c.base y).U) x i) :=
    funext fun i => chain_cl (show Lin legs from ⟨fun _ _ => rfl,fun _ _ => rfl⟩).cl dU _
  rw [e]
  unfold Backdrop.e
  rw [← tor_F (A := (c.base x).U) h.scale (c.bg x).I (c.bg x).r]
  have hf : resF (c.bg x).I (c.base x).U (c.bg x).r
      (d₁ (parts (fun y => (c.base y).U) x)) = 0 := congrArg Res.F h.splitEq
  rw [hf]; rfl

namespace Canvas.Point
open SmoothBranching.Extensions

variable {r : Reply} {c : Canvas} {d t : ℝ} {z : PS 3}
  (h : Point r c d t z) (σ : Bool)
local notation "p" => c.pixel t z
local notation "φ" => c.phase σ
local notation "x₀" => tx t (Prod.fst z)
local notation "line" => lineOf (c.phase σ) t z

local notation "cp" => lineOf (c.phase σ) t z c.pixel

lemma here : cp x₀ = p := line_here ..

include h

lemma along : ∀ᶠ x in 𝓝 x₀, (cp x).Valid :=
  ((staff_has φ t z x₀).1.continuousAt.snd.snd.eventually_ne (by
    rw [base_staff]; exact h.ne)).mono fun _ => h.valid _ _

lemma dφ : Joint φ t z :=
  h.joint.through (Pixel.cd_φ cd_self h.hp.ok σ)

lemma closed :
    d₁ (parts (fun x => Wave.freq (cp x).m ((cp x).t σ) ((cp x).n σ)) x₀) = 0 := by
  let k := fun s y => (c.pixel s y).k σ
  have e : (fun x => Wave.freq (cp x).m ((cp x).t σ) ((cp x).n σ)) =ᶠ[𝓝 x₀] line k :=
    (h.along σ).mono fun _ hp => hp.ok.freq σ
  have dk : Joint k t z := h.joint.through (Pixel.cd_k cd_self h.hp.ok σ)
  have ek : k = fun s y => tx (φ s y) y.2 :=
    funext fun _ => funext fun _ => root_tx ..
  have he : parts _ x₀ = parts (line k) x₀ :=
    funext fun _ => DFunLike.congr_fun e.fderiv_eq _
  rw [he,dk.parts_line,ek]
  exact jet_closed (h.dφ σ)

lemma dflux : Joint (c.flux σ) t z :=
  h.joint.through ((Pixel.lin_m.cd cd_self).matrix_det.smul (cd_raised σ
    (Pixel.lin_m.cd cd_self) (Pixel.lin_ξ.cd cd_self) h.hp.ok.frame h.hp.ok.ne))

lemma div_line :
    let g := fun x => (cp x).m.det • ray (cp x).m ((cp x).t σ) ((cp x).n σ)
    d₃ (parts g x₀) / (2 * g x₀ 0) = c.expansion σ t z / 2 := by
  intro g
  have e : g =ᶠ[𝓝 x₀] line (c.flux σ) :=
    (h.along σ).mono fun _ hp => congrArg (_ • ·) (ray_eq hp.ok.frame hp.ok.ne)
  have he : parts g x₀ = parts (line (c.flux σ)) x₀ :=
    funext fun _ => DFunLike.congr_fun e.fderiv_eq _
  rw [e.eq_of_nhds, line_here, he, (h.dflux σ).parts_line,mul_comm, ← div_div,
    expansion,d₃,jetOf,Fin.sum_univ_three]
  simp only [sum4,add_assoc]
  rfl

omit h in
lemma line_colegs (x) : colegs (cp x).m = (c.base x).e := by
  change (c.base (tx (x 0) (sp x))).e = _
  rw [tx_sp]

lemma rate_eq [LiftAPI] [InteractionAPI] (dc : DifferentiableAt ℝ c.base x₀)
    (he : c.Effective r.resp x₀)
    {v : Pol} (hv : (p).pol σ v = v) :
    dotPol v (c.rateA σ t z v) = dotPol v v * (c.expansion σ t z / 2) := by
  have hp := h.hp
  have ht := InteractionAPI.transport
    (m := fun x => (cp x).m) (t := fun x => (cp x).t σ) (n := fun x => (cp x).n σ)
    (γ := gamma (p).b.U)
    ((h.joint.through (Pixel.lin_m.cd cd_self)).on_line φ)
    ((h.joint.through (Pixel.cd_t cd_self hp.ok σ)).on_line φ)
    ((h.joint.through (Pixel.cd_n cd_self hp.ok σ)).on_line φ)
    (by rw [here]; exact hp.adapt) (by rw [here]; exact hp.ok.size σ)
    ((h.along σ).mono fun _ hh => hh.ok.normal σ)
    (h.closed σ) (by simp only [line_colegs]; exact he.torsion dc)
    (v := v) (by rw [here]; exact hv)
  have e : (fun x => waveA (cp x).m ((cp x).t σ) ((cp x).n σ) v) = line (c.noteA σ v) := rfl
  rw [e] at ht
  have ht' := ht.trans (congrArg (_ * ·) (h.div_line σ))
  rw [here,line_here,(h.da σ v).parts_line,← op_eq (A := (p).b.U) he.scale] at ht'
  exact ht'

end Canvas.Point

/-! ## Polarize the symmetric part on TT -/

def flatPol (v : Pol) : Arr PolIndex := fun i => v i.1 i.2

lemma flat_add (v w) : flatPol (v+w) = flatPol v + flatPol w :=
  funext fun _ => Complex.ofReal_add ..

lemma flat_unit (j) : flatPol (polUnit j) = Pi.single j 1 := by
  funext i; by_cases e : i = j <;> simp [flatPol,polUnit,e]

lemma pol_sum (v : Pol) : ∑ j, v j.1 j.2 • polUnit j = v := by
  funext i k
  simp [Finset.sum_apply,polUnit]

section
variable {ι : Type}

lemma mul_flat [Fintype ι] {g : Pol → Arr ι} (hg : Lin g) (L : Matrix ι PolIndex ℂ)
    (hL : ∀ j, L.col j = g (polUnit j)) (v) :
    L *ᵥ flatPol v = g v := by
  have e : g v = ∑ j, v j.1 j.2 • g (polUnit j) := by
    change hg.cl v = ∑ j, v j.1 j.2 • hg.cl (polUnit j)
    simp only [← map_smul,← map_sum,pol_sum]
  funext i; rw [e,Matrix.mulVec,dotProduct,Finset.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← hL,Pi.smul_apply,Complex.real_smul,mul_comm]; rfl

def columns (f : Pol → Pol) : Matrix PolIndex PolIndex ℂ :=
  Matrix.of (fun i j => flatPol (f (polUnit j)) i)

lemma through_cols (V W : Matrix ι PolIndex ℂ) (f)
    (h : ∀ j, V *ᵥ flatPol (f (polUnit j)) = W.col j) :
    V * columns f = W :=
  Matrix.ext fun i j => congrFun (h j) i

lemma cols_entry (f) (i j) : columns f i j = dotPol (polUnit i) (f (polUnit j)) := by
  rw [dotPol_unit]; rfl

lemma add_dotPol (x y z w) :
    dotPol (x+y) (z+w) = dotPol x z + dotPol y w + dotPol x w + dotPol y z := by vring

lemma screen_sym (P T : Pol → Pol) (r : ℝ)
    (hP : Lin P) (idem : ∀ v, P (P v) = P v)
    (sym : ∀ v w, dotPol (P v) w = dotPol v (P w))
    (add : ∀ v w, T (v+w) = T v + T w)
    (eq : ∀ v, P v = v → dotPol v (T v) = dotPol v v * (r/2)) (v w) :
    dotPol v (P (T (P w))) + dotPol w (P (T (P v))) = r * dotPol v (P w) := by
  rw [← sym,← sym]
  have h := eq (P v + P w) (by rw [hP.map_add,idem,idem])
  rw [add,add_dotPol, add_dotPol,
    eq (P v) (idem _),eq (P w) (idem _),dotPol_flip (P w) (P v)] at h
  rw [show dotPol v (P w) = dotPol (P v) (P w) by rw [sym,idem]]
  linear_combination h

lemma pair_sym (L V : Matrix ι PolIndex ℂ) (P T : Pol → Pol) (r : ℝ)
    (hP : Lin P) (idem : ∀ v, P (P v) = P v)
    (sym : ∀ v w, dotPol (P v) w = dotPol v (P w))
    (add : ∀ v w, T (v+w) = T v + T w)
    (eq : ∀ v, P v = v → dotPol v (T v) = dotPol v v * (r/2))
    (lp : ∀ v, L *ᵥ flatPol (P v) = L *ᵥ flatPol v)
    (vl : ∀ v, V *ᵥ flatPol v = L *ᵥ flatPol (T v)) :
    V * Lᴴ + L * Vᴴ = r • (L * Lᴴ) := by
  let A := columns fun v => P (T (P v))
  let B := columns P
  have bSym : Bᴴ = B := by
    refine Matrix.ext fun i j => ?_
    unfold B
    rw [Matrix.conjTranspose_apply,cols_entry,cols_entry, ← sym (polUnit i),
      dotPol_flip (polUnit j),Complex.star_def,Complex.conj_ofReal]
  have aSym : A + Aᴴ = r • B := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,A,B,
      cols_entry,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_add,
      screen_sym P T r hP idem sym add eq,Complex.real_smul,Complex.ofReal_mul]
  have LB : L * B = L :=
    through_cols _ _ _ fun _ => by rw [lp, flat_unit, Matrix.mulVec_single_one]
  have BL : B * Lᴴ = Lᴴ := by rw [← bSym, ← Matrix.conjTranspose_mul,LB]
  have VB : V * B = L * A :=
    through_cols _ _ _ fun _ => by rw [vl,← lp]; rfl
  have vl' : V * Lᴴ = L * (A * Lᴴ) := by
    rw [← Matrix.mul_assoc, ← VB,Matrix.mul_assoc,BL]
  have lv' : L * Vᴴ = L * (Aᴴ * Lᴴ) := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      using congrArg Matrix.conjTranspose vl'
  rw [vl', lv', ← Matrix.mul_add, ← Matrix.add_mul,aSym,Matrix.smul_mul, BL,Matrix.mul_smul]

end

lemma wkb_vec {ι κ : Type} [Fintype ι] [Fintype κ]
    (φ) (G h : ℝ → MSym 3 ι ι) {a : ℝ → MSym 3 κ ι} {t z}
    (da : Joint a t z) (v : Arr κ) :
    wkb φ G h a t z *ᵥ v = phaseDt φ (fun s y => a s y *ᵥ v) t z -
      act (G t) (h t) (fun y => a t y *ᵥ v) z := by
  simp only [wkb,act,da.phase_lin φ (bi_apply.left v),
    chain_lin da.fixed (bi_apply.left v), Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.sum_mulVec, Matrix.mulVec_mulVec,sub_add_eq_sub_sub]

namespace Canvas
variable [LiftAPI] (c : Canvas) (r : Reply) (d : ℝ) (σ : Bool)

lemma lift_flat (v t z) : c.lift σ t z *ᵥ flatPol v = c.song σ v t z :=
  mul_flat (lin_lifted _ _ _ _ _) _ (fun _ => rfl) v

end Canvas

namespace Pixel
variable (p : Pixel) (σ : Bool)

def score := Lift p.m p.b.bg.I σ p.ξ (p.long σ)

lemma scale_score {r : ℝ} (hr : 0 < r) :
    (p.scale r).score σ = r • p.score σ :=
  Lift_scale _ _ _ _ _ hr

lemma Ok.cd_score [LiftAPI] {p} (h : Ok p) :
    ContDiffAt ℝ ∞ (fun q => q.score σ) p :=
  cd_Lift σ (lin_m.cd cd_self) (lin_I.cd cd_self) (lin_ξ.cd cd_self)
    ((lin_long σ).cd cd_self) h.frame h.ne

end Pixel

namespace Canvas

variable [LiftAPI]

lemma Valid.hom_lift {r : Response} {c : Hy Canvas}
    (h : Valid r c) (σ) : HomGood 1 (c.lift σ) :=
  h.hom_of_pixel _ (fun p => p.score σ)
    (fun _ hp => hp.ok.cd_score σ)
    (fun _ _ hr => by rw [Pixel.scale_score _ _ hr,Real.rpow_one])

namespace Point

variable {r : Reply} {c : Canvas} {d t : ℝ} {z : PS 3}
  (h : Point r c d t z) (σ : Bool)
local notation "p" => c.pixel t z
local notation "W" => wkb (c.phase σ) (fun s => Sys.G (c.system r d) s 0)
  (c.sublead r d) (c.lift σ) t z
include h

lemma dlift : Joint (c.lift σ) t z := h.joint.through (h.hp.ok.cd_score σ)

lemma wkb_flat (v) : W *ᵥ flatPol v = c.event r d σ t z v := by
  simp only [wkb_vec _ _ _ (h.dlift σ), c.lift_flat,event]

variable [MaxwellAPI] [FeedbackAPI]

lemma rate_add (v w) :
    c.rateA σ t z (v+w) = c.rateA σ t z v + c.rateA σ t z w := by
  have e : c.event r d σ t z (v+w) = c.event r d σ t z v + c.event r d σ t z w := by
    rw [← h.wkb_flat,flat_add,Matrix.mulVec_add,h.wkb_flat,h.wkb_flat]
  have f := congrArg ((p).listen r σ *ᵥ ·) e
  rw [Matrix.mulVec_add,h.hear_event,h.hear_event,h.hear_event,← enc_add] at f
  exact congrArg Prod.fst (enc_injective f)

lemma law_pair [InteractionAPI] (dc : DifferentiableAt ℝ c.base (tx t z.1))
    (he : c.Effective r.resp (tx t z.1)) :
    let a := c.lift σ t z
    let v := (c.system r d).wave σ t 0 z * W
    v * aᴴ + a * vᴴ = c.expansion σ t z • (a * aᴴ) := by
  apply pair_sym _ _ ((p).pol σ) (c.rateA σ t z) _
    (lin_polAt ..) (polAt_idem h.hp.ok.frame h.hp.ne) (LiftAPI.dotPol_tt _)
    (h.rate_add σ) (fun _ => h.rate_eq σ dc he)
  · intro v; rw [lift_flat,lift_flat]; exact lifted_pol h.hp.ok.frame h.hp.ne _
  · intro v; rw [← Matrix.mulVec_mulVec,h.wkb_flat,h.project_event,lift_flat]

end Point
end Canvas

/-! ## Compiler -/

variable [LiftAPI] [MaxwellAPI] [FeedbackAPI] [InteractionAPI] [QTAPI]

lemma Checked.waves {r : Reply} {c : Hy Canvas} {d : Hy ℝ} (h : Checked r c d) :
    WaveTest c (c.system r d) where
  phase := h.phase.mono fun e σ t z _ => congrFun (e σ t) z
  lift_good := h.ok.hom_lift
  lift := h.test.mono fun e σ t z hn => (e t z.1).lift h.law σ hn
  mean := h.test.mono fun e σ t z hn => (e t z.1).mean h.law σ hn
  source := .of_forall fun _ => rfl
  wkb := by
    refine ⟨c.sublead r d, h.expansion.next.cong_degree (sub_self _),
      fun t => (h.expansion.final_error t).cong_order (by norm_num),?_⟩
    filter_upwards [h.point,h.ok.base_cd 1,h.ok.effective] with _ hp cd he σ t ht z hn
    exact (hp t z hn).law_pair σ (cd.contDiffAt.differentiableAt (by simp)) (he _ ht)

theorem compiler [DivAPI] : CompilerAPI where
  compile hr hc := by
    obtain ⟨d,a⟩ := hc.aperture hr
    have h := Checked.mk hr hc a
    exact ⟨_,h.good,h.image,h.waves⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.F.compiler

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
