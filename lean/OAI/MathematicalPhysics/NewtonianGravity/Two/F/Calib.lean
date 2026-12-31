module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Panel
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Setup.Seed

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGrade
import OAI.MathematicalPhysics.NewtonianGravity.UltraTaylor
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Prepare
import OAI.MathematicalPhysics.NewtonianGravity.Two.Path
import OAI.MathematicalPhysics.NewtonianGravity.UMonad
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

noncomputable section

open Ul

section

open Board
open scoped Pair Gauge Close

variable [World]

/-- East ignores the knobs. -/
def Edge.Ignores (E : Edge) : Prop :=
  ∀ {x y : Ul Board}, x.snd = y.snd → E.east x = E.east y

/-- The seed, in panel form. The s and t tangents are in
adapted form and we have the phase triggers and density
variations. The left normal matrix is identity. -/
structure Panel.Kernel (S : Panel) (T : Setup) (c : Clock) : Prop where
  valid : S.Valid ⊥ (origin c) .exit
  wet {y} : y ≈⟦⊥⟧ origin c → S.Wet T y
  mat : S.left.mat = fun _ => 1
  left : ∃ a : Pair, ‖a‖ < T.r ∧ S.left.east (origin c) = std a
  right : ∃ b : Pair, ‖b‖ < T.r ∧ S.right.east (origin c) = std b
  along : ∃ a : Pair, a ≠ 0 ∧ S.left.along (origin c) = std a
  across : ∃ b : Pair, b ≠ 0 ∧ S.right.across (origin c) = std b
  first : S.left.Trigger c Pair.e₂
  second : S.right.Trigger c Pair.e₁
  simple : S.left.D c es ≍⟦⊥⟧ 1
  other : S.left.D c et = 0 ∨ S.left.D c et ≍⟦⊥⟧ 1
  knobs_left : S.left.Ignores
  knobs_right : S.right.Ignores

end

/-! ## Getting the kernel -/

namespace Kernel

open Filter Setup.Seed
open scoped Topology ContDiff Gauge Pair PortCache FastNormed

variable {T : Setup} {x y : Input → Dock} {p : Input}

/-! ### Normal block and area (standard setting) -/

def n : Dock →L[ℝ] Pair := .comp (.snd ℝ Pair Pair) (.fst ..)

def ofN (a : Pair) : Dock := ((0, a), 0)

def inc : Pair →L[ℝ] Input := ContinuousLinearMap.prod 0
  (.prod (.prod 0 (.id ℝ _)) 0)

def block (x : Input → Dock) (p : Input) : Pair.End :=
  n.comp ((fderiv ℝ x p).comp inc)

lemma block_cd (hx : ContDiffAt ℝ ∞ x p) : ContDiffAt ℝ ∞ (block x) p :=
  contDiffAt_const.clm_comp ((hx.fderiv_right (by simp)).clm_comp contDiffAt_const)

/-- Reflection separates the differential. -/
structure Split (x : Input → Dock) (p : Input) (A : Pair.End) : Prop where
  plane : n (x p) = 0
  push (v : Input) : n (fderiv ℝ x p v) = A (n v.2)
  pure (v : Pair) : fderiv ℝ x p (inc v) = ofN (A v)

def ref : Input →L[ℝ] Input := .prodMap (.id ℝ ℝ) (Port.equator 3)

lemma ref_eq {v : Input} (hv : n v.2 = 0) : ref v = v :=
  Prod.ext rfl (Port.equator_self hv)

lemma zero {z : Dock} (h : z = Port.equator 3 z) : n z = 0 :=
  self_eq_neg.mp (congrArg n h)

lemma pure {z : Dock} (h : -z = Port.equator 3 z) : z = ofN (n z) :=
  Prod.ext (Prod.ext (self_eq_neg.mp (congrArg (fun p => p.1.1) h.symm)) rfl)
    (self_eq_neg.mp (congrArg Prod.snd h.symm))

lemma split (hp : n p.2 = 0) (dx : DifferentiableAt ℝ x p)
    (hx : ∀ᶠ q in 𝓝 p, x (ref q) = Port.equator 3 (x q)) :
    Split x p (block x p) := by
  have hp' := ref_eq hp
  have H : HasFDerivAt x (fderiv ℝ x p) (ref p) := hp'.symm ▸ dx.hasFDerivAt
  have eq (v) : fderiv ℝ x p (ref v) = Port.equator 3 (fderiv ℝ x p v) :=
    DFunLike.congr_fun ((H.comp p ref.hasFDerivAt).unique
      (((Port.equator 3).hasFDerivAt.comp p dx.hasFDerivAt).congr_of_eventuallyEq hx)) v
  constructor
  · exact zero (by simpa only [hp'] using hx.self_of_nhds)
  · intro v
    have h := eq (v - inc (n v.2))
    rw [ref_eq] at h
    · have e := zero h
      rw [map_sub, map_sub, sub_eq_zero] at e
      exact e
    · rw [Prod.snd_sub, map_sub]; exact sub_self _
  · intro v
    have h := eq (inc v)
    have neg : ref (inc v) = -inc v :=
      Prod.ext (neg_zero.symm)
        (Prod.ext (Prod.ext (neg_zero.symm) rfl) neg_zero.symm)
    rw [neg, map_neg] at h
    exact pure h

lemma block_one (dx : DifferentiableAt ℝ x p) (hx : ∀ᶠ q in 𝓝 p, n (x q) = n q.2) :
    block x p = 1 := by
  let L : Input →L[ℝ] Pair := n.comp (.snd ℝ ℝ Dock)
  exact DFunLike.ext _ _ fun a =>
    DFunLike.congr_fun ((n.hasFDerivAt.comp p dx.hasFDerivAt).unique
      (L.hasFDerivAt.congr_of_eventuallyEq hx)) (inc a)

def Preserves (x y : Input → Dock) (p : Input) : Prop :=
  ∀ v w : Input, v.1 = 0 → w.1 = 0 →
    portForm 3 (fderiv ℝ x p v) (fderiv ℝ x p w) =
    portForm 3 (fderiv ℝ y p v) (fderiv ℝ y p w)

/-- Preservation of area, by freezing spin. -/
lemma preserves (h : Valid T x y) :
    ∀ᶠ p in 𝓝 base, Preserves x y p := by
  filter_upwards [h.path.eventually, h.src_cd, h.dst_cd] with p hp dx dy v w hv hw
  let e (a : Dock) : Input := (p.1, a)
  have ce : Continuous e := continuous_const.prodMk continuous_id
  have de := (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
  have hp' := hp.comp (show Tendsto e (𝓝 p.2) (𝓝 p) from ce.continuousAt)
    (.of_forall fun _ => ce.continuousAt)
  have dx' := (dx.differentiableAt (by simp)).hasFDerivAt.comp p.2 de
  have dy' := (dy.differentiableAt (by simp)).hasFDerivAt.comp p.2 de
  have ee := hp'.form (j := T.spin p.1) dx'.differentiableAt dy'.differentiableAt v.2 w.2
  erw [dx'.fderiv, dy'.fderiv] at ee
  rw [show v = (0, v.2) from Prod.ext hv rfl, show w = (0, w.2) from Prod.ext hw rfl]
  exact ee.symm

lemma form (a b) : portForm 3 (ofN a) (ofN b) = Pair.area a b := by
  rw [portForm, Symp.prodForm_apply, centerForm_three, Symp.prodForm_apply]
  simp [ofN]

lemma splits (h : Valid T x y) :
    ∀ᶠ p in 𝓝 base, n p.2 = 0 →
      Split x p 1 ∧ Split y p (block y p) ∧ (block y p).det = 1 := by
  filter_upwards [h.src_cd, h.dst_cd, h.src_reflect.eventually_nhds, h.dst_reflect.eventually_nhds,
    h.normal.eventually_nhds, preserves h] with p dx dy hx hy hn he hp
  have dx' := dx.differentiableAt (by simp)
  have sx := split hp dx' hx
  have sy := split hp (dy.differentiableAt (by simp)) hy
  rw [block_one dx' hn] at sx
  refine ⟨sx, sy, (Pair.preserves_iff _).mp fun a b => ?_⟩
  have e := he (inc a) (inc b) rfl rfl
  rw [sx.pure, sx.pure, sy.pure, sy.pure, form, form] at e
  exact e.symm

/-! ### Passage to the board -/

open Board hiding es et
open scoped Close

variable [World] {c : Clock} {b : Ul Board}

@[ultra] def arg (b : Ul Board) : Ul Input := b.snd

lemma arg_good (c : Clock) : Good ⊥ ⊤ arg (origin c) 1 :=
  (Good.id (origin_bound _)).snd

lemma arg_origin (c : Clock) : arg (origin c) = std base := by
  unfold arg origin
  transfer
  rfl

lemma arg_es : arg Board.es = std es := by unfold arg Board.es leafDir; transfer; rfl
lemma arg_et : arg Board.et = std et := by unfold arg Board.et leafDir; transfer; rfl

lemma near (hb : b ≈⟦⊥⟧ origin c) : arg b ≈⟦⊥⟧ std base := by
  rw [← arg_origin c]
  exact hb.nmap (arg_good _)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Input → E}

lemma good (c : Clock) (hf : ContDiffAt ℝ ∞ f base) :
    Good ⊥ ⊤ (fun b => std f (arg b)) (origin c) 1 :=
  Good.comp (by rw [arg_origin]; exact Good.std hf) (arg_good _) le_top

lemma push (hb : b ≈⟦⊥⟧ origin c) (hf : ContDiffAt ℝ ∞ f base) (v) :
    ud (fun b => std f (arg b)) b v = ud (std f) (arg b) (arg v) := by
  rw [ud_comp ((Good.std hf).shift (near hb)).oneCont ((arg_good _).shift hb).oneCont]
  have ha : ud arg b v = arg v :=
    (ud_snd UCont.id v).trans (by rw [ud_id]; rfl)
  rw [ha]

end

lemma standard {g : Gauge (Ul ℝ)} {a : ℝ} (ha : a ≠ 0) : std a ≍⟦g⟧ 1 := by
  have ha' : std a ≠ 0 := by transfer; exact ha
  trop [ha']

def edge (x : Input → Dock) (A : Input → Pair.End) : Edge where
  f b := std x (arg b)
  mat b := std A (arg b)

section
variable {A : Input → Pair.End} (dx : ContDiffAt ℝ ∞ x base)
include dx

lemma edge_ud (hb : b ≈⟦⊥⟧ origin c) (v) :
    ud (edge x A).f b v = ud (std x) (arg b) (arg v) := push hb dx v

variable {s : Bank}

lemma valid (c : Clock) (dA : ContDiffAt ℝ ∞ A base)
    (hc : ∀ {b}, b ≈⟦⊥⟧ origin c → ((edge x A).f b).snd.fst = s.clasp b)
    (hx : ∀ᶠ p in 𝓝 base, n p.2 = 0 → Split x p (A p) ∧ (A p).det = 1) :
    (edge x A).Valid ⊥ (origin c) s 1 where
  good := good c dx
  mat := good c dA
  clasp := hc
  normal hb hz :=
    { plane := by
        simp only [edge]
        transfer [lift_near (near hb) hx, hz]
        exact fun h z => (h z).1.plane
      push v := by
        rw [edge_ud dx hb]
        simp only [edge]
        transfer [lift_near (near hb) hx, hz]
        exact fun h z => (h z).1.push _ }
  det hb hz := by
    simp only [edge]
    transfer [lift_near (near hb) hx, hz]
    exact fun h z => (h z).2

variable (h : (edge x A).Valid ⊥ (origin c) s 1)
include h

lemma along :
    (edge x A).along (origin c) = std (fderiv ℝ x base es).1.1 := by
  rw [Edge.along, h.ud_east, edge_ud dx .nrefl, arg_origin, arg_es]
  transfer
  rfl

lemma across :
    (edge x A).across (origin c) = std (fderiv ℝ x base et).1.1 := by
  rw [Edge.across, h.ud_east, edge_ud dx .nrefl, arg_origin, arg_et]
  transfer
  rfl

lemma trigger {d : Pair} {e : Input} (he : arg (leafDir (std d)) = std e)
    (hz : (fderiv ℝ x base e).1.1 = 0) (hn : (fderiv ℝ x base e).2.2 ≠ 0) :
    (edge x A).Trigger c d where
  kernel := by
    rw [← pair_fst_snd (ud (edge x A).f (origin c) _).fst,
      (h.normal .nrefl (origin_bud _)).push,
      show bud (leafDir (std d)) = 0 from bud_plant .., uclm_zero_input,
      edge_ud dx .nrefl, arg_origin, he]
    transfer
    exact Prod.ext hz rfl
  phase := by
    have h' : (ud (edge x A).f (origin c) (leafDir (std d))).snd.snd =
        std (fderiv ℝ x base e).2.2 := by
      rw [edge_ud dx .nrefl, arg_origin, he]
      transfer
      rfl
    rw [h']
    exact standard hn

lemma jac (hb : b ≈⟦⊥⟧ origin c) :
    (edge x A).jac b = std (density x) (arg b) := by
  simp only [Edge.jac, Edge.along, Edge.across, (h.shift hb).ud_east,
    edge_ud dx hb, arg_es, arg_et]
  transfer
  rfl

lemma D {v : Ul Board} {e : Input} (he : arg v = std e) :
    (edge x A).D c v = std (fderiv ℝ (density x) base e) := by
  have df : ContDiffAt ℝ ∞ (density x) base := by
    have df := dx.fderiv_right (m := ∞) (by simp)
    exact (contDiffAt_const.clm_apply (df.clm_apply contDiffAt_const).fst.fst).clm_apply
      (df.clm_apply contDiffAt_const).fst.fst
  rw [Edge.D, ud_eq_of_monad c.small_bot h.jac.ucont.internal (good c df).ucont.internal
      (fun _ => jac dx h), push .nrefl df, arg_origin, he]
  transfer
  rfl

end

lemma east (x : Input → Dock) (A : Input → Pair.End) (c : Clock) :
    (edge x A).east (origin c) = std (x base).1.1 := by
  simp only [Edge.east, edge, arg_origin]
  transfer
  rfl

lemma ignores (x : Input → Dock) (A : Input → Pair.End) : (edge x A).Ignores := by
  intro b d h
  have e : arg b = arg d := h
  simp only [Edge.east, edge, e]

def panel (x y : Input → Dock) (δ : Input → Pair) : Panel where
  left := edge x (fun _ => 1)
  right := edge y (block y)
  fee := std (fun b : Board => δ b.2)

lemma valid_left (h : Valid T x y) (c : Clock) :
    (edge x (fun _ => 1)).Valid ⊥ (origin c) .entrance 1 := by
  refine valid h.src_cd.self_of_nhds c contDiffAt_const ?_
    ((splits h).mono fun _ hs hz => ⟨(hs hz).1, uone⟩)
  intro _ hb
  simp only [edge, Bank.clasp]
  transfer [lift_near (near hb) h.src_bind]
  exact id
where
  uone : (1 : Pair.End).det = 1 := (Pair.preserves_iff _).mp (fun _ _ => rfl)

lemma valid_right (h : Valid T x y) (c : Clock) :
    (edge y (block y)).Valid ⊥ (origin c) .exit 1 := by
  have dy := h.dst_cd.self_of_nhds
  refine valid dy c (block_cd dy) ?_ ((splits h).mono fun _ hs hz => (hs hz).2)
  intro _ hb
  simp only [edge, Bank.clasp]
  transfer [lift_near (near hb) h.dst_bind]
  exact id

lemma panel_valid (h : Valid T x y) (δ) (c : Clock) :
    (panel x y δ).Valid ⊥ (origin c) .exit where
  bound := origin_bound c
  left := valid_left h c
  right := valid_right h c
  area hb hv hw := by
    simp only [panel, edge_ud h.src_cd.self_of_nhds hb, edge_ud h.dst_cd.self_of_nhds hb]
    transfer [lift_near (near hb) (preserves h), hv.rsp, hw.rsp]
    exact fun h => h _ _

lemma wet {δ} (hb : b ≈⟦⊥⟧ origin c) (h : ∀ᶠ p in 𝓝 base, ContinuousAt δ p ∧
      PortHop T.main T.main T.m T.h (T.spin p.1) (x p) (y p) (δ p)) :
    (panel x y δ).Wet T b where
  wet := by
    simp only [panel, edge]
    transfer [lift_near (near hb) h]
    exact fun h => ⟨h.2.left, h.2.right, h.2.hop, h.2.time⟩
  cont := by
    refine ⟨⟨std (fun b : Board => δ b.2), rfl⟩, ?_⟩
    simp only [panel, pack_app]
    transfer [lift_near (near hb) h]
    exact fun h => h.1.comp continuous_snd.continuousAt

lemma kernel (h : T.Seed) (c : Clock) : ∃ S : Panel, S.Kernel T c := by
  obtain ⟨x, y, h⟩ := h
  obtain ⟨δ, hδ⟩ := h.path.fees
  have dx := h.src_cd.self_of_nhds
  have dy := h.dst_cd.self_of_nhds
  have vl := valid_left h c
  have vr := valid_right h c
  have sm := D dx vl arg_es
  have ot := D dx vl arg_et
  refine ⟨panel x y δ, {
    valid := panel_valid h δ c
    wet hb := wet hb hδ
    mat := ?_
    left := ⟨_, h.src_lt, east ..⟩
    right := ⟨_, h.dst_lt, east ..⟩
    along := ⟨_, h.src_s, along dx vl⟩
    across := ⟨_, h.dst_t, across dy vr⟩
    first := trigger dx vl arg_et h.src_t h.src_phase
    second := trigger dy vr arg_es h.dst_s h.dst_phase
    simple := ?_
    other := ?_
    knobs_left := ignores x (fun _ => 1)
    knobs_right := ignores y (block y) }⟩
  · funext b
    simp only [panel, edge]
    transfer
    rfl
  · simp only [panel, sm]
    exact standard h.simple
  · simp only [panel, ot]
    by_cases he : fderiv ℝ (density x) base et = 0
    · left; transfer; exact he
    · exact .inr (standard he)

end Kernel

/-! ## The boosted entrance

Attach to the reversed seed's right edge the wing with boosts (from
elliptic repeats). Reverse again. Compute the profile:

* signal at the new entrance;
* preserved exit;
* approximate alignment;
* rates at zero ties;
* large sweep in the entrance normal matrix.
-/

section

open Ul Board Bank
open Terminal hiding base
open scoped Pair Gauge Close UProd FastNormed

variable [World]

namespace Edge

variable {E : Edge} {g : Gauge (Ul ℝ)} {x : Ul Board} {s : Bank} {sign : Ul ℝ}

lemma Ignores.back (h : E.Ignores) : E.back.Ignores := by
  intro x y e
  rw [back_east, back_east, h e]

lemma Ignores.east_zero (h : E.Ignores) (hg : SmallGauge g) (he : E.Valid g x s sign)
    {v : Ul Board} (hv : v.snd = 0) : ud E.east x v = 0 := by
  rw [← ud_const (E.east x) x v]
  exact ud_congr_line hg he.east.oneCont (UCont.const _) (fun _ _ => h (by simp [hv]))

private lemma second_zero (h : E.Ignores) (hg : SmallGauge g) (he : E.Valid g x s sign)
    {v : Ul Board} (hv : v.snd = 0) (w : Ul Board) :
    ud (fun y => ud E.east y w) x v = 0 := by
  refine (ud2_symm (he.east.ucont.of_le le_top) w v).trans ?_
  have hf : UCont 1 (fun y => ud E.east y v) x :=
    (he.east.fderiv (m := 1) le_top).ucont.uclm (UCont.const v)
  exact (ud_eq_of_monad hg hf.internal (UCont.const (k := 1) (x := x) 0).internal
    (fun _ hy => h.east_zero hg (he.shift hy) hv) w).trans (ud_const ..)

lemma Ignores.along_zero (h : E.Ignores) (hg : SmallGauge g) (he : E.Valid g x s sign)
    {v : Ul Board} (hv : v.snd = 0) : ud E.along x v = 0 := second_zero h hg he hv es

lemma Ignores.jac_zero (h : E.Ignores) (hg : SmallGauge g) (he : E.Valid g x s sign)
    {v : Ul Board} (hv : v.snd = 0) : ud E.jac x v = 0 := by
  have t : ud E.across x v = 0 := second_zero h hg he hv et
  rw [he.ud_jac, h.along_zero hg he hv, t, uarea_zero_left, uarea_zero_right, zero_add]

/-- Tilt cross-derivative at nearly horizontal rank drop:
to leading order it's the along variation of area density. -/
lemma Valid.transverse (h : E.Valid g x s sign)
    (ha : E.along x ≈⟦g⟧ std Pair.e₁) (hb : E.across x = 0) :
    ud E.tilt x et - ud E.jac x es ≺⟦g⟧ 1 := by
  have e : ud E.along x et = ud E.across x es :=
    ud2_symm (h.east.ucont.of_le le_top) es et
  rw [h.ud_tilt, e, h.ud_jac, hb, uarea_zero_right, zero_add]
  have hv := h.across.vbound es_bound
  rw [show (ud E.across x es).snd = uarea (std Pair.e₁) (ud E.across x es) from by
    rw [uarea_apply]
    generalize ud E.across x es = u
    transfer
    simp]
  vgrade [ha, hv] unfolding [uarea]

end Edge

namespace Panel.Kernel

open Wiring

/-! ### Construction -/

/-- Attach entrance on right of reversed seed. -/
structure Install (T : Setup) (c : Clock) (S : Panel) (A : Leg ℝ)
    (r : Wiring ℝ) (R : Panel) (L : Ul ℝ) : Prop where
  seed : S.Kernel T c
  boost : Entrance.Boost T c (Wiring.base S.back rsp c)
    (S.back.right.along (origin c)) A L
  fit : Attachment T c entrance S.back rsp A r R

variable {T : Setup} {c : Clock} {S : Panel}

lemma install (h : S.Kernel T c) (boost : Entrance.Spec)
    (hT : T.Good) (steer : Frame.CanSteer T) (detect : T.Detect) (ellipse : Twisted T) :
    ∃ A r R L, Install T c S A r R L := by
  obtain ⟨x, hx, ex⟩ := h.left
  obtain ⟨v, hv, ev⟩ := h.along
  have he : Wiring.base S.back rsp c = Leg.atZero 1 (std (eFlip x)) := by
    rw [base, back_right, Edge.back_east, ex, show rsp (origin c) = 1 from rsp_plant ..]
    transfer; rfl
  have ha : S.back.right.along (origin c) = std (eFlip v) := by
    rw [back_right, h.valid.left.back_along, ev]
    transfer; rfl
  obtain ⟨A, L, hb⟩ := boost hT steer detect ellipse c (eFlip x) (eFlip v)
    (by rwa [norm_eFlip])
    (by rwa [← norm_ne_zero_iff, norm_eFlip, norm_ne_zero_iff])
  rw [← he, ← ha] at hb
  have hs : S.back.Valid c.p (origin c) entrance := (h.valid.gauge bot_le).back
  have hc : Controls c rsp := by
    refine ⟨(Good.id (origin_bound c)).snd.fst, ?_, fun f => f.rsp⟩
    intro x u
    unfold rsp
    rw [ud_fst UCont.id.snd, ud_snd UCont.id, ud_id]
  obtain ⟨r, R, f⟩ := Attachment.attach hT hs hc hb.valid
  exact ⟨A, r, R, L, h, hb, f⟩

namespace Install

variable {A : Leg ℝ} {r : Wiring ℝ} {R : Panel} {L : Ul ℝ}
  (h : Install T c S A r R L)

include h

local notation "o" => origin c
local notation "V" => S.back.right.along o
local notation "z" => Wiring.base S.back rsp c

lemma sound : R.back.Valid c.p (origin c) exit := h.fit.sound.back

/-! ### Exit, signals -/

lemma held (x : Ul Board) : R.back.right.f x = S.right.f (r.core x) := by
  simp only [back_right, Edge.back_f, h.fit.left, back_left, uback_uback]

lemma held_mat : R.back.right.mat = fun x => S.right.mat (r.core x) := by
  funext x
  simp only [back_right, Edge.back_mat, h.fit.left_mat, back_left]
  rw [← mul_assoc, nFlip_sq, one_mul]

lemma held_apply : R.back.right.east o = S.right.east o := by
  simp only [Edge.east, h.held, h.fit.core_origin]

lemma held_diff {v} (hv : entrance.slot v = 0) :
    ud R.back.right.east o v = ud S.right.east o (entrance.put v 0) := by
  have e : R.back.right.east = fun x => S.right.east (r.core x) := by
    funext x
    simp only [Edge.east, h.held]
  have hc := h.seed.valid.right.east.oneCont
  rw [← h.fit.core_origin] at hc
  rw [e, ud_post h.fit.core_good.oneCont hc, h.fit.core_origin,
    h.fit.ud_core_zero .nrefl (slot_origin ..) hv]

lemma trigger : R.back.right.Trigger c Pair.e₁ := by
  have t : S.back.left.Trigger c Pair.e₁ := h.seed.second.back h.seed.valid.right
  exact (h.fit.left_trigger t).back h.fit.sound.left

lemma quiet : un (ud R.back.right.mat o es) ≼⟦⊥⟧ 1 := by
  have hc := h.seed.valid.right.mat.oneCont
  rw [← h.fit.core_origin] at hc
  rw [h.held_mat, ud_post h.fit.core_good.oneCont hc, h.fit.core_origin,
    es, h.fit.ud_core_origin_leaf]
  exact h.seed.valid.right.mat.vbound es_bound

lemma filled {y} (hy : y ≈⟦c.p⟧ o) (hm : UMesh (entrance.slot y))
    (hf : (entrance.slot y).fst ≍⟦c.g⟧ 1) (hs : (entrance.slot y).snd ≍⟦c.g⟧ 1) :
    R.back.Wet T y ∧ R.back.left.Signal c y Pair.e₂ 1 := by
  constructor
  · have core := (h.seed.wet ((h.fit.core_near hy).mono bot_le)).back h.fit.good
    have leg := h.boost.wet (h.fit.wing_near hy)
    rw [h.fit.wing_fst] at leg
    exact (h.fit.wet hy hm core leg).back h.fit.good
  · have t : S.back.right.Trigger c Pair.e₂ := h.seed.first.back h.seed.valid.left
    have sig := h.fit.right_signal hy t c.tiny
      (by trop [hf, hs, h.boost.transmission (h.fit.wing_near hy)])
    exact sig.back (h.fit.sound.right.shift hy)

/-! ### Entrance alignment -/

lemma center : (R.back.left.east o).fst ≺⟦c.p⟧ 1 := by
  rw [back_left, Edge.back_east, h.fit.right_east, h.fit.wing_origin]
  vgrade [h.boost.center]

lemma along : R.back.left.along o ≈⟦c.p⟧ std Pair.e₁ := by
  rw [back_left, h.fit.sound.right.back_along,
    h.fit.right_along .nrefl (slot_origin ..) (origin_bud _),
    h.fit.wing_origin, h.fit.core_origin]
  have e := h.boost.aligned
  rw [← sub_neg_eq_add] at e
  have ef : uclm (std eFlip) (std Pair.e₁) = -std Pair.e₁ := by
    transfer
    simp [eFlip_apply, Pair.e₁]
  vgrade [e, ef]

lemma across : R.back.left.across o = 0 := by
  have a : S.left.across o = 0 := by
    rw [Edge.across, h.seed.valid.left.ud_east, et, h.seed.first.kernel, ufst_zero]
  rw [back_left, h.fit.sound.right.back_across,
    h.fit.right_across .nrefl (slot_origin ..) (origin_bud _),
    h.fit.core_origin, back_right, h.seed.valid.left.back_across, a,
    uclm_zero_input, uclm_zero_input, uclm_zero_input]

/-! ### Sweep -/

lemma mat :
    R.back.left.mat = fun x => std nFlip * (A.north (r.wing x) * std nFlip) := by
  funext x
  simp only [back_left, Edge.back_mat, h.fit.right_mat, back_right, h.seed.mat, mul_one]

lemma dmat :
    ud R.back.left.mat o es =
      std nFlip * (ud A.north z (Leg.atZero 0 V) * std nFlip) := by
  have hs : entrance.slot es = 0 := entrance.slot_fixed (leaf_fixed _)
  have a : S.back.right.mat = fun _ => std nFlip := by
    funext x
    simp only [back_right, Edge.back_mat, h.seed.mat, mul_one]
  rw [back_left, h.fit.sound.right.back_ud_mat, h.fit.right_ud_mat hs,
    h.fit.ud_wing_es, a, ud_const, mul_zero, add_zero]

omit h in
private lemma flip_diag (D B : Ul Pair.End) :
    (uclm ((std nFlip * (D * std nFlip)) * uadj (std nFlip * (B * std nFlip)))
      (std Pair.e₁)).fst =
      (uclm (D * uadj B) (std Pair.e₁)).fst := by
  have ad : uadj (std nFlip) = -std nFlip := by
    transfer
    rw [Pair.adj_eq, nFlip, Pair.tr_mat, add_neg_cancel, zero_smul, zero_sub]
  have e : uclm (std nFlip) (std Pair.e₁) = std Pair.e₁ := by
    transfer
    simp [nFlip_apply, Pair.e₁]
  rw [uadj_mul, uadj_mul, ad, neg_mul, neg_mul_neg]
  have m : (std nFlip * (D * std nFlip)) * ((std nFlip * uadj B) * std nFlip) =
      std nFlip * ((D * uadj B) * std nFlip) := by
    simp only [mul_assoc]
    rw [← mul_assoc (std nFlip) (std nFlip), nFlip_sq, one_mul]
  rw [m, umul_apply, umul_apply (D * _), e, unFlip, fst_pair]

lemma sweep : R.back.sweep o ≍⟦c.l⟧ L := by
  rw [Panel.sweep, h.dmat, h.mat]
  simp only [h.fit.wing_origin]
  rw [flip_diag]
  exact h.boost.normal

/-! ### Variation formulas -/

lemma Y (v) :
    R.back.left.Y c v = -(ud A.center z (ud r.wing o v)).fst := by
  rw [Edge.Y, back_left, h.fit.sound.right.back_ud_east, h.fit.right_ud_east, ueFlip, fst_pair]

lemma D {v} (hs : entrance.slot v = 0) (hb : bud v = 0) :
    R.back.left.D c v = S.left.D c (entrance.put v 0) := by
  rw [Edge.D, back_left, h.fit.sound.right.back_ud_jac c.small_p, h.fit.right_ud_jac hs hb,
    back_right, h.seed.valid.left.back_ud_jac c.small_bot, neg_neg]
  rfl

lemma G {v} (hs : entrance.slot v = 0) (hb : bud v = 0) :
    R.back.left.G c v =
      (uclm (ud A.east z (ud r.wing o v)) V).snd +
      (uclm (A.east z) (ud S.back.right.along o (entrance.put v 0))).snd := by
  rw [Edge.G, back_left, h.fit.sound.right.back_ud_tilt c.small_p, h.fit.sound.right.ud_tilt,
    h.fit.right_ud_along hs hb, usnd_add]

lemma old : S.back.right.Valid ⊥ o entrance (-1) :=
  h.seed.valid.left.back

lemma lower_order {v : Ul Board} (hv : un v ≼⟦⊥⟧ 1) :
    (uclm (A.east z) (ud S.back.right.along o v)).snd ≼⟦⊥⟧ 1 := by
  vgrade [h.boost.east, h.old.along.vbound hv]

/-! #### Leaf -/

lemma Ys : R.back.left.Y c es ≍⟦c.l⟧ 1 := by
  have e := h.along.nfst.nreal
  rw [show (std Pair.e₁).fst = 1 from by transfer; rfl] at e
  change (R.back.left.along o).fst ≍⟦c.l⟧ 1
  trop [e, c.lp]

lemma Yt : R.back.left.Y c et = 0 := by
  change (R.back.left.across o).fst = 0
  rw [h.across, ufst_zero]

lemma D_leaf (v) :
    R.back.left.D c (leafDir v) = S.left.D c (leafDir v) := by
  rw [h.D (entrance.slot_fixed (leaf_fixed v)) (bud_plant ..), put_leaf]

lemma Ds : R.back.left.D c es ≍⟦c.l⟧ 1 := by
  rw [es, h.D_leaf]
  exact h.seed.simple.mono bot_le

lemma Gs : R.back.left.G c es ≼⟦c.l⟧ L := by
  have hs : entrance.slot es = 0 := entrance.slot_fixed (leaf_fixed _)
  have hb : bud es = 0 := by simp [es, leafDir]
  have hp : entrance.put es 0 = es := by simp [es]
  rw [h.G hs hb, h.fit.ud_wing_es, hp]
  trop [h.boost.curve V (h.old.along.val.mono bot_le),
    h.lower_order es_bound, h.boost.large]

lemma Gt : R.back.left.G c et ≍⟦c.l⟧ 1 := by
  have e : R.back.left.G c et - R.back.left.D c es ≺⟦c.p⟧ 1 :=
    h.sound.left.transverse h.along h.across
  trop [e, h.Ds, c.lp]

/-! #### Binding and dials -/

omit h in
private lemma put_ei : entrance.put ei 0 = 0 := by
  simp [put, putBoth, ei, rsp, bindings, plant]

lemma binding :
    R.back.left.Y c ei ≍⟦c.l⟧ 1 ∧ R.back.left.D c ei = 0 ∧
      R.back.left.G c ei ≼⟦c.l⟧ 1 := by
  have hs : entrance.slot ei = 0 := by simp [slot, ei]
  have hb : bud ei = 0 := by simp [ei]
  have e : ud r.wing o ei = Entrance.binding := by
    rw [h.fit.ud_wing_origin hs hb, put_ei, ud_zero_input, upair_zero]
    simp [clasp, ei, Entrance.binding]
  rw [h.Y, h.D hs hb, h.G hs hb, put_ei, e, ud_zero_input, uclm_zero_input, usnd_zero, add_zero]
  exact ⟨by trop [h.boost.binding_pos], ud_zero_input .., h.boost.binding_slope⟩

omit h in
private lemma snd_ed (a) : (ed a).snd = 0 := by simp [ed, plant]

lemma dials (a) :
    R.back.left.Y c (ed a) = 0 ∧ R.back.left.D c (ed a) = 0 ∧
      R.back.left.G c (ed a) = 0 := by
  have hs : entrance.slot (ed a) = 0 := by simp [slot, ed]
  have hb : bud (ed a) = 0 := by simp [ed]
  have hc : entrance.clasp (ed a) = 0 := by simp [ed, clasp]
  have ig0 : S.left.Ignores := h.seed.knobs_left
  have ig : S.back.right.Ignores := ig0.back
  have e : ud r.wing o (ed a) = 0 := by
    rw [h.fit.ud_wing_origin hs hb, entrance.put_eq hc, hc,
      ig.east_zero c.small_bot h.old (snd_ed a)]
    simp [ed]
  rw [h.Y, h.D hs hb, h.G hs hb, entrance.put_eq hc, e, ud_zero_input, ud_zero_input,
    ig.along_zero c.small_bot h.old (snd_ed a), uclm_zero_input]
  have eq : uclm (0 : Ul Pair.End) V = 0 := by generalize V = v; transfer; rfl
  rw [eq, usnd_zero, zero_add]
  exact ⟨by simp, ig0.jac_zero c.small_bot h.seed.valid.left (snd_ed a), rfl⟩

/-! #### Spin -/

lemma spin :
    R.back.left.Y c eu ≍⟦c.l⟧ L ∧
    R.back.left.D c eu ≼⟦c.l⟧ 1 ∧
    R.back.left.G c eu ≍⟦c.l⟧ L ^ (4 : ℕ) := by
  have hs : entrance.slot eu = 0 := by simp [slot, eu]
  have hb : bud eu = 0 := by simp [eu]
  have hc : entrance.clasp eu = 0 := by simp [eu, clasp]
  let v := ud S.back.right.east o eu
  have hv : un v ≼⟦⊥⟧ 1 := h.old.east.vbound eu_bound
  have e : ud r.wing o eu = Entrance.spin + Leg.atZero 0 v := by
    rw [h.fit.ud_wing_origin hs hb, entrance.put_eq hc, hc, upair_zero,
      Entrance.spin, Leg.atZero, ← upair_add, add_zero, zero_add, eu, rsp_plant]
    rfl
  constructor
  · rw [h.Y, e, ud_add_input, h.boost.valid.east_apply, ufst_add]
    have m : (uclm (A.east z) v).fst ≼⟦⊥⟧ 1 := by vgrade [h.boost.east, hv]
    trop [m, h.boost.spin_pos, h.boost.large]
  constructor
  · rw [h.D hs hb, entrance.put_eq hc]
    exact (h.seed.valid.left.jac.vbound eu_bound).nreal.mono bot_le
  rw [h.G hs hb, entrance.put_eq hc, e, ud_add_input]
  have add (M N : Ul Pair.End) (x : Ul Pair) :
      uclm (M + N) x = uclm M x + uclm N x := by transfer; rfl
  rw [add, usnd_add]
  trop [h.boost.curve v (hv.mono bot_le), h.lower_order eu_bound,
    h.boost.spin_slope, h.boost.large]

/-! ### The profile -/

lemma rates : R.back.left.Rates c L where
  large := h.boost.large
  moderate := h.boost.moderate
  Ys := h.Ys
  Yt := h.Yt
  Yu := h.spin.1
  Yi := h.binding.1
  Yd a := (h.dials a).1
  Ds := h.Ds
  Dt := by
    rw [et, h.D_leaf]
    exact h.seed.other.imp_right (fun hu => hu.mono bot_le)
  Du := h.spin.2.1
  Di := h.binding.2.1
  Dd a := (h.dials a).2.1
  Gs := h.Gs
  Gt := h.Gt
  Gu := h.spin.2.2
  Gi := h.binding.2.2
  Gd a := (h.dials a).2.2

/-- The panel with entrance wing meets all the requirements. -/
lemma profile : R.back.Profile T c L where
  sound := h.sound
  center := h.center
  along := h.along
  across := h.across
  rates := h.rates
  inside := by rw [h.held_apply]; exact h.seed.right
  tangent := by
    have e : R.back.right.across o = S.right.across o := by
      simp only [Edge.across, et]
      rw [h.held_diff (entrance.slot_fixed (leaf_fixed _)), put_leaf]
    rw [e]; exact h.seed.across
  spin := by
    have hs : entrance.slot eu = 0 := by simp [slot, eu]
    have hc : entrance.clasp eu = 0 := by simp [clasp, eu]
    rw [h.held_diff hs, entrance.put_eq hc]
    exact h.seed.valid.right.east.vbound eu_bound
  binding := by
    have hs : entrance.slot ei = 0 := by simp [slot, ei]
    rw [h.held_diff hs, put_ei, ud_zero_input]
  dial a := by
    have hs : entrance.slot (ed a) = 0 := by simp [slot, ed]
    have hc : entrance.clasp (ed a) = 0 := by simp [clasp, ed]
    have ig : S.right.Ignores := h.seed.knobs_right
    rw [h.held_diff hs, entrance.put_eq hc]
    exact ig.east_zero c.small_bot h.seed.valid.right (snd_ed a)
  left_mat := by
    simp only [h.mat, h.fit.wing_origin]
    vgrade [h.boost.north]
  right_mat := by
    simp only [h.held_mat, h.fit.core_origin]
    exact h.seed.valid.right.mat.val
  sweep := h.sweep
  quiet := h.quiet
  trigger := h.trigger
  filled := h.filled

end Install
end Panel.Kernel

end

/-! ## Result -/

/-- Preparation: surround the fold with two wings to arrange pivots and
set transmission rates. -/
public theorem prepared (boost : Entrance.Spec)
    [World] (T : Setup) (hT : T.Good) (steer : Frame.CanSteer T) (detect : T.Detect)
    (ellipse : Twisted T) (seed : T.Seed) (c : Clock) (aim : Terminal.CanAim T c)
    (α : Ul ℝ) : Prepared T c α := by
  obtain ⟨S, hS⟩ := Kernel.kernel seed c
  obtain ⟨_, _, _, _, h⟩ := hS.install boost hT steer detect ellipse
  exact h.profile.prepares hT aim α

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.F
