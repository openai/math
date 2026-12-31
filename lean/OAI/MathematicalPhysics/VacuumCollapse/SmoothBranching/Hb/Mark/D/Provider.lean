module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.D.Gauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Gauge slide and `TransitionAPI` instance
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.D

set_option autoImplicit false

noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Matrix Code
open scoped Topology
open scoped ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix
open MarkKit
open SmoothBranching.Extensions

variable {j : Job} {k : MarkKit} {U : Set (V 4)} {g v : Met} {z : Knob → ℝ} {p : Program}
  {F : ℝ → V 4 → V 4} {H : ℝ → Change} {G : ℝ → Met} {x : V 4}

/-! ## Sliding a link on common levels

The phases don't need an independent pair of gradients on any
punctured neighborhood. Use the null equations instead.
-/

namespace Slide
def slide (g : Mat 4 4) (k l v : V 4) :=
  (k ⬝ᵥ v) • (g⁻¹ *ᵥ l) + (l ⬝ᵥ v) • (g⁻¹ *ᵥ k) - (bil g⁻¹ k l) • v

lemma dot_slide {g k} (h : Wav g k) (l v) : k ⬝ᵥ slide g k l v = 0 := by
  simp only [slide,dotProduct_sub,dotProduct_add,dotProduct_smul, smul_eq_mul]
  rw [← bil,← bil,h.null]
  ring

lemma slide_comm {g : Mat 4 4} (h : g.IsSymm) (k l v) :
    slide g k l v = slide g l k v := by
  rw [slide,slide,add_comm,bil_comm h.inv]

lemma slide_ne {g k} (h : Wav g k) : slide g k k k 0 ≠ 0 := by
  have hk : k ≠ 0 := fun e => h.neg.ne (by simp [e])
  rw [slide,h.null,zero_smul,sub_zero,Pi.add_apply, ← two_mul]
  exact mul_ne_zero two_ne_zero (mul_ne_zero (mt dotProduct_self_eq_zero.mp hk) h.neg.ne)

variable {W : End → V 4 → ℝ} {n : ℕ}

lemma field (gc : ContDiffAt ℝ n g x) (gr : Regular g x)
    (wc : ∀ b, ContDiffAt ℝ (↑n+1) (W b) x)
    (wo : ∀ b, ∀ᶠ y in 𝓝 x, Optical g (W b) y)
    (eq : grad (W .unstable) x = grad (W .stable) x) :
    ∃ v : V 4 → V 4, ContDiffAt ℝ n v x ∧ ∀ᶠ y in 𝓝 x, v y 0 = 1 ∧
      ∀ b, DifferentiableAt ℝ (W b) y ∧ fderiv ℝ (W b) y (v y) = 0 := by
  let a y := slide (g y) (grad (W .stable) y) (grad (W .unstable) y)
    (grad (W .stable) x)
  have ne : a x 0 ≠ 0 := by
    simp only [a,eq]; exact slide_ne (wav_of (wo .stable).self_of_nhds)
  have G' := gc.matrix_inv gr.sliced.det_ne
  have A := (wc .stable).grad le_rfl
  have B := (wc .unstable).grad le_rfl
  have c : ContDiffAt ℝ n a x :=
    (((A.dotProduct contDiffAt_const).smul (G'.matrix_mulVec B)).add
      ((B.dotProduct contDiffAt_const).smul (G'.matrix_mulVec A))).sub
        ((G'.bil A B).smul contDiffAt_const)
  have t := contDiffAt_pi.mp c 0
  refine ⟨fun y => (a y 0)⁻¹ • a y, (t.inv ne).smul c, ?_⟩
  filter_upwards [t.continuousAt.eventually_ne ne,eventually_all.mpr wo,
    gr.sliced_near,eventually_all.mpr fun b => (wc b).eventually (by simp)] with y ney o sy dy
  refine ⟨inv_mul_cancel₀ ney, fun b => ⟨(dy b).differentiableAt (by norm_cast), ?_⟩⟩
  suffices grad (W b) y ⬝ᵥ a y = 0 by rw [← grad_dot,dotProduct_smul,this,smul_zero]
  unfold a
  cases b
  · exact dot_slide (wav_of (o _)) ..
  · rw [slide_comm sy.isSymm]; exact dot_slide (wav_of (o _)) ..

lemma project (hn : 1 ≤ (n : ℕ∞ω)) (gc : ContDiffAt ℝ n g x) (gr : Regular g x)
    (wc : ∀ b, ContDiffAt ℝ (↑n+1) (W b) x)
    (wo : ∀ b, ∀ᶠ y in 𝓝 x, Optical g (W b) y)
    (eq : grad (W .unstable) x = grad (W .stable) x) :
    ∃ p : V 4 → V 3, ContDiffAt ℝ n p x ∧ (∀ z, p (x + tx 0 z) = z) ∧
      ∀ᶠ y in 𝓝 x, ∀ b, W b y = W b (x + tx 0 (p y)) := by
  obtain ⟨v,c,h⟩ := field gc gr wc wo eq
  obtain ⟨A,ha,hA,hx⟩ := mem_nhds_iff.mp (h.and (c.eventually (by simp)))
  let P := ode (Prod.snd ⁻¹' A) (fun y => v y.2)
  have gP : P.Good := ode_good (hA.preimage continuous_snd) fun _ hy =>
    OdeAt.of_contDiffAt (post contDiffAt_snd ((ha hy).2.of_le hn))
  let track (y : V 4) := (y 0, y, x 0)
  have cd : ContDiffAt ℝ n track x := (contDiffAt_pi.mp contDiffAt_id 0).prodMk
    (contDiffAt_id.prodMk contDiffAt_const)
  have l : track x ∈ P.flowSet := gP.lives_refl hx
  have cp : ContDiffAt ℝ n P.flowMap (track x) :=
    gP.contDiffAt_flowMap l hn (by simp) fun t ht =>
      post contDiffAt_snd (ha (gP.finish (gP.uIcc_life l ht))).2
  refine ⟨fun y => sp (P.flow (y 0) y (x 0) - x),
    ((post cd cp).sub contDiffAt_const).sp, fun z => by simp [Evolution.flow_self], ?_⟩
  filter_upwards [cd.continuousAt.eventually (gP.isOpen_flowSet.eventually_mem l)]
    with y ly b
  let f := P.flow (y 0) y
  have s : P.Lives (y 0) y (y 0) := gP.lives_refl (gP.start ly)
  have const (q : ℝ → ℝ)
      (h : ∀ t, P.Lives (y 0) y t → HasDerivAt q 0 t) :
      q (y 0) = q (x 0) :=
    (gP.isOpen_life _ _).is_const_of_deriv_eq_zero (gP.isPreconnected_life _ _)
      (fun _ ht => (h _ ht).differentiableAt.differentiableWithinAt)
      (fun _ ht => (h _ ht).deriv) s ly
  have t0 := const (fun t => f t 0 - t) fun t ht => by
    rw [← sub_self (1 : ℝ)]
    nth_rw 1 [← (ha (gP.finish ht)).1.1]
    exact
      ((hasDerivAt_pi.mp (gP.hasDerivAt ht) 0).sub (hasDerivAt_id' t))
  have fs : f (y 0) = y := P.flow_self ..
  rw [fs,sub_self] at t0
  have e := const (fun t => W b (f t)) fun t ht => by
    obtain ⟨d,e⟩ := (ha (gP.finish ht)).1.2 b
    rw [← e]
    exact d.hasFDerivAt.comp_hasDerivAt t (gP.hasDerivAt ht)
  rw [show (0 : ℝ) = (f (x 0) - x) 0 from t0,tx_sp,add_sub_cancel]
  rwa [fs] at e

end Slide

/-- Link origin offset and argument slide along a gauge path. -/
structure DriftCut (j : Job) (s : Sample) (F : ℝ → V 4 → V 4) (l : Link)
    (d : ℝ → V 3) (u : ℝ → V 3 → V 3) : Prop where
  cd : ContDiffAt ℝ 1 d 0
  d0 : d 0 = 0
  arg : ContDiffAt ℝ (j.depth+1 : ℕ) (fun y => u y.1 y.2) (0,0)
  arg0 : u 0 =ᶠ[𝓝 0] id
  shift : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ j.depth (u t) 0 ∧ u t 0 = 0 ∧
    ∀ᶠ y in 𝓝 0, ∀ b,
      s.U (.link l b) (F t (linkCut s.z l (d t + y))) = s.cutPhase l b (u t y)

namespace Script
variable (r : Script k j U g z p F H G)
include r
local notation "S" => k.sample j g z 0
local notation "M" => k.source j g

variable [CellAPI] [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]

lemma slide {l} (hl : l ∈ j.c.links) : ∃ d u, DriftCut j (S) F l d u := by
  let x := linkEvent z l
  have lc : Cord.link l ∈ j.c.cords := by simp [Circuit.cords,hl]
  have hx : x ∈ interior U := r.ready.center_mem lc
  obtain ⟨gr,gc⟩ := r.base_metric x hx
  have hn : 1 ≤ ((j.depth+1 : ℕ) : ℕ∞ω) := by norm_cast; omega
  obtain ⟨P,cp,hcut,hp⟩ := Slide.project (W := fun b => (S).U (.link l b)) hn
    (gc.of_le (by unfold Job.loss; norm_cast; omega)) gr
    (fun b => (cd_phase_kit r.base.works r.mount.accepts r.base_metric
      (link_socket hl b)).of_le (by norm_cast; omega))
    (fun b => r.regular.optical _ (link_socket hl b))
    (link_grad r.job r.regular r.mount.calibrated.rows hl)
  let L := linkCut z l
  let T (y : ℝ × V 3) := F y.1 (L y.2)
  let R t y := P (T (t,y))
  have cl : ContDiffAt ℝ (j.depth+1 : ℕ) L 0 := contDiffAt_const.add cd_tx
  have l0 : L 0 = x := by simp [L,x,linkCut]
  have i := r.inv hx
  have t0 : T (0,0) = x := by unfold T; dsimp; rw [l0]; exact i.f0.self_of_nhds
  have ct : ContDiffAt ℝ (j.depth+1 : ℕ) T (0,0) :=
    post (contDiffAt_fst.prodMk (post contDiffAt_snd cl))
      (i.cdF.of_le (by unfold Job.loss; norm_cast; omega)) (by rw [l0])
  have cr := post ct cp t0
  have r0 : R 0 =ᶠ[𝓝 0] id :=
    (Tendsto.eventually (cl.continuousAt.tendsto.trans_eq (congrArg nhds l0)) i.f0).mono
      fun y e => (congrArg P e).trans (hcut y)
  have b := inverts_back hn cr r0
  let d t := back (R t) 0
  let u t y := R t (d t + y)
  have d0 : d 0 = 0 := b.h0.self_of_nhds
  have cd : ContDiffAt ℝ (j.depth+1 : ℕ) d 0 :=
    post (contDiffAt_id.prodMk contDiffAt_const) b.cdH
  have cj : ContDiffAt ℝ (j.depth+1 : ℕ) (fun y => (y.1,d y.1 + y.2)) (0,0) :=
    contDiffAt_fst.prodMk ((post contDiffAt_fst cd).add contDiffAt_snd)
  have cu : ContDiffAt ℝ (j.depth+1 : ℕ) (fun y => u y.1 y.2) (0,0) :=
    post cj cr (by rw [d0,zero_add])
  refine ⟨d,u,cd.of_le hn,d0,cu,by simpa [u,d0],?_⟩
  have tt : Tendsto (fun y => T (y.1,d y.1 + y.2)) (𝓝 (0,0)) (𝓝 x) :=
    Tendsto.comp (ct.continuousAt.tendsto.trans_eq (congrArg nhds t0))
      (cj.continuousAt.tendsto.trans_eq (by rw [d0,zero_add]))
  have fin (n : ℕ) : (n : ℕ∞ω) ≠ ∞ := by simp
  have t : Tendsto (fun t => (t,(0 : V 3))) (𝓝 (0:ℝ)) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [t.eventually b.right,t.eventually (cu.eventually (fin _)),
    germ (tt.eventually hp) tendsto_const_nhds] with a e c p
  exact ⟨(slice c).of_le (by norm_cast; omega),by simpa only [u,add_zero],p⟩

end Script

/-! ## Knob path -/

open Taylor

lemma cd_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k n : ℕ} {f : ℝ → V k → E}
    (hc : ContDiffAt ℝ n (fun y => f y.1 y.2) (0,0)) {m : DKey k} (hm : 1 + m.card ≤ n) :
    ContDiffAt ℝ 1 (fun t => coeff (f t) m) 0 :=
  (tends_coeff (hc.tendsCAt (l := (⊥ : Filter Unit))) hm).contDiffAt

/-- Request for new knob settings (to be applied on adjustable knobs only). -/
def request (j : Job) (s : Sample) (seed : V 4)
    (F : V 4 → V 4) (H : Change) (O : Knob → ℝ)
    (d : Link → V 3) (u : Link → V 3 → V 3) : Knob → ℝ
  | .linkPos l i => s.z (.linkPos l i) + d l i
  | .x l i m => coeff (linkLat j.d s.z l ∘ u l) m i
  | .gateTime a => H.time (s.gate a)
  | .gatePos a i => sp (H.f (s.gate a)) i
  | .frame a i k => (H.jac (s.gate a) * rawFrame s.z a) i k
  | .chart a i m => coeff (bend j s H.f a) m i
  | .quotient a m => coeff (rewriteQ j s F H.f a) m
  | .initTime => H.time seed
  | .init i k => (H.jac seed *ᵥ rawInit s.z k) i
  | b => O b

namespace Script
variable (r : Script k j U g z p F H G)
include r
local notation "S" => k.sample j g z 0
local notation "M" => k.source j g

local notation "N" => (j.depth + 2 : ℕ)

lemma cd_j (hx : x ∈ echoes j.P (interior U)) :
    ContDiffAt ℝ N (fun t => (H t).jac x) 0 :=
  post (contDiffAt_id.prodMk contDiffAt_const)
    (cd_jac (f := fun t => (H t).f)
      ((r.cd_echo hx).of_le (by unfold Job.loss; norm_cast; omega)))

lemma cd_f (hx : x ∈ echoes j.P (interior U)) :
    ContDiffAt ℝ N (fun t => (H t).f x) 0 :=
  post (contDiffAt_id.prodMk contDiffAt_const)
    ((r.cd_echo hx).of_le (by unfold Job.loss; norm_cast; omega))

section
variable [Frame.ReadingAPI] {a : Gate} (ha : a ∈ j.c.gates)
include ha

lemma cd_tan : ContDiffAt ℝ N (fun y => tangent (S) (H y.1).f a y.2) (0,0) := by
  have hx := subset_echo (P := j.P) (r.gate_mem ha)
  exact (post contDiffAt_fst (r.cd_f hx)).add
    (((post contDiffAt_fst (r.cd_j hx)).matrix_mul contDiffAt_const).matrix_mulVec contDiffAt_snd)

lemma cd_bend : ContDiffAt ℝ N (fun y => bend j (S) (H y.1).f a y.2) (0,0) :=
  (post (contDiffAt_fst.prodMk
    (post contDiffAt_snd ((cd_chart ..).contDiffAt.of_le nat_inf)))
      ((r.inv (r.gate_mem ha)).cdH.of_le (by unfold Job.loss; norm_cast; omega))
        (by rw [chart_zero])).sub (r.cd_tan ha)

lemma cd_rewrite : ContDiffAt ℝ N (fun y => rewriteQ j (S) (F y.1) (H y.1).f a y.2) (0,0) := by
  have c := post (contDiffAt_fst.prodMk (r.cd_tan ha))
    ((r.inv (r.gate_mem ha)).cdF.of_le (by unfold Job.loss; norm_cast; omega))
    (by rw [tangent_zero,r.id]; rfl)
  exact post (contDiffAt_const.matrix_mulVec (c.sub contDiffAt_const))
    ((cd_quotient ..).contDiffAt.of_le nat_inf)

end

variable [CellAPI] [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]

lemma rewrite_zero {a} (ha : a ∈ j.c.gates) :
    rewriteQ j (S) (F 0) (H 0).f a =ᶠ[𝓝 0] quotient j.d z a := by
  have c : ContDiffAt ℝ 1 (tangent (S) (H 0).f a) 0 := cd_tangent
  have t := c.continuousAt.tendsto
  rw [tangent_zero] at t
  rw [show (H 0).f ((S).gate a) = _ from (r.inv (r.gate_mem ha)).h0.self_of_nhds] at t
  filter_upwards [t.eventually (r.inv (r.gate_mem ha)).f0] with y e
  have ne := (r.regular.tetrad a ha).orient.ne'
  rw [rewriteQ,Function.comp_apply,translate,e,id_eq,tangent,r.id,jacmat_id,one_mul,id_eq,
    add_sub_cancel_left,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ne),one_mulVec]
  rfl

variable {O : ℝ → Knob → ℝ} {d : Link → ℝ → V 3} {u : Link → ℝ → V 3 → V 3}

local notation "seed" => Frame.point g M (z Knob.initTime)
local notation:max "req" t:max => request j (S) seed (F t) (H t) (O t) (d · t) (u · t)

lemma req_zero (co : Curve z O)
    (dr : ∀ l ∈ j.c.links, DriftCut j (S) F l (d l) (u l)) {b} (hb : b ∈ j.knobs) :
    req 0 b = z b := by
  have h := mem_knobs.mp hb
  cases b <;> unfold request <;> dsimp only
  case linkPos => rw [(dr _ h).d0,Pi.zero_apply,add_zero]; rfl
  case x l _ _ =>
    have e : (linkLat j.d (S).z l ∘ u l 0) =ᶠ[𝓝 0] linkLat j.d (S).z l :=
      (dr l h.1).arg0.mono fun _ e => congrArg _ e
    rw [coeff_congr e,linkLat,coeff_poly,
      ite_eq_left (Finset.mem_filter.mpr ⟨mem_through.mpr h.2.2,h.2.1⟩)]
    rfl
  case gateTime => rw [Change.time,r.id,id_eq,r.regular.time _ h]; rfl
  case gatePos => rw [r.id,id_eq,r.regular.logic _ h,logicEvent,sp_tx]; rfl
  case frame => rw [Change.jac,r.id,jacmat_id,one_mul]; rfl
  case quotient =>
    rw [coeff_congr (r.rewrite_zero (at_write h.1)),quotient,coeff_poly,
        ite_eq_left (mem_through.mpr h.2)]
  case chart a _ _ =>
    have e : bend j (S) (H 0).f a = nonlinear j.d (S).z a := by
      funext y
      simp only [bend,tangent,r.id,jacmat_id,one_mul,id_eq,
        chart_logic _ _ (j.c.mem_emitters.mp h.1).2, add_sub_cancel_left]
    rw [e,nonlinear,coeff_poly, ite_eq_left (Finset.mem_filter.mpr ⟨mem_through.mpr h.2.2,h.2.1⟩)]
    rfl
  case initTime => simp [Change.time,r.id,Frame.point]
  case init => rw [Change.jac,r.id,jacmat_id,one_mulVec]; rfl
  all_goals rw [co.at_zero]

omit [CellAPI] [FramesAPI] [Frame.ZoomAPI] in
lemma req_cd (co : Curve z O)
    (dr : ∀ l ∈ j.c.links, DriftCut j (S) F l (d l) (u l)) {b} (hb : b ∈ j.knobs) :
    ContDiffAt ℝ 1 (fun t => req t b) 0 := by
  have h := mem_knobs.mp hb
  have hn : 1 ≤ (N : ℕ∞ω) := by norm_cast; omega
  have gm a ha := subset_echo (P := j.P) (r.gate_mem (a := a) ha)
  have sm := r.ray_mem r.through (z .initTime)
  cases b
  case linkPos => exact contDiffAt_const.add (contDiffAt_pi.mp (dr _ h).cd _)
  case x l i m =>
    exact contDiffAt_pi.mp (cd_coeff (f := fun t => linkLat j.d z l ∘ u l t)
      (post (dr l h.1).arg ((cd_linkLat ..).contDiffAt.of_le nat_inf))
      (by rw [r.depth]; have := h.2.2; omega)) i
  case gateTime => exact contDiffAt_pi.mp ((r.cd_f (gm _ h)).of_le hn) 0
  case gatePos => exact contDiffAt_pi.mp ((r.cd_f (gm _ (at_logic h))).of_le hn).sp _
  case frame =>
    exact contDiffAt_matrix.mp (((r.cd_j (gm _ h)).of_le hn).matrix_mul contDiffAt_const) _ _
  case initTime => exact contDiffAt_pi.mp ((r.cd_f sm).of_le hn) 0
  case init => exact contDiffAt_pi.mp (((r.cd_j sm).of_le hn).matrix_mulVec contDiffAt_const) _
  case chart =>
    exact contDiffAt_pi.mp (cd_coeff (r.cd_bend (at_logic h.1))
      (by rw [r.depth]; have := h.2.2; omega)) _
  case quotient =>
    exact cd_coeff (r.cd_rewrite (at_write h.1))
      (by rw [r.depth]; have := h.2; omega)
  all_goals exact co.cd _

end Script

namespace Script
variable (r : Script k j U g z p F H G)
include r
local notation "S" => k.sample j g z 0
local notation "M" => k.source j g

variable [CellAPI] [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]
variable [GaugeAPI] [Frame.IntrinsicAPI] [ChangeAPI] [CurvatureAPI] [ConformalAPI]

lemma replay :
    ∃ Z : ℝ → Knob → ℝ, Curve z Z ∧ (∀ t b, b ∉ j.knobs → Z t b = z b) ∧
      ∀ᶠ t in 𝓝 0, (k.sample j (G t) (Z t) 0).ZeroRows j 0 := by
  obtain ⟨O,co,off,h⟩ := r.align
  choose! d u dr using fun l hl => r.slide (l := l) hl
  let req t := request j (S) (Frame.point g M (z .initTime)) (F t) (H t)
    (O t) (d · t) (u · t)
  let Z t b := if b ∈ j.knobs then req t b else z b
  have set t b (hb : Knob.adjustable j.c j.d b) : Z t b = req t b :=
    ite_eq_left (mem_knobs.mpr hb)
  have fix t b (hb : b ∉ j.knobs) : Z t b = z b := ite_eq_right hb
  have c : Curve z Z := by
    refine ⟨funext fun b => ?_,fun b => ?_⟩
    · unfold Z; split
      · exact r.req_zero co dr ‹_›
      · rfl
    · by_cases hb : b ∈ j.knobs
      · simpa only [Z,ite_eq_left hb] using! r.req_cd co dr hb
      · simpa only [Z,ite_eq_right hb] using! contDiffAt_const
  have offset t n s : Z t (.offset n s) = O t (.offset n s) := by
    unfold Z; split
    · rfl
    · next hb => exact off t _ fun a => hb a.1
  have gate t : GateShift j g M z (Z t) (H t) :=
    ⟨fun _ ha => set t _ ha, fun _ ha => funext fun _ => set t _ ha,
      fun _ ha => Matrix.ext fun i j => set t (.frame _ i j) ha, set t _ trivial,
      fun j => funext fun i => set t (.init i j) trivial⟩
  refine ⟨Z,c,fix,?_⟩
  filter_upwards [h Z c fix offset gate,
    (eventually_all_finset _).mpr (fun l hl => (dr l hl).shift)] with t a shift
  refine Retouched.success ⟨a,fun ha _ lo hi i => set t (.chart _ i _) ⟨ha,lo,hi⟩,
    fun ha _ hm => set t (.quotient ..) ⟨ha,hm⟩⟩ (fun l hl => ?_)
  obtain ⟨cd,e,sh⟩ := shift l hl
  refine ⟨_,cd,e,fun b => ?_,fun lo hi i => set t (.x l i _) ⟨hl,lo,hi⟩⟩
  filter_upwards [sh] with y hy
  have ev : linkEvent (Z t) l = linkEvent z l + tx 0 (d l t) := by
    rw [linkEvent,linkEvent,fix t (.linkTime l) (fun h => mem_knobs.mp h), ← tx_add,add_zero]
    exact congrArg _ (funext fun i => set t _ hl)
  have cut : linkCut (Z t) l y = linkCut z l (d l t + y) := by
    rw [linkCut,linkCut,ev,add_assoc, ← tx_add,add_zero]
  exact (congrArg ((S).U _ ∘ F t) cut).trans (hy b)

end Script

variable [CellAPI] [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]
variable [GaugeAPI] [Frame.IntrinsicAPI] [ChangeAPI] [CurvatureAPI] [ConformalAPI]

lemma gauge {j : Job} {k : MarkKit} {U g z p} {X : V 4 → V 4} {v : Met}
    (ht : j.tier = .top)
    (hw : k.Works j 1)
    (h : k.Mounted j U g z p)
    (hg : MetricOn (3 + j.loss) (interior U) g)
    (xp : Function.Periodic X (tx j.P 0))
    (xc : ∀ x ∈ interior U, ContDiffAt ℝ (3 + j.loss : ℕ) X x)
    (vp : Function.Periodic v (tx j.P 0))
    (he : ∀ x ∈ interior U,
      v x = fderiv ℝ g x (X x) + ((jacmat X x)ᵀ * g x + g x * jacmat X x) -
        (2 * X x 0) • g x) :
    Variation j U v ∧
      (∀ n ∈ j.c.nodes, k.dDetune j g v n = 0) ∧ k.dRed j g v = 0 ∧
      ∃ dz, (∀ a, a ∉ j.knobs → dz a = 0) ∧ ∀ r ∈ j.rows, k.dEval j g z v dz r = 0 := by
  have w := Make.warp hg h.accepts.periodic xp xc
  let G t := (Make.go X t).metric g
  have r : Script k j U g z p (fun t => (Make.go X t).f) (Make.undo X) G :=
    ⟨⟨⟨⟨hw,h.accepts,fun x hx => ⟨(hg x hx).1,(hg x hx).2.of_le (by norm_cast; omega)⟩⟩,h⟩,
      w.g0,w.metricPath.of_le (by omega)⟩,w,ht⟩
  have dg x (hx : x ∈ interior U) : HasDerivAt (fun t => G t x) (v x) 0 := by
    rw [he x hx]
    exact Make.deriv ((xc x hx).differentiableAt (by norm_cast; omega))
      ((hg x hx).2.differentiableAt (by norm_cast; omega))
  have hv := w.velocity vp dg
  obtain ⟨Z,c,f,e⟩ := r.replay
  have d a := ((c.cd a).differentiableAt (by decide)).hasDerivAt
  have d' := path r.base hv w.metricPath w.g0 dg
    (fun a _ => c.cd a) c.at_zero (fun a _ => d a)
  refine ⟨hv,fun n hn => (d'.detune hn).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    ((r.pinned hn).mono fun _ h => h.1)),
    d'.red.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
      (r.covariant.mono fun _ h => h.read_eq)),_,
    fun b hb => (d b).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
      (.of_forall fun t => f t b hb)),fun a ha => (d'.eval ha).unique ?_⟩
  exact (hasDerivAt_const _ _).congr_of_eventuallyEq (e.mono fun _ h => h a ha)

theorem provider [BridgeAPI] : TransitionAPI where
  linear := linear
  straight := straight
  path := path
  congr := congr
  privacy_detune := privacy_detune
  repeatP := repeatP
  gauge := gauge

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Mark.D.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.D
