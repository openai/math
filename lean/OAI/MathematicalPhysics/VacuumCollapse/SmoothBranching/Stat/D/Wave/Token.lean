module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Link
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatEgAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.BillBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ChartBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Intertwining in chart coordinates: from symbols to operators

The basic estimates on the lifted (first-order) system applied to a
wave synthesis. Also, the companion estimate using the elliptic
supplement. These estimates combine with the ring propagation results
to yield a local solver on one chart.

* `Token`: algebra to represent terms modulo tiny errors. Used in two
  ways: spatial (on a single slice) and spacetime.
* `Drive`: the symbol and generator data with the symbolic intertwining
  cancellation. `pass`: the spatial operator part of intertwining.
  `lift` gives a highly accurate (first order) solution up to the
  prescribed fee, on the cap.
* `Wheel`: unperturbed case, with spoke. `roll`: the spacetime
  operator estimate. This is the recombination of the elliptic
  supplement with the output of the intertwining formula (the latter
  now includes the transfer of a propagation defect).
  `ache_bill` is the resulting cost estimate on the error.
* `Wind`: with pilot, so long propagation. Build a single-chart
  solver (on the first-order system) for the half output: `flight`.
  `follows`, `stable`, `flight_bill`, `error_bill`. `Wheel.halves`
  for recombination.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 20000

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Matrix EAlg Render Micro Ultra Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "X" => V 3
local notation "M" => Mat 10 10

@[expose] public section

local notation "K" => capFreq
local notation "blend" => Mix.comp 0 0 0

section

variable [Freq] {p q A B : Hy ℝ}
variable {n : ℕ}
variable {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

structure Token (q : Hy ℝ) (f : Hy (V n → ι → ℂ))
    (a : Hy (MSym n ι κ)) (u : Hy (V n → κ → ℂ)) : Prop where
  reg : SymReg q a
  reads : u ≋ act K 0 a f

theorem fuzz_scalar {Z : Type*} {u v : Hy (Z → ι → ℂ)} {c : Hy ℂ}
    (h : u ≋ v) (hc : ‖c‖ ≲[poly] 1) : c • u ≋ c • v := by
  intro x
  simp only [Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul]
  fgrow [h.norm_sub x, hc]

namespace Token

variable {f : Hy (V n → ι → ℂ)} {a b : Hy (MSym n ι κ)} {u v : Hy (V n → κ → ℂ)}

theorem fuzz (h : Token q f a u) (he : v ≋ u) : Token q f a v :=
  ⟨h.reg, he.trans h.reads⟩

theorem adjust (h : Token q f a u) (he : Ev (v = u)) : Token q f a v :=
  h.fuzz (.of_eq he)

theorem change (h : Token q f a u) (ha : Ev (a = b)) (he : Ev (v = u)) : Token q f b v :=
  ⟨h.reg.congr ha, (h.adjust he).reads.trans
    (.of_eq (ha.mono fun h => congrArg (fun a => act K 0 a f) h))⟩

theorem make (ha : SymReg q a) : Token q f a (act K 0 a f) :=
  ⟨ha, .refl _⟩

theorem add (ha : Token q f a u) (hb : Token q f b v) : Token q f (a + b) (u + v) :=
  ⟨ha.reg.add hb.reg, by simpa only [map_add] using! ha.reads.add hb.reads⟩

theorem sub (ha : Token q f a u) (hb : Token q f b v) : Token q f (a - b) (u - v) :=
  ⟨ha.reg.sub hb.reg, by simpa only [map_sub] using! ha.reads.sub hb.reads⟩

theorem sum {τ : Type*} (s : Finset τ) {a : Hy (τ → MSym n ι κ)} {u : Hy (τ → V n → κ → ℂ)}
    (h : ∀ i, Token q f (a i) (u i)) :
    Token q f (∑ i ∈ s, a i) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨.zero, by simp only [map_zero]; exact .refl _⟩
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem smul {c : Hy ℂ} (ha : Token q f a u) (hc : ‖c‖ ≲[poly] 1) :
    Token q f (c • a) (c • u) := by
  refine ⟨ha.reg.const_smul hc, fun x => ?_⟩
  simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul]
  fgrow [ha.reads.norm_sub x, hc]

theorem mixed_pair [HardAPI] {a : Hy (MSym n κ σ)}
    (ha : SymReg q a) (hb : SymReg q b) (hq : Scale q) (hf : Safe f) :
    Token q f (mixed K blend a b) (act K 0 a (act K 0 b f)) :=
  ⟨ha.mixed hb hq _, HardAPI.act_comp ha hb hq 0 0 0 hf⟩

end Token

def mv : Matrix κ ι ℂ →L[ℝ] (ι → ℂ) →L[ℝ] κ → ℂ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (mulVecBilin ℝ ℝ)).toContinuousLinearMap

omit [Freq] in
theorem mv_cost (m : Hy (Matrix κ ι ℂ)) (v : Hy (ι → ℂ)) :
    ‖m *ᵥ v‖ ≲[Budget.base] ‖m‖ * ‖v‖ :=
  by
    have h := ((AllJetAt.const (x := (0 : Hy ℝ)) (b := .base) (.refl ‖m‖)).bilinear
      (mv (ι := ι) (κ := κ)) (.const (.refl ‖v‖))).val
    exact h

theorem mv_fuzz {Z : Type*} {u v : Hy (Z → ι → ℂ)} {m : Hy (Z → Matrix κ ι ℂ)}
    (hm : ∀ x : Hy Z, ‖m x‖ ≲[poly] 1) (h : u ≋ v) :
    (fun x => m x *ᵥ u x) ≋ fun x => m x *ᵥ v x := by
  intro x
  simp only [dist_eq_norm, ← mulVec_sub]
  fgrow [mv_cost (m x) (u x - v x), h.norm_sub x, hm x]

theorem Token.pos [HardAPI] [PacketAPI]
    {f : Hy (V n → ι → ℂ)} {a : Hy (MSym n ι κ)} {u : Hy (V n → κ → ℂ)}
    {m : Hy (V n → Matrix σ κ ℂ)}
    (h : Token q f a u) (hq : Scale q) (hf : Safe f) (hm : Low q m) :
    Token q f (fun z => m z.1 * a z) (fun x => m x *ᵥ u x) :=
  ⟨(hm.symReg hq).mat_mul h.reg, (mv_fuzz hm.reg.val h.reads).trans
    (HardAPI.pos_act_left hm h.reg hq hf)⟩

def spark (p k : ℝ) (a da : Matrix κ ι ℂ) : Matrix κ ι ℂ :=
  (p⁻¹ * k) • a + ih p • da

theorem ih_cost (p : Hy ℝ) : ‖ih p‖ ≲ₛ p⁻¹ := by
  simp only [ih, norm_smul, norm_neg, Complex.norm_I, mul_one]
  fgrow []

private theorem freq_reg (i : Fin n) :
    SymReg q (fun z : PS n => Complex.I * z.2 i) := by
  refine ⟨.of_forall fun _ _ _ => rfl, @capFreq _, capFreq_tame, fun _ ξ h => GoodAt.of_ξ (f := fun ξ => Complex.I * ξ i) ?_⟩
  have hK : 1 ≲ₛ K := by fgrow [Scale.one.cap]
  have hj : AllJetAt subpow K (fun v : V n => ξ + v) 0 :=
    (.add (.const (by fgrow [h])) ((AllJetAt.id (.const _)).mono hK))
  simp only [NiceAt, inv_one, one_smul]
  exact ((hj.apply i).map Complex.ofRealCLM).map (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)

theorem Token.sparkAct [HardAPI] {a : Hy (MSym n ι κ)} {f : Hy (V n → ι → ℂ)}
    (ha : SymReg q a) (hq : Scale q) (hp : Tame p) (hf : TReg f) (i : Fin n) :
    Token q f (fun z => spark p (z.2 i) (a z) (px i a z)) (ih p • pd i (act K 0 a f)) := by
  have h : SymReg q (fun z => (Complex.I * z.2 i) • a z) :=
    (freq_reg i).bilinear (ContinuousLinearMap.lsmul ℝ ℂ) ha
  refine ((Token.make (f := f) (h.add (ha.px hq i))).smul
    (c := ih p) (by fgrow [ih_cost p, hp, subpow_le_poly])).change (.of_forall fun [_] => funext fun z => ?_) ?_
  · rw [Pi.smul_apply, Pi.add_apply, smul_add, smul_smul,
      show ih p * (Complex.I * z.2 i) = (↑(p⁻¹ * z.2 i) : ℂ) by
        simp [ih]; linear_combination
          -((p:ℂ)⁻¹ * z.2 i) * Complex.I_mul_I, Complex.coe_smul]
    rfl
  · filter_upwards [HardAPI.pd_act ha hq 0 hf i, HardAPI.act_left_pd a hf i] with _ h g
    rw [h, g, add_comm, map_add]
    rfl

end

section

variable [Freq] {p q A B : Hy ℝ} {n : ℕ}

/-- If for each derivative we can represent the derivative action, we get
a representation for the full lifted system. Here one is also allowed
to adjust one derivative by a side term, as needed in the time direction. -/
theorem Token.writ [HardAPI] [PacketAPI]
    {f : Hy (V n → Ten ℂ)} {G : Hy Guide}
    {y k : Hy (V n → T)}
    {a e : Hy (MSym n SymIx JetIx)}
    {da : Hy (Ix → MSym n SymIx JetIx)}
    {u r : Hy (V n → Jets ℂ)}
    {du : Hy (Ix → V n → Jets ℂ)}
    (hq : Scale q) (hf : Safe f)
    (hc : Low q (fun x => G.C (y x)))
    (hQ : ∀ i, Low q (fun x => G.Q i (y x)))
    (ha : Token q f a u)
    (hi : ∀ i, Token q f
      (fun z => spark p (k z.2 i) (a z) (da i z) + if i = 0 then e z else 0)
      (fun x => du i x + if i = 0 then r x else 0)) :
    Token q f
      (fun z => G.P p (y z.1) (k z.2) * a z +
        ih p • (∑ i, G.Q i (y z.1) * da i z) + G.Q 0 (y z.1) * e z)
      (fun x => G.C (y x) *ᵥ u x +
        (∑ i, G.Q i (y x) *ᵥ du i x) + G.Q 0 (y x) *ᵥ r x) := by
  refine ((ha.pos hq hf hc).add (.sum Finset.univ fun i => (hi i).pos hq hf (hQ i))).change
    (.of_forall fun [_] => funext fun z => ?_) (.of_forall fun [_] => funext fun x => ?_)
  · simp only [Pi.add_apply, Finset.sum_apply, Guide.P, spark, Matrix.add_mul, Matrix.mul_add,
      Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_add_distrib, Finset.smul_sum,
      apply_ite (HMul.hMul _), Matrix.mul_zero]
    simp [add_assoc]
  · simp only [Pi.add_apply, Finset.sum_apply, mulVec_add, apply_ite (mulVec _), mulVec_zero,
      Finset.sum_add_distrib]
    simp [add_assoc]

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem split_yd {a : Sym E} (ha : Differentiable ℝ (Function.uncurry a)) (t : ℝ) :
    yd 0 a t = hTime a t ∧ ∀ i : Fin 3, yd i.succ a t = px i (a t) := by
  have hd (ξ : X) : Differentiable ℝ (fun y : T => a (y 0) (sp y, ξ)) :=
    ha.comp (f := fun y : T => (y 0, sp y, ξ)) (differentiable_pi.mp differentiable_id 0 |>.prodMk
      ((spCLM 3).differentiable.prodMk (differentiable_const _)))
  constructor
  · funext z
    simpa only [yd, hTime, tx_zero, sp_tx] using
      (hasDerivAt_tx_left (t := t) (x := z.1) (hd z.2 _)).deriv.symm
  · intro i
    funext z
    have h1 := (pd_tx_right (t := t) (x := z.1) (hd z.2 _) i).symm
    simp only [tx_zero, sp_tx] at h1
    have h2 : Differentiable ℝ (a t) := ha.comp (f := fun z => (t,z))
      ((differentiable_const _).prodMk differentiable_id)
    exact h1.trans (DFunLike.congr_fun
      ((h2 z).hasFDerivAt.comp (f := fun x => (x,z.2)) z.1
        ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))).fderiv (Pi.single i 1))

end

/-! ## Drive -/

structure Drive [Freq] (c : Hy Chart) (p q : Hy ℝ) (G : Hy Guide)
    (J : Hy Synth) (F L : Hy Gen) : Prop extends Linked c p q G J F L where
  valid : Chart.Valid c
  gap : Gap p q
  syn : Narrow c p q 1 J
  gen : Narrow c p q p F
  pay : Narrow c p q 1 L

/-- Normalized defect in propagation. -/
def cog (K' p : ℝ) (F : Gen) (z : CField) : CField :=
  ih p • (pd 0 z - send K' F z)

/-- First-order lifted error, also subtracting transfer of cog. -/
def burr (K' p : ℝ) (G : Guide) (J : Synth) (F L : Gen) (z : CField) (y : T) : Jets ℂ :=
  G.on p (send K' J z) y - G.Q 0 y *ᵥ send K' J (cog K' p F z) y +
    ((p⁻¹ ^ 2 * G.mask y) • (feed : Lift ℂ)) *ᵥ send K' L z y

def badge (K' p : ℝ) (G : Guide) (J : Synth) (F L : Gen) (t : ℝ) : MSym 3 SymIx JetIx :=
  fun w =>
    let y := tx t w.1
    G.P p y (tx 0 w.2) * J t w +
      ih p • (∑ i, G.Q i y * yd i J t w) +
      G.Q 0 y * (ih p • mixed K' blend (J t) (F t) w) +
      ((p⁻¹ ^ 2 * G.mask y) • (feed : Lift ℂ)) * L t w

def snap {E : Type} (t : ℝ) (f : T → E) (x : X) : E := f (tx t x)

theorem snap_send {ι : Type} (R t : ℝ) (a : ℝ → MSym 3 SymIx ι) (z : CField) :
    snap t (send R a z) = act R 0 (a t) (snap t z) := by
  funext x
  simp only [snap, send, tx_zero, sp_tx]; rfl

variable [Freq] {c : Hy Chart} {p q A B : Hy ℝ}
variable {G : Hy Guide} {J : Hy Synth} {F L : Hy Gen} {z : Hy CField}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Steady.low [PacketAPI] {m : Hy (T → E)}
    (h : Steady q m) (hq : Scale q) : Low q m :=
  h.2.low hq (.refl _) h.1

theorem Narrow.jointBand {a : Hy (Sym E)} (h : Narrow c p q A a)
    (g : Gap p q) (hA : Tame A) :
    Band p q A (asJoint a) :=
  TCompactBand.band_joint h.band (h.per.mono fun h =>
    (per_asJoint_iff.mp (fun η => h (sp η))).1) g.freq g.slow hA

theorem Narrow.send_low [HardAPI] [PacketAPI] {ι : Type} [Fintype ι]
    {a : Hy (ℝ → MSym 3 SymIx ι)} (h : Narrow c p q A a)
    (g : Gap p q) (hA : Tame A) (hz : Low p z) :
    Low p (send K a z) :=
  (h.jointBand g hA).reg.act_joint_low g.slow g.gap.bound g.freq.cap 0 hz

namespace Drive

theorem Jband (h : Drive c p q G J F L) (t : Hy ℝ) : TBand p q 1 J t :=
  (h.syn.band t).band h.gap.freq h.gap.slow .one

theorem Fband (h : Drive c p q G J F L) (t : Hy ℝ) : TBand p q p F t :=
  (h.gen.band t).band h.gap.freq h.gap.slow h.gap.freq.tame

variable [HardAPI] [PacketAPI]

private theorem tooth (h : Drive c p q G J F L) (hz : Low p z) (t : Hy ℝ) (i : Ix) :
    Token q (snap t z)
      (fun w => spark p (tx 0 w.2 i) (J t w) (yd i J t w) +
        if i = 0 then ih p • mixed K blend (J t) (F t) w else 0)
      (fun x => ih p • pd i (send K J z) (tx t x) +
        if i = 0 then -send K J (cog K p F z) (tx t x) else 0) := by
  have hp := h.gap.freq
  have hq := h.gap.slow
  have hs : Safe (snap t z) := (hz.slice t).safe hp
  have hj := (h.Jband t).reg
  have hed : Ev (Differentiable ℝ (Function.uncurry J)) := ev_forall.mpr fun w =>
    (((h.syn.band w.1).good w.2.1 w.2.2).cd hq.tame.nz hp.tame.nz hq.tame.nz 1).mono
      fun h => h.differentiableAt one_ne_zero
  have hd : Ev (Differentiable ℝ (send K J z)) :=
    ((h.syn.send_low h.gap .one hz).reg.cd 1).mono fun h => h.differentiable one_ne_zero
  cases i using Fin.cases
  case succ i =>
    refine (Token.sparkAct hj.slice hq hp.tame hs.reg i).change ?_ ?_
    · filter_upwards [hed] with _ h
      simp only [(split_yd h t).2, tx_succ, Fin.succ_ne_zero, ite_false, add_zero]
    · filter_upwards [hd] with _ h
      rw [← snap_send]
      funext x
      simp only [Fin.succ_ne_zero, ite_false, add_zero, Pi.smul_apply]
      rw [← pd_tx_right (h _)]
      rfl
  case zero =>
    refine (((Token.make (hj.hTime hq).slice).add (Token.mixed_pair hj.slice
      (h.Fband t).reg.slice hq hs)).smul (c := ih p)
      (by fgrow [ih_cost p, hp.tame, subpow_le_poly])).change ?_ ?_
    · filter_upwards [hed] with _ h
      funext w
      simp [(split_yd h t).1, spark, smul_add]
    · filter_upwards [hd, hj.act_deriv hq 0 hz.reg] with _ h h'
      funext x
      have he : pd 0 (send K J z) (tx t x) =
          act K 0 (hTime J t) (snap t z) x + act K 0 (J t) (snap t (pd 0 z)) x :=
        (hasDerivAt_tx_left (h _)).unique ((h' x).congr_of_eventuallyEq
          (.of_forall fun s => congrFun (snap_send K s _ _) x))
      have hc : snap t (cog K p F z) =
          ih p • (snap t (pd 0 z) - act K 0 (F t) (snap t z)) := by
        rw [← snap_send]; rfl
      rw [he, ite_eq_left rfl, show send _ _ _ _ = _ from congrFun (snap_send K t _ _) x,
        hc, map_smul, map_sub]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_add, smul_sub]
      abel

theorem pass (h : Drive c p q G J F L) (hz : Low p z) (t : Hy ℝ) :
    Token q (snap t z) (badge K p G J F L t) (snap t (burr K p G J F L z)) := by
  have hp := h.gap.freq
  have hq := h.gap.slow
  have hs : Safe (snap t z) := (hz.slice t).safe hp
  have hm : Low q (fun x => (p⁻¹ ^ 2 * G.mask (tx t x)) • (feed : Lift ℂ)) :=
    (((h.mask.low hq).slice t).const_smul ((hp.tame.inv.pow 2).1)).map
      ((ContinuousLinearMap.id ℝ ℝ).smulRight feed)
  have hu : Token q (snap t z) (J t) (snap t (send K J z)) :=
    (Token.make (h.Jband t).reg.slice).adjust (.of_forall fun [_] => snap_send ..)
  refine ((Token.writ (G := G) (y := tx t) (k := tx 0)
    (da := fun i => yd i J t) (e := ih p • mixed K blend (J t) (F t))
    (du := fun i x => ih p • pd i (send K J z) (tx t x))
    (r := -snap t (send K J (cog K p F z))) (p := p)
    hq hs ((h.C.low hq).slice t) (fun i => ((h.Q i).low hq).slice t) hu (h.tooth hz t)).add
    ((Token.make ((h.pay.band t).band hp hq .one).reg.slice).pos hq hs hm)).adjust ?_
  exact .of_forall fun [_] => by
    rw [← snap_send]
    funext x
    rw [Pi.add_apply, Pi.neg_apply, mulVec_neg]
    rfl

omit [PacketAPI] in
theorem tinyBadge [Later] (h : Drive c p q G J F L) (t : Hy ℝ)
    (x ξ : Hy X) (hm : ‖ξ‖ ≐[Chart.mid c] p) :
    GoodAt subpow p q ((p^580)⁻¹) (badge K p G J F L t) x ξ := by
  obtain ⟨n, hn, hb⟩ := h.error
  have he := ((h.Jband t).slice.mixError (h.Fband t).slice h.gap .one
    h.gap.freq.tame blend n).good x ξ (by fgrow [hm, h.valid.mid_subpow])
  have hu := ((GoodAt.of_x ((h.Q 0).2.slice t x)).mat_mul he).const_smul (ih_cost p)
  refine ((hb t x ξ hm).add (hu.mono (by fgrow [h.gap.freq.pos, hn]))).congr
    (.of_forall fun [_] => .of_forall fun w => ?_)
  simp only [badge, Guide.pass, mixError, Pi.sub_apply, mixTaylor, Finset.sum_apply,
    Matrix.mul_smul, Matrix.mul_sub, Matrix.smul_mul, smul_sub]
  abel

end Drive

/-! ## Spoke -/

structure Wheel [Freq] (c : Hy Chart) (p : Hy ℝ) (G : Hy Guide)
    (J : Hy Synth) (F : Hy Gen) (s : Hy Spoke) : Prop
    extends Drive c p 1 G J F 0 where
  turns : Turns c p G J s

def half (s : Spoke) : MSym 4 SymIx SymIx :=
  fun w => s.share w • 1

def crank (K' p : ℝ) (G : Guide) (J : Synth) (s : Spoke) (f : CField) (y : T) : Jets ℂ :=
  G.on p (act K' 0 s.E f) y + G.Q 0 y *ᵥ send K' J (act K' 0 s.V f) y -
    feed *ᵥ act K' 0 (half s) f y

def imprintBack (K' p : ℝ) (G : Guide) (J : Synth) (s : Spoke) : MSym 4 SymIx JetIx :=
  fun w =>
    G.P p w.1 w.2 * s.E w +
      ih p • (∑ i, G.Q i w.1 * px i s.E w) +
      G.Q 0 w.1 * mixed K' blend (asJoint J) s.V w -
      feed * half s w

variable {s : Hy Spoke}

namespace Wheel

theorem vband (h : Wheel c p G J F s) : Band p 1 1 s.V :=
  h.turns.V.band h.gap.freq .one .one

theorem eband (h : Wheel c p G J F s) : Band p 1 1 s.E :=
  h.turns.E.band h.gap.freq .one .one

theorem halfBand (h : Wheel c p G J F s) : CompactBand p 1 1 (half s) :=
  h.turns.share.map ((ContinuousLinearMap.id ℝ ℝ).smulRight 1)

theorem jband (h : Wheel c p G J F s) : Band p 1 1 (asJoint J) :=
  h.syn.jointBand h.gap .one

theorem roll [HardAPI] [PacketAPI] {f : Hy CField}
    (h : Wheel c p G J F s) (hf : Low p f) :
    Token 1 f (imprintBack K p G J s) (crank K p G J s f) := by
  have hp := h.gap.freq
  have hs := hf.safe hp
  have hv := h.vband.reg.act_low .one hp.lower 0 hf
  have hm : Token 1 f (mixed K blend (asJoint J) s.V) (send K J (act K 0 s.V f)) :=
    (Token.mixed_pair h.jband.reg h.vband.reg .one hs).fuzz
      (HardAPI.act_joint h.jband.reg .one 0 (hv.safe hp)).symm
  have hl : Low 1 (fun _ : T => (feed : Lift ℂ)) := .const .one (.const _)
  refine (Token.writ (G := G) (y := id) (k := id) (da := fun i => px i s.E)
    (e := mixed K blend (asJoint J) s.V)
    (du := fun i => ih p • pd i (act K 0 s.E f))
    (r := send K J (act K 0 s.V f)) (p := p)
    .one hs (h.C.low .one) (fun i => (h.Q i).low .one) (Token.make h.eband.reg) ?_).sub
    ((Token.make (h.halfBand.band hp .one .one).reg).pos .one hs hl)
  intro i
  have ht := Token.sparkAct h.eband.reg .one hp.tame hf.reg i
  by_cases hi : i = 0
  · simpa only [ite_eq_left hi] using! ht.add hm
  · simpa only [ite_eq_right hi, add_zero] using! ht

theorem tinyBack [Later] [HardAPI] (h : Wheel c p G J F s)
    (y ξ : Hy T) (hm : ‖ξ‖ ≐[Chart.mid c] p) :
    GoodAt subpow p 1 p⁻¹ (imprintBack K p G J s) y ξ := by
  have hm' : ‖ξ‖ ≐ₛ p := by fgrow [hm, h.valid.mid_subpow]
  have hQ (i : Ix) : GoodAt subpow p 1 1 (fun w => G.Q i w.1) y ξ :=
    .of_x ((h.Q i).2 y)
  have he := (h.jband.mixError h.vband h.gap .one .one blend 1).good y ξ hm'
  have hd : GoodAt subpow p 1 1 (fun w => ∑ i, G.Q i w.1 * px i s.E w) y ξ :=
    GoodAt.sum fun i _ => ((hQ i).mat_mul
      ((h.eband.px h.gap.freq .one i).good y ξ hm')).mono (by fgrow [])
  refine (((h.turns.error y ξ hm).add ((hd.const_smul (ih_cost p)).mono (by fgrow []))).add
    (((hQ 0).mat_mul he).mono (by fgrow []))).congr (.of_forall fun [_] => .of_forall fun w => ?_)
  simp only [imprintBack, half, Guide.back, mixError, mixTaylor, Finset.sum_range_one,
    mixTerm_zero, Pi.sub_apply, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_sub]
  abel

end Wheel

/-! ## The wave estimate -/

theorem on_mid [Later] {n : ℕ} {f : Hy (V n → Ten ℂ)} {a : Hy (PS n → E)}
    (hc : Chart.Valid c) (hp : Scale p) (hf : Packed (Chart.mid c) p f)
    (ha : ∀ x ξ : Hy (V n), ‖ξ‖ ≐[Chart.mid c] p → GoodAt subpow p q A a x ξ) :
    BandOn p q A a f :=
  .of_low (hf.packet hc.mid_subpow).low hp fun _ hk x ξ h =>
    ha x ξ (norm_of_gap (hf.spect hk) (by fgrow [hc.mid_subpow, h]))

theorem pay_add {Z : Type*} [SeminormedAddCommGroup Z] {x y z : Hy Z}
    (hx : ‖x‖ ≲ₛ A) (hy : ‖y‖ ≲ₛ A) (he : Ev (z = x + y)) :
    ‖z‖ ≲ₛ A := by
  have ht : Ev (‖z‖ ≤ ‖x‖ + ‖y‖) := he.mono fun h => by rw [h]; exact norm_add_le ..
  fgrow [hx, hy, ht]

theorem Drive.cog_reg [HardAPI] [PacketAPI]
    (h : Drive c p q G J F L) (hz : Low p z) : TReg (cog K p F z) :=
  ((((hz.pd 0).sub (h.gen.send_low h.gap h.gap.freq.tame hz)).bundle.csmul
    (by fgrow [ih_cost p, h.gap.freq.tame, subpow_le_poly])).low.reg)

theorem Drive.lift [Later] [HardAPI] [PacketAPI] [SymbolAPI]
    (h : Drive c p q G J F L) (hz : Carried c p F z) (y : Hy T) (hy : Ev (y 0 ∈ propCap)) :
    ‖G.on p (send K J z) y +
      ((p⁻¹ ^ 2 * G.mask y) • (feed : Lift ℂ)) *ᵥ send K L z y‖ ≲ₛ (p^550)⁻¹ := by
  have hp := h.gap.freq
  have hq := h.gap.slow
  have hT := (hp.tame.pow 550).inv
  have hs : ‖send K J (cog K p F z) y‖ ≲ₛ (p^550)⁻¹ := by
    simpa only [one_mul] using! (h.syn.band (y 0)).slice.ballSym.left_point hp hq .one le_rfl
      ((h.cog_reg hz.low).slice (y 0)) hT (x := sp y) (fun x _ => by
        simp only [cog, Pi.smul_apply, Pi.sub_apply, norm_smul]
        fgrow [hz.defect (y := tx (y 0) x) hy, ih_cost p, hp.lower])
  have hs' := (mv_cost (G.Q 0 y) (send K J (cog K p F z) y))
  have hb : ‖burr K p G J F L z y‖ ≲ₛ (p^550)⁻¹ := by
    have ht := h.pass hz.low (y 0)
    have hf := (ht.reads.norm_sub (sp y)).small hT
    have hi := ht.reg.act_point h.gap (hp.tame.pow 580).inv
      (on_mid h.valid hp (hz.packed hy) (h.tinyBadge (y 0))) 0 (hp.tame.pow 10)
      (x := sp y) (fun _ _ => hz.size _)
    simp only [snap, tx_sp] at hf hi
    exact pay_add hf (hi.trans (by fgrow [hp.lower])) (.of_forall (sub_add_cancel _ _).symm)
  refine pay_add (y := G.Q 0 y *ᵥ send K J (cog K p F z) y) hb ?_ (.of_forall fun [_] => ?_)
  · fgrow [hs, hs', ((h.Q 0).2 y).val]
  · unfold burr
    abel

/-- Spatial support in a time cap. -/
def Follows (c : Hy Chart) (g : Hy (T → E)) : Prop :=
  ∀ {t : Hy ℝ} {x : Hy X}, Ev (t ∈ propCap) →
    ¬ Tiny ‖g (tx t x)‖ → Chart.Reach c t x

omit [NormedSpace ℝ E] in
theorem Follows.add {f g : Hy (T → E)}
    (hf : Follows c f) (hg : Follows c g) : Follows c (f + g) := by
  intro t x ht h
  by_contra hr
  have hf : Tiny ‖f (tx t x)‖ := not_not.mp fun hn => hr (hf ht hn)
  have hg : Tiny ‖g (tx t x)‖ := not_not.mp fun hn => hr (hg ht hn)
  exact h ((hf.add hg).of_bound (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_add_le ..))))

theorem Drive.send_follows [Later] [SymbolAPI] [PacketAPI]
    (h : Drive c p q G J F L) (hz : Low p z) (hf : Follows c z) :
    Follows c (send K J z) := by
  intro t x ht hn
  by_contra hr
  simp only [send, tx_zero, sp_tx] at hn
  refine hn ((h.syn.band t).slice.ballSym.left_point_tiny h.gap.freq h.gap.slow .one
    (hz.slice t).reg fun y hy => ?_)
  by_contra hu
  exact hr ((hf ht hu).near h.valid (by simp only [sub_self]; fgrow [])
    (by fgrow [hy, h.gap.high.large]))

/-! ## Cost estimates with spoke -/

def rise (K' : ℝ) (J : Synth) (s : Spoke) (z f : CField) : T → Jets ℂ :=
  send K' J z + act K' 0 s.E f

def ache (K' p : ℝ) (G : Guide) (J : Synth) (s : Spoke) (z f : CField) (y : T) : Jets ℂ :=
  G.on p (rise K' J s z f) y - feed *ᵥ act K' 0 (half s) f y

/-- A driven flight, at the cost of one power of p. -/
structure Steered (c : Hy Chart) (p : Hy ℝ) (F : Hy Gen) (s : Hy Spoke) (z f : Hy CField) :
    Prop where
  source : Packed (Chart.mid c) p f
  packet : Packet p z
  snap_mid {t : Hy ℝ} : Ev (t ∈ propCap) → Packed (Chart.mid c) p (snap t z)
  equation {t : Hy ℝ} : Ev (t ∈ propCap) → snap t (cog K p F z) ≋ snap t (act K 0 s.V f)

section

variable [PacketAPI]

theorem drive_packet {u : Hy (T → Jets ℂ)} (h : Drive c p q G J F L)
    (hu : Packet p u) :
    Packet p (G.on p u) := by
  have hw : Packet p (∑ i, fun y => G.Q i y *ᵥ (ih p • pd i u y)) := by
    refine Packed.sum fun i _ => ?_
    have hp : Packet p (ih p • pd i u) :=
      (((hu.pd i).bundle.csmul
        (by fgrow [ih_cost p, h.gap.freq.tame, subpow_le_poly])).packet trivial h.gap.high)
    exact hp.bilinear mv.flip ((h.Q i).low h.gap.slow) h.gap.gap le_rfl
  refine ((hu.bilinear mv.flip (h.C.low h.gap.slow) h.gap.gap le_rfl).add hw).congr
    (.of_forall fun [_] => funext fun y => ?_)
  rw [Pi.add_apply, Finset.sum_apply]; rfl

variable [HardAPI] {f : Hy CField}

theorem Drive.send_packet (h : Drive c p q G J F L) (hz : Packet p z) :
    Packet p (send K J z) :=
  have hj := (h.syn.jointBand h.gap .one).reg
  (hj.act_packet h.gap 0 hz).fuzz (h.syn.send_low h.gap .one hz.low).reg
    (HardAPI.act_joint hj h.gap.slow 0 (hz.low.safe h.gap.freq))

namespace Wheel

theorem rise_packet (h : Wheel c p G J F s) (hz : Packet p z) (hf : Packet p f) :
    Packet p (rise K J s z f) :=
  (h.toDrive.send_packet hz).add (h.eband.reg.act_packet h.gap 0 hf)

theorem ache_packet (h : Wheel c p G J F s) (hz : Packet p z) (hf : Packet p f) :
    Packet p (ache K p G J s z f) :=
  (drive_packet h.toDrive (h.rise_packet hz hf)).sub
    (((h.halfBand.band h.gap.freq .one .one).reg.act_packet h.gap 0 hf).map (mv feed))

theorem ache_cap [Later] (h : Wheel c p G J F s) (k : Steered c p F s z f)
    {t : Hy ℝ} (ht : Ev (t ∈ propCap)) :
    snap t (ache K p G J s z f) ≋
      snap t (act K 0 (imprintBack K p G J s) f) +
        act K 0 (badge K p G J F 0 t) (snap t z) := by
  have hf : TReg f := k.source.reg
  -- roll needs source low
  have hv := h.vband.reg.act_reg .one 0 hf
  have he := h.eband.reg.act_reg .one 0 hf
  have hz := k.packet.low
  have hi := (h.Jband t).reg.slice.act_fuzz .one 0
    ((h.toDrive.cog_reg hz).slice t) (hv.slice t) (k.equation ht)
  have hj : snap t (send K J (cog K p F z)) ≋ snap t (send K J (act K 0 s.V f)) := by
    simp only [snap_send]; exact hi
  have hQ (x : Hy X) := ((h.Q 0).low .one).reg.val (tx t x)
  let sel : Hy (CField → X → Jets ℂ) := fun g x => G.Q 0 (tx t x) *ᵥ send K J g (tx t x)
  have hsel : sel (cog K p F z) ≋ sel (act K 0 s.V f) := mv_fuzz hQ hj
  have hsp := (h.toDrive.pass hz t).reads
  have hro := (h.roll (k.source.packet h.valid.mid_subpow).low).reads.comp (tx t)
  refine Fuzz.trans ?_ (hro.add hsp)
  rw [← Fuzz.sub_zero_iff]
  refine Fuzz.trans (.of_eq ?_) (Fuzz.sub_zero_iff.mpr hsel)
  filter_upwards [(h.toDrive.send_packet k.packet).reg.cd 1, he.cd 1] with _ ha hb
  have hs (y : T) : G.on p (rise K J s z f) y =
      G.on p (send K J z) y + G.on p (act K 0 s.E f) y := by
    simp only [Guide.on, rise, Pi.add_apply,
      pd_add (ha.differentiable one_ne_zero _) (hb.differentiable one_ne_zero _),
      mulVec_add, smul_add, Finset.sum_add_distrib]
    abel
  funext x
  have hp : send K (0 : Gen) z (tx t x) = 0 := by
    simp [send]
  simp only [Pi.sub_apply, Pi.add_apply, snap, Function.comp_apply, ache, crank, burr, hs, hp,
    mulVec_zero, sel]
  abel

end Wheel

end

def rtc (t : ℝ) : ℝ := t - ⌊t + 1/2⌋

def guard (G' : Guide) : Prop :=
  ∀ t : ℝ, rtc t ∉ propCap →
    ∀ x, G'.C (tx t x) = 0 ∧ ∀ i, G'.Q i (tx t x) = 0

omit [Freq] in
theorem guard_guide {c : Chart} (h : c.Works) (p : ℝ) (d : Core) (j : ℤ) (w : Tensor) :
    guard (guide c p d j w) := by
  intro t ht x
  have hz : pad c (tx t x) = 0 := by
    by_contra hn
    obtain ⟨ha,-⟩ := h.cut_mem (by constructor <;> norm_num : Chart.Width (1/10) (11/100)) hn
    change |rtc t| ≤ _ at ha
    rw [abs_le] at ha
    exact ht ⟨by linarith [ha.1], by linarith [ha.2]⟩
  simp [guide, hz]

section

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {I : Hy Type} [Testable I] {τ : Tariff subpow I}
variable [SymbolAPI] [HardAPI]

theorem bill_act {a : Hy (MSym 4 ι κ)} {f : Family (I → T → ι → ℂ)}
    (g : Gap p q) (ha : Band p q 1 a) (hf : τ.Bill True p f A) :
    τ.Bill True p (fun i => act K 0 a (f i)) A :=
  have hp (i : Family I) := (hf.bundle i).packet trivial g.high
  ⟨hf.scale, hf.tame, fun i => (ha.reg.act_packet g 0 (hp i)).bundle,
    by
      simpa only [one_mul] using ha.reg.act_slice g .one
        (fun i => ha.on_packet (hp i) hf.scale) 0 hf.tame hf.cost⟩

namespace Wheel

variable [PacketAPI]
variable {f z : Family (I → CField)}

theorem rise_bill (h : Wheel c p G J F s) (hf : τ.Bill True p f A)
    (hz : τ.Bill True p z (p*A)) :
    τ.Bill True p (fun i => rise K J s (z i) (f i)) (p*A) := by
  have hj := bill_act h.gap h.jband hz
  have hs (i : Family I) := h.toDrive.send_packet ((hz.bundle i).packet trivial h.gap.high)
  have hw : τ.Bill True p (fun i => send K J (z i)) (p*A) :=
    ⟨hz.scale, hz.tame, fun i => (hs i).bundle,
      hj.cost.fuzz hj.tame (fun i => (hj.low i).reg) (fun i => (hs i).reg)
        fun i => HardAPI.act_joint h.jband.reg .one 0 ((hz.low i).safe hz.scale)⟩
  exact hw.add ((bill_act h.gap h.eband hf).trans (by fgrow [hz.scale.lower]) hz.tame)

theorem ache_bill [Later] (h : Wheel c p G J F s) (hg : Ev (guard G))
    (hf : τ.Bill True p f A) (hz : τ.Bill True p z (p*A))
    (k : ∀ i : Family I, Steered c p F s (z i) (f i)) :
    τ.Bill True p (fun i => ache K p G J s (z i) (f i)) (A/p) := by
  have hp := hf.scale
  have htame := hf.tame.div hp.tame
  have hu (i : Family I) := h.ache_packet (k i).packet ((hf.bundle i).packet trivial h.gap.high)
  refine ⟨hp, htame, fun i => (hu i).bundle, ?_⟩
  have hr := (h.roll (f := 0) .zero).reg
  have hv (i : Family I) := hr.act_reg .one 0 (hf.low i).reg
  have hb := (hr.act_slice h.gap hp.tame.inv
    (fun i => on_mid h.valid hp (k i).source h.tinyBack) 0 hf.tame hf.cost).trans
      (B := A/p) (by fgrow [])
  have cap (t : Hy ℝ) (ht : Ev (t ∈ propCap)) :
      τ.FieldCost (fun i => snap t (ache K p G J s (z i) (f i))) (A/p) := by
    have hs := (h.toDrive.pass (z := 0) .zero t).reg
    have ha := (hb t).add ((hs.act_field h.gap (hp.tame.pow 580).inv
      (fun i => on_mid h.valid hp ((k i).snap_mid ht) (h.toDrive.tinyBadge t)) 0 hz.tame
      (hz.cost t)).trans (by fgrow [hp.lower]))
    exact ha.fuzz htame
      (fun i => ((hv i).slice t).add (hs.act_reg .one 0 (((k i).snap_mid ht).reg)))
      (fun i => (hu i).reg.slice t) (fun i => (h.ache_cap (k i) ht).symm)
  intro t
  by_cases ht : Ev (rtc t ∈ propCap)
  · refine (cap (rtc t) ht).fuzz htame (fun i => (hu i).reg.slice _) (fun i => (hu i).reg.slice t)
      fun i => .of_eq ?_
    filter_upwards [(hu i).reg.per] with _ hi
    simpa only [rtc, mul_one, Int.cast_neg, sub_eq_add_neg] using!
      (periodic_slice hi).int_mul (-⌊t+1/2⌋) t
  · refine (hb t).fuzz htame (fun i => (hv i).slice t) (fun i => (hu i).reg.slice t) fun i =>
      ((h.roll (hf.low i)).reads.symm.comp (tx t)).trans (.of_eq ?_)
    filter_upwards [hg, ev_not.mpr ht] with _ hg ht
    funext x
    obtain ⟨hc, hq⟩ := hg t ht x
    simp [Function.comp, ache, crank, Guide.on, hc, hq]

end Wheel

end

/-! ## Flight -/

open Set

/-- A source: effective spectrum at mid frequencies, and effective
support inside reach (up to positional halos) over the cap. -/
structure Signal (c : Hy Chart) (p : Hy ℝ) (f : Hy CField) : Prop where
  packed : Packed (Chart.mid c) p f
  halo {t : Hy ℝ} {x : Hy X} {y : Hy T} :
    Ev (t ∈ propCap) → ‖y - tx t x‖ ≺ₛ 1 → ¬ Tiny ‖f y‖ → Chart.Reach c t x

structure Wind (c : Hy Chart) (p : Hy ℝ) (G : Hy Guide) (J : Hy Synth)
    (F : Hy Gen) (s : Hy Spoke) (g : Hy Tensor) (j : Hy ℤ) : Prop
    extends Wheel c p G J F s where
  pilot : Chart.Pilot c g
  left : Left c p subpow (phase c p g j) F

def beamOp (R : ℝ) (c : Chart) (p : ℝ) (F : Gen) (t : ℝ) : FOp 3 SymIx SymIx :=
  projOp (box c p) ∘ₗ op R 0 (F t) ∘ₗ projOp (box c p)

def flare (R p : ℝ) (s : Spoke) : CField →ₗ[ℂ] CField :=
  p • Complex.I • act R 0 s.V

section

variable [Duhamel]

def launchZ (R : ℝ) (c : Chart) (p : ℝ) (F : Gen) (s : Spoke) : CField →ₗ[ℂ] CField :=
  Duhamel.solve (box c p) (beamOp R c p F) ∘ₗ (LinearMap.prod 0 (flare R p s))

def sendL {ι : Type} (R : ℝ) (a : ℝ → MSym 3 SymIx ι) :
    CField →ₗ[ℂ] (T → ι → ℂ) where
  toFun := send R a
  map_add' f g := funext fun y =>
    congrFun (map_add (act R 0 (a (y 0))) (snap (y 0) f) (snap (y 0) g)) (sp y)
  map_smul' x f := funext fun y =>
    congrFun (map_smul (act R 0 (a (y 0))) x (snap (y 0) f)) (sp y)

def flight (R : ℝ) (c : Chart) (p : ℝ) (J : Synth) (F : Gen) (s : Spoke) :
    CField →ₗ[ℂ] (T → Jets ℂ) :=
  (sendL R J ∘ₗ launchZ R c p F s) + act R 0 s.E

end

variable {f : Hy CField}

theorem Signal.packet [Later] (hf : Signal c p f) (hc : Chart.Valid c) :
    Packet p f := hf.packed.packet hc.mid_subpow

theorem Signal.act_follows [SymbolAPI] {ι : Type} [Fintype ι]
    {a : Hy (MSym 4 SymIx ι)}
    (hf : Signal c p f) (hp : High p) (ha : CompactBand p 1 1 a) :
    Follows c (act K 0 a f) := by
  intro t x ht hn
  by_contra hr
  refine hn (ha.ballSym.left_point_tiny hp.scale .one .one hf.packed.reg fun y hy => ?_)
  by_contra hu
  exact hr (hf.halo ht (by fgrow [hy, hp.large]) hu)

namespace Wheel

theorem flare_packet [HardAPI]
    (h : Wheel c p G J F s) (hf : Packet p f) :
    Packet p (flare K p s f) :=
  ((h.vband.reg.act_packet h.gap 0 hf).map
    (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)).const_smul h.gap.freq.tame.1

theorem flare_follows [SymbolAPI]
    (h : Wheel c p G J F s) (hf : Signal c p f) :
    Follows c (flare K p s f) := by
  intro t x ht hn
  refine hf.act_follows h.gap.high h.turns.V ht fun hu => hn ?_
  change Tiny ‖p • Complex.I • act K 0 s.V f (tx t x)‖
  simp only [norm_smul, Complex.norm_I]
  fgrow [hu, h.gap.freq.tame]

theorem flare_snap [Later] [PacketAPI] [HardAPI]
    (h : Wheel c p G J F s) (hf : Signal c p f) (t : Hy ℝ) :
    Packed (Chart.mid c) p (snap t (flare K p s f)) := by
  suffices hs : Packed (Chart.mid c) p (snap t (act K 0 s.V f)) from
    (hs.map (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)).const_smul h.gap.freq.tame.1
  refine (h.vband.reg.act_reg .one 0 hf.packed.reg).packed_slice_iff.mpr (fun k hk => ?_) t
  obtain ⟨l, hl, he, _, y, hn⟩ := h.vband.reg.act_spect .one 0 hf.packed.reg hk
  simp only [qtCenter, zero_smul, add_zero] at hn
  have hm := hf.packed.spect hl
  have hV (ξ : Hy T) (hv : ¬ Tiny ‖s.V (y,ξ)‖) : Ev (s.V (y,ξ) ≠ 0) := by
    exact ev_not.mpr (fun h => hv (.of_zero (h.mono fun e => by rw [e, norm_zero])))
  have hz : ‖sp (freq l)‖ ≐[Chart.mid c] p := by
    rcases hn with hn | hn
    · exact h.turns.freq y _ hm (hV _ hn)
    · simpa only [sp_neg, norm_neg] using
        h.turns.freq y (-freq l) (by simpa only [norm_neg]) (hV _ hn)
  refine norm_of_gap hz ?_
  have hs : Ev (‖sp (freq k) - sp (freq l)‖ ≤ ‖freq k - freq l‖) :=
    .of_forall (norm_sp_le (freq k - freq l))
  fgrow [he, hs, h.gap.gap, h.valid.mid_subpow]

end Wheel

variable {g : Hy Tensor} {j : Hy ℤ}

namespace Wind

local notation "H" => (c.ham g j)
local notation "S" => (box c p)
local notation "path" => ray (c.ham g j)

theorem ring (h : Wind c p G J F s g j)
    {W : Hy Gen} (hw : Centered c p (phase c p g j) F W) :
    RingEvolution p S W (beamOp K c p F) :=
  ⟨h.gap.high, fun t _ => hw.ring t, hw.quant.mono fun he t _ => by
    rw [beamOp, ← he]
    rfl⟩

variable [Later]

omit [Later] in
private theorem shift_end {x y : Hy X}
    (hm : Chart.mid c ≤ subpow) (hx : ‖x‖ ≐[Chart.mid c] p) (hy : ‖x - y‖ ≺ₛ p) :
    ‖y‖ ≐[Chart.mid c] p :=
  norm_of_gap hx (by
    have he : Ev (‖x-y‖ = ‖y-x‖) := .of_forall (norm_sub_rev ..)
    fgrow [he, hy, hm])

omit [Freq] [Later] in
private theorem cap_inside : propCap ⊆ propInterval :=
  Icc_subset_Icc (by norm_num) (by norm_num)

variable [HardAPI] [PacketAPI] [SymbolAPI] {W : Hy Gen}

theorem reach_end (h : Wind c p G J F s g j)
    (hw : Centered c p (phase c p g j) F W) (hf : Signal c p f)
    {t r : Hy ℝ} (ht : Ev (t ∈ propCap)) {z : Hy (PS 3)}
    (hz : Departure p 0 (flare K p s f) t r z) :
    GoodRay subpow 1 p H S W r z t ∧
      Chart.Reach c t (path r z t).1 ∧ ‖(path r z t).2‖ ≐[Chart.mid c] p := by
  rcases hz with ⟨_, ⟨x, hx, _⟩, _⟩ | ⟨hr, ⟨x, hx, hgap⟩, k, hk, hkz⟩
  · exact (hx (.of_zero (.of_forall (by simp)))).elim
  have hm := h.valid.mid_subpow
  have hr' : Ev (r ∈ propCap) := by
    filter_upwards [ht, hr] with _ h1 h2
    exact (ordConnected_Icc.uIcc_subset (by constructor <;> norm_num) h1) h2
  have hs := (h.toWheel.flare_follows hf hr' hx).near h.valid
    (s := r) (by simp only [sub_self]; fgrow []) hgap
  have hz : ‖z.2‖ ≐[Chart.mid c] p :=
    shift_end hm ((h.toWheel.flare_snap hf r).spect hk) hkz
  have hz' : ‖z.2‖ ≐ₛ p := by fgrow [hz, hm]
  have hn : Ev (‖z.2‖ ≠ 0) := by fgrow [hz', h.gap.freq.pos]
  have ht' : t ≲ 1 := by
    have hb := ht.mono (fun h => And.intro h.1 h.2)
    fgrow [hb]
  have hage := h.valid.age_le_mid ht'
  have trip := h.pilot.trip j hr (ht.mono fun ht => cap_inside ht) hs
    (hn.mono fun hn => norm_ne_zero_iff.mp hn)
  have hfq {u : Hy ℝ} (hu : Ev (u ∈ uIcc r t)) :
      ‖(path r z u).2‖ ≐[Chart.mid c] p := by fgrow [trip.freq hu, hage, hz]
  have hfq' {u : Hy ℝ} (hu : Ev (u ∈ uIcc r t)) :
      ‖(path r z u).2‖ ≐ₛ p := by fgrow [hfq hu, hm]
  have hend : Ev (t ∈ uIcc r t) := .of_forall right_mem_uIcc
  refine ⟨⟨fun _ => hfq', fun _ _ =>
    trip.flow_fast (hage.trans hm) h.gap.freq.pos hz' h.valid.dSub.1, ?_,
    fun u hu => box_clear h.valid h.gap.high (hfq hu)⟩, trip.reach hend, hfq hend⟩
  intro u hu
  exact (matches_ham h.valid h.gap.high (hfq hu)
    (hw.good _ sharp_le le_rfl h.left u _ (hfq' hu))).rescale
      (h.valid.dPos.mono fun h => h.ne') h.gap.freq.tame.nz h.valid.dSub.1

variable [CenterAPI] [Duhamel] [DuhamelAPI]

omit [SymbolAPI] [PacketAPI] in
theorem solution (h : Wind c p G J F s g j) (hf : Packet p f) :
    RingSolution p S (beamOp K c p F) 0 (flare K p s f) (launchZ K c p F s f) := by
  obtain ⟨_, hw⟩ := CenterAPI.center h.valid h.gap.high h.left
  exact (h.ring hw).solution .zero (h.toWheel.flare_packet hf).low

theorem route [TravelAPI] (h : Wind c p G J F s g j) (hf : Signal c p f)
    {t : Hy ℝ} (ht : Ev (t ∈ propCap)) :
    Packed (Chart.mid c) p (snap t (launchZ K c p F s f)) ∧
      ∀ x : Hy X, ¬ Tiny ‖launchZ K c p F s f (tx t x)‖ → Chart.Reach c t x := by
  obtain ⟨_, hw⟩ := CenterAPI.center h.valid h.gap.high h.left
  have hp := hf.packet h.valid
  have hs := (h.ring hw).travel (h.pilot.smooth j) .zero (h.toWheel.flare_packet hp).low
    (ht.mono fun ht => cap_inside ht)
    (fun _ _ hd => (h.reach_end hw hf ht hd).1)
  refine ⟨⟨(h.solution hp).packet.reg.slice t, fun k hk => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨r, y, hd, hy⟩ := hs.spect hk
    have hq := (h.reach_end hw hf ht hd).2.2
    rcases hy with hy | hy
    · exact shift_end h.valid.mid_subpow hq hy
    · simpa only [norm_neg] using shift_end (y := -freq k) h.valid.mid_subpow hq
        (by simpa only [sub_neg_eq_add])
  · obtain ⟨r, y, hd, hy⟩ := hs.pos hx
    exact (h.reach_end hw hf ht hd).2.1.near h.valid
      (by simp only [sub_self]; fgrow []) hy

theorem follows [TravelAPI] (h : Wind c p G J F s g j) (hf : Signal c p f) :
    Follows c (flight K c p J F s f) :=
  Follows.add (h.toDrive.send_follows (h.solution (hf.packet h.valid)).packet.low
    (fun ht hx => (h.route hf ht).2 _ hx))
      (hf.act_follows h.gap.high h.turns.E)

theorem steering [TravelAPI] (h : Wind c p G J F s g j) (hf : Signal c p f) :
    Steered c p F s (launchZ K c p F s f) f := by
  have hz := h.solution (hf.packet h.valid)
  refine ⟨hf.packed, hz.packet, fun ht => (h.route hf ht).1, fun {t} ht => ?_⟩
  have he := hz.equation_fuzz h.gap h.valid.mid_subpow ht (h.Fband t).reg.slice
    (θ := 0) (.of_forall rfl) (h.route hf ht).1 (h.toWheel.flare_snap hf t)
    (fun k hk i => ann_of_mid h.valid h.gap.high (by norm_num) hk)
  have he' := he.sub (.refl (act K 0 (F t) (snap t (launchZ K c p F s f))))
  have he'' := fuzz_scalar he' (c := ih p) (by fgrow [ih_cost p, h.gap.freq.tame, subpow_le_poly])
  refine Fuzz.trans (.of_eq (.of_forall fun [_] => ?_)) (he''.trans (.of_eq ?_))
  · rw [← snap_send]
    rfl
  · filter_upwards [h.gap.freq.pos] with _ hp
    change ih p • ((act K 0 (F t) (snap t (launchZ K c p F s f))) +
      p • Complex.I • snap t (act K 0 s.V f) - _) = _
    rw [add_sub_cancel_left, ih, smul_assoc, smul_comm (-Complex.I) p,
      inv_smul_smul₀ hp.ne', smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

variable {I : Hy Type} [Testable I] {τ : Tariff subpow I} {f : Family (I → CField)}

omit [PacketAPI] in
theorem launch_bill
    (h : Wind c p G J F s g j) (hf : τ.Bill True p f A) :
    τ.Bill True p (fun i => launchZ K c p F s (f i)) (p*A) := by
  obtain ⟨_, hw⟩ := CenterAPI.center h.valid h.gap.high h.left
  have hv := bill_act h.gap h.vband hf
  have hs : τ.Bill True p (fun i => flare K p s (f i)) (p*A) :=
    (hv.smul₁ (z := Complex.I) (.const _)).rsmul (.refl _) hf.scale.tame
  exact ⟨hs.scale, hs.tame,
    fun i => (h.solution ((hf.bundle i).packet trivial h.gap.high)).packet.bundle,
    (h.ring hw).solve_cost (fun _ => .zero) hs.low hs.tame (.zero hs.tame.nz) hs.cost⟩

theorem flight_bill
    (h : Wind c p G J F s g j) (hf : τ.Bill True p f A) :
    τ.Bill True p (fun i => flight K c p J F s (f i)) (p*A) :=
  h.toWheel.rise_bill hf (h.launch_bill hf)

theorem error_bill [TravelAPI] (h : Wind c p G J F s g j) (hg : Ev (guard G))
    (hf : τ.Bill True p f A) (hs : ∀ i : Family I, Signal c p (f i)) :
    τ.Bill True p (fun i y => G.on p (flight K c p J F s (f i)) y -
      feed *ᵥ act K 0 (half s) (f i) y) (A/p) :=
  h.toWheel.ache_bill hg hf (h.launch_bill hf) fun i => h.steering (hs i)

end Wind

theorem wiggle [HardAPI] [PacketAPI] {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {a a' : Hy (MSym n ι κ)} {u u' : Hy (V n → ι → ℂ)}
    (ha : SymReg 1 a) (ha' : SymReg 1 a')
    (hu : TReg u) (hu' : TReg u') (he : a ≋ a') (hi : u ≋ u') :
    act K 0 a u ≋ act K 0 a' u' :=
  (ha.act_left_fuzz ha' .one hu (fun _ _ _ _ => he.norm_sub _)).trans
    (ha'.act_fuzz .one 0 hu hu' hi)

theorem Wind.stable [Later] [HardAPI] [PacketAPI] [CenterAPI] [Duhamel] [DuhamelAPI]
    {G' : Hy Guide} {J' : Hy Synth} {F' : Hy Gen} {s' : Hy Spoke}
    {g' : Hy Tensor} {f' : Hy CField}
    (h : Wind c p G J F s g j) (h' : Wind c p G' J' F' s' g' j)
    (hJ : ∀ t : Hy ℝ, J t ≋ J' t) (hF : ∀ t : Hy ℝ, F t ≋ F' t)
    (hV : s.V ≋ s'.V) (hE : s.E ≋ s'.E)
    (hf : Packet p f) (hf' : Packet p f') (he : f ≋ f') :
    flight K c p J F s f ≋ flight K c p J' F' s' f' := by
  obtain ⟨_, hw⟩ := CenterAPI.center h.valid h.gap.high h.left
  obtain ⟨_, hw'⟩ := CenterAPI.center h'.valid h'.gap.high h'.left
  have hz : launchZ K c p F s f ≋ launchZ K c p F' s' f' := by
    refine (h.ring hw).solve_fuzz (h'.ring hw') .zero .zero
      (h.flare_packet hf).low (h'.flare_packet hf').low ?_ (.refl _) ?_
    · intro t _
      have hd := ((h.Fband t).reg.slice.sub (h'.Fband t).reg.slice).op_dust .one 0
        (fun _ _ _ => (hF t).norm_sub _)
      have hp : OBd poly 1 1 (projOp (box c p)) 1 := oBd_projOp _ _
      simpa only [map_sub, LinearMap.sub_comp, LinearMap.comp_sub, mul_one] using!
        RBd.comp_right hp (RBd.comp hd hp)
    · have hv := wiggle h.vband.reg h'.vband.reg hf.reg hf'.reg hV he
      intro y
      change Tiny (dist (p • Complex.I • act K 0 s.V f y) (p • Complex.I • act K 0 s'.V f' y))
      simp only [dist_eq_norm, ← smul_sub, norm_smul, Complex.norm_I]
      fgrow [hv.norm_sub y, h.gap.freq.tame]
  have hu : send K J (launchZ K c p F s f) ≋ send K J' (launchZ K c p F' s' f') :=
    fun y => wiggle (h.Jband _).reg.slice (h'.Jband _).reg.slice
      ((h.solution hf).packet.reg.slice (y 0)) ((h'.solution hf').packet.reg.slice (y 0))
      (hJ _) (hz.comp _) (sp y)
  exact hu.add (wiggle h.eband.reg h'.eband.reg hf.reg hf'.reg hE he)

open scoped ComplexConjugate

theorem Wheel.halves [Later] [HardAPI] [PacketAPI]
    (h : Wheel c p G J F s) (hf : Signal c p f) (hr : Ev (star f = f)) :
    act K 0 (half s) f + star (act K 0 (half s) f) ≋ fun y => G.mask y • f y := by
  let m : Hy (T → Matrix SymIx SymIx ℂ) := fun y => G.mask y • 1
  have hm : Low 1 m := (h.mask.low .one).map ((ContinuousLinearMap.id ℝ ℝ).smulRight 1)
  have he := HardAPI.act_position hm .one 0 ((hf.packet h.valid).low.safe h.gap.freq)
  have ha := (h.halfBand.band h.gap.freq .one .one).reg
  have hb := (ha.add ha.reflect_conj).act_left_fuzz (hm.symReg .one) .one hf.packed.reg (by
    intro k hk _ y
    refine Tiny.of_zero ?_
    filter_upwards [h.turns.sym y _ (hf.packed.spect hk)] with _ hw
    rw [Pi.add_apply, norm_eq_zero, sub_eq_zero]
    ext i j
    simp only [half, Matrix.add_apply, Matrix.map_apply, m, Matrix.smul_apply, ← hw]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij])
  refine Fuzz.trans (.of_eq ?_) ((hb.trans he).trans (.of_eq ?_))
  · filter_upwards [hr] with _ hrt
    rw [act_star, hrt, map_add]
    rfl
  · exact .of_forall fun [_] => funext fun _ => by simp [m, smul_mulVec]

/-! ## Reassembling symbols and operators -/

omit [Freq] in
theorem send_row {ι κ : Type} {a : ℝ → MSym 3 SymIx ι} {b : ℝ → MSym 3 SymIx κ}
    (R : ℝ) (z : CField) (y : T) (i : ι) (j : κ)
    (h : ∀ t w k, a t w i k = b t w j k) :
    send R a z y i = send R b z y j := by
  unfold send
  rw [act_apply, act_apply, vsynth_box_eq ((box_op ..).out.write _),
    vsynth_box_eq ((box_op ..).out.write _)]
  refine Finset.sum_congr rfl fun k hk => congrArg (osc k (sp y) * ·) ?_
  let := (portBox_finite (n := 3) (I := SymIx) R).fintype
  rw [(box_op ..).inp.apply_eq_sum, (box_op ..).inp.apply_eq_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨⟨l,n⟩,hl⟩ _
  simp only [mat_op _ _ (mem_freqBall.mp hk) hl, xhat_entry, h]

omit [Freq] in
theorem send_value (a : Frame) (w : Tensor) (R : ℝ) (z : CField) (y : T) :
    Jets.part (send R (a.U w) z y) .val = send R (a.H w) z y :=
  funext fun i => send_row (a := a.U w) (b := a.H w) R z y (.val,i) i fun t x k => by
    change (-Complex.I)^0 * a.J w t x (.val,i) k = _
    rw [pow_zero, one_mul]; rfl

omit [Freq] in
theorem send_spin (a : Frame) (w : Tensor) (R : ℝ) (z : CField) (y : T) :
    Jets.scale Complex.I (send R (a.U w) z y) = send R (a.J w) z y := by
  funext i
  let r := Complex.I ^ i.1.order
  calc
    _ = send R (fun t => r • a.U w t) z y i := by
      unfold send
      rw [map_smul]
      rfl
    _ = _ := send_row R z y i i fun t x k => by
      change r * ((-Complex.I) ^ i.1.order * a.J w t x i k) = _
      unfold r
      rw [← mul_assoc, ← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow, one_mul]

def stripL : Lift ℂ →L[ℝ] Lift ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := strip
    map_add' := fun _ _ => by rw [strip_eq, strip_eq, strip_eq, Matrix.mul_add]
    map_smul' := fun _ _ => by rw [strip_eq, strip_eq, Matrix.mul_smul]; rfl
  }

theorem spun {a : Hy Frame} {w : Hy Tensor}
    (h : Narrow c p q A (a.J w)) :
    Narrow c p q A (a.U w) :=
  ⟨h.per.mono (fun h ξ => (h ξ).map strip),
    h.supp.mono (fun h t z hn => h t z fun he =>
      hn ((congrArg stripL he).trans (map_zero _))),
    fun t => (h.band t).map stripL⟩

theorem fuzzy_map {X' : Type*} {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Y →L[ℝ] Z) {f g : Hy (X' → Y)} (h : f ≋ g) :
    (fun x => L (f x)) ≋ fun x => L (g x) :=
  fun x => by
    simp only [dist_eq_norm, ← map_sub]
    exact ((h.norm_sub x).mul_left (.const ‖L‖)).of_bound
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm _)))

local notation "N" => Freq.N

variable [Later] [Data] [API]
variable {d : Hy Core}

theorem launch_drive [Link] {w : Hy Tensor} {m : Hy MassSym}
    (h : Ready c N d m) (hw : CNice subpow (knee N) N⁻¹ w)
    (hf : Fine N (knee N) N⁻¹ (enter c j w)) :
    Drive c N (knee N) (guide c N d j w)
      ((make c N d j m).U (enter c j w)) ((make c N d j m).F (enter c j w))
      (fee c N m) :=
  have e := (h.law j).response hf
  have l := (h.law j).fee _ sharp_le le_rfl
  ⟨Link.launch h hw j, h.valid, ⟨h.high.scale, hf.scale, hf.gap⟩, spun e.J, e.F,
    ⟨l.per, l.supp, fun t => (l.band t).rescale h.high.tame.nz ev_one_ne (by fgrow [])
      hf.scale.lower⟩⟩

omit [Later] [Data] [API] in
private theorem plainFine (hp : High p) :
    Fine p 1 p⁻¹ (0 : Hy Tensor) :=
  ⟨.one, hp.large, hp.tame.inv, .refl _, fun _ => AllJetAt.zero,
    .of_forall fun _ _ => rfl⟩

/-- One chart for the parametrix, including a spoke choice s. -/
structure KitSite (c : Hy Chart) (p : Hy ℝ) (d : Hy Core) (j : Hy ℤ)
    (s : Hy Spoke) : Prop where
  bg : Background d
  high : High p
  pilot : Chart.Pilot c d.g
  turns : Turns c p (guide c p d j 0) ((make c p d j 0).U 0) s

namespace KitSite

omit [Later] [API] in
theorem ready (h : KitSite c p d j s) : Ready c p d 0 :=
  ⟨h.pilot.valid, h.high, h.bg, Funded.zero⟩

theorem wind [Link] (h : KitSite c p d j s) :
    Wind c p (guide c p d j 0) ((make c p d j 0).U 0) ((make c p d j 0).F 0)
      s d.g j := by
  have e := (h.ready.law j).response (plainFine h.high)
  refine ⟨⟨⟨Link.base h.pilot.valid h.high h.bg j, h.pilot.valid,
    ⟨h.high.scale, .one, h.high.large⟩, spun e.J, e.F, ?_⟩, h.turns⟩,
    h.pilot, ((h.ready.law j).base sharp_le le_rfl).1⟩
  simpa only [fee_zero] using ((h.ready.law j).fee _ sharp_le le_rfl).toNarrow

theorem stable {d' : Hy Core} {s' : Hy Spoke}
    (h : KitSite c p d j s) (h' : KitSite c p d' j s') (hn : Nudge d d') (t : Hy ℝ) :
    (make c p d j 0).U 0 t ≋ (make c p d' j 0).U 0 t ∧
      (make c p d j 0).F 0 t ≋ (make c p d' j 0).F 0 t :=
  have hf := plainFine h.high
  have hb := API.nudge h.ready h'.ready hf hf hn
    (fun _ _ => .of_zero (.of_forall (dist_self _))) (.refl _) j t
  ⟨fuzzy_map stripL hb.2.1, hb.1⟩

end KitSite

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave
