module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Gauges
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Spectrum

We identify the spectrum of the order-one generator, both at zero
lower arguments and (for the wave modes) under perturbation. The
latter eigenframe is needed for the symmetrizer construction.

Here we stay entirely at symbol level. We keep *two* backgrounds:
the frozen possibly tilted one for the CEFE stencil; the original
untilted one for all gauge and feedback choices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

open CEFE.Wave
local notation "ii" => Complex.I

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma bi_long₃ : Bi (long3 (E := X)) := by
  constructor
  · intro x
    exact ⟨fun _ _ => funext fun _ => add_smul .., fun _ _ => funext fun _ => mul_smul ..⟩
  · intro ξ
    exact ⟨fun _ _ => funext fun _ => smul_add .., fun _ _ => funext fun _ => smul_comm ..⟩

variable [FiniteDimensional ℝ X]

/-- Spatial derivative matrix. -/
def nab (ξ : V 3) : MatC X (Sp3 X) :=
  ii • mtx (long3 ξ)

lemma probe_nab (ξ : V 3) (c) (v : CV X) :
    probe c (nab ξ *ᵥ v) = long3 ξ (probe (c*ii) v) := by
  rw [nab, Matrix.smul_mulVec, probe_csmul, probe_mtx (bi_long₃.right _)]

lemma lin_nab : Lin (nab (X := X)) := by
  constructor
  · intro ξ η
    unfold nab
    rw [← smul_add, ← mtx_add]
    exact congrArg _ (mtx_congr fun x => (bi_long₃.left x).map_add ξ η)
  · intro s ξ
    unfold nab
    rw [smul_comm s, ← mtx_smul]
    exact congrArg _ (mtx_congr fun x => (bi_long₃.left x).map_smul s ξ)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

lemma probe_in₁ (c) (v : CV X) : probe c (ι₁ *ᵥ v) = (probe c v,(0:Y)) :=
  probe_mtx (lin_id.pair lin_zero) _ _
lemma probe_in₂ (c) (v : CV Y) : probe c (ι₂ *ᵥ v) = ((0:X),probe c v) :=
  probe_mtx (lin_zero.pair lin_id) _ _

end

namespace Pixel
open scoped VRing
variable (p : Pixel)

def insertGrad : MatC (Sp3 Low) Mid := ι₁
def insertHigh : MatC HighFields Mid := ι₂

lemma probe_grad (c v) : probe c (insertGrad *ᵥ v) = (probe c v,0) :=
  probe_in₁ _ _
lemma probe_high (c v) : probe c (insertHigh *ᵥ v) = (0,probe c v) :=
  probe_in₂ _ _

/-- Principal Mid slot. -/
def M : MatC State Mid :=
  insertGrad * (nab p.ξ * p.L) + insertHigh * p.H
/-- Principal Top slot. -/
def N : MatC State TopSlot := nab p.ξ * p.H

def first (s : Reply) (b : Backdrop) := mtx (b.PM s) * p.M
def second (b : Backdrop) := mtx b.RT * p.N

/-- Principal generator with stencil coefficients at b. -/
def G (s : Reply) (b : Backdrop) :=
  p.V₁ * p.first s b + p.V₀ * p.second b

section
variable [FeedbackAPI]

lemma scale_N {r : ℝ} (hr : 0 < r) : (p.scale r).N = r • p.N := by
  rw [N, p.scale_H hr, show (p.scale r).ξ = r • p.ξ from rfl, lin_nab.map_smul,
    Matrix.smul_mul]
  rfl

variable [LiftAPI]

lemma scale_M {r : ℝ} (hr : 0 < r) : (p.scale r).M = p.M := by
  rw [M, p.scale_H hr, p.scale_L hr, show (p.scale r).ξ = r • p.ξ from rfl,
    lin_nab.map_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    smul_inv_smul₀ hr.ne']
  rfl

lemma scale_G {r : ℝ} (hr : 0 < r) (s b) : (p.scale r).G s b = r • p.G s b := by
  rw [G, first, second, p.scale_V₁ hr, p.scale_V₀ hr, p.scale_M hr, p.scale_N hr,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, ← smul_add]
  rfl
end

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → Pixel} {x : X} (df : ContDiffAt ℝ ∞ f x) (h : (f x).Ok)
  [FeedbackAPI]
include df h

lemma cd_N : ContDiffAt ℝ ∞ (fun y => (f y).N) x :=
  cd_mul (lin_nab.cd (lin_ξ.cd df)) (cd_H df h)

variable [LiftAPI]

lemma cd_M : ContDiffAt ℝ ∞ (fun y => (f y).M) x :=
  (cd_mul contDiffAt_const (cd_mul (lin_nab.cd (lin_ξ.cd df)) (cd_L df h))).add
    (cd_mul contDiffAt_const (cd_H df h))

lemma cd_G [MaxwellAPI] {s : Reply} (hs : s.Law) {b : X → Backdrop}
    (db : ContDiffAt ℝ ∞ b x) (hb : TimeFrame (b x).cof) :
    ContDiffAt ℝ ∞ (fun y => (f y).G s (b y)) x :=
  (cd_mul (cd_V₁ df h) (cd_mul (cd_mtx fun _ =>
    Backdrop.cd_PM db hb hs contDiffAt_const) (cd_M df h))).add
    (cd_mul (cd_V₀ df h) (cd_mul (cd_mtx fun _ =>
      Backdrop.cd_RT db hb contDiffAt_const) (cd_N df h)))

end

/-! ## Action on probes -/

def Mreal (x y) := body p.ξ (p.lowR x y) (p.highR x y)
def Nreal (x y) := long3 p.ξ (p.highR x y)

section
variable (s : Reply) (b : Backdrop)

def P (x y) := b.PM s (p.Mreal x y)
def R (x y) := b.RT (p.Nreal x y)

/-- Principal action in real probes, divided by i. -/
def drive (x y : State) : State :=
  p.solve (p.P s b x y) (p.P s b y (-x)) (p.R b x y) (p.R b y (-x))

variable [FeedbackAPI]

lemma probe_N (c v) : probe (-c) (p.N *ᵥ v) =
    p.Nreal (p.shade c v) (p.shade (c*ii) v) := by
  rw [N, ← Matrix.mulVec_mulVec, probe_nab, probe_H]
  rfl

lemma probe_second [MaxwellAPI] (c v) :
    probe (-c) (p.second b *ᵥ v) = p.R b (p.shade c v) (p.shade (c*ii) v) := by
  rw [second, ← Matrix.mulVec_mulVec, probe_mtx b.lin_RT, probe_N]
  rfl

variable [LiftAPI]

lemma probe_M (c v) : probe (-c*ii) (p.M *ᵥ v) =
    p.Mreal (p.shade c v) (p.shade (c*ii) v) := by
  rw [M, Matrix.add_mulVec, probe_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, probe_grad, probe_high, probe_nab, mul_assoc, Complex.I_mul_I,
    mul_neg_one, neg_neg, probe_L, probe_H]
  exact Prod.ext (add_zero _) (zero_add _)

variable {s} (hs : s.Law)
include hs

lemma probe_first (c v) :
    probe (-c*ii) (p.first s b *ᵥ v) = p.P s b (p.shade c v) (p.shade (c*ii) v) := by
  rw [first, ← Matrix.mulVec_mulVec, probe_mtx (b.lin_PM hs), probe_M]
  rfl

variable {p}
lemma Ok.shade_G [MaxwellAPI] (h : p.Ok) (c v) :
    p.shade c (-ii • (p.G s b *ᵥ v)) = p.drive s b (p.shade c v) (p.shade (c*ii) v) := by
  rw [G, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h.shade_solve,
    p.probe_first b hs, p.probe_first b hs, p.probe_second, p.probe_second, shade_ii]
  rfl

end

section
variable [FeedbackAPI] [LiftAPI] {p} (h : Valid p) (s : Reply) (σ : Bool)
include h

lemma Valid.Mreal_play (u v) :
    p.Mreal (p.playR s σ u) (p.playR s σ v) = p.mid s σ u := by
  rw [Mreal, h.lowR_play, h.highR_play]
  rfl

omit [LiftAPI] in
lemma Valid.Nreal_play (u v) :
    p.Nreal (p.playR s σ u) (p.playR s σ v) = p.top s σ u := by
  rw [Nreal, h.highR_play]
  rfl

lemma Valid.M_play (u) :
    p.M *ᵥ p.play s σ *ᵥ enc u = ii • enc (p.mid s σ u) := by
  have hl : Lin (p.mid s σ) :=
    ((bi_long₃.right _).comp (p.lin_waveLow σ)).pair (p.lin_waveHigh s σ)
  refine probe_ni_ext fun c => ?_
  rw [probe_M, h.ok.shade_play, h.ok.shade_play, h.Mreal_play, probe_enc, hl.map_smul,
    probe_csmul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg, probe_enc]

lemma Valid.N_play (u) :
    p.N *ᵥ p.play s σ *ᵥ enc u = -enc (p.top s σ u) := by
  rw [N, ← Matrix.mulVec_mulVec, h.H_play, nab, Matrix.smul_mulVec, Matrix.mulVec_smul,
    mtx_enc (bi_long₃.right _), ← mul_smul, Complex.I_mul_I, neg_one_smul]
  rfl

end

/-! ## Triangular calculation -/

section
variable (s : Reply) (b : Backdrop)

lemma R_kin (x y) :
    ((p.R b x y).ea,(p.R b x y).hp) =
      (EA b.cof (kin b.cof (join 0 p.ξ) (join (p.Ti x.2.a y.2.a) x.2.a)),
       KA b.cof p.ξ x.2.a) := by
  rewrite [R,Nreal,rt_long,Backdrop.curls,
    show b.e = colegs b.cof from rfl, ← kin,
    show (p.highR x y).a = join (p.Ti x.2.a y.2.a) x.2.a from rfl,Backdrop.ex,extractBoth,
    show extract b.cof = EA b.cof from rfl]
  rw [charge_kin,tail_join,tail_join]
  rfl

lemma drive_a (x y) :
    (p.drive s b x y).2.a =
      p.Ai (KA b.cof p.ξ x.2.a) (KA b.cof p.ξ y.2.a) -
        EA b.cof (kin b.cof (join 0 p.ξ) (join (p.Ti x.2.a y.2.a) x.2.a)) := by
  have hr := Prod.mk.inj (p.R_kin b x y)
  have hr' := Prod.mk.inj (p.R_kin b y (-x))
  simp only [drive,solve,HiSp.a,hr.1,hr.2,hr'.2]
  rw [sub_eq_neg_add]

def auxAt (x : State) :=
  s.resp b.cof (0, long3 p.ξ x.1.potential,x.2.momentum)

lemma drive_potential (x y) :
    (p.drive s b x y).1.potential = (p.auxAt s b x).1 := rfl

lemma drive_momentum (x y) :
    (p.drive s b x y).2.momentum = -contract3 p.ξ (tail (p.auxAt s b x).2) := by
  change -(0 : V 4) - _ = _
  rw [neg_zero, zero_sub]
  rfl

lemma R_G (x y) : (p.R b x y).G =
    w12 (· • ·) (join 0 p.ξ) (-cross3 p.unit y.2.b, x.2.b) := by
  rw [R,Nreal,rt_long]; rfl

variable {p}

lemma Ok.unit_norm (h : p.Ok) : dot p.unit p.unit = 1 := by
  have hr : rad p.unit = 1 := by
    rw [unit, rad_smul, abs_of_pos (inv_pos.mpr h.pos)]
    exact inv_mul_cancel₀ h.pos.ne'
  have e := rad_sq p.unit
  rw [hr, one_pow, dotProduct, Fin.sum_univ_three] at e
  exact e.symm

lemma Ok.drive_b (h : p.Ok) (x y) :
    (p.drive s b x y).2.b = p.r • y.2.b := by
  simp only [drive, solve, HiSp.b, takeB, R_G]
  rw [← h.rad_unit, ← mul_one p.r]
  conv => rhs; rw [← h.unit_norm]
  generalize p.unit = n, p.r = r
  vring

end

/-- No auxiliary components. -/
structure Clean (x : State) : Prop where
  pot : x.1.potential = 0
  mom : x.2.momentum = 0

/-- Deep damping subspace. -/
structure Deep (x : State) : Prop extends Clean x where
  a : x.2.a = 0
  b : x.2.b = 0

/-- Allow longitudinal connection and arbitrary b as well. -/
structure Shallow (x : State) : Prop extends Clean x where
  long : ∃ a, x.2.a = long3 p.ξ a

lemma Deep.neg {x} (h : Deep x) : Deep (-x) :=
  ⟨⟨neg_eq_zero.mpr h.pot, neg_eq_zero.mpr h.mom⟩, neg_eq_zero.mpr h.a, neg_eq_zero.mpr h.b⟩

private lemma deep_sub {x y} {r : ℝ} (hx : Clean x) (hy : Clean y)
    (ha : x.2.a = r • y.2.a) (hb : x.2.b = r • y.2.b) : Deep (x-r • y) := by
  have hp : x.1.potential = r • y.1.potential := by rw [hx.pot,hy.pot,smul_zero]
  have hm : x.2.momentum = r • y.2.momentum := by rw [hx.mom,hy.mom,smul_zero]
  exact ⟨⟨sub_eq_zero.mpr hp,sub_eq_zero.mpr hm⟩,sub_eq_zero.mpr ha,sub_eq_zero.mpr hb⟩

section
variable {s : Reply} (hs : s.Law) (b : Backdrop)
include hs

lemma drive_clean {x} (hx : Clean x) (y) : Clean (p.drive s b x y) := by
  have ha : p.auxAt s b x = 0 := by
    rw [auxAt, hx.pot, hx.mom, (bi_long₃.right _).zero]
    exact (hs.lin _).zero
  constructor
  · rw [drive_potential, ha]
    rfl
  · rw [drive_momentum, ha]
    generalize p.ξ = a
    vring

variable {p}

lemma deepen (h : p.Ok) {x y} (hx : Clean x) (hy : Clean y)
    (ha : (p.drive s b x y).2.a = p.r • y.2.a) :
    Deep (p.drive s b x y - p.r • y) := by
  exact deep_sub (p.drive_clean hs b hx y) hy ha (h.drive_b s b x y)
end

section
variable [FeedbackAPI] [LiftAPI] {x y} (hx : Deep x) (hy : Deep y)
include hx hy

omit [LiftAPI] in
lemma deep_high : p.highR x y = 0 := by
  rw [highR, hx.b,hx.a,hx.mom,hy.b,hy.a,p.Ti_zero]
  generalize p.unit = n
  vring

lemma deep_low :
    p.lowR x y = (x.1.I, join ((2:ℝ) • contract3 p.unit y.1.U) x.1.U,0) := by
  rw [lowR,uTime,hx.pot,hx.a,hy.a,p.lin_corr.zero]
  generalize p.unit = n
  vring

variable (b : Backdrop)

omit [LiftAPI] in
lemma deep_R [MaxwellAPI] : p.R b x y = 0 := by
  rw [R,Nreal,p.deep_high hx hy,(bi_long₃.right _).zero,b.lin_RT.zero]

set_option backward.isDefEq.respectTransparency.types false in
lemma deep_P {s : Reply} (hs : s.Law) :
    p.P s b x y =
      (long4 (join 0 p.ξ) x.1.I,
       wedgeK (join 0 p.ξ) (join ((2:ℝ) • contract3 p.unit y.1.U) x.1.U),
       0) := by
  rw [P,Mreal,p.deep_high hx hy,p.deep_low hx hy,PM_body]
  have hm (l : Low) (hl : l.potential = 0) : b.move s (body p.ξ l 0) = 0 := by
    change s.resp b.cof (0,long3 p.ξ l.potential,0) = 0
    rw [hl,(bi_long₃.right _).zero]
    exact (hs.lin _).zero
  have hg (l : Low) : map₂ (couple b.I) (b.pair (body p.ξ l 0)) = 0 := by
    change map₂ (couple b.I) (pair₂ 0 (kinetic b.e 0)) = 0
    generalize b.I = i, b.e = e
    vring
  rw [hg,add_zero,hm _ rfl]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma Ok.drive_deep [MaxwellAPI] {p} (h : Ok p) {s : Reply} (hs : s.Law) :
    p.drive s b x y = (2*p.r) • y := by
  rw [drive, p.deep_P hx hy b hs, p.deep_P hy hx.neg b hs,
    p.deep_R hx hy, p.deep_R hy hx.neg, solve,
    show (0 : Out₀).hp = 0 from rfl, p.Ai_zero]
  have ey : y = ((y.1.I,y.1.U,0),0,0,0) :=
    Prod.ext (Prod.ext rfl (Prod.ext rfl hy.pot)) (Prod.ext hy.b (Prod.ext hy.a hy.mom))
  rw [← h.rad_unit]
  conv =>
    rhs
    rw [ey, ← mul_one p.r, ← h.unit_norm]
  generalize p.r = r, p.unit = n
  vring

end

section
variable {m : Mat 4 4} {φ : ℝ} {ξ : V 3} {a : Frm LorAlg}
    (ha : kin m (join φ ξ) a = 0)
include ha

lemma charge_exact : KA m ξ (tail a) = 0 := by
  simpa only [charge_kin,tail_join] using! congrFun ha 0

lemma shift_time [MaxwellAPI] (h : TimeFrame m) (u) :
    -EA m (kin m (join 0 ξ) (join u (tail a))) =
      φ • tail a + long3 ξ (u-a 0) := by
  let y := φ • tail a + long3 ξ (u-a 0)
  have e : wedgeK (join 0 ξ) (join u (tail a)) =
      wedgeK (join φ ξ) a + (-y,0) := by unfold y; vring
  rw [kin,e,(bi_hWedge.right _).map_add, ← kin,ha,zero_add, EA_hWedge h, neg_neg]
end

lemma KA_long (m ξ u) : KA m ξ (long3 ξ u) = 0 := by
  have := charge_exact (kin_long m (join 0 ξ) u)
  have e : tail (long4 (join 0 ξ) u) = long3 ξ u := by vring
  rwa [e] at this

namespace Valid
variable [FeedbackAPI] {p} (h : Valid p) {s : Reply} (hs : s.Law)
include h hs

lemma drive_shallow [MaxwellAPI] (b : Backdrop) (hb : TimeFrame b.cof)
    {x y} (hx : p.Shallow x) (hy : p.Shallow y) :
    Deep (p.drive s b x y - p.r • y) := by
  refine deepen hs b h.ok hx.toClean hy.toClean ?_
  obtain ⟨u,ex⟩ := hx.long
  obtain ⟨v,ey⟩ := hy.long
  rw [drive_a, ex, ey, KA_long, KA_long, p.Ai_zero, h.Ti_long, zero_sub]
  have e : long3 p.ξ u = tail (long4 (join 0 p.ξ) u) := by generalize p.ξ = z; vring
  rw [e, shift_time (kin_long ..) hb, zero_smul,zero_add]
  change long3 p.ξ (_ - (0:ℝ) • u) = _
  rw [zero_smul,sub_zero,(bi_long₃.right _).map_smul]

/-- Silent input: add the damping rate and get deep. -/
lemma drive_silent [LiftAPI] {x y} (hx : ∀ σ, p.listenR s σ x = 0)
    (hy : ∀ σ, p.listenR s σ y = 0) :
    Deep (p.drive s p.b x y - p.r • y) := by
  obtain ⟨xp,xm⟩ := h.ok.aux_zero hs _ hx
  obtain ⟨yp,ym⟩ := h.ok.aux_zero hs _ hy
  refine deepen hs _ h.ok ⟨xp,xm⟩ ⟨yp,ym⟩ ?_
  rewrite [drive_a, show p.b.cof = p.m from rfl]
  exact h.silent_ai (fun σ => congrArg Prod.fst (hx σ)) (fun σ => congrArg Prod.fst (hy σ))

end Valid

/-! ## Trial waves -/

section
variable {s : Reply} (hs : s.Law) (b : Backdrop) (h : (p.change b).Ok)
  (σ : Bool) (u : Voice)
include hs h

lemma trial_pot (y) :
    let q := p.change b
    (p.drive s b (q.playR s σ u) y).1.potential = q.φ σ • u.2 := by
  dsimp only
  rw [drive_potential]
  exact congrArg Prod.fst (hs.resp_plane h.frame σ p.ξ u.2)

lemma trial_mom (y) :
    let q := p.change b
    (p.drive s b (q.playR s σ u) y).2.momentum = q.φ σ • q.mo s σ u.2 := by
  dsimp only
  rw [drive_momentum]
  exact (eq_neg_of_add_eq_zero_left (hs.divergence_plane h.frame σ h.ne u.2)).symm

variable [FeedbackAPI] [LiftAPI] [MaxwellAPI] (v : Voice)

omit hs in
lemma trial_a :
    let q := p.change b
    let a := q.a σ u.1
    (p.drive s b (q.playR s σ u) (q.playR s σ v)).2.a =
      q.φ σ • tail a +
        long3 p.ξ (p.Ti (tail a) (tail (q.a σ v.1)) - a 0) := by
  dsimp only
  let q := p.change b
  have hk (u : Voice) : kin b.cof (join (q.φ σ) p.ξ) (q.a σ u.1) = 0 := by
    have := h.kinetic σ u
    rw [k_eq] at this
    exact this
  have he (u) : ((p.change b).playR s σ u).2.a = tail (q.a σ u.1) := rfl
  rw [drive_a, he, he, charge_exact (hk u), charge_exact (hk v), p.Ai_zero, zero_sub]
  exact shift_time (hk u) h.frame _

omit hs h [FeedbackAPI] [LiftAPI] [MaxwellAPI] in
private lemma trial_sub {x y : State} {r : ℝ} {a}
    (hp : x.1.potential = r • y.1.potential) (hm : x.2.momentum = r • y.2.momentum)
    (ha : x.2.a = r • y.2.a + long3 p.ξ a) :
    p.Shallow (x - r • y) :=
  ⟨⟨sub_eq_zero.mpr hp,sub_eq_zero.mpr hm⟩,a,sub_eq_iff_eq_add'.mpr ha⟩

lemma drive_trial :
    let q := p.change b
    p.Shallow (p.drive s b (q.playR s σ u) (q.playR s σ v) - q.φ σ • q.playR s σ u) :=
  trial_sub p (p.trial_pot hs b h σ u _) (p.trial_mom hs b h σ u _) (p.trial_a b h σ u v)

end

section
variable [FeedbackAPI] [LiftAPI] [MaxwellAPI]

lemma Valid.drive_play {p} (h : Valid p) {s : Reply} (hs : s.Law) (σ : Bool) (u v) :
    p.drive s p.b (p.playR s σ u) (p.playR s σ v) = p.φ σ • p.playR s σ u := by
  rw [drive, ← (p.lin_playR s σ).map_neg]
  simp only [P, R, h.Mreal_play, h.Nreal_play, h.ok.PM_mid, h.ok.RT_top, solve, takeLo,
    takeB, takeU, takeI, Out₁.E, Out₁.F, Out₀.G, Out₀.ea, Out₀.hp, Out₀.force,
    Out₁.potential, Out₁.flux, p.Ai_zero]
  have hp : (p.b.move s (p.mid s σ u)).1 = p.φ σ • u.2 :=
    congrArg Prod.fst (hs.resp_plane h.ok.frame σ p.ξ u.2)
  have hm : -contract3 p.ξ (tail (p.b.move s (p.mid s σ u)).2) =
      p.φ σ • p.mo s σ u.2 :=
    (eq_neg_of_add_eq_zero_left (hs.divergence_plane h.ok.frame σ h.ne u.2)).symm
  rw [neg_zero, zero_sub, hp, hm]
  unfold playR waveLow waveHigh
  generalize p.φ σ = r, p.u σ u.1 = y, p.a σ u.1 = a, p.mo s σ u.2 = m, p.unit = n
  have hc : cross3 n (0 : Sp3 TAlg) = 0 := by vring
  have hd : contract3 n (tail (0 : Frm Tcr)) = 0 := by vring
  have hl : long3 n ((0 : Tri LorAlg) 0) = 0 := by vring
  rw [hc,hd,hl,smul_zero,smul_zero,sub_zero,add_zero,add_zero,add_zero,neg_neg,neg_neg]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · change -(0 : Tcr) = r • 0
    rw [neg_zero,smul_zero]
  · exact (smul_zero _).symm

end

/-! ## Spectral algebra -/

variable (s : Reply)

def J (b : Backdrop) := p.r⁻¹ • p.G s b
def phase (σ) := p.r⁻¹ * p.φ σ
def z (σ) := ii * p.phase σ

def quiet : MatC State State :=
  1 - ∑ σ, p.wave s σ

def shift (b : Backdrop) (d : ℝ) :=
  p.J s b + d • 1

def clearDamping (b : Backdrop) :=
  p.shift s b 2 * p.shift s b 1

lemma Deep.smul {x} (h : Deep x) (r : ℝ) : Deep (r • x) := by
  exact ⟨⟨smul_eq_zero_of_right _ h.pot,smul_eq_zero_of_right _ h.mom⟩,
    smul_eq_zero_of_right _ h.a,smul_eq_zero_of_right _ h.b⟩

lemma Shallow.smul {p x} (h : Shallow p x) (r : ℝ) : p.Shallow (r • x) := by
  obtain ⟨a,ha⟩ := h.long
  refine ⟨⟨smul_eq_zero_of_right _ h.pot,smul_eq_zero_of_right _ h.mom⟩,r • a,?_⟩
  rw [(bi_long₃.right _).map_smul, ← ha]
  rfl

namespace Valid
variable [FeedbackAPI] [LiftAPI] [MaxwellAPI] {p} (h : Valid p) {s} (hs : s.Law)
include h hs

lemma shade_J (b c v) :
    p.shade c (p.J s b *ᵥ v) =
    p.r⁻¹ • p.drive s b (p.shade (c*ii) v) (p.shade (c*ii*ii) v) := by
  rw [J, Matrix.smul_mulVec,shade_smul, ← h.ok.shade_G b hs, shade_csmul,
    mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,mul_one]

lemma shade_shift (b d c v) :
    let x := p.shade (c*ii) v
    let y := p.shade (c*ii*ii) v
    p.shade c (p.shift s b d *ᵥ v) = p.r⁻¹ • (p.drive s b x y - (d*p.r) • y) := by
  dsimp only
  rw [shift, Matrix.add_mulVec, shade_add, h.shade_J hs, Matrix.smul_mulVec,
    Matrix.one_mulVec,shade_smul,shade_ii, smul_sub, mul_comm d p.r, mul_smul,
    inv_smul_smul₀ h.ok.pos.ne', smul_neg, sub_neg_eq_add]

lemma kill (b v) (hv : ∀ c, Deep (p.shade c v)) : p.shift s b 2 *ᵥ v = 0 := by
  refine shade_ext h.ok fun c => ?_
  rw [h.shade_shift hs, h.ok.drive_deep (hv _) (hv _) b hs, sub_self, smul_zero, shade_zero]

lemma clear_if (b) (P : State → Prop) (v)
    (go : ∀ x y, P x → P y → Deep (p.drive s b x y - p.r • y))
    (hv : ∀ c, P (p.shade c v)) : p.clearDamping s b *ᵥ v = 0 := by
  rewrite [clearDamping, ← Matrix.mulVec_mulVec]
  apply h.kill hs
  intro c
  rewrite [h.shade_shift hs, one_mul]
  exact (go _ _ (hv _) (hv _)).smul _

omit [MaxwellAPI] in
lemma listen_quiet (σ) : p.listen s σ * p.quiet s = 0 := by
  rw [quiet, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum, Finset.sum_eq_single σ,
    h.listen_wave hs, sub_self]
  · exact fun _ _ ne => h.listen_zero hs ne.symm
  · simp

lemma clear_quiet : p.clearDamping s p.b * p.quiet s = 0 := by
  refine mtxn_ext fun v => ?_
  rewrite [← Matrix.mulVec_mulVec,Matrix.zero_mulVec]
  apply h.clear_if hs _ (fun x => ∀ σ, p.listenR s σ x = 0)
  · intro x y
    exact h.drive_silent hs
  · intro c σ
    rw [← p.probe_listen _ hs,Matrix.mulVec_mulVec,h.listen_quiet hs,Matrix.zero_mulVec,probe_zero]

lemma J_play (σ) : p.J s p.b * p.play s σ = p.z σ • p.play s σ := by
  refine mtxn_ext fun v => shade_ext h.ok fun c => ?_
  rw [← Matrix.mulVec_mulVec,h.shade_J hs, h.ok.shade_play,h.ok.shade_play,h.drive_play hs,
    Matrix.smul_mulVec,z,mul_smul, shade_csmul,Complex.coe_smul,shade_smul,h.ok.shade_play,
    phase,mul_smul]

variable (b : Backdrop) (hb : (p.change b).Ok) (σ : Bool)
include hb

omit hs h [FeedbackAPI] [MaxwellAPI] in
lemma shade_trial (c v) :
    p.shade c ((p.change b).play s σ *ᵥ v) = (p.change b).playR s σ (probe c v) :=
  hb.shade_play ..

lemma trial_shallow (v c) :
    let q := p.change b
    let w := q.play s σ *ᵥ v
    p.Shallow (p.shade c ((p.J s b *ᵥ w) - q.z σ • w)) := by
  dsimp only
  rw [shade_sub, h.shade_J hs, z, mul_smul, shade_csmul,Complex.coe_smul,shade_smul,
    shade_trial _ hb,shade_trial _ hb, phase, show (p.change b).r = p.r from rfl,
    mul_smul, ← smul_sub]
  exact (p.drive_trial hs b hb σ _ _).smul _

lemma clear_trial :
    let q := p.change b
    p.clearDamping s b * (p.J s b * q.play s σ - q.z σ • q.play s σ) = 0 := by
  dsimp only
  refine mtxn_ext fun v => ?_
  rewrite [← Matrix.mulVec_mulVec, Matrix.zero_mulVec,
    Matrix.sub_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec]
  apply h.clear_if hs b p.Shallow
  · intro x y
    exact h.drive_shallow hs b hb.frame
  · exact h.trial_shallow hs b hb σ v

end Valid

lemma phase_inj {p} (h : Ok p) : Function.Injective p.phase := by
  intro σ τ e
  by_contra ne
  have ht : τ = !σ := by cases σ <;> cases τ <;> simp_all
  apply h.gap σ
  rw [← ht, sub_eq_zero]
  exact mul_left_cancel₀ (inv_ne_zero h.pos.ne') e

def denom (σ) := (p.z σ + 2) * (p.z σ + 1)

lemma denom_ne (σ) : p.denom σ ≠ 0 := by
  apply mul_ne_zero <;> intro e <;> have := congrArg Complex.re e <;> simp [z] at this

def faster := -(p.shift s p.b 1 * p.quiet s)

def damp (d : Bool) := if d then p.faster s else p.quiet s - p.faster s

def extend (b) (σ) :=
  let q := p.change b
  (q.denom σ)⁻¹ • (p.clearDamping s b * q.play s σ)

def config (b : Backdrop) : Fence.Config I where
  proj := Sum.elim (p.wave s) (p.damp s)
  T := p.quiet s + ∑ σ, p.extend s b σ * p.listen s σ
  G := p.J s b
  phase := (p.change b).phase

lemma config_total (b) : ∑ i, (p.config s b).proj i = 1 := by
  simp only [Fintype.sum_sum_type,config,Sum.elim_inl,Sum.elim_inr]
  conv => lhs; rhs; rw [Fintype.sum_bool]
  change _ + (p.faster s + (p.quiet s - p.faster s)) = _
  rw [add_sub_cancel,quiet,add_sub_cancel]

lemma J_shift (b d) : p.J s b * p.shift s b d = p.shift s b d * p.J s b := by
  rw [shift, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul]

lemma J_clear (b) : p.J s b * p.clearDamping s b = p.clearDamping s b * p.J s b := by
  rw [clearDamping, ← Matrix.mul_assoc, J_shift, Matrix.mul_assoc, J_shift, Matrix.mul_assoc]

namespace Valid
variable [FeedbackAPI] [LiftAPI] [MaxwellAPI] {p} (h : Valid p) {s} (hs : s.Law)
include h hs

lemma shift_play (d σ) :
    p.shift s p.b d * p.play s σ = (p.z σ + d) • p.play s σ := by
  rw [shift, Matrix.add_mul,h.J_play hs,Matrix.smul_mul,Matrix.one_mul,add_smul,Complex.coe_smul]

lemma extend_eq (σ) : p.extend s p.b σ = p.play s σ := by
  simp only [extend, show p.change p.b = p from rfl, clearDamping]
  rw [Matrix.mul_assoc, h.shift_play hs, Matrix.mul_smul,h.shift_play hs,
    Complex.ofReal_one, Complex.ofReal_ofNat, ← mul_smul (p.z σ + 1), mul_comm (p.z σ + 1)]
  exact inv_smul_smul₀ (p.denom_ne _) _

lemma config_T : (p.config s p.b).T = 1 := by
  simp only [config,h.extend_eq hs,quiet,wave,sub_add_cancel]

lemma faster_eq :
    p.J s p.b * p.faster s = -((2:ℂ) • p.faster s) := by
  have ef : p.shift s p.b 2 * p.faster s = 0 := by
    rw [faster, Matrix.mul_neg, ← Matrix.mul_assoc, ← clearDamping,h.clear_quiet hs,neg_zero]
  rw [shift, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, two_smul ℝ] at ef
  rw [two_smul ℂ]
  exact eq_neg_of_add_eq_zero_left ef

lemma slower_eq :
    p.J s p.b * (p.quiet s - p.faster s) = -(p.quiet s - p.faster s) := by
  rw [Matrix.mul_sub,h.faster_eq hs,two_smul ℂ,faster,shift,Matrix.add_mul,
    one_smul,Matrix.one_mul]
  abel

lemma config_diag (i) :
    let f := p.config s p.b
    f.G * f.proj i = f.eig i • f.proj i := by
  rcases i with σ|d
  · change p.J s p.b * p.wave s σ = p.z σ • p.wave s σ
    rw [wave, ← Matrix.mul_assoc, h.J_play hs, Matrix.smul_mul]
  · change p.J s p.b * p.damp s d = (- (Fence.rate d:ℂ)) • p.damp s d
    cases d <;> simp [damp, Fence.rate, h.slower_eq hs, h.faster_eq hs]

end Valid
end Pixel

namespace Fence.Config
variable {α : Type} [Fintype α]

omit [Fintype α] in
lemma eig_inj (f : Config α) (h : Function.Injective f.phase) : Function.Injective f.eig := by
  have ne (σ d) : f.eig (.inl σ) ≠ f.eig (.inr d) := by
    intro e
    have := congrArg Complex.re e
    simp [eig,val] at this
    exact (rate_pos d).ne' (by simpa using this)
  rintro (σ|d) (τ|e) he
  · simp [eig,val] at he
    rw [h he]
  · exact (ne _ _ he).elim
  · exact (ne _ _ he.symm).elim
  · cases d <;> cases e <;> simp_all [eig,rate]

lemma eig_unique (f : Config α) (hi : Function.Injective f.eig) (s : Finset Cluster)
    (v : Cluster → Sq α) (he : ∀ i, f.G * v i = f.eig i • v i)
    (hz : ∑ i ∈ s, v i = 0) :
    ∀ i ∈ s, v i = 0 := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | @insert j s hj ih =>
    let w i := (f.eig i - f.eig j) • v i
    have we (i) : f.G * w i = f.eig i • w i := by
      unfold w
      rw [Matrix.mul_smul,he,smul_comm]
    have wz : ∑ i ∈ insert j s, w i = 0 := by
      simp only [w, sub_smul,Finset.sum_sub_distrib,← he,← Matrix.mul_sum,← Finset.smul_sum,
        hz,Matrix.mul_zero,smul_zero,sub_self]
    rw [Finset.sum_insert hj, show w j = 0 by simp [w],zero_add] at wz
    have h (i) (mem : i ∈ s) : v i = 0 :=
      (smul_eq_zero.mp (ih w we wz i mem)).resolve_left (fun e =>
        hj ((hi (sub_eq_zero.mp e)) ▸ mem))
    rw [Finset.sum_insert hj, Finset.sum_eq_zero h, add_zero] at hz
    intro i mem
    rcases Finset.mem_insert.mp mem with rfl|m
    · exact hz
    · exact h i m

lemma splits_of_diag [DecidableEq α] (f : Config α)
    (ht : ∑ i, f.proj i = 1) (hi : Function.Injective f.phase)
    (hd : ∀ i, f.G * f.proj i = f.eig i • f.proj i) : f.Splits := by
  have h (i j) : f.proj i * f.proj j = if i = j then f.proj j else 0 := by
    apply sub_eq_zero.mp
    refine f.eig_unique (f.eig_inj hi) Finset.univ
      (fun k => f.proj k * f.proj j - if k = j then f.proj j else 0) ?_ ?_ i (Finset.mem_univ i)
    · intro k
      rw [Matrix.mul_sub, smul_sub, ← Matrix.mul_assoc, hd, Matrix.smul_mul]
      split
      · subst j; rw [hd]
      · rw [Matrix.mul_zero,smul_zero]
    · simp [Finset.sum_sub_distrib, ← Matrix.sum_mul, ht]
  exact ⟨ht, fun i => by rw [h, ite_eq_left rfl], fun ne => by rw [h,ite_eq_right ne]⟩

end Fence.Config

namespace Pixel
namespace Valid
variable [FeedbackAPI] [LiftAPI] [MaxwellAPI]
  {p} (h : Valid p) {s : Reply} (hs : s.Law)
include h hs

lemma base : (p.config s p.b).Base :=
  ⟨(p.config s p.b).splits_of_diag (p.config_total _ _) (phase_inj h.ok) (h.config_diag hs),
   h.config_T hs, phase_inj h.ok, h.config_diag hs⟩

lemma quiet_wave (σ) : p.quiet s * p.wave s σ = 0 := by
  have f := h.base hs
  have hid : p.wave s σ * p.wave s σ = p.wave s σ := f.idem (.inl σ)
  rw [quiet, Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul, Finset.sum_eq_single σ,
    hid, sub_self]
  · exact fun τ _ ne => f.orth (show Sum.inl τ ≠ .inl σ from fun e => ne (Sum.inl.inj e))
  · simp

lemma config_wave (b σ) :
    (p.config s b).T * p.wave s σ = p.extend s b σ * p.listen s σ := by
  simp only [config, Matrix.add_mul,h.quiet_wave hs,zero_add,Matrix.sum_mul,Matrix.mul_assoc]
  rw [Finset.sum_eq_single σ,h.listen_wave hs]
  · intro τ _ ne
    rw [h.listen_zero hs ne, Matrix.mul_zero]
  · simp

lemma J_extend (b) (hb : (p.change b).Ok) (σ) :
    p.J s b * p.extend s b σ = (p.change b).z σ • p.extend s b σ := by
  have e := h.clear_trial hs b hb σ
  dsimp only at e
  rw [Matrix.mul_sub, Matrix.mul_smul, sub_eq_zero] at e
  simp only [extend]
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, J_clear, Matrix.mul_assoc,e,smul_comm]

lemma works (b) (hb : (p.change b).Ok) :
    (p.config s b).Works := by
  have f := h.base hs
  refine ⟨⟨f.total,f.idem,f.orth⟩,fun σ => ?_⟩
  change p.J s b * ((p.config s b).T * p.wave s σ) =
    (p.change b).z σ • ((p.config s b).T * p.wave s σ)
  rw [h.config_wave hs, ← Matrix.mul_assoc, h.J_extend hs _ hb, Matrix.smul_mul]

end Valid

/-! ## Smooth homogeneous dependence -/

section
variable (p : Pixel) {s : Reply}
  [FeedbackAPI] [LiftAPI]
  {c : ℝ} (hc : 0 < c)
include hc

omit [FeedbackAPI] [LiftAPI] in
lemma scale_phase (σ) : (p.scale c).phase σ = p.phase σ := by
  rw [phase, p.scale_r hc, p.scale_φ _ hc, mul_inv_rev, mul_assoc,inv_mul_cancel_left₀ hc.ne']
  rfl

lemma scale_J (b) : (p.scale c).J s b = p.J s b := by
  rw [J, p.scale_r hc, p.scale_G hc, mul_inv_rev, mul_smul, inv_smul_smul₀ hc.ne']
  rfl

lemma scale_shift (b d) : (p.scale c).shift s b d = p.shift s b d := by
  rw [shift,p.scale_J hc]
  rfl

lemma scale_extend (b σ) : (p.scale c).extend s b σ = c • p.extend s b σ := by
  simp only [extend, clearDamping, show (p.scale c).change b = (p.change b).scale c from rfl,
    p.scale_shift hc,denom,z,(p.change b).scale_phase hc,(p.change b).scale_play _ _ hc,
    Matrix.mul_smul]
  rw [smul_comm]

variable (hs : s.Law)
include hs

lemma scale_quiet : (p.scale c).quiet s = p.quiet s := by
  simp only [quiet,p.scale_wave _ hc hs]

lemma scale_damp (d) : (p.scale c).damp s d = p.damp s d := by
  simp only [damp,faster,p.scale_quiet hc hs,p.scale_shift hc]
  rfl

lemma scale_config (b) : (p.scale c).config s b = p.config s b := by
  have et (σ) : (p.scale c).extend s b σ * (p.scale c).listen s σ =
      p.extend s b σ * p.listen s σ := by
    rw [p.scale_extend hc,p.scale_listen σ hc hs,Matrix.smul_mul,Matrix.mul_smul,
      smul_inv_smul₀ hc.ne']
  have ew : (p.scale c).wave s = p.wave s := funext fun σ => p.scale_wave σ hc hs
  simp only [config,p.scale_quiet hc hs,et,p.scale_J hc,
    show (p.scale c).change b = (p.change b).scale c from rfl]
  rw [funext (p.scale_damp hc hs),ew,
    funext ((p.change b).scale_phase hc)]

end

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → Pixel} {x : X} (df : ContDiffAt ℝ ∞ f x)
include df

lemma cd_change {b : X → Backdrop} (db : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => (f y).change (b y)) x :=
  db.prodMk df.snd

variable (h : (f x).Ok)
include h

lemma cd_phase (σ) : ContDiffAt ℝ ∞ (fun y => (f y).phase σ) x :=
  ((cd_r df h).inv h.pos.ne').mul (cd_φ df h σ)

lemma cd_denom (σ) : ContDiffAt ℝ ∞ (fun y => (f y).denom σ) x := by
  have hz : ContDiffAt ℝ ∞ (fun y => (f y).z σ) x :=
    contDiffAt_const.mul ((cd_phase df h σ).continuousLinearMap_comp Complex.ofRealCLM)
  exact (hz.add contDiffAt_const).mul (hz.add contDiffAt_const)

variable [FeedbackAPI] [LiftAPI] {s : Reply} (hs : s.Law)
include hs

lemma cd_quiet : ContDiffAt ℝ ∞ (fun y => (f y).quiet s) x :=
  contDiffAt_const.sub (ContDiffAt.sum fun σ _ => cd_wave σ df h hs)

variable [MaxwellAPI] {b : X → Backdrop}

lemma cd_J (db : ContDiffAt ℝ ∞ b x) (hb : TimeFrame (b x).cof) :
    ContDiffAt ℝ ∞ (fun y => (f y).J s (b y)) x :=
  ((cd_r df h).inv h.pos.ne').smul (cd_G df h hs db hb)

lemma cd_shift (db : ContDiffAt ℝ ∞ b x) (hb : TimeFrame (b x).cof) (d) :
    ContDiffAt ℝ ∞ (fun y => (f y).shift s (b y) d) x :=
  (cd_J df h hs db hb).add contDiffAt_const

lemma cd_damp (d) : ContDiffAt ℝ ∞ (fun y => (f y).damp s d) x := by
  have dq := cd_quiet df h hs
  have dh : ContDiffAt ℝ ∞ (fun y => (f y).faster s) x :=
    (cd_mul (cd_shift df h hs (lin_b.cd df) h.frame _) dq).neg
  cases d
  · exact dq.sub dh
  · exact dh

variable (db : ContDiffAt ℝ ∞ b x) (hb : TimeFrame (b x).cof)
include db hb

lemma cd_extend (σ) : ContDiffAt ℝ ∞ (fun y => (f y).extend s (b y) σ) x := by
  have dh := cd_shift df h hs db hb
  have dq := cd_change df db
  have hq : ((f x).change (b x)).Ok := ⟨hb,h.ne⟩
  exact ((cd_denom dq hq σ).inv (denom_ne _ _)).smul
    (cd_mul (cd_mul (dh _) (dh _)) (cd_play σ dq hq hs))

lemma smooth_config :
    Fence.Config.Smooth (fun y => (f y).config s (b y)) x where
  proj := by
    rintro (σ|d)
    · exact cd_wave σ df h hs
    · exact cd_damp df h hs d
  T := (cd_quiet df h hs).add (ContDiffAt.sum fun σ _ =>
    cd_mul (cd_extend df h hs db hb σ) (cd_listen σ df h hs))
  G := cd_J df h hs db hb
  phase := cd_phase (cd_change df db) ⟨hb,h.ne⟩

end
end Pixel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
