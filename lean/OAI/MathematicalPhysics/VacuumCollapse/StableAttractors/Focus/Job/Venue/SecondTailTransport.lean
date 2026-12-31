module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondTailRig
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.Wind -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.ComplexTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Incoming transport solutions

[V] K2. Equations on the rig (reference event coordinates).
Weights after composition with `fly`, as for incoming incidence.
Retarded solutions depend pointwise only on forcing on the past
ray. In the phase problem there is also the option of prescribing
cut data.

There is a small width reserve in the estimates: forcing on
width 4w, solutions on width 3.9w. Equations hold and smoothness
is through endpoints (including cut).

`Wind` supplies solved retarded ODEs on the patch. We identify
their RHSs via `Ray` and `Winding`. We feed in scaled sources;
for amplitude we solve separately on real and imaginary parts.
For phase we also allow an offset, constant
along each ray and of bounded regularity; we can pick this to
satisfy a prescribed value at the cut.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue

set_option autoImplicit false

noncomputable section

open Veil ER Set

variable {c : Source.Config} {j : Job c}

-- begin internal

namespace Wind
open StableAttractors.Extensions
open _root_.Filter Topology Gauge _root_.Function Skein
open scoped Accelerate FastAdditive

variable {v : Venue j} {i : j.Id}
variable {G : Gauge} {K : Scale} {b w : ℝ} {B : Band v i} {z : Pt}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (Pt → E)}

open ER.ComplexTest (lift)

/-! ### Equation after returning to the event chart -/

namespace Point
local notation "τ" => (z 0)
local notation "p" => (v.fly i z)
local notation "D" => (Raw.det (j.base.pull p))
local notation "σ" => (sweep j i p)

variable (P : Point v i z)
include P

theorem germ : v.map i ∘ v.fly i =ᶠ[𝓝 z] id :=
  P.map_fly P.tailMem P.leHi P.lt.ne

theorem here : v.map i p = z := P.germ.self_of_nhds

theorem send {f : Pt → E} (hf : CAt ⊤ f z) : CAt ⊤ (f ∘ v.map i) p :=
  ContDiffAt.comp _ (by rw [P.here]; exact hf) (P.map_reg P.punct)

theorem rayGerm : v.map i ∘ (j.beam i).a.fire j.G (lab v i z) =ᶠ[𝓝 τ] (X.cons · (X.tail z)) := by
  have ht : Tendsto (X.cons · (X.tail z)) (𝓝 τ) (𝓝 z) := by
    simpa only [X.cons_tail] using (catCons (X.tail z) τ).continuousAt.tendsto
  simpa only [comp_def, fly, id_eq, X.tail_cons, X.cons_zero, lab] using
    P.germ.comp_tendsto ht

variable [c.Ready]

theorem phaseEq {g : ScalF} (hg : CAt ⊤ g z) {a : ℝ}
    (hd : HasDerivAt (ray g (X.tail z)) ((D * σ)⁻¹ * a) τ) :
    eOp j i (g ∘ v.map i) p = a := by
  have d := P.onRay.chain_phase P.lt.ne ((P.send hg).lower le_top)
  rw [← P.speed] at d
  exact mul_left_cancel₀ (inv_ne_zero (mul_ne_zero P.det P.ne))
    (d.unique (hd.congr_of_eventuallyEq (P.rayGerm.fun_comp g)))

theorem ampTest (L : ℂ →L[ℝ] ℝ) {g : Pt → Ten ℂ} {a : Ten ℂ}
    (hc : CAt ⊤ g z)
    (hd : HasDerivAt (ray (lift L ∘ g) (X.tail z))
      (gen v i z (lift L (g z)) + (D^3 * σ)⁻¹ • lift L a) τ) :
    lift L (aOp j i (g ∘ v.map i) p) = lift L a := by
  let H := fun q => lift L (g q)
  have hH : CAt ⊤ H z := hc.clm (lift L)
  have h : pd 0 H z = _ :=
    ((hH.diff le_top).along_path (X.hasDerivAt_time ..) (X.cons_tail z)).unique hd
  have he : (H ∘ v.map i) ∘ v.fly i =ᶠ[𝓝 z] H := P.germ.fun_comp H
  rw [aOp, map_smul, ComplexTest.cfront _ _ _ _ ((P.send hc).diff le_top)]
  change _ • j.base.ice.front _ _ (H ∘ v.map i) p = _
  rw [P.front ((P.send hH).lower le_top), comp_apply, P.here,
    pd_congr 0 he, h, add_sub_cancel_left, smul_smul,
    smul_inv_smul₀ (mul_ne_zero (pow_ne_zero _ P.det) P.ne)]

end Point

/-! ### Solutions in the ray chart -/

local notation "W" => (24*j.w)
local notation "β" => (bonus c)
local notation "w₀" => (4*j.w)
local notation "w₁" => (3.9*j.w)
local notation "m'" => (j.m + β)

def scale (v : Venue j) (i : j.Id) (n : ℕ) (z : Pt) :=
  (Raw.det (j.base.pull (v.fly i z)) ^ n * sweep j i (v.fly i z))⁻¹

def eForce (v : Venue j) (i : j.Id) (f : ScalF) (z : Pt) :=
  scale v i 1 z * f (v.fly i z)

def aForce (v : Venue j) (i : j.Id) (f : Pt → Ten ℂ) (L : ℂ →L[ℝ] ℝ) (z : Pt) :=
  scale v i 3 z • lift L (f (v.fly i z))

def eField (v : Venue j) (i : j.Id) (f : ScalF) :=
  ret j β (fun _ => 0) (eForce v i f)

def aPart (v : Venue j) (i : j.Id) (f : Pt → Ten ℂ) (L : ℂ →L[ℝ] ℝ) :=
  ret j m' (gen v i) (aForce v i f L)

/-- Assemble real and imaginary components. Thus for the two tests L,
`lift L ∘ aField v i f` is definitionally `aPart v i f L`. -/
def aField (v : Venue j) (i : j.Id) (f : Pt → Ten ℂ) (z : Pt) : Ten ℂ := fun k =>
  ⟨aPart v i f Complex.reCLM z k, aPart v i f Complex.imCLM z k⟩

theorem narrow (h : Play v) : w₁ < w₀ := by linarith only [h.pos]
theorem four (h : Play v) : w₀ ≤ W := by linarith only [h.pos]
theorem fits (h : Play v) : w₁ ≤ W := (narrow h).le.trans (four h)

theorem Reg.send (hf : Reg B w b f) (h : Play v) (hw : w ≤ W) :
    Reg B w b ((f ∘ v.map i) ∘ v.fly i) := fun _ hz =>
  (hf _ hz).congr (Ev.mono hz fun he => (point h hw he).germ.fun_comp f)

section
variable [c.Ready] (h : Play v)
include h

theorem scaleReg (B : Band v i) (n : ℕ) : Reg B w₀ 1 (scale v i n) := by
  refine Reg.any ?_ (four h)
  intro z hz
  unfold scale
  simpa only [mul_inv, ← inv_pow, depthZero, one_pow, one_mul] using!
    (((clock h i).det_inv z hz).pow n).mul ((clock h i).sweep_inv z hz)

theorem eForceReg {f : ℋ ScalF} (hf : Reg B w₀ (β - 1) (f ∘ v.fly i)) :
    Reg B w₀ β (eForce v i f) := by
  simpa only [add_sub_cancel] using! (scaleReg h B 1).smul hf

theorem eFieldReg {f : ℋ ScalF} (hf : Reg B w₀ (β - 1) (f ∘ v.fly i)) :
    Reg B w₁ β (eField v i f) :=
  zeroEngine.estimate h (bonusPos c) (four h) (narrow h) (eForceReg h hf)

theorem aForceReg {f : ℋ (Pt → Ten ℂ)} (hf : Reg B w₀ (m' - 1) (f ∘ v.fly i))
    (L : ℂ →L[ℝ] ℝ) :
    Reg B w₀ m' (aForce v i f L) := by
  simpa only [add_sub_cancel] using! (scaleReg h B 3).smul (hf.clm (lift L))

theorem aFieldReg {f : ℋ (Pt → Ten ℂ)} (hf : Reg B w₀ (m' - 1) (f ∘ v.fly i)) :
    Reg B w₁ m' (aField v i f) := by
  intro z hz
  refine Sym.pi fun k => ?_
  have part := fun L => ((engine h i).estimate h (lt_add_of_pos_right _ (bonusPos c))
    (four h) (narrow h) (aForceReg h hf L) z hz).apply k
  exact ((part Complex.reCLM).prodMk (part Complex.imCLM)).clm
    Complex.equivRealProdCLM.symm.toContinuousLinearMap

theorem aSolved {f : Pt → Ten ℂ} (hf : Reg (full v i) w₀ (m' - 1) (f ∘ v.fly i)) :
    v.RigSolved i (aOp j i) f (aField v i f ∘ v.map i) := by
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    exact (point h (fits h) hz).send ((aFieldReg h hf).smooth hz)
  · rintro _ ⟨z, hz, rfl⟩
    have d := fun L => (engine h i).deriv h (lt_add_of_pos_right _ (bonusPos c))
      (four h) (narrow h) (aForceReg h hf L) hz
    have P := point h (fits h) hz
    have hc := (aFieldReg h hf).smooth hz
    funext k
    exact Complex.ext
      (congrFun (P.ampTest Complex.reCLM hc (d Complex.reCLM)) k)
      (congrFun (P.ampTest Complex.imCLM hc (d Complex.imCLM)) k)

end

theorem offset_pd {u : X 3 → ℝ} {f : ScalF} (hu : CAt 1 (u ∘ X.tail) z) (hf : CAt 1 f z) :
    pd 0 (f + u ∘ X.tail) =ᶠ[𝓝 z] pd 0 f := by
  filter_upwards [hu.eventually (by simp), hf.eventually (by simp)] with y hu' hf'
  change CAt 1 _ _ at hu' hf'
  have hu'' := hu'.diff1
  rw [Pi.add_def, pd_add 0 hf'.diff1 hu'', add_eq_left]
  rw [← X.cons_tail y] at hu'' ⊢
  have d := hu''.along_time
  simp only [comp_apply, X.tail_cons] at d
  exact d.unique (hasDerivAt_const ..)

def eOut (v : Venue j) (i : j.Id) (f : ScalF) (u : X 3 → ℝ) :=
  (eField v i f + u ∘ X.tail) ∘ v.map i

section
variable [c.Ready] (h : Play v)
include h

theorem ePhase {f : ℋ ScalF} (hf : Reg B w₀ (β - 1) (f ∘ v.fly i))
    {u : ℋ (X 3 → ℝ)} (hu : Reg B w₁ 0 (u ∘ X.tail)) :
    v.RigPhase B.G B.I i B.n w₁ (eOut v i f u) := by
  have he := eFieldReg h hf
  refine ⟨((he.mono h (bonusPos c).le).add hu).send h (fits h), fun z hz =>
    (he.pd0 z hz).congr ?_⟩
  evt [hz, (hu z hz).uc.ev_one le_top, (he z hz).uc.ev_one le_top] with hz hu he
  have eq := (point h (fits h) hz).germ.fun_comp (eField v i f + u ∘ X.tail)
  exact (pd_congr_ev 0 eq).trans (offset_pd hu he)

theorem eSolved {f : ScalF} (hf : Reg (full v i) w₀ (β - 1) (f ∘ v.fly i))
    {u : X 3 → ℝ} (hu : Reg (full v i) w₁ 0 (u ∘ X.tail)) :
    v.RigSolved i (eOp j i) f (eOut v i f u) := by
  have hg := ((eFieldReg h hf).mono h (bonusPos c).le).add hu
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    exact (point h (fits h) hz).send (hg.smooth hz)
  · rintro _ ⟨z, hz, rfl⟩
    apply (point h (fits h) hz).phaseEq ((hg.smooth hz).lower le_top)
    have d := zeroEngine.deriv h (bonusPos c) (four h) (narrow h) (eForceReg h hf) hz
    unfold ray
    simpa [ray, eForce, scale] using! d.add_const (u (X.tail z))

end

def allTime (v : Venue j) (i : j.Id) (G : Gauge) : Band v i := ⟨G, univ, 0, .inl rfl⟩

theorem Reg.limit (hf : Reg (allTime v i B.G) w b f) : Reg B w b f :=
  fun z hz => hf z hz.base

def offset (v : Venue j) (i : j.Id) (f g : ScalF) (ζ : X 3) :=
  let y := X.cons (v.cut i) ζ
  g (v.fly i y) - eField v i f y

def roof (v : Venue j) (i : j.Id) :=
  X.cons (v.cut i) '' v.patch i (3.9*j.w)

theorem roof_top : v.fly i '' roof v i = v.rigTop i w₁ := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
    refine ⟨⟨_, rigCons hζ le_rfl, rfl⟩, ?_⟩
    simp [v.fly_time]
  · rintro _ ⟨⟨z, hz, rfl⟩, ht⟩
    simp only [mem_ofPred_eq, v.fly_time] at ht
    exact ⟨z, ⟨X.tail z, hz.2.1, by rw [← ht, X.cons_tail]⟩, rfl⟩

section
variable (h : Play v)
include h

theorem roof_compact : IsCompact (roof v i) :=
  (h.patch_compact i ((fits h).trans (widen h).le)).image
    (continuous_const.xcons continuous_id)

theorem roof_fly : COn ⊤ (v.fly i) (roof v i) := by
  rintro _ ⟨ζ, hζ, rfl⟩
  have P := point h (fits h) (rigCons hζ le_rfl)
  exact h.fly_reg P.tailMem P.leHi

theorem top_compact : IsCompact (v.rigTop i w₁) := by
  rw [← roof_top]
  exact (roof_compact h).image_of_continuousOn (roof_fly h).continuousOn

theorem offset_eq (f g : ScalF) : EqOn (eOut v i f (offset v i f g)) g (v.rigTop i w₁) := by
  rw [← roof_top]
  rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
  simp [eOut, (point h (fits h) (rigCons hζ le_rfl)).here, offset]

variable [c.Ready]

theorem offset_reg {f g : ℋ ScalF}
    (hf : Reg (allTime v i G) w₀ (β - 1) (f ∘ v.fly i))
    (hg : ∀ x : ℋ Pt, Ev (x ∈ v.rigTop i w₁) → G.Sym ⊤ g x 1 1) :
    Reg (allTime v i G) w₁ 0 (offset v i f g ∘ X.tail) := by
  apply Reg.unit.mpr
  intro z hz
  let r := fun y : Pt => X.cons (v.cut i) (X.tail y)
  have hr : G.Drift ⊤ r z 1 1 :=
    cons (.const _) ((id1 G z).clm (X.tailL 3))
  have hy : Ev (r z ∈ roof v i) := Ev.mono hz fun h => ⟨_, h.2.1, rfl⟩
  have hfly := hr.smooth (roof_fly h) (Safe.of_compact (roof_compact h) hy)
  have h₁ := chain hfly.drift (hg _ (by rw [← roof_top]; exact hy.mono fun hy => ⟨_, hy, rfl⟩))
  have h₂ := chain hr (Reg.unit.mp ((eFieldReg h hf).mono h (bonusPos c).le)
    _ (Ev.mono hz fun h => rigCons h.2.1 le_rfl))
  exact h₁.sub h₂

end

def current (v : Venue j) (i : j.Id) (K : Scale) (n : ℋ ℤ) : Band v i :=
  ⟨K.g, univ, n, .inl rfl⟩

def classic (v : Venue j) (i : j.Id) (t : ℝ) (n : ℋ ℤ) : Band v i :=
  ⟨ordinary, Iio t, n, .inr ⟨_, rfl⟩⟩

def Std (v : Venue j) (i : j.Id) (w b : ℝ) (f : Pt → E) :=
  Reg (full v i) w b (f ∘ v.fly i)

theorem stdReg {f : ℋ (ℤ → Pt → E)} (hf : v.RigTest K i w b f) :
    Ev (∀ n, Std v i w b (f n)) :=
  hf.classic.mono fun hh n z hz => hh (j.now n (v.cut i) + 1) n z
    (Ev.mono hz fun h => ⟨h.1, h.2.1, (add_le_add_left h.1 _).trans_lt (lt_add_one _)⟩)

variable [c.Ready] (h : Play v)
include h

theorem offset_std {f g : ScalF} (hf : Std v i w₀ (β - 1) f)
    (hc : COn ⊤ g (v.rigTop i w₁)) :
    Reg (full v i) w₁ 0 (offset v i f g ∘ X.tail) :=
  offset_reg h hf (fun _ hx => (Safe.of_compact (top_compact h) hx).sym hc)

end Wind
open Wind

-- end internal

/-! ### Public solutions -/

public section

/-- Retarded phase correction. -/
def eRet (v : Venue j) (i : j.Id) (f : ScalF) : ScalF := /-impl-/
  eOut v i f 0

/-- Retarded amplitude correction. -/
def aRet (v : Venue j) (i : j.Id) (f : Pt → Ten ℂ) : Pt → Ten ℂ := /-impl-/
  aField v i f ∘ v.map i

namespace Sound
variable [c.Ready] {v : Venue j} (hv : v.Sound) (hg : Ground j)
variable {K : Scale} {i : j.Id}
include hv hg

local notation "hp" => (Skein.Play.mk hv hg.deck) -- internal

theorem eRet_solve {f : ℋ (ℤ → ScalF)}
    (hf : v.RigTest K i (4*j.w) (bonus c - 1) f) :
    v.RigEik K i (3.9*j.w) (v.eRet i ∘ f) ∧
    Ev (∀ n, v.RigSolved i (eOp j i) (f n) (v.eRet i (f n))) := /-impl-/ by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact fun n => ePhase hp (B := current v i K n) (hf.now n) (.const 0)
  · exact hf.classic.mono fun hh l n =>
      ePhase hp (B := classic v i l n) (hh l n) (.const 0)
  · exact (stdReg hf).mono fun hh n => eSolved hp (hh n) (.const 0)

theorem aRet_solve {f : ℋ (ℤ → Pt → Ten ℂ)}
    (hf : v.RigTest K i (4*j.w) (j.m + bonus c - 1) f) :
    v.RigTest K i (3.9*j.w) (j.m + bonus c) (v.aRet i ∘ f) ∧
    Ev (∀ n, v.RigSolved i (aOp j i) (f n) (v.aRet i (f n))) := /-impl-/ by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact fun n => (aFieldReg hp (B := current v i K n) (hf.now n)).send hp (fits hp)
  · exact hf.classic.mono fun hh l n =>
      (aFieldReg hp (B := classic v i l n) (hh l n)).send hp (fits hp)
  · exact (stdReg hf).mono fun hh n => aSolved hp (hh n)

theorem eCut_solve {f : ℋ (ℤ → ScalF)}
    (hf : v.RigTest K i (4*j.w) (bonus c - 1) f)
    {h : ℋ ScalF}
    (hc : Ev (COn ⊤ h (v.rigTop i (3.9*j.w))))
    (hs : ∀ x : ℋ Pt, Ev (x ∈ v.rigTop i (3.9*j.w)) →
      K.g.Sym ⊤ h x 1 1) :
    ∃ g : ℋ ScalF, v.RigEik K i (3.9*j.w) (fun _ => g) ∧
      Ev (v.RigSolved i (eOp j i) (f 0) g ∧ EqOn g h (v.rigTop i (3.9*j.w))) := /-impl-/ by
  refine ⟨eOut v i (f 0) (offset v i (f 0) h), ?_, ?_⟩
  · constructor
    · intro n
      exact ePhase hp (B := current v i K n) (Reg.limit (hf.now 0))
        ((offset_reg hp (hf.now 0) hs).limit)
    · evt [hc, stdReg hf] with hc hh
      intro l n
      exact ePhase hp (B := classic v i l n) (Reg.limit (hh 0))
        (Reg.limit (offset_std hp (hh 0) hc))
  · evt [hc, stdReg hf] with hc hh
    exact ⟨eSolved hp (hh 0) (offset_std hp (hh 0) hc), offset_eq hp _ _⟩

variable {z : Pt} (hz : z ∈ v.rig univ i 0 (3.9*j.w))
include hz
set_option linter.unusedSectionVars false -- uniform Ready assumptions -- internal

theorem eRet_congr {f g : ScalF} (he : EqOn f g (v.rigPast i z)) :
    v.eRet i f (v.fly i z) = v.eRet i g (v.fly i z) := /-impl-/ by
  simp only [eRet, eOut, Function.comp_apply, (point hp (fits hp) hz).here, Pi.add_apply, eField]
  congr 1
  exact ret_congr _ _ _ fun r hr => by
    unfold ray eForce
    rw [he (show v.fly i _ ∈ _ from ⟨⟨r, hr⟩, rfl⟩)]

theorem eRet_zero {f : ScalF} (he : EqOn f 0 (v.rigPast i z)) :
    v.eRet i f (v.fly i z) = 0 := /-impl-/ by
  have hf : eForce v i 0 = 0 := by ext; simp [eForce]
  rw [eRet_congr hv hg hz he]
  simp [eRet, eOut, eField, hf, ret_zero]

theorem aRet_congr {f g : Pt → Ten ℂ} (he : EqOn f g (v.rigPast i z)) :
    v.aRet i f (v.fly i z) = v.aRet i g (v.fly i z) := /-impl-/ by
  have part (L : ℂ →L[ℝ] ℝ) : aPart v i f L z = aPart v i g L z :=
    ret_congr _ _ _ fun r hr => by
      unfold ray aForce
      rw [he (show v.fly i _ ∈ _ from ⟨⟨r, hr⟩, rfl⟩)]
  funext k
  simp only [aRet, Function.comp_apply, (point hp (fits hp) hz).here, aField, part]

theorem aRet_zero {f : Pt → Ten ℂ} (he : EqOn f 0 (v.rigPast i z)) :
    v.aRet i f (v.fly i z) = 0 := /-impl-/ by
  have hf (L : ℂ →L[ℝ] ℝ) : aForce v i 0 L = 0 := by ext; simp [aForce]
  rw [aRet_congr hv hg hz he]
  funext k
  simp only [aRet, Function.comp_apply, aField, aPart, hf, ret_zero]
  rfl

end Sound
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue
