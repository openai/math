module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAlgebra

/-!
# Smooth coefficient rows

Hadamard division in the lower argument, at the level of the geometric
stencil chart. This produces the three rows fed by the three ports of
the system. We will compose them with a cutoff in the lower argument.

Verify

* exact evaluation on charges provided that the backdrop satisfies
  the effective equations and the lower arguments lie in the
  working radius;
* reduction when the slot inputs only have their leading piece;
* the frozen Taylor vertices with those same slot inputs.

No operators yet; the rows depend smoothly on the backdrop value,
background derivative and (cut off) lower argument.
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

open Filter

section
variable {X Y Z W : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
lemma lin_cl (f : X →L[ℝ] Y) : Lin (fun x => f x) :=
  f.toLinearMap.isLinear

lemma real_mtx (f : X → Y) : RealMatrix (mtx f) :=
  fun _ _ => Complex.conj_ofReal _

def mtx₂ (f : X → Y → Z) : Matrix (Idx Z) (Idx X × Idx Y) ℂ :=
  Matrix.of fun i j => mtx (f (baseV j.1)) i j.2

lemma real_mtx₂ (f : X → Y → Z) : RealMatrix (mtx₂ f) :=
  fun _ _ => Complex.conj_ofReal _

lemma mtx₂_enc {f : X → Y → Z} (h : Bi f) (x y) :
    mtx₂ f *ᵥ outer (enc x) (enc y) = enc (f x y) := by
  rewrite [← mtx_enc (h.left y) x]
  funext i
  rw [Matrix.mulVec,Matrix.mulVec]
  simp only [dotProduct,outer_apply,mtx₂,Matrix.of_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs =>
    rw [mtx_apply, ← mtx_enc (h.right _), Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma cd_mtx₂ {f : W → X → Y → Z} {w : W}
    (h : ∀ x y, ContDiffAt ℝ ∞ (fun t => f t x y) w) :
    ContDiffAt ℝ ∞ (fun t => mtx₂ (f t)) w :=
  contDiffAt_pi (Φ := fun t i (j : Idx X × Idx Y) => mtx (f t (baseV j.1)) i j.2)
    |>.mpr fun i => contDiffAt_pi.mpr fun _ => contDiffAt_pi.mp (cd_enc (h _ _)) i

/-- Derivative of coefficient translated to a vertex.
We test it with real inputs in both slots. -/
lemma vertex {c : (Idx X → ℝ) → MatC Y Z}
    (hc : DifferentiableAt ℝ c 0) (y : Y)
    {f : X → Z} (hf : DifferentiableAt ℝ f 0)
    (he : (fun a => c (coords a) *ᵥ enc y) =ᶠ[𝓝 0] (fun a => enc (f a))) (x : X) :
    divide c 0 *ᵥ outer (enc x) (enc y) = enc (fderiv ℝ f 0 x) := by
  let e : MatC Y Z →L[ℝ] CV Z := (Matrix.mulVecBilin ℝ ℝ).flip (enc y) |>.toContinuousLinearMap
  have hc' : HasFDerivAt c (fderiv ℝ c 0) (coords (0:X)) := by
    rw [map_zero]; exact hc.hasFDerivAt
  have ha := e.hasFDerivAt.comp 0 (hc'.comp 0 coords.hasFDerivAt)
  have hb := (encL.hasFDerivAt.comp 0 hf.hasFDerivAt).congr_of_eventuallyEq he
  exact (divide_zero_mulVec c (coords x) (enc y)).trans
    (DFunLike.congr_fun (ha.unique hb) x)

end

/-! ## Secant with parameters -/

section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def swing (f : X × Y → Z) (x : X) (y : Y) : Y →L[ℝ] Z :=
  (chord f ((x,y),(x,0))).comp (ContinuousLinearMap.inr ℝ X Y)

variable {f : X × Y → Z} {x : X} {y : Y}

lemma swing_zero [CompleteSpace Z] (df : DifferentiableAt ℝ f (x,0)) :
    swing f x 0 = fderiv ℝ (fun t => f (x,t)) 0 := by
  rw [swing,chord_diag]
  have h : HasFDerivAt (fun y => (x,y)) (ContinuousLinearMap.inr ℝ X Y) 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact (df.hasFDerivAt.comp 0 h).fderiv.symm

variable (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f (x,t • y))
include h

lemma segment_swing : ∀ z ∈ segment ℝ (x,y) (x,0), ContDiffAt ℝ ∞ f z := by
  rintro _ ⟨a,b,ha,hb,e,rfl⟩
  rw [Prod.smul_mk, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero,
    ← add_smul, e, one_smul]
  exact h a ⟨ha,e ▸ le_add_of_nonneg_right hb⟩

lemma swing_apply [CompleteSpace Z] :
    swing f x y y = f (x,y) - f (x,0) := by
  have e := chord_apply_sub (fun z hz => (segment_swing h z hz).of_le (by decide))
  rw [Prod.mk_sub_mk,sub_zero,sub_self] at e
  exact e

lemma cd_swing : ContDiffAt ℝ ∞ (fun p => swing f p.1 p.2) (x,y) :=
  ((contDiffAt_chord (n := ∞) (segment_swing h) (by decide)).comp (x,y)
    (f := fun p => (p,(p.1,0)))
    (contDiffAt_id.prodMk (contDiffAt_fst.prodMk contDiffAt_const))).clm_comp contDiffAt_const

end

namespace Backdrop
variable (b : Backdrop) (r : Reply) (d : SplitD) (l : Low)

def Psec :=
  swing (fun p : (Backdrop × SplitD) × Low => p.1.1.PL r p.1.2 p.2) (b,d) l
def Rsec :=
  swing (fun p : (Backdrop × SplitD) × Low => p.1.1.RL r p.1.2 p.2) (b,d) l

def port₀ (u : In₀) :=
  b.Psec r d l u.1 + (b.leanBy l).PM r u.2
def port₁ (v : In₁) :=
  b.Rsec r d l v.1.1 + (b.leanBy l).RM r v.1.2 + (b.leanBy l).RT v.2
def port₂ (u v : In₀) :=
  (b.leanBy l).RB r u.2 v.2

def row₀ := mtx (b.port₀ r d l)
def row₁ := mtx (b.port₁ r d l)
def row₂ := mtx₂ (b.port₂ r l)

lemma real_row₀ : RealMatrix (b.row₀ r d l) := real_mtx _
lemma real_row₁ : RealMatrix (b.row₁ r d l) := real_mtx _
lemma real_row₂ : RealMatrix (b.row₂ r l) := real_mtx₂ _

variable {r}

lemma lin_port₀ (hr : r.Law) : Lin (b.port₀ r d l) := by
  have a : Lin (fun x => b.Psec r d l x) := lin_cl _
  unfold port₀
  exact (a.comp lin_fst).add ((lin_PM (b.leanBy l) hr).comp lin_snd)

lemma port₀_lead (m) : b.port₀ r d l (0,m) = (b.leanBy l).PM r m := by
  simp only [port₀,map_zero,zero_add]

lemma row₀_lead (hr : r.Law) : b.row₀ r d l * ι₂ = mtx ((b.leanBy l).PM r) := by
  rewrite [row₀,ι₂,mtx_mul (b.lin_port₀ d l hr)]
  exact mtx_congr (b.port₀_lead d l)

variable [MaxwellAPI]

omit [MaxwellAPI] in
private lemma join_lin {f : Low → Out₀} {g : Mid → Out₀} {h : TopSlot → Out₀}
    (df : Lin f) (dg : Lin g) (dh : Lin h) :
    Lin (fun x : In₁ => f x.1.1 + g x.1.2 + h x.2) :=
  ((df.comp (lin_fst.comp lin_fst)).add (dg.comp (lin_snd.comp lin_fst))).add (dh.comp lin_snd)

lemma lin_port₁ (hr : r.Law) : Lin (b.port₁ r d l) := by
  exact join_lin (lin_cl (b.Rsec r d l)) (lin_RM (b.leanBy l) hr)
    (lin_RT (b.leanBy l))

lemma bi_port₂ (hr : r.Law) : Bi (b.port₂ r l) :=
  ⟨fun _ => ((bi_RB (b.leanBy l) hr).left _).comp lin_snd,
    fun _ => ((bi_RB (b.leanBy l) hr).right _).comp lin_snd⟩

lemma port₁_lead (hr : r.Law) (t) :
    b.port₁ r d l (0,t) = (b.leanBy l).RT t := by
  simp only [port₁, Prod.fst_zero, Prod.snd_zero, map_zero,zero_add, (lin_RM _ hr).zero]

lemma row₁_lead (hr : r.Law) : b.row₁ r d l * ι₂ = mtx (b.leanBy l).RT := by
  rewrite [row₁,ι₂,mtx_mul (b.lin_port₁ d l hr)]
  exact mtx_congr (b.port₁_lead d l hr)

structure Safe : Prop where
  frame' : ∀ t ∈ Set.Icc (0:ℝ) 1, TimeFrame (b.leanBy (t • l)).cof
  threshold : 0 < b.threshold

namespace Safe
variable {b l} (h : b.Safe l)
include h

omit [MaxwellAPI] in
lemma frame : TimeFrame (b.leanBy l).cof := by
  simpa only [one_smul] using h.frame' 1 ⟨zero_le_one,le_rfl⟩

lemma segment (hr : r.Law) (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (fun p : (Backdrop × SplitD) × Low =>
      charge r.resp p.1.1 p.1.2 p.2 0 0) ((b,d), t • l) :=
  cd_PL_RL hr contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd (h.frame' _ ht) h.threshold

omit [MaxwellAPI] h in
private lemma swing_product {Z : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] {d : SplitD}
    (f : Backdrop → SplitD → Low → Z)
    (df : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ ∞
      (fun p => f p.1.1 p.1.2 p.2) ((b,d), t • l)) :
    swing (fun p => f p.1.1 p.1.2 p.2) (b,d) l l = f b d l - f b d 0 :=
  swing_apply df

lemma Pseg (hr : r.Law) (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (fun p : (Backdrop × SplitD) × Low =>
      p.1.1.PL r p.1.2 p.2) ((b,d), t • l) :=
  (h.segment d hr t ht).fst

lemma Psec_apply (hr : r.Law) :
    b.Psec r d l l = b.PL r d l - b.PL r d 0 :=
  swing_product (fun p d' => p.PL r d') (h.Pseg d hr)

lemma cd_Psec (hr : r.Law) :
    ContDiffAt ℝ ∞ (fun p : (Backdrop × SplitD) × Low =>
      p.1.1.Psec r p.1.2 p.2) ((b,d),l) :=
  cd_swing (h.Pseg d hr)

lemma Rseg (hr : r.Law) (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (fun p : (Backdrop × SplitD) × Low =>
      p.1.1.RL r p.1.2 p.2) ((b,d), t • l) :=
  (h.segment d hr t ht).snd

lemma Rsec_apply (hr : r.Law) :
    b.Rsec r d l l = b.RL r d l - b.RL r d 0 :=
  swing_product (fun p d' => p.RL r d') (h.Rseg d hr)

lemma cd_Rsec (hr : r.Law) :
    ContDiffAt ℝ ∞ (fun p : (Backdrop × SplitD) × Low =>
      p.1.1.Rsec r p.1.2 p.2) ((b,d),l) :=
  cd_swing (h.Rseg d hr)

omit h [MaxwellAPI] in
lemma cd_lean : ContDiffAt ℝ ∞
    (fun p : (Backdrop × SplitD) × Low => p.1.1.leanBy p.2) ((b,d),l) :=
  cd_leanBy contDiffAt_fst.fst contDiffAt_snd

lemma cd_row₀ (hr : r.Law) : ContDiffAt ℝ ∞
    (fun p : (Backdrop × SplitD) × Low => p.1.1.row₀ r p.1.2 p.2) ((b,d),l) := by
  apply cd_mtx
  intro u
  exact ((h.cd_Psec d hr).clm_apply contDiffAt_const).add
    (cd_PM (cd_lean d) h.frame hr contDiffAt_const)

lemma cd_row₁ (hr : r.Law) : ContDiffAt ℝ ∞
    (fun p : (Backdrop × SplitD) × Low => p.1.1.row₁ r p.1.2 p.2) ((b,d),l) := by
  apply cd_mtx
  intro u
  exact (((h.cd_Rsec d hr).clm_apply contDiffAt_const).add
    (cd_RM (cd_lean d) h.frame hr contDiffAt_const h.threshold)).add
    (cd_RT (cd_lean d) h.frame contDiffAt_const)

lemma cd_row₂ (hr : r.Law) : ContDiffAt ℝ ∞
    (fun p : (Backdrop × SplitD) × Low => p.1.1.row₂ r p.2) ((b,d),l) := by
  apply cd_mtx₂
  intro u v
  exact cd_RB (cd_lean d) h.frame hr contDiffAt_const contDiffAt_const

lemma exact₀ (hr : r.Law) (z : b.PL r d 0 = 0) (m t) :
    b.row₀ r d l *ᵥ enc (l,m) = enc (charge r.resp b d l m t).1 := by
  rw [row₀, mtx_enc (b.lin_port₀ d l hr), b.expand r hr]
  simp only [port₀,h.Psec_apply d hr,z,sub_zero]

lemma exact₁ (hr : r.Law) (z : b.RL r d 0 = -emit b b.gas) (m t) :
    b.row₁ r d l *ᵥ enc ((l,m),t) + b.row₂ r l *ᵥ outer (enc (l,m)) (enc (l,m)) =
      enc (charge r.resp b d l m t).2 + enc (emit b b.gas) := by
  rewrite [row₁,row₂, mtx_enc (b.lin_port₁ d l hr), mtx₂_enc (b.bi_port₂ l hr),
    ← enc_add, ← enc_add, b.expand r hr]
  apply congrArg enc
  simp only [port₁,port₂,h.Rsec_apply d hr,z,sub_neg_eq_add]
  abel

end Safe

namespace Regular
variable {b} (hb : b.Regular)
include hb

omit [MaxwellAPI] in
lemma safe : b.Safe 0 :=
  ⟨fun _ _ => by rw [smul_zero,leanBy_zero]; exact hb.frame,hb.threshold⟩

lemma Psec₀ (hr : r.Law) : b.Psec r d 0 = b.dPL r d := by
  have s := hb.safe.Pseg d hr 1 ⟨zero_le_one,le_rfl⟩
  rw [smul_zero] at s
  exact swing_zero (s.differentiableAt (by decide))

lemma port₀_zero (hr : r.Law) (u) :
    b.port₀ r d 0 u = b.dPL r d u.1 + b.PM r u.2 := by
  rw [port₀,hb.Psec₀ d hr,leanBy_zero]

end Regular

omit [MaxwellAPI] in
lemma port₁_zero (m t) :
    b.port₁ r d 0 ((0,m),t) = b.RM r m + b.RT t := by
  simp only [port₁,map_zero,zero_add,leanBy_zero]

lemma row₂_pair (hr : r.Law) (m n) :
    b.row₂ r 0 *ᵥ outer (enc ((0,m) : In₀)) (enc ((0,n) : In₀)) =
      enc (b.RB r m n) := by
  rw [row₂,mtx₂_enc (b.bi_port₂ 0 hr)]
  simp only [port₂,leanBy_zero]

namespace Regular
variable {b} (hb : b.Regular)
include hb

omit [MaxwellAPI] in
lemma vertex₀ {c : layout.Low → MatC In₀ Out₁} (hr : r.Law)
    (hc : DifferentiableAt ℝ c 0)
    (e : (fun a => c (coords a)) =ᶠ[𝓝 0] (b.row₀ r d)) (m) :
    divide c 0 *ᵥ outer (enc l) (enc ((0,m) : In₀)) = enc (b.dPM r l m) := by
  apply vertex hc _ (dfPM hr hb.frame m)
  filter_upwards [e] with a ea
  rw [ea,row₀,mtx_enc (b.lin_port₀ d a hr),port₀_lead]

lemma vertex₁ {c : layout.Low → MatC In₁ Out₀} (hr : r.Law)
    (hc : DifferentiableAt ℝ c 0)
    (e : (fun a => c (coords a)) =ᶠ[𝓝 0] (b.row₁ r d)) (t) :
    divide c 0 *ᵥ outer (enc l) (enc ((0,t) : In₁)) = enc (b.dRT l t) := by
  apply vertex hc _ (dfRT hb.frame t)
  filter_upwards [e] with a ea
  rw [ea,row₁,mtx_enc (b.lin_port₁ d a hr),port₁_lead _ _ _ hr]

end Regular

end Backdrop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
