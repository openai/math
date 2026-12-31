module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Second
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Collision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact

/-!
# The compiled evolution

We quantize the lower and higher field symbols, correcting at the DC
mode to give exact unpacking. Output additions use quantization for
the Maxwell constraint and pure Fourier multipliers otherwise.
Input slots are assembled with exact spatial differentiations.
We track the left symbols through their second terms.

Compile the system and verify the analytic hypotheses, the image law
and the two-term expansion. We leave examining that expansion on WKB
waves for later.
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

open Ultra Filter CEFE.Wave

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

abbrev Op (X Y : Type)
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] := FOp 3 (Idx X) (Idx Y)

abbrev MS (X Y : Type)
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] := Sym (Idx X) (Idx Y)

/-! ## DC-patched quantization -/

def patched (f : X → Y) (a : MS X Y) : Op X Y :=
  qh a + mmulOp (fun k => if k = 0 then mtx f else 0)

lemma Second.patch [QTAPI] (f : X → Y) {m} {a : Hy (ℝ → MS X Y)}
    (h : HomGood m a)
    (hr : Ev (∀ t x ξ, ξ ≠ 0 → (a t (x,-ξ)).map (starRingEnd ℂ) = a t (x,ξ))) :
    Second m (fun t => patched f (a t)) a (fun _ _ => 0) := by
  unfold patched
  have h := (Second.quant h hr).add (.mmul (fun k => if k = 0 then mtx f else 0)
    (fun _ => 0) .zero (.mmul fun k => by
      by_cases e : k = 0 <;> simp [e,conj_mtx]) (fun _ e => ite_eq_right e))
  simpa only [add_zero] using h

lemma patch_left (f : X → Y) (a : MS X Y) {g : Y → Z} (hg : Lin g)
    (b : V 3 → MatC X Z) (M : Λ 3 → MatC X Z)
    (h : ∀ z, mtx g * a z = b z.2)
    (h₀ : mtx (fun x => g (f x)) = M 0)
    (he : ∀ k, k ≠ 0 → b (freq k) = M k) :
    ap g ∘ₗ patched f a = mmulOp M := by
  let bs : MS X Z := fun z => b z.2
  let d (ξ) := homCut bs (0,ξ)
  have e : (fun z => mtx g * homCut a z) = (fun z => d z.2) := by
    funext z; rw [homCut,Matrix.mul_smul,h]; rfl
  rewrite [ap,patched,qh,LinearMap.comp_add,mmulOp_comp_qt,e,qt_freq,mmulOp_comp,← map_add]
  refine congrArg mmulOp (funext fun k => ?_)
  rw [Pi.add_apply]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [freq_zero,show d 0 = 0 from homCut_origin rfl, zero_add, ite_eq_left rfl, mtx_mul hg, h₀]
  · rw [ite_eq_right hk,Matrix.mul_zero,add_zero]
    exact (homCut_eq (a := bs) (two_le_freq_eucl hk)).trans (he _ hk)

/-- DC values (elliptic weight is 1 at zero frequency). -/
def loDC (v : State) : Low := (v.1.I,join 0 v.1.U,v.1.potential)
def hiDC (v : State) : HighFields := ((0,v.2.b),join 0 v.2.a,v.2.momentum)

lemma ell_zero : ell 0 = 1 := by
  have eucl_zero : eucl (0:V 3) = 0 := by simp [eucl]
  rw [ell,lpLowSym_one_small (by rw [eucl_zero]; norm_num),eucl_zero]
  norm_num

lemma eucl_is_rad (ξ : V 3) : eucl ξ = rad ξ := by
  simp only [eucl, rad, dotProduct, sq]

namespace Canvas
variable (c : Canvas) (t : ℝ)

def low : MS State Low := fun z => (c.pixel t z).L
def high : MS State HighFields := fun z => (c.pixel t z).H

def lowOp := patched loDC (c.low t)
def highOp := patched hiDC (c.high t)

variable [FeedbackAPI]

lemma highOp_spatial :
    ap HighFields.spatial ∘ₗ c.highOp t = ap Prod.snd ∘ₗ unweigh := by
  conv_rhs => rw [ap,unweigh,mmulOp_comp]
  refine patch_left _ _ lin_highSpatial (fun _ => π₂) _
    (fun _ => Pixel.spatial_H _) ?_ ?_
  · rw [freq_zero,ell_zero,inv_one,weightMat_one,Matrix.mul_one]
    exact mtx_congr fun v => by
      simp only [hiDC,HighFields.spatial, HighFields.b,HighFields.a,HighFields.momentum,
        Pixel.tail_join]; rfl
  · intro _ _
    rw [weightMat,mtx_mul lin_snd]
    rfl

lemma lowOp_spatial [LiftAPI] :
    ap Low.spatial ∘ₗ c.lowOp t = ap Prod.fst ∘ₗ unweigh := by
  conv_rhs => rw [ap,unweigh,mmulOp_comp]
  refine patch_left _ _ lin_lowSpatial (fun ξ => (rad ξ)⁻¹ • π₁) _
    (fun z => Pixel.spatial_L (c.pixel t z)) ?_ ?_
  · rw [freq_zero,ell_zero,inv_one,weightMat_one,Matrix.mul_one]
    exact mtx_congr fun v => by
      simp only [loDC,Low.spatial,Low.I,Low.U,Low.potential,Pixel.tail_join]; rfl
  · intro k hk
    rw [ell_far (two_le_freq_eucl hk),eucl_is_rad,weightMat,mtx_mul lin_fst,π₁,← mtx_smul]
    rfl

end Canvas

namespace Canvas.Valid
variable {c : Hy Canvas} {r : Response} (h : Canvas.Valid r c)
include h

lemma pixel_valid : Ev (∀ t z, z.2 ≠ 0 → (c.pixel t z).Valid) :=
  h.base_regular.mono fun e _ _ ne => ⟨e _,ne⟩

lemma real_pixel {α β : Type} (f : Pixel → Matrix α β ℂ)
    (hf : ∀ p, p.Valid → f p.rev = (f p).map (starRingEnd ℂ)) :
    Ev (∀ t x ξ, ξ ≠ 0 →
      (f (c.pixel t (x,-ξ))).map (starRingEnd ℂ) = f (c.pixel t (x,ξ))) := by
  filter_upwards [h.pixel_valid] with _ he t x ξ hn
  rw [rev_pixel,hf _ (he t (x,ξ) hn)]
  exact Matrix.ext fun _ _ => star_star _

variable [QTAPI] [FeedbackAPI]

lemma high_second : Second 0 c.highOp c.high 0 :=
  Second.patch _ (h.hom_of_pixel _ Pixel.H
    (fun _ hp => Pixel.cd_H contDiffAt_id hp.ok)
    (fun _ _ hs => by rw [Pixel.scale_H _ hs,Real.rpow_zero,one_smul]))
    (h.real_pixel _ fun _ hp => hp.rev_H)

lemma low_second [LiftAPI] : Second (-1) c.lowOp c.low 0 :=
  Second.patch _ (h.hom_of_pixel _ Pixel.L
    (fun _ hp => Pixel.cd_L contDiffAt_id hp.ok)
    (fun _ _ hs => by rw [Pixel.scale_L _ hs,Real.rpow_neg_one]))
    (h.real_pixel _ fun _ _ => Pixel.rev_L _)

end Canvas.Valid

/-! ## Output slots -/

lemma normalizer_neg (ξ) : normalizer (-ξ) = -normalizer ξ := by
  rw [normalizer,ell_neg,smul_neg]; rfl

lemma real_mul₁ : RealOp mul₁ := by
  refine RealOp.mmul fun k => ?_
  rw [mv₁,freq_neg,ell_neg,normalizer_neg,conj_easy₁,mv₁]
  exact Matrix.ext fun _ _ => by simp

lemma real_mul₀ : RealOp mul₀ := by
  refine RealOp.mmul fun k => ?_
  rw [mv₀,freq_neg,normalizer_neg,conj_easy₀,mv₀]
  exact Matrix.ext fun _ _ => star_star _

namespace Canvas
variable (c : Canvas)

def addSlot : AddSlot :=
  let s := fun t z => (c.pixel t z).addition
  ⟨fun t => qh (s t), s⟩

def v₀ : Slot (Idx Out₀) I :=
  ⟨fun t => out₀ (c.addSlot.op t), fun t z => (c.pixel t z).V₀⟩

def v₁ : Slot (Idx Out₁) I :=
  ⟨fun _ => mul₁, fun t z => (c.pixel t z).V₁⟩

lemma send (t) (p : V 3 → Out₁) (r : V 3 → Out₀) :
    ReadsAs (c.addSlot.op t)
      (unweigh (c.v₁.op t (vhat p) + c.v₀.op t (vhat r))) p r :=
  reads _ p r

namespace Valid
variable {c : Hy Canvas} {r : Response} (h : Canvas.Valid r c)
include h

lemma v₁_second : Second 1 c.v₁.op c.v₁.top 0 := by
  have g := h.hom_of_pixel 1 Pixel.V₁
    (fun _ hp => Pixel.cd_V₁ contDiffAt_id hp.ok)
    (fun _ _ hs => by rw [Pixel.scale_V₁ _ hs,Real.rpow_one])
  refine Second.mmul _ (fun ξ => rad ξ • easy₁ ((rad ξ)⁻¹ • ξ)) g real_mul₁ ?_
  intro k hk
  rw [mv₁,normalizer,ell_far (two_le_freq_eucl hk),eucl_is_rad]

lemma easy_second :
    Second 0 (fun _ => mul₀) (fun t z => easy₀ (c.pixel t z).unit) 0 := by
  have g := h.hom_of_pixel 0 (fun p => easy₀ p.unit)
    (fun _ hp => cd_easy₀ (Pixel.cd_unit contDiffAt_id hp.ok))
    (fun _ _ hs => by rw [Pixel.scale_unit _ hs,Real.rpow_zero,one_smul])
  refine Second.mmul _ (fun ξ => easy₀ ((rad ξ)⁻¹ • ξ)) g real_mul₀ ?_
  intro k hk
  rw [mv₀,normalizer,ell_far (two_le_freq_eucl hk),eucl_is_rad]

variable [QTAPI] [FeedbackAPI]

lemma add_second : Second 0 c.addSlot.op c.addSlot.top 0 :=
  Second.quant (h.hom_of_pixel _ Pixel.addition
    (fun _ hp => Pixel.cd_addition contDiffAt_id hp.ok)
    (fun _ _ hs => by rw [Pixel.scale_addition _ hs,Real.rpow_zero,one_smul]))
    (h.real_pixel _ fun _ hp => hp.rev_addition)

lemma v₀_second : Second 0 c.v₀.op c.v₀.top 0 := by
  have g := h.easy_second.add
    ((h.add_second.right _ (real_mtx Out₀.hp)).left _ (real_mtx sendA))
  simp only [Pi.zero_apply,Matrix.zero_mul,Matrix.mul_zero,add_zero] at g
  exact g

end Valid
end Canvas

/-! ## Spatial differentiation and pairing -/

def nabOp : Op X (Sp3 X) := mmulOp fun k => nab (freq k)
def nabSym : MS X (Sp3 X) := fun z => nab z.2

lemma nab_second : Second 1 (fun _ => nabOp (X := X)) (fun _ => nabSym) 0 := by
  refine Second.mmul _ nab ⟨?_,?_,?_⟩ (.mmul fun k => ?_) (fun _ _ => rfl)
  · exact .of_forall fun _ _ _ _ _ _ => by rw [lin_nab.map_smul,Real.rpow_one]
  · exact .of_forall fun _ _ _ _ _ => rfl
  · exact fun _ hz => ShiftJet.id.snd.snd.post (.of_compact sphere_compact
      (fun _ _ => lin_nab.cd contDiffAt_id) hz)
  · rw [freq_neg,lin_nab.map_neg,nab]
    exact Matrix.ext fun _ _ => by simp [mtx_apply,enc_apply]

lemma ap_nabOp (u : FSeq 3 (Idx X)) (i) :
    ap (fun v => v i) (nabOp u) = vdiffOp i u :=
  vecAt_ext fun _ => probe_ext fun _ => by
    rw [probe_diff,vecAt_ap,probe_mtx (lin_eval i),nabOp,vecAt_mmulOp,probe_nab]; rfl

lemma vreal_nabOp (u : FSeq 3 (Idx X)) (x) :
    vreal (nabOp u) x = fun i => vreal (vdiffOp i u) x :=
  funext fun i => by rw [← ap_nabOp,vreal_ap (lin_eval i)]

def pairOp (a : Op X Y) (b : Op X Z) : Op X (Y × Z) :=
  (ap (fun y => (y,0)) ∘ₗ a) + (ap (fun z => (0,z)) ∘ₗ b)

def stack (a : MatC X Y) (b : MatC X Z) : MatC X (Y × Z) :=
  ι₁ * a + ι₂ * b

def pairSym (a : MS X Y) (b : MS X Z) : MS X (Y × Z) :=
  fun z => stack (a z) (b z)

section
omit [FiniteDimensional ℝ X]

lemma ap_right (a : Op X Y) (b : Op X Z) (v) :
    ap Prod.snd (pairOp a b v) = b v := by
  rw [pairOp,LinearMap.add_apply,map_add,LinearMap.comp_apply,LinearMap.comp_apply,
    ap_ap lin_snd,ap_ap lin_snd,ap_zero,ap_id,zero_add]

lemma vreal_pairOp (a : Op X Y) (b : Op X Z) (v x) :
    vreal (pairOp a b v) x = (vreal (a v) x,vreal (b v) x) := by
  rw [pairOp,LinearMap.add_apply,map_add,Pi.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    vreal_ap (lin_id.pair lin_zero),vreal_ap (lin_zero.pair lin_id),Prod.mk_add_mk,
    add_zero,zero_add]

lemma stack_zero_left (b : MatC X Z) :
    stack (0 : MatC X Y) b = ι₂ * b := by rw [stack,Matrix.mul_zero,zero_add]

lemma stack_vec (a : MatC X Y) (b : MatC X Z) (v) :
    stack a b *ᵥ v = duo (a *ᵥ v) (b *ᵥ v) := by
  simp only [stack,duo,Matrix.add_mulVec,Matrix.mulVec_mulVec]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

lemma diff_mm {a : E → Matrix α β ℂ} {b : E → Matrix β γ ℂ}
    (da : DifferentiableAt ℝ a x) (db : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (fun t => a t * b t) x := by
  simpa only [Function.comp_apply,mmB_apply] using
    ((mmB (K := γ)).differentiableAt.comp x da).clm_apply db

lemma diff_mv {a : E → Matrix α β ℂ} {b : E → Arr β}
    (da : DifferentiableAt ℝ a x) (db : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (fun t => a t *ᵥ b t) x := by
  simpa only [Function.comp_apply,mvB_apply] using (mvB.differentiableAt.comp x da).clm_apply db

end

lemma act_pair {a : MS X Y} {b : MS X Z} {z}
    (da : DifferentiableAt ℝ a z) (db : DifferentiableAt ℝ b z) (a' b' f) :
    act (pairSym a b) (pairSym a' b') f z =
      duo (act a a' f z) (act b b' f z) := by
  unfold pairSym stack
  rw [act_add,act_left _ da,act_left _ db]
  · rfl
  · exact diff_mm (differentiableAt_const _) da
  · exact diff_mm (differentiableAt_const _) db

lemma Second.pair [QTAPI] {m} {A : Hy (ℝ → Op X Y)} {B : Hy (ℝ → Op X Z)}
    {a a' : Hy (ℝ → MS X Y)} {b b' : Hy (ℝ → MS X Z)}
    (ha : Second m A a a') (hb : Second m B b b') :
    Second m (fun t => pairOp (A t) (B t)) (fun t => pairSym (a t) (b t))
      (fun t => pairSym (a' t) (b' t)) :=
  (ha.left _ (real_mtx _)).add (hb.left _ (real_mtx _))

end

/-! ## Input slots -/

def chain {X' Y' Z' : Type} [Fintype Y']
    (b : Sym Y' Z') (a : Sym X' Y') : Sym X' Z' :=
  fun z => b z * a z

namespace Canvas
variable (c : Canvas)

def lowerSlot : Slot I (Idx Low) := ⟨c.lowOp,c.low⟩

def grad (t) := chain nabSym (c.low t)
def grad' (t) := behind nabSym 0 (c.low t) 0

def midOp (t : ℝ) : Op State Mid := pairOp (nabOp ∘ₗ c.lowOp t) (c.highOp t)
def mid (t : ℝ) : MS State Mid := pairSym (c.grad t) (c.high t)
def mid' (t : ℝ) : MS State Mid := pairSym (c.grad' t) 0

def highest (t) := chain nabSym (c.high t)
def highest' (t) := behind nabSym 0 (c.high t) 0

def u₀ : Slot I (Idx In₀) :=
  ⟨fun t => pairOp (c.lowOp t) (c.midOp t), fun t => pairSym 0 (c.mid t)⟩

def u₁ : Slot I (Idx In₁) :=
  ⟨fun t => pairOp (c.u₀.op t) (nabOp ∘ₗ c.highOp t), fun t => pairSym 0 (c.highest t)⟩

def u₀' (t) := pairSym (c.low t) (c.mid' t)
def u₁' (t) := pairSym (c.u₀.top t) (c.highest' t)

variable (t : ℝ)

lemma mid_top (z) : c.mid t z = (c.pixel t z).M := rfl
lemma highest_top (z) : c.highest t z = (c.pixel t z).N := rfl

lemma u₀_top (z) : c.u₀.top t z = ι₂ * (c.pixel t z).M := by
  change stack (0 : MatC State Low) (c.mid t z) = _
  rw [mid_top,stack_zero_left]

lemma u₁_top (z) : c.u₁.top t z = ι₂ * (c.pixel t z).N := by
  change stack (0 : MatC State In₀) (c.highest t z) = _
  rw [highest_top,stack_zero_left]

lemma ap_high (u) : ap (fun p : In₀ => p.2.h) (c.u₀.op t u) = c.highOp t u := by
  have lh : Lin Mid.h := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  rw [← ap_ap lh Prod.snd]
  change ap Mid.h (ap Prod.snd (pairOp _ _ u)) = _
  rw [ap_right]
  exact ap_right _ _ _

def fields (u : FSeq 3 I) (x : V 3) : In₁ :=
  let l := c.lowOp t u
  let h := c.highOp t u
  ((vreal l x, fun i => vreal (vdiffOp i l) x, vreal h x),
    fun i => vreal (vdiffOp i h) x)

lemma vreal_midOp (u x) :
    vreal (c.midOp t u) x = (c.fields t u x).1.2 := by
  exact (vreal_pairOp _ _ u x).trans (by rw [LinearMap.comp_apply,vreal_nabOp]; rfl)

lemma vreal_u₀ (u x) : vreal (c.u₀.op t u) x = (c.fields t u x).1 :=
  (vreal_pairOp _ _ u x).trans (by rw [vreal_midOp]; rfl)

lemma vreal_u₁ (u x) : vreal (c.u₁.op t u) x = c.fields t u x :=
  (vreal_pairOp _ _ u x).trans (by rw [vreal_u₀,LinearMap.comp_apply,vreal_nabOp]; rfl)

namespace Valid
variable {c : Hy Canvas} {r : Response} [QTAPI] [FeedbackAPI] (h : Canvas.Valid r c)
include h

lemma highest_second :
    Second 1 (fun t => nabOp ∘ₗ c.highOp t) c.highest c.highest' :=
  (nab_second.comp h.high_second).order (add_zero _)

variable [LiftAPI]

lemma grad_second :
    Second 0 (fun t => nabOp ∘ₗ c.lowOp t) c.grad c.grad' :=
  (nab_second.comp h.low_second).order (add_neg_cancel _)

lemma mid_second : Second 0 c.midOp c.mid c.mid' :=
  h.grad_second.pair h.high_second

lemma u₀_second : Second 0 c.u₀.op c.u₀.top c.u₀' :=
  (h.low_second.raise.order (neg_add_cancel _)).pair h.mid_second

lemma u₁_second : Second 1 c.u₁.op c.u₁.top c.u₁' :=
  (h.u₀_second.raise.order (zero_add _)).pair h.highest_second

end Valid
end Canvas

/-! ## Compilation -/

namespace Canvas
variable (c : Canvas) (r : Reply) (d : ℝ)

def inkGas (t : ℝ) (x : V 3) := emit (c.slice t x) (c.slice t x).gas
def fence (t) (a) (z) := (c.pixel t z).fence r (tilt d a)

def system : Sys I layout where
  d t := -c.v₀.op t (vhat (c.inkGas t))
  L := c.lowerSlot
  U₀ := c.u₀
  U₁ := c.u₁
  V₀ := c.v₀
  V₁ := c.v₁
  c₀ t x a := (c.slice t x).row₀ r (c.dataD t x) (tilt d a)
  c₁ t x a := (c.slice t x).row₁ r (c.dataD t x) (tilt d a)
  c₂ t x a := (c.slice t x).row₂ r (tilt d a)
  R t a z := (c.fence r d t a z).R
  Rinv t a z := (c.fence r d t a z).inv
  D t a z := (c.fence r d t a z).loss
  phase σ t a z := (c.pixel t z).frequency (tilt d a) σ
  wave σ t a z := (c.fence r d t a z).T * (c.fence r d t a z).P σ
  damp j t z := (c.fence r d t 0 z).Q j
  rate := Fence.rate

/-! ### Pointwise spectral verification -/

local notation "S" => (c.system r d)
local notation "fenceAt" => c.fence r d

def c₀ (t : ℝ) (a : layout.Low) : MS In₀ Out₁ := fun z => (S).c₀ t z.1 a
def c₁ (t : ℝ) (a : layout.Low) : MS In₁ Out₀ := fun z => (S).c₁ t z.1 a

def rowP (t a) := chain (c.c₀ r d t a) (c.u₀.top t)
def rowR (t a) := chain (c.c₁ r d t a) (c.u₁.top t)

lemma G_rows (t a) :
    (S).G t a = fun z =>
      c.v₁.top t z * c.rowP r d t a z + c.v₀.top t z * c.rowR r d t a z := by
  unfold Sys.G
  simp only [Matrix.mul_assoc]
  rfl

variable {r}

lemma P_eq (hr : r.Law) (t a z) :
    c.rowP r d t a z =
      (c.pixel t z).first r ((c.slice t z.1).leanBy (tilt d a)) := by
  rewrite [rowP,chain,u₀_top,← Matrix.mul_assoc]
  exact congrArg (· * _) ((c.slice t z.1).row₀_lead (c.dataD t z.1) _ hr)

lemma R_eq [MaxwellAPI] (hr : r.Law) (t a z) :
    c.rowR r d t a z =
      (c.pixel t z).second ((c.slice t z.1).leanBy (tilt d a)) := by
  rewrite [rowR,chain,u₁_top,← Matrix.mul_assoc]
  exact congrArg (· * _) ((c.slice t z.1).row₁_lead (c.dataD t z.1) _ hr)

variable {c} {t : ℝ} {z : PS 3}

lemma G_fence [MaxwellAPI] (hp : (c.pixel t z).Valid) (hr : r.Law) (a) :
    (S).G t a z = (c.pixel t z).r • (fenceAt t a z).G := by
  simp only [G_rows,c.P_eq d hr,c.R_eq d hr]
  exact (smul_inv_smul₀ hp.ok.pos.ne' ((c.pixel t z).G _ _)).symm

variable (r) in
lemma val_fence (hp : (c.pixel t z).Valid) (σ a) :
    Complex.I * (S).phase σ t a z = (c.pixel t z).r • (fenceAt t a z).val σ := by
  have e : (fenceAt t a z).phase σ = (c.pixel t z).r⁻¹ * (S).phase σ t a z := rfl
  rw [Fence.Config.val,e,← mul_smul_comm,Complex.real_smul,← Complex.ofReal_mul,
    mul_inv_cancel_left₀ hp.ok.pos.ne']

variable {d}

lemma perturbed [MaxwellAPI] [LiftAPI] [FeedbackAPI] (hp : (c.pixel t z).Valid)
    (hr : r.Law) {a} (hs : (c.pixel t z).Safe r (tilt d a)) :
    Perturbed S t a z := by
  have w : (fenceAt t a z).Works := hp.works hr _ hs.change
  have g : (fenceAt t a z).Clear := hs.clear
  let inst : DecidableEq I := inferInstance
  constructor
  · intro i
    obtain rfl := Subsingleton.elim i inst
    exact g.left_inv
  · rewrite [G_fence d hp hr,Matrix.conjTranspose_smul,star_trivial,Matrix.mul_smul,
      Matrix.smul_mul,← smul_add,eucl_is_rad,← smul_neg]
    exact congrArg ((c.pixel t z).r • ·) (w.dissipation g)
  · intro σ
    rewrite [G_fence d hp hr, val_fence r d hp,Matrix.smul_mul,smul_assoc]
    exact congrArg ((c.pixel t z).r • ·) (w.right σ)

section
variable (c r)

lemma phase_base (hd : 0 < d) (σ t z) :
    (S).phase σ t 0 z = c.phase σ t z := by
  change (c.pixel t z).frequency _ σ = _
  rw [tilt_zero hd,Pixel.frequency,Backdrop.leanBy_zero]
  rfl

lemma fence_base (hd : 0 < d) (t z) :
    fenceAt t 0 z = (c.pixel t z).config r (c.pixel t z).b := by
  rw [fence,tilt_zero hd,Pixel.fence_zero]

end

section
variable [MaxwellAPI] [LiftAPI] [FeedbackAPI] (hp : (c.pixel t z).Valid)
  (hr : r.Law) (hd : 0 < d)
include hp hr hd

lemma isBase : (fenceAt t 0 z).Base := by rw [c.fence_base r hd]; exact hp.base hr

lemma proj (i) : (S).proj i t z = (fenceAt t 0 z).proj i := by
  rcases i with σ|_
  · change (fenceAt t 0 z).T * _ = _
    rw [(isBase hp hr hd).T,Matrix.one_mul]
  · rfl

lemma wave_base (σ) : (S).wave σ t 0 z = (c.pixel t z).wave r σ := by
  change (S).proj (.inl σ) t z = _
  rewrite [proj hp hr hd,c.fence_base r hd]
  rfl

lemma diagonal : Diagonal S t z := by
  have b := isBase hp hr hd
  let inst : DecidableEq I := inferInstance
  constructor
  · intro i
    obtain rfl := Subsingleton.elim i inst
    simp only [proj hp hr hd]
    exact b.total
  · intro i
    rw [proj hp hr hd]; exact b.idem i
  · intro i j ne
    rw [proj hp hr hd,proj hp hr hd]; exact b.orth ne
  · intro i
    have e : (S).eig i t z = (c.pixel t z).r • (fenceAt t 0 z).eig i := by
      rcases i with σ|j
      · exact val_fence r d hp σ 0
      · change _ * (eucl z.2 : ℂ) = _
        rw [eucl_is_rad,mul_comm,Complex.real_smul]
        rfl
    rw [e,proj hp hr hd,G_fence d hp hr,Matrix.smul_mul,b.diag,smul_assoc]

end
end Canvas

/-! ### Uniform estimates -/

structure Checked (r : Reply) (c : Hy Canvas) (d : Hy ℝ) : Prop where
  law : r.Law
  ok : Canvas.Valid r.resp c
  aperture : Aperture r c d

namespace Checked
variable {r : Reply} {c : Hy Canvas} {d : Hy ℝ} (h : Checked r c d)
local notation "S" => c.system r d
include h

lemma phase : Ev (∀ σ t, (S).phase σ t 0 = c.phase σ t) :=
  h.aperture.pos.mono fun hd σ t => funext (c.phase_base r hd σ t)

lemma hom_fence [FeedbackAPI] [LiftAPI]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Fence.Config I → E)
    (dg : ∀ p l, Pixel.Safe p r l →
      ContDiffAt ℝ ∞ (fun z => g (z.1.fence r z.2)) (p,l)) :
    HomGood₂ 0 (fun t a z => g (c.fence r d t a z)) :=
  h.aperture.hom h.ok 0 (fun p l => g (p.fence r l)) dg
    (fun _ _ _ hs => by rw [Pixel.scale_fence h.law _ hs, Real.rpow_zero,one_smul])

variable [MaxwellAPI]

lemma c₀ : CoeffGood (S).c₀ :=
  h.aperture.rows h.ok (fun b => b.row₀ r)
    (fun _ D _ hb => hb.cd_row₀ D h.law) (fun _ _ _ => Backdrop.real_row₀ _ _ _ _)

lemma c₁ : CoeffGood (S).c₁ :=
  h.aperture.rows h.ok (fun b => b.row₁ r)
    (fun _ D _ hb => hb.cd_row₁ D h.law) (fun _ _ _ => Backdrop.real_row₁ _ _ _ _)

lemma c₂ : CoeffGood (S).c₂ :=
  h.aperture.rows h.ok (fun b _ => b.row₂ r)
    (fun _ D _ hb => hb.cd_row₂ D h.law) (fun _ _ _ => Backdrop.real_row₂ _ _ _)

lemma source [QTAPI] [FeedbackAPI] : SourceGood (S).d := by
  have g : Macro (fun t x => enc (c.inkGas t x)) :=
    h.ok.macro_of_base (fun b => enc (emit b b.gas)) fun _ hb =>
      cd_enc (cd_emit contDiffAt_id (Backdrop.lin_gas.cd contDiffAt_id) hb.frame)
  have v : SourceGood (fun t => vhat (c.inkGas t)) := by
    simp only [vhat_eq]
    exact .analyze g (.of_forall fun _ => funext fun _ => star_enc _)
  exact (v.op h.ok.v₀_second.slot.principal).neg

omit h [MaxwellAPI] in
private lemma dcoeff {ι κ : Type} [Fintype ι] [Fintype κ] {a : Hy (Coeff layout ι κ)}
    (ha : CoeffGood a) : Ev (∀ t x, DifferentiableAt ℝ (a t x) 0) :=
  (ha.smooth 1).mono fun he t x => ((he.differentiable (by simp)) ((t,x),0)).comp 0
    ((differentiableAt_const _).prodMk differentiableAt_id)

lemma test [LiftAPI] [FeedbackAPI] : Ev (∀ t x, Test r c (S) t x) := by
  have hr := h.law
  filter_upwards [h.ok.base_regular,h.aperture.pos,h.ok.cd_pixel 1,dcoeff h.c₀,dcoeff h.c₁]
    with _ hb hd cd d₀ d₁ t x
  have b : (c.slice t x).Regular := hb _
  refine ⟨b,fun {ξ} hn => ?_, fun _ => rfl,fun ξ => c.u₀_top t (x,ξ), fun ξ => c.u₁_top t (x,ξ),
    fun _ => rfl, fun _ => rfl, fun _ hn => Canvas.wave_base ⟨b,hn⟩ hr hd,?_,?_,?_⟩
  · exact (cd (t,x,ξ) hn).comp ξ (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  · exact fun l => b.vertex₀ (c.dataD t x) l hr (d₀ t x)
      ((tilt_near hd).mono fun _ e => congrArg ((c.slice t x).row₀ r _) e)
  · exact fun l => b.vertex₁ (c.dataD t x) l hr (d₁ t x)
      ((tilt_near hd).mono fun _ e => congrArg ((c.slice t x).row₁ r _) e)
  · have e : (S).q₂ t x = (c.slice t x).row₂ r 0 :=
      congrArg ((c.slice t x).row₂ r) (tilt_zero hd)
    rw [e]
    exact (c.slice t x).row₂_pair hr

end Checked

lemma comparable {x : Hy ℝ} (hx : Std 2 x) (hp : Ev (0 < x)) : x ≐[sharp] 1 := by
  refine ⟨hx.level_bound,Budget.bound_level_iff.mpr
    ⟨x⁻¹,by ustd [hx],hp.mono fun p => inv_pos.mpr p,?_⟩⟩
  filter_upwards [hp] with _ p
  rw [abs_one,abs_of_pos p,inv_mul_cancel₀ p.ne']

lemma speed_bound {b : Hy Backdrop} (hb : Halo 2 {b : Backdrop | b.Regular} b)
    (he : Ev (b.Regular)) (ξ : Hy (V 3)) :
    ‖ξ‖ ≲[sharp] Real.sqrt (bil (speedForm b.cof) ξ ξ) := by
  have eucl_pos {v : V 3} (h : v ≠ 0) := (norm_pos_iff.mpr h).trans_le (norm_le_eucl v)
  by_cases e : Ev (ξ = 0)
  · exact (Budget.Bound.of_ev_eq (e.mono fun h => norm_eq_zero.mpr h)).trans .zero
  have hn := ev_not.mpr e
  let η : Hy (V 3) := (eucl ξ)⁻¹ • ξ
  have hu : Ev (eucl η = 1) := by
    filter_upwards [hn] with _ h
    rw [eucl_smul,abs_of_pos (inv_pos.mpr (eucl_pos h)),inv_mul_cancel₀ (eucl_pos h).ne']
  let f (p : Backdrop × V 3) := (Real.sqrt (bil (speedForm p.1.cof) p.2 p.2))⁻¹
  have cont (p : Backdrop × V 3) (hb : p.1.Regular) (hv : p.2 ≠ 0) :
      ContinuousAt f p := by
    refine ContinuousAt.inv₀ (ContinuousAt.sqrt ?_)
      (Real.sqrt_pos.mpr (speedForm_pos hb.frame hv)).ne'
    have cm := cd_speedForm (Backdrop.lin_cof.cd (contDiffAt_fst (n := ∞))) hb.frame
      (z := p)
    refine ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞) ?_
    simp only [bil,Matrix.mulVec,dotProduct]
    exact ContDiffAt.sum fun i _ =>
      (contDiffAt_pi.mp contDiffAt_snd i).mul
        (ContDiffAt.sum fun j _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp cm i) j).mul (contDiffAt_pi.mp contDiffAt_snd j))
  have g := ((hb.prod (.of_isCompact sphere_compact hu)).map
    (f := f) (fun p h => cont p h.1 (unit_ne h.2)) (Set.mapsTo_univ ..)).bound
  have q := g.mul (.refl (Real.sqrt (bil (speedForm b.cof) ξ ξ)))
  simp only [one_mul] at q
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) q
  filter_upwards [he,hn] with _ hb hn
  have h := eucl_pos hn
  have w := Real.sqrt_pos.mpr (speedForm_pos hb.frame hn)
  refine (norm_le_eucl _).trans (le_of_eq ?_)
  have e (r : ℝ) (v : V 3) (g : Mat 3 3) :
      bil g (r • v) (r • v) = r^2 * bil g v v := by
    rw [bil,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,sq]; rfl
  simp only [f,η,e]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr h.le),
    Real.norm_of_nonneg (by positivity),mul_inv,inv_inv,mul_assoc,
    inv_mul_cancel₀ w.ne',mul_one]

namespace Checked
variable {r : Reply} {c : Hy Canvas} {d : Hy ℝ} (h : Checked r c d)
local notation "S" => c.system r d
include h

lemma dispersion :
    Dispersion (S) (fun t x => drift (c.slice t x).cof)
      (fun t x => speedForm (c.slice t x).cof) where
  shift := h.ok.macro_of_base (fun b => drift b.cof)
    (fun _ hb => cd_drift (Backdrop.lin_cof.cd contDiffAt_id) hb.frame)
  form := h.ok.macro_of_base (fun b => speedForm b.cof)
    (fun _ hb => cd_speedForm (Backdrop.lin_cof.cd contDiffAt_id) hb.frame)
  symmetric := h.ok.base_regular.mono fun hb _ _ => speedForm_symm (hb _).frame
  elliptic t x ξ := speed_bound (h.ok.base_halo (tx t x))
    (h.ok.base_regular.mono fun hb => hb _) _
  phase := by
    filter_upwards [h.phase,h.ok.base_regular] with _ e hb σ t x ξ hn
    rw [e]
    exact phi_sqrt (hb _).frame hn σ

lemma good [LiftAPI] [MaxwellAPI] [FeedbackAPI] [InteractionAPI] [QTAPI] :
    Good (S) where
  d := h.source
  L := h.ok.low_second.slot
  U₀ := h.ok.u₀_second.slot
  U₁ := h.ok.u₁_second.slot
  V₀ := h.ok.v₀_second.slot
  V₁ := h.ok.v₁_second.slot
  c₀ := h.c₀
  c₁ := h.c₁
  c₂ := h.c₂
  R := h.hom_fence Fence.Config.R fun _ _ hs => (hs.smooth h.law).R hs.clear
  Rinv := h.hom_fence Fence.Config.inv fun _ _ hs => (hs.smooth h.law).inv hs.clear
  D := h.hom_fence Fence.Config.loss fun _ _ hs => (hs.smooth h.law).loss hs.clear
  phase σ := h.aperture.hom h.ok 1 (fun p l => p.frequency l σ)
    (fun _ _ hs => hs.cd_frequency σ) (fun _ _ _ hs => by
      rw [Real.rpow_one,smul_eq_mul,Pixel.scale_frequency _ _ _ hs])
  wave σ := h.hom_fence (fun f => f.T * f.P σ)
    (fun _ _ hs => cd_mul (hs.smooth h.law).T ((hs.smooth h.law).proj _))
  damp j := (h.hom_fence (fun f => f.Q j) (fun _ _ hs => (hs.smooth h.law).proj _)).freeze 0
  length := .of_forall fun _ => rfl
  rate j := ⟨.of_forall (Fence.rate_pos j), comparable (.const _) (.of_forall (Fence.rate_pos j))⟩
  perturbed :=
    ⟨1,.of_forall one_pos,⟨.refl _,.refl _⟩,by
      filter_upwards [h.ok.pixel_valid,h.aperture.pixel_safe h.ok h.law]
        with _ hp hs t a z _ hn
      exact Canvas.perturbed (hp t z hn) h.law (hs t z hn a)⟩
  diagonal := (h.ok.pixel_valid.and h.aperture.pos).mono
    fun ⟨hp,hd⟩ _ _ hn => Canvas.diagonal (hp _ _ hn) h.law hd
  dispersion := ⟨_,_,h.dispersion⟩
  null := h.test.mono fun e => null_of_test h.law e

end Checked

/-! ## Image -/

lemma rhs_charge (s : Sys I layout) (t : ℝ) (u)
    (P : V 3 → Out₁) (R g : V 3 → Out₀)
    (hd : s.d t = -s.V₀.op t (vhat g))
    (h : ∀ x,
      s.c₀ t x (s.b t u x) *ᵥ s.U₀.read t u x = enc (P x) ∧
      s.c₁ t x (s.b t u x) *ᵥ s.U₁.read t u x +
        s.c₂ t x (s.b t u x) *ᵥ outer (s.U₀.read t u x) (s.U₀.read t u x) =
        enc (R x) + enc (g x)) :
    s.F t u = s.V₁.op t (vhat P) + s.V₀.op t (vhat R) := by
  rw [Sys.F,hd,funext (fun x => (h x).1),
    funext (fun x => ((h x).2.trans (enc_add _ _).symm :
      _ = enc ((R+g) x))),← vhat_eq,← vhat_eq,map_add,map_add]
  abel

lemma slot_read {S : Slot I (Idx X)} {t : ℝ} (hr : RealOp (S.op t))
    {u} (hu : vflipConj u = u) (x) :
    S.read t u x = enc (vreal (S.op t u) x) :=
  (enc_vreal (by rw [hr,hu]) x).symm

namespace Canvas
variable (c : Canvas) (r : Reply) (d t : ℝ)
local notation "S" => c.system r d

lemma readHi (u) : hi (S) t u = c.highOp t u := c.ap_high _ _
lemma read_eq (u x) : readFields (S) t u x = c.fields t u x := by
  rw [readFields,readHi]
  rfl

lemma b_eq (u x) : (S).b t u x = coords (c.fields t u x).1.1 :=
  funext fun _ => (coords_dec ((S).L.read t u x) _).symm.trans (by
    rw [← vreal_lo]
    rfl)

variable {c r d t} [MaxwellAPI] [DivAPI] [LiftAPI] [FeedbackAPI]

lemma imageAt (hr : r.Law) (hd : 0 < d)
    (he : ∀ x, c.Effective r.resp (tx t x))
    (cd : ContDiff ℝ 1 c.base)
    (hs : ∀ z a, (c.base z).Safe (tilt d a))
    (hp : ∀ z, z.2 ≠ 0 → (c.pixel t z).Valid)
    (h₀ : RealOp ((S).U₀.op t)) (h₁ : RealOp ((S).U₁.op t)) :
    ImageAt r.resp c (S) c.addSlot (d/2) t where
  low u := DFunLike.congr_fun (c.lowOp_spatial t) u
  high u := by
    rw [readHi]
    exact DFunLike.congr_fun (c.highOp_spatial t) u
  damps x ξ hn := (hp (x,ξ) hn).damps
  evolution u hu hf := by
    simp only [read_eq]
    let q x := c.chargeAt r.resp (tx t x) (c.fields t u x)
    rewrite [rhs_charge (S) t u (fun x => (q x).1) (fun x => (q x).2) (c.inkGas t) rfl]
    · exact c.send ..
    intro x
    let w := c.fields t u x
    have e : tilt d ((S).b t u x) = w.1.1 := by
      rw [b_eq, tilt_coords hd (show ‖(c.fields t u x).1.1‖ ≤ _ from hf x)]
    have b : (c.slice t x).Safe w.1.1 := e ▸ hs _ _
    rewrite [slot_read h₀ hu,slot_read h₁ hu,
      show vreal ((S).U₀.op t u) x = w.1 from c.vreal_u₀ t u x,
      show vreal ((S).U₁.op t u) x = w from c.vreal_u₁ t u x]
    have z := (he x).zero_charge cd.contDiffAt
    constructor
    · rewrite [show (S).c₀ t x ((S).b t u x) = (c.slice t x).row₀ r (c.dataD t x) w.1.1 from
        congrArg ((c.slice t x).row₀ r (c.dataD t x)) e]
      exact b.exact₀ (c.dataD t x) hr (congrArg Prod.fst z) w.1.2 w.2
    · rewrite [show (S).c₁ t x ((S).b t u x) = (c.slice t x).row₁ r (c.dataD t x) w.1.1 from
        congrArg ((c.slice t x).row₁ r (c.dataD t x)) e,
      show (S).c₂ t x ((S).b t u x) = (c.slice t x).row₂ r w.1.1 from
        congrArg ((c.slice t x).row₂ r) e]
      exact b.exact₁ (c.dataD t x) hr (congrArg Prod.snd z) w.1.2 w.2

end Canvas

lemma Canvas.Valid.base_cd {c : Hy Canvas} {r} (h : Canvas.Valid r c) (k : ℕ) :
    Ev (ContDiff ℝ k c.base) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun z => (h.jet z k).cd

lemma Checked.image [QTAPI] [MaxwellAPI] [DivAPI] [LiftAPI] [FeedbackAPI]
    {r : Reply} {c : Hy Canvas} {d : Hy ℝ} (h : Checked r c d) :
    Image r.resp c (c.system r d) := by
  have hd : Ev (0 < d/2) := h.aperture.pos.mono fun p => half_pos p
  have := h.aperture.std
  refine ⟨c.addSlot,d/2,h.ok.add_second.slot,hd,comparable (by ustd [this]) hd,?_⟩
  filter_upwards [h.aperture.pos,h.ok.effective,h.ok.base_cd 1,h.aperture.base_safe,
    h.ok.pixel_valid,h.ok.u₀_second.real,h.ok.u₁_second.real]
    with _ hp he cd hs hv h₀ h₁ t ht
  exact Canvas.imageAt h.law hp (fun _ => he _ ht) cd hs (hv t) (h₀ t) (h₁ t)

/-! ## Two-term expansion -/

namespace Canvas
variable (c : Canvas) (r : Reply) (d t : ℝ)
local notation "S" => c.system r d

def p' := behind (c.c₀ r d t 0) 0 (c.u₀.top t) (c.u₀' t)
def r' := behind (c.c₁ r d t 0) 0 (c.u₁.top t) (c.u₁' t)
def wingP := chain (c.v₁.top t) (c.rowP r d t 0)
def wingR := chain (c.v₀.top t) (c.rowR r d t 0)
def wingP' := behind (c.v₁.top t) 0 (c.rowP r d t 0) (c.p' r d t)
def wingR' := behind (c.v₀.top t) 0 (c.rowR r d t 0) (c.r' r d t)
def sublead := fun z => c.wingP' r d t z + c.wingR' r d t z

lemma wings : (S).G t 0 = fun z => c.wingP r d t z + c.wingR r d t z :=
  c.G_rows ..

end Canvas

namespace Checked
variable [QTAPI] [MaxwellAPI] [LiftAPI] [FeedbackAPI] {r : Reply} {c : Hy Canvas}
  {d : Hy ℝ} (h : Checked r c d)
local notation "S" => c.system r d
include h

lemma P_second :
    Second 0 (fun t => vmulOp (fun x => (S).c₀ t x 0) ∘ₗ c.u₀.op t)
      (fun t => c.rowP r d t 0) (c.p' r d) :=
  ((Second.vmul (h.c₀.freeze 0) (h.c₀.real.mono fun e t x => e t x 0)).comp
    h.ok.u₀_second).order (zero_add 0)

lemma R_second :
    Second 1 (fun t => vmulOp (fun x => (S).c₁ t x 0) ∘ₗ c.u₁.op t)
      (fun t => c.rowR r d t 0) (c.r' r d) :=
  ((Second.vmul (h.c₁.freeze 0) (h.c₁.real.mono fun e t x => e t x 0)).comp
    h.ok.u₁_second).order (zero_add 1)

lemma expansion : Second 1 (S).H (fun t => (S).G t 0) (c.sublead r d) := by
  unfold Sys.H
  simp only [Canvas.wings]
  exact ((h.ok.v₁_second.comp h.P_second).order (add_zero _)).add
    ((h.ok.v₀_second.comp h.R_second).order (zero_add _))

end Checked

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
