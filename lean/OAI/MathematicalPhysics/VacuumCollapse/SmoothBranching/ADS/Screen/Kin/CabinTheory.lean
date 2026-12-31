module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarWidthTheory

/-!
# Work and charge algebra in the cabin

Scalar linearity facts; the charge terms differentiated in time reduce
to scalar products involving only the lapse and axial slots, so
commuting integration and differentiation is not needed.

For a neat configuration `hc : Neat P c`, `charges hc` provides both
sets of charge rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext
open scoped Matrix

variable [Zoom]

/-! ## Agreement -/

variable {c d F G : Pair}

namespace Same

theorem refl (c) : Same c c :=
  ⟨fun _ _ => rfl,rfl⟩

theorem symm (hc : Same c d) : Same d c :=
  ⟨hc.1.symm,hc.2.symm⟩

theorem trans (hc : Same c d) (hd : Same d F) : Same c F :=
  ⟨hc.1.trans hd.1,hc.2.trans hd.2⟩

theorem add (hc : Same c d) (hF : Same F G) : Same (c+F) (d+G) :=
  ⟨fun _ hx => congrArg₂ (·+·) (hc.1 hx) (hF.1 hx), congrArg₂ (·+·) hc.2 hF.2⟩

theorem sub (hc : Same c d) (hF : Same F G) : Same (c-F) (d-G) :=
  ⟨fun _ hx => congrArg₂ (·-·) (hc.1 hx) (hF.1 hx), congrArg₂ (·-·) hc.2 hF.2⟩

theorem neg (hc : Same c d) : Same (-c) (-d) :=
  ⟨fun _ hx => congrArg (-·) (hc.1 hx), congrArg (-·) hc.2⟩

theorem smul (hc : Same c d) (a : K) : Same (a • c) (a • d) :=
  ⟨fun _ hx => congrArg (a • ·) (hc.1 hx), congrArg (a • ·) hc.2⟩

end Same

/-! ## Work -/

theorem pair_comm (a b : Knob) : pair a b = pair b a := by
  simp only [pair, mul_comm]

theorem pair_zero (a) : pair 0 a = 0 := by
  simp [pair]

theorem pair_add (a b c) : pair (a+b) c = pair a c + pair b c := by
  simp only [pair, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, integralZ_add]
  rw [add_add_add_comm (∫ᶻ _, _ ∂_) _ _ _,add_add_add_comm]

theorem pair_smul (a : K) (b c) : pair (a • b) c = a * pair b c := by
  simp only [pair, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_assoc, integralZ_const_mul, mul_add]

theorem pair_lev (a b) : pair a (lev b) = a.2.1 * b.2.1 + a.2.2 * b.2.2 := by
  simp [pair, lev]

theorem spoke_srad (T : K) {r} (hr : 0 ≤ r) (n : KS2) :
    srad (ktx T (r • n.val)) = r := by
  rw [srad,ksp_ktx,smul_dotProduct,dotProduct_smul,n.prop,smul_eq_mul,smul_eq_mul,
      mul_one,← pow_two,K.sqrt_sq hr]

theorem spoke_mem (T : K) {r} (hr : r ∈ Set.Icc (3 : K) 4) (n : KS2) :
    ktx T (r • n.val) ∈ cabin := by
  change srad _ ∈ Set.Icc _ _
  rwa [spoke_srad _ ((by norm_num : (0 : K) ≤ 3).trans hr.1)]

theorem face_mem_cabin (T n) : face T n ∈ cabin :=
  spoke_mem T ⟨le_rfl, by norm_num⟩ n

theorem ann_congr {f g} (T) (h : ∀ x ∈ cabin, x 0 = T → f x = g x) :
    ann T f = ann T g :=
  integralZ_congr fun r hr => congrArg (_ * ·) (integralZ_congr fun n _ => by
    rw [boxZ_set_k, Set.uIcc_of_le (by norm_num)] at hr
    exact h _ (spoke_mem T hr n) rfl)

theorem ann_add (T : K) (f g : KV 4 → K) :
    ann T (fun x => f x + g x) = ann T f + ann T g := by
  simp only [ann,integralZ_add,mul_add]

theorem ann_mul (T a : K) (f : KV 4 → K) :
    ann T (fun x => a * f x) = a * ann T f := by
  unfold ann
  rw [← integralZ_const_mul]
  refine integralZ_congr fun _ _ => ?_
  rw [integralZ_const_mul,mul_left_comm]

theorem slab_congr {f g} (P) (h : Set.EqOn f g cabin) : slab P f = slab P g :=
  integralZ_congr fun T _ => ann_congr T fun _ hx _ => h hx

theorem slab_add (P : K) (f g : KV 4 → K) :
    slab P (fun x => f x + g x) = slab P f + slab P g := by
  simp only [slab,ann_add,integralZ_add]

theorem slab_mul (P a : K) (f : KV 4 → K) :
    slab P (fun x => a * f x) = a * slab P f := by
  simp only [slab,ann_mul,integralZ_const_mul]

theorem work_congr (P) (hF : Same F G) (hc : Same c d) :
    work P F c = work P G d := by
  unfold work
  rw [hF.2,hc.2]
  exact congrArg (· + _) (slab_congr P fun _ hx => congrArg₂ EE.pair (hF.1 hx) (hc.1 hx))

theorem work_comm (P F G) : work P F G = work P G F := by
  simp only [work,EE.pair,mul_comm,pair_comm]

theorem work_add (P F G c) : work P (F+G) c = work P F c + work P G c := by
  simp only [work,Prod.fst_add,Pi.add_apply,EE.pair,Matrix.add_apply,add_mul,
    Finset.sum_add_distrib,slab_add,Prod.snd_add,pair_add,integralZ_add]
  exact add_add_add_comm ..

theorem work_smul (P a : K) (F c) : work P (a • F) c = a * work P F c := by
  simp only [work,Prod.smul_fst,Pi.smul_apply,EE.pair,Matrix.smul_apply,smul_eq_mul,mul_assoc,
    ← Finset.mul_sum,slab_mul,Prod.smul_snd,pair_smul,integralZ_const_mul,mul_add]

theorem work_zero (P c) : work P 0 c = 0 := by
  simpa only [zero_smul,zero_mul] using work_smul P 0 0 c

theorem work_neg (P F c) : work P (-F) c = -work P F c := by
  simpa only [neg_one_smul,neg_one_mul] using work_smul P (-1) F c

theorem work_sub (P F G c) : work P (F-G) c = work P F c - work P G c := by
  rw [sub_eq_add_neg,work_add,work_neg,← sub_eq_add_neg]

/-! ## Flux and charge rules -/

theorem flux_congr {g g' f f' : Inn} (hg : Set.EqOn g g' cabin) (hf : Set.EqOn f f' cabin)
    (X T) : flux g f X T = flux g' f' X T := by
  refine congrArg (_ * ·) (integralZ_congr fun n _ => ?_)
  beta_reduce
  rw [hg (face_mem_cabin ..),hf (face_mem_cabin ..)]

theorem flux_add (g f f' X T) : flux g (f+f') X T = flux g f X T + flux g f' X T := by
  simp only [flux,Pi.add_apply,Matrix.add_mulVec,dotProduct_add,integralZ_add,mul_add]

theorem flux_smul (g f X T) (a : K) : flux g (a • f) X T = a * flux g f X T := by
  simp only [flux,Pi.smul_apply,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
    integralZ_const_mul]
  exact mul_left_comm ..

variable {P : K}

theorem NeatK.holAt_time {a : Dials} (ha : NeatK P a) (T n) :
    HolAt (fun t => readK a (t,n)) T := by
  obtain ⟨r,h⟩ := ha.smooth
  have hh := h.hol (T,n) (Set.mem_univ _)
  rw [kBall_prod,kBall_eq_disc] at hh
  refine ⟨r,fun _ hg hm => hh (hg.pair (.const n)) (fun _ hz => ⟨hm hz,?_⟩)⟩
  exact mem_kBall

private theorem lever (hF : Neat P F) (hc : Neat P c) (T) :
    HolAt (fun t => pair (F.2 t) (lev (c.2 t))) T := by
  simp only [pair_lev]
  have h := (hF.screen.holAt_time T (KSph.toSph 0)).snd
  have j := (hc.screen.holAt_time T (KSph.toSph 0)).snd
  exact (h.fst.mul j.fst).add (h.snd.mul j.snd)

private theorem rateHol (hF : Neat P F) (T) : HolAt (fun t => (F.2 t).2.2) T :=
  (hF.screen.holAt_time T (KSph.toSph 0)).snd.snd

structure ChargeOps (P : K) (c : Pair) : Prop where
  time_add {F G : Pair} : Neat P F → Neat P G →
    timeCharge c (F+G) = timeCharge c F + timeCharge c G
  axis_add {F G : Pair} : Neat P F → Neat P G →
    axisCharge c (F+G) = axisCharge c F + axisCharge c G
  time_smul {F : Pair} : Neat P F → ∀ a : K, timeCharge c (a • F) = a • timeCharge c F
  axis_smul {F : Pair} : Neat P F → ∀ a : K, axisCharge c (a • F) = a • axisCharge c F
  time_congr {d F G : Pair} : Same c d → Same F G → timeCharge c F = timeCharge d G
  axis_congr {d F G : Pair} : Same c d → Same F G → axisCharge c F = axisCharge d G

theorem charges [ArcTheory] (hc : Neat P c) : ChargeOps P c where
  time_add hF hG := by
    funext T
    simp only [timeCharge,Prod.fst_add,Prod.snd_add,Pi.add_apply,pair_add,flux_add]
    rw [(lever hF hc T).difZ_add (lever hG hc T)]
    exact (congrArg (· - _) (add_add_add_comm ..)).trans (add_sub_add_comm ..)
  axis_add hF hG := by
    funext T
    simp only [axisCharge,Prod.fst_add,Prod.snd_add,Pi.add_apply,pair_add,flux_add]
    rw [(rateHol hF T).difZ_add (rateHol hG T)]
    exact (congrArg (· - _) (add_add_add_comm ..)).trans (add_sub_add_comm ..)
  time_smul hF a := by
    funext T
    simp only [timeCharge,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,pair_smul,flux_smul,
      ← smul_eq_mul]
    rw [(lever hF hc T).difZ_const_smul,smul_sub,smul_add]
  axis_smul hF a := by
    funext T
    simp only [axisCharge,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,pair_smul,flux_smul,
      ← smul_eq_mul]
    rw [(rateHol hF T).difZ_const_smul,smul_sub,smul_add]
  time_congr h g := by
    funext T
    rw [timeCharge,timeCharge,flux_congr h.1 g.1,h.2,g.2]
  axis_congr h g := by
    funext T
    rw [axisCharge,axisCharge,flux_congr h.1 g.1,h.2,g.2]

namespace ChargeOps

variable (h : ChargeOps P c)
include h

theorem time_zero : timeCharge c 0 = 0 := by
  simpa only [zero_smul] using h.time_smul .zero 0

theorem time_neg (hf : Neat P F) : timeCharge c (-F) = -timeCharge c F := by
  simpa only [neg_one_smul] using h.time_smul hf (-1)

theorem time_sub (hf : Neat P F) (hg : Neat P G) :
    timeCharge c (F-G) = timeCharge c F - timeCharge c G := by
  rw [sub_eq_add_neg,h.time_add hf hg.neg,h.time_neg hg,← sub_eq_add_neg]

theorem axis_zero : axisCharge c 0 = 0 := by
  simpa only [zero_smul] using h.axis_smul .zero 0

theorem axis_neg (hf : Neat P F) : axisCharge c (-F) = -axisCharge c F := by
  simpa only [neg_one_smul] using h.axis_smul hf (-1)

theorem axis_sub (hf : Neat P F) (hg : Neat P G) :
    axisCharge c (F-G) = axisCharge c F - axisCharge c G := by
  rw [sub_eq_add_neg,h.axis_add hf hg.neg,h.axis_neg hg,← sub_eq_add_neg]

end ChargeOps

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin
