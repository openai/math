module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact

/-!
# Two homogeneous left symbols

Tracking the operator estimates of the analytic system together with
the principal and next left symbol. They form an algebra (and a
filtered piece can be shifted up by one). Separately we consider
the WKB action on amplitudes; at the second slot this has a spatial
derivative term.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter Micro Ultra
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {m n : ℝ}

/-! ## Partials of homogeneous symbols -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {b : Hy (ℝ → PS 3 → X)}

lemma dif (h : HomGood m b) :
    Ev (∀ t z, z.2 ≠ 0 → DifferentiableAt ℝ (b t) z) := by
  filter_upwards [h.smooth 1] with _ hd t z hz
  exact ((hd (t,z) hz).differentiableAt (by simp)).comp z
    ((differentiableAt_const t).prodMk differentiableAt_id)

lemma per_fderiv {a : PS 3 → X}
    (ha : ∀ ξ, ξ ≠ 0 → TPer (fun x => a (x,ξ))) {ξ} (ne : ξ ≠ 0) :
    TPer (fun x => fderiv ℝ a (x,ξ)) := by
  intro x k
  have e : (fun z => a (z + (grid k,0))) =ᶠ[𝓝 (x,ξ)] a := by
    filter_upwards [continuousAt_snd.eventually_ne ne] with ⟨x,ξ⟩ hn
    rw [Prod.mk_add_mk,add_zero]
    exact ha _ hn _ k
  simpa only [fderiv_comp_add_right,Prod.mk_add_mk,add_zero] using e.fderiv_eq (𝕜 := ℝ)

lemma hom_dir (h : HomGood m b) (v : PS 3) (p : ℝ)
    (hv : ∀ r : ℝ, 0 < r → (v.1,r • v.2) = r ^ p • v) :
    HomGood (m-p) (fun t z => fderiv ℝ (b t) z v) where
  per := h.per.mono fun e t _ hn x k => DFunLike.congr_fun (per_fderiv (e t) hn x k) v
  jet z hz := by
    have hj := h.jet z hz
    have h' := hj.fderiv.clm_apply_const (c := (0,v)) (.const _)
    simp only [one_mul] at h'
    refine h'.congr ?_
    filter_upwards [(hj 1).cd] with _ cd
    filter_upwards [cd.eventually (by simp)] with w hw
    exact DFunLike.congr_fun (((hw.differentiableAt (by simp)).hasFDerivAt.comp w.2 (f := fun p => (w.1,p))
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv) v
  hom := by
    filter_upwards [dif h,h.hom] with _ d g t x ξ hn r hr
    let L : PS 3 →L[ℝ] PS 3 := (ContinuousLinearMap.fst ℝ _ _).prod
      (r • ContinuousLinearMap.snd ℝ _ _)
    have ne : (L (x,ξ)).2 ≠ 0 := smul_ne_zero hr.ne' hn
    have d₁ := (d t _ ne).hasFDerivAt.comp (x,ξ) L.hasFDerivAt
    have d₂ := (d t (x,ξ) hn).hasFDerivAt.const_smul (r ^ m)
    have e : fderiv ℝ (b t) (x,r • ξ) (v.1,r • v.2) =
        r ^ m • fderiv ℝ (b t) (x,ξ) v :=
      DFunLike.congr_fun (d₁.unique (d₂.congr_of_eventuallyEq (by
        filter_upwards [continuousAt_snd.eventually_ne hn] with y hy
        exact g t y.1 y.2 hy r hr))) v
    rw [hv r hr,map_smul] at e
    rw [Real.rpow_sub hr, div_eq_inv_mul,mul_smul,← e,
      inv_smul_smul₀ (Real.rpow_pos_of_pos hr p).ne']

lemma hom_px (h : HomGood m b) (i) : HomGood m (fun t => px i (b t)) :=
  (hom_dir h (Pi.single i 1,0) 0 (by intros; simp)).cong_degree (sub_zero _)

lemma hom_pξ (h : HomGood m b) (i) : HomGood (m-1) (fun t => pξ i (b t)) :=
  hom_dir h (0,Pi.single i 1) 1 (by intros; rw [Real.rpow_one,Prod.smul_mk,smul_zero])

lemma hom_sum {ι : Type} {f : ι → Hy (ℝ → PS 3 → X)}
    (h : ∀ i, HomGood m (f i)) (s : Finset ι) :
    HomGood m (fun t z => ∑ i ∈ s, f i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma hom_inf (g : Hy (PS 3 → X)) (z : Hy (PS 3))
    (hz : 1 ≺[sharp] brk z.2) :
    Ev (homCut g =ᶠ[𝓝 z] g) := by
  have c : Continuous (eucl (n := 3)) :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sqrt
  filter_upwards [eucl_ge_of_high hz 3] with _ hn
  filter_upwards [(c.comp continuous_snd).continuousAt.eventually_const_lt
    (lt_of_lt_of_le (by norm_num : (2:ℝ) < 3) hn)] with z hz
  exact homCut_eq hz.le

end

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
local notation "ii" => Complex.I

abbrev Sym (I J : Type) := MSym 3 I J

def cross (b : Sym J K) (a : Sym I J) : Sym I K :=
  fun z => ii⁻¹ • ∑ i, pξ i b z * px i a z

def behind (b b' : Sym J K) (a a' : Sym I J) : Sym I K :=
  fun z => b z * a' z + b' z * a z + cross b a z

variable {a a' : Hy (ℝ → Sym I J)} {b b' : Hy (ℝ → Sym J K)}

lemma hom_cross (hb : HomGood m b) (ha : HomGood n a) :
    HomGood (m+n-1) (fun t => cross (b t) (a t)) := by
  have h := hom_sum (fun i => (hom_pξ hb i).mm (hom_px ha i)) Finset.univ
  exact (h.map (ii⁻¹ • ContinuousLinearMap.id ℝ _)).cong_degree (n := m+n-1) (by abel)

lemma hom_behind (hb : HomGood m b) (hb' : HomGood (m-1) b')
    (ha : HomGood n a) (ha' : HomGood (n-1) a') :
    HomGood (m+n-1) (fun t => behind (b t) (b' t) (a t) (a' t)) :=
  (((hb.mm ha').cong_degree (by abel)).add
    ((hb'.mm ha).cong_degree (by abel))).add (hom_cross hb ha)

lemma mix_cross (b : Sym J K) (a : Sym I J) :
    mixTerm (.comp 0 0 0) 1 b a = cross b a := by
  funext z
  rw [mixTerm_one,mixD,cross,Finset.smul_sum]
  simp [Mix.comp]

/-! ## Two terms -/

lemma smooth_gap {a b : Hy (Sym I J)} (ha : Symb sharp 1 0 m a) (hb : Symb sharp 1 0 m b)
    (he : ∀ z : Hy (PS 3), 1 ≺[sharp] brk z.2 → Ev (a z = b z)) (r : ℝ) :
    StdOp sharp r (qt 0 a - qt 0 b) := by
  have hs : Symb sharp 1 0 r (a - b) :=
    (ha.sub hb).change_high (SymOn.zero.congr_high
      fun z hz => (he z hz).mono fun h => (sub_eq_zero.mpr h).symm)
  simpa only [map_sub] using StdOp.qt_left hs

lemma left_comp [QTAPI] {a : Hy (Sym I J)} {b : Hy (Sym J K)}
    (hb : Symb sharp 1 0 m b) (ha : Symb sharp 1 0 n a) :
    Leading sharp (m+n-1)
      ((qt 0 b ∘ₗ qt 0 a) - qt 0 (fun z => b z * a z)) (cross b a) := by
  constructor
  · simpa only [Nat.cast_one, sub_zero, one_mul,mix_cross]
      using hb.mixTerm ha (.comp 0 0 0) 1
  · have h := hb.std_comp ha 0 0 0 2
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
      mixTerm_zero,mix_cross,map_add,← sub_sub] at h
    exact h.cong_order (by push_cast; ring)

abbrev Ops (I J : Type) := ℝ → FOp 3 I J

def qh (a : Sym I J) := qt 0 (homCut a)

structure Second (m : ℝ) (A : Hy (Ops I J)) (a a' : Hy (ℝ → Sym I J)) : Prop where
  smooth (k : ℕ) : OpSmooth m k A
  real : Ev (∀ t, RealOp (A t))
  top : HomGood m a
  next : HomGood (m-1) a'
  trail (t : Hy ℝ) : Leading sharp (m-1) (A t - qh (a t)) (homCut (a' t))

lemma homCut_add (a b : Sym I J) : homCut (a+b) = homCut a + homCut b :=
  funext fun _ => smul_add ..

lemma qh_add (a b : Sym I J) : qh (a+b) = qh a + qh b := by
  rw [qh,homCut_add,map_add]
  rfl

lemma homCut_empty : homCut (0 : Sym I J) = 0 :=
  funext fun _ => smul_zero _

lemma qh_empty : qh (0 : Sym I J) = 0 := by rw [qh,homCut_empty,map_zero]

namespace Second
variable {A : Hy (Ops I J)}

lemma lead (h : Second m A a a') (t : Hy ℝ) :
    Leading sharp m (A t) (homCut (a t)) :=
  ⟨h.top.cut_sym _,(h.trail t).std⟩

lemma slot (h : Second m A a a') : SlotGood m ⟨A,a⟩ :=
  ⟨h.smooth,h.real,h.top,h.lead⟩

lemma final_error (h : Second m A a a') (t : Hy ℝ) :
    StdOp sharp (m-2) (A t - qh (a t + a' t)) := by
  simp only [qh_add,← sub_sub]
  exact (h.trail t).sub_qt.cong_order (by ring)

lemma congr (h : Second m A a a') {c c' : Hy (ℝ → Sym I J)} {C : Hy (Ops I J)}
    (e : Ev (A = C)) (f : Ev (a = c)) (g : Ev (a' = c')) :
    Second m C c c' where
  smooth k := (h.smooth k).congr e
  real := (e.and h.real).mono fun ⟨e,r⟩ => e ▸ r
  top := h.top.congr (f.mono fun f => by rw [f]; intros; rfl)
  next := h.next.congr (g.mono fun g => by rw [g]; intros; rfl)
  trail t := (h.trail t).congr ((e.and f).mono fun ⟨e,f⟩ => by rw [e,f])
    (g.mono fun g => by rw [g])

lemma add (h : Second m A a a') {c c' : Hy (ℝ → Sym I J)} {C : Hy (Ops I J)}
    (k : Second m C c c') :
    Second m (fun t => A t + C t) (fun t z => a t z + c t z)
      (fun t z => a' t z + c' t z) where
  smooth j := (h.smooth j).add (k.smooth j)
  real := (h.real.and k.real).mono fun r t => (r.1 t).add (r.2 t)
  top := h.top.add k.top
  next := h.next.add k.next
  trail t := by
    change Leading _ _ (A t + C t - qh (a t + c t)) (homCut (a' t + c' t))
    simpa only [qh_add,homCut_add,add_sub_add_comm] using (h.trail t).add (k.trail t)

lemma raise (h : Second m A a a') :
    Second (m+1) A (fun _ _ => 0) a where
  smooth j := (h.smooth j).mono_order (by simp)
  real := h.real
  top := .zero
  next := h.top.cong_degree (by abel)
  trail t := by
    change Leading _ (m+1-1) (A t - qh 0) (homCut (a t))
    simpa only [qh_empty,sub_zero,add_sub_cancel_right] using h.lead t

lemma order (h : Second m A a a') (e : m = n) : Second n A a a' := e ▸ h

lemma comp [QTAPI] {B : Hy (Ops J K)} (g : Second m B b b') (h : Second n A a a') :
    Second (m+n) (fun t => B t ∘ₗ A t) (fun t z => b t z * a t z)
      (fun t => behind (b t) (b' t) (a t) (a' t)) where
  smooth j := (g.smooth j).comp (h.smooth j)
  real := (g.real.and h.real).mono fun r t => (r.1 t).comp (r.2 t)
  top := g.top.mm h.top
  next := hom_behind g.top g.next h.top h.next
  trail t := by
    have sg := g.top.cut_sym t
    have sh := h.top.cut_sym t
    have l := ((g.lead t).comp (h.trail t)).cong_order
      (show m+(n-1) = m+n-1 by abel)
    have r := ((g.trail t).comp (Leading.qt_left sh)).cong_order
      (show (m-1)+n = m+n-1 by abel)
    have s := (l.add r).add (left_comp sg sh)
    simp only [LinearMap.comp_sub,LinearMap.sub_comp,qh,sub_add_sub_cancel] at s
    refine (s.perturb ?_).congr_high
      ((hom_behind g.top g.next h.top h.next).cut_sym t) ?_
    · simp only [qh,sub_sub_sub_cancel_left]
      refine smooth_gap (sg.mat_mul sh) ((g.top.mm h.top).cut_sym t) (fun z hz => ?_) _
      filter_upwards [eucl_ge_of_high hz 2] with _ high
      rw [homCut_eq high,homCut_eq high,homCut_eq high]
    · intro z hz
      filter_upwards [eucl_ge_of_high hz 2,hom_inf (a t) z hz,hom_inf (b t) z hz]
        with _ high ea eb
      simp only [Pi.add_apply,homCut_eq high,behind,cross,pξ,px,ea.fderiv_eq,eb.fderiv_eq]

lemma pure (h : Principal m A a)
    (e : ∀ t : Hy ℝ, StdOp sharp (m-1-1) (A t - qh (a t))) :
    Second m A a (fun _ _ => 0) :=
  ⟨h.smooth,h.real,h.top,.zero,fun t =>
    (Leading.of_lower (e t)).congr_sym (.of_forall homCut_empty.symm)⟩

lemma quant [QTAPI] (h : HomGood m a)
    (hr : Ev (∀ t x ξ, ξ ≠ 0 → (a t (x,-ξ)).map (starRingEnd ℂ) = a t (x,ξ))) :
    Second m (fun t => qh (a t)) a (fun _ _ => 0) := by
  refine pure (.qt h hr 0) (fun _ => ?_)
  simp only [qh,sub_self]
  exact .zero

lemma mmul (M : Λ 3 → Matrix J I ℂ) (a : V 3 → Matrix J I ℂ)
    (h : HomGood m (fun (_ : ℝ) z => a z.2)) (hr : RealOp (mmulOp M))
    (he : ∀ k, k ≠ 0 → M k = a (freq k)) :
    Second m (fun _ => mmulOp M) (fun _ z => a z.2) (fun _ _ => 0) :=
  pure (.mmul h (.of_forall hr) (.const _) (.of_forall he))
    (fun _ => mmul_sub_qt_cut (.const _) (.of_forall he) _ _)

lemma constant (M : Matrix J I ℂ) (hr : RealMatrix M) :
    Second 0 (fun _ => mmulOp (fun _ => M)) (fun _ _ => M) (fun _ _ => 0) :=
  mmul (fun _ => M) (fun _ => M) (.const (.const _)) (.mmul (fun _ => Matrix.ext hr)) (fun _ _ => rfl)

lemma vmul {f : Hy (ℝ → V 3 → Matrix J I ℂ)} (h : Macro f)
    (hr : Ev (∀ t x, RealMatrix (f t x))) :
    Second 0 (fun t => vmulOp (f t)) (fun t z => f t z.1) (fun _ _ => 0) := by
  refine pure (.vmul h hr) (fun t => ?_)
  simp only [← qt_position 0]
  exact smooth_gap (h.sym t) (h.hom.cut_sym t)
    (fun z hz => (hom_inf (fun z => f t z.1) z hz).mono fun e => e.eq_of_nhds.symm) _

variable [QTAPI]

lemma left (h : Second m A a a') (M : Matrix K J ℂ) (hr : RealMatrix M) :
    Second m (fun t => mmulOp (fun _ => M) ∘ₗ A t)
      (fun t z => M * a t z) (fun t z => M * a' t z) := by
  refine (((constant M hr).comp h).order (zero_add m)).congr (.of_forall rfl) (.of_forall rfl)
    (.of_forall ?_)
  intro; funext t z
  simp [behind,cross,pξ]

lemma right (h : Second m A a a') (M : Matrix I K ℂ) (hr : RealMatrix M) :
    Second m (fun t => A t ∘ₗ mmulOp (fun _ => M))
      (fun t z => a t z * M) (fun t z => a' t z * M) := by
  refine ((h.comp (constant M hr)).order (add_zero m)).congr (.of_forall rfl) (.of_forall rfl)
    (.of_forall ?_)
  intro; funext t z
  simp [behind,cross,px]

end Second

/-! ## WKB action -/

section
variable {X Y Z W : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : X → Y} {g : X → Z} {x : X}

lemma chain_cl (L : Y →L[ℝ] W) (h : DifferentiableAt ℝ f x) (v : X) :
    fderiv ℝ (fun t => L (f t)) x v = L (fderiv ℝ f x v) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp x h.hasFDerivAt).fderiv _

lemma chain_cl₂ (B : Y →L[ℝ] Z →L[ℝ] W) (h : DifferentiableAt ℝ f x)
    (k : DifferentiableAt ℝ g x) (v : X) :
    fderiv ℝ (fun t => B (f t) (g t)) x v =
      B (f x) (fderiv ℝ g x v) + B (fderiv ℝ f x v) (g x) :=
  DFunLike.congr_fun ((B.hasFDerivAt.comp x h.hasFDerivAt).clm_apply k.hasFDerivAt).fderiv _

lemma chain_mm {a : X → Matrix I J ℂ} {b : X → Matrix J K ℂ}
    (h : DifferentiableAt ℝ a x) (k : DifferentiableAt ℝ b x) (v : X) :
    fderiv ℝ (fun t => a t * b t) x v =
      a x * fderiv ℝ b x v + fderiv ℝ a x v * b x := by
  simpa only [mmB_apply] using chain_cl₂ mmB h k v

lemma chain_mv {a : X → Matrix I J ℂ} {b : X → Arr J}
    (h : DifferentiableAt ℝ a x) (k : DifferentiableAt ℝ b x) (v : X) :
    fderiv ℝ (fun t => a t *ᵥ b t) x v =
      a x *ᵥ fderiv ℝ b x v + fderiv ℝ a x v *ᵥ b x := by
  simpa only [mvB_apply] using chain_cl₂ mvB h k v

end

/-- Next term of the action on a WKB amplitude with vanishing spatial Hessian of the phase.
We keep just the leading amplitude as input. -/
def act (a a' : Sym I J) (f : PS 3 → Arr I) (z : PS 3) :=
  a' z *ᵥ f z + ii⁻¹ • ∑ i, pξ i a z *ᵥ px i f z

section
variable {p : Sym J K} {q : Sym I J} {f : PS 3 → Arr I} {z : PS 3}

lemma act_comp (hp : DifferentiableAt ℝ p z) (hq : DifferentiableAt ℝ q z)
    (hf : DifferentiableAt ℝ f z) (p' q') :
    act (fun x => p x * q x) (behind p p' q q') f z =
    p z *ᵥ act q q' f z + act p p' (fun x => q x *ᵥ f x) z := by
  simp only [act,behind,cross,pξ,px,chain_mm hp hq,chain_mv hq hf,Matrix.add_mulVec,
    Matrix.mulVec_add,Matrix.smul_mulVec,Matrix.sum_mulVec,Matrix.mulVec_smul,Matrix.mulVec_sum,
    Finset.sum_add_distrib,smul_add,Matrix.mulVec_mulVec]
  abel

lemma act_add {b : Sym I J} (hq : DifferentiableAt ℝ q z) (hb : DifferentiableAt ℝ b z)
    (q' b' : Sym I J) (f) :
    act (fun x => q x + b x) (fun x => q' x + b' x) f z = act q q' f z + act b b' f z := by
  simp only [act,pξ,fderiv_fun_add hq hb, add_apply,
    Matrix.add_mulVec,Finset.sum_add_distrib,smul_add]
  abel

lemma act_left (M : Matrix K J ℂ) (hq : DifferentiableAt ℝ q z) (q' : Sym I J) (f) :
    act (fun x => M * q x) (fun x => M * q' x) f z = M *ᵥ act q q' f z := by
  simp only [act,pξ,chain_mm (differentiableAt_const M) hq,fderiv_fun_const,
    Pi.zero_apply,zero_apply,Matrix.zero_mul,add_zero,Matrix.mulVec_add,Matrix.mulVec_smul,
    Matrix.mulVec_sum,Matrix.mulVec_mulVec]

lemma act_const (M : Matrix J I ℂ) (b : Sym I J) (f z) :
    act (fun _ => M) b f z = b z *ᵥ f z := by simp [act,pξ]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
