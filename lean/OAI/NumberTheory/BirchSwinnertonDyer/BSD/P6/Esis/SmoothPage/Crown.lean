module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.SmoothPage.Spire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.SmoothPage.Blur
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.SmoothPage.Refrain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IntegralBox
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
## The flag criterion

### Primitive on a single page

A rigid closed signed form of degree t+1 is a closed 1-form in z
with values in signed vertical blades. Contraction in horizontal
directions gives this 1-form; use the Poincaré lemma on the convex
upper half-plane, checking closedness and reconstruction by Cartan.

-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate Matrix Module Function Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace BSD.P6.Esis
namespace SmoothPage

open Pennant Edge

variable {D t : ℕ} {X : Type} [TopologicalSpace X] {B : Scene X}
variable (b : Book D t B) {α β : B.Form} {M N : Label D} {x : Plane t}
variable {f g : (flat t).Form} {z : ℂ}


private def vdrop (t : ℕ) : Plane t →ₗ[ℝ] Plane t where
  toFun x := (0,x.2)
  map_add' _ _ := Prod.ext (zero_add _).symm rfl
  map_smul' r _ := Prod.ext (smul_zero r).symm rfl

private lemma vdrop_fix (u : Blade (Plane t))
    (h : ∀ a : ℂ, Blade.cut (a,0) u = 0) :
    Blade.pull (vdrop t) u = u := by
  refine Blade.eval_ext fun vs => ?_
  induction vs generalizing u with
  | nil => rw [Blade.eval_pull]; rfl
  | cons v vs ih =>
    have e : Blade.cut (vdrop t v) u = Blade.cut v u := by
      rw [show vdrop t v = v - (v.1,0) by ext <;> simp [vdrop]]
      rw [map_sub, LinearMap.sub_apply, h, sub_zero]
    rw [Blade.eval_cons, Blade.eval_cons, Blade.cut_pull, e]
    exact ih _ fun a => by rw [Blade.cut_swap,h,map_zero,neg_zero]

private lemma vdrop_d {g : (flat t).Form}
    (hn : Nice g) (hr : Stiff g) (hx : 0 < x.1.im) :
    Blade.pull (vdrop t) ((flat t).d g x) = 0 := by
  let L := (vdrop t).toContinuousLinearMap
  let s (y : Plane t) := (x.1,0) + L y
  have se (y) : s y = (x.1,y.2) := by simp [s,L,vdrop]
  have sx : s x = x := se x
  have sm : (flat t).Smooth (flat t) s := Stage.smooth_room_iff.mpr
    (contDiff_const.add L.contDiff)
  have sd (y) : (flat t).D (flat t) s y = vdrop t := by
    rw [Stage.D_room,(L.hasFDerivAt.const_add _).fderiv]
    rfl
  have pull : (flat t).pull (flat t) s g = fun _ => Blade.pull (vdrop t) (g x) := by
    funext y
    rw [Stage.pull_apply,sd,se,hr _ hx _ x.2]
    rfl
  have d := (hn (s x) (by rwa [sx])).d_pull (sm x)
  rw [pull, Stage.d_const, Stage.pull_apply, sd, sx] at d
  exact d.symm

private lemma cartan_clear (hn : Nice g) (hx : 0 < x.1.im)
    (v : Plane t) (h : ∀ y, 0 < y.1.im → Blade.cut v (g y) = 0) :
    Blade.cut v ((flat t).d g x) =
      fderiv ℝ (g : Plane t → Blade (Plane t)) x v := by
  have e : (flat t).Agree x (fun y => Blade.cut v (g y)) 0 :=
    (near_high hx).mono fun _ hy => h _ hy
  rw [← (hn x hx).cartan,(flat t).d_congr e,map_zero,Pi.zero_apply,add_zero]

private lemma cut_flag {u : Blade (Plane t)}
    (hd : Blade.Deg (t+1) u) (hs : Sings u) (a : ℂ) :
    Blade.cut (a,0) u ∈ flags t := by
  constructor
  · rw [Blade.deg_iff, show (t:ℤ) = (t+1)-1 by omega, ← Blade.cut_part, hd.eq]
  · intro p
    have w : p.page.toLinearMap (a,0) = (a,0) := by simp [Signed.page_apply]
    simpa only [w,hs p,map_zsmul] using (Blade.cut_pull (a,0) p.page.toLinearMap u).symm

private lemma cut_symm {k : Plane t → Blade (Plane t)}
    (hn : Nice k) (hc : Closed k)
    (flag : ∀ x, 0 < x.1.im → ∀ a, Blade.cut (a,0) (k x) ∈ flags t)
    (hx : 0 < x.1.im) (a c : ℂ) :
    Blade.cut (c,0) (fderiv ℝ k x (a,0)) = Blade.cut (a,0) (fderiv ℝ k x (c,0)) := by
  let L : Blade (Plane t) →L[ℝ] Blade (Plane t) :=
    ((Blade.cut (a,0)).restrictScalars ℝ).toContinuousLinearMap
  have nl : Nice (L ∘ k) := fun y hy => (hn y hy).cut_const (a,0)
  rw [← (hn x hx).cartan, hc x hx, map_zero, zero_add]
  have cl (y) (hy : 0 < y.1.im) : Blade.cut (c,0) ((L ∘ k) y) = 0 :=
    (flag y hy a).2.cut_zero (flag y hy a).1 c
  change Blade.cut (c,0) ((flat t).d (L ∘ k) x) = _
  rw [cartan_clear nl hx _ cl, (L.hasFDerivAt.comp x
    (hn x hx).differentiableAt.hasFDerivAt).fderiv]
  rfl

private def wheel (t : ℕ) : Blade (Plane t) →L[ℝ] ℂ →L[ℝ] Blade (Plane t) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => LinearMap.toContinuousLinearMap
        { toFun := fun a => Blade.cut (a,0) u
          map_add' a c := by
            rw [show (a+c,0) = (a,0)+(c,(0 : Fiber t)) by simp, map_add]; rfl
          map_smul' r a := by
            rw [show (r • a,0) = r • (a,(0 : Fiber t)) by simp, map_smul]; rfl }
      map_add' := fun u v => ContinuousLinearMap.ext fun a => map_add (Blade.cut (a,0)) u v
      map_smul' := fun r u => ContinuousLinearMap.ext fun a =>
        map_smul ((Blade.cut (a,0)).restrictScalars ℝ) r u }

private lemma primitive_base {k : Plane t → Blade (Plane t)}
    (hn : Nice k) (hc : Closed k)
    (flag : ∀ x, 0 < x.1.im → ∀ a, Blade.cut (a,0) (k x) ∈ flags t) :
    ∃ G : ℂ → Blade (Plane t), (∀ z, G z ∈ flags t) ∧
      ∀ z, 0 < z.im → HasFDerivAt G (wheel t (k (z,0))) z ∧ ContDiffAt ℝ ∞ G z := by
  let U := {z : ℂ | 0 < z.im}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have cv : Convex ℝ U := convex_halfSpace_gt Complex.imLm.isLinear 0
  let L : ℂ →L[ℝ] Plane t := ContinuousLinearMap.inl ..
  let W := (wheel t) ∘ k ∘ L
  have sm : ContDiffOn ℝ ∞ W U := fun z hz =>
    ((wheel t).contDiff.contDiffAt.comp z
      ((hn (L z) hz).contDiffAt.comp z L.contDiff.contDiffAt)).contDiffWithinAt
  obtain ⟨F,hF⟩ := cv.exists_forall_hasFDerivAt_of_fderiv_symmetric op
    (sm.differentiableOn (by simp)) (by
      intro z hz a c
      rw [((wheel t).hasFDerivAt.comp z
        ((hn (L z) hz).differentiableAt.hasFDerivAt.comp z L.hasFDerivAt)).fderiv]
      exact cut_symm hn hc flag (x := L z) hz a c)
  have cf : ContDiffOn ℝ ∞ F U := (contDiffOn_infty_iff_fderiv_of_isOpen op).mpr
    ⟨fun z hz => (hF z hz).differentiableAt.differentiableWithinAt,
      sm.congr fun z hz => (hF z hz).fderiv⟩
  obtain ⟨C,hC⟩ := (flags t).exists_isCompl
  let P := (((flags t).projection C hC).restrictScalars ℝ).toContinuousLinearMap
  refine ⟨P ∘ F, fun z => Submodule.projection_apply_mem hC _, fun z hz =>
    ⟨?_, P.contDiff.contDiffAt.comp z (cf.contDiffAt (op.mem_nhds hz))⟩⟩
  have e : P.comp (W z) = W z := ContinuousLinearMap.ext fun a =>
    Submodule.projection_apply_left hC ⟨_, flag (L z) hz a⟩
  change HasFDerivAt _ (W z) z
  exact e ▸ P.hasFDerivAt.comp z (hF z hz)

lemma page_primitive
    (hn : Nice f) (hc : Closed f) (hr : Stiff f)
    (hd : ∀ x, 0 < x.1.im → Blade.Deg (t+1) (f x))
    (hs : ∀ x, 0 < x.1.im → Sings (f x)) :
    ∃ g, Nice g ∧ Stiff g ∧ (∀ x, g x ∈ flags t) ∧
      ∀ x, 0 < x.1.im → (flat t).d g x = f x := by
  obtain ⟨G,hG,dG⟩ := primitive_base hn hc fun x hx =>
    cut_flag (hd x hx) (hs x hx)
  let L : Plane t →L[ℝ] ℂ := ContinuousLinearMap.fst ..
  let g := G ∘ L
  have r : Stiff g := fun _ _ _ _ => rfl
  have n : Nice g := fun _ hx => Stage.good_room_iff.mpr (Stage.smoothAt_room_iff.mpr
    ((near_high hx).mono fun y hy => (dG (L y) hy).2.comp y L.contDiff.contDiffAt))
  refine ⟨g,n,r,fun x => hG (L x),fun x hx => sub_eq_zero.mp ?_⟩
  rw [← vdrop_fix ((flat t).d g x - f x), map_sub, vdrop_d n r hx,
    (hs x hx).pull_vertical _ (hd x hx) (fun _ => rfl), sub_self]
  intro a
  rw [map_sub,cartan_clear n hx _ (fun y _ => (hG (L y)).2.cut_zero (hG (L y)).1 a),
    ((dG (L x) hx).1.comp x L.hasFDerivAt).fderiv]
  change Blade.cut (a,0) (f (x.1,0)) - _ = _
  rw [hr _ hx 0 x.2, sub_self]


/-! ### Computing the flag period -/

open Book

private lemma box_jump (i : Fin (t+1)) (y) :
    boxFace i 1 y = boxFace i 0 y + Pi.single i 1 := by
  ext j
  induction j using i.succAboveCases <;> simp [boxFace]

lemma flag_d (M) (ha : ∀ q, B.Good α q) :
    boxIntegral ((Room _).pull B.toStage (b.flag M) (B.d α)) = 0 := by
  rw [boxIntegral_pull_d _ (fun _ _ => b.smooth_flag M _) (fun _ _ => ha _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e : b.flag M ∘ boxFace i 1 = b.flag M ∘ boxFace i 0 := by
    funext y
    rw [Function.comp_apply,Function.comp_apply,box_jump]
    exact b.periodic_flag M i _
  rw [e,sub_self,mul_zero]

open MeasureTheory in
private lemma front (D) (hr : Stiff g) (c) :
    boxIntegral ((Room _).pull (Room _) (boxFace (0 : Fin (t+1)) c)
      ((Room _).pull (flat t) (flagChart D) g)) =
        dye (0,1) (g (flagChart D (boxFace 0 c 0))) := by
  rw [boxIntegral_pull_face]
  have st : flagDir D t ∘ (Pi.basisFun ℝ _ ∘ (0 : Fin (t+1)).succAbove) =
      fun i => stamp i (0,1) := by
    funext i
    simp [flagDir_succ, stamp_apply]
  let p (y : Fin t → ℝ) := flagChart D (boxFace 0 c y)
  have e (y) : g (p y) = g (p 0) := by
    have eq : p y = ((p 0).1,(p y).2) :=
      Prod.ext (by simp [p,flagChart,boxFace]) rfl
    rw [eq]
    exact hr _ (flagChart_high D _) _ _
  calc
    _ = ∫ _y : Fin t → ℝ in Icc 0 1, dye (0,1) (g (p 0)) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      erw [Stage.pull_apply, flagChart_D, Blade.eval_pull, List.map_ofFn, st, e y]
      rfl
    _ = _ := by simp [Measure.real, Real.volume_Icc_pi, p]

lemma flag_period
    (hn : Nice g) (hr : Stiff g)
    (dg : ∀ x, 0 < x.1.im → (flat t).d g x = b.pull M α x) :
    boxIntegral ((Room _).pull B.toStage (b.flag M) α) =
      dye (0,1) (g (move (up D) (flagChart D (boxFace 0 0 0)))) -
      dye (0,1) (g (flagChart D (boxFace 0 0 0))) := by
  have e : (Room _).pull B.toStage (b.flag M) α =
      (Room _).d ((Room _).pull (flat t) (flagChart D) g) := by
    funext y
    have hy := flagChart_high D y
    rw [(hn _ hy).d_pull (flagChart_smooth D t y), Stage.pull_eq _ _ (dg _ hy)]
    exact ((flagChart_smooth D t y).pull_pull (b.smoothAt M hy) α).symm
  rw [e, boxIntegral_d (fun y _ =>
    (hn _ (flagChart_high D y)).pull (flagChart_smooth D t y)), Fin.sum_univ_succ,
    front D hr, front D hr, box_jump, flagChart_step,
    Fin.val_zero, pow_zero, one_mul]
  rw [Finset.sum_eq_zero, add_zero]
  intro i _
  apply mul_eq_zero_of_right
  rw [boxIntegral_pull_face, boxIntegral_pull_face, sub_eq_zero]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Stage.pull_apply, Stage.pull_apply, flagChart_D, flagChart_D,
    box_jump, flagChart_lateral, hr.periodic _ _ (flagChart_high D _)]
  rfl

/-! ### Shear defect of the primitive -/

private lemma wind_up_eq (z z' k) :
    wind (t := t) (up k) z = wind (up k) z' := by
  simp [wind, show mz (up k) = (· + (k:ℂ)) by exact funext (mz_up k)]

lemma shear_primitive [NeZero D]
    (hn : Nice g) (hr : Stiff g)
    (hg : ∀ x, g x ∈ flags t)
    (dg : ∀ x, 0 < x.1.im → (flat t).d g x = b.pull M α x)
    (hp : boxIntegral ((Room _).pull B.toStage (b.flag M) α) = 0) :
    ∃ f, Nice f ∧ Periodic f ∧ Keeps f (up D) ∧
      ∀ x, 0 < x.1.im → (flat t).d f x = b.pull M α x := by
  let δ := (flat t).pull (flat t) (move (up D)) g - g
  let y := flagChart D (t := t) (boxFace 0 0 0)
  have hy : 0 < y.1.im := flagChart_high D _
  have n : Nice δ := fun x hx =>
    ((hn _ (move_pos _ hx)).pull (move_smoothAt _ hx)).sub (hn x hx)
  have c : Closed δ := by
    intro x hx
    have h := move_pos (up D) hx
    have e := b.pull_switch (up D) M α x hx
    rw [tag_up] at e
    rw [map_sub, Pi.sub_apply, (hn _ h).d_pull (move_smoothAt _ hx),
      Stage.pull_eq _ _ (dg _ h), dg x hx, e, sub_self]
  have r : Stiff δ := by
    intro z hz u v
    unfold δ
    rw [Pi.sub_apply, Pi.sub_apply, wind_pull _ (x := (z,u)) hz,
      wind_pull _ (x := (z,v)) hz, hr z hz u v]
    exact congrArg (fun a => Blade.pull (wind (up D) z) a - _) (hr _
      (mz_pos (det_pos _) hz) _ _)
  have s (x) (hx : 0 < x.1.im) : δ x ∈ flags t := by
    rw [show δ x = _ - g x from rfl, wind_pull _ hx]
    exact (flags t).sub_mem ⟨Blade.deg_pull _ (hg _).1,
      (hg _).2.pull _ (fun _ _ => (page_wind ..).symm)⟩ (hg x)
  have k (x) (hx : 0 < x.1.im) : δ y = δ x :=
    stiff_low n c r (fun _ h => (s _ h).1) (fun _ h => (s _ h).2) hy hx
  have p : dye (0,1) (δ y) = 0 := by
    unfold δ
    rw [Pi.sub_apply,map_sub, wind_pull _ hy,
      dye_pull _ (wind_up_stamp _ _ 0 1), mul_zero, add_zero]
    exact (flag_period b hn hr dg).symm.trans hp
  obtain ⟨v,_,_,e⟩ := (s y hy).2.coinvariant (wind (up D) y.1)
    (fun _ _ => (page_wind ..).symm) (s y hy).1
    (neg_ne_zero.mpr (by exact_mod_cast NeZero.ne D)) (wind_up_stamp y.1 D) p
  refine ⟨g - (fun _ => v),fun x hx => (hn x hx).sub (Stage.good_const _),
    fun _ _ h => congrArg (· - v) (hr.periodic _ _ h), ?_, ?_⟩
  · intro x hx
    rw [map_sub,Pi.sub_apply,Pi.sub_apply,sub_eq_sub_iff_sub_eq_sub]
    rw [wind_pull _ hx (fun _ => v), wind_up_eq _ y.1]
    exact (e.trans (k x hx)).symm
  · intro x hx
    rw [map_sub,Stage.d_const,sub_zero,dg x hx]

/-! ### Main criterion -/

lemma cusp [NeZero D] (hD : 4 ≤ D) (α : B.Form)
    (ha : ∀ x, B.Good α x) (da : B.d α = 0)
    (deg : B.Deg (t+1) α) (hs : b.Accent α)
    (hp : ∀ M, boxIntegral ((Room _).pull B.toStage (b.flag M) α) = 0) :
    ∃ g : B.Form, (∀ x, B.Good g x) ∧ B.Deg t g ∧ IsCompact (B.supp (α - B.d g)) := by
  obtain ⟨β,hb,_,dβ,sβ,r⟩ := freeze_accent b hD (localFreeze t) ha da deg hs
  have n (x) := (ha x).add (hb x).d
  have c : B.d (α + B.d β) = 0 := by rw [map_add,da,B.d_d hb,add_zero]
  have h : B.Deg (t+1) (α + B.d β) := deg.add (by simpa using dβ.d)
  have s := hs.add (sβ.d hb)
  obtain ⟨g,hg,k⟩ := compact_of_spires b (α := α + B.d β) hD (by
    intro M
    obtain ⟨f,nf,rf,hf,df⟩ := page_primitive (nice_pull b n M) (closed_pull b n c M)
      (r M) (b.deg_iff.mp h M) (fun _ => r.sings b s M)
    apply shear_primitive b nf rf hf df
    rw [map_add,boxIntegral_add (fun x _ => (ha _).pull (b.smooth_flag M x))
      (fun x _ => (hb _).d.pull (b.smooth_flag M x)), hp, flag_d b M hb, add_zero])
  refine ⟨B.part t (g-β),fun x => ((hg x).sub (hb x)).part _,B.deg_part ..,
    k.of_isClosed_subset (B.isClosed_supp _) ?_⟩
  have u := B.supp_part (t+1) (α - B.d (g-β))
  rw [map_sub, deg.eq, Stage.part_d, add_sub_cancel_right] at u
  apply u.trans
  rw [map_sub, sub_sub_eq_add_sub]

end SmoothPage
end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer
