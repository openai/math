module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Product
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X.Relay.Relay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X.Neighbors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arch

/-!
# Traces of points given by products

Pass the marked hub lattice through the auxiliary curve C.
Uniformize C by a change from the short Weierstrass equation.
Connect with exp by elementary analyticity.

Finish the product rule: the neighbor loop gives the kernels
we need for distribution; each reached point gives a triple
and thus a point on the target curve; Hecke gives vanishing trace.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X.Orbits

open Common Cubic _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular GF.Ell
open Kol Filter UpperHalfPlane
open scoped Topology

/-! ## The auxiliary curve -/

private def d := 2 * t 0 Lift.cm + 1

private lemma d_sq : d^2 = -7 := by
  unfold d
  linear_combination 4*t_cm_sq

private lemma d_ne : d ≠ 0 := fun h => by
  have := d_sq
  rw [h] at this
  norm_num at this

private lemma shape : 2*lam hub - 1 = 3*d := by
  rw [← s_sq]
  unfold hub
  rw [s_eq_cm, ← t_sq 0]
  unfold d
  linear_combination (2*(t 0 Lift.cm ^ 2 - t 0 Lift.cm - 1))*t_cm_sq

private abbrev base := (auxCurve ℚ).map (algebraMap ℚ ℂ)

private def vc (k : ℂˣ) : WeierstrassCurve.VariableChange ℂ :=
  ⟨k,-7,0,0⟩


private structure Shape (k : ℂˣ) : Prop where
  old : (k:ℂ)^2 * x hub O = 7 + d
  fresh : (k:ℂ)^2 * x hub (N hub) = 7 - d
  other : (k:ℂ)^2 * x hub (T hub) = -14

private lemma shape_k : ∃ k, Shape k := by
  obtain ⟨l,hl⟩ : ∃ l : ℂ, l^2 = 2*d / diff hub (N hub) O := by
    exact IsAlgClosed.exists_pow_nat_eq _ (by decide)
  have h := (eq_div_iff (den_ne hub)).mp hl
  have n := left_ne_zero_of_mul (h.symm ▸ mul_ne_zero (by norm_num) d_ne)
  have e : l^2 * diff hub (N hub) (T hub) = d - 21 := by
    have t : diff hub (N hub) (T hub) = diff hub (N hub) O * lam hub :=
      (mul_div_cancel₀ _ (den_ne hub)).symm
    rw [t,← mul_assoc,h]
    linear_combination d*shape + 3*d_sq
  unfold diff at e h
  have hn : l^2 * x hub (N hub) = 7 - d := by
    linear_combination (l^2 * sum_zero hub - e - h) / 3
  refine ⟨Units.mk0 l (by simpa using n),⟨?_,hn,?_⟩⟩
  · simp only [Units.val_mk0]; linear_combination h + hn
  · simp only [Units.val_mk0]; linear_combination e + hn

variable {k : ℂˣ}

open WeierstrassCurve in
private lemma Shape.vc_eq (h : Shape k) : vc k • base = short hub := by
  have a : (k:ℂ)^4 * A hub = -140 := by
    have : (k:ℂ)^4 * A hub = -(
      ((k:ℂ)^2 * x hub (N hub))^2 +
      ((k:ℂ)^2 * x hub (N hub)) * ((k:ℂ)^2 * x hub O) +
      ((k:ℂ)^2 * x hub O)^2) := by
      rw [coef_A hub (half_O hub) (ne_NO hub).symm]
      ring
    rw [this,h.fresh,h.old]
    linear_combination -d_sq
  have b : (k:ℂ)^6 * B hub = 784 := by
    have : (k:ℂ)^6 * B hub =
        -(((k:ℂ)^2 * x hub (T hub))^3 + ((k:ℂ)^4 * A hub) * ((k:ℂ)^2 * x hub (T hub))) := by
      linear_combination (k:ℂ)^6 * (half_T hub).cubic
    rw [this,a,h.other]; norm_num
  ext <;> norm_num [vc,base,auxCurve,short,variableChange_a₁,variableChange_a₂,
    variableChange_a₃,variableChange_a₄,variableChange_a₆]
  · rw [← mul_neg,← a,inv_mul_cancel_left₀ (pow_ne_zero _ k.ne_zero)]
  · rw [← b,inv_mul_cancel_left₀ (pow_ne_zero _ k.ne_zero)]

private structure Dial (k : ℂˣ) (F : ℂ →+ C.pts ℂ) : Prop extends Shape k where
  onto : Function.Surjective F
  kernel (w : ℂ) : F w = 0 ↔ cl hub w = 0
  coord (w : ℂ) (hw : cl hub w ≠ 0) :
    Star.x (F w) = (k:ℂ)^2 * x hub w - 7 ∧ Star.y (F w) = (k:ℂ)^3 * y hub w

private lemma dial : ∃ k F, Dial k F := by
  obtain ⟨k,h⟩ := shape_k
  let e := ofPt (short hub) (.id ℂ)
  let f := GS.isoPt (Change.iso (vc k) h.vc_eq) (.id ℂ)
  let g : (short hub).toAffine.Point ≃+ C.pts ℂ := e.trans f
  refine ⟨k,g.toAddMonoidHom.comp (point hub),h,
    g.surjective.comp (point_surjective hub),fun w =>
      g.map_eq_zero_iff.trans (point_zero.trans cl_zero.symm), ?_⟩
  intro w hw
  change Star.x ((Change.hom (vc k) h.vc_eq).app _ (e (point hub w))) = _ ∧
    Star.y ((Change.hom (vc k) h.vc_eq).app _ (e (point hub w))) = _
  unfold e
  rw [point_eq (cl_zero.not.mp hw)]
  erw [ofPt_some (short hub) (.id ℂ)]
  rw [Change.hom_aff,Star.x_aff,Star.y_aff]
  simp [Change.xNew,Change.yNew,vc,sub_eq_add_neg]

namespace Dial

variable {F : ℂ →+ C.pts ℂ} (h : Dial k F)

private lemma R2 : cl hub (R hub) ≠ 0 :=
  (quarter_away _ (dbl_R hub) (half_O hub)).regular

private lemma order_two {w} (hw : Half hub w) : addOrderOf (cl hub w) = 2 :=
  addOrderOf_eq_prime (by rw [two_nsmul]; exact hw.double) hw.ne

include h

private lemma fiber {w w'} : F w = F w' ↔ cl hub w = cl hub w' := by
  rw [← sub_eq_zero, ← map_sub, h.kernel,map_sub,sub_eq_zero]

private lemma order (w) : addOrderOf (F w) = addOrderOf (cl hub w) :=
  addOrderOf_eq_addOrderOf_iff.mpr fun _ => by rw [← map_nsmul, h.kernel,map_nsmul]

private lemma dist {w} (hw : cl hub w ≠ 0) :
    Star.x (F w) - Star.x (F (N hub)) = (k:ℂ)^2 * diff hub (N hub) w := by
  rw [(h.coord _ hw).1,(h.coord _ (half_N _).ne).1,diff]
  ring

private lemma x_fresh : Star.x (F (N hub)) = -d := by
  rw [(h.coord _ (half_N _).ne).1,h.fresh]
  ring

private lemma x_old : Star.x (F O) = d := by
  rw [(h.coord _ (half_O _).ne).1,h.old]
  ring

private lemma via_u {w} (hw : cl hub w ≠ 0) :
    Star.x (F w) = d * (2*u hub w - 1) := by
  have e := h.dist hw
  rw [h.x_fresh] at e
  have m := h.dist (half_O hub).ne
  rw [h.x_old,h.x_fresh] at m
  rw [u,mul_sub,mul_one,← mul_assoc,← mul_div_assoc]
  rw [eq_sub_iff_add_eq,eq_div_iff (den_ne _)]
  linear_combination diff hub (N hub) O * e - diff hub (N hub) w * m

private def marks (hd : Dial k F) : Marks ℂ where
  u := t 0 Lift.cm
  eta := barRoot
  root := t_cm_sq
  poly := bar_sq
  old := F O
  fresh := F (N hub)
  half := F (R hub)
  ord_old := (hd.order _).trans (order_two (half_O hub))
  ord_fresh := (hd.order _).trans (order_two (half_N hub))
  ord_half := (hd.order _).trans (addOrderOf_eq_prime_pow (p := 2) (n := 1)
    (by rw [pow_one,two_nsmul,dbl_R]; exact (half_N hub).ne)
    (by
      rw [pow_succ,pow_one,mul_smul,two_nsmul (cl hub (R hub)),dbl_R,two_nsmul]
      exact (half_N hub).double))
  x_old := hd.x_old
  x_fresh := hd.x_fresh
  x_half := by
    rw [hd.via_u R2,t_sq,← s_eq_cm]
    change _ = d * (-(2 * -u hub (R hub)) - 1)
    ring

private lemma ratio {w}
    (hr : cl hub (R hub+w) ≠ 0) (ho : cl hub (O+w) ≠ 0) :
    h.marks.ratio (F w) =
      diff hub (N hub) (R hub+w) / diff hub (N hub) (O+w) := by
  unfold Marks.ratio
  simp only [marks]
  rw [← map_add,← map_add,h.dist hr,h.dist ho,mul_div_mul_left _ _ (pow_ne_zero _ k.ne_zero)]


/-! ## Analytic comparison with the exponential -/

private lemma local_F {w} (hw : cl hub w ≠ 0) :
    AnalyticAt ℂ (fun z => Star.x (F w + F z)) 0 ∧
      AnalyticAt ℂ (fun z => Star.y (F w + F z)) 0 := by
  have hw' := cl_zero.not.mp hw
  let g (z : ℂ) := w+z
  have ag : AnalyticAt ℂ g 0 := analyticAt_const.add analyticAt_id
  have e : g 0 = w := add_zero _
  have ax := (analytic_x hw').comp_of_eq ag e
  have ay := (analytic_y hw').comp_of_eq ag e
  have ne : ∀ᶠ z in 𝓝 (0:ℂ), cl hub (w+z) ≠ 0 := by
    have t : Tendsto (fun z => (hub,g z)) (𝓝 0) (𝓝 (hub,w)) := by
      rw [← e]
      exact tendsto_const_nhds.prodMk_nhds ag.continuousAt
    filter_upwards [t.eventually (near_lattice hub w)] with z hz bad
    obtain ⟨m,n,bad⟩ := mem_lattice.mp (cl_zero.mp bad)
    exact hw' (mem_lattice.mpr ⟨m,n,hz _ _ bad⟩)
  constructor
  · refine ((analyticAt_const (v := (k:ℂ)^2) |>.mul ax).sub
      (analyticAt_const (v := (7:ℂ)))).congr ?_
    filter_upwards [ne] with z nz
    rw [← map_add,(h.coord _ nz).1]
    rfl
  · refine (analyticAt_const (v := (k:ℂ)^3) |>.mul ay).congr ?_
    filter_upwards [ne] with z nz
    rw [← map_add,(h.coord _ nz).2]
    rfl

omit h

private abbrev vel : C.LieOver ℂ := (Star.dtOver (auxCurve ℚ) ℂ).symm 1

private def sail : ℂ →+ C.pts ℂ where
  toFun z := C.expOver ℂ (z • vel)
  map_zero' := by simp
  map_add' := by intros; simp [add_smul]

open scoped Analytic

private lemma sail_cont : Continuous sail :=
  continuous_iff_continuousAt.mpr fun _ =>
    ((C.analyticPtAt_expOver _).comp (analyticAt_id.smul analyticAt_const)).continuousAt


private lemma local_sail (P : C.pts ℂ) (hP : P+P ≠ 0) :
    Star.y P ≠ 0 ∧
    AnalyticAt ℂ (fun z => Star.x (P+sail z)) 0 ∧
    AnalyticAt ℂ (fun z => Star.y (P+sail z)) 0 ∧
    deriv (fun z => Star.x (P+sail z)) 0 ≠ 0 := by
  have ne : P ≠ 0 := fun e => hP (by rw [e,zero_add])
  have d := (Star.dup_zero_iff ne).not.mp hP
  have ny : Star.y P ≠ 0 := by simpa [auxCurve] using d
  have a := Star.regular_xy (auxCurve ℚ) vel P ne
  refine ⟨ny,a.1,a.2,?_⟩
  have der := (Star.hasDerivAt_x (auxCurve ℚ) vel P ne).deriv
  refine ne_of_eq_of_ne der ?_
  unfold vel
  rw [LinearEquiv.apply_symm_apply,mul_one]
  simpa [auxCurve] using d


private lemma same {P Q : C.pts ℂ}
    (nx : Star.y P ≠ 0) (ny : Star.y Q ≠ 0) (nn : Star.y P + Star.y Q ≠ 0)
    (e : Star.x P = Star.x Q) : P = Q := by
  have np : P ≠ 0 := fun h => nx (by rw [h,Star.y_zero])
  have nq : Q ≠ 0 := fun h => ny (by rw [h,Star.y_zero])
  rcases (Star.x_eq_iff np nq).mp e with e|rfl
  · exact e
  exfalso
  apply nn
  rw [(Star.neg_xy nq).2]
  simp [WeierstrassCurve.Affine.negY,auxCurve]

include h

private lemma lift :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), F z = sail (g z) := by
  let P := F (R hub)
  have np : P+P ≠ 0 := by
    unfold P
    rw [← map_add, Ne,h.kernel,map_add,dbl_R]
    exact (half_N hub).ne
  obtain ⟨ny,bx,by',dx⟩ := local_sail P np
  obtain ⟨ax,ay⟩ := h.local_F R2
  obtain ⟨g,ag,g0,e⟩ := pull ax bx dx (by simp [P])
  refine ⟨g,ag,g0,?_⟩
  have t : Tendsto (fun z => Star.y (P + F z)) (𝓝 0) (𝓝 (Star.y P)) := by
    simpa [P] using ay.continuousAt.tendsto
  have t' : Tendsto (fun z => Star.y (P + sail (g z))) (𝓝 0) (𝓝 (Star.y P)) := by
    simpa [g0] using! (by'.comp_of_eq ag g0).continuousAt.tendsto
  filter_upwards [e,t.eventually_ne ny,t'.eventually_ne ny,
    (t.add t').eventually_ne (by rw [← two_mul]; exact mul_ne_zero (by norm_num) ny)]
    with z ez nz nz' n
  exact add_left_cancel (same nz nz' n ez.symm)

private lemma via_sail : ∃ b, ∀ z, F z = sail (b*z) := by
  obtain ⟨g,ag,g0,e⟩ := h.lift
  refine ⟨deriv g 0, fun z => ?_⟩
  let f (t : ℂ) := g (t*z)
  have d : HasDerivAt f (deriv g 0 * z) 0 := by
    simpa using! ag.differentiableAt.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id' (0:ℂ)).mul_const z)
      (by simp)
  have tz : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_nhds_zero_nat,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact inv_ne_zero (by exact_mod_cast hn.ne')
  have l := sail_cont.continuousAt.tendsto.comp ((hasDerivAt_iff_tendsto_slope.mp d).comp tz)
  refine tendsto_nhds_unique tendsto_const_nhds (l.congr' ?_)
  have t : Tendsto (fun n : ℕ => (n:ℂ)⁻¹*z) atTop (𝓝 0) := by
    simpa using (tz.mono_right nhdsWithin_le_nhds).mul_const z
  filter_upwards [t.eventually e,eventually_gt_atTop (0:ℕ)] with n en hn
  rw [Function.comp_apply, Function.comp_apply,slope_def_field,
    show f 0 = 0 by simp [f,g0], sub_zero, sub_zero,
    div_inv_eq_mul,mul_comm, ← nsmul_eq_mul,map_nsmul]
  unfold f
  rw [← en,← map_nsmul,nsmul_eq_mul,mul_inv_cancel_left₀ (by exact_mod_cast hn.ne')]

private lemma exponential :
    ∃ v : C.LieOver ℂ, (∀ z, F z = C.expOver ℂ (z • v)) ∧
      ∀ u, ∃ z : ℂ, z • v = u := by
  obtain ⟨b,e⟩ := h.via_sail
  have ne : b ≠ 0 := by
    rintro rfl
    exact R2 ((h.kernel _).mp (by rw [e,zero_mul,map_zero]))
  refine ⟨b • vel, fun z => ?_, fun u => ?_⟩
  · rw [e,smul_smul,mul_comm]
    rfl
  · let dt := Star.dtOver (auxCurve ℚ) ℂ
    exact ⟨dt u / b, dt.injective (by
      rw [smul_smul,div_mul_cancel₀ _ ne,map_smul]
      change dt u * dt (dt.symm _) = dt u
      rw [LinearEquiv.apply_symm_apply,mul_one])⟩

private lemma stable (u : C.LieOver ℂ) (hu : C.expOver ℂ u = 0) :
    C.expOver ℂ (h.marks.eta • u) = 0 := by
  obtain ⟨v,e,g⟩ := h.exponential
  obtain ⟨z,rfl⟩ := g u
  rw [← e,h.kernel] at hu
  rw [smul_smul,← e,h.kernel]
  exact spin hu

variable {J : AddMonoid.End (C.pts ℂ)}

private lemma pow_eq
    (hj : ∀ v, J (C.expOver ℂ v) = C.expOver ℂ (h.marks.eta • v)) (z) (j : ℕ) :
    (J^j) (F z) = F (barRoot^j * z) := by
  obtain ⟨v,e,_⟩ := h.exponential
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ']
    change J ((J^j) (F z)) = _
    rw [ih,e,e,hj,smul_smul,mul_assoc]
    rfl

/-! ## Products agreeing along the loop -/

open PairWalk

variable {p m : ℕ} [NeZero p] [NeZero m] {w r : ℂ} {z : ℍ} {l : ℂ}

private lemma landed_s
    (hj : ∀ v, J (C.expOver ℂ v) = C.expOver ℂ (h.marks.eta • v))
    (hz : Reach p m w r z l) {j : ℕ} (dj : j ≤ 2) :
    h.marks.s J p m (F w) (F r) j = s (rung j z) := by
  have arc := (hz.path.rotate dj).toSends
  have ker := hz.kernel dj
  rw [arc.product ker,Fintype.prod_prod_type, Marks.s]
  refine congrArg Neg.neg (Finset.prod_congr rfl fun a _ =>
    Finset.prod_congr rfl fun b _ => ?_)
  rw [← map_nsmul,← map_nsmul,← map_add,h.pow_eq hj]
  exact h.ratio (ker.above arc.half_regular.regular (a,b))
    (ker.above arc.old_regular.regular (a,b))

private lemma bears
    (hj : ∀ v, J (C.expOver ℂ v) = C.expOver ℂ (h.marks.eta • v))
    (hz : Reach p m w r z l) :
    h.marks.Bears J p m (F w) (F r) (L.air (L.F z)) := by
  have s (j) := h.landed_s hj hz (j := j)
  have t' (j : ℕ) (dj : j ≤ 1) :
      h.marks.t J p m (F w) (F r) j = t j z := by
    rw [Marks.t,s j (by omega),s (j+1) (by omega),t]
  exact ⟨by rw [t' 0 (by decide), t_sq, s _ (by decide)],
    by rw [t' 1 (by decide), t_sq, s _ (by decide)], Relay.ne _,
    by rw [Relay.x_coord,t' 1 (by decide),xx],
    by rw [Relay.y_coord,t' 1 (by decide),t' 0 (by decide),yy]⟩

private lemma trace
    (hj : ∀ v, J (C.expOver ℂ v) = C.expOver ℂ (h.marks.eta • v)) :
    h.marks.TraceRule J := by
  intro ℓ _ n _ hℓ mod4 hn cop r ord apart Q ordQ
  obtain ⟨d,rfl⟩ := h.onto Q
  choose w ew using fun i => h.onto (r i)
  have ho (i) : addOrderOf (cl hub (w i)) = ℓ.val := by rw [← h.order,ew,ord]
  have sep i j (a : ℕ) (e : a • cl hub (w i) = cl hub (w j)) : i = j := by
    exact apart i j a (by rw [← ew,← ew,← map_nsmul,h.fiber,map_nsmul,e])
  rw [h.order] at ordQ
  have odd : Odd n := hn.elim (fun h => by rw [h]; exact odd_one)
    (fun h => h.1.odd_of_ne_two h.2.ne')
  obtain ⟨z,e,reach⟩ := loop ℓ.property (ℓ.property.odd_of_ne_two hℓ.ne')
    (hn.imp_right And.left) odd cop ordQ w ho sep
  refine ⟨fun i => L.air (L.F (Lift.nbr (e i) z)), ?_, ?_⟩
  · intro i
    obtain ⟨_,hz⟩ := reach i
    rw [← ew]
    exact h.bears hj hz
  · rw [← map_sum,e.sum_comp (fun i => L.F (Lift.nbr i z)),
      L.F_hecke ℓ.property hℓ.ne',L.an_one_vanish _ mod4]
    simp

end Dial

public theorem products : ProductRule := by
  obtain ⟨_,_,h⟩ := dial
  exact ⟨h.marks,h.stable,fun _ => h.trace⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X.Orbits
