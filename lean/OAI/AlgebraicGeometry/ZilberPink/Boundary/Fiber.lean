module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Section
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Block
import OAI.NumberTheory.Transcendence.Groups.Torus.Conjugate
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

/-!
# Splitting points

Every point is a unique unipotent translate of a zero-section point. We
recognize the translate `N v z` via the weight cocharacter. The coordinate
z (used later to estimate height needed in the tubular chart) varies
continuously in the point.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)

lemma val_two : (two:ℂ) = 2 := rfl

/-- Scaling by two at a translated origin. -/
def dilation (j) := j * S.w two * j⁻¹

lemma dilation_N (v z) : S.dilation (S.N v z) * (S.w two)⁻¹ = S.N (-v) (-3*z) := by
  rw [dilation,mul_assoc _ _ (S.N ..)⁻¹,mul_assoc,S.N_inv,S.w_conj,S.N_mul,val_two,S.N_eq,
    map_smul,map_neg,S.alt]
  exact ⟨by rw [two_smul, ← add_assoc,add_neg_cancel,zero_add],
    by rw [neg_zero,smul_zero]; ring⟩

lemma dilation_inj {j j'} (hj : S.lev j = 1) (hj' : S.lev j' = 1)
    (h : S.dilation j = S.dilation j') : j = j' := by
  rw [S.eq_N hj,S.eq_N hj'] at h ⊢
  apply_fun (· * (S.w two)⁻¹) at h
  rw [S.dilation_N,S.dilation_N,S.N_eq] at h
  exact (S.N_eq ..).mpr ⟨neg_injective h.1,mul_left_cancel₀ (by norm_num) h.2⟩

lemma dilation_commute {j j'} (hj : S.lev j = 1) (hj' : S.lev j' = 1)
    (h : Commute (S.dilation j) (S.dilation j')) : j = j' := by
  have h' : S.dilation j * j' * (S.w two)⁻¹ = j' := by
    apply S.dilation_inj _ hj'
    · rw [dilation]
      calc
        _ = S.dilation j * S.dilation j' * (S.dilation j)⁻¹ := by unfold dilation; group
        _ = _ := by rw [h.eq,mul_inv_cancel_right]
    · simp [dilation,hj,hj',S.lev_w]
  exact S.dilation_inj hj hj' (eq_mul_inv_iff_mul_eq.mpr (mul_inv_eq_iff_eq_mul.mp h'))

lemma dilation_gal (σ j) : S.J.gal σ (S.dilation j) = S.dilation (S.J.gal σ j) := by
  have : twist σ two = two := Units.ext (map_ofNat σ 2)
  rw [dilation,gal_mul,gal_inv,gal_mul, ← S.w_gal,this,dilation]
lemma toric_map {G H : QGrp} (f : G.Hom H) (h : Hodge G) (ht : h.Toric) :
    (h.map f).Toric := by
  have le : h.mt ≤ G.sub :=
    zSubgroupClosureOver_minimal (by rintro _ ⟨s,rfl⟩; exact (h s).property) G.closed G.rational
  have eq := f.regular_rep.map_zSubgroupClosureOver_on f.rationalOn_rep G.closed G.rational
    (range h.hom)
  rw [← range_comp, ← range_comp] at eq
  change (h.mt.subgroupOf G.sub).map f.rep = (h.map f).mt at eq
  rw [Hodge.Toric, ← eq]
  exact IsTorus.image ht le _ f.regular_rep

/-- Real part embedding on vectors. -/
def cx (v : n → ℝ) (i : n) := (v i : ℂ)

omit [Fintype n] [DecidableEq n] in
lemma cx_real (v : n → ℝ) : twist cc (cx v) = cx v := funext fun _ => Complex.conj_ofReal _

omit [Fintype n] [DecidableEq n] in
lemma cx_cont : Continuous (cx (n := n)) :=
  continuous_pi fun _ => Complex.continuous_ofReal.comp (continuous_apply _)

omit [Fintype n] [DecidableEq n] in
lemma cx_add (v w : n → ℝ) : cx (v+w) = cx v + cx w := funext fun _ => Complex.ofReal_add ..

omit [Fintype n] [DecidableEq n] in
lemma of_real {v : n → ℂ} (h : twist cc v = v) : ∃ w, cx w = v := by
  choose w hw using fun i => Complex.conj_eq_iff_real.mp (show cc (v i) = v i from congrFun h i)
  exact ⟨w,funext fun i => (hw i).symm⟩

open scoped PointedDomain
variable [Needs] [DomainLaws]

omit [DomainLaws] in
lemma p_one {j} (hj : S.lev j = 1) : S.p j = 1 := by rw [← S.p_lev,hj,map_one]

lemma r_W {j} (hj : j ∈ S.jac.moves) (hl : S.lev j = 1) (x) :
    S.r (S.jac.act j x) = S.r x := by rw [S.r_act hj,S.p_one hl,PointedDomain.act_one]

lemma r_step (k z x) : S.r (S.jac.act (S.step k z) x) = S.r x :=
  S.r_W (S.step_moves ..) (S.lev_step ..) _

lemma Nx_moves (v z) : S.N (cx v) z ∈ S.jac.moves := S.N_moves (cx_real _) _

/-- Fiber parametrization. -/
def point (y) (v : n → ℝ) (z : ℂ) := S.jac.act (S.N (cx v) z) (S.zero y)

lemma point_cont : Continuous (fun p : S.pure.dom × (n → ℝ) × ℂ => S.point p.1 p.2.1 p.2.2) := by
  have := DomainLaws.continuous_act S.jac
  change Continuous (fun p : S.pure.dom × (n → ℝ) × ℂ =>
    (⟨_,S.Nx_moves p.2.1 p.2.2⟩ : S.jac.moves) • S.zero p.1)
  apply Continuous.smul (M := S.jac.moves) (X := S.jac.dom)
  · apply Continuous.subtype_mk
    exact S.N_cont.comp ((cx_cont.comp continuous_snd.fst).prodMk continuous_snd.snd)
  · exact (continuous_iff_continuousAt.mpr fun y => (S.zero_hol y).continuousAt).comp continuous_fst

lemma r_point (y v z) : S.r (S.point y v z) = y :=
  (S.r_W (S.Nx_moves ..) (S.lev_N ..) _).trans (S.r_zero y)

lemma step_point (k x y v z) :
    S.jac.act (S.step k x) (S.point y v z) = S.point y v (k.val*x+z) := by
  rw [point, ← PointedDomain.act_mul (S.step_moves ..) (S.Nx_moves ..),step,S.u_N,point]

lemma point_of (x) : ∃ v z, x = S.point (S.r x) v z := by
  obtain ⟨j,hj,rfl⟩ := S.from_base x
  obtain ⟨v,hv⟩ := of_real (S.separate_real (S.jac.moves_le hj)).2
  refine ⟨v,S.Z j,?_⟩
  rw [point,S.r_act hj,S.r_base,S.zero_act hj,S.zero_base,
    ← PointedDomain.act_mul (S.Nx_moves ..) (S.lev_moves hj),hv,S.radial]

lemma dilation_point {j} (hj : j ∈ S.jac.moves) (y) :
    S.dilation j = S.jac.h (S.jac.act j (S.zero y)) (two,two) := by
  rw [PointedDomain.h_act hj,S.zero_diag,dilation]

lemma W_free {j j'} (hj : j ∈ S.jac.moves) (hj' : j' ∈ S.jac.moves)
    (hl : S.lev j = 1) (hl' : S.lev j' = 1)
    {x} (h : S.jac.act j x = S.jac.act j' x) : j = j' := by
  obtain ⟨v,z,hx⟩ := S.point_of x
  have hn := S.Nx_moves v z
  rw [hx,point, ← PointedDomain.act_mul hj hn, ← PointedDomain.act_mul hj' hn] at h
  apply mul_right_cancel (b := S.N (cx v) z)
  apply S.dilation_inj (by rw [map_mul,hl,S.lev_N,mul_one])
    (by rw [map_mul,hl',S.lev_N,mul_one])
  rw [S.dilation_point (mul_mem hj hn) (S.r x),h,S.dilation_point (mul_mem hj' hn) (S.r x)]

/-- Recover central coordinate. -/
def centerCoord (x) := S.Z ((show S.J from S.jac.h x (two,two)) * (S.w two)⁻¹) / (-3)

lemma centerCoord_cont : Continuous S.centerCoord :=
  (S.Z_regular.continuous_euclidean.comp
    (((DomainLaws.continuous_h _ _).comp continuous_subtype_val).mul continuous_const)).div_const _

lemma centerCoord_point (y v z) : S.centerCoord (S.point y v z) = z := by
  rw [centerCoord,point, ← S.dilation_point (S.Nx_moves ..), S.dilation_N,S.Z_N]
  ring

lemma split_point (k : ℕ+) (x) : ∃ j, S.lev j = 1 ∧ j ∈ S.J.pts ℝ ∧
    x = S.jac.act (S.step k (S.centerCoord x / k.val)) (S.jac.act j (S.zero (S.r x))) := by
  obtain ⟨v,z,hx⟩ := S.point_of x
  rw [hx,S.centerCoord_point,S.r_point,S.step_div]
  refine ⟨S.N (cx v) 0,S.lev_N ..,(S.N_real ..).mpr ⟨cx_real _,map_zero _⟩,?_⟩
  rw [← PointedDomain.act_mul (S.u_moves _) (S.Nx_moves ..),S.u_N,add_zero,point]

lemma cm_rational {x} (hx : (S.jac.h x).Toric) :
    ∃ j ∈ S.J.pts ℚ, S.lev j = 1 ∧ x = S.jac.act j (S.zero (S.r x)) := by
  obtain ⟨v,z,h⟩ := S.point_of x
  let j := S.N (cx v) z
  have hl : S.lev j = 1 := S.lev_N ..
  have hm : (S.dilation j).val ∈ (S.jac.h x).mt := by
    unfold point at h
    rw [S.dilation_point (S.Nx_moves ..) (S.r x), ← h]
    exact subset_zSubgroupClosureOver ℚ _ ⟨(two,two),rfl⟩
  refine ⟨j,QGrp.mem_pts_iff.mpr fun σ hσ => ?_,hl,h⟩
  apply S.dilation_commute _ hl
  · rw [← S.dilation_gal]
    exact Subtype.ext (IsTorus.commute hx
      (definedOver_zSubgroupClosureOver _ _ σ hσ hm) hm)
  · rw [S.lev.gal, hl]
    exact Subtype.ext (twist_one _)

lemma cm_r {x} (hx : (S.jac.h x).Toric) : (S.pure.h (S.r x)).Toric := by
  rw [← show (S.jac.h x).map S.p = _ from Hodge.ext (MonoidHom.ext (S.p_h x))]
  exact toric_map S.p _ hx

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
