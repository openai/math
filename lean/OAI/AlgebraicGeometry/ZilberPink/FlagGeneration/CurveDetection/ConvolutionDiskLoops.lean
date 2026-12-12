module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionAntipodalSlit
import OAI.NumberTheory.Transcendence.Geo.Betti.Turn
import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubble

/-!
# Disk loops via winding
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Path.Homotopic.Quotient
open Set Filter _root_.Topology
open scoped unitInterval

namespace Fork
variable {s : Set ℂ} {x : s} {c t : ℂ}
local notation "R" => ‖(x:ℂ)-c‖
variable (f : Fork x c t)
include f

def unit : C(s,ℂˣ) where
  toFun y := Units.mk0 _ (f.ne y)
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
    (continuous_subtype_val.sub continuous_const)

private def index : FundamentalGroup s x →* Multiplicative ℤ :=
  (show FundamentalGroup ℂˣ (f.unit x) →* Multiplicative ℤ from {
    toFun := fun g => Multiplicative.ofAdd (Betti.windHom _ (Additive.ofMul g))
    map_one' := congrArg Multiplicative.ofAdd (map_zero (Betti.windHom _))
    map_mul' := fun a b => congrArg Multiplicative.ofAdd
      (map_add (Betti.windHom _) (Additive.ofMul a) (Additive.ofMul b))
  }).comp (FundamentalGroup.map f.unit x)

omit f in
private def inner (x : s) (c : ℂ) : Subgroup (FundamentalGroup s x) where
  carrier := {g | ∃ p : Path x x, loop p = g ∧ ∀ i, ‖(p i : ℂ)-c‖ ≤ ‖(x:ℂ)-c‖}
  one_mem' := ⟨.refl _,rfl,fun _ => le_rfl⟩
  inv_mem' := by
    rintro _ ⟨p,rfl,h⟩
    exact ⟨p.symm,rfl,fun _ => h _⟩
  mul_mem' := by
    rintro _ _ ⟨p,rfl,h⟩ ⟨q,rfl,k⟩
    refine ⟨q.trans p,rfl,fun i => ?_⟩
    rw [Path.trans_apply]; split
    · exact k _
    · exact h _

private def ray (c : ℂ) (z : ℂˣ) (r : ℝ) := c + (r / ‖(z:ℂ)‖) • (z:ℂ)

omit f in
private lemma norm_ray (z : ℂˣ) (r : ℝ) (h : 0 < r) :
    ‖ray c z r - c‖ = r := by
  rw [ray,add_sub_cancel_left,norm_smul,norm_div,
    Real.norm_of_nonneg h.le, Real.norm_of_nonneg (norm_nonneg _),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr z.ne_zero)]

private lemma ray_mem (z : ℂˣ) (r : ℝ) (hr : r ∈ Ioo 0 R) : ray c z r ∈ s := by
  have e : ‖ray c z r - c‖ = r := norm_ray z r hr.1
  exact f.disk _ (dist_pos.mp (by rw [dist_eq_norm,e]; exact hr.1)) (e.trans_lt hr.2)

section
variable (r : Ioo 0 ‖(x:ℂ)-c‖)

private def circleMap : C(ℂˣ,s) where
  toFun z := ⟨ray c z r, f.ray_mem z r r.property⟩
  continuous_toFun :=
    (continuous_const.add
      ((continuous_const.div Units.continuous_val.norm
        (fun z => norm_ne_zero_iff.mpr z.ne_zero)).smul Units.continuous_val)).subtype_mk _

private def rad (c : ℂ) (d : ℝ) (i : I) (y : ℂ) := (1-(i:ℝ))* ‖y-c‖ + (i:ℝ)*d

private lemma rad_pos (i : I) (y : s) : 0 < rad c r i y := by
  have hy : 0 < ‖(y:ℂ)-c‖ := norm_pos_iff.mpr (f.ne y)
  rcases i.prop.1.eq_or_lt with e|h
  · simpa [rad,← e] using hy
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr i.prop.2) hy.le) (mul_pos h r.property.1)

omit f in
private lemma rad_le (i : I) : rad c r i x ≤ R := by
  unfold rad; nlinarith [mul_nonneg i.prop.1 (sub_nonneg.mpr r.property.2.le)]

private lemma ray_zero (y : s) :
    ray c (f.unit y) (rad c r 0 y) = y := by
  change c + (_ / ‖(y:ℂ)-c‖) • ((y:ℂ)-c) = _
  simp [rad,f.ne y]

private lemma ray_one (y : s) :
    ray c (f.unit y) (rad c r 1 y) = (f.circleMap r (f.unit y) : ℂ) := by
  simp [rad]; rfl

private def track : C(I × s, ℂ) where
  toFun p := ray c (f.unit p.2) (rad c r p.1 p.2)
  continuous_toFun := by
    have v : Continuous (fun p : I × s => (f.unit p.2 : ℂ)) :=
      Units.continuous_val.comp (f.unit.continuous.comp continuous_snd)
    exact continuous_const.add (Continuous.smul
      (Continuous.div (by unfold rad; fun_prop)
        v.norm (fun _ => norm_ne_zero_iff.mpr (Units.ne_zero _))) v)

private lemma track_mem (i : I) (y : s) (h : ‖(y:ℂ)-c‖ ≤ R) :
    f.track r (i,y) ∈ s := by
  rcases (show 0 ≤ i from i.prop.1).eq_or_lt with e|e
  · subst i; rw [show f.track r (0,y) = y from f.ray_zero r y]; exact y.property
  refine f.ray_mem _ _ ⟨f.rad_pos r i y, ?_⟩
  have e : (0:ℝ) < i := e
  unfold rad
  nlinarith [mul_pos e (sub_pos.mpr r.property.2),
    mul_nonneg (sub_nonneg.mpr i.prop.2) (sub_nonneg.mpr h)]

private def arm : Path x (f.circleMap r (f.unit x)) where
  toFun i := ⟨_,f.track_mem r i x le_rfl⟩
  continuous_toFun :=
    ((f.track r).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  source' := Subtype.ext (f.ray_zero r x)
  target' := Subtype.ext (f.ray_one r x)

private lemma arm_norm (i) : ‖(f.arm r i : ℂ)-c‖ ≤ R :=
  (norm_ray _ _ (f.rad_pos r i x)).trans_le (rad_le r i)

private lemma arm_mem (i) : (f.arm r i : ℂ) ∈ segment ℝ c (x:ℂ) := by
  rw [segment_eq_image']
  exact ⟨rad c r i x/R,⟨(div_pos (f.rad_pos r i x) f.pos).le,
    (div_le_one f.pos).mpr (rad_le r i)⟩,rfl⟩

end

private lemma inj : Set.InjOn f.index (inner x c) := by
  suffices key : ∀ g ∈ inner x c, f.index g = 1 → g = 1 by
    intro a ha b hb e
    exact div_eq_one.mp (key _ ((inner x c).div_mem ha hb)
      (by rw [map_div]; exact div_eq_one.mpr e))
  rintro g ⟨p,rfl,h⟩ e
  have null : Path.Homotopic.Quotient.mk (p.map f.unit.continuous) = .refl _ :=
    Additive.ofMul.injective <| (Betti.windEquiv _).injective
      ((show Betti.windEquiv _ _ = 0 from e).trans (map_zero _).symm)
  let r : Ioo 0 R := ⟨R/2,half_pos f.pos, half_lt_self f.pos⟩
  let F : C(I × I,s) := ⟨fun v => ⟨_,f.track_mem r v.1 _ (h v.2)⟩,
    ((f.track r).continuous.comp
      (continuous_fst.prodMk (p.continuous.comp continuous_snd))).subtype_mk _⟩
  have sq := OAI.NumberTheory.Transcendence.MumfordTate.M.path_square p
    ((p.map f.unit.continuous).map (f.circleMap r).continuous)
    (f.arm r) (f.arm r) F
    (fun i => Subtype.ext (f.ray_zero r _)) (fun i => Subtype.ext (f.ray_one r _))
    (fun i => Subtype.ext (congrArg (fun y => f.track r (i,y)) p.source))
    (fun i => Subtype.ext (congrArg (fun y => f.track r (i,y)) p.target))
  change (Path.Homotopic.Quotient.mk _).trans ((Path.Homotopic.Quotient.mk _).map (f.circleMap r)) = _ at sq
  rw [null,show (Path.Homotopic.Quotient.refl _).map (f.circleMap r) = .refl _ from rfl,trans_refl] at sq
  simpa [trans_assoc] using! congrArg (·.trans (Path.Homotopic.Quotient.mk (f.arm r)).symm) sq.symm

omit f in
lemma _root_.OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MiddleConvolution.exists_coil (c : ℂ) (y : s)
    (h : ∀ i, tateExpression c y i ∈ s) :
    ∃ p : Path y y, ∀ i, (p i : ℂ) = tateExpression c y i :=
  ⟨⟨⟨fun i => ⟨_,h i⟩, (show Continuous (tateExpression c y) from by unfold tateExpression; fun_prop).subtype_mk _⟩,
    Subtype.ext (coil_zero ..),Subtype.ext (coil_one ..)⟩, fun _ => rfl⟩

private lemma index_lasso {y : s} (p : Path x y) (q : Path y y)
    (h : ∀ i, (q i : ℂ) = tateExpression c y i) :
    f.index (loop ((p.trans q).trans p.symm)) = Multiplicative.ofAdd 1 := by
  apply Multiplicative.toAdd.injective
  apply Betti.wind_eq (((p.trans q).trans p.symm).map f.unit.continuous)
  rw [Path.map_trans,Path.map_trans, ← Path.map_symm,
    Betti.logDelta_trans,Betti.logDelta_trans,Betti.logDelta_symm]
  rw [Betti.logDelta_eq (q.map _) (fun i => Complex.log ((y:ℂ)-c) +
      2*Real.pi*Complex.I*i) (by fun_prop)]
  · simp
  · intro i
    change _ = (q i : ℂ)-c
    rw [Complex.exp_add,Complex.exp_log (f.ne y),h,tateExpression,add_sub_cancel_left]

private lemma pick {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] c, P z) :
    ∃ (y : s) (p : Path x y) (q : Path y y),
      (∀ i, (p i : ℂ) ∈ segment ℝ c (x:ℂ)) ∧
      (∀ i, (q i : ℂ) = tateExpression c y i) ∧ (∀ i, P (q i)) ∧
      loop ((p.trans q).trans p.symm) ∈ inner x c := by
  obtain ⟨ε,he,hP⟩ := Metric.mem_nhdsWithin_iff.mp h
  obtain ⟨d,hd,k⟩ := exists_between (lt_min f.pos he)
  let r : Ioo 0 R := ⟨d,hd,lt_of_lt_of_le k (min_le_left ..)⟩
  let y := f.circleMap r (f.unit x)
  have d0 i : dist (tateExpression c y i) c = d := by
    rw [coil_dist,dist_eq_norm]; exact norm_ray _ _ hd
  have ne i := dist_pos.mp ((d0 i).symm ▸ hd : 0 < dist (tateExpression c y i) c)
  have lt i : ‖tateExpression c y i-c‖ < R := by
    rw [← dist_eq_norm,d0]; exact r.property.2
  obtain ⟨q,hq⟩ := exists_coil c y fun i => f.disk _ (ne i) (lt i)
  refine ⟨y,f.arm r,q,f.arm_mem r,hq,fun i => ?_, _,rfl,fun i => ?_⟩
  · rw [hq]; exact hP ⟨(d0 i).trans_lt (lt_min_iff.mp k).2,ne i⟩
  · rw [Path.trans_apply]; split
    · rw [Path.trans_apply]; split
      · exact f.arm_norm r _
      · rw [hq]; exact (lt _).le
    · exact f.arm_norm r _

structure Seed (x : s) (c t : ℂ) (g : FundamentalGroup s x) : Prop where
  generates (H : Subgroup (FundamentalGroup s x)) (hg : g ∈ H)
    (outer : ∀ p : Path x x, (∀ i, (p i : ℂ) ∉ segment ℝ c t) → loop p ∈ H)
    (k : FundamentalGroup s x) : k ∈ H
  shrinks (P : ℂ → Prop) (h : ∀ᶠ z in 𝓝[≠] c, P z) :
    ∃ (y : s) (p : Path x y) (q : Path y y),
      (∀ i, (p i : ℂ) ∈ segment ℝ c (x:ℂ)) ∧
      (∀ i, (q i : ℂ) = tateExpression c y i) ∧ (∀ i, P (q i)) ∧
      loop ((p.trans q).trans p.symm) = g

lemma seed : ∃ g, Seed x c t g := by
  obtain ⟨y,p,q,_,w,_,d⟩ := f.pick (P := fun _ => True) (by simp)
  have e := f.index_lasso p q w
  let g := loop ((p.trans q).trans p.symm)
  change f.index g = _ at e
  refine ⟨g, fun H hg outer => f.split H outer (fun v hv => ?_), fun P h => ?_⟩
  · let n : ℤ := Multiplicative.toAdd (f.index (loop v))
    have eq : g^n = loop v := by
      refine f.inj ((inner x c).zpow_mem d n) ⟨v,rfl,hv⟩ ?_
      rw [map_zpow,e, ← ofAdd_zsmul]; simp [n]
    exact eq ▸ H.zpow_mem hg n
  obtain ⟨a,b,k,l,m,o,r⟩ := f.pick h
  exact ⟨a,b,k,l,m,o,f.inj r d ((f.index_lasso b k m).trans e.symm)⟩

omit f in
lemma Seed.avoids {g} (h : Seed x c t g)
    {K : Set ℂ} (cl : IsClosed K) (safe : segment ℝ c (x:ℂ) ⊆ Kᶜ) :
    ∃ p : Path x x, loop p = g ∧ ∀ i, (p i : ℂ) ∉ K := by
  obtain ⟨y,p,q,k,_,a,e⟩ := h.shrinks (· ∉ K)
    (mem_nhdsWithin_of_mem_nhds (cl.isOpen_compl.mem_nhds (safe (left_mem_segment ..))))
  refine ⟨_,e,fun i => ?_⟩
  rw [Path.trans_apply]; split
  · rw [Path.trans_apply]; split
    · exact safe (k _)
    exact a _
  exact safe (k _)
