module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge.Hull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge.Diagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Rigidity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ample
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OpenImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.Window

/-!
# Picard modulo m on a normalized curve

On a proper curve, point classes generate; the difference
of any two such classes is divisible by m (invertible)
by rigidity applied to the diagonal line.
For a genuine open, those classes become m-divisible. Here
too we get all Picard classes by Cartier theory.

-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge

open CategoryTheory AlgebraicGeometry Land

section

open BSD.Common Sch Plate Weight.Scalar
open Sch.Cartier LineBundle

variable {k : Type} [Field k]
variable {X Y : Sch k}

open Function

section

variable [AlgebraicGeometry.IsIntegral X.scheme.left]
variable [AlgebraicGeometry.IsIntegral Y.scheme.left]
variable (j : Y ⟶ X) [IsOpenImmersion j.scheme.left]

def classes : X.Cartier →+ X.Pics where
  toFun D := D.line.cl
  map_zero' := by
    have e := ((0 : X.Cartier).line_add 0).some.cl
    rwa [zero_add,cl_mul,add_eq_right] at e
  map_add' D E := (D.line_add E).some.cl.symm

lemma classes_surj : Surjective (classes (X := X)) := by
  intro L
  induction L using Pics.induction
  rename_i L
  let s : L.RFrame := Classical.ofNonempty
  exact ⟨_, ((iso_line_iff _).mpr ⟨s,rfl⟩).some.cl.symm⟩

variable [IsDominant j.scheme.left]

lemma germ_surj (y : Y.scheme.left) :
    Surjective (Equation.pull j (q := y) rfl) := by
  intro D
  obtain ⟨a,rfl⟩ := eqn_surjective _ D
  let e := AlgEquiv.ofBijective _ j.ffMap_bijective_of_open
  refine ⟨eqn _ (Units.map e.symm.toMonoidHom a),?_⟩
  rw [Equation.pull_eqn]
  exact congrArg _ (Units.ext (e.apply_symm_apply a.val))

variable [SmoothOfRelativeDimension 1 X.scheme.hom] [QuasiCompact X.scheme.hom]
variable [SmoothOfRelativeDimension 1 Y.scheme.hom] [QuasiCompact Y.scheme.hom]

lemma cartier_surj : Surjective (Cartier.pull j) := by
  intro D
  let s := j.scheme.left '' {y | D y ≠ 0}
  have each (x : X.scheme.left) :
      ∃ d : Equation x, (∀ y (h : j.scheme.left y = x), Equation.pull j h d = D y) ∧
        (x ∉ s → d = 0) := by
    by_cases hx : x ∈ s
    · obtain ⟨y,hy,rfl⟩ := hx
      obtain ⟨d,hd⟩ := germ_surj j y (D y)
      refine ⟨d,?_,fun h => (h ⟨y,hy,rfl⟩).elim⟩
      intro y' h
      obtain rfl := j.scheme.left.isOpenEmbedding.injective h
      exact hd
    · exact ⟨0, fun y h => (map_zero _).trans
        (not_not.mp (fun ne => hx ⟨y,ne,h⟩)).symm, fun _ => rfl⟩
  choose d hd hs using each
  obtain ⟨E,e⟩ := exists_of_finite d
    ((D.support_finite.image j.scheme.left).subset fun x hx => not_not.mp (mt (hs x) hx))
  exact ⟨E,Cartier.ext fun y => by rw [pull_apply j E rfl,e,hd]⟩

lemma extend_line : Surjective j.pullCls := by
  intro L
  obtain ⟨D,rfl⟩ := classes_surj L
  obtain ⟨E,rfl⟩ := cartier_surj j D
  exact ⟨classes E,(E.pull_line j).some.cl⟩

end

section

attribute [local instance] proper_curve smooth_dim_curve integral_curve
variable [X.IsCurve]

def degree : X.Pics →+ ℤ :=
  toPic _ (fun e => e.degree_eq) degree_mul

def pt (x : X.pts k) : X.Pics := (pointLine x).cl

lemma degree_pt (x : X.pts k) : degree (pt x) = 1 := pointLine_degree x

variable [IsAlgClosed k]

lemma pt_generate (H : AddSubgroup X.Pics) (h : ∀ x, pt x ∈ H) (L : X.Pics) : L ∈ H := by
  have eff {D : X.Cartier} (hd : 0 ≤ D) : classes D ∈ H :=
    induction_nonneg (P := fun D => classes D ∈ H) hd (by simp) fun D x _ ih =>
      by rw [map_add]; exact H.add_mem ih (h x)
  obtain ⟨D,rfl⟩ := classes_surj L
  obtain ⟨E,a,b⟩ := Cartier.exists_ge D 0
  simpa using H.sub_mem (eff b) (eff (sub_nonneg.mpr a))

lemma pt_cut {c : Cut X} {x : X.pts k} (h : AtPoint c x) : c.L.cl = pt x := by
  have n : c.s ≠ 0 := by rw [Ne, ← c.s.order_eq_top x,h.order]; simp
  have cd : c.s.cDiv n = point x := by
    apply ext_coeff
    intro y
    obtain ⟨i,hy,e⟩ := Section.order_coeff n y
    rw [e]
    by_cases same : y = x
    · subst y
      rw [h.order] at hy
      rw [coeff_point_same]
      exact_mod_cast hy.symm
    · rw [Section.order_eq_zero.mpr (mt (h.only _) same)] at hy
      rw [coeff_point_of_ne same]
      exact_mod_cast hy.symm
  exact ((iso_line_iff _).mpr ⟨_,cd⟩).some.cl

lemma pt_div (hf : X.FiniteP) {m : ℕ} (hm : IsUnit (m : k)) (x y : X.pts k) :
    ∃ N, m • N = pt x - pt y := by
  obtain ⟨f,_⟩ := id hf
  obtain ⟨d⟩ := exists_mirror f
  have eq (u : X.pts k) :
      ((Const.of u).left X).pullCls d.cut.L.cl = pt u :=
    pt_cut (d.point u (f := (Const.of u).left X) (by intros; rfl))
  rw [← eq, ← eq]
  exact hf.rigid_left _ hm _ x y

lemma congruent (hf : X.FiniteP) {m : ℕ} (hm : (m : k) ≠ 0)
    (x : X.pts k) (L : X.Pics) :
    ∃ N, m • N = L - degree L • pt x := by
  let a := AddMonoidHom.id X.Pics - ((zmultiplesHom X.Pics (pt x)).comp degree)
  refine pt_generate ((nsmulAddMonoidHom m).range.comap a) ?_ L
  intro y
  change ∃ N, m • N = pt y - degree (pt y) • pt x
  rw [degree_pt,one_smul]
  exact pt_div hf (isUnit_iff_ne_zero.mpr hm) y x

lemma clear_deg {h : ℤ} (hh : 0 < h) (c : ℤ)
    {ℓ : ℕ} (p : ℓ.Prime) (n : ℕ) :
    ∃ (d : ℕ) (z m : ℤ), (ℓ:ℤ) ^ d * c - z * h = (ℓ:ℤ) ^ (n+d) * m := by
  obtain ⟨h,rfl⟩ := Int.eq_ofNat_of_zero_le hh.le
  obtain ⟨d,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show h ≠ 0 by omega) _ p.ne_one
  obtain ⟨a,b,e⟩ := (p.coprime_iff_not_dvd.mpr hu).isCoprime.pow_left (m := n)
  refine ⟨d,b*c,a*c,?_⟩
  push_cast
  rw [pow_add]
  linear_combination - (ℓ:ℤ)^d*c * e

lemma span (hf : X.FiniteP) (H : X.Pics) (h : 0 < degree H)
    {ℓ : ℕ} (p : ℓ.Prime) (hl : (ℓ:k) ≠ 0) (n : ℕ) (L : X.Pics) :
    ∃ (d : ℕ) (z : ℤ) (M : X.Pics), ℓ ^ d • L = z • H + ℓ ^ (n+d) • M := by
  obtain ⟨d,z,m,e⟩ := clear_deg h (degree L) p n
  let x : X.pts k := Classical.ofNonempty
  obtain ⟨N,c⟩ := congruent hf (m := ℓ^(n+d)) (by simpa using pow_ne_zero (n+d) hl)
    x (ℓ ^ d • L - z • H)
  refine ⟨d,z,N + m • pt x,?_⟩
  rw [smul_add,c,map_sub,map_nsmul,map_zsmul]
  rw [nsmul_eq_mul _ (degree L),zsmul_eq_mul,Int.cast_id,Nat.cast_pow,e,
    mul_smul, ← Nat.cast_pow, natCast_zsmul]
  abel

omit [IsAlgClosed k] in
lemma deg_ps (f : X ⟶ PS k Bool) [IsFinite f.scheme.left] :
    0 < degree (f.pullCls (PS.hyperplane k Bool).cl) := by
  change 0 < ((PS.hyperplane k Bool).pull f).degree
  rw [degree_pull]
  exact mul_pos (Int.natCast_pos.mpr (f.curveDegree_pos_iff.mpr inferInstance))
    (PS.isVeryAmpleClosed _ _).isAmpleClosed.degree_pos

lemma divisible (hf : X.FiniteP)
    (j : Y ⟶ X) [IsOpenImmersion j.scheme.left]
    [Nonempty Y.scheme.left] [QuasiCompact Y.scheme.hom]
    (proper : ¬ Function.Surjective j.scheme.left)
    {m : ℕ} (hm : (m : k) ≠ 0) (L : Y.Pics) :
    ∃ N, m • N = L := by
  have : SmoothOfRelativeDimension 1 Y.scheme.hom := by
    rw [← Over.w j.scheme]
    exact smoothOfRelativeDimension_comp 0 1 ..
  have := isIntegral_of_isOpenImmersion j.scheme.left
  have op := j.scheme.left.isOpenMap.isOpen_range
  have : IsDominant j.scheme.left := ⟨op.dense (Set.range_nonempty _)⟩
  obtain ⟨L,rfl⟩ := extend_line j L
  obtain ⟨z,hz⟩ := not_forall.mp proper
  obtain ⟨x,rfl⟩ := exists_support_nongeneric (p := z) (by
    rintro rfl
    obtain ⟨y,hy⟩ := Set.range_nonempty j.scheme.left
    exact hz ((genericPoint_specializes y).mem_open op hy))
  have ii : Cartier.pull j (point x) = 0 := by
    refine Cartier.ext fun y => ?_
    rw [pull_apply j _ rfl,point_apply_zero (fun e => hz ⟨y,e⟩), map_zero]
    rfl
  have zero : j.pullCls (pt x) = 0 := by
    rw [← map_zero classes, ← ii]
    exact ((point x).pull_line j).some.cl
  obtain ⟨N,e⟩ := congruent hf hm x L
  exact ⟨j.pullCls N, by rw [← map_nsmul,e,map_sub,map_zsmul,zero,smul_zero,sub_zero]⟩

end

end

variable {P X U : Land} {k : Type} [Field k] [Countable k] [IsAlgClosed k]
variable {g : P ⟶ spec k} {a : P ⟶ ruler}

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

lemma has_curve (hg : IsRuler g a)
    {f : X ⟶ P} (hf : FinMap f)
    [IsIntegral X.scm]
    (s : SmoothOfRelativeDimension 1 (f ≫ g).scm) :
    (f ≫ g).view.IsCurve ∧ (f ≫ g).view.FiniteP ∧
    IsFinite ((f ≫ g).zoom (f ≫ a)).scheme.left := by
  have := IsIntegral.of_isIso (f ≫ g).viewIso.inv
  have sm := (prop_view (@SmoothOfRelativeDimension 1) (f ≫ g)).mpr s
  have hp := (prop_view (@IsProper) (f ≫ g)).mpr (hf.proper.comp hg.isP.proper)
  have hz : IsFinite ((f ≫ g).zoom (f ≫ a)).scheme.left := by
    have hh : IsFinite (f.viewMap (g := g) rfl).scheme.left :=
      (prop_viewMap (@IsFinite) f (g := g) rfl).mpr hf
    rw [← viewMap_zoom, Common.Sch.scheme_comp, Over.comp_left]
    have := (Common.Sch.isIso_scheme_iff _).mpr hg.zoom_iso
    infer_instance
  exact ⟨⟨⟨_,sm,hp,(f ≫ g).view.geomIntAC⟩⟩,⟨_,hz⟩,hz⟩

public theorem pic_proper_impl (hg : IsRuler g a)
    {f : X ⟶ P} (hf : FinMap f)
    [IsIntegral X.scm]
    (hx : ∃ x : X.scm, ¬ IsClosed ({x} : Set X.scm)) :
    ∃ (Y : Land) (h : Y ⟶ X), IsIntegral Y.scm ∧ SM (h ≫ f ≫ g) ∧
      FinMap h ∧ ThinIso h ∧
      ∀ ℓ : Nat.Primes, (ℓ.val : k) ≠ 0 → ∀ (n : ℕ) (L : Y.Pic),
        ∃ (d : ℕ) (z : ℤ) (M : Y.Pic),
          ℓ.val ^ d • L = z • (h ≫ f ≫ a).pic ruler.horizon + ℓ.val ^ (n+d) • M := by
  obtain ⟨Y,h,int,hh,ht,s,-⟩ := normalize_proper hg.isP hf hx
  refine ⟨Y,h,int,SmoothOfRelativeDimension.smooth 1 _,hh,ht,?_⟩
  rw [← Category.assoc] at s ⊢
  obtain ⟨_,fin,_⟩ := has_curve hg (hh.comp hf) s
  intro ℓ hℓ n L
  let q := (h ≫ f) ≫ g
  let H := ((h ≫ f) ≫ a).pic ruler.horizon
  have deg : 0 < degree (q.viewPic H) := by
    rw [ruler.view_horizon]
    exact deg_ps _
  obtain ⟨d,z,M,e⟩ := span fin _ deg ℓ.prop hℓ n (q.viewPic L)
  refine ⟨d,z,q.viewPic.symm M,q.viewPic.injective ?_⟩
  rw [map_nsmul,map_add,map_zsmul,map_nsmul,AddEquiv.apply_symm_apply]
  exact e

public theorem pic_open_impl (hg : IsRuler g a)
    {i : U ⟶ P} (hi : Op i) (hp : ¬ Function.Surjective i)
    {f : X ⟶ U} (hf : FinMap f)
    [IsIntegral X.scm]
    (hx : ∃ x : X.scm, ¬ IsClosed ({x} : Set X.scm)) :
    ∃ (Y : Land) (h : Y ⟶ X), IsIntegral Y.scm ∧ SM (h ≫ f ≫ i ≫ g) ∧
      FinMap h ∧ ThinIso h ∧
      ∀ m : ℕ, (m : k) ≠ 0 → ∀ L : Y.Pic, ∃ M : Y.Pic, m • M = L := by
  obtain ⟨Y,h,int,hh,ht,Z,j,q,int',hq,s,hj,n,e⟩ := normalize_open hg.isP hi hp hf hx
  let u := q ≫ g
  let v := j ≫ u
  have sm : SM u := SmoothOfRelativeDimension.smooth 1 _
  have ev : v = h ≫ f ≫ i ≫ g := by simp [v,u, ← Category.assoc j,e]
  refine ⟨Y,h,int,ev ▸ (hj.et.sm.comp sm : SM v),hh,ht,?_⟩
  obtain ⟨_,fin,-⟩ := has_curve hg hq s
  intro m hm L
  let t := j.viewMap (f := v) (g := u) rfl
  have := (prop_viewMap (@IsOpenImmersion) j (g := u) rfl).mpr hj
  have := IsIntegral.of_isIso v.viewIso.inv
  have := (prop_view (@QuasiCompact) v).mpr inferInstance
  have ns : ¬ Function.Surjective t.scheme.left := by
    intro sj
    have := (prop_viewMap (@Surjective) j (g := u) rfl).mp ⟨sj⟩
    exact n (fun y => (hj.ft.mem_range y).mpr (j.scm.surjective y.top))
  obtain ⟨M,eq⟩ := divisible fin t ns hm (v.viewPic L)
  exact ⟨v.viewPic.symm M,v.viewPic.injective (by rw [map_nsmul, AddEquiv.apply_symm_apply, eq])⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge
