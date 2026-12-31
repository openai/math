module

public import OAI.AlgebraicGeometry.Langlands.CFF.Net
public import OAI.NumberTheory.Langlands.AG.LinePic
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul
import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame

/-!
# Line degree on a curve

For a space-valued curve point spread over its places (`Net`), we can take
the degree of a line via the order at each place of any generic basis vector.
Orders can be computed in any local frame. Frames exist on a cofinite set,
giving finiteness of support. Degree independence from the choice of vector
is the ordinary curve product formula extended to its perfection.

This elementary definition suffices for our applications, avoiding the need
for intersection theory for these tests (and comparison with an intersection
theoretic degree).
-/

@[expose] public section

noncomputable section
open CategoryTheory Set OAI.NumberTheory.Langlands.AG Space QC

namespace OAI.AlgebraicGeometry.Langlands.CFF.Net

variable {k : Type} [Field k] [IsAlgClosed k] {D : FunctionField k} {X Y : Space k}
variable (x : Net D X) (L : QC.Line X)

section Order

variable (w : D.Places)

def genFrame {L : QC.Line X} {w : D.Places} (e : L.Frame (x.loc w)) : L.Frame x.gen :=
  e.map _ (x.eq_loc w)

/-- Order of a generic vector, zero convention for the zero vector. -/
def order (v : L.sheaf.obj x.gen) : ℚ :=
  let e := Classical.choice (QC.Line.Frame.nonempty L (x.loc w))
  D.ord w ((x.genFrame e).coeff v)

omit [IsAlgClosed k] in
variable {L} in
theorem coeff_ne {A} {y : X A} {v : L.sheaf.obj y} (e : L.Frame y) :
    e.coeff v ≠ 0 ↔ v ≠ 0 := by rw [← e.coeff_zero, e.coeff_injective.ne_iff]

omit [IsAlgClosed k] in
variable {L} in
theorem vec_ne {A : CommAlgCat.{0} k} [Nontrivial A] {y : X A} (e : L.Frame y) :
    e.vec ≠ 0 := fun h => (show (1:A) ≠ 0 from one_ne_zero) (by rw [← e.coeff_vec,h,e.coeff_zero])

@[simp] theorem order_zero : x.order L w 0 = 0 := by simp [order]

theorem order_eq (e : L.Frame (x.loc w)) (v) :
    x.order L w v = D.ord w ((x.genFrame e).coeff v) := by
  obtain rfl|hv := eq_or_ne v 0
  · simp
  let d := Classical.choice (QC.Line.Frame.nonempty L (x.loc w))
  change D.ord w ((x.genFrame d).coeff v) = _
  have he : (x.genFrame d).coeff v =
      (x.genFrame e).coeff v * (x.genFrame d).coeff (x.genFrame e).vec := by
    rw [← (x.genFrame d).coeff_smul,(x.genFrame e).coeff_smul_vec]
  rw [he, D.ord_mul _ ((coeff_ne _).mpr hv)
    ((coeff_ne _).mpr (vec_ne _))]
  have h : D.ord w ((x.genFrame d).coeff (x.genFrame e).vec) = 0 := by
    simp only [genFrame, QC.Line.Frame.vec_map, QC.Line.Frame.coeff_map]
    exact ((D.isUnit_iff w (d.coeff e.vec)).mp ⟨d.ratio e,rfl⟩).2
  rw [h,add_zero]

theorem order_smul {a : D.Gen} {v : L.sheaf.obj x.gen} (ha : a ≠ 0) (hv : v ≠ 0) :
    x.order L w (a • v) = D.ord w a + x.order L w v := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L (x.loc w)
  rw [x.order_eq L w e, x.order_eq L w e,(x.genFrame e).coeff_smul]
  exact D.ord_mul w ha ((coeff_ne _).mpr hv)

theorem order_loc (e : L.Frame (x.loc w)) (v) :
    x.order L w (L.sheaf.map _ (x.eq_loc w) v) = D.ord w (D.locGen w (e.coeff v)) := by
  rw [x.order_eq L w e, genFrame,e.coeff_map]

@[simp] theorem order_genFrame (e : L.Frame (x.loc w)) :
    x.order L w (x.genFrame e).vec = 0 := by
  rw [x.order_eq L w e,(x.genFrame e).coeff_vec]; exact D.ord_one _

theorem order_nonneg (v) :
    0 ≤ x.order L w v ↔ ∃ t, L.sheaf.map _ (x.eq_loc w) t = v := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L (x.loc w)
  constructor
  · intro h
    rw [x.order_eq L w e, ← D.mem_localRing] at h
    let c : D.Loc w := ⟨_,h⟩
    obtain ⟨t,ht⟩ := e.coeffL.surjective c
    refine ⟨t,(x.genFrame e).coeff_injective ?_⟩
    change e.coeff t = c at ht
    rw [genFrame, e.coeff_map, ht]; rfl
  · rintro ⟨t,rfl⟩
    rw [x.order_loc L w e]
    exact (D.mem_localRing w).mp (e.coeff t).property

theorem order_zero_iff {v} (hv : v ≠ 0) :
    x.order L w v = 0 ↔ ∃ e : L.Frame (x.loc w), (x.genFrame e).vec = v := by
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := (x.order_nonneg L w v).mp h.ge
    obtain ⟨e⟩ := QC.Line.Frame.nonempty L (x.loc w)
    rw [x.order_loc L w e] at h
    have ht : t ≠ 0 := by intro he; simp [he] at hv
    obtain ⟨u,hu⟩ : IsUnit (e.coeff t) := (D.isUnit_iff w _).mpr ⟨(coeff_ne _).mpr ht,h⟩
    exact ⟨e.scale u, by rw [genFrame,(e.scale u).vec_map,e.vec_scale,hu,e.coeff_smul_vec]⟩
  · rintro ⟨e,rfl⟩; exact x.order_genFrame _ _ _

variable {x} {S : Set D.Places} {y : X (D.Reg S)}

theorem Spread.order (h : x.Spread y) (e : L.Frame y) (hw : w ∉ S) (v) :
    x.order L w v = D.ord w ((e.map _ h.gen).coeff v) := by
  rw [x.order_eq L w (e.map _ (h.loc w hw)), genFrame, e.map_map]
  rfl

variable (x)

set_option backward.isDefEq.respectTransparency.types false in
theorem pull_genFrame (f : X ⟶ Y) (M : QC.Line Y)
    (e : M.Frame (f.app (x.loc w))) :
    QC.Line.Frame.pull f ((x.map f).genFrame (w := w) e) =
      x.genFrame (w := w) (e.pull f) := by
  apply QC.Line.Frame.ext
  rw [genFrame, genFrame, (e.pull f).vec_map]
  change (e.map _ ((x.map f).eq_loc w)).vec = _
  rw [e.vec_map]
  rfl

theorem order_pull (f : X ⟶ Y) (M : QC.Line Y)
    (v : M.sheaf.obj (f.app x.gen)) :
    x.order (M.pull f) w v = (x.map f).order M w v := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty M (f.app (x.loc w))
  erw [x.order_eq _ w (e.pull f), (x.map f).order_eq M w e,
    ← x.pull_genFrame w f M e]
  rfl

variable {L} {M : QC.Line X}

theorem genFrame_transport (f : L.sheaf ≅ M.sheaf)
    (e : L.Frame (x.loc w)) :
    x.genFrame (e.transport f) = (x.genFrame e).transport f := by
  apply QC.Line.Frame.ext
  simp only [genFrame, QC.Line.Frame.vec_map, QC.Line.Frame.vec_transport, f.hom.naturality]

theorem order_transport (f : L.sheaf ≅ M.sheaf) (v) :
    x.order M w (f.hom.app x.gen v) = x.order L w v := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L (x.loc w)
  rw [x.order_eq M w (e.transport f), x.order_eq L w e, x.genFrame_transport w f e,
    (x.genFrame e).coeff_transport, QC.inv_hom_app]

end Order

section Spread

variable {S : Set D.Places} {w : D.Places}

/-- Any finite collection in the local ring is present off finitely many places. -/
theorem shrink (hs : S.Finite) (hw : w ∉ S)
    {s : Set (D.Loc w)} (h : s.Finite) :
    ∃ T, S ⊆ T ∧ T.Finite ∧ ∃ ht : w ∉ T, ∀ a ∈ s, ∃ b, D.regLoc ht b = a := by
  let E (a : D.Loc w) := {v | (a : D.Generic) ∉ D.localRing v}
  have he (a) : (E a).Finite := D.regular_cofinite _
  let T := S ∪ ⋃ a ∈ s, E a
  have ht : w ∉ T := by
    rintro (h'|h')
    · exact hw h'
    obtain ⟨a,_,ha⟩ := mem_iUnion₂.mp h'
    exact ha a.property
  refine ⟨T,subset_union_left,hs.union (h.biUnion fun _ _ => he _),ht,fun a ha => ⟨⟨a,?_⟩,rfl⟩⟩
  exact D.mem_reg.mpr fun v hv => by
    by_contra hn
    exact hv (.inr (mem_iUnion₂.mpr ⟨a,ha,hn⟩))

private theorem regLoc_inj (hw : w ∉ S) : Function.Injective (D.regLoc hw) :=
  fun _ _ e => Subtype.ext (congrArg (Subtype.val : D.Loc w → D.Generic) e)

theorem shrink_unit (hs : S.Finite) (hw : w ∉ S)
    (a : D.Loc w) (ha : IsUnit a) :
    ∃ T, S ⊆ T ∧ T.Finite ∧ ∃ ht : w ∉ T,
      ∃ b, D.regLoc ht b = a ∧ IsUnit b := by
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp ha
  obtain ⟨T,hst,ht,hw',hl⟩ := shrink hs hw (s := {a,c}) (by simp)
  obtain ⟨b,hb⟩ := hl a (by simp)
  obtain ⟨d,hd⟩ := hl c (by simp)
  exact ⟨T,hst,ht,hw',b,hb,isUnit_iff_exists_inv.mpr
    ⟨d,regLoc_inj hw' (by rw [map_mul,map_one,hb,hd,hc])⟩⟩

theorem shrink_frame (hs : S.Finite) (hw : w ∉ S) (y : X (D.Reg S)) :
    ∃ T, ∃ h : S ⊆ T, T.Finite ∧ w ∉ T ∧ Nonempty (L.Frame (X.map (D.regReg h) y)) := by
  let I := Ideal.comap (D.regLoc hw).hom (IsLocalRing.maximalIdeal _)
  obtain ⟨m,d,hm⟩ := L.exists_pair_notMem y I (Ideal.IsPrime.ne_top inferInstance)
  obtain ⟨T,hst,ht,hw',b,hb,hb'⟩ := shrink_unit hs hw (D.regLoc hw (d m))
    (IsLocalRing.notMem_maximalIdeal.mp hm)
  refine ⟨T,hst,ht,hw',⟨(L.isFrame_map_of_pair m d (D.regReg hst) rfl ?_).frame⟩⟩
  rwa [show D.regReg hst (d m) = b from regLoc_inj hw' hb.symm]

theorem exists_frame (w) :
    ∃ S : Set D.Places, S.Finite ∧ w ∉ S ∧
      ∃ y : X (D.Reg S), x.Spread y ∧ Nonempty (L.Frame y) := by
  obtain ⟨_,hs,hw,y,hy⟩ := x.exists_spread w
  obtain ⟨T,hst,ht,hw',he⟩ := shrink_frame L hs hw y
  exact ⟨T,ht,hw',_,hy.mono hst,he⟩

theorem order_finite (v) :
    {w | x.order L w v ≠ 0}.Finite := by
  obtain ⟨S,hs,_,y,hy,⟨e⟩⟩ := x.exists_frame L (Classical.arbitrary _)
  let a := (e.map _ hy.gen).coeff v
  refine (hs.union (D.finite_support a)).subset fun w hw => ?_
  by_cases hm : w ∈ S
  · exact .inl hm
  · right; intro h
    exact hw ((hy.order L w e hm v).trans h)

end Spread

open scoped TensorProduct
variable (M : QC.Line X)

theorem order_mul (w) {v : L.sheaf.obj x.gen} {v' : M.sheaf.obj x.gen}
    (hv : v ≠ 0) (hv' : v' ≠ 0) :
    x.order (L.mul M) w (v ⊗ₜ[D.Gen] v') = x.order L w v + x.order M w v' := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L (x.loc w)
  obtain ⟨d⟩ := QC.Line.Frame.nonempty M (x.loc w)
  rw [x.order_eq _ w (e.mul d), x.order_eq _ w e, x.order_eq _ w d]
  unfold genFrame
  rw [e.mul_map, QC.Line.Frame.coeff_mul]
  exact D.ord_mul w ((coeff_ne _).mpr hv) ((coeff_ne _).mpr hv')

def lineDegree : ℚ :=
  let e := Classical.choice (QC.Line.Frame.nonempty L x.gen)
  ∑ᶠ w, x.order L w e.vec

theorem _root_.OAI.AlgebraicGeometry.Langlands.CFF.FunctionField.finsum_ord (D : FunctionField k) (a) :
    ∑ᶠ w, D.ord w a = 0 := by
  let h := D.finite_support a
  rw [finsum_eq_sum_of_support_subset _ (s := h.toFinset) (fun _ => h.mem_toFinset.mpr)]
  exact D.sum_ord _ _ fun _ hw => not_not.mp (fun e => hw (h.mem_toFinset.mpr e))

theorem lineDegree_eq {v} (hv : v ≠ 0) :
    x.lineDegree L = ∑ᶠ w, x.order L w v := by
  let e := Classical.choice (QC.Line.Frame.nonempty L x.gen)
  rw [← e.coeff_smul_vec v]
  simp_rw [x.order_smul L _ ((coeff_ne e).mpr hv) (vec_ne e)]
  rw [finsum_add_distrib _ _, D.finsum_ord, zero_add]
  · rfl
  · exact D.finite_support _
  · exact x.order_finite _ _

theorem lineDegree_iso (f : L.sheaf ≅ M.sheaf) : x.lineDegree L = x.lineDegree M := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L x.gen
  rw [x.lineDegree_eq _ (vec_ne e), x.lineDegree_eq _ (vec_ne (e.transport f))]
  exact finsum_congr fun w => by rw [e.vec_transport, x.order_transport]

theorem lineDegree_mul : x.lineDegree (L.mul M) = x.lineDegree L + x.lineDegree M := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L x.gen
  obtain ⟨d⟩ := QC.Line.Frame.nonempty M x.gen
  rw [x.lineDegree_eq _ (vec_ne (e.mul d)), x.lineDegree_eq _ (vec_ne e),
    x.lineDegree_eq _ (vec_ne d), ← finsum_add_distrib]
  · exact finsum_congr fun w => by rw [e.vec_mul,x.order_mul _ _ w (vec_ne e) (vec_ne d)]
  · exact x.order_finite _ _
  · exact x.order_finite _ _

def deg : Pic X →+ ℚ :=
  .mk' (Pic.lift x.lineDegree x.lineDegree_iso) (by
    intro a b
    induction a
    induction b
    rw [← QC.Line.cls_mul]
    simp only [Pic.lift_cls]
    exact x.lineDegree_mul _ _)

theorem deg_cls {v} (hv : v ≠ 0) : x.deg L.cls = ∑ᶠ w, x.order L w v :=
  x.lineDegree_eq L hv

theorem deg_cls_sum {v} (hv : v ≠ 0) (S : Finset D.Places)
    (h : ∀ w ∉ S, x.order L w v = 0) :
    x.deg L.cls = ∑ w ∈ S, x.order L w v :=
  (x.deg_cls _ hv).trans (finsum_eq_sum_of_support_subset _ (fun w hw =>
    by_contradiction fun he => hw (h w he)))

theorem deg_pull (f : X ⟶ Y) (a : Pic Y) :
    x.deg (Pic.pull f a) = (x.map f).deg a := by
  induction a with
  | cls N =>
    obtain ⟨e⟩ := QC.Line.Frame.nonempty N (f.app x.gen)
    rw [Pic.pull_cls, x.deg_cls _ (vec_ne (QC.Line.Frame.pull (x := x.gen) f e)),
      (x.map f).deg_cls N (v := e.vec) (vec_ne e)]
    exact finsum_congr fun w => x.order_pull w f N _

end OAI.AlgebraicGeometry.Langlands.CFF.Net
