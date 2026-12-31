module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Entree
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.A1.Const
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.A1.Common
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Plot

/-! # Zeroth cohomology -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

lemma eq_cls (A : Cx) {x y : A.X 0} {hx hy} (e : A.cls x hx = A.cls y hy) : x = y :=
  sub_eq_zero.mp (A.eq_zero_of_cls ((A.cls_sub x y hx hy).trans (sub_eq_zero.mpr e)))

namespace DR

open CategoryTheory NumberTheory.Langlands.AG Space
open AffCoeff (ring)

variable {K : Type} [Field K]
variable {A B : Type} [CommRing A] [CommRing B] {X Y : Over (spec K)}

def HasValue {X : Over (spec K)} (c : H full X 0) (x : spec A ⟶ X.left) (a : A) : Prop :=
  ∃ (v : (roof full X.hom).term 0) (h : (roof full X.hom).cx.d 0 v = 0),
    read X.hom x v = Forms.C _ a ∧
    (aug full X).f.H 0 ((roof full X.hom).cx.cls v h) = c

lemma HasValue.nat {c : H full X 0} {x : spec A ⟶ X.left} {a} (h : HasValue c x a)
    (f : Y ⟶ X) (y : spec B ⟶ Y.left) (g : spec B ⟶ spec A) (w : y ≫ f.left = g ≫ x) :
    HasValue (pull full f _ c) y (ring g a) := by
  obtain ⟨v,h,r,rfl⟩ := h
  let p := across full (.id K) f.left (v:=Y.hom) (Over.w f)
  refine ⟨p.f 0 v,p.cocycle h,?_,?_⟩
  · exact (read_across (.id K) f.left (v:=Y.hom) (Over.w f) x y g w v).trans (by
      rw [r,Forms.map_C])
  · exact (chain full Y).cx.cls_congr (across_aug (.id K) f.left (Over.w f) v)

lemma scalar (x : spec A ⟶ X.left) (a : K) :
    HasValue (a • unit X) x (ring (x ≫ X.hom) a) :=
  ⟨constant a X.hom,d_constant .., read_constant ..,(cst_H a X).symm⟩

lemma unique {c c' : H full X 0} {x : spec A ⟶ X.left} [IsIso x] {a}
    (h : HasValue c x a) (h' : HasValue c' x a) : c = c' := by
  obtain ⟨v,h,r,rfl⟩ := h
  obtain ⟨w,k,s,rfl⟩ := h'
  obtain rfl := read_inj _ x (r.trans s.symm)
  rfl

variable [Entree]

lemma value_exists (c : H full X 0) (hx : IsAffine X.left) (x : spec A ⟶ X.left) :
    ∃ a, HasValue c x a := by
  obtain ⟨z,rfl⟩ := (Entree.affine full hx 0).2 c
  induction z using Cx.induction with
  | cls v h =>
    obtain ⟨a,e⟩ := Forms.range_C (read_graded X.hom x v)
    exact ⟨a,v,h,e.symm,rfl⟩

lemma eq_val {c : H full X 0} {x : spec A ⟶ X.left} {a b}
    (hx : IsAffine X.left) (h : HasValue c x a) (h' : HasValue c x b) : a = b := by
  obtain ⟨v,h,r,e⟩ := h
  obtain ⟨w,_,s,d⟩ := h'
  obtain rfl := eq_cls _ ((Entree.affine full hx 0).1 (e.trans d.symm))
  exact Forms.C_injective _ (r.symm.trans s)

abbrev test (x : spec A ⟶ X.left) : Over.mk (x ≫ X.hom) ⟶ X :=
  Over.homMk x rfl

lemma affine_tests [IsAlgClosed K] [ConnectedSpace X.left.Pt] (hr : Reduced X.left)
    (hu : UniversallyClosed X.hom) (c : H full X 0) :
    ∃ a : K, ∀ ⦃Y⦄ (f : Y ⟶ X), IsAffine Y.left → pull full f 0 c = a • unit Y := by
  choose v r using fun {A : Type} [CommRing A] (x : spec A ⟶ X.left) =>
    value_exists (pull full (test x) 0 c) (IsAffine.spec _) (𝟙 (spec A))
  obtain ⟨a,e⟩ := A1.common hr hu v (by
    intro A B _ _ g x
    let f : Over.mk ((g ≫ x) ≫ X.hom) ⟶ Over.mk (x ≫ X.hom) :=
      Over.homMk g (Category.assoc ..).symm
    have h := (r x).nat f (𝟙 (spec B)) g ((Category.id_comp g).trans (Category.comp_id g).symm)
    rw [← pull_comp] at h
    exact eq_val (IsAffine.spec _) h (r (g ≫ x)))
  refine ⟨a,?_⟩
  intro Y f hy
  obtain ⟨p⟩ := Plot.exists_of hy
  obtain ⟨b,h⟩ := value_exists (pull full f 0 c) hy p.x
  let g : Over.mk ((p.x ≫ f.left) ≫ X.hom) ⟶ Y :=
    Over.homMk p.x (by rw [← Over.w f]; exact (Category.assoc ..).symm)
  have k := h.nat g (𝟙 _) (𝟙 _) rfl
  rw [← pull_comp] at k
  have d := eq_val (IsAffine.spec _) k (r (p.x ≫ f.left))
  rw [e,Category.assoc,Over.w] at d
  obtain rfl : b = _ := d
  exact unique h (scalar p.x a)

lemma detect_bin {A B C : Over (spec K)}
    {i : A ⟶ X} {j : B ⟶ X} {u : C ⟶ A} {v : C ⟶ B}
    (h : MVI.Binary i j u v) (c d : H full X 0)
    (l : pull full i 0 c = pull full i 0 d) (r : pull full j 0 c = pull full j 0 d) : c = d := by
  induction c using Cx.induction (chain full X).cx with
  | cls =>
    induction d using Cx.induction (chain full X).cx with
    | cls =>
      exact (chain full X).cx.cls_congr ((Entree.binary full h 0).sep
        (eq_cls (chain full A).cx l) (eq_cls (chain full B).cx r))

lemma detect [QcSepScheme X.left] (c d : H full X 0)
    (h : ∀ ⦃Y⦄ (f : Y ⟶ X), IsAffine Y.left → pull full f 0 c = pull full f 0 d) :
    c = d := by
  rw [← pull_id c, ← pull_id d]
  refine MVI.induction_affine (fun _ f => pull full f 0 c = pull full f 0 d) ?_
    (fun _ f _ => h f)
  intro _ _ _ _ _ _ _ _ _ k _ _ _ _ _ a b _
  exact detect_bin k _ _ (by rwa [← pull_comp,← pull_comp]) (by rwa [← pull_comp,← pull_comp])

lemma scalar_inj (x : spec A ⟶ X.left) [Nontrivial A] :
    Function.Injective (fun a : K => a • unit X) := by
  intro a b h
  change a • _ = b • _ at h
  have e := congrArg (pull full (test x) 0) h
  rw [map_smul,map_smul,pull_unit] at e
  let Y := Over.mk (x ≫ X.hom)
  let i : spec A ⟶ Y.left := 𝟙 _
  have ha := scalar (X:=Y) i a
  change a • unit Y = b • unit Y at e
  rw [e] at ha
  exact (ring (i ≫ Y.hom)).injective (eq_val (IsAffine.spec _) ha (scalar i b))

public theorem connected [IsAlgClosed K] [ConnectedSpace X.left.Pt] [QcSepScheme X.left]
    (hr : Reduced X.left) (hu : UniversallyClosed X.hom) :
    (alg X).Connected := by
  constructor
  · obtain ⟨x⟩ := (inferInstance : Nonempty X.left.Pt)
    cases x with
    | point A y p =>
      cases A using affCases with
      | ofAff A =>
        have : Nontrivial A := ⟨0,1,fun z => p.isPrime.ne_top
          (p.asIdeal.eq_top_iff_one.mpr (z ▸ p.asIdeal.zero_mem))⟩
        exact scalar_inj (ofPoint y)
  · intro c
    obtain ⟨a,h⟩ := affine_tests hr hu c
    exact ⟨a,detect (a • unit X) c (fun Y f hy => by rw [map_smul,pull_unit,h f hy])⟩

public lemma connected_pt :
    (alg (Over.mk (𝟙 (spec K)))).Connected := by
  refine ⟨scalar_inj (𝟙 (spec K)),?_⟩
  intro c
  obtain ⟨a,h⟩ := value_exists (X:=Over.mk (𝟙 (spec K))) c (IsAffine.spec _) (𝟙 _)
  let Y := Over.mk (𝟙 (spec K))
  let i : spec K ⟶ Y.left := 𝟙 _
  have : IsIso i := inferInstanceAs (IsIso (𝟙 (spec K)))
  exact ⟨a,unique (scalar (X:=Y) i a) h⟩

end DR
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
