import OAI.CategoryTheory.FilteredDG.IndexedMonoidalFunctors

/-!
The weight component of a tensor product decomposes over pairs of weights with the prescribed sum.
This decomposition gives compatibility of the filtered comparison with tensor products.
-/

/-! ## Weight splitting -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory DG
open OAI.Algebra.BigradedComplex BigradedDG

variable {X Y : Cochain}

lemma vanishesBelow_tensor {m n} (a : Morita.VanishesBelow X m) (b : Morita.VanishesBelow Y n) :
    Morita.VanishesBelow (tensor X Y) (m+n) := by
  intro g low z gz
  refine Morita.Kunneth.fixedDegree_induction (fun z => z = 0) rfl
    (fun _ _ _ _ ha hb => by rw [ha, hb, add_zero]) ?_ z gz
  rintro d e x y gx gy rfl
  rw [totalDegree_add] at low
  by_cases u : totalDegree d < m
  · rw [a u gx]; simp [Morita.crossProduct]
  · rw [b (by omega) gy]; simp [Morita.crossProduct]

lemma acyclic_tensor (h : Chains.Acyclic X ∨ Chains.Acyclic Y) :
    Chains.Acyclic (tensor X Y) := by
  rw [Chains.acyclic_iff]
  have all (z : Morita.Cohomology (tensor X Y)) : z = 0 := by
    induction z using Morita.Kunneth.induction with
    | zero => rfl
    | add _ _ x y => rw [x,y,add_zero]
    | outer x y =>
      rcases h with hx|hy
      · rw [(Chains.acyclic_iff.mp hx).elim x 0]
        simp [Morita.crossProduct]
      · rw [(Chains.acyclic_iff.mp hy).elim y 0]
        simp [Morita.crossProduct]
  exact ⟨fun x y => (all x).trans (all y).symm⟩

section

variable {I : Type}

private lemma class_sum (x : I → X) (dx : ∀ i, X.d (x i) = 0) (s : Finset I) :
    ∑ i ∈ s, X.cl (x i) (dx i) =
      X.cl (∑ i ∈ s, x i) (by simp [map_sum, dx]) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ←X.cl_zero (map_zero _)]
    exact Cochain.cl_congr _ (Finset.sum_empty.symm)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ←X.cl_add]
    exact Cochain.cl_congr _ (Finset.sum_insert hi).symm

variable [Fintype I]

structure SumRetract (F : I → Cochain) (X : Cochain) where
  project (i : I) : X ⟶ F i
  incl (i : I) : F i ⟶ X
  sum (x : X) : ∑ i, incl i (project i x) = x

variable {F : I → Cochain} (a : SumRetract F X)

lemma SumRetract.homology_sum (x : Morita.Cohomology X) :
    ∑ i, Morita.CohomologyMap.ofMap (a.incl i) (Morita.CohomologyMap.ofMap (a.project i) x) =
      x := by
  obtain ⟨w, d, rfl⟩ := X.surj x
  change ∑ i, X.cl (a.incl i (a.project i w)) _ = _
  rw [class_sum]
  exact Cochain.cl_congr _ (a.sum w)

include a

lemma SumRetract.vanishesBelow {n} (h : ∀ i, Morita.VanishesBelow (F i) n) :
    Morita.VanishesBelow X n := by
  intro g low z gz
  rw [← a.homology_sum z]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h i low ((Morita.CohomologyMap.ofMap _).map_degree gz), map_zero]

lemma SumRetract.acyclic (h : ∀ i, Chains.Acyclic (F i)) : Chains.Acyclic X := by
  rw [Chains.acyclic_iff]
  have all (z : Morita.Cohomology X) : z = 0 := by
    rw [← a.homology_sum z]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(Chains.acyclic_iff.mp (h i)).elim (Morita.CohomologyMap.ofMap _ z) 0, map_zero]
  exact ⟨fun x y => (all x).trans (all y).symm⟩

end

structure WeightSplit (w : Weight) where
  left : Weight
  right : Weight
  add_eq : left + right = w

instance (w) : Fintype (WeightSplit w) := by
  classical
  refine Fintype.ofInjective
    (fun i => ((⟨i.left.1, ?_⟩ : Fin (w.1+1)), (⟨i.left.2, ?_⟩ : Fin (w.2+1)))) ?_
  · have := congrArg Prod.fst i.add_eq
    rw [Prod.fst_add] at this
    omega
  · have := congrArg Prod.snd i.add_eq
    rw [Prod.snd_add] at this
    omega
  · rintro ⟨u, v, h⟩ ⟨u', v', h'⟩ e
    have hu : u = u' :=
      Prod.ext (congrArg (fun p => p.1.val) e) (congrArg (fun p => p.2.val) e)
    cases hu
    have hv := add_left_cancel (h.trans h'.symm)
    cases hv; rfl

namespace WeightFiltration
open DG.DGCat.Subcomplexes

variable (P : WeightFiltration X) (Q : WeightFiltration Y) {w : Weight}

def projectTo (w : Weight) : X ⟶ (P.weight w).S :=
  into _ (P.projector w) (P.component_mem w)

lemma projectTo_self (x : (P.weight w).S) :
    P.projectTo w x.val = x :=
  Subtype.ext (P.component_of x.property)

lemma projectTo_complementWeight {v} (h : w ≠ v) (x : (P.weight w).S) :
    P.projectTo v x.val = 0 :=
  Subtype.ext (P.component_complementWeight x.property h)

abbrev weightSplit (i : WeightSplit w) :=
  (P.weight i.left).S ⊗ (Q.weight i.right).S

def includeSummand (i : WeightSplit w) :
    P.weightSplit Q i ⟶ ((P.convolution Q).weight w).S :=
  into _ ((P.weight i.left).inclusion ⊗ₘ (Q.weight i.right).inclusion) (by
    intro z
    induction z using Tensor.induction with
    | _zero => rw [map_zero]; exact zero_mem _
    | _add _ _ a b => rw [map_add]; exact add_mem a b
    | _prod x y =>
      have h := P.product_mem_convolution_eigenspace Q x.property y.property
      rw [i.add_eq] at h
      exact h)

def projectSummand (i : WeightSplit w) :
    ((P.convolution Q).weight w).S ⟶ P.weightSplit Q i :=
  ((P.convolution Q).weight w).inclusion ≫ (P.projectTo i.left ⊗ₘ Q.projectTo i.right)

lemma proj_incl_pure (i j : WeightSplit w)
    (x : (P.weight j.left).S) (y : (Q.weight j.right).S) :
    P.projectSummand Q i (P.includeSummand Q j ((product ..).e x y)) =
      (product ..).e (P.projectTo _ x.val) (Q.projectTo _ y.val) := rfl

lemma projectSummand_same (i : WeightSplit w) (z : P.weightSplit Q i) :
    P.projectSummand Q i (P.includeSummand Q i z) = z := by
  induction z using Tensor.induction with
  | _zero => rw [map_zero,map_zero]
  | _add _ _ a b => rw [map_add,map_add,a,b]
  | _prod => rw [proj_incl_pure, projectTo_self, projectTo_self]

lemma projectSummand_complementWeight {i j : WeightSplit w} (h : i ≠ j) (z : P.weightSplit Q j) :
    P.projectSummand Q i (P.includeSummand Q j z) = 0 := by
  have ne : j.left ≠ i.left := by
    obtain ⟨u, v, k⟩ := i
    obtain ⟨u', v', k'⟩ := j
    intro e
    change u' = u at e
    cases e
    cases add_left_cancel (k.trans k'.symm)
    exact h rfl
  induction z using Tensor.induction with
  | _zero => rw [map_zero,map_zero]
  | _add _ _ a b => rw [map_add,map_add,a,b,add_zero]
  | _prod => rw [proj_incl_pure, projectTo_complementWeight _ ne]; simp

lemma includeSummand_induct (p : ((P.convolution Q).weight w).S → Prop)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (pack : ∀ i z, p (P.includeSummand Q i z))
    (z) : p z := by
  refine P.convolution_eigenspace_induction Q w
    (motive := fun x => ∃ h, p ⟨x, h⟩)
    ⟨zero_mem _, zero⟩
    (fun _ _ a b => ⟨add_mem a.fst b.fst, add _ _ a.snd b.snd⟩)
    (fun u v e x y hx hy =>
      let k := ((product (P.weight u).S (Q.weight v).S).e ⟨x, hx⟩ ⟨y, hy⟩)
      ⟨(P.includeSummand Q ⟨u, v, e⟩ k).property, pack ⟨u, v, e⟩ k⟩) z.val z.property |>.snd

def tensorDecomposition (w : Weight) :
    SumRetract (P.weightSplit Q (w := w)) ((P.convolution Q).weight w).S where
  project := P.projectSummand Q
  incl := P.includeSummand Q
  sum x := by
    induction x using P.includeSummand_induct Q with
    | zero => simp
    | add _ _ a b => simp only [map_add, Finset.sum_add_distrib, a, b]
    | pack i z =>
      rw [Fintype.sum_eq_single i, projectSummand_same]
      exact fun j h => by rw [projectSummand_complementWeight _ _ h, map_zero]

end WeightFiltration

namespace IndexedFiltered

variable {I : Type}

lemma weight_unit_zero (c : GradingBounds) (i j : I) {w : Weight} (h : w ≠ 0) :
    Limits.IsZero ((weight (c := c) i j w).obj (𝟙_ _)) := by
  apply (Limits.IsZero.iff_id_eq_zero _).mpr
  refine DFunLike.ext _ _ fun x => Subtype.ext ?_
  have hx : x.val ∈ WeightFiltration.unitFiltration.weightSpace w := x.property
  rw [WeightFiltration.unitFiltration, WeightFiltration.plain_eigenspace_ne h] at hx
  exact hx

lemma verticallyAcyclic_unit : VerticallyAcyclic (𝟙_ (IndexedFiltered .bigraded I)) :=
  fun i j _ => Chains.acyclic_of_zero (weight_unit_zero _ i j (by simp))

def sumRetract_tensor (A B : IndexedFiltered .bigraded I) (i j : I) (w : Weight) :
    SumRetract (fun k : WeightSplit w =>
        (weight i j k.left).obj A ⊗ (weight i j k.right).obj B)
      ((weight i j w).obj (A ⊗ B)) :=
  (A.filtration i j).tensorDecomposition (B.filtration i j) w

lemma VerticallyAcyclic.tensor {A B : IndexedFiltered .bigraded I} (a : VerticallyAcyclic A)
    (b : VerticallyAcyclic B) :
    VerticallyAcyclic (A ⊗ B) := by
  intro i j n
  refine (sumRetract_tensor A B i j (0, n+1)).acyclic (fun k => acyclic_tensor ?_)
  obtain ⟨⟨p, m⟩, ⟨q, l⟩, h⟩ := k
  obtain ⟨h₁, h₂⟩ : p + q = 0 ∧ m + l = n+1 :=
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h₁
  cases m with
  | succ => exact .inl (a i j _)
  | zero =>
    cases l with
    | succ => exact .inr (b i j _)
    | zero => omega

open Functor LaxMonoidal

lemma grVerticallyAcyclic_unit : GrVerticallyAcyclic (𝟙_ (IndexedFiltered .gradedFiltered I)) :=
  (verticallyAcyclic_iff (WeakEq.iso (ε secondGr)).isoHo).mp verticallyAcyclic_unit

lemma GrVerticallyAcyclic.tensor {A B : IndexedFiltered .gradedFiltered I}
    (a : GrVerticallyAcyclic A) (b : GrVerticallyAcyclic B) :
    GrVerticallyAcyclic (A ⊗ B) :=
  (verticallyAcyclic_iff (WeakEq.iso (μ secondGr A B)).isoHo).mp (VerticallyAcyclic.tensor a b)

end IndexedFiltered

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open Functor LaxMonoidal

section

variable {C : Type*} [Category* C] [MonoidalCategory C] [Relative C] [RelativeTensor C]
variable {x y z X Y Z : C}

def TensorSquare (i : x ⊗ y ⟶ z) (j : X ⊗ Y ⟶ Z)
    (f : DerivedHom x X) (g : DerivedHom y Y) (h : DerivedHom z Z) : Prop :=
  ho i ≫ h = DerivedHom.tensor f g ≫ ho j

namespace TensorSquare
open scoped DG.Ho

variable {i : x ⊗ y ⟶ z} {j : X ⊗ Y ⟶ Z} {f : DerivedHom x X} {g : DerivedHom y Y}
  {h : DerivedHom z Z}

lemma comp {a b c : C} {k : a ⊗ b ⟶ c} {f' : DerivedHom X a} {g' : DerivedHom Y b}
    {h' : DerivedHom Z c}
    (p : TensorSquare i j f g h) (q : TensorSquare j k f' g' h') :
    TensorSquare i k (f ≫ f') (g ≫ g') (h ≫ h') := by
  unfold TensorSquare at *
  rw [← assoc, p, assoc, q, DerivedHom.tensor_comp, assoc]

lemma reverse {f : Ho.of x ≅ Ho.of X} {g : Ho.of y ≅ Ho.of Y} {h : Ho.of z ≅ Ho.of Z}
    (p : TensorSquare i j f.hom g.hom h.hom) :
    TensorSquare j i f.inv g.inv h.inv := by
  unfold TensorSquare at *
  rw [← cancel_mono h.hom, assoc, h.inv_hom_id, comp_id, assoc, p,
    ← assoc, ← DerivedHom.tensor_comp, f.inv_hom_id, g.inv_hom_id, DerivedHom.tensor_id, id_comp]

lemma build (i : x ⊗ y ⟶ z) (j : X ⊗ Y ⟶ Z) [IsIso i] [IsIso j]
    (f : Ho.of x ≅ Ho.of X) (g : Ho.of y ≅ Ho.of Y) :
    TensorSquare i j f.hom g.hom
      (((WeakEq.iso i).isoHo).symm ≪≫ (f ⊗ᵢ g) ≪≫ (WeakEq.iso j).isoHo).hom := by
  unfold TensorSquare
  rw [Iso.trans_hom, Iso.symm_hom, ← (WeakEq.iso i).isoHo_hom,
    Iso.hom_inv_id_assoc]
  rfl

variable {D : Type*} [Category* D] [MonoidalCategory D] [Relative D] [RelativeTensor D]

lemma push {F : C ⥤ D} [F.Monoidal] (p : TensorSquare i j f g h)
    (d : Homotopical F) :
    TensorSquare (μ F x y ≫ F.map i) (μ F X Y ≫ F.map j)
      (d.map f) (d.map g) (d.map h) := by
  have e : DerivedHom.tensor (d.map f) (d.map g) ≫ ho (μ F X Y) =
      ho (μ F x y) ≫ d.map (DerivedHom.tensor f g) :=
    μ_natural d.lift f g
  unfold TensorSquare at *
  rw [ho_comp, ho_comp, assoc, ← d.map_ho, ← d.map_comp, p, d.map_comp, d.map_ho,
    ← assoc, ← e, assoc]

end TensorSquare
end

namespace ComparisonData
open IndexedFiltered

variable {I : Type} (R S : ComparisonData I)

open scoped DG.Ho in
def tensor : ComparisonData I where
  first := R.first ⊗ S.first
  second := R.second ⊗ S.second
  firstComparison :=
    (WeakEq.iso (μ firstGr R.first S.first)).isoHo.symm ≪≫ (R.firstComparison ⊗ᵢ S.firstComparison) ≪≫
      (WeakEq.iso (μ collapse R.second S.second)).isoHo
  grVerticallyAcyclic := R.grVerticallyAcyclic.tensor S.grVerticallyAcyclic

lemma tensor_firstComparison :
    TensorSquare (μ firstGr R.first S.first) (μ collapse R.second S.second)
      R.firstComparison.hom S.firstComparison.hom (R.tensor S).firstComparison.hom :=
  TensorSquare.build _ _ _ _

def unit (I : Type) : ComparisonData I where
  first := 𝟙_ _
  second := 𝟙_ _
  firstComparison :=
    (WeakEq.iso (ε firstGr)).isoHo.symm ≪≫ (WeakEq.iso (ε collapse)).isoHo
  grVerticallyAcyclic := grVerticallyAcyclic_unit

end ComparisonData

section

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

def pairVia (F : C ⥤ D) [F.LaxMonoidal] {x y z : C} (i : x ⊗ y ⟶ z) :
    F.obj x ⊗ F.obj y ⟶ F.obj z :=
  μ F x y ≫ F.map i

lemma pairVia_id (F : C ⥤ D) [F.LaxMonoidal] (x y : C) :
    pairVia F (𝟙 (x⊗y)) = μ F x y := by rw [pairVia,F.map_id,comp_id]

lemma pairVia_comp {E : Type*} [Category* E] [MonoidalCategory E]
    (F : C ⥤ D) [F.LaxMonoidal] (G : D ⥤ E) [G.LaxMonoidal]
    {x y z : C} (i : x ⊗ y ⟶ z) :
    pairVia (F ⋙ G) i = pairVia G (pairVia F i) :=
  (assoc _ _ _).trans (congrArg (_ ≫ ·) (G.map_comp _ _).symm)

lemma TensorSquare.via [Relative D] [RelativeTensor D]
    {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]
    {τ : F ⟶ G} (p : NatTrans.IsMonoidal τ)
    {x y z} (i : x ⊗ y ⟶ z) :
    TensorSquare (pairVia F i) (pairVia G i)
      (ho (τ.app x)) (ho (τ.app y)) (ho (τ.app z)) := by
  unfold TensorSquare pairVia
  rw [DerivedHom.tensor_ho, ← ho_comp, ← ho_comp, assoc, τ.naturality,
    ← assoc, NatTrans.IsMonoidal.tensor (τ := τ), assoc]

end

-- A formal lemma with all functors variable.
namespace TensorSquare

variable {C D E V : Type*}
variable [Category* C] [Category* D] [Category* E] [Category* V]
variable [Relative E] [Relative V]
variable {i : C ⥤ E} {r : D ⥤ E} {b : E ⥤ V}
variable {H : C ⥤ V} {F B : D ⥤ V}

structure Link
    (d : Homotopical b) (p : H ⟶ i ⋙ b) (q : F ⟶ r ⋙ b) (s : F ⟶ B)
    {x : C} {y : D}
    (g : Ho.of (i.obj x) ≅ Ho.of (r.obj y))
    (h : DerivedHom (B.obj y) (H.obj x)) : Prop where
  sourceWeakEq : WeakEq (p.app x)
  targetWeakEq : WeakEq (s.app y)
  eqn : h = targetWeakEq.isoHo.inv ≫ ho (q.app y) ≫
    (d.lift.mapIso g).inv ≫ sourceWeakEq.isoHo.inv

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
variable [MonoidalCategory V] [RelativeTensor E] [RelativeTensor V]
variable [i.LaxMonoidal] [r.LaxMonoidal] [b.Monoidal]
variable [H.LaxMonoidal] [F.LaxMonoidal] [B.LaxMonoidal]
variable {d : Homotopical b} {p : H ⟶ i ⋙ b} {q : F ⟶ r ⋙ b} {s : F ⟶ B}
variable {x u v : C} {y z w : D}
variable {g : Ho.of (i.obj x) ≅ Ho.of (r.obj y)}
variable {g' : Ho.of (i.obj u) ≅ Ho.of (r.obj z)}
variable {g'' : Ho.of (i.obj v) ≅ Ho.of (r.obj w)}
variable {h : DerivedHom (B.obj y) (H.obj x)} {h' : DerivedHom (B.obj z) (H.obj u)}
variable {h'' : DerivedHom (B.obj w) (H.obj v)}

lemma link (hp : NatTrans.IsMonoidal p)
    (hq : NatTrans.IsMonoidal q) (hs : NatTrans.IsMonoidal s)
    (l : Link d p q s g h)
    (l' : Link d p q s g' h')
    (l'' : Link d p q s g'' h'')
    {j : x ⊗ u ⟶ v} {k : y ⊗ z ⟶ w}
    (hg : TensorSquare (pairVia i j) (pairVia r k) g.hom g'.hom g''.hom) :
    TensorSquare (pairVia B k) (pairVia H j) h h' h'' := by
  rw [l.eqn, l'.eqn, l''.eqn]
  have a : TensorSquare (pairVia F k) (pairVia B k)
      l.targetWeakEq.isoHo.hom l'.targetWeakEq.isoHo.hom l''.targetWeakEq.isoHo.hom := via hs _
  have c : TensorSquare (pairVia H j) (pairVia (i ⋙ b) j)
      l.sourceWeakEq.isoHo.hom l'.sourceWeakEq.isoHo.hom l''.sourceWeakEq.isoHo.hom := via hp _
  have e : TensorSquare (pairVia (i ⋙ b) j) (pairVia (r ⋙ b) k)
      (d.lift.mapIso g).hom (d.lift.mapIso g').hom (d.lift.mapIso g'').hom := by
    rw [pairVia_comp, pairVia_comp]
    exact hg.push d
  exact a.reverse.comp ((via hq _).comp (e.reverse.comp c.reverse))

end TensorSquare

namespace ComparisonData
open IndexedFiltered

variable {I : Type} {R S T : ComparisonData I}

lemma tensorCompatibility (R : ComparisonData I) :
    TensorSquare.Link homotopical_weightZero (leadZero firstShift) zeroToCollapse
      (leadZero secondShift)
      R.firstComparison R.zeroPieceIso.hom :=
  ⟨@WeakEq.iso _ _ _ _ _ _ (iso_leadZero firstShift (by decide) R.first),
   @WeakEq.iso _ _ _ _ _ _ (iso_leadZero secondShift (by decide) R.second), rfl⟩

def TensorCompatible (R S T : ComparisonData I) (j : R.first ⊗ S.first ⟶ T.first) (k : R.second ⊗ S.second ⟶ T.second) : Prop :=
  TensorSquare (pairVia firstGr j) (pairVia collapse k) R.firstComparison.hom S.firstComparison.hom
    T.firstComparison.hom

lemma TensorCompatible.zeroPieceIso {j k} (h : TensorCompatible R S T j k) :
    TensorSquare (pairVia (secondGr ⋙ weightZero) k) (pairVia zeroPiece j)
      R.zeroPieceIso.hom S.zeroPieceIso.hom T.zeroPieceIso.hom :=
  TensorSquare.link (leadZero_isMonoidal firstShift) zeroToCollapse_isMonoidal
    (leadZero_isMonoidal secondShift) R.tensorCompatibility S.tensorCompatibility
      T.tensorCompatibility h

lemma TensorCompatible.compare {j k} (h : TensorCompatible R S T j k) :
    TensorSquare (pairVia (secondGr ⋙ weightZero) k) (pairVia total j)
      R.compare S.compare T.compare :=
  h.zeroPieceIso.comp (TensorSquare.via zeroPiece_isMonoidal j)

lemma TensorCompatible.algebraComparison_comp {R S T : ComparisonData Unit} {j k}
    (h : TensorCompatible R S T j k) :
    TensorSquare (pairVia ((secondGr ⋙ weightZero) ⋙ IndexedDG.endAlgebra) k)
      (pairVia PointedCat.total j)
      R.algebraComparison S.algebraComparison T.algebraComparison := by
  change TensorSquare _ (pairVia (total ⋙ IndexedDG.endAlgebra) j) _ _ _
  rw [pairVia_comp, pairVia_comp total]
  exact h.compare.push IndexedDG.homotopical_endAlgebra

lemma compatible_tensor (R S : ComparisonData I) :
    TensorCompatible R S (R.tensor S) (𝟙 _) (𝟙 _) := by
  unfold TensorCompatible
  rw [pairVia_id, pairVia_id]
  exact tensor_firstComparison R S

end ComparisonData

private lemma pairVia_assoc {C D E V : Type*}
    [Category* C] [Category* D] [Category* E] [Category* V]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory V]
    (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ V)
    [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal] {x y z} (j : x ⊗ y ⟶ z) :
    pairVia (F ⋙ G ⋙ H) j = pairVia ((F ⋙ G) ⋙ H) j :=
  (pairVia_comp ..).trans ((pairVia_comp ..).trans
    ((congrArg _ (pairVia_comp F G j).symm).trans (pairVia_comp ..).symm))

namespace ComparisonData
open IndexedFiltered

lemma TensorCompatible.algebraComparison {R S T : ComparisonData Unit} {j k}
    (h : TensorCompatible R S T j k) :
    TensorSquare (pairVia (secondGr ⋙ PointedCat.weightZero) k) (pairVia PointedCat.total j)
      R.algebraComparison S.algebraComparison T.algebraComparison := by
  change TensorSquare (pairVia (secondGr ⋙ weightZero ⋙ IndexedDG.endAlgebra) k) _ _ _ _
  rw [pairVia_assoc]
  exact h.algebraComparison_comp

lemma tensor_algebraComparison (R S : ComparisonData Unit) :
    ho (μ (secondGr ⋙ PointedCat.weightZero) R.second S.second) ≫ (R.tensor S).algebraComparison =
      DerivedHom.tensor R.algebraComparison S.algebraComparison ≫ ho (μ PointedCat.total R.first S.first) := by
  have e := (R.compatible_tensor S).algebraComparison
  rw [pairVia_id, pairVia_id] at e
  exact e

end ComparisonData

lemma dm_unit_unique {A : BigradedDG.Morita.DGAlgebra}
    (f g : DerivedHom (𝟙_ BigradedDG.Morita.DGAlgebra) A) :
    f = g := by
  have u {X : BigradedDG.Morita.DGAlgebra} (a b : 𝟙_ BigradedDG.Morita.DGAlgebra ⟶ X) : a = b :=
    BigradedDG.Morita.DGAlgebra.asCategory.map_injective (DGCat.unit_ext rfl)
  let s : ∀ X, 𝟙_ BigradedDG.Morita.DGAlgebra ⟶ X := fun X => X.scalar ()
  have n {x y : BigradedDG.Morita.DGAlgebra} (f : DerivedHom x y) :=
    Ho.naturality ((const _).obj (Ho.of (𝟙_ BigradedDG.Morita.DGAlgebra))) (𝟭 _)
    (fun X => ho (s X)) (by
      intro X Y h
      change 𝟙 _ ≫ _ = _ ≫ ho h
      rw [id_comp, ← ho_comp]
      exact congrArg ho (u ..)) f
  have a : ho (s _) ≫ f = ho (s _) ≫ g := (n f).symm.trans (n g)
  rw [u (s _) (𝟙 _), ho_id, id_comp, id_comp] at a
  exact a

end

end OAI.CategoryTheory.FilteredDG
