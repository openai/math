module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.SceneCart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene.SceneFunc

/-!
Calculation of functions after product with affine P.

First for realized tests, using base change of tests along
flat extensions of scalars (i.e. tensoring with a k-algebra).
Expand according to a basis of that algebra; expansion works
on arbitrary tight objects by doing so on all test points,
with only finitely many nonzero coordinates by finite detection.
This gives the needed stability of affinization under products.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function Opposite Limits
variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {D : Display k}

namespace Scene

variable (S : Scene D C) [IsSite D]
variable {X Y Z : D.Test} {A B : C} {P Q U V : Aff k}

open scoped TensorProduct

lemma boxSq (P Q : Aff k) :
    IsPullback Box.fst Box.snd (dot_terminal.from P) (dot_terminal.from Q) := by
  refine .mk' (dot_terminal.hom_ext _ _) ?_ ?_
  · intro U a b h h'
    apply Quiver.Hom.unop_inj
    apply ConcreteCategory.ext
    apply Algebra.TensorProduct.ext
    · exact congrArg (fun p : U ⟶ P => coeff p) h
    · exact congrArg (fun p : U ⟶ Q => coeff p) h'
  · intro U a b _
    refine ⟨(CommAlgCat.ofHom (Algebra.TensorProduct.lift (coeff a) (coeff b)
      (fun _ _ => .all _ _))).op, ?_, ?_⟩
    · apply Quiver.Hom.unop_inj; ext x
      change Algebra.TensorProduct.lift (coeff a) (coeff b) (fun _ _ => .all _ _) (x ⊗ₜ[k] 1) = _
      rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
    · apply Quiver.Hom.unop_inj; ext x
      change Algebra.TensorProduct.lift (coeff a) (coeff b) (fun _ _ => .all _ _) (1 ⊗ₜ[k] x) = _
      rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]

lemma flat_dot (P : Aff k) : IsFlatMap (dot_terminal.from P) := by
  change (algebraMap k P.unop).Flat
  rw [RingHom.flat_algebraMap_iff]
  infer_instance

variable [HasBinaryProducts C]

lemma aff_prod (P Q : Aff k) : Box.ok S.aff P Q :=
  prod_iso (S.aff_sq (boxSq ..)) (S.aff_terminal dot_terminal)

/-- Realize the product of a test and an affine by a test. -/
lemma test_prod (X : D.Test) (P : Aff k) :
    ∃ (y : D.Obj (Box.prod X.base P))
      (u : S.obj ⟨_,y⟩ ⟶ S.obj X ⨯ S.aff.obj P),
      IsIso u ∧ S.read (u ≫ prod.fst) = Box.fst ∧
        S.read (Y := S.low P) (u ≫ prod.snd) = Box.snd := by
  have s := boxSq X.base P
  obtain ⟨y,p,hp,h⟩ := IsSite.hasLift X _ ((flat_dot P).baseChange s)
  refine ⟨y,prod.lift (S.map p) (S.emit Box.snd),?_,?_,?_⟩
  · have sq := S.cart hp
    erw [h] at sq
    have v := sq.paste_vert (S.aff_sq s)
    rw [← S.port_emit]
    exact prod_iso v (S.aff_terminal dot_terminal)
  · rw [prod.lift_fst,S.read_map,h]
  · erw [prod.lift_snd,S.read_emit]

variable {I : Type} (b : Module.Basis I k P.unop)

/-- Functions on a product from a finite family of coefficients. -/
def unfoldBox (z : I →₀ S.Func A) : S.Func (A ⨯ S.aff.obj P) :=
  z.sum fun i x => S.comap prod.fst x * S.sendFunc prod.snd (b i)

lemma unfold_nat (f : A ⟶ B) (z : I →₀ S.Func B) :
    S.unfoldBox b (z.mapRange (S.comap f) (map_zero _)) =
      S.comap (prod.map f (𝟙 _)) (S.unfoldBox b z) := by
  unfold unfoldBox
  rw [Finsupp.sum_mapRange_index (by simp)]
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  rw [map_mul,← S.comap_comp,← S.comap_comp,prod.map_fst]
  rw [← AlgHom.comp_apply,← S.send_pre,prod.map_snd,Category.comp_id]

omit [HasBinaryProducts C] in
lemma at_bij (u : S.obj X ⟶ A) [IsIso u] : Bijective (S.atPt u) := by
  have hc : Bijective (S.comap u) :=
    bijective_iff_has_inverse.mpr ⟨S.comap (inv u),
      fun x => by rw [← S.comap_comp,IsIso.inv_hom_id,S.comap_id],
      fun x => by rw [← S.comap_comp,IsIso.hom_inv_id,S.comap_id]⟩
  apply (Bijective.of_comp_iff' (S.lift_bij X) _).mp
  rw [show S.liftFunc X ∘ S.atPt u = S.comap u from funext fun _ => (S.comap_test ..).symm]
  exact hc

lemma unfold_test (X) : Bijective (S.unfoldBox (A := S.obj X) b) := by
  obtain ⟨y,u,_,hu,hv⟩ := S.test_prod X P
  let d := Finsupp.mapRange (α := I) (S.liftFunc X) (map_zero _)
  have hd : Bijective d :=
    ⟨Finsupp.mapRange_injective _ _ (S.lift_bij X).1,
     Finsupp.mapRange_surjective _ _ (S.lift_bij X).2⟩
  apply (Bijective.of_comp_iff _ hd).mp
  apply (Bijective.of_comp_iff' (S.at_bij u) _).mp
  convert (b.baseChange X.base.unop).repr.symm.bijective using 1
  ext z : 1
  dsimp only [Function.comp,d,unfoldBox]
  rewrite [Module.Basis.repr_symm_apply,Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp)]
  unfold Finsupp.sum
  rewrite [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rewrite [map_mul,S.at_comap,S.at_lift,S.at_send,hu,hv,Module.Basis.baseChange_apply]
  rewrite [Algebra.smul_def]
  rfl

lemma unfold_inj : Injective (S.unfoldBox (A := A) b) := by
  intro x y h
  ext i : 1
  apply S.at_ext
  intro X f
  apply (S.lift_bij X).1
  rw [← S.comap_test, ← S.comap_test]
  have e := congrArg (S.comap (prod.map f (𝟙 _))) h
  rw [← unfold_nat, ← unfold_nat] at e
  exact DFunLike.congr_fun ((S.unfold_test b X).1 e) i

lemma box_ext {x y : S.Func (A ⨯ S.aff.obj P)}
    (h : ∀ {X} (f : S.obj X ⟶ A),
      S.comap (prod.map f (𝟙 _)) x = S.comap (prod.map f (𝟙 _)) y) : x = y := by
  apply S.at_ext
  intro X u
  have e := congrArg (S.atPt (prod.lift (𝟙 _) (u ≫ prod.snd))) (h (u ≫ prod.fst))
  have w : prod.lift (u ≫ prod.fst) (u ≫ prod.snd) = u :=
    prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..)
  simpa [S.at_comap,w] using e

lemma unfold_bij (h : Tight A) : Bijective (S.unfoldBox (A := A) b) := by
  refine ⟨S.unfold_inj b, fun x => ?_⟩
  choose z hz using fun X (f : S.obj X ⟶ A) =>
    (S.unfold_test b X).2 (S.comap (prod.map f (𝟙 _)) x)
  have nat {X Y} (u : S.obj Y ⟶ S.obj X) (f : S.obj X ⟶ A) (i : I) :
      z Y (u ≫ f) i = S.comap u (z X f i) := by
    have e : z Y (u ≫ f) = (z X f).mapRange (S.comap u) (map_zero _) :=
      (S.unfold_test b Y).1 (by rw [unfold_nat,hz,hz,← S.comap_comp]; simp)
    exact DFunLike.congr_fun e i
  let c (i : I) : S.Func A := ⟨fun X f => S.atPt (𝟙 _) (z X f i), by
    intro X Y u g
    dsimp only
    rw [nat,S.at_comap,← S.at_comp,Category.id_comp,Category.comp_id]⟩
  have cp {X} (f : S.obj X ⟶ A) (i) :
      S.atPt f (c i) = S.atPt (𝟙 _) (z X f i) := rfl

  obtain ⟨n,Y,p,hp⟩ := S.finite_detect h
  have fin : (support c).Finite := by
    refine (Set.finite_iUnion (fun j => (z _ (p j)).support.finite_toSet)).subset ?_
    intro i hi
    by_contra! hn
    refine hi (hp fun j => ?_)
    have : z _ (p j) i = 0 :=
      Finsupp.notMem_support_iff.mp (fun h => hn (Set.mem_iUnion_of_mem j h))
    rw [cp,this,map_zero,map_zero]
  refine ⟨Finsupp.ofSupportFinite c fin, S.box_ext (fun {X} f => ?_)⟩
  rw [← unfold_nat,← hz]
  congr 1
  ext i : 1
  change S.comap f (c i) = _
  rw [S.comap_test,cp,S.lift_val]

lemma box_bij (hA : Tight A) (hB : Tight B)
    (f : A ⟶ B) (h : Bijective (S.comap f)) (Q) :
    Bijective (S.comap (prod.map f (𝟙 (S.aff.obj Q)))) := by
  let b := Module.Free.chooseBasis k Q.unop
  apply (Bijective.of_comp_iff _ (S.unfold_bij b hB)).mp
  change Bijective (fun z => S.comap (prod.map f (𝟙 _)) (S.unfoldBox b z))
  simp only [← S.unfold_nat]
  exact (S.unfold_bij b hA).comp
    ⟨Finsupp.mapRange_injective _ _ h.1,Finsupp.mapRange_surjective _ _ h.2⟩

lemma envelope (A : C) (h : Tight A) :
    ∃ Q, ∃ g : A ⟶ S.aff.obj Q, Envelope S.aff g := by
  obtain ⟨Q,g,hg⟩ := S.affinize h
  exact ⟨_,g,S.orth _ hg,fun P => S.orth _ (S.box_bij h (S.tight (S.low Q)) g hg P)⟩

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
