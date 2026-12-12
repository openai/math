import OAI.CategoryTheory.GroupoidCoefficients.ShuffleWords

/-!
Deconcatenation of words gives the coproduct on the graded shuffle algebra.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct
open _root_.CategoryTheory

open OAI.RepresentationTheory.Graded OAI.Algebra.BigradedComplex SuperAlgebra

variable {U V W : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (L : Grading ℂ U) (M : Grading ℂ V) (N : Grading ℂ W)

namespace Shuffle

def cons : U →ₗ[ℂ] shuffle L →ₗ[ℂ] shuffle L := Raw.put L

@[elab_as_elim]
theorem induction (x : shuffle L) {P : shuffle L → Prop}
    (one : P 1)
    (cons : ∀ u x, P x → P (cons L u x))
    (smul : ∀ (c : ℂ) x, P x → P (c • x))
    (add : ∀ x y, P x → P y → P (x+y)) : P x :=
  Raw.induction L x one cons smul add

def fold (v : V) (f : U →ₗ[ℂ] V →ₗ[ℂ] V) : shuffle L →ₗ[ℂ] V :=
  Raw.fold L v f

theorem fold_one (v : V) (f) : fold L v f 1 = v :=
  Raw.fold_one ..

theorem fold_cons (v : V) (f) (u x) :
    fold L v f (cons L u x) = f u (fold L v f x) :=
  Raw.fold_put ..

def letter : U →ₗ[ℂ] shuffle L := (cons L).flip 1

theorem cons_one (u) : cons L u 1 = letter L u := rfl

def word : List U → shuffle L
  | [] => 1
  | u::p => cons L u (word p)

theorem word_nil : word L [] = 1 := rfl

theorem word_cons (u p) : word L (u::p) = cons L u (word L p) := rfl

theorem degree_cons : Graded₂ L (shuffle L).L (shuffle L).L (cons L) :=
  Raw.degree_put _

theorem scale_cons (z u x) :
    scale (shuffle L).L z (cons L u x) =
      cons L (scale L z u) (scale (shuffle L).L z x) :=
  graded₂_iff.mp (degree_cons L) z u x

theorem degree_letter : OAI.RepresentationTheory.Graded.PreservesDegree L (shuffle L).L (letter L) := by
  intro i u hu
  simpa only [cons_one, add_zero] using degree_cons L hu (shuffle L).gra.unit

theorem cons_mul_cons {v : U} {i} (hv : v ∈ L.component i) (u x y) :
    cons L u x * cons L v y =
      cons L u (x * cons L v y) +
      cons L v (scale (shuffle L).L (signElement i) (cons L u x) * y) :=
  Raw.shuffleMul_put_put L hv u x y

def aug : shuffle L ⟶ base :=
  ofMaps (.ofLinearMap (Raw.ε₀ L) (Raw.ε₀_one _) (Raw.ε₀_shuffleMul _)) (Raw.degree_ε₀ L)

theorem aug_cons (u x) : aug L (cons L u x) = 0 := Raw.ε₀_put L u x

theorem aug_letter (u) : aug L (letter L u) = 0 := aug_cons L u 1

attribute [scoped simp] fold_one fold_cons word_nil word_cons aug_cons aug_letter

def map (f : U →ₗ[ℂ] V) (hf : PreservesParity L M f) : shuffle L ⟶ shuffle M where
  alg := .ofLinearMap (Raw.act L M f) (Raw.act_one ..) (Raw.act_shuffleMul L M hf)
  even := Raw.even_act L M hf

theorem map_id :
    map L L .id (PreservesParity.id _) = 𝟙 _ := SuperAlgebra.Hom.ext (Raw.act_id L)

section
variable (f : U →ₗ[ℂ] V) (hf : PreservesParity L M f)

theorem aug_map (x) :
    aug M (map L M f hf x) = aug L x := Raw.ε₀_act L M f x

theorem map_aug : map L M f hf ≫ aug M = aug L :=
  SuperAlgebra.Hom.ext (aug_map L M f hf)

theorem map_cons (u x) :
    map L M f hf (cons L u x) = cons M (f u) (map L M f hf x) :=
  Raw.act_put L M f u x

theorem map_letter (u) :
    map L M f hf (letter L u) = letter M (f u) := by
  rw [← cons_one, map_cons, map_one, cons_one]

theorem map_word (p) :
    map L M f hf (word L p) = word M (p.map f) := by
  induction p <;> simp [*, map_cons]

theorem map_comp (g : V →ₗ[ℂ] W) (hg : PreservesParity M N g) :
    map L N (g ∘ₗ f) (hg.comp hf) = map L M f hf ≫ map M N g hg :=
  SuperAlgebra.Hom.ext (Raw.act_comp L M N g f)

end

theorem map_congr {f f' : U →ₗ[ℂ] V} {hf hf'} (e : ∀ x, f x = f' x) :
    map L M f hf = map L M f' hf' := by
  have := LinearMap.ext e; subst f'; rfl

theorem poly_map {X : Type} {O : RepresentationTheory.Algebraic.CoordinateRing X}
    (f : X → U →ₗ[ℂ] V)
    (hf : ∀ x, PreservesParity L M (f x)) (h : ∀ u, RepresentationTheory.Algebraic.IsPolynomial O
        (fun x => f x u)) (s : shuffle L) :
    RepresentationTheory.Algebraic.IsPolynomial O (fun x => map L M (f x) (hf x) s) :=
  Raw.poly_act L M f h s

theorem auto_eq_map (z) : (shuffle L).auto z =
    map L L (scale L z) (.of_graded (scale_graded ..)) :=
  SuperAlgebra.Hom.ext fun x => by
    have := DFunLike.congr_fun (Raw.scale_act L z) x
    exact this

attribute [scoped simp] map_id aug_map map_aug map_cons map_letter map_word

def decomposeWord : shuffle L →ₗ[ℂ] U ⊗[ℂ] shuffle L :=
  Raw.branch L 0 (TensorProduct.mk ℂ U (shuffle L))

theorem decomposeWord_one : decomposeWord L 1 = 0 := Raw.branch_one ..

theorem decomposeWord_cons (u x) : decomposeWord L (cons L u x) = u ⊗ₜ[ℂ] x :=
  Raw.branch_put ..

def prepend : U ⊗[ℂ] shuffle L →ₗ[ℂ] shuffle L := TensorProduct.lift (cons L)

theorem prepend_tmul (u x) : prepend L (u ⊗ₜ[ℂ] x) = cons L u x := rfl

theorem decomposeWord_prepend (t) : decomposeWord L (prepend L t) = t := by
  induction t <;> simp [*, prepend_tmul, decomposeWord_cons]

theorem aug_prepend (t) : aug L (prepend L t) = 0 := by
  induction t <;> simp [*, prepend_tmul]

attribute [scoped simp] decomposeWord_one decomposeWord_cons decomposeWord_prepend aug_prepend

/-- Project to length one. -/
def coeff : shuffle L →ₗ[ℂ] U :=
  Raw.branch L 0 ((LinearMap.lsmul ℂ U).comp (aug L).lin).flip

theorem coeff_one : coeff L 1 = 0 := Raw.branch_one ..

theorem coeff_cons (u x) :
    coeff L (cons L u x) = aug L x • u := Raw.branch_put ..

theorem coeff_letter (u) : coeff L (letter L u) = u := by
  rw [← cons_one, coeff_cons, map_one, one_smul]

theorem coeff_map (f : U →ₗ[ℂ] V) (hf : PreservesParity L M f) (x) :
    coeff M (map L M f hf x) = f (coeff L x) := by
  induction x using induction L <;> simp [*, coeff_one, coeff_cons]

theorem degree_coeff : OAI.RepresentationTheory.Graded.PreservesDegree (shuffle L).L L (coeff L) := by
  refine graded_iff.mpr fun z x => ?_
  rw [← auto_apply, auto_eq_map, coeff_map]

theorem coeff_mul (x y : shuffle L) :
    coeff L (x*y) = aug L x • coeff L y + aug L y • coeff L x := by
  induction x using induction L with
  | one => simp [coeff_one]
  | add =>
    simp only [add_mul, map_add, *, add_smul, smul_add]
    abel
  | smul _ _ ih =>
    rw [smul_mul_assoc, map_smul, map_smul, map_smul, ih,
      smul_add, smul_assoc, smul_comm _ (aug L y)]
  | cons u x ih =>
    clear ih
    rw [aug_cons, zero_smul, zero_add]
    induction y using induction L with
    | one => simp
    | add => simp [*, mul_add, add_smul]
    | smul _ _ ih =>
      rw [mul_smul_comm, map_smul, map_smul, ih, smul_assoc]
    | cons v y _ =>
      rw [aug_cons, zero_smul]
      induction v using L.induction with
      | A => simp [*, mul_add]
      | H i v hv =>
        rw [cons_mul_cons L hv, scale_cons]
        simp [coeff_cons]

attribute [scoped simp] coeff_one coeff_cons coeff_letter coeff_map

def onLeft {A B C : SuperAlgebra} :
    (A →ₗ[ℂ] C) →ₗ[ℂ] signedTensor A B →ₗ[ℂ] signedTensor C B :=
  LinearMap.rTensorHom B

theorem onLeft_tmul {A B C : SuperAlgebra} (f : A →ₗ[ℂ] C) (x : A) (y : B) :
    onLeft f (tmul A B x y) = tmul C B (f x) y := rfl

namespace Split

abbrev P := signedTensor (shuffle L) (shuffle L)

local notation "S" => shuffle L

def augmentLeft : P L ⟶ S := pair (aug L ≫ (shuffle L).scalar) (𝟙 S)

theorem augmentLeft_tmul (x y : S) : augmentLeft L (tmul _ _ x y) = aug L x • y := by
  rw [augmentLeft, SuperAlgebra.pair_tmul, comp_apply, scalar_apply, Algebra.smul_def, id_apply]

theorem augmentLeft_re (x) : augmentLeft L (right S S x) = x :=
  pair_right ..

theorem augmentLeft_onLeft_cons (u : U) (t : P L) :
    augmentLeft L (onLeft (cons L u) t) = 0 := by
  induction t using signedTensor_induction <;> simp [*, onLeft_tmul, augmentLeft_tmul]

private def appendHead : U →ₗ[ℂ] P L →ₗ[ℂ] P L :=
  LinearMap.llcomp ℂ (P L) S (P L) (right S S).lin ∘ₗ
    (augmentLeft L).lin.lcomp ℂ S ∘ₗ cons L + onLeft ∘ₗ cons L

private theorem appendHead_apply (u) (t) :
    appendHead L u t =
      right S S (cons L u (augmentLeft L t)) + onLeft (cons L u) t := rfl

def deconcatenate : S →ₗ[ℂ] P L := fold L 1 (appendHead L)

theorem deconcatenate_one : deconcatenate L 1 = 1 := fold_one ..

theorem augmentLeft_deconcatenate (x) : augmentLeft L (deconcatenate L x) = x := by
  unfold deconcatenate
  induction x using induction L with
  | one => simp
  | add => simp [*]
  | smul => simp [*]
  | cons _ _ ih =>
    rw [fold_cons, appendHead_apply, map_add, augmentLeft_re, augmentLeft_onLeft_cons, add_zero, ih]

theorem deconcatenate_cons (u x) :
    deconcatenate L (cons L u x) =
      right S S (cons L u x) + onLeft (cons L u) (deconcatenate L x) := by
  have : deconcatenate L (cons L u x) = appendHead L u (deconcatenate L x) := fold_cons ..
  rw [this, appendHead_apply, augmentLeft_deconcatenate]

theorem degree_deconcatenate : OAI.RepresentationTheory.Graded.PreservesDegree (shuffle L).L (P L).L (deconcatenate L) := by
  refine graded_iff.mpr fun z x => ?_
  have h (u) (t : P L) :
      scale (P L).L z (onLeft (cons L u) t) =
        onLeft (cons L (scale L z u)) (scale (P L).L z t) := by
    induction t using signedTensor_induction <;>
      simp [*, onLeft_tmul, SuperAlgebra.scale_tmul, scale_cons]
  induction x using induction L with
  | one => rw [(shuffle L).gra.scale_unit, deconcatenate_one, (P L).gra.scale_unit]
  | add => simp [*]
  | smul => simp [*]
  | cons _ _ ih =>
    rw [deconcatenate_cons, scale_cons, deconcatenate_cons, ih, map_add,
        ← (regular_right _ _).scale,
      scale_cons, h]

/-! Check multiplicativity by the same cut method, now on the left factor. -/

private abbrev contractFirst (a : Raw.Letter L) : S →ₗ[ℂ] S :=
  Raw.contract L (Raw.coordinate L a)

private theorem contractFirst_one (a) : contractFirst L a 1 = 0 := Raw.contract_one ..

private theorem contractFirst_cons (a) (u x) :
    contractFirst L a (cons L u x) = Raw.coordinate L a u • x :=
  Raw.contract_put ..

private theorem contractFirst_mul (a) (x y : S) :
    contractFirst L a (x*y) =
      contractFirst L a x * y + scale (shuffle L).L (signElement a.wt) x * contractFirst L a y :=
  Raw.contract_shuffleMul L (Raw.homogeneousDual_coordinate L a) x y

private theorem contractFirst_scale (a) (z) (x : S) :
    contractFirst L a (scale (shuffle L).L z x) =
      character z a.wt • scale (shuffle L).L z (contractFirst L a x) :=
  Raw.contract_scale ..

private theorem contractFirst_re (a x) :
    onLeft (contractFirst L a) (right S S x) = 0 := by
  rw [right_apply, onLeft_tmul, contractFirst_one, map_zero, LinearMap.zero_apply]

private theorem contractFirst_deconcatenate (a x) :
    onLeft (contractFirst L a) (deconcatenate L x) = deconcatenate L (contractFirst L a x) := by
  induction x using induction L with
  | one =>
    rw [contractFirst_one, map_zero, deconcatenate_one]
    exact map_one (right S S) ▸ contractFirst_re L a 1
  | add => simp [*]
  | smul => simp [*]
  | cons u x _ =>
    rw [deconcatenate_cons, map_add, contractFirst_re, zero_add, contractFirst_cons, map_smul]
    generalize deconcatenate L x = t
    induction t using signedTensor_induction <;> simp [*, smul_add, onLeft_tmul, contractFirst_cons]

private theorem contractFirst_signedTensor_mul (a) (s t : P L) :
    onLeft (contractFirst L a) (s*t) =
      onLeft (contractFirst L a) s * t +
        scale (P L).L (signElement a.wt) s * onLeft (contractFirst L a) t := by
  induction s using signedTensor_induction with
  | zero => simp
  | add =>
    simp only [add_mul, map_add, *]
    abel
  | tmul x y =>
    induction y using (shuffle L).L.induction with
    | A =>
      simp only [map_add, add_mul, *]
      abel
    | H i y hy =>
      induction t using signedTensor_induction with
      | zero => simp
      | add =>
        simp only [mul_add, map_add, *]
        abel
      | tmul =>
        rw [tmul_mul hy, onLeft_tmul, contractFirst_mul, onLeft_tmul, tmul_mul hy, onLeft_tmul,
          SuperAlgebra.scale_tmul, tmul_mul (scale_graded _ _ hy),
          contractFirst_scale, character_signElement, BigradedDG.koszulSign_comm i, scale_signElement hy,
          smul_mul_assoc, mul_smul_comm]
        simp

private def evaluateFirst (p : List (Raw.Letter L)) : P L →ₗ[ℂ] S :=
  TensorProduct.lift ((LinearMap.lsmul ℂ S).comp (Raw.coeff L p))

private theorem evaluateFirst_tmul (p) (x y : S) :
    evaluateFirst L p (tmul S S x y) = Raw.coeff L p x • y := rfl

private theorem evaluateFirst_nil (t) : evaluateFirst L [] t = augmentLeft L t := by
  induction t using signedTensor_induction with
  | zero => simp
  | add => simp [*]
  | tmul => rw [evaluateFirst_tmul, augmentLeft_tmul]; rfl

private theorem evaluateFirst_cons (a p t) :
    evaluateFirst L (a::p) t = evaluateFirst L p (onLeft (contractFirst L a) t) := by
  induction t using signedTensor_induction with
  | zero => simp
  | add => simp [*]
  | tmul x y => erw [evaluateFirst_tmul, onLeft_tmul (contractFirst L a) x y, evaluateFirst_tmul, Raw.coeff_cons]; rfl

private theorem coordinateClass_induction (x : S) {G : S → Prop}
    (ofCoordinateClass : ∀ p, G (Raw.coordinateClass L p))
    (smul : ∀ (c : ℂ) x, G x → G (c • x))
    (add : ∀ x y, G x → G y → G (x+y)) : G x :=
  Raw.coordinateClass_induction L x ofCoordinateClass smul add

private theorem expanded (t : P L) :
    ∃ J : Finset (List (Raw.Letter L)), ∀ K, J ⊆ K →
      ∑ p ∈ K, tmul S S (Raw.coordinateClass L p) (evaluateFirst L p t) = t := by
  induction t using signedTensor_induction with
  | zero => exact ⟨∅, by simp⟩
  | add _ _ h h' =>
    obtain ⟨I, h⟩ := h; obtain ⟨J, h'⟩ := h'
    refine ⟨I ∪ J, ?_⟩
    intro K hk
    obtain ⟨a, b⟩ := Finset.union_subset_iff.mp hk
    simp only [map_add, Finset.sum_add_distrib, h K a, h' K b]
  | tmul x y =>
    induction x using coordinateClass_induction L with
    | ofCoordinateClass p =>
      refine ⟨{p}, ?_⟩
      intro K hk
      rw [Finset.sum_eq_single_of_mem p (hk (Finset.mem_singleton_self _))]
      · erw [evaluateFirst_tmul, Raw.coeff_coordinateClass, ite_eq_left rfl, one_smul]
      · intro q _ hn
        erw [evaluateFirst_tmul, Raw.coeff_coordinateClass, ite_eq_right (Ne.symm hn), zero_smul,
            map_zero]
    | add _ _ h h' =>
      obtain ⟨I, h⟩ := h; obtain ⟨J, h'⟩ := h'
      refine ⟨I ∪ J, ?_⟩
      intro K hk
      obtain ⟨a, b⟩ := Finset.union_subset_iff.mp hk
      simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib, h K a, h' K b]
    | smul _ _ h =>
      obtain ⟨I, h⟩ := h
      refine ⟨I, ?_⟩
      intro K hk
      simp only [map_smul, LinearMap.smul_apply, ← Finset.smul_sum, h K hk]

private theorem evaluateFirst_ext {s t : P L} (h : ∀ p, evaluateFirst L p s = evaluateFirst L p t) :
    s = t := by
  obtain ⟨J, e⟩ := expanded L (s-t)
  apply sub_eq_zero.mp
  rw [← e J (by exact fun _ hp => hp)]
  simp [h]

theorem deconcatenate_mul (x y : S) :
    deconcatenate L (x*y) = deconcatenate L x * deconcatenate L y := by
  apply evaluateFirst_ext
  intro p
  induction p generalizing x y with
  | nil =>
    simp only [evaluateFirst_nil, map_mul, augmentLeft_deconcatenate]
  | cons a p ih =>
    rw [evaluateFirst_cons L a, evaluateFirst_cons L a, contractFirst_deconcatenate,
        contractFirst_mul, contractFirst_signedTensor_mul,
      contractFirst_deconcatenate, contractFirst_deconcatenate, map_add, map_add, map_add, ih, ih, (degree_deconcatenate L).scale]

end Split

def comul : shuffle L ⟶ signedTensor (shuffle L) (shuffle L) :=
  ofMaps (.ofLinearMap (Split.deconcatenate L) (Split.deconcatenate_one L)
      (Split.deconcatenate_mul L))
    (Split.degree_deconcatenate L)

theorem comul_cons (u x) :
    comul L (cons L u x) =
      right _ _ (cons L u x) + onLeft (cons L u) (comul L x) :=
  Split.deconcatenate_cons L u x

theorem comul_letter (u) :
    comul L (letter L u) =
      right _ _ (letter L u) + left _ _ (letter L u) := by
  rw [← cons_one, comul_cons, map_one (comul L)]
  rfl

theorem map_comul (f : U →ₗ[ℂ] V) (hf : PreservesParity L M f) :
    map L M f hf ≫ comul M =
      comul L ≫ signedTensorMap (map L M f hf) (map L M f hf) := by
  apply SuperAlgebra.Hom.ext
  intro x
  rw [comp_apply, comp_apply]
  induction x using induction L with
  | one => simp
  | add => simp [*]
  | smul => simp [*]
  | cons u x ih =>
    rw [map_cons, comul_cons, comul_cons, map_add,
      right_apply, right_apply, signedTensorMap_tmul, map_one (map L M f hf), map_cons, ih]
    congr 1
    generalize comul L x = t
    induction t using signedTensor_induction <;> simp [*, signedTensorMap_tmul, onLeft_tmul]

/-- Same coproduct, with target written as an ordinary tensor product. -/
def delta : shuffle L →ₗ[ℂ] shuffle L ⊗[ℂ] shuffle L :=
  (toTensor _ _).toLinearMap ∘ₗ (comul L).lin

theorem toTensor_comul (x) :
    toTensor _ _ (comul L x) = delta L x := rfl

theorem delta_one : delta L 1 = 1 ⊗ₜ[ℂ] 1 := by
  rw [←toTensor_comul, map_one]; rfl

theorem delta_cons (u x) :
    delta L (cons L u x) =
      1 ⊗ₜ[ℂ] cons L u x + (cons L u).rTensor (shuffle L) (delta L x) :=
  Split.deconcatenate_cons L u x

theorem delta_letter (u) :
    delta L (letter L u) =
      1 ⊗ₜ[ℂ] letter L u + letter L u ⊗ₜ[ℂ] 1 := comul_letter ..

attribute [scoped simp] delta_one

end Shuffle

end

end OAI.CategoryTheory.GroupoidCoefficients
