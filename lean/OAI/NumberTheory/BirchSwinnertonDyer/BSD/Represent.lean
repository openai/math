module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Pred.Piece
public import OAI.NumberTheory.BirchSwinnertonDyer.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Serre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Realization of ranked predicate systems

`Represent`: it suffices to realize the category of pieces, matching
length and finite limits and with a spanning condition to get precisely
the right subobjects. We obtain such a representation via the cokernel
completion and quotienting out objects of Euler length zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

universe v u w

namespace BSD.H2.Pred

variable {L : Type u} [Category.{v} L] [Preadditive L]
  {X : L → Type w} [∀ A, PartialOrder (X A)] [∀ A, BoundedOrder (X A)]
  {P : Pred X}
  {l : ∀ {A}, X A → ℝ} {hb : P.Bounded}

open Piece

variable {C : Type*} [SmallCategory C] [Abelian C] [Length C]

structure Represent (l : ∀ {A}, X A → ℝ) (J : Piece hb ⥤ C) : Prop where
  ranked : P.Ranked l
  len_obj (S) : len (J.obj S) = l S.x
  spans {Y S} (f : Y ⟶ J.obj S) :
    ∃ (T : Piece hb) (p : J.obj T ⟶ Y) (g : T ⟶ S), Epi p ∧ p ≫ f = J.map g

namespace Represent

variable [HasFiniteLimits (Piece hb)]
  {J : Piece hb ⥤ C} [PreservesFiniteLimits J] [J.Additive]
  (h : Represent l J) {S T : Piece hb} {A B : L}
include h

lemma rk_hom {f hf} {i : X T.A} (hi : P.Push S.x f i) :
    rk (J.map (S.hom T f hf)) = l i := by
  have he := len_kernel_add_rk (J.map (S.hom T f hf))
  rw [← len_iso (PreservesKernel.iso J _), h.len_obj, h.len_obj,
    h.ranked.rank_nullity hf hi] at he
  exact add_left_cancel he

lemma epi_iff {f hf} :
    Epi (J.map (S.hom T f hf)) ↔ P.Push S.x f T.x := by
  rw [← rk_eq_len_target_iff, h.len_obj]
  refine ⟨fun he => ?_, h.rk_hom⟩
  obtain ⟨_, i, hi, _⟩ := h.ranked.sorts S.x f ⊥
  have hi := hi.push hb
  rw [h.rk_hom hi] at he
  rcases (hi.le_iff.mpr hf).eq_or_lt with h' | h'
  · rwa [← h']
  · exact False.elim ((h.ranked.strictMono h').ne he)

lemma eq_zero_of_map (a : S ⟶ T) (ha : J.map a = 0) : a = 0 := by
  obtain ⟨f, hf, rfl⟩ := hom_surj a
  obtain ⟨_, i, hi, _⟩ := h.ranked.sorts S.x f ⊥
  have hi := hi.push hb
  rw [← rk_eq_zero, h.rk_hom hi, ← h.ranked.len_bot T.A] at ha
  rw [hom_eq_zero, ← hi.le_iff]
  rcases (bot_le (a := i)).eq_or_lt with he | he
  · exact he.ge
  · exact False.elim ((h.ranked.strictMono he).ne ha.symm)

lemma faithful : J.Faithful where
  map_injective ha := sub_eq_zero.mp (h.eq_zero_of_map _ (by rw [J.map_sub, ha, sub_self]))

private lemma carry_aux (f : S.A ⟶ T.A)
    {U : Piece hb} (a : U ⟶ S) (b : U ⟶ T)
    (w : a ≫ S.ι ≫ (whole hb).map f = b ≫ T.ι)
    (ha : Epi (J.map a)) : P.carry S.x f T.x := by
  obtain ⟨g, hg, rfl⟩ := hom_surj a
  obtain ⟨g', hg', rfl⟩ := hom_surj b
  simp only [ι, incl, whole, comp_hom, hom_eq, Category.comp_id, Category.id_comp] at w
  rw [h.epi_iff] at ha
  rw [ha]
  simpa using P.add (P.right w bot_le) hg'

lemma carry_of_factors (f : S.A ⟶ T.A) (g : J.obj S ⟶ J.obj T)
    (w : g ≫ J.map T.ι = J.map (S.ι ≫ (whole hb).map f)) :
    P.carry S.x f T.x := by
  have pb := IsPullback.of_hasPullback (S.ι ≫ (whole hb).map f) T.ι
  obtain ⟨_, ha, _⟩ := (pb.map J).exists_lift (𝟙 _) g (by rw [w, Category.id_comp])
  exact h.carry_aux _ _ _ pb.w (epi_of_epi_fac ha)

lemma carry_iff {f : S.A ⟶ T.A} :
    P.carry S.x f T.x ↔
      (Subobject.mk (J.map S.ι)).push (J.map ((whole hb).map f)) ≤
      Subobject.mk (J.map T.ι) := by
  rw [← imageSubobject_mono (J.map S.ι), ← Subobject.image_comp, ← J.map_comp]
  constructor
  · intro hf
    refine imageSubobject_le_mk _ _ (J.map (S.hom T f hf)) ?_
    rw [← J.map_comp, hom_ι]
  · intro hf
    exact h.carry_of_factors f (factorThruImageSubobject _ ≫ Subobject.ofLEMk _ _ hf) (by simp)

/-- Realizing predicates. -/
def embed (h : Represent l J) (A : L) :
    X A ↪o Subobject (J.obj ((whole hb).obj A)) :=
  OrderEmbedding.ofMapLEIff (fun x => Subobject.mk (J.map (of hb x).ι)) (by
    intro x y
    simpa [Piece.of] using
      (h.carry_iff (S := of hb x) (T := of hb y) (f := 𝟙 A)).symm)

lemma size_embed (x : X A) : size (h.embed A x) = l x :=
  (size_mk _).trans (h.len_obj _)

lemma surjective (A : L) : Function.Surjective (h.embed A) := by
  intro M
  obtain ⟨S, p, g, _, hw⟩ := h.spans M.arrow
  obtain ⟨f, hf, rfl⟩ := hom_surj g
  change S.A ⟶ A at f
  obtain ⟨_, i, hi, _⟩ := h.ranked.sorts S.x f ⊥
  have hi := hi.push hb
  let a := S.hom (of hb i) f hi.carry
  have w : p ≫ M.arrow = J.map a ≫ J.map (of hb i).ι := by
    rw [hw, ← J.map_comp, show a = S.hom _ _ _ from rfl, hom_ι]
    simp only [ι, incl, whole, comp_hom]
    exact J.congr_map (hom_congr (Category.id_comp _).symm)
  have : Epi (J.map a) := h.epi_iff.mpr hi
  refine ⟨i, ?_⟩
  change Subobject.mk (J.map (of hb i).ι) = M
  rw [← imageSubobject_mono, ← Subobject.image_comp_epi (J.map a),
    ← w, Subobject.image_comp_epi, imageSubobject_mono, Subobject.mk_arrow]

def chart (h : Represent l J) : P.Chart (whole hb ⋙ J) where
  sub := .ofSurjective _ (h.surjective _)
  carry_iff {_ _ x _ y} := h.carry_iff (S := of hb x) (T := of hb y)

omit [HasFiniteLimits (Piece hb)] [PreservesFiniteLimits J] [J.Additive] in
lemma exists_epi [Nonempty L] (Y : C) : ∃ (S : Piece hb) (p : J.obj S ⟶ Y), Epi p := by
  obtain ⟨_, p, _, hp, _⟩ := h.spans (0 : Y ⟶ J.obj ((whole hb).obj (Classical.arbitrary L)))
  exact ⟨_, p, hp⟩

def model [Nonempty L] (h : Represent l J) : P.Model l where
  C := C
  F := whole hb ⋙ J
  chart := h.chart
  size_sub x := h.size_embed x
  generates Y := by
    obtain ⟨S, p, hp⟩ := h.exists_epi Y
    exact ⟨_, _, J.map S.ι, p, inferInstanceAs (Mono (J.map S.ι)), hp⟩

end Represent

namespace Ranked

variable [HasFiniteLimits (Piece hb)] [HasFiniteBiproducts (Piece hb)]

lemma represent_fp (hr : P.Ranked l) (Q : FP (Piece hb) ⥤ C)
    [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] [Q.EssSurj]
    (hq : Q.SubobjectSurjective)
    (hl : ∀ S, len (Q.obj ((FP.y _).obj S)) = l S.x) :
    Represent l (FP.y _ ⋙ Q) where
  ranked := hr
  len_obj := hl
  spans {Y S} f := by
    change Y ⟶ Q.obj ((FP.y _).obj S) at f
    let e := Q.objObjPreimageIso Y
    obtain ⟨Z, s, g, _, hw⟩ := hq.exists_roof (e.hom ≫ f)
    obtain ⟨a, ha⟩ := (FP.y _).map_surjective (Z.π ≫ g)
    let p := Q.map Z.π ≫ Q.map s ≫ e.hom
    refine ⟨_, p, a, inferInstanceAs (Epi p), ?_⟩
    change p ≫ f = Q.map ((FP.y _).map a)
    rw [ha, Q.map_comp, ← hw]
    simp only [p, Category.assoc]

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

lemma admissible (hr : P.Ranked l) :
    FP.Admissible (fun S : Piece hb => l S.x) where
  iso := hr.iso
  add _ _ := hr.add _ _
  kernel := hr.kernel_bound

end Ranked

private lemma len_quotient {D : Type u} [Category.{v} D] [Abelian D] (L : Len D ℝ) :
    ∃ (C : Type u) (_ : Category.{max u v} C) (_ : Abelian C) (_ : Length C)
      (Q : D ⥤ C) (_ : PreservesFiniteLimits Q) (_ : PreservesFiniteColimits Q),
      Q.EssSurj ∧ Q.SubobjectSurjective ∧ ∀ S, len (Q.obj S) = L S :=
  ⟨_, _, _, Length.ofLen _ L.quotient_null_faithful, L.null.isoModSerre.Q, inferInstance,
    inferInstance, inferInstance, Serre.subobjectSurjective _, L.quotient_obj _ _⟩

lemma Ranked.realize_aux [Nonempty L] (hr : P.Ranked l) (hs : P.Sums) :
    Nonempty (Model.{max u v w} P l) := by
  have := hr.hasFiniteLimits (hb := hr.toBounded) hs
  have := Piece.hasFiniteBiproducts (hb := hr.toBounded) hs
  have ha := hr.admissible (hb := hr.toBounded)
  obtain ⟨_, _, _, _, Q, _, _, _, hq, hl⟩ := len_quotient ha.len
  have h := hr.represent_fp Q hq (fun S => (hl _).trans (ha.len_y S))
  have := comp_preservesFiniteLimits (FP.y _) Q
  have := Q.additive_of_preserves_binary_products
  exact ⟨h.model⟩

end BSD.H2.Pred

namespace BSD.SharedCat

open Filter Topology

private lemma complete_retract_aux {X Y : Type*} [UniformSpace X] [UniformSpace Y] [CompleteSpace Y]
    {f : X → Y} {g : Y → X} (hf : UniformContinuous f) (hg : Continuous g)
    (h : Function.LeftInverse g f) : CompleteSpace X where
  complete {F} hF := by
    obtain ⟨y, hy⟩ := CompleteSpace.complete (hF.map hf)
    have : map g (map f F) ≤ 𝓝 (g y) := (map_mono hy).trans (hg.tendsto y)
    rw [map_map, h.id, map_id] at this
    exact ⟨_, this⟩

variable {C : Type*} [Category C] [Abelian C] [Length C] {A B : C}

lemma completeSpace_of_mono (f : A ⟶ B) [Mono f] [CompleteSpace (Subobject B)] :
    CompleteSpace (Subobject A) :=
  complete_retract_aux (lipschitzWith_push f).uniformContinuous
    (lipschitzWith_pull f).continuous (Subobject.pull_push_of_mono f)

lemma completeSpace_of_epi (f : A ⟶ B) [Epi f] [CompleteSpace (Subobject A)] :
    CompleteSpace (Subobject B) :=
  complete_retract_aux (lipschitzWith_pull f).uniformContinuous
    (lipschitzWith_push f).continuous (Subobject.push_pull_of_epi f)

lemma completeSpace_of_orderIso {X Y : Type*}
    [Lattice X] [MetricSpace X] [ContinuousInf X] [ContinuousSup X] [CompleteSpace X]
    [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
    (e : X ≃o Y) (hc : Continuous (fun x => size (e x)))
    (hy : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0,
      ∀ x y : X, x ≤ y → size (e y) - size (e x) < δ → dist x y < ε) :
    CompleteSpace Y := by
  refine complete_retract_aux (f := e.symm) (g := e) ?_ ?_ e.apply_symm_apply
  · refine Metric.uniformContinuous_iff.mpr (fun ε he => ?_)
    obtain ⟨δ, hδ, h⟩ := hy (half_pos he)
    refine ⟨δ, hδ, ?_⟩
    intro a b hab
    rw [LengthLattice.dist_eq] at hab
    refine (dist_triangle _ (e.symm (a ⊔ b)) _).trans_lt ?_
    rw [dist_comm _ (e.symm b), ← add_halves ε]
    apply add_lt_add
    · refine h _ _ (e.symm.monotone le_sup_left) ?_
      simpa using (sub_le_sub_left (size_mono inf_le_left) _).trans_lt hab
    · refine h _ _ (e.symm.monotone le_sup_right) ?_
      simpa using (sub_le_sub_left (size_mono inf_le_right) _).trans_lt hab
  · refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
    simp only [LengthLattice.dist_eq, ← e.map_sup, ← e.map_inf]
    have : Continuous fun y => size (e (y ⊔ x)) - size (e (y ⊓ x)) :=
      (hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))
    simpa using this.tendsto x

end BSD.SharedCat

namespace BSD.H2.Pred

variable {L : Type u} [Category.{v} L] [Preadditive L]

lemma Model.complete_aux {X : L → Type w}
    [∀ A, Lattice (X A)] [∀ A, MetricSpace (X A)] [∀ A, CompleteSpace (X A)]
    [∀ A, ContinuousInf (X A)] [∀ A, ContinuousSup (X A)]
    {P : Pred X} {l : ∀ {A}, X A → ℝ}
    (M : P.Model l) (h : ∀ A, Continuous (l (A := A)))
    (hy : ∀ (A : L) {ε : ℝ}, 0 < ε → ∃ δ > 0,
      ∀ x y : X A, x ≤ y → l y - l x < δ → dist x y < ε) :
    Length.Complete M.C := by
  refine .of_completeSpace (fun Y => ?_)
  obtain ⟨A, Z, i, p, _, _⟩ := M.generates Y
  have : CompleteSpace (Subobject (M.F.obj A)) := by
    apply completeSpace_of_orderIso M.chart.sub
    · simp only [M.size_sub]
      exact h A
    · simp only [M.size_sub]
      exact @hy A
  have := completeSpace_of_mono i
  exact completeSpace_of_epi p

end BSD.H2.Pred

end OAI.NumberTheory.BirchSwinnertonDyer
