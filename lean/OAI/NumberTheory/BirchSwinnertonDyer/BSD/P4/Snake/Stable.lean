module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.PosSys.Simplex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Seats
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.ConeLES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TotalSingle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CohomTotal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SplitTest

/-!
# Stable range from tuple graded lower bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

set_option maxHeartbeats 30000

open P2 _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

variable {C : Type*} [Category* C] [Abelian C] {A B D : CochainComplex C ℤ}
variable {n : ℤ} {f : A ⟶ B} {g : B ⟶ D}

/-- Stable range; tests adjacent degrees. -/
def Stable (n : ℤ) (f : A ⟶ B) : Prop :=
  ∀ i, i < n → Epi (homologyMap f i) ∧ Mono (homologyMap f (i+1))

namespace Stable

lemma of_quasi (n) (f : A ⟶ B) [QuasiIso f] : Stable n f :=
  fun _ _ => ⟨inferInstance,inferInstance⟩

lemma comp (p : Stable n f) (q : Stable n g) : Stable n (f ≫ g) := by
  intro i hi
  rw [homologyMap_comp,homologyMap_comp]
  obtain ⟨_,_⟩ := p i hi
  obtain ⟨_,_⟩ := q i hi
  exact ⟨inferInstance,inferInstance⟩

lemma after (g : B ⟶ D) [QuasiIso g] : Stable n (f ≫ g) ↔ Stable n f := by
  unfold Stable
  simp only [homologyMap_comp,epi_comp_iff_of_isIso,mono_comp_iff_of_mono]

lemma before (f : A ⟶ B) [QuasiIso f] : Stable n (f ≫ g) ↔ Stable n g := by
  unfold Stable
  simp only [homologyMap_comp,epi_comp_iff_of_epi,mono_comp_iff_of_isIso]

lemma square {A' B' : CochainComplex C ℤ} (f : A ⟶ B) (g : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (ha : QuasiIso a) (hb : QuasiIso b)
    (e : f ≫ b = a ≫ g) :
    Stable n f ↔ Stable n g := by
  rw [← after b,e,before]

lemma of_ses (s : IsSES f g) (h : A.IsGE (n+1)) : Stable n g := by
  intro i hi
  have e := (s.les.isZero₁_iff (i+1)).mp
    (A.exactAt_of_isGE (n+1) (i+1) (by omega)).isZero_homology
  rw [add_sub_cancel_right] at e
  exact e

lemma cone : Stable n f ↔ (mappingCone f).IsGE n := by
  rw [isGE_iff]
  simp only [exactAt_iff_isZero_homology,(mappingCone.les f).isZero₃_iff]
  rfl

lemma quasi (p : Stable n f) (i) (hi : i < n) : QuasiIsoAt f i := by
  have := cone.mp p
  exact (mappingCone.les f).quasiIsoAt_f i
    (exactAt_of_isGE _ n _ (by omega)) (exactAt_of_isGE _ n i hi)

variable {P : Type*} [Category* P] [Preadditive P] [HasFiniteBiproducts P]

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

lemma mapped_cone {K L : CochainComplex P ℤ}
    (f : K ⟶ L) (F : P ⥤ C) [F.Additive] :
    Stable n ((F.mapHomologicalComplex _).map f) ↔
    ∀ i, i < n → ((F.mapHomologicalComplex _).obj (mappingCone f)).ExactAt i := by
  rw [cone,isGE_iff]
  exact forall_congr' fun i => forall_congr' fun _ =>
    (exactAt_iff_of_quasiIsoAt (mappingCone.mapHomologicalComplexIso f F).hom i).symm

lemma universal {K L : CochainComplex P ℤ}
    (f : K ⟶ L) (h : Stable n (((reps P).mapHomologicalComplex _).map f))
    (F : P ⥤ C) [F.Additive] :
    Stable n ((F.mapHomologicalComplex _).map f) := by
  rw [mapped_cone] at h ⊢
  intro i hi
  exact ((absoluteExactAt_reps.mpr (h i hi)).map F).exactAt

variable {I J : Type*} [Preorder I] [Finite I] [Preorder J] [Finite J]
  {c : Cell I} {d : Cell J}
  (u : c.FaceMap d)

lemma mapped_res (X : J ⥤ P) (F : P ⥤ C) [F.Additive] :
    Stable n ((F.mapHomologicalComplex _).map (u.res X)) ↔ Stable n (u.res (X ⋙ F)) :=
  square _ _ (d.cochainComparison F X) (c.cochainComparison F (u.functor ⋙ X))
    (by infer_instance) (show QuasiIso (c.cochainIso F (u.functor ⋙ X)).hom by infer_instance) (u.compare_res F X)

lemma single (X : J ⥤ C) :
    Stable n (u.res X) ↔ Stable n (u.totalRes (X ⋙ HomologicalComplex.single C _ 0)) := by
  symm
  refine square _ _ (d.totalSingle₀ X).hom (c.totalSingle₀ (u.functor ⋙ X)).hom
    (by infer_instance) (by infer_instance) ?_
  ext i : 1
  refine c.π_ext _ fun j _ => ?_
  erw [comp_f,comp_f,Category.assoc,Category.assoc,Cell.FaceMap.res_π,
    Cell.totalSingle₀_π,Cell.totalSingle₀_π, Cell.FaceMap.totalRes_totalπ_assoc]
  rfl

lemma compare {X Y : ChDiagram J C} (a : X ⟶ Y) (h : ∀ i, QuasiIso (a.app i)) :
    Stable n (u.totalRes X) ↔ Stable n (u.totalRes Y) :=
  square _ _ _ _ (d.quasiIso_totalMap a h)
    (c.quasiIso_totalMap (Functor.whiskerLeft u.functor a) fun _ => h _)
    (u.totalRes_naturality a).symm

lemma natural {A B : C} {X Y : CochainComplex C ℤ}
    [X.IsStrictlyGE 0] [Y.IsStrictlyGE 0]
    (f : X ⟶ Y) (g : A ⟶ B) (x : X.homology 0 ≅ A) (y : Y.homology 0 ≅ B)
    (e : homologyMap f 0 ≫ y.hom = x.hom ≫ g) :
    (HomologicalComplex.single _ _ 0).map g ≫ (HomologicalComplex.single _ _ 0).map y.inv ≫ Y.lowerEdge 0 =
    ((HomologicalComplex.single _ _ 0).map x.inv ≫ X.lowerEdge 0) ≫ f := by
  have t : g ≫ y.inv = x.inv ≫ homologyMap f 0 := by
    rw [Iso.eq_inv_comp,← Category.assoc,← e,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [Category.assoc,← lowerEdge_naturality,← Category.assoc,
    ← Functor.map_comp,t,Functor.map_comp,Category.assoc]


variable {X : ChDiagram J C} {Y : J ⥤ C}

/-- Actual coefficients, realized as degree zero sections, include
naturally into chart cochains. -/
lemma sections [∀ i, (X.obj i).IsStrictlyGE 0] [∀ i, (X.obj i).IsLE 0]
    (q : ∀ i, (X.obj i).homology 0 ≅ Y.obj i)
    (e : ∀ {i j} (f : i ⟶ j), homologyMap (X.map f) 0 ≫ (q j).hom = (q i).hom ≫ Y.map f) :
    Stable n (u.res Y) ↔ Stable n (u.totalRes X) := by
  let a : Y ⋙ HomologicalComplex.single _ _ 0 ⟶ X :=
    { app i := (HomologicalComplex.single _ _ 0).map (q i).inv ≫ (X.obj i).lowerEdge 0
      naturality _ _ f := natural _ _ _ _ (e f)}
  rw [single]
  apply compare _ a
  intro i
  have := quasiIso_lowerEdge (X.obj i) 0
  change QuasiIso ((HomologicalComplex.single _ _ 0).map (q i).inv ≫ (X.obj i).lowerEdge 0)
  infer_instance

end Stable

namespace PosSys

variable {ι T : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {S : Scene ι T}
variable {R : Type*} [Category* R] [Abelian R]
variable (M : (T ⥤ C) ⥤ CochainComplex R ℤ)
  [PreservesFiniteLimits M] [PreservesFiniteColimits M]
variable {K L : Finset ι} (X : PosSys S C K)

/-- Filtering the restriction by its predecessor-twisted kernels. -/
lemma stable (s : L ⊆ K)
    (early : ∀ x ∈ L, ∀ y ∈ K, y ∉ L → x < y)
    (low : ∀ y (hy : y ∈ K), y ∉ L →
      (M.obj (tw (X.v hy).obj (-(S.prev K y : T)))).IsGE (n+1)) :
    Stable n (M.map (X.res s).hom) := by
  induction K using Snoc.induction with
  | empty =>
    obtain rfl := Finset.subset_empty.mp s
    erw [res_id_hom,M.map_id]
    exact Stable.of_quasi n (𝟙 _)
  | step J K j w ih =>
    by_cases last : j ∈ L
    · obtain rfl : L = K := Finset.Subset.antisymm s fun y hy => by
        by_contra o
        exact (early j last y hy o).not_ge (w.le hy)
      erw [res_id_hom,M.map_id]
      exact Stable.of_quasi n (𝟙 _)
    have r : L ⊆ J := fun x hx => (w.cases (s hx)).resolve_right (by rintro rfl; exact last hx)
    have lo := low j w.mem last
    rw [w.prev_last] at lo
    rw [← X.res_comp_hom w.sub r,Functor.map_comp]
    refine (Stable.of_ses ((X.step w).ses.map M) lo).comp
      (ih (X.sub w.sub) r (fun x hx y hy => early x hx y (w.sub hy)) ?_)
    intro y hy
    rw [← w.prev hy]
    exact low y (w.sub hy)

lemma stable_totalRes (s : L ⊆ K) :
    Stable n ((subfan s).totalRes (X.faces ⋙ M)) ↔ Stable n (M.map (X.res s).hom) :=
  (Stable.square _ _ _ _ (X.quasiIso_aug M) ((X.sub s).quasiIso_aug M) (X.res_aug M s)).symm

end PosSys

namespace Perf.Player.Listing

variable {c : Context} {T : Theme} {I J : Type} {v : I → ℝ} {u : J → ℝ}
  {X : Perf c T v u} {o : Voice} {K : Finset ℝ}
  {P : X.Player o} {l : Line T o K} {d : Form} {Y : Faces K ⥤ P.P}
  (p : P.Listing l d Y)

lemma strict (P : X.Player o) (l : Line T o K) (d) (i) :
    ((P.faces l d).obj i).IsStrictlyGE 0 := by
  change ((cech _).cochain _).IsStrictlyGE _
  infer_instance

attribute [local instance] strict

abbrev note (i : Faces K) :
    ((P.faces l d).obj i).homology 0 ≅ (Y ⋙ reps _).obj i :=
  Cech.zeroIso _ ≪≫ (p.item i).rep.iso

lemma note_map {i j} (f : i ⟶ j) :
    homologyMap ((P.faces l d).map f) 0 ≫ (p.note j).hom =
      (p.note i).hom ≫ (Y ⋙ reps _).map f := by
  erw [note,note,Iso.trans_hom,Iso.trans_hom,P.faces_map,
    Cech.zeroIso_naturality_assoc,Category.assoc]
  exact congrArg (_ ≫ ·) (p.map f)

variable {L : Finset ℝ} (s : L ⊆ K)

abbrev predComplex (P : X.Player o) (l : Line T o K) (d)
    (y : ℝ) (hy : y ∈ K) :=
  (RΓ (P.model (l.v hy))).obj
    (X.pitch (l.v hy) (d + -(T.scene.prev K y : Form)))

lemma face_stable
    (early : ∀ x ∈ L, ∀ y ∈ K, y ∉ L → x < y)
    (low : ∀ y (hy : y ∈ K), y ∉ L → (predComplex P l d y hy).IsGE (n+1)) :
    Stable n ((subfan s).totalRes (P.faces l d)) := by
  let M := (evaluation Form P.View).obj d ⋙ 𝟭 _
  apply (Stable.compare _ (P.plain.printFaces l d).hom (fun _ => inferInstance)).mp
  exact ((P.plain.line l).stable_totalRes M s).mpr ((P.plain.line l).stable M s early low)

include p in
lemma coeff_stable [HasFiniteBiproducts P.P]
    (early : ∀ x ∈ L, ∀ y ∈ K, y ∉ L → x < y)
    (low : ∀ y (hy : y ∈ K), y ∉ L → (predComplex P l d y hy).IsGE (n+1))
    (F : P.P ⥤ C) [F.Additive] :
    Stable n ((F.mapHomologicalComplex _).map ((subfan s).res Y)) := by
  apply Stable.universal
  have : ∀ i, ((P.faces l d).obj i).IsLE 0 := fun i => (p.item i).conc.2
  rw [Stable.mapped_res, Stable.sections _ p.note p.note_map]
  exact face_stable s early low

end Perf.Player.Listing
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
