import OAI.AlgebraicTopology.SimplicialSet.ProjectiveModel
import OAI.CategoryTheory.DG.ProjectiveCofibrations

/-!
This sets up weak equivalences of simplicial sets and homotopy colimit tests for discrete diagrams.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Limits Functor
open MonoidalCategory CartesianMonoidalCategory
open SSet Simplicial SSet.modelCategoryQuillen
open HomotopicalAlgebra

open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel

set_option backward.isDefEq.respectTransparency false

universe u

abbrev SmallSSet := SSet.{0}

instance : Relative SSet.{u} where
  weakEq := _root_.HomotopicalAlgebra.weakEquivalences _
  iso f _ := (_root_.HomotopicalAlgebra.weakEquivalence_iff f).mp inferInstance

namespace SimplicialHomotopy

open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.ProjectiveModel

variable {E : Type} [SmallCategory E]

theorem weak_hoDiagram {X Y : E ⥤ SmallSSet} (f : X ⟶ Y) :
    WeakEq f ↔ WeakEquivalence f := (_root_.HomotopicalAlgebra.weakEquivalence_iff f).symm

theorem right_proper {P X Y Z : SSet.{u}} {p : X ⟶ Y} [Fibration p] {i : Z ⟶ Y}
    {a : P ⟶ X} {b : P ⟶ Z} (s : IsPullback a b p i) (w : WeakEq i) : WeakEq a :=
  AlgebraicTopology.SimplicialSet.KanTest.IsWeakEquiv.pullback s w

theorem tf_eq : trivialFibrations SSet.{u} = I.rlp := by
  rw [← rlp_monomorphisms,
    ← MorphismProperty.rlp_eq_of_wfs (_root_.HomotopicalAlgebra.cofibrations _) (trivialFibrations _)]
  rfl

open Category MorphismProperty

theorem tf_filtered [IsFiltered E] :
    (trivialFibrations SmallSSet).IsStableUnderColimitsOfShape E := by
  rw [tf_eq]
  constructor
  intro X Y c d C D p hp q w A B i hi
  cases hi with
  | mk n =>
    constructor
    intro x y s
    obtain ⟨j, x, rfl⟩ := exists_hom_of_preservesColimit_coyoneda C x
    obtain ⟨k, y, rfl⟩ := exists_hom_of_preservesColimit_coyoneda D y
    let b := (boundary.{0} n).ι
    have a : (x ≫ p.app j) ≫ d.ι.app j = (b ≫ y) ≫ d.ι.app k := by
      rw [assoc, ← w, ← assoc, s.w, assoc]
    obtain ⟨l, u, v, h⟩ := exists_eq_of_preservesColimit_coyoneda D _ _ a
    have S : CommSq (x ≫ X.map u) b (p.app l) (y ≫ Y.map v) :=
      ⟨by rw [assoc, p.naturality, ← assoc, h, assoc]⟩
    have := hp l b ⟨n⟩
    exact .mk' ⟨S.lift ≫ c.ι.app l,
      by rw [← assoc, S.fac_left, assoc, c.w],
      by rw [assoc, w, ← assoc, S.fac_right, assoc, d.w]⟩

theorem hoDiagram_tf :
    trivialFibrations (E ⥤ SmallSSet) = (trivialFibrations SmallSSet).functorCategory E := by
  ext _ _ _
  exact ⟨fun ⟨a, b⟩ j => ⟨a j, b j⟩,
    fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

theorem colim_trivcof {X Y : E ⥤ SmallSSet} {i : X ⟶ Y} (hi : trivialCofibrations _ i) :
    trivialCofibrations _ (colim.map i) := by
  rw [← llp_eq_of_wfs (trivialCofibrations _) (_root_.HomotopicalAlgebra.fibrations _)] at *
  intro _ _ p hp
  rw [(colimConstAdj).hasLiftingProperty_iff]
  exact hi _ fun _ => hp

private theorem colim_good
    (t : ∀ {X Y : E ⥤ SmallSSet} {p : X ⟶ Y}, trivialFibrations _ p → WeakEq (colim.map p))
    {X Y : E ⥤ SmallSSet} {f : X ⟶ Y} (h : WeakEq f) : WeakEq (colim.map f) := by
  let d := factorizationData (_root_.HomotopicalAlgebra.cofibrations _) (trivialFibrations _) f
  have ih : WeakEq d.i := (WeakEq.left (g := d.p) d.hp.2).mp (d.fac.symm ▸ h)
  rw [← d.fac, map_comp]
  exact WeakEq.comp (colim_trivcof ⟨d.hi, ih⟩).2 (t d.hp)

private theorem weakEq_stable
    (t : ∀ {X Y : E ⥤ SmallSSet} {p : X ⟶ Y}, trivialFibrations _ p → WeakEq (colim.map p)) :
    (equivs SmallSSet).IsStableUnderColimitsOfShape E where
  condition X Y c d C D f h p w := by
    let a := (colimit.isColimit X).coconePointUniqueUpToIso C
    let b := (colimit.isColimit Y).coconePointUniqueUpToIso D
    apply (WeakEq.iso a.hom).right.mp
    have eqn : a.hom ≫ p = colim.map f ≫ b.hom := by
      apply colimit.hom_ext; intro j
      simp [a, b, w]
    rw [eqn]
    exact (colim_good t (show WeakEq f from h)).comp (WeakEq.iso _)

theorem weakEq_filtered [IsFiltered E] :
    (equivs SmallSSet).IsStableUnderColimitsOfShape E := by
  refine weakEq_stable ?_
  intro X Y p hp
  rw [hoDiagram_tf] at hp
  let := tf_filtered (E := E)
  exact (MorphismProperty.colimMap p hp).2

theorem tf_section {X Y : SSet.{u}} {p : X ⟶ Y} (h : trivialFibrations _ p) :
    ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y := by
  rw [← rlp_eq_of_wfs (_root_.HomotopicalAlgebra.cofibrations _) (trivialFibrations _)] at h
  have S : CommSq (initial.to X) (initial.to Y) p (𝟙 Y) := ⟨by simp⟩
  have := h (initial.to Y) (show Mono _ from inferInstance)
  exact ⟨S.lift, S.fac_right⟩

theorem weakEq_coprod (D : Type) :
    (equivs SmallSSet).IsStableUnderCoproductsOfShape D := by
  refine weakEq_stable ?_
  intro X Y p hp
  rw [hoDiagram_tf] at hp
  choose s hs using fun j => tf_section (hp j)
  let t : Y ⟶ X := Discrete.natTrans s
  have a : t ≫ p = 𝟙 Y := NatTrans.ext (funext hs)
  have h : (trivialCofibrations SmallSSet).functorCategory _ t := by
    intro j
    have : IsSplitMono (s j) := ⟨⟨_, hs j⟩⟩
    exact ⟨show Mono (s j) from inferInstance, (WeakEq.left (g := p.app j) (hp j).2).mp
        ((hs j).symm ▸ WeakEq.id _)⟩
  have : WeakEq (colim.map t) := (MorphismProperty.colimMap t h).2
  apply this.right.mp
  rw [← map_comp, a, CategoryTheory.Functor.map_id]
  exact WeakEq.id _

open OAI.AlgebraicTopology.SimplicialSet in
private def vert (Z : SSet.{u}) : SSet.{u}ᵒᵖ ⥤ Type u where
  obj X := HomotopyClasses X.unop Z
  map f := ↾(precompose f.unop)
  map_id X := ConcreteCategory.ext_apply (by
    intro a
    induction a using Quot.inductionOn with
    | _ f => exact congrArg (Quot.mk _) (Category.id_comp f))
  map_comp _ _ := ConcreteCategory.ext_apply fun a => (precompose_comp _ _ a).symm

theorem sat {X Y : SSet.{u}} (f : X ⟶ Y) (h : IsIso (ho f)) : WeakEq f := by
  intro Z hZ
  let F := (vert Z).rightOp
  have e : (equivs _).IsInvertedBy F := by
    intro _ _ g hg
    have := (isIso_iff_bijective ((vert Z).map g.op)).mpr (hg _ hZ)
    change IsIso ((vert Z).map g.op).op
    infer_instance
  have a : IsIso ((Ho.ext F e).map (ho f)) := inferInstance
  rw [Ho.ext_map_ho] at a
  exact (isIso_iff_bijective (F.map f).unop).mp inferInstance

section
attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType
local instance : MorphismProperty.IsSmall.{0} I.{0} := isSmall_ofHoms ..
local instance : IsCardinalForSmallObjectArgument I.{0} Cardinal.aleph0.{0} where
  preservesColimit {A B X Y} i w _ _ := by
    have : IsFinitelyPresentable.{0} A := by cases w; infer_instance
    infer_instance
local instance : HasSmallObjectArgument.{0} I.{0} :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

instance : HasCofFactorization SmallSSet where
  tf := trivialFibrations _
  factor := by rw [tf_eq]; infer_instance
  seq := tf_filtered

end

theorem cof_eq : cof SmallSSet = cofibrations SmallSSet :=
  llp_eq_of_wfs (_root_.HomotopicalAlgebra.cofibrations _) (trivialFibrations _)

theorem cof_iff {X Y : SmallSSet} (f : X ⟶ Y) : cof SmallSSet f ↔ Mono f := by rw [cof_eq]; rfl

instance : CofCategory SmallSSet where
  trivial := fun _ _ _ h => h.2
  sat := sat
  seq := weakEq_filtered
  coprod := by
    rw [cof_eq]; change (trivialCofibrations _).IsStableUnderCoproducts
    rw [← llp_eq_of_wfs (trivialCofibrations _) (_root_.HomotopicalAlgebra.fibrations _)]
    infer_instance
  push := by
    rw [cof_eq]; change (trivialCofibrations _).IsStableUnderCobaseChange
    infer_instance

variable {X Y : SSet.{u}}

theorem anodyne_iff (i : X ⟶ Y) : anodyneExtensions i ↔ Mono i ∧ WeakEq i := by
  rw [anodyneExtensions, llp_eq_of_wfs (trivialCofibrations _)
      (_root_.HomotopicalAlgebra.fibrations _)]
  erw [trivialCofibrations]
  rfl

universe v w

theorem homotopical {C : Type w} [Category.{v} C] [Relative C]
    (F : SSet.{u} ⥤ C)
    (good : ∀ ⦃X Y⦄ (i : X ⟶ Y), anodyneExtensions i → WeakEq (F.map i)) :
    Homotopical F := by
  intro X Y f hf
  let d := factorizationData (_root_.HomotopicalAlgebra.cofibrations _) (trivialFibrations _) f
  have hw : WeakEq d.p := d.hp.2
  have wi : WeakEq d.i := hw.left.mp (d.fac.symm ▸ hf)
  rw [← d.fac, map_comp]
  refine (good _ ((anodyne_iff _).mpr ⟨d.hi, wi⟩)).comp ?_
  obtain ⟨s, h⟩ := tf_section d.hp
  have : IsSplitMono s := ⟨⟨_, h⟩⟩
  apply (good s ((anodyne_iff _).mpr
    ⟨inferInstance, hw.left.mp (by rw [h]; exact WeakEq.id _)⟩)).right.mp
  rw [← map_comp, h, F.map_id]
  exact WeakEq.id _

theorem weakEq_whiskerRight {f : X ⟶ Y} (h : WeakEq f) (Z : SSet.{u}) : WeakEq (f ▷ Z) :=
  homotopical (tensorRight Z)
    (fun _ _ _ hi => ((anodyne_iff _).mp (hi.whiskerRight Z)).2) h

theorem weakEq_whiskerLeft {f : X ⟶ Y} (h : WeakEq f) (Z : SSet.{u}) : WeakEq (Z ◁ f) :=
  homotopical (tensorLeft Z)
    (fun _ _ _ hi => ((anodyne_iff _).mp (hi.whiskerLeft Z)).2) h

theorem weakEq_tensor {f : X ⟶ Y} {X' Y' : SSet.{u}} {g : X' ⟶ Y'} (h : WeakEq f) (k : WeakEq g) :
    WeakEq (f ⊗ₘ g) :=
  tensorHom_def f g ▸ (weakEq_whiskerRight h _).comp (weakEq_whiskerLeft k _)

def simplexContraction (n : ℕ) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app _ := ↾fun x =>
    let f := stdSimplex.asOrderHom x.1
    let t := stdSimplex.asOrderHom x.2
    stdSimplex.objMk ⟨fun i => if t i = 0 then 0 else f i, fun {i j} hij => by
      have := t.monotone hij
      dsimp
      split
      · exact Fin.zero_le _
      split
      · omega
      · exact f.monotone hij⟩
  naturality _ _ _ := rfl

def homotopy {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y)
    (a : ι₀ ≫ H = f) (b : ι₁ ≫ H = g) : SSet.Homotopy f g :=
  ⟨H, a, b, by ext i ⟨⟨_, h⟩, _⟩; exact False.elim h⟩

theorem weakEq_Δ (n : ℕ) :
    WeakEq (terminal.from (Δ[n] : SSet.{u})) := by
  let s : ⊤_ _ ⟶ (Δ[n] : SSet.{u}) := SSet.const
    (stdSimplex.objMk ⟨fun _ => 0, monotone_const⟩)
  exact OAI.AlgebraicTopology.SimplicialSet.KanTest.weakEquiv_of_homotopyEquiv
    ⟨s, Quot.sound ⟨homotopy (simplexContraction n) (by ext; rfl) (by
      ext k x
      apply stdSimplex.ext; intro i
      change (if (1 : Fin 2) = 0 then 0 else stdSimplex.asOrderHom x i) = _
      rw [ite_eq_right (by decide)]; rfl)⟩,
      congrArg (Quot.mk _) (Subsingleton.elim _ _)⟩

theorem weakEq_fst (X : SSet.{u}) {Y : SSet} (h : WeakEq (terminal.from Y)) : WeakEq (fst X Y) := by
  rw [← whiskerLeft_fst X (terminal.from Y)]
  have : IsIso (fst X (⊤_ _)) := by
    refine ⟨lift (𝟙 _) (terminal.from _), ?_, by simp⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply Subsingleton.elim
  exact (weakEq_whiskerLeft h X).comp (WeakEq.iso _)

theorem ho_homotopy {f g : X ⟶ Y} (h : SSet.Homotopy f g) :
    ho f = ho g := by
  have := (weakEq_fst X (weakEq_Δ 1)).isIso
  have : ho (ι₀ (X := X)) = ho ι₁ := by
    rw [← cancel_mono (ho (fst X Δ[1])), ← ho_comp, ← ho_comp, ι₀_fst, ι₁_fst]
  rw [← h.h₀, ho_comp, this, ← ho_comp, h.h₁]

def fibrationFactor :
    FunctorialFactorizationData (trivialCofibrations SSet.{u}) (fibrations _) :=
  haveI : HasFunctorialFactorization (trivialCofibrations SSet.{u}) (fibrations _) :=
    by rw [← llp_eq_of_wfs (trivialCofibrations _) (_root_.HomotopicalAlgebra.fibrations _), fibrations_eq]
       infer_instance
  functorialFactorizationData _ _

private def terminalArrow : SSet.{u} ⥤ Arrow SSet where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _) (terminal.hom_ext _ _)

def kan : SSet.{u} ⥤ SSet := terminalArrow ⋙ fibrationFactor.Z

def toKan : 𝟭 (SSet.{u}) ⟶ kan :=
  whiskerLeft terminalArrow fibrationFactor.i

theorem toKan_trivial (X : SSet.{u}) :
    trivialCofibrations _ (toKan.app X) :=
  fibrationFactor.hi _

instance (X : SSet.{u}) : KanComplex (kan.obj X) := by
  have p : fibrations _ (terminal.from (kan.obj X)) := by
    have t : (fibrationFactor.p.app (terminalArrow.obj X)) = terminal.from (kan.obj X) :=
      terminal.hom_ext _ _
    rw [← t]
    exact fibrationFactor.hp _
  exact ⟨p⟩

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace SimplicialHomotopy

open Simplicial SSet MorphismProperty HomotopicalAlgebra

open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel

theorem anodyne_le {M : MorphismProperty SmallSSet} (m : Cellular M)
    (horn : ∀ (n : ℕ) (i : Fin (n + 2)), M (Λ[n + 1, i]).ι) :
    cof SmallSSet ⊓ equivs SmallSSet ≤ M := by
  rw [cof_eq]
  change trivialCofibrations SmallSSet ≤ M
  rw [← llp_eq_of_wfs (trivialCofibrations SmallSSet) (fibrations SmallSSet)]
  change anodyneExtensions ≤ _
  have := m.push
  have := m.coprod
  have step : (coproducts.{0} modelCategoryQuillen.J).pushouts ≤ M := by
    rw [pushouts_le_iff, coproducts_le_iff]
    exact iSup_le fun n => (ofHoms_le_iff ..).mpr (horn n)
  have := m.retract
  rw [anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape, retracts_le_iff]
  rintro _ _ _ ⟨t⟩
  rw [← t.fac]
  exact RespectsIso.precomp _ _ _ (m.seq t.isColimit fun n =>
    step _ (t.map_mem n (not_isMax_of_lt (Nat.lt_succ_self _))))

private theorem inter_faces {n : ℕ} {ι : Type} (s : Finset ι)
    (A : ι → Finset (Fin (n+1))) (S : Finset (Fin (n+1))) :
    stdSimplex.face.{0} S ⊓ s.sup (fun j => stdSimplex.face (A j)) =
      s.sup (fun j => stdSimplex.face (S ⊓ A j)) := by
  simp_rw [← stdSimplex.face_inter_face]
  erw [Finset.sup_eq_iSup, Finset.sup_eq_iSup]
  ext
  simp

private theorem univ {ι : Type} [Fintype ι] {X : SmallSSet} (A : ι → X.Subcomplex) :
    Finset.univ.sup A = ⨆ i, A i := by
  erw [Finset.sup_eq_iSup]
  simp

variable {T : SmallSSet ⥤ C}
variable (Δok : ∀ {m n : SimplexCategory} (f : m ⟶ n),
  WeakEq (T.map (stdSimplex.map f)))

variable {n : ℕ}

include Δok in
theorem sendsToWeakEq_face (S : Finset (Fin (n + 1))) (hs : S.Nonempty) :
    WeakEq (T.map (stdSimplex.face S).ι) := by
  obtain ⟨m, hm⟩ : ∃ m, S.card = m+1 :=
    ⟨S.card - 1, (Nat.sub_add_cancel (Finset.card_pos.mpr hs)).symm⟩
  let e := stdSimplex.isoOfRepresentableBy
    (stdSimplex.faceRepresentableBy.{0} S m (S.orderIsoOfFin hm))
  obtain ⟨f, hf⟩ := stdSimplex.map_surjective (e.hom ≫ (stdSimplex.face S).ι)
  apply (WeakEq.iso (T.map e.hom)).right.mp
  rw [← T.map_comp, ← hf]
  exact Δok f

variable [HasCofFactorization C] [CofCategory C] [PreservesColimitsOfSize.{0, 0} T]
  (p : PreservesCof T)
include p

theorem sendsToWeakEq_union {X : SmallSSet} (A B : X.Subcomplex)
    (a : WeakEq (T.map A.ι)) (b : WeakEq (T.map B.ι))
    (c : WeakEq (T.map (A ⊓ B).ι)) :
    WeakEq (T.map (A ⊔ B).ι) := by
  have sq : Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  have : (cof C ⊓ equivs C).IsStableUnderCobaseChange := CofCategory.push
  have h : WeakEq (T.map (Subcomplex.homOfLE (show A ≤ A ⊔ B from le_sup_left))) := by
    suffices (cof C ⊓ equivs C)
        (T.map (Subcomplex.homOfLE (show A ≤ A ⊔ B from le_sup_left))) from this.2

    refine of_isPushout (sq.isPushout.map T)
      ⟨p.map ((cof_iff _).mpr inferInstance), b.left.mp ?_⟩
    rwa [← T.map_comp, Subcomplex.homOfLE_ι]
  apply h.right.mp
  rwa [← T.map_comp, Subcomplex.homOfLE_ι]

include Δok

theorem sendsToWeakEq_faces (i : Fin (n + 1)) {ι : Type} {s : Finset ι}
    (hs : s.Nonempty) (A : ι → Finset (Fin (n + 1)))
    (h : ∀ k, i ∈ A k) :
    WeakEq (T.map (s.sup (fun k => stdSimplex.face (A k))).ι) := by
  induction hs using Finset.Nonempty.cons_induction generalizing A with
  | singleton k =>
    rw [Finset.sup_singleton]
    exact sendsToWeakEq_face Δok (A k) ⟨i, h k⟩
  | cons k s _ _ ih =>
    rw [Finset.sup_cons]
    refine sendsToWeakEq_union p _ _ (sendsToWeakEq_face Δok (A k) ⟨i, h k⟩) (ih A h) ?_
    rw [inter_faces]
    exact ih (fun j => A k ⊓ A j) (fun j => Finset.mem_inter.mpr ⟨h k, h j⟩)

theorem sendsToWeakEq_horn (n : ℕ) (i : Fin (n + 2)) :
    WeakEq (T.map (Λ[n + 1, i]).ι) := by
  classical
  rw [horn_eq_iSup]
  let ι := ↥(({i}ᶜ : Set (Fin (n+2))))
  have hi : Nonempty ι := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, hj⟩

  have hf :=
    sendsToWeakEq_faces Δok p i Finset.univ_nonempty (fun j : ι => {j.1}ᶜ) (fun j =>
      Finset.mem_compl.mpr (fun e => j.2 (Finset.mem_singleton.mp e).symm))
  rwa [univ] at hf

theorem preservesTrivialCof_ss [HasColimitsOfSize.{0, 0} C] : PreservesTrivialCof T :=
  ⟨p, anodyne_le (cellular_trivial.pull (PreservesConnectedColimits.of_preserves T))
    (fun n i => ⟨p.map ((cof_iff _).mpr inferInstance), sendsToWeakEq_horn Δok p n i⟩)⟩

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG

/-! ## Discrete diagrams -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor

abbrev discreteSSet : Type ⥤ SmallSSet :=
  CategoryTheory.Functor.const SimplexCategoryᵒᵖ

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {X : I ⥤ Type} {Y : J ⥤ Type} {Z : K ⥤ Type}

/-- The total-space map is a weak equivalence. -/
def DiscreteHocolimEquiv (u : I ⥤ J) (f : X ⟶ u ⋙ Y) : Prop :=
  HocolimEquiv (Y := Y ⋙ discreteSSet) u (ho (whiskerRight f discreteSSet))

/-- Predicate on a map over a fixed base. -/
abbrev Resolves {X X' : I ⥤ Type} (f : X ⟶ X') : Prop :=
  DiscreteHocolimEquiv (Y := X') (𝟭 I) f

namespace DiscreteHocolimEquiv

variable {u u' : I ⥤ J} {f : X ⟶ u ⋙ Y} {v : J ⥤ K} {g : Y ⟶ v ⋙ Z}

private lemma seq (u : I ⥤ J) (f : X ⟶ u ⋙ Y) (v : J ⥤ K) (g : Y ⟶ v ⋙ Z) :
    ho (whiskerRight (f ≫ whiskerLeft u g) discreteSSet) =
      ho (whiskerRight f discreteSSet) ≫ res u (ho (whiskerRight g discreteSSet)) := by
  erw [res_ho, ← ho_comp]
  rfl

lemma then_iff (hf : DiscreteHocolimEquiv u f) (v : J ⥤ K) (g : Y ⟶ v ⋙ Z) :
    DiscreteHocolimEquiv (Y := Z) (u ⋙ v) (f ≫ whiskerLeft u g) ↔ DiscreteHocolimEquiv v g := by
  unfold DiscreteHocolimEquiv
  rw [seq]
  exact HocolimEquiv.then_iff hf v _

lemma before_iff (hg : DiscreteHocolimEquiv v g) (u : I ⥤ J) (f : X ⟶ u ⋙ Y) :
    DiscreteHocolimEquiv (Y := Z) (u ⋙ v) (f ≫ whiskerLeft u g) ↔ DiscreteHocolimEquiv u f := by
  unfold DiscreteHocolimEquiv
  rw [seq]
  exact HocolimEquiv.before_iff hg u _

lemma trans (hf : DiscreteHocolimEquiv u f) (hg : DiscreteHocolimEquiv v g) :
    DiscreteHocolimEquiv (Y := Z) (u ⋙ v) (f ≫ whiskerLeft u g) :=
  (hf.then_iff v g).mpr hg

lemma mate_iff (a : u ⟶ u') (f : X ⟶ u ⋙ Y) :
    DiscreteHocolimEquiv u' (f ≫ whiskerRight a Y) ↔ DiscreteHocolimEquiv u f := by
  unfold DiscreteHocolimEquiv
  have e : ho (whiskerRight (f ≫ whiskerRight a Y) discreteSSet) =
      ho (whiskerRight f discreteSSet) ≫ ho (whiskerRight a (Y ⋙ discreteSSet)) := by
    erw [← ho_comp]
    rfl
  rw [e]
  exact HocolimEquiv.mate_iff a _

lemma of_preservesHocolim (f : X ⟶ u ⋙ Y) [IsIso f] (h : PreservesHocolim u (Y ⋙ discreteSSet)) :
    DiscreteHocolimEquiv u f := by
  have : IsIso (ho (whiskerRight f discreteSSet)) :=
    WeakEq.isIso (WeakEq.iso _)
  exact h.hocolimEquiv (ho (whiskerRight f discreteSSet))

lemma pre_iff {X' : I ⥤ Type} {g : X' ⟶ X} (hg : Resolves g) :
    DiscreteHocolimEquiv u (g ≫ f) ↔ DiscreteHocolimEquiv u f :=
  hg.then_iff u f

lemma post_iff {Y' : J ⥤ Type} {g : Y ⟶ Y'} (hg : Resolves g) :
    DiscreteHocolimEquiv (Y := Y') u (f ≫ whiskerLeft u g) ↔ DiscreteHocolimEquiv u f :=
  hg.before_iff u f

end DiscreteHocolimEquiv

namespace Resolves

variable {X' X'' : I ⥤ Type} {f : X ⟶ X'} {g : X' ⟶ X''}

lemma iso (f : X ⟶ X') [IsIso f] : Resolves f :=
  DiscreteHocolimEquiv.of_preservesHocolim _ (PreservesHocolim.id _)

lemma then_iff (h : Resolves f) (g : X' ⟶ X'') :
    Resolves (f ≫ g) ↔ Resolves g :=
  DiscreteHocolimEquiv.pre_iff (u := 𝟭 I) (Y := X'') (f := g) h

lemma before_iff (h : Resolves g) (f : X ⟶ X') :
    Resolves (f ≫ g) ↔ Resolves f :=
  DiscreteHocolimEquiv.post_iff (u := 𝟭 I) (Y := X') (f := f) h

lemma trans (hf : Resolves f) (hg : Resolves g) : Resolves (f ≫ g) :=
  (hf.then_iff g).mpr hg

end Resolves

/-- Induced map on categories of elements. -/
def mapElements (u : I ⥤ J) (f : X ⟶ u ⋙ Y) : X.Elements ⥤ Y.Elements :=
  f.mapElements ⋙ Functor.Elements.precomp u Y

end

end OAI.CategoryTheory.DG
