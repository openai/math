import Mathlib.CategoryTheory.Localization.FiniteProducts
import OAI.CategoryTheory.DG.HomotopyFinality

/-!
We compare nerves and products and study maps into the nerve in the homotopy category.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace SimplicialHomotopy

open SSet Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel

open MonoidalCategory CartesianMonoidalCategory

variable {D : Type}

private abbrev cut (d : D) (X : D → SmallSSet) : {i // i ≠ d} → SmallSSet :=
  fun i => X i.1

private def splitFactor (d : D) (X : D → SmallSSet) :
    ∏ᶜ X ⟶ X d ⊗ ∏ᶜ cut d X :=
  lift (Pi.π X d) (Pi.lift fun i => Pi.π X i.1)

local instance (d : D) (X : D → SmallSSet) : IsIso (splitFactor d X) := by
  classical
  let leg (i : D) : X d ⊗ ∏ᶜ cut d X ⟶ X i :=
    if h : i = d then fst _ _ ≫ eqToHom (congrArg X h.symm) else
      snd _ _ ≫ Pi.π (cut d X) ⟨i, h⟩
  have l : leg d = fst _ _ := by simp [leg]
  refine ⟨Pi.lift leg, Pi.hom_ext _ _ (fun i => ?_),
    CartesianMonoidalCategory.hom_ext _ _ ?_ (Pi.hom_ext _ _ (fun i => ?_))⟩
  · erw [assoc, Pi.lift_comp_π, id_comp]
    by_cases h : i = d
    · subst i
      rw [l, splitFactor, lift_fst]
    · simp only [leg, dite_eq_right h, ← assoc, splitFactor, lift_snd, Pi.lift_comp_π]
  · erw [assoc, splitFactor, lift_fst, Pi.lift_comp_π, l, id_comp]
  · erw [assoc (Pi.lift _) (splitFactor ..), splitFactor, lift_snd, assoc, Pi.lift_comp_π,
      Pi.lift_comp_π, id_comp]
    simp only [leg, dite_eq_right i.2]

private theorem splitFactor_eq (d : D) {X Y : D → SmallSSet} (f : ∀ i, X i ⟶ Y i) :
    Limits.Pi.map f ≫ splitFactor d Y =
      splitFactor d X ≫ (f d ⊗ₘ Limits.Pi.map (fun i : {i // i ≠ d} => f i.1)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [assoc, splitFactor, lift_fst, tensorHom_fst, lift_fst_assoc, Pi.map_π]
  · simp only [assoc, splitFactor, lift_snd, tensorHom_snd, lift_snd_assoc]
    apply Pi.hom_ext; intro i
    erw [assoc, Pi.lift_comp_π, Pi.map_π, assoc, Pi.map_π, Pi.lift_comp_π_assoc]

private theorem weakEq_pi_aux [Fintype D] {X Y : D → SmallSSet}
    (f : ∀ i, X i ⟶ Y i) (h : ∀ i, WeakEq (f i)) : WeakEq (Limits.Pi.map f) := by
  classical
  induction hn : Fintype.card D using Nat.strong_induction_on generalizing D with
  | h n ih =>
    cases isEmpty_or_nonempty D with
    | inl he =>
      have : IsIso (Limits.Pi.map f) :=
        ⟨Pi.lift (fun i => isEmptyElim i), Pi.hom_ext _ _ (fun i => isEmptyElim i),
          Pi.hom_ext _ _ (fun i => isEmptyElim i)⟩
      exact WeakEq.iso _
    | inr he =>
      obtain ⟨d⟩ := he
      apply (WeakEq.iso (splitFactor d Y)).left.mp
      rw [splitFactor_eq]
      apply (WeakEq.iso _).comp
      apply weakEq_tensor (h d)
      refine ih _ ?_ _ (fun i : {i // i ≠ d} => h i.1) rfl
      rw [← hn]
      exact Fintype.card_subtype_lt (x := d) (by simp)

theorem weakEq_pi_map [Finite D] {X Y : D → SmallSSet}
    (f : ∀ i, X i ⟶ Y i) (h : ∀ i, WeakEq (f i)) : WeakEq (Limits.Pi.map f) :=
  letI := Fintype.ofFinite D
  weakEq_pi_aux f h

theorem weakEq_finite_products :
    (equivs SmallSSet).IsStableUnderFiniteProducts := by
  change (_root_.HomotopicalAlgebra.weakEquivalences SmallSSet).IsStableUnderFiniteProducts
  exact ⟨fun D _ => MorphismProperty.IsStableUnderProductsOfShape.mk _ _
    (fun _ _ _ _ f => weakEq_pi_map f)⟩

theorem cone_compare {X Y : I ⥤ SmallSSet} (c : Cone X) {d : Cone Y}
    (hd : IsHolim (ho d.π)) {f : X ⟶ Y} (hf : WeakEq f)
    (p : c.pt ⟶ d.pt)
    (w : ∀ i, p ≫ d.π.app i = c.π.app i ≫ f.app i) :
    IsHolim (ho c.π) ↔ WeakEq p := by
  have := hf.isIso
  have e : hoConst I (ho p) ≫ ho d.π = ho c.π ≫ ho f := by
    rw [hoConst_ho, ← ho_comp, ← ho_comp]
    exact congrArg ho (NatTrans.ext (funext w))
  rw [show WeakEq p ↔ IsIso (ho p) from ⟨WeakEq.isIso, sat _⟩, ← hd.pre_iff, e]
  exact ⟨fun h => h.post _, fun h => by
    have := h.post (inv (ho f))
    rwa [assoc, IsIso.hom_inv_id, comp_id] at this⟩

theorem isHolim_of_stable [(equivs SmallSSet).IsStableUnderLimitsOfShape I]
    {X : I ⥤ SmallSSet} {c : Cone X} (hc : IsLimit c) :
    IsHolim (ho c.π) := by
  obtain ⟨Y, f, hf, k⟩ := inject X
  let d := limit.isLimit Y
  exact (cone_compare c (injectivelyFibrant_limit k) hf (IsLimit.map c d f)
      (IsLimit.map_π c d f)).mpr
    (MorphismProperty.IsStableUnderLimitsOfShape.condition
      (W := equivs SmallSSet) X Y c _ hc d f hf _ (IsLimit.map_π c d f))

theorem finite_isHolim [Finite D] {X : Discrete D ⥤ SmallSSet}
    {c : Cone X} (h : IsLimit c) : IsHolim (ho c.π) :=
  have := weakEq_finite_products
  isHolim_of_stable h

theorem finite_cone_iff [Finite D] {X : Discrete D ⥤ SmallSSet} (c : Cone X) :
    IsHolim (ho c.π) ↔ WeakEq (limit.lift X c) :=
  cone_compare c (finite_isHolim (limit.isLimit X)) (WeakEq.id X)
    (limit.lift X c) (fun i => (limit.lift_π c i).trans (comp_id _).symm)

theorem finite_fan_iff [Finite D] {X : D → SmallSSet} {x : SmallSSet} (p : ∀ i, x ⟶ X i) :
    IsHolim (ho (Fan.mk x p).π) ↔ WeakEq (Pi.lift p) :=
  finite_cone_iff _

theorem cocone_compare {X Y : I ⥤ SmallSSet} {c : Cocone X}
    (hc : IsHocolim (ho c.ι)) (d : Cocone Y) {f : X ⟶ Y} (hf : WeakEq f)
    (p : c.pt ⟶ d.pt)
    (w : ∀ i, c.ι.app i ≫ p = f.app i ≫ d.ι.app i) :
    IsHocolim (ho d.ι) ↔ WeakEq p := by
  have := hf.isIso
  have e : ho c.ι ≫ hoConst I (ho p) = ho f ≫ ho d.ι := by
    rw [hoConst_ho, ← ho_comp, ← ho_comp]
    exact congrArg ho (NatTrans.ext (funext w))
  rw [show WeakEq p ↔ IsIso (ho p) from ⟨WeakEq.isIso, sat _⟩, ← hc.post_iff, e]
  exact ⟨fun h => h.pre _, fun h => by
    have := h.pre (inv (ho f))
    rwa [IsIso.inv_hom_id_assoc] at this⟩

theorem isHocolim_of_stable [(equivs SmallSSet).IsStableUnderColimitsOfShape I]
    {X : I ⥤ SmallSSet} {c : Cocone X} (hc : IsColimit c) :
    IsHocolim (ho c.ι) := by
  let f := augment.app X
  have hf : WeakEq f := weakEq_augment X
  let d := colimit.isColimit ((cofibrantReplacement _).obj X)
  exact (cocone_compare ((cofibrant_replacement X).isCocone d) c hf
    (d.map c f) (d.ι_map c f)).mpr
    (MorphismProperty.IsStableUnderColimitsOfShape.condition
      (W := equivs SmallSSet) _ X _ c d hc f hf _ (d.ι_map c f))

theorem discrete_isHocolim {X : Discrete D ⥤ SmallSSet} {c : Cocone X} (h : IsColimit c) :
    IsHocolim (ho c.ι) :=
  have := weakEq_coprod D
  isHocolim_of_stable h

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG

/-! ## Testing products of spaces -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category

open Function
namespace SimplicialPostcomp

variable {I : Type} {X Y : SmallSSet}

def send (g : DerivedHom X Y) {Z : SmallSSet} (f : DerivedHom Z X) : DerivedHom Z Y :=
  f ≫ g

private lemma subsetProbe {C : Type*} [Category* C] {F : Discrete I ⥤ C} {c : Cone F}
    (hc : IsLimit c) (Z : C) :
    Bijective (fun (f : Z ⟶ c.pt) (i : I) => f ≫ c.π.app ⟨i⟩) :=
  ⟨fun _ _ e => hc.hom_ext (fun ⟨i⟩ => congrFun e i), fun p =>
    let d : Cone F := ⟨Z, Discrete.natTrans (fun _ => p _)⟩
    ⟨hc.lift d, funext fun i => hc.fac d ⟨i⟩⟩⟩

lemma subsetProbe_ho [Finite I] {F : Discrete I ⥤ SmallSSet} {c : Cone F}
    (hc : IsLimit c) (Z : SmallSSet) :
    Bijective (fun (f : DerivedHom Z c.pt) (i : I) => send (ho (c.π.app ⟨i⟩)) f) :=
  have := SimplicialHomotopy.weakEq_finite_products
  have := Localization.preservesProductsOfShape (equivs SmallSSet).Q (equivs SmallSSet) I
  subsetProbe (isLimitOfPreserves (equivs SmallSSet).Q hc) ((equivs SmallSSet).Q.obj Z)

lemma bij (g : DerivedHom X Y) [IsIso g] (Z : SmallSSet) :
    Bijective (fun f : DerivedHom Z X => send g f) :=
  ⟨fun _ _ => (cancel_mono g).mp, fun k =>
    ⟨k ≫ inv g, by simp only [send, assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩

lemma weakEq (g : X ⟶ Y) (h : ∀ Z, Bijective (fun f : DerivedHom Z X => send (ho g) f)) :
    WeakEq g := by
  obtain ⟨k, e⟩ := (h Y).2 (𝟙 _)
  change k ≫ ho g = _ at e
  refine SimplicialHomotopy.sat _ ⟨k, (h X).1 ?_, e⟩
  simp only [send, assoc, e, Category.comp_id, Category.id_comp]

lemma cancel {A B C : Type*} {f : A → B} {g : B → C}
    (hg : Bijective g) (h : Bijective (g ∘ f)) : Bijective f :=
  ⟨fun _ _ e => h.1 (congrArg g e), fun b =>
    let ⟨a, e⟩ := h.2 (g b)
    ⟨a, hg.1 e⟩⟩

lemma weakEq_pi [Finite I] {Y : I → SmallSSet} (p : ∀ i, X ⟶ Y i)
    (h : ∀ Z, Bijective (fun f : DerivedHom Z X => fun i => send (ho (p i)) f)) :
    WeakEq (Pi.lift p) := by
  refine weakEq _ (fun Z => cancel (subsetProbe_ho (limit.isLimit (Discrete.functor Y)) Z) ?_)
  convert! h Z using 1
  ext f i
  change (_ ≫ ho (Pi.lift p)) ≫ ho (Pi.π _ i) = _ ≫ _
  erw [assoc, ← ho_comp, Pi.lift_comp_π]

def TerminalUpToHomotopy (X : SmallSSet) : Prop := ∀ Z : SmallSSet, ∃! _ : DerivedHom Z X, True

lemma terminalUpToHomotopy_terminal : TerminalUpToHomotopy (⊤_ SmallSSet) :=
  fun Z => ⟨ho (terminal.from _), trivial, fun _ _ =>
    (subsetProbe_ho (limit.isLimit (Discrete.functor (fun i : PEmpty => i.elim))) Z).1
      (funext fun i => i.elim)⟩

lemma TerminalUpToHomotopy.iso (h : TerminalUpToHomotopy X) (g : DerivedHom X Y) [IsIso g] :
    TerminalUpToHomotopy Y := by
  intro Z
  obtain ⟨z, _, k⟩ := h Z
  exact ⟨_, trivial, fun y _ =>
    let ⟨x, e⟩ := (bij g Z).2 y
    e.symm.trans (congrArg (send g) (k x trivial))⟩

lemma terminalUpToHomotopy_iff (X : SmallSSet) :
    TerminalUpToHomotopy X ↔ WeakEq (terminal.from X) := by
  constructor
  · intro h
    apply weakEq _
    exact fun Z => ⟨fun _ _ _ => (h Z).unique trivial trivial,
      fun _ => ⟨(h Z).choose, (terminalUpToHomotopy_terminal Z).unique trivial trivial⟩⟩
  · intro h
    have := h.isIso
    exact terminalUpToHomotopy_terminal.iso (inv (ho (terminal.from X)))

variable (C : I → Type) [∀ i, SmallCategory (C i)]

private def fan : Fan (fun i => Cat.of (C i)) :=
  Fan.mk (Cat.of ((i : I) → C i)) (fun i => ⟨Pi.eval _ i⟩)

private def valid : IsLimit (fan C) :=
  Fan.IsLimit.mk _
    (fun s => ⟨pi' (C := C) (fun i => (s.proj i).toFunctor)⟩)
    (fun _ _ => rfl)
    (fun _ _ h =>
      Cat.Hom.ext <| congrArg (pi' (C := C))
        (funext fun i => congrArg Cat.Hom.toFunctor (h i)))

lemma nerve_pi [Finite I] (Z : SmallSSet) :
    Bijective (fun f : DerivedHom Z (nerve ((i : I) → C i)) =>
      fun i => send (ho (nerveMap (Pi.eval C i))) f) :=
  subsetProbe_ho (isLimitOfPreserves nerveFunctor (valid C)) Z

variable {C} {L M N : Type} [SmallCategory L] [SmallCategory M] [SmallCategory N]
  {Z : SmallSSet}

abbrev MapToNerve (Z : SmallSSet) (L : Type) [SmallCategory L] := DerivedHom Z (nerve L)

def move (u : L ⥤ M) : MapToNerve Z L → MapToNerve Z M :=
  send (ho (nerveMap u))

lemma move_comp (u : L ⥤ M) (v : M ⥤ N) (p : MapToNerve Z L) :
    move (u ⋙ v) p = move v (move u p) := by
  unfold move send; erw [assoc, ← ho_comp]; rfl

lemma move_hom {u v : L ⥤ M} (α : u ⟶ v) (p : MapToNerve Z L) :
    move u p = move v p := by
  unfold move; rw [ho_nerveMap α]

lemma move_weakEq {u : L ⥤ M} (h : WeakEq (nerveMap u)) (Z : SmallSSet) :
    Bijective (move u : MapToNerve Z L → MapToNerve Z M) :=
  have := h.isIso
  bij _ Z

lemma move_bij (u : L ⥤ M) [u.IsEquivalence] (Z : SmallSSet) :
    Bijective (move u : MapToNerve Z L → MapToNerve Z M) :=
  move_weakEq (weakEq_nerveMap_equivalence _) Z

lemma unique_mapToNerve (h : Aspheric L) (Z : SmallSSet) : ∃! _ : MapToNerve Z L, True :=
  (terminalUpToHomotopy_iff _).mpr h Z

end SimplicialPostcomp

open SimplicialPostcomp

lemma aspheric_pi {I : Type} [Finite I] (C : I → Type) [∀ i, SmallCategory (C i)]
    (h : ∀ i, Aspheric (C i)) : Aspheric ((i : I) → C i) := by
  apply (terminalUpToHomotopy_iff _).mp
  intro Z
  have k (i : I) := (terminalUpToHomotopy_iff _).mpr (h i) Z
  obtain ⟨f, _⟩ := (nerve_pi C Z).2 (fun i => (k i).choose)
  exact ⟨f, trivial, fun _ _ => (nerve_pi C Z).1 (funext fun i => (k i).unique trivial trivial)⟩

end

end OAI.CategoryTheory.DG
