import OAI.CategoryTheory.StrictBar.FreeExpansions
import OAI.CategoryTheory.StrictBar.MarkedStrands

/-!
Markings on matched expansions encode the colors of paired pins and the surviving loose pins.
-/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open DG.SimplicialTotal (SimplexOp)

variable {x y z : WeightedSites C true} {n m k : SimplexOp}

abbrev dimension (n : SimplexOp) := n.unop.len

abbrev levelMap (φ : n ⟶ m) : Level (dimension m) → Level (dimension n) :=
  φ.unop.toOrderHom

lemma levelMap_mono (φ : n ⟶ m) : Monotone (levelMap φ) :=
  φ.unop.toOrderHom.monotone

structure DecoratedExpansion (n : SimplexOp) (M : State x) extends MatchedExpansion M.toMatching
    (dimension n) where
  strandMarks : StrandMarks toStrandExtension.context
  marked_iff (i) :
    i ∈ strandMarks.val ↔ ∃ p, p ∉ M.dark ∧ (toMatchedExpansion.plug p).val = i

namespace DecoratedExpansion

variable {M : State x} {N : State y} {R : State z}
  (A : DecoratedExpansion n M) (B : DecoratedExpansion m N) (H : DecoratedExpansion k R)

abbrev markedContext := StrandMarks.next A.strandMarks

lemma plug_marked_iff (p) :
    (A.plug p).val ∈ A.markedContext.marked ↔ p ∉ M.dark := by
  rw [show A.markedContext.marked = A.strandMarks.val from rfl, A.marked_iff]
  constructor
  · rintro ⟨q, t, e⟩
    rcases (A.same ..).mp (Subtype.ext e) with rfl|rfl
    · exact t
    · rwa [M.dark_peer]
  · exact fun t => ⟨_, t, rfl⟩

abbrev model (n : SimplexOp) (M : State x) : DecoratedExpansion n M where
  toMatchedExpansion := MatchedExpansion.std M.toMatching (dimension n)

  strandMarks :=
    let L := MatchedExpansion.std M.toMatching (dimension n)
    ⟨{i | ∃ p, p ∉ M.dark ∧ (L.plug p).val = i}, by
      rintro _ ⟨p, _, rfl⟩; exact L.strandSlots _⟩
  marked_iff _ := Iff.rfl

abbrev inclStrands : (unmarkedSites C).obj x ⟶ A.markedContext :=
  ⟨A.fill, fun _ _ _ h => False.elim h⟩

lemma strict_drop : MarkedContext.Strict A.markedContext ((unmarkedSites C).obj x) A.drop := by
  intro i j w
  refine iff_of_false (fun h => ?_) id
  obtain ⟨p, _, e⟩ := (A.marked_iff _).mp h
  exact A.ne j _ (e.trans (A.fromSite w)).symm

abbrev forgetStrands : A.markedContext ⟶ (unmarkedSites C).obj x :=
  ⟨A.drop, fun _ _ w => (A.strict_drop w).mp⟩

lemma proj_forgetStrands : Projects A.forgetStrands := ⟨A.strandProjection.proj, A.strict_drop⟩

lemma inclStrands_forgetStrands : A.inclStrands ≫ A.forgetStrands = 𝟙 _ :=
  MarkedContext.arrow_ext A.ok

lemma inclStrands_active : Active A.inclStrands := section_active A.inclStrands_forgetStrands

lemma baseSlot_all (h : x.Portless) (s : Slot A.markedContext) : ∃ i, s = A.baseSlot i :=
  (A.all_slots s).resolve_right (by
    rintro (⟨p,_,_⟩|⟨p,_⟩) <;> exact (Pin.empty h).false p)

lemma inclStrands_iso (h : x.Portless) : IsIso A.inclStrands := by
  have l : live A.forgetStrands = Set.univ := Set.eq_univ_of_forall fun s => by
    obtain ⟨i, rfl⟩ := A.baseSlot_all h s
    exact ⟨i, A.baseSlot_slotMap i⟩
  obtain ⟨e, t⟩ := HasProjections.proj_unique (proj_id _) A.proj_forgetStrands (by rw [l, live_id])
  rw [id_comp] at t
  have : IsIso A.forgetStrands := by rw [← t]; infer_instance
  exact ⟨A.forgetStrands,A.inclStrands_forgetStrands,by rw [← cancel_mono A.forgetStrands,assoc,A.inclStrands_forgetStrands,
    comp_id, id_comp]⟩

lemma portless (h : IsEmpty (Slot x)) : x.Portless :=
  fun i => (h.false i).elim

lemma blank (h : IsEmpty (Slot x)) : IsEmpty (Slot A.markedContext) :=
  ⟨fun s => h.false (A.baseSlot_all (portless h) s).choose⟩

variable {f : x ⟶ y}

lemma extensionMap_exists (φ : n ⟶ m) (t : CompatibleStates f M N) :
    ∃ g : A.markedContext ⟶ B.markedContext, A.CompatibleExtension B.toMatchedExpansion f
      (levelMap φ) g.context := by
  obtain ⟨a, r⟩ := A.exists_compatibleExtension B.toMatchedExpansion f (levelMap_mono φ)
  refine ⟨⟨a, ?_⟩, r⟩
  intro i j w h
  obtain ⟨p, k, rfl⟩ := (A.marked_iff _).mp h
  have l := (r.live_plug (levelMap_mono φ) t p).mp ⟨_, w⟩
  obtain ⟨q, rfl⟩ := t.pale_live k l
  rw [r.slotMap_plug (levelMap_mono φ) t, Option.some.injEq] at w
  exact w ▸ (B.plug_marked_iff q).mpr (t.pale k)

def extensionMap (φ : n ⟶ m) (t : CompatibleStates f M N) : A.markedContext ⟶ B.markedContext :=
  (A.extensionMap_exists B φ t).choose

lemma compatibleExtension (φ : n ⟶ m) (t : CompatibleStates f M N) :
    A.CompatibleExtension B.toMatchedExpansion f (levelMap φ) (A.extensionMap B φ t).context :=
  (A.extensionMap_exists B φ t).choose_spec

lemma eq_extensionMap (φ : n ⟶ m) (t : CompatibleStates f M N) {a : A.markedContext ⟶
      B.markedContext}
    (h : A.CompatibleExtension B.toMatchedExpansion f (levelMap φ) a.context) : a =
      A.extensionMap B φ t :=
  MarkedContext.arrow_ext (h.unique (A.compatibleExtension B φ t))

lemma extensionMap_id : A.extensionMap A (𝟙 n) (.id M) = 𝟙 A.markedContext :=
  (A.eq_extensionMap _ _ _ (.id _)).symm

lemma extensionMap_comp {g : y ⟶ z} (φ : n ⟶ m) (ψ : m ⟶ k)
    (t : CompatibleStates f M N) (u : CompatibleStates g N R) :
    A.extensionMap B φ t ≫ B.extensionMap H ψ u = A.extensionMap H (φ ≫ ψ) (t.comp u) :=
  A.eq_extensionMap H (φ ≫ ψ) (t.comp u) ((A.compatibleExtension B φ t).comp
      (B.compatibleExtension H ψ u) u)

lemma extensionMap_inclStrands (φ : n ⟶ m) (t : CompatibleStates f M N) :
    A.inclStrands ≫ A.extensionMap B φ t = (unmarkedSites C).map f ≫ B.inclStrands :=
  MarkedContext.arrow_ext (A.compatibleExtension B φ t).square

lemma extensionMap_active (φ : n ⟶ m) (t : CompatibleStates f M N) (h : Active f) :
    Active (A.extensionMap B φ t) :=
  (A.compatibleExtension B φ t).active (levelMap_mono φ) h

lemma extensionMap_splays {g : x ⟶ z} (φ : n ⟶ m) (ψ : n ⟶ k)
    (t : CompatibleStates f M N) (u : CompatibleStates g M R) (c : Complementary f g) :
    Complementary (A.extensionMap B φ t) (A.extensionMap H ψ u) :=
  (A.compatibleExtension B φ t).compl (levelMap_mono φ) (A.compatibleExtension H ψ u)
    (levelMap_mono ψ) c

lemma extensionMap_slotMap (φ : n ⟶ m) (t : CompatibleStates f M N) (p) :
    slotMap (A.extensionMap B φ t) (A.plug (pullPin f p)).val = some (B.plug p).val :=
  (A.compatibleExtension B φ t).slotMap_plug (levelMap_mono φ) t p

variable {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)

abbrev mirrorExtension : DecoratedExpansion n (M.mirrorExtension s hs) where
  toMatchedExpansion := A.toMatchedExpansion.mirrorExtension s hs
  strandMarks :=
    let r := (MarkedContext.mirrorIndex s hs).obj A.markedContext
    ⟨r.marked, r.strandSlots⟩
  marked_iff _ := (A.marked_iff _).trans ⟨
    fun ⟨p, h, e⟩ => ⟨mirrorPin s hs x p, h, e⟩,
    fun ⟨q, h, e⟩ => ⟨(mirrorPin s hs x).symm q, h, e⟩⟩

lemma mirrorExtension_extensionMap (φ : n ⟶ m) (t : CompatibleStates f M N) :
    (MarkedContext.mirrorIndex s hs).map (A.extensionMap B φ t) =
      (A.mirrorExtension s hs).extensionMap (B.mirrorExtension s hs) φ (t.mirrorExtension s hs) :=
  (A.mirrorExtension s hs).eq_extensionMap (B.mirrorExtension s hs) φ (t.mirrorExtension s hs)
    ((A.compatibleExtension B φ t).mirrorExtension s hs t)

end DecoratedExpansion

end

/-! `DecoratedExpansion` lines and branches. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace DecoratedExpansion

open DG.SimplicialTotal (SimplexOp)

variable {x y z : WeightedSites C true} {n m k : SimplexOp}
  {M : State x} {N : State y} {R : State z}
  (P : SplitDiagram (MarkedContext C) DG.DGCat)
  (A : DecoratedExpansion n M) (B : DecoratedExpansion m N) (H : DecoratedExpansion k R)

abbrev term := P.obj A.markedContext

variable {f : x ⟶ y}

def componentMap (φ : n ⟶ m) (t : CompatibleStates f M N) (a : Active f) : A.term P ⟶ B.term P :=
  P.map (A.extensionMap_active B φ t a)

def splitComponent {g : x ⟶ z} (φ : n ⟶ m) (ψ : n ⟶ k) (t : CompatibleStates f M N)
    (u : CompatibleStates g M R) (c : Complementary f g) : A.term P ⟶ B.term P ⊗ H.term P :=
  P.fork (A.extensionMap_splays B H φ ψ t u c)

def inclComponent : P.obj ((unmarkedSites C).obj x) ⟶ A.term P :=
  P.map A.inclStrands_active

lemma inclComponent_iso (h : x.Portless) : IsIso (A.inclComponent P) :=
  have := A.inclStrands_iso h
  P.map_iso _

lemma inclComponent_obj (h : AdmissibleReduction P) : Function.Bijective (A.inclComponent P).obj :=
  h.section_bij A.strandProjection A.inclStrands_forgetStrands

lemma componentMap_id : A.componentMap P A (𝟙 n) (.id M) (.id x) = 𝟙 _ := by
  simp only [componentMap, extensionMap_id, P.map_id]

@[reassoc]
lemma componentMap_comp {g : y ⟶ z} (φ : n ⟶ m) (ψ : m ⟶ k)
    (t : CompatibleStates f M N) (u : CompatibleStates g N R) (a : Active f) (b : Active g) :
    A.componentMap P B φ t a ≫ B.componentMap P H ψ u b =
      A.componentMap P H (φ ≫ ψ) (t.comp u) (a.comp b) := by
  simp only [componentMap, ← P.map_comp, extensionMap_comp]

@[reassoc]
lemma inclComponent_componentMap (φ : n ⟶ m) (t : CompatibleStates f M N) (a : Active f) :
    A.inclComponent P ≫ A.componentMap P B φ t a =
      ((bare C).obj P).map a ≫ B.inclComponent P := by
  change _ = P.map ((unmarkedSites_trim C).preservesSlots.active a) ≫ _
  simp only [inclComponent, componentMap, ← P.map_comp, extensionMap_inclStrands]

variable {g : x ⟶ z}

@[reassoc]
lemma splitComponent_pre {w : WeightedSites C true} {J : State w} {l} (S : DecoratedExpansion l J)
    {r : w ⟶ x} (α : l ⟶ n) (s : CompatibleStates r J M) (a : Active r)
    (φ : n ⟶ m) (ψ : n ⟶ k) (t : CompatibleStates f M N)
    (u : CompatibleStates g M R) (c : Complementary f g) :
    S.componentMap P A α s a ≫ A.splitComponent P B H φ ψ t u c =
      S.splitComponent P B H (α ≫ φ) (α ≫ ψ) (s.comp t) (s.comp u) (c.pre a) := by
  simp only [splitComponent, componentMap, P.fork_pre, extensionMap_comp]

@[reassoc]
lemma splitComponent_post {d e : WeightedSites C true} {S : State d} {T : State e} {l r}
    (D : DecoratedExpansion l S) (E : DecoratedExpansion r T) {p : y ⟶ d} {q : z ⟶ e}
    (φ : n ⟶ m) (ψ : n ⟶ k) (t : CompatibleStates f M N)
    (u : CompatibleStates g M R) (c : Complementary f g)
    (α : m ⟶ l) (β : k ⟶ r) (v : CompatibleStates p N S) (w : CompatibleStates q R T)
    (a : Active p) (b : Active q) :
    A.splitComponent P B H φ ψ t u c ≫ (B.componentMap P D α v a ⊗ₘ H.componentMap P E β w b) =
      A.splitComponent P D E (φ ≫ α) (ψ ≫ β) (t.comp v) (u.comp w) (c.post a b) := by
  simp only [splitComponent, componentMap, ← P.fork_post, extensionMap_comp]

@[reassoc]
lemma inclComponent_splitComponent
    (φ : n ⟶ m) (ψ : n ⟶ k) (t : CompatibleStates f M N)
    (u : CompatibleStates g M R) (c : Complementary f g) :
    A.inclComponent P ≫ A.splitComponent P B H φ ψ t u c =
      ((bare C).obj P).fork c ≫ (B.inclComponent P ⊗ₘ H.inclComponent P) := by
  rw [show ((bare C).obj P).fork c = _ from
    (unmarkedSites_trim C).preservesSlots.toPreservesCuts.pull_fork P c]
  exact P.fork_natural _ _ _ _ _ (A.extensionMap_inclStrands ..) (A.extensionMap_inclStrands ..)

end DecoratedExpansion

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open Limits
open DG.SimplicialTotal (SimplexOp)

variable {x : WeightedSites C true} {n : SimplexOp}

noncomputable instance : FinCategory (State x) where
  fintypeObj := Fintype.ofFinite _
  fintypeHom _ _ := Fintype.ofFinite _

instance : IsConnected (State x) :=
  have h (M : State x) : Zigzag M (loose x) :=
    .of_hom_inv (homOfLE M.le_unmarked) (homOfLE M.loose_le)
  zigzag_isConnected (fun M N => (h M).trans (h N).symm)

namespace DecoratedExpansion

variable (P : SplitDiagram (MarkedContext C) DG.DGCat)
  {M N R : State x}
  (A : DecoratedExpansion n M) (B : DecoratedExpansion n N) (H : DecoratedExpansion n R)

abbrev changeTo (h : M ≤ N) : A.term P ⟶ B.term P :=
  A.componentMap P B (𝟙 n) (compatibleStates_id.mpr h) (.id x)

@[reassoc]
lemma change_trans (h : M ≤ N) (k : N ≤ R) :
    A.changeTo P B h ≫ B.changeTo P H k = A.changeTo P H (h.trans k) := by
  simp only [changeTo, componentMap_comp, id_comp]

lemma change_id : A.changeTo P A le_rfl = 𝟙 _ :=
  A.componentMap_id _

lemma change_iso (B : DecoratedExpansion n M) : IsIso (A.changeTo P B le_rfl) :=
  ⟨B.changeTo P A le_rfl, by rw [change_trans, change_id], by rw [change_trans, change_id]⟩

@[reassoc]
lemma change_inclComponent (h : M ≤ N) :
    A.inclComponent P ≫ A.changeTo P B h = B.inclComponent P := by
  rw [changeTo, inclComponent_componentMap, SplitDiagram.map_id, id_comp]

def stateDiagram (n : SimplexOp) (x : WeightedSites C true) : State x ⥤ DG.DGCat where
  obj M := (model n M).term P
  map f := (model n _).changeTo P (model n _) (leOfHom f)
  map_id _ := change_id ..
  map_comp f g := (change_trans _ _ _ _ (leOfHom f) (leOfHom g)).symm

def stateLimit (n : SimplexOp) (x : WeightedSites C true) : DGCat :=
  limit (stateDiagram P n x)

abbrev limitProj (n : SimplexOp) (M : State x) :
    stateLimit P n x ⟶ (model n M).term P :=
  limit.π (stateDiagram P n x) M

def componentProj : stateLimit P n x ⟶ A.term P :=
  limitProj P n M ≫ (model n M).changeTo P A le_rfl

lemma model_componentProj : (model n M).componentProj P = limitProj P n M := by
  rw [componentProj, change_id, comp_id]

@[reassoc]
lemma componentProj_change (h : M ≤ N) :
    A.componentProj P ≫ A.changeTo P B h = B.componentProj P := by
  have t : limitProj P n M ≫ (model n M).changeTo P (model n N) h = limitProj P n N :=
    limit.w _ (homOfLE h)
  rw [componentProj, componentProj, ← t, assoc, assoc, change_trans, change_trans]

section

variable (T : DG.DGCat ⥤ DG.DGCat) [PreservesLimitsOfShape (State x) T] {S : DG.DGCat}

lemma image_ext {a b : S ⟶ T.obj (stateLimit P n x)}
    (h : ∀ {M : State x} (A : DecoratedExpansion n M), a ≫ T.map (A.componentProj P) = b ≫
        T.map (A.componentProj P)) :
    a = b :=
  (isLimitOfPreserves T (limit.isLimit (stateDiagram P n x))).hom_ext (fun M => by
    have := h (model n M)
    rw [model_componentProj] at this
    exact this)

lemma image_lift
    (f : ∀ {M : State x} (A : DecoratedExpansion n M), S ⟶ T.obj (A.term P))
    (h : ∀ {M N : State x} (A : DecoratedExpansion n M) (B : DecoratedExpansion n N) (e : M ≤ N),
      f A ≫ T.map (A.changeTo P B e) = f B) :
    ∃ a : S ⟶ T.obj (stateLimit P n x), ∀ {M : State x} (A : DecoratedExpansion n M),
      a ≫ T.map (A.componentProj P) = f A := by
  let c : Cone (stateDiagram P n x ⋙ T) :=
    ⟨S, ⟨fun M => f (model n M), fun M N u =>
      (id_comp _).trans (h (model n M) (model n N) (leOfHom u)).symm⟩⟩
  let l := isLimitOfPreserves T (limit.isLimit (stateDiagram P n x))
  refine ⟨l.lift c, fun {M} A => ?_⟩
  have w : l.lift c ≫ T.map (limitProj P n M) = f (model n M) := l.fac c M
  rw [componentProj, T.map_comp, ← assoc, w, h]

end

variable {S : DG.DGCat}

lemma componentProj_ext {a b : S ⟶ stateLimit P n x}
    (h : ∀ {M : State x} (A : DecoratedExpansion n M), a ≫ A.componentProj P = b ≫
        A.componentProj P) :
    a = b :=
  image_ext P (𝟭 _) h

lemma componentProj_lift (f : ∀ {M : State x} (A : DecoratedExpansion n M), S ⟶ A.term P)
    (h : ∀ {M N : State x} (A : DecoratedExpansion n M) (B : DecoratedExpansion n N) (e : M ≤ N),
      f A ≫ A.changeTo P B e = f B) :
    ∃ a : S ⟶ stateLimit P n x, ∀ {M : State x} (A : DecoratedExpansion n M),
      a ≫ A.componentProj P = f A :=
  image_lift P (𝟭 DG.DGCat) f h

lemma componentProj_iso (h : x.Portless) : IsIso (A.componentProj P) := by
  have inst (N : State x) : Unique (M ⟶ N) :=
    ⟨⟨eqToHom ((State.subsingleton h).allEq M N)⟩, fun _ => Subsingleton.elim ..⟩
  have : IsIso (limitProj P n M) :=
    isIso_π_of_isInitial (IsInitial.ofUnique M) (stateDiagram P n x)
  have := (model n M).change_iso P A
  unfold componentProj
  infer_instance

lemma augmentation_exists (n : SimplexOp) (x : WeightedSites C true) :
    ∃ a : ((bare C).obj P).obj x ⟶ stateLimit P n x, ∀ {M : State x} (A : DecoratedExpansion n M),
      a ≫ A.componentProj P = A.inclComponent P :=
  componentProj_lift P _ (fun A B h => change_inclComponent P A B h)

def augmentation (n : SimplexOp) (x : WeightedSites C true) :=
  (augmentation_exists P n x).choose

@[reassoc]
lemma augmentation_componentProj : augmentation P n x ≫ A.componentProj P = A.inclComponent P :=
  (augmentation_exists ..).choose_spec A

lemma augmentation_iso (n : SimplexOp) (h : x.Portless) : IsIso (augmentation P n x) := by
  let A := model n (loose x)
  have := A.componentProj_iso P h
  have : IsIso (augmentation P n x ≫ A.componentProj P) := by rw [augmentation_componentProj]; exact A.inclComponent_iso P h
  exact IsIso.of_isIso_comp_right _ (A.componentProj P)

open DG.DGCat

lemma augmentation_obj (n : SimplexOp) (x : WeightedSites C true) (m : AdmissibleReduction P) :
    Function.Bijective (augmentation P n x).obj := by
  let L := loose x
  constructor
  · intro a b e
    apply ((model n L).inclComponent_obj P m).1
    rw [← augmentation_componentProj]
    exact congrArg ((model n L).componentProj P).obj e
  intro b
  choose a e using fun M : State x =>
    ((model n M).inclComponent_obj P m).2 (((model n M).componentProj P).obj b)
  have c (M N : State x) (f : M ⟶ N) : a M = a N := by
    apply ((model n N).inclComponent_obj P m).1
    rw [e N, ← (model n M).componentProj_change P _ (leOfHom f),
      ← (model n M).change_inclComponent P _ (leOfHom f)]
    exact congrArg ((model n M).changeTo P (model n N) (leOfHom f)).obj (e M)

  refine ⟨a L, obj_ext (limit.isLimit (stateDiagram P n x)) (fun M => ?_)⟩
  change (limitProj P n M).obj ((augmentation P n x).obj (a L)) = (limitProj P n M).obj b
  rw [constant_of_preserves_morphisms a c L M, ← model_componentProj]
  exact (obj_congr (augmentation_componentProj P (model n M)) _).trans (e M)

lemma componentProj_bij (m : AdmissibleReduction P) :
    Function.Bijective (A.componentProj P).obj := by
  apply (Function.Bijective.of_comp_iff _ (augmentation_obj P n x m)).mp
  change Function.Bijective (augmentation P n x ≫ A.componentProj P).obj
  rw [augmentation_componentProj]
  exact A.inclComponent_obj P m

end DecoratedExpansion

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open Limits
open DG.SimplicialTotal (SimplexOp)

attribute [local instance] left_limits right_limits

namespace DecoratedExpansion

variable {x y z : WeightedSites C true} {n m k : SimplexOp}
  (P : SplitDiagram (MarkedContext C) DG.DGCat)
  (T : DG.DGCat ⥤ DG.DGCat)
  [PreservesLimitsOfShape (State x) T]
  [PreservesLimitsOfShape (State y) T]
  {S : DG.DGCat}

lemma pair_image_ext {a b : S ⟶ T.obj (stateLimit P n x ⊗ stateLimit P m y)}
    (h : ∀ {M : State x} {N : State y} (A : DecoratedExpansion n M) (B : DecoratedExpansion m N),
      a ≫ T.map (A.componentProj P ⊗ₘ B.componentProj P) = b ≫ T.map (A.componentProj P ⊗ₘ B.componentProj P)) :
    a = b := by
  refine image_ext P (tensorRight (stateLimit P m y) ⋙ T) (fun A => ?_)
  refine image_ext P (tensorLeft (A.term P) ⋙ T) (fun B => ?_)
  simp only [Functor.comp_map, assoc, ← T.map_comp]
  simp only [tensorHom_def] at h
  exact h A B

lemma pair_ext {a b : S ⟶ stateLimit P n x ⊗ stateLimit P m y}
    (h : ∀ {M : State x} {N : State y} (A : DecoratedExpansion n M) (B : DecoratedExpansion m N),
      a ≫ (A.componentProj P ⊗ₘ B.componentProj P) = b ≫ (A.componentProj P ⊗ₘ B.componentProj P)) :
    a = b :=
  pair_image_ext P (𝟭 DG.DGCat) h

lemma triple_ext {a b : S ⟶ stateLimit P n x ⊗ stateLimit P m y ⊗ stateLimit P k z}
    (h : ∀ {M : State x} {N : State y} {R : State z}
      (A : DecoratedExpansion n M) (B : DecoratedExpansion m N) (D : DecoratedExpansion k R),
      a ≫ (A.componentProj P ⊗ₘ (B.componentProj P ⊗ₘ D.componentProj P)) =
        b ≫ (A.componentProj P ⊗ₘ (B.componentProj P ⊗ₘ D.componentProj P))) :
    a = b := by
  refine image_ext P (tensorRight (stateLimit P m y ⊗ stateLimit P k z)) (fun A => ?_)
  refine pair_image_ext P (tensorLeft (A.term P)) (fun B D => ?_)
  have e := h A B D
  rw [tensorHom_def, ← assoc, ← assoc] at e
  exact e

lemma pair_lift
    (f : ∀ {M : State x} {N : State y} (A : DecoratedExpansion n M) (B : DecoratedExpansion m N),
        S ⟶ A.term P ⊗ B.term P)

    (h : ∀ {M M' : State x} {N N' : State y}
      (A : DecoratedExpansion n M) (A' : DecoratedExpansion n M') (B : DecoratedExpansion m N) (B' : DecoratedExpansion m N')
      (s : M ≤ M') (t : N ≤ N'),
      f A B ≫ (A.changeTo P A' s ⊗ₘ B.changeTo P B' t) = f A' B') :
    ∃ a : S ⟶ stateLimit P n x ⊗ stateLimit P m y, ∀ {M : State x} {N : State y}
      (A : DecoratedExpansion n M) (B : DecoratedExpansion m N), a ≫ (A.componentProj P ⊗ₘ B.componentProj P) = f A B := by
  have r {M : State x} (A : DecoratedExpansion n M) :
      ∃ a : S ⟶ A.term P ⊗ stateLimit P m y,
        ∀ {N : State y} (B : DecoratedExpansion m N), a ≫ (𝟙 _ ⊗ₘ B.componentProj P) = f A B := by
    simp only [id_tensorHom]
    refine image_lift P (tensorLeft (A.term P)) (fun B => f A B) (fun B B' e => ?_)
    have t := h A A B B' le_rfl e
    rw [change_id, id_tensorHom] at t
    exact t
  choose g hg using @r

  have w {M M' : State x} (A : DecoratedExpansion n M) (A' : DecoratedExpansion n M') (e : M ≤ M') :
      g A ≫ (A.changeTo P A' e ⊗ₘ 𝟙 _) = g A' := by
    refine image_ext P (tensorLeft (A'.term P)) (fun B => ?_)
    rw [show (tensorLeft _).map _ = 𝟙 _ ⊗ₘ B.componentProj P from (id_tensorHom _ _).symm]
    have t := h A A' B B e le_rfl
    rw [change_id, ← hg, ← hg, assoc, tensorHom_comp_tensorHom,
      id_comp, comp_id] at t
    rw [assoc, tensorHom_comp_tensorHom, id_comp, comp_id]
    exact t
  simp only [tensorHom_id] at w
  obtain ⟨a, u⟩ := image_lift P (tensorRight (stateLimit P m y)) g w
  refine ⟨a, fun A B => ?_⟩
  rw [← hg, ← u]
  rw [tensorHom_def, id_tensorHom, assoc]
  rfl

end DecoratedExpansion

end

end OAI.CategoryTheory.StrictBar
