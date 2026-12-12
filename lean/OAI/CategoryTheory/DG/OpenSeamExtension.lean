import Mathlib.CategoryTheory.Adjunction.Comma
import OAI.CategoryTheory.DG.ParameterizedKan
import OAI.CategoryTheory.DG.TwoSidedBarStrings

/-!
Derived left Kan extension from the seam without joins computes joined slots by two-sided bar
colimits.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open Limits
set_option backward.isDefEq.respectTransparency false

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace CommaCriterion

private theorem adj (v : K ⥤ I) (k : ∀ i, ∃ (x : K) (f : i ⟶ v.obj x),
    ∀ (y : K) (g : i ⟶ v.obj y), ∃! a, f ≫ v.map a = g) :
    v.IsRightAdjoint := by
  rw [isRightAdjoint_iff_hasInitial_structuredArrow]
  intro i
  obtain ⟨x, f, h⟩ := k i
  let b := StructuredArrow.mk f
  apply IsInitial.hasInitial (X := b)
  refine IsInitial.ofUniqueHom (fun c => StructuredArrow.homMk
    (h _ c.hom).exists.choose (h _ c.hom).exists.choose_spec) ?_
  exact fun c a => StructuredArrow.hom_ext _ _ ((h _ c.hom).unique
    (StructuredArrow.w a) (h _ c.hom).exists.choose_spec)

variable (u : I ⥤ J) {v : K ⥤ J} {j : J} (a : v ⟶ (const K).obj j)
    [u.Full] [u.Faithful]
    (X : K → I) (e : ∀ k, u.obj (X k) ≅ v.obj k)

private def model : K ⥤ CostructuredArrow u j where
  obj k := .mk ((e k).hom ≫ a.app k)
  map {k l} g := CostructuredArrow.homMk
    (u.preimage ((e k).hom ≫ v.map g ≫ (e l).inv)) (by
      dsimp
      rw [u.map_preimage]
      erw [assoc, assoc, Iso.inv_hom_id_assoc, a.naturality, const_obj_map, comp_id])
  map_id k := by
    apply CostructuredArrow.hom_ext
    change u.preimage _ = 𝟙 _
    simp
  map_comp f g := by
    apply CostructuredArrow.hom_ext
    change u.preimage _ = u.preimage _ ≫ u.preimage _
    erw [← u.preimage_comp, assoc, assoc, Iso.inv_hom_id_assoc, map_comp, assoc]

private def view :
    ((model u a X e ⋙ CostructuredArrow.proj u j) ⋙ u) ≅ v :=
  NatIso.ofComponents e (by
    intro k l f
    change u.map (u.preimage _) ≫ _ = _
    rw [u.map_preimage, assoc, assoc, Iso.inv_hom_id, comp_id])

private def ray (b : CostructuredArrow u j) {k : K}
    (f : b ⟶ (model u a X e).obj k) : u.obj b.left ⟶ v.obj k :=
  u.map f.left ≫ (e k).hom

def Sufficient : Prop :=
  ∀ (i : I) (b : u.obj i ⟶ j), ∃ (k : K) (f : u.obj i ⟶ v.obj k), f ≫ a.app k = b ∧
    ∀ (l : K) (g : u.obj i ⟶ v.obj l), g ≫ a.app l = b → ∃! r, f ≫ v.map r = g

private theorem model_adj (s : Sufficient u a) :
    (model u a X e).IsRightAdjoint := by
  refine adj _ fun b => ?_
  obtain ⟨k, f, h, t⟩ := s b.left b.hom
  let g : b ⟶ (model u a X e).obj k := CostructuredArrow.homMk
    (u.preimage (f ≫ (e k).inv)) (by
      change u.map _ ≫ (e k).hom ≫ _ = _
      rw [u.map_preimage, assoc, Iso.inv_hom_id_assoc, h])
  refine ⟨k, g, fun l y => ?_⟩
  have inj : Function.Injective (ray u a X e b (k := l)) :=
    fun _ _ h => CostructuredArrow.hom_ext _ _
      (u.map_injective ((cancel_mono (e l).hom).mp h))
  have w : ray u a X e b y ≫ a.app l = b.hom :=
    (assoc ..).trans (CostructuredArrow.w y)
  convert! t _ _ w using 2
  next r =>
    rw [← inj.eq_iff]
    simp only [ray]
    change (u.map (u.preimage _ ≫ u.preimage _) ≫ _ = _) ↔ _
    erw [map_comp, u.map_preimage, u.map_preimage, assoc, assoc, assoc, Iso.inv_hom_id_assoc, assoc,
      Iso.inv_hom_id, comp_id]

variable {C : Type u} [Category.{v} C] [Relative C] [ExtendsLeft C] [PointwiseConservative C]

theorem cone (s : Sufficient u a)
    (cover : ∀ k : K, ∃ i, Nonempty (u.obj i ≅ v.obj k))
    {Y : I ⥤ C} {Z : J ⥤ C} {f : DerivedHom Y (u ⋙ Z)} (h : IsLan u f) :
    IsHocolim (ho (whiskerPoint a Z)) := by
  choose X e using cover
  let r := model u a X (fun k => (e k).some)
  have : r.IsRightAdjoint := model_adj _ _ _ _ s
  have k := (leftAt_test_iff u f j r
    (PreservesHocolim.of_adjunction (Adjunction.ofIsRightAdjoint r) _)).mp
    (IsLan.pointwise h j)
  let d := isoWhiskerRight (view u a X (fun k => (e k).some)) Z
  have fac : whiskerLeft r (leftLeg u j Z) = d.hom ≫ whiskerPoint a Z := by
    ext i
    exact Z.map_comp _ _
  erw [fac, ho_comp, ← assoc] at k
  have := IsLan.iso_ff h
  have := (WeakEq.iso d.hom).isIso
  let t := res (r ⋙ CostructuredArrow.proj u j) f ≫ ho d.hom
  have : IsIso t := by unfold t; infer_instance
  have k' := k.pre (inv t)
  erw [IsIso.inv_hom_id_assoc] at k'
  exact k'

end CommaCriterion

namespace SplitSeam.Pair

variable {d : SplitSeam.{0}} (p : d.Pair) (h : d.Closed)

def augmentation : p.twoSidedBar ⟶ (const _).obj (p.joinContext h) where
  app := p.joinMap h
  naturality _ _ g := (p.map_joinMap h g).trans (comp_id _).symm

theorem sufficient (u : I ⥤ ActiveCat (TermContext d.Slot))
    (n : ∀ i, HasNoJoin (u.obj i).underlying) :
    CommaCriterion.Sufficient u (p.augmentation h) := by
  intro i t
  obtain ⟨l, f, a, k⟩ := atomic_factorization (n i) t
  exact ⟨l, f, k, fun m g w => a.lift g (k.trans w.symm)⟩

variable {C : Type u} [Category.{v} C] [Relative C] [ExtendsLeft C] [PointwiseConservative C]
    [MonoidalCategory C] [SymmetricCategory C]

theorem from_hasNoJoin (u : I ⥤ ActiveCat (TermContext d.Slot)) [u.Full] [u.Faithful]
    (n : ∀ i, HasNoJoin (u.obj i).underlying)
    (cover : ∀ x : ActiveCat (TermContext d.Slot), HasNoJoin x.underlying → ∃ i,
        Nonempty (u.obj i ≅ x))
    (F : SplitDiagram (TermContext d.Slot) C) {Y : I ⥤ C} {f : DerivedHom Y (u ⋙ F.activeCat)}
      (k : IsLan u f) :
    IsHocolim (ho ((p.preservesCuts.pullObj F).joinCone h)) :=
  CommaCriterion.cone u _ (p.sufficient h u n) (fun l => cover _ (p.twoSidedBar_hasNoJoin l)) k

end SplitSeam.Pair

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

set_option backward.isDefEq.respectTransparency false

section
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {K : Type u'} [Category.{v'} K] [HasProjections K]
    {F : J ⥤ K}

theorem PreservesSlots.reflects_active (h : PreservesSlots F)
    {x y : J} {f : x ⟶ y} (hf : Active (F.map f)) : Active f := by
  obtain ⟨e, k⟩ := h.slots
  intro s
  obtain ⟨t, w⟩ := hf (e x s)
  rw [k] at w
  cases hw : slotMap f s with
  | none => rw [hw] at w; cases w
  | some t => exact ⟨_, rfl⟩

theorem PreservesSlots.activeCat_full (h : PreservesSlots F) [F.Full] : h.activeCat.Full where
  map_surjective {x y} f := by
    obtain ⟨g, e⟩ := F.map_surjective f.underlying
    have : Active (F.map g) := e ▸ f.active
    exact ⟨⟨g, h.reflects_active this⟩, ActiveCat.Hom.ext e⟩

theorem PreservesCuts.activeCat_faithful (h : PreservesCuts F) [F.Faithful] :
    h.activeCat.Faithful where
  map_injective e := ActiveCat.Hom.ext (F.map_injective (congrArg ActiveCat.Hom.underlying e))

end
open Function WordGrammar

namespace SubstitutionMap
variable {C : Type u} {D : Type u'} [SubstitutionSystem.{v} C] [SubstitutionSystem.{v'} D]
  {p : C → D} (r : SubstitutionMap p)

theorem faithful_of_term
    (h : ∀ (x : TermContext C) (c : C), Injective (r.term (x := x) (c := c))) :
    r.functor.Faithful := by
  rw [functor, TermContext.normalization_eq_id, Functor.comp_id]
  exact ⟨fun {x y _ _} e => TermContext.hom_ext fun i =>
    h x (y.color i) (congrArg (fun f => f.term i) e)⟩

theorem full_of_term
    (h : ∀ (x : TermContext C) (c : C), Surjective (r.term (x := x) (c := c))) :
    r.functor.Full := by
  rw [functor, TermContext.normalization_eq_id, Functor.comp_id]
  constructor
  intro x y f
  choose l hl using fun i => h x (y.color i) (f.term i)
  refine ⟨⟨l, ?_⟩, TermContext.hom_ext hl⟩
  simp only [← r.support, hl]
  exact f.apart

end SubstitutionMap

namespace WordMap
variable {C : Type u} {D : Type u'} [WordGrammar C] [WordGrammar D]
    {p : C → D} (r : WordMap p)
    {x : TermContext C} {c : C}

structure Embedding : Prop where
  vertex : Injective r.vertex
  key : Injective r.key
  label : Injective r.edgeLabelsMap.label
  fits : ∀ l a b, edgeLabels.fits (r.edgeLabelsMap.label l) (a.map r.vertex) (b.map r.vertex) →
         edgeLabels.fits l a b
  before : ∀ l l', edgeLabels.before (r.edgeLabelsMap.label l) (r.edgeLabelsMap.label l') →
           edgeLabels.before l l'
  lift_charge : ∀ v ∈ charge, ∃ w ∈ charge, (fun k => w (r.key k)) = v
  hit {x : TermContext C} {a : DirectedEdge (Vertex C)} {m : Word (x.post p)} :
    Spans (a.map r.vertex) m → ∀ i ∈ m, i ∈ Set.range r.letter

theorem injection_symbol (k : Injective r.key) : Injective (r.symbol (x := x)) := by
  rintro (⟨i,e⟩|_) (⟨j,f⟩|_) h
  · obtain ⟨rfl, h₂⟩ := Symbol.var.inj h
    cases (r.edge _).injective (eq_of_heq h₂)
    rfl
  · cases h
  · cases h
  · cases k (Symbol.key.inj h)
    rfl

theorem injection_letter (k : Injective r.key) (l : Injective r.edgeLabelsMap.label) :
    Injective (r.letter (x := x)) :=
  fun _ _ h => Letter.ext (r.injection_symbol k (congrArg Letter.sym h))
    (l (congrArg Letter.label h))

theorem letter_onto (k : Surjective r.key) (l : Surjective r.edgeLabelsMap.label) :
    Surjective (r.letter (x := x)) := by
  rintro ⟨s, b⟩
  obtain ⟨b, rfl⟩ := l b
  cases s with
  | var i e =>
    obtain ⟨e, rfl⟩ := (r.edge (x.color i)).surjective e
    exact ⟨⟨.var i e, b⟩, rfl⟩
  | key a =>
    obtain ⟨a, rfl⟩ := k a
    exact ⟨⟨.key a, b⟩, rfl⟩

theorem injection_expr (k : Injective r.key) (l : Injective r.edgeLabelsMap.label) :
    Injective (r.expr (x := x) (c := c)) := by
  intro t s h
  refine Expr.ext ?_ (funext fun e => ?_)
  · exact congrArg (Expr.support (x := x.post p)) h
  · apply List.map_injective_iff.mpr (r.injection_letter k l)
    rw [← expr_word, ← expr_word, h]

namespace Embedding
variable {r} (h : r.Embedding)
include h

theorem runs {a : DirectedEdge (Vertex C)} (m : Word x)
    (k : Runs Letter.profile (a.map r.vertex) (m.map r.letter)) :
    Runs Letter.profile a m := by
  induction m generalizing a with
  | nil => exact h.vertex k
  | cons i m ih =>
    rw [List.map_cons, Runs, letter_profile] at k
    exact ⟨h.vertex k.1, ih k.2⟩

theorem spans {a : DirectedEdge (Vertex C)} {m : Word x}
    (k : Spans (a.map r.vertex) (m.map r.letter)) :
    Spans a m where
  runs := h.runs m k.runs
  fits i hi := by
    refine h.fits _ _ _ ?_
    rw [← letter_profile]
    exact k.fits (r.letter i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
  order := (List.pairwise_map.mp k.order).imp fun hh => h.before _ _ hh

theorem lift_weight (v : Symbol x → ℤ) (hv : (fun k => v (.key k)) ∈ charge) :
    ∃ w : Symbol (x.post p) → ℤ, (fun k => w (.key k)) ∈ charge ∧
      ∀ i, w (r.symbol i) = v i := by
  obtain ⟨u, hu, e⟩ := h.lift_charge _ hv
  refine ⟨fun
    | .key k => u k
    | .var i b => v (.var i ((r.edge _).symm b)),hu,?_⟩
  rintro (⟨i,b⟩|k)
  · change v (.var _ ((r.edge _).symm (r.edge _ b))) = _
    rw [Equiv.symm_apply_apply]
  · exact congrFun e k

theorem lift_list {a : DirectedEdge (Vertex C)} (m : Word (x.post p))
    (k : Spans (a.map r.vertex) m) :
    ∃ l, List.map r.letter l = m := by
  have hx := h.hit k
  clear k
  induction m with
  | nil => exact ⟨[],rfl⟩
  | cons i m ih =>
    obtain ⟨i, rfl⟩ := hx i List.mem_cons_self
    obtain ⟨l, rfl⟩ := ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))
    exact ⟨i :: l, rfl⟩

theorem onto_expr : Surjective (r.expr (x := x) (c := c)) := by
  intro t
  have sp (e : Edge c) := t.spans (r.edge c e)
  simp_rw [edge_arc] at sp
  choose l hl using fun e => h.lift_list _ (sp e)
  have sp' (e) : Spans (arc e) (l e) :=
    h.spans (by rw [hl]; exact sp e)
  refine ⟨⟨t.support, l, sp', ?_⟩, Expr.ext rfl (funext ?_)⟩
  · intro v hv
    obtain ⟨w, hw, a⟩ := h.lift_weight v hv
    simp_rw [← weight_map v w r.letter (fun i => a i.sym), hl]
    rw [Equiv.sum_comp (r.edge c) (fun e => weight w (t.word e)), t.linear _ hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Equiv.sum_comp (r.edge _) (fun e => w (.var i e))).symm.trans
      (Finset.sum_congr rfl fun e _ => a (.var i e))
  · intro e
    obtain ⟨e, rfl⟩ := (r.edge _).surjective e
    rw [expr_word]
    exact hl e

theorem faithful : r.rename.functor.Faithful :=
  r.rename.faithful_of_term fun _ _ => r.injection_expr h.key h.label

theorem full : r.rename.functor.Full :=
  r.rename.full_of_term fun _ _ => h.onto_expr

end Embedding
end WordMap

namespace SplitSeam
variable (d : SplitSeam.{u})

def withoutJoins : SplitSeam.{u} :=
  { d with Closed := False, canJoin := fun _ _ => False }

def includeOpen : d.withoutJoins.Change d where
  node := id
  mark := id
  closed := False.elim
  west := id
  east := id
  westMark := id
  eastMark := id
  map_canJoin := False.elim

private def includeOpenKeyEquiv : d.withoutJoins.Key ≃ d.Key where
  toFun := d.includeOpen.key
  invFun
    | .act k => .act k
    | .west k => .west k
    | .east k => .east k
  left_inv k := by cases k <;> rfl
  right_inv k := by cases k <;> rfl

theorem includeOpen_embedding : d.includeOpen.wordMap.Embedding where
  vertex := by rintro (_|_|_) (_|_|_) h <;> cases h <;> rfl
  key := d.includeOpenKeyEquiv.injective
  label _ _ _ := rfl
  fits _ _ _ _ := trivial
  before _ _ _ := trivial
  lift_charge v hv := by
    change v = 0 at hv
    subst v
    exact ⟨0, rfl, rfl⟩
  hit _ i _ := d.includeOpen.wordMap.letter_onto d.includeOpenKeyEquiv.surjective (fun _ => ⟨(), rfl⟩) i

abbrev includeOpenCtx := d.includeOpen.wordMap.rename.functor

abbrev includeOpenActiveCat := d.includeOpen.wordMap.rename.preservesSlots.activeCat

theorem includeOpen_full : d.includeOpenCtx.Full := d.includeOpen_embedding.full

theorem includeOpen_faithful : d.includeOpenCtx.Faithful := d.includeOpen_embedding.faithful

theorem includeOpen_activeCat_full : d.includeOpenActiveCat.Full :=
  let _ := d.includeOpen_full
  d.includeOpen.wordMap.rename.preservesSlots.activeCat_full

theorem includeOpen_activeCat_faithful : d.includeOpenActiveCat.Faithful :=
  let _ := d.includeOpen_faithful
  d.includeOpen.wordMap.rename.preservesSlots.activeCat_faithful

open Pair Slot

private theorem includeOpen_obj (x : ActiveCat (TermContext d.withoutJoins.Slot)) :
    (d.includeOpenActiveCat.obj x).underlying = x.underlying.post d.includeOpen.slot :=
  TermContext.normalize_eq _

theorem includeOpen_hasNoJoin (x : ActiveCat (TermContext d.withoutJoins.Slot)) :
    HasNoJoin (d.includeOpenActiveCat.obj x).underlying := by
  rw [d.includeOpen_obj]
  intro i a b h
  change d.includeOpen.slot (x.underlying.color i) ≠ _
  cases x.underlying.color i with
  | arrow | west | east => intro h; cases h
  | join _ _ h => exact False.elim h

theorem includeOpen_cover (y : ActiveCat (TermContext d.Slot)) (w : HasNoJoin y.underlying) :
    ∃ x, d.includeOpenActiveCat.obj x = y := by
  have slot (i : y.underlying.Pos) : y.underlying.color i ∈ Set.range d.includeOpen.slot := by
    cases h : y.underlying.color i with
    | arrow p q => exact ⟨arrow p q,rfl⟩
    | west a p => exact ⟨west a p,rfl⟩
    | east b p => exact ⟨east b p,rfl⟩
    | join => exact (w i h).elim
  choose c hc using slot
  refine ⟨⟨⟨y.underlying.len, c⟩⟩, ActiveCat.ext ?_⟩
  rw [d.includeOpen_obj]
  exact TermContext.ext rfl (heq_of_eq (funext hc))

end SplitSeam

namespace SplitSeam.Pair

variable {d : SplitSeam.{0}}
    {C : Type u} [Category.{v} C] [Relative C] [ExtendsLeft C] [PointwiseConservative C]
    [MonoidalCategory C] [SymmetricCategory C]

theorem from_withoutJoins (p : d.Pair) (h : d.Closed) (F : SplitDiagram (TermContext d.Slot) C)
    {Y : ActiveCat (TermContext d.withoutJoins.Slot) ⥤ C} {f : DerivedHom Y
        (d.includeOpenActiveCat ⋙ F.activeCat)}
    (k : IsLan d.includeOpenActiveCat f) :
    IsHocolim (ho ((p.preservesCuts.pullObj F).joinCone h)) := by
  have := d.includeOpen_activeCat_full
  have := d.includeOpen_activeCat_faithful
  refine p.from_hasNoJoin h d.includeOpenActiveCat d.includeOpen_hasNoJoin ?_ F k
  exact fun y w => (d.includeOpen_cover y w).imp fun _ e => ⟨eqToIso e⟩

end SplitSeam.Pair

end

end OAI.CategoryTheory.DG
