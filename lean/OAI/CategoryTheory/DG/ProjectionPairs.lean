import OAI.CategoryTheory.DG.DiagramRecursion
import OAI.CategoryTheory.DG.SplitRestriction

/-!
Complementary projections specify how to split an object and how to restrict its diagram to either
part.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace RepLift

variable {J : Type*} [Category* J] [HasProjections J] {x y : J}

/-- A projection out of x. -/
structure SlotProjection (x : J) extends ProjectionFrom x

namespace SlotProjection

abbrev sel (p : SlotProjection x) := live p.map

theorem ext {p q : SlotProjection x} (e : p.sel = q.sel) : p = q := by
  have h := ProjectionFrom.ext e
  cases p; cases q; cases h; rfl

abbrev top (x : J) : SlotProjection x := ⟨.id x⟩

def take (s : Set (Slot x)) : SlotProjection x := ⟨.get x s⟩

lemma take_sel (s : Set (Slot x)) : (take s).sel = s :=
  ProjectionFrom.live_get ..

lemma blank (p : SlotProjection x) (h : IsEmpty (Slot x)) : IsEmpty (Slot p.obj) :=
  ⟨fun s => h.false (p.inert s).choose⟩

@[ext (flat := false)]
structure Hom (p q : SlotProjection x) where
  un : p.obj ⟶ q.obj
  projects : Projects un
  tri : p.map ≫ un = q.map

attribute [reassoc] Hom.tri

variable {p q r : SlotProjection x}

lemma uniq (f g : Hom p q) : f = g := by
  have := HasProjections.proj_epi p.good
  exact Hom.ext ((cancel_epi p.map).mp (f.tri.trans g.tri.symm))

instance : Category (SlotProjection x) where
  Hom := Hom
  id p := ⟨𝟙 _, proj_id _, comp_id _⟩
  comp f g := ⟨f.un ≫ g.un, proj_comp f.projects g.projects, by rw [f.tri_assoc, g.tri]⟩
  id_comp _ := uniq ..
  comp_id _ := uniq ..
  assoc _ _ _ := uniq ..

instance : Subsingleton (p ⟶ q) := ⟨uniq⟩

/-- The tight map into J. -/
def into (x : J) : SlotProjection x ⥤ J where
  obj p := p.obj
  map f := f.un
  map_id _ := rfl
  map_comp _ _ := rfl

lemma Hom.sub (f : p ⟶ q) : q.sel ⊆ p.sel := by
  rw [sel, ← f.tri]
  exact live_comp_le ..

def drop (h : q.sel ⊆ p.sel) : p ⟶ q :=
  ⟨p.restrict q.toProjectionFrom h, p.restrict_good q.toProjectionFrom h,
      p.restrict_comm q.toProjectionFrom h⟩

instance slotted : HasSlots (SlotProjection x) where
  Slot p := Slot p.obj
  finite _ := HasSlots.finite _
  slotMap f := slotMap f.un
  slotMap_id s := slotMap_id s
  slotMap_comp f g s := slotMap_comp f.un g.un s

instance : HasProjections (SlotProjection x) where
  toHasSlots := slotted
  Projects := ⊤
  proj_mult := { id_mem _ := trivial, comp_mem _ _ _ _ := trivial }
  proj_inert {_ _ f} _ := HasProjections.proj_inert f.projects
  proj_exists p s := by
    obtain ⟨a, f, hf, e⟩ := HasProjections.proj_exists p.obj s
    exact ⟨⟨⟨a, p.map ≫ f, proj_comp p.good hf⟩⟩, ⟨f, hf, rfl⟩, trivial, e⟩
  proj_epi _ := ⟨fun f g _ => uniq f g⟩
  proj_unique {p q r f g} _ _ e := by
    obtain ⟨e, h⟩ := HasProjections.proj_unique f.projects g.projects e
    have h' : q.map ≫ eqToHom e = r.map := by
      rw [← f.tri, Category.assoc, h, g.tri]
    obtain ⟨⟨a, q, hq⟩⟩ := q
    obtain ⟨⟨b, r, hr⟩⟩ := r
    change a = b at e
    subst b
    have : q = r := by simpa using h'
    subst r
    exact ⟨rfl, uniq ..⟩
  factor f := ⟨_, f, 𝟙 _, trivial, Active.id _, comp_id _⟩

lemma intoT (x : J) : PreservesSlots (into x) where
  active h := h
  blank _ h := h
  projects {_ _ f} _ := f.projects
  cuts {_ _ _ f g} c := ⟨f.projects, g.projects, c.compl⟩
  slots := ⟨fun _ => Equiv.refl _, fun {_ _} f s => by
    change slotMap f s = (slotMap f s).map _
    cases slotMap f s <;> rfl⟩

lemma active_eq {f : p ⟶ q} (a : Active f) : p = q := by
  apply ext
  rw [sel, sel, ← f.tri]
  exact (Active.live_comp (g := f.un) a p.map).symm

lemma blank_iff (p : SlotProjection x) : IsEmpty (Slot p) ↔ p.sel = ∅ :=
  p.inert.isEmpty_iff

lemma cuts_iff (f : p ⟶ q) (g : p ⟶ r) :
    Cuts f g ↔ r.sel = p.sel \ q.sel := by
  constructor
  · intro c
    have e : live g.un = (live f.un)ᶜ := c.compl
    ext s
    by_cases hs : s ∈ p.sel
    · rw [Set.mem_sdiff, and_iff_right hs]
      obtain ⟨t, w⟩ := hs
      rw [sel, sel, ← g.tri, ← f.tri, mem_live_comp w, mem_live_comp w, e]
      rfl
    · exact iff_of_false (fun h => hs (g.sub h)) (fun h => hs h.1)
  · intro h
    refine ⟨trivial, trivial, ?_⟩
    change live g.un = (live f.un)ᶜ
    ext t
    obtain ⟨s, w⟩ := (p.inert t).exists
    rw [Set.mem_compl_iff, ← mem_live_comp w, ← mem_live_comp w, f.tri, g.tri]
    change s ∈ r.sel ↔ s ∉ q.sel
    rw [h, Set.mem_sdiff, and_iff_right (show s ∈ p.sel from ⟨t, w⟩)]

/-- Slot functions act contravariantly. -/
def pullback (σ : Slot x → Slot y) : SlotProjection y ⥤ SlotProjection x where
  obj p := take (σ ⁻¹' p.sel)
  map f := drop (by rw [take_sel, take_sel]; exact Set.preimage_mono f.sub)
  map_id _ := uniq ..
  map_comp _ _ := uniq ..

lemma sel_pullback (σ : Slot x → Slot y) (p : SlotProjection y) :
    ((pullback σ).obj p).sel = σ ⁻¹' p.sel := take_sel _

lemma pullbackS (σ : Slot x → Slot y) : PreservesCuts (pullback σ) where
  active {p q f} h := by
    cases active_eq h; rw [Subsingleton.elim f (𝟙 _), (pullback σ).map_id]; exact Active.id _
  blank p := by rw [blank_iff,blank_iff,sel_pullback]; intro e; rw [e]; rfl
  projects _ := trivial
  cuts c := by
    rw [cuts_iff] at c ⊢
    rw [sel_pullback, sel_pullback, sel_pullback, c]
    rfl

end SlotProjection

namespace SlotProjection

variable {a b c : ActiveCat J}

def send (f : a ⟶ b) (s : Slot a.underlying) : Slot b.underlying :=
  (f.active s).choose

lemma wire_send (f : a ⟶ b) (s : Slot a.underlying) :
    slotMap f.underlying s = some (send f s) := (f.active s).choose_spec

lemma send_id (a : ActiveCat J) : send (𝟙 a) = id := by
  funext s; exact Option.some.inj ((wire_send _ _).symm.trans (slotMap_id s))

lemma send_comp (f : a ⟶ b) (g : b ⟶ c) : send (f ≫ g) = send g ∘ send f := by
  funext s
  apply Option.some.inj
  rw [← wire_send, ActiveCat.underlying_comp, slotMap_comp, wire_send]
  exact wire_send g _

def equiv (f : a ⟶ b) (i : Inert f.underlying) : Slot a.underlying ≃ Slot b.underlying where
  toFun := send f
  invFun s := (i s).choose
  left_inv s := ((i _).choose_spec.2 s (wire_send f s)).symm
  right_inv s := Option.some.inj ((wire_send f _).symm.trans (i s).choose_spec.1)

def IsInverseImage (f : a ⟶ b) (p : SlotProjection a.underlying) (q : SlotProjection b.underlying) :
    Prop :=
  p.sel = send f ⁻¹' q.sel

namespace IsInverseImage
variable {p : SlotProjection a.underlying} {q : SlotProjection b.underlying}
  {r : SlotProjection c.underlying}
    {f : a ⟶ b} {g : b ⟶ c}

lemma back (f : a ⟶ b) (q : SlotProjection b.underlying) :
    IsInverseImage f ((pullback (send f)).obj q) q := sel_pullback ..

lemma forth (f : a ⟶ b) (i : Inert f.underlying) (p : SlotProjection a.underlying) :
    IsInverseImage f p ((pullback (equiv f i).symm).obj p) := by
  unfold IsInverseImage
  rw [sel_pullback]
  change _ = equiv f i ⁻¹' _
  ext s
  rw [Set.mem_preimage, Set.mem_preimage, Equiv.symm_apply_apply]

lemma comp (h : IsInverseImage f p q) (k : IsInverseImage g q r) :
    IsInverseImage (f ≫ g) p r := by
  unfold IsInverseImage; rw [h, k, send_comp]; rfl

lemma iff_live : IsInverseImage f p q ↔ p.sel = live (f.underlying ≫ q.map) := by
  have : live (f.underlying ≫ q.map) = send f ⁻¹' q.sel :=
    Set.ext fun s => mem_live_comp (wire_send f s) q.map
  rw [this]; rfl

lemma of (u : p.obj ⟶ q.obj) (hu : Active u)
    (e : f.underlying ≫ q.map = p.map ≫ u) :
    IsInverseImage f p q := by
  rw [iff_live, e, hu.live_comp]

lemma exists_sq (h : IsInverseImage f p q) :
    ∃ u : p.obj ⟶ q.obj, Active u ∧ f.underlying ≫ q.map = p.map ≫ u := by
  obtain ⟨z, r, u, hr, hu, e⟩ := HasProjections.factor (f.underlying ≫ q.map)
  rw [iff_live, ← e, hu.live_comp] at h
  obtain ⟨rfl, w⟩ := HasProjections.proj_unique p.good hr h
  have : p.map = r := by simpa using w
  exact ⟨u, hu, by rw [this, e]⟩

def arrow (h : IsInverseImage f p q) :
    ActiveCat.mk p.obj ⟶ ActiveCat.mk q.obj :=
  ⟨h.exists_sq.choose, h.exists_sq.choose_spec.1⟩

@[reassoc] lemma sq (h : IsInverseImage f p q) :
    f.underlying ≫ q.map = p.map ≫ h.arrow.underlying :=
  h.exists_sq.choose_spec.2

lemma eq (h : IsInverseImage f p q) (u : p.obj ⟶ q.obj) (e : f.underlying ≫ q.map = p.map ≫ u) :
    h.arrow.underlying = u := by
  have := HasProjections.proj_epi p.good
  exact (cancel_epi p.map).mp (h.sq.symm.trans e)

lemma arrow_id (h : IsInverseImage (𝟙 a) p p) :
    h.arrow = 𝟙 _ :=
  ActiveCat.Hom.ext (h.eq _ (by simp))

lemma arrow_comp (h : IsInverseImage f p q) (k : IsInverseImage g q r) :
    (h.comp k).arrow = h.arrow ≫ k.arrow :=
  ActiveCat.Hom.ext ((h.comp k).eq _ (by rw [ActiveCat.underlying_comp, Category.assoc, k.sq, h.sq_assoc]; rfl))

lemma natural (h : IsInverseImage f p q)
    {p' : SlotProjection a.underlying} {q' : SlotProjection b.underlying}
      (h' : IsInverseImage f p' q')
    (u : p ⟶ p') (v : q ⟶ q') :
    h.arrow.underlying ≫ v.un = u.un ≫ h'.arrow.underlying := by
  have := HasProjections.proj_epi p.good
  rw [← cancel_epi p.map, ← h.sq_assoc, v.tri, u.tri_assoc, h'.sq]

end IsInverseImage
end SlotProjection
end RepLift

end

end OAI.CategoryTheory.DG

/-!
## `SetPresheaf` of cuts

The category indexing all splits of a `SplitDiagram`.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace RepLift
open SlotProjection

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]

structure ProjectionPair (x : J) where
  fst : SlotProjection x
  snd : SlotProjection x
  compl : snd.sel = (fst.sel)ᶜ

namespace ProjectionPair
variable {x y : J}

lemma cuts (s : ProjectionPair x) : Cuts s.fst.map s.snd.map :=
  ⟨s.fst.good, s.snd.good, s.compl⟩

lemma ext {s t : ProjectionPair x} (e : s.fst.sel = t.fst.sel) : s = t := by
  have a := SlotProjection.ext e
  have b : s.snd = t.snd := SlotProjection.ext (by rw [s.compl, t.compl, e])
  cases s; cases t; cases a; cases b; rfl

def pullback (σ : Slot x → Slot y) (s : ProjectionPair y) : ProjectionPair x where
  fst := (SlotProjection.pullback σ).obj s.fst
  snd := (SlotProjection.pullback σ).obj s.snd
  compl := by rw [sel_pullback,sel_pullback,s.compl]; rfl

lemma pullback_sel (σ : Slot x → Slot y) (s : ProjectionPair y) :
    (ProjectionPair.pullback σ s).fst.sel = σ ⁻¹' s.fst.sel := sel_pullback ..

lemma pullback_swap (σ : Slot x ≃ Slot y) (s : ProjectionPair x) :
    ProjectionPair.pullback σ (ProjectionPair.pullback σ.symm s) = s := by
  apply ProjectionPair.ext
  rw [pullback_sel, pullback_sel]
  ext k; simp

lemma pullback_bij (σ : Slot x ≃ Slot y) :
    Function.Bijective (ProjectionPair.pullback σ) :=
  (Equiv.mk _ _ (pullback_swap σ.symm) (pullback_swap σ)).bijective

def setPresheaf (J : Type u) [Category.{v} J] [HasProjections J] :
    SetPresheaf.{v, u, max u v} (ActiveCat J) where
  P a := ProjectionPair a.underlying
  pull f := ProjectionPair.pullback (send f)
  pull_id s := ProjectionPair.ext (by rw [pullback_sel, send_id]; rfl)
  pull_comp _ _ _ := ProjectionPair.ext (by rw [pullback_sel, pullback_sel, pullback_sel, send_comp]; rfl)

abbrev Index (J : Type u) [Category.{v} J] [HasProjections J] :=
  (setPresheaf J).Elements

abbrev item (s : Index J) : ProjectionPair s.obj.underlying := s.element

abbrev root : Index J ⥤ ActiveCat J := (setPresheaf J).forget

variable {s t : Index J}

lemma reach (f : s ⟶ t) : IsInverseImage f.un (item s).fst (item t).fst := by
  unfold IsInverseImage
  have e : ProjectionPair.pullback (send f.un) (item t) = item s := f.eqn
  rw [← e, pullback_sel]

lemma reach' (f : s ⟶ t) : IsInverseImage f.un (item s).snd (item t).snd := by
  unfold IsInverseImage
  rw [(item s).compl, (item t).compl, reach f]
  rfl

abbrev left : Index J ⥤ ActiveCat J where
  obj s := ⟨(item s).fst.obj⟩
  map f := (reach f).arrow
  map_id _ := IsInverseImage.arrow_id _
  map_comp f g := IsInverseImage.arrow_comp (reach f) (reach g)

abbrev right : Index J ⥤ ActiveCat J where
  obj s := ⟨(item s).snd.obj⟩
  map f := (reach' f).arrow
  map_id _ := IsInverseImage.arrow_id _
  map_comp f g := IsInverseImage.arrow_comp (reach' f) (reach' g)

lemma left_projectsOnto (f : s ⟶ t) : ProjectsOnto f.un (left.map f) :=
  ⟨_, _, (item s).fst.good, (item t).fst.good, (reach f).sq⟩

lemma right_projectsOnto (f : s ⟶ t) : ProjectsOnto f.un (right.map f) :=
  ⟨_, _, (item s).snd.good, (item t).snd.good, (reach' f).sq⟩

abbrev ofCuts {a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) : Index J :=
  ⟨⟨x⟩, (⟨⟨⟨a, p, c.fst⟩⟩, ⟨⟨b, q, c.snd⟩⟩, c.compl⟩ : ProjectionPair x)⟩

lemma exists_hom
    (f : s.obj ⟶ t.obj)
    (l : left.obj s ⟶ left.obj t)
    (r : right.obj s ⟶ right.obj t)
    (el : f.underlying ≫ (item t).fst.map = (item s).fst.map ≫ l.underlying)
    (er : f.underlying ≫ (item t).snd.map = (item s).snd.map ≫ r.underlying) :
    ∃ g : s ⟶ t, root.map g = f ∧ left.map g = l ∧ right.map g = r := by
  have e : ProjectionPair.pullback (send f) (item t) = item s := by
    apply ProjectionPair.ext
    rw [pullback_sel]
    exact (IsInverseImage.of _ l.active el).symm
  let g : s ⟶ t := ⟨f, e⟩
  exact ⟨g, rfl, ActiveCat.Hom.ext ((reach g).eq _ el), ActiveCat.Hom.ext ((reach' g).eq _ er)⟩

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

abbrev tensorDiagram (X : ActiveCat J ⥤ C) : Index J ⥤ C :=
  ((left ⋙ X).prod' (right ⋙ X)) ⋙ MonoidalCategory.tensor C

/-- All splits packaged as a transformation. -/
abbrev splits [SymmetricCategory C] (A : SplitDiagram J C) :
    root ⋙ A.activeCat ⟶ tensorDiagram A.activeCat where
  app s := A.split (item s).cuts
  naturality _ _ f := A.natural _ _ _ _ _ (reach f).sq (reach' f).sq

lemma equation {X : ActiveCat J ⥤ C}
    (d : root ⋙ X ⟶ tensorDiagram X)
    {a b a' b' : J} {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
    {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
    (cx : Cuts p q) (cy : Cuts p' q') (hf : Active f) (hl : Active l) (hr : Active r)
    (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r) :
    X.map ⟨_, hf⟩ ≫ d.app (ofCuts cy) =
      d.app (ofCuts cx) ≫ (X.map ⟨_, hl⟩ ⊗ₘ X.map ⟨_, hr⟩) := by
  obtain ⟨g, fg, lg, rg⟩ := exists_hom (s := ofCuts cx) (t := ofCuts cy)
    ⟨_, hf⟩ ⟨_, hl⟩ ⟨_, hr⟩ el er
  rw [← fg, ← lg, ← rg]
  exact d.naturality g

end ProjectionPair

namespace Recursion.RespectsProjections
variable {R : Recursion (ActiveCat J)} (m : R.RespectsProjections)

include m
lemma invertsPull : (ProjectionPair.setPresheaf J).InvertsPull R :=
  fun _ h => ProjectionPair.pullback_bij (SlotProjection.equiv (R.pullStep h) (m.inert h))

abbrev branch : Recursion (ProjectionPair.Index J) :=
  m.invertsPull.recursion

lemma rules : m.branch.HasRules :=
  m.invertsPull.rules m.uniqueRules.has

end Recursion.RespectsProjections
end RepLift

end

end OAI.CategoryTheory.DG
