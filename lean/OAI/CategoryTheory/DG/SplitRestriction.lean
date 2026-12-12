import Mathlib.Data.Set.Card
import OAI.CategoryTheory.DG.SplitDiagram

/-!
Restriction transports cuts and unit maps. Slot-preserving functors lift projections onto subsets of
slots.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

variable {J : Type u} [Category.{v} J] {x y z : J}

section
variable [HasSlots J]

/-- Slot cardinality. -/
def arity (x : J) : ℕ := Nat.card (Slot x)

lemma arity_eq_zero : arity x = 0 ↔ IsEmpty (Slot x) := by
  classical
  let := Fintype.ofFinite (Slot x)
  simp [arity, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]

lemma mem_live {f : x ⟶ y} {s : Slot x} : s ∈ live f ↔ ∃ t, slotMap f s = some t := Iff.rfl

lemma live_id (x : J) : live (𝟙 x) = Set.univ := by
  ext
  simp [mem_live]

lemma live_comp_le (f : x ⟶ y) (g : y ⟶ z) : live (f ≫ g) ⊆ live f := by
  intro s
  simp only [mem_live, slotMap_comp]
  cases slotMap f s <;> simp

lemma mem_live_comp {f : x ⟶ y} {s : Slot x} {t : Slot y}
    (h : slotMap f s = some t) (g : y ⟶ z) :
    s ∈ live (f ≫ g) ↔ t ∈ live g := by
  simp [mem_live, h]

lemma active_iff_live {f : x ⟶ y} : Active f ↔ live f = Set.univ :=
  Set.eq_univ_iff_forall.symm

namespace Active
variable {f : x ⟶ y}

lemma of_isEmpty (hx : IsEmpty (Slot x)) : Active f :=
  fun s => (hx.false s).elim

lemma isEmpty (hf : Active f) (hy : IsEmpty (Slot y)) : IsEmpty (Slot x) :=
  ⟨fun s => hy.false (hf s).choose⟩

lemma live_comp {g : y ⟶ z} (hg : Active g) (f : x ⟶ y) :
    live (f ≫ g) = live f := by
  refine Set.Subset.antisymm (live_comp_le _ _) ?_
  rintro s ⟨t, e⟩
  exact (mem_live_comp e g).mpr (hg t)

lemma comp_live_compl {w : J} (hf : Active f) {g : y ⟶ z} {h : y ⟶ w}
    (e : live h = (live g)ᶜ) :
    live (f ≫ h) = (live (f ≫ g))ᶜ := by
  ext s
  obtain ⟨t, ht⟩ := hf s
  rw [mem_live_comp ht, Set.mem_compl_iff, mem_live_comp ht, e]
  exact Iff.rfl

end Active

namespace Inert
variable {f : x ⟶ y}

/-- Restricting the partial map to its live wires gives a bijection. -/
def equiv (hf : Inert f) : live f ≃ Slot y where
  toFun s := s.2.choose
  invFun t := ⟨(hf t).choose, t, (hf t).choose_spec.1⟩
  left_inv s := Subtype.ext ((hf _).choose_spec.2 s.val s.prop.choose_spec).symm
  right_inv t := by
    let s : live f := ⟨(hf t).choose, t, (hf t).choose_spec.1⟩
    exact Option.some.inj (s.prop.choose_spec.symm.trans (hf t).choose_spec.1)

lemma slotMap_equiv (hf : Inert f) (s : live f) :
    slotMap f s = some (hf.equiv s) := s.2.choose_spec

lemma ncard_live (hf : Inert f) : (live f).ncard = arity y :=
  Nat.card_congr hf.equiv

lemma arity_le (hf : Inert f) : arity y ≤ arity x := by
  rw [← hf.ncard_live]
  simpa [arity] using Set.ncard_le_ncard (Set.subset_univ (live f))

lemma isEmpty_iff (hf : Inert f) : IsEmpty (Slot y) ↔ live f = ∅ := by
  rw [← arity_eq_zero, ← hf.ncard_live]
  exact Set.ncard_eq_zero

end Inert
end

variable [HasProjections J]

lemma proj_id (x : J) : Projects (𝟙 x) := Projects.id_mem x

lemma proj_comp {p : x ⟶ y} {q : y ⟶ z} (hp : Projects p) (hq : Projects q) :
    Projects (p ≫ q) := Projects.comp_mem _ _ hp hq

/-- A projection, specified equivalently by a subset of slots. -/
structure ProjectionFrom (x : J) where
  obj : J
  map : x ⟶ obj
  good : Projects map

namespace ProjectionFrom
variable (p q : ProjectionFrom x)

lemma ext {p q : ProjectionFrom x} (h : live p.map = live q.map) : p = q := by
  obtain ⟨a, p, hp⟩ := p
  obtain ⟨b, q, hq⟩ := q
  obtain ⟨rfl, e⟩ := HasProjections.proj_unique hp hq h
  have : p = q := by simpa using e
  subst this
  rfl

lemma inert : Inert p.map := HasProjections.proj_inert p.good

def id (x : J) : ProjectionFrom x := ⟨x, 𝟙 _, proj_id _⟩

def comp (q : ProjectionFrom p.obj) : ProjectionFrom x :=
  ⟨q.obj, p.map ≫ q.map, proj_comp p.good q.good⟩

lemma exists_live (s : Set (Slot x)) : ∃ p : ProjectionFrom x, live p.map = s := by
  obtain ⟨a, p, hp, h⟩ := HasProjections.proj_exists x s
  exact ⟨⟨a, p, hp⟩, h⟩

def get (x : J) (s : Set (Slot x)) : ProjectionFrom x :=
  (exists_live s).choose

lemma live_get (x : J) (s : Set (Slot x)) : live (get x s).map = s :=
  (exists_live s).choose_spec

lemma get_univ (x : J) : get x Set.univ = id x :=
  ext ((live_get _ _).trans (live_id x).symm)

lemma exists_restrict (h : live q.map ⊆ live p.map) :
    ∃ f : p.obj ⟶ q.obj, Projects f ∧ p.map ≫ f = q.map := by
  obtain ⟨r,e⟩ := exists_live {t | (p.inert.equiv.symm t).val ∈ live q.map}
  have eq : p.comp r = q := by
    apply ext
    change live (p.map ≫ r.map) = live q.map
    ext s
    by_cases hs : s ∈ live p.map
    · rw [mem_live_comp (p.inert.slotMap_equiv ⟨s, hs⟩) _, e]
      simp
    · exact iff_of_false (fun H => hs (live_comp_le _ _ H)) (fun H => hs (h H))
  subst q
  exact ⟨r.map, r.good, rfl⟩

def restrict (h : live q.map ⊆ live p.map) : p.obj ⟶ q.obj :=
  (p.exists_restrict q h).choose

lemma restrict_good (h : live q.map ⊆ live p.map) : Projects (p.restrict q h) :=
  (p.exists_restrict q h).choose_spec.1

@[reassoc]
lemma restrict_comm (h : live q.map ⊆ live p.map) :
    p.map ≫ p.restrict q h = q.map :=
  (p.exists_restrict q h).choose_spec.2

end ProjectionFrom

lemma Cuts.arity {a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    arity a + arity b = arity x := by
  rw [← (HasProjections.proj_inert c.fst).ncard_live,
    ← (HasProjections.proj_inert c.snd).ncard_live, c.compl]
  simpa [DG.arity] using (live p).ncard_add_ncard_compl

variable {K : Type u'} [Category.{v'} K] [HasProjections K] {F : J ⥤ K}
namespace PreservesSlots
variable (h : PreservesSlots F)

def equivalence (x : J) : Slot x ≃ Slot (F.obj x) := h.slots.choose x

include h in
lemma arity_obj (x : J) : arity (F.obj x) = arity x :=
  Nat.card_congr (h.equivalence x).symm

lemma slotMap_map (f : x ⟶ y) (s : Slot x) :
    slotMap (F.map f) (h.equivalence x s) = (slotMap f s).map (h.equivalence y) :=
  h.slots.choose_spec _ _

lemma mem_live_map (f : x ⟶ y) (s : Slot x) :
    h.equivalence x s ∈ live (F.map f) ↔ s ∈ live f := by
  rw [mem_live, mem_live, h.slotMap_map]
  cases slotMap f s <;> simp

/-- Slice a tight image by a projection (even after postcomposition by an active arrow). -/
structure LiftedProjection (h : PreservesSlots F) {x : J} {y a : K}
    {f : F.obj x ⟶ y} (_hf : Active f)
    {p : y ⟶ a} (_hp : Projects p) where
  obj : J
  projection : x ⟶ obj
  tail : F.obj obj ⟶ a
  good : Projects projection
  active : Active tail
  w : F.map projection ≫ tail = f ≫ p

attribute [reassoc] LiftedProjection.w

variable {h} {y' a b : K} {f : F.obj x ⟶ y'} {hf : Active f}
variable {p : y' ⟶ a} {hp : Projects p}

namespace LiftedProjection
variable (S : h.LiftedProjection hf hp)

lemma live_projection :
    live S.projection = (h.equivalence x) ⁻¹' live (f ≫ p) := by
  rw [← S.w, S.active.live_comp]
  ext s
  exact (h.mem_live_map _ s).symm

instance : Subsingleton (h.LiftedProjection hf hp) where
  allEq S T := by
    obtain ⟨e, ee⟩ := HasProjections.proj_unique S.good T.good
      (S.live_projection.trans T.live_projection.symm)
    obtain ⟨xS, S, st, hS, _, ws⟩ := S
    obtain ⟨xT, T, tt, hT, _, wt⟩ := T
    change xS = xT at e
    subst e
    have : S = T := by simpa using ee
    subst this
    have := HasProjections.proj_epi (h.projects hS)
    have : st = tt := (cancel_epi (F.map S)).mp (ws.trans wt.symm)
    subst this
    rfl

lemma nonempty : Nonempty (h.LiftedProjection hf hp) := by
  obtain ⟨b, q, t, hq, ht, w⟩ := HasProjections.factor (f ≫ p)
  obtain ⟨P, e⟩ := ProjectionFrom.exists_live ((h.equivalence x) ⁻¹' live q)
  have l : live (F.map P.map) = live q := by
    ext s
    obtain ⟨s, rfl⟩ := (h.equivalence x).surjective s
    rw [h.mem_live_map, e]
    rfl
  obtain ⟨rfl, e⟩ := HasProjections.proj_unique (h.projects P.good) hq l
  have : F.map P.map = q := by simpa using e
  subst this
  exact ⟨P.obj, P.map, t, P.good, ht, w⟩

instance : Unique (h.LiftedProjection hf hp) where
  default := Classical.choice nonempty
  uniq _ := Subsingleton.elim _ _

lemma cuts {q : y' ⟶ b} {hq : Projects q} (T : h.LiftedProjection hf hq) (c : Cuts p q) :
    Cuts S.projection T.projection := by
  refine ⟨S.good, T.good, ?_⟩
  rw [S.live_projection, T.live_projection, hf.comp_live_compl c.compl]
  rfl

lemma obj_empty (he : IsEmpty (Slot a)) : IsEmpty (Slot S.obj) := by
  rw [← arity_eq_zero, ← h.arity_obj]
  exact arity_eq_zero.mpr (S.active.isEmpty he)

def id (h : PreservesSlots F) (hf : Active f) :
    h.LiftedProjection hf (proj_id y') where
  obj := x
  projection := 𝟙 _
  tail := f
  good := proj_id _
  active := hf
  w := by simp

def composed {q : a ⟶ b} {hq : Projects q} (T : h.LiftedProjection S.active hq) :
    h.LiftedProjection hf (proj_comp hp hq) where
  obj := T.obj
  projection := S.projection ≫ T.projection
  good := proj_comp S.good T.good
  tail := T.tail
  active := T.active
  w := by rw [map_comp, assoc, T.w, S.w_assoc]

variable {r : y' ⟶ b} {hr : Projects r} (T : h.LiftedProjection hf hr)
variable {q : a ⟶ b}

def projectionFrom : ProjectionFrom x := ⟨S.obj, S.projection, S.good⟩

lemma live_mono (e : p ≫ q = r) :
    live T.projectionFrom.map ⊆ live S.projectionFrom.map := by
  change live T.projection ⊆ live S.projection
  rw [S.live_projection, T.live_projection, ← e, ← assoc]
  exact Set.preimage_mono (live_comp_le _ _)

def factor (e : p ≫ q = r) : S.obj ⟶ T.obj :=
  S.projectionFrom.restrict T.projectionFrom (S.live_mono T e)

lemma factor_projects (e : p ≫ q = r) : Projects (S.factor T e) :=
  S.projectionFrom.restrict_good T.projectionFrom _

@[reassoc]
lemma projection_factor (e : p ≫ q = r) :
    S.projection ≫ S.factor T e = T.projection :=
  S.projectionFrom.restrict_comm T.projectionFrom _

@[reassoc]
lemma factor_tail (e : p ≫ q = r) :
    F.map (S.factor T e) ≫ T.tail = S.tail ≫ q := by
  have := HasProjections.proj_epi (h.projects S.good)
  rw [← cancel_epi (F.map S.projection), ← map_comp_assoc, S.w_assoc,
    S.projection_factor, T.w, e]

def quotient (hq : Projects q) (e : p ≫ q = r) :
    h.LiftedProjection S.active hq where
  obj := T.obj
  projection := S.factor T e
  tail := T.tail
  good := S.factor_projects T e
  active := T.active
  w := S.factor_tail T e

end LiftedProjection

end PreservesSlots

open MonoidalCategory

variable {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [SymmetricCategory C]

namespace PreservesCuts

variable (h : PreservesCuts F)

def pullObj (X : SplitDiagram K C) : SplitDiagram J C where
  obj x := X.obj (F.obj x)
  map hf := X.map (h.active hf)
  map_id x := by simp
  map_comp hf hg := by simpa using X.map_comp (h.active hf) (h.active hg)
  unit hx := X.unit (h.blank _ hx)
  unit_natural _ _ _ := X.unit_natural _ _ _
  split c := X.split (h.cuts c)
  natural cx cy hf hl hr el er :=
    X.natural _ _ _ _ _ (by rw [← map_comp, ← map_comp, el])
      (by rw [← map_comp, ← map_comp, er])
  flip _ := X.flip _
  cons _ eq _ := X.cons _ (by rw [eq, F.map_id]) _
  coassoc _ _ _ _ e₁ e₂ e₃ :=
    X.coassoc _ _ _ _ (by rw [← map_comp, e₁]) (by rw [← map_comp, ← map_comp, e₂])
      (by rw [← map_comp, e₃])

variable (C)

def pull : SplitDiagram K C ⥤ SplitDiagram J C where
  obj := h.pullObj
  map f := {
    app := fun x => f.app (F.obj x)
    natural := fun _ => f.natural _
    unit := fun _ => f.unit _
    split := fun _ => f.split _
  }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma homotopical_pull [Relative C] : Homotopical (h.pull C) := by
  intro X Y f hf x
  exact hf (F.obj x)

universe v₃ u₃

lemma comp_pull {L : Type u₃} [Category.{v₃} L] [HasProjections L] {G : K ⥤ L}
    (k : PreservesCuts G) :
    (h.comp k).pull C = k.pull C ⋙ h.pull C := rfl

end PreservesCuts

theorem SplitDiagram.Segal.pull [Relative C] {X : SplitDiagram K C} (hx : X.Segal)
    (h : PreservesCuts F) :
    (h.pullObj X).Segal := by
  intro x a b p q c
  exact hx (h.cuts c)

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor MonoidalCategory

namespace SplitDiagram.Hom

variable {I J : Type*} [Category* I] [HasProjections I] [Category* J] [HasProjections J]
variable {g : I ⥤ J} {s : PreservesCuts g}
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
variable {X : SplitDiagram I C} {Y : SplitDiagram J C}
variable (f : X ⟶ s.pullObj Y)

def appAt {x : I} {x' : J} (e : g.obj x = x') : X.obj x ⟶ Y.obj x' :=
  e ▸ f.app x

theorem appAt_eq {x : I} {x' : J} (e : g.obj x = x') :
    f.appAt e = f.app x ≫ eqToHom (congrArg Y.obj e) := by
  cases e; exact (comp_id _).symm

theorem appAt_natural {x y : I} {x' y' : J}
    (ex : g.obj x = x') (ey : g.obj y = y')
    {u : x ⟶ y} {v : x' ⟶ y'} (a : Active u) (b : Active v)
    (sq : g.map u ≫ eqToHom ey = eqToHom ex ≫ v) :
    X.map a ≫ f.appAt ey = f.appAt ex ≫ Y.map b := by
  subst ex; subst ey
  simp only [eqToHom_refl, comp_id, id_comp] at sq
  subst sq
  exact f.natural a

theorem appAt_unit {x : I} {x' : J} (e : g.obj x = x')
    (h : IsEmpty (Slot x)) (h' : IsEmpty (Slot x')) :
    f.appAt e ≫ (Y.unit h').hom = (X.unit h).hom := by
  subst e
  exact f.unit h

theorem appAt_split {x y z : I} {x' y' z' : J}
    (ex : g.obj x = x') (ey : g.obj y = y') (ez : g.obj z = z')
    {p : x ⟶ y} {q : x ⟶ z} {p' : x' ⟶ y'} {q' : x' ⟶ z'}
    (c : Cuts p q) (c' : Cuts p' q')
    (hp : g.map p ≫ eqToHom ey = eqToHom ex ≫ p')
    (hq : g.map q ≫ eqToHom ez = eqToHom ex ≫ q') :
    f.appAt ex ≫ Y.split c' = X.split c ≫ (f.appAt ey ⊗ₘ f.appAt ez) := by
  subst ex; subst ey; subst ez
  simp only [eqToHom_refl, comp_id, id_comp] at hp hq
  subst hp; subst hq
  exact f.split c

end SplitDiagram.Hom

end

end OAI.CategoryTheory.DG

/-! Inducing change over strictly commuting squares. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open MonoidalCategory

universe u u' u'' u''' v v' v'' v''' w w'
variable {I : Type u} [Category.{v} I] [HasProjections I]
    {J : Type u'} [Category.{v'} J] [HasProjections J]
    {K : Type u''} [Category.{v''} K] [HasProjections K]
    {L : Type u'''} [Category.{v'''} L] [HasProjections L]
    {C : Type w} [Category.{w'} C] [MonoidalCategory C] [SymmetricCategory C]

namespace SplitDiagram.Hom

variable {i : I ⥤ J} {s : PreservesCuts i} {P : SplitDiagram I C} {Q : SplitDiagram J C}
  (u : P ⟶ s.pullObj Q)

theorem appAt_cast {x y : I} {x' y' : J}
    (e : i.obj x = x') (d : i.obj y = y') (a : x = y) (b : x' = y') :
    eqToHom (congrArg P.obj a) ≫ u.appAt d =
      u.appAt e ≫ eqToHom (congrArg Q.obj b) := by
  subst a b
  rw [eqToHom_refl, id_comp, eqToHom_refl, comp_id]

variable {f : K ⥤ I} {g : L ⥤ J} {j : K ⥤ L}
    (p : PreservesCuts f) (q : PreservesCuts g) (t : PreservesCuts j)
    (h : f ⋙ i = j ⋙ g)

omit [HasProjections I] [HasProjections J] [HasProjections K] [HasProjections L] in
private theorem natural_sq {x y : K} (r : x ⟶ y) :
    i.map (f.map r) ≫ eqToHom (congrArg (fun F => F.obj y) h) =
      eqToHom (congrArg (fun F => F.obj x) h) ≫ g.map (j.map r) := by
  simpa using (eqToHom h).naturality r

def restrictSquare : p.pullObj P ⟶ t.pullObj (q.pullObj Q) where
  app x := u.appAt (congrArg (fun F => F.obj x) h)
  natural a := u.appAt_natural _ _ (p.active a) (q.active (t.active a))
    (natural_sq h _)
  unit _ := u.appAt_unit _ _ _
  split c := u.appAt_split _ _ _ (p.cuts c) (q.cuts (t.cuts c))
    (natural_sq h _) (natural_sq h _)

omit [HasProjections I] [HasProjections J] [HasProjections K] [HasProjections L] in
include h in
theorem square_obj {x : K} {y : L} (e : j.obj x = y) :
    i.obj (f.obj x) = g.obj y :=
  (congrArg (fun F : K ⥤ J => F.obj x) h).trans (congrArg g.obj e)

theorem restrictSquare_appAt {x : K} {y : L} (e : j.obj x = y) :
    (u.restrictSquare p q t h).appAt e = u.appAt (square_obj h e) := by
  subst y; rfl

end SplitDiagram.Hom

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory DG

variable {A B : Type*} [SubstitutionSystem A] [SubstitutionSystem B] {p : A → B}
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

private lemma active_eq {K : Type*} [Category* K] [HasProjections K]
    {x y : K} (e : x = y) : Active (eqToHom e) := by
  subst y; exact Active.id _

lemma TermContext.active_toNormalized (x : TermContext B) : Active x.toNormalized := by
  rw [x.toNormalized_eq]
  exact active_eq _

private lemma map_eq {K : Type*} [Category* K] [HasProjections K]
    (Y : SplitDiagram K C) {x y : K} (e : x = y) :
    eqToHom (congrArg Y.obj e) = Y.map (active_eq e) := by
  subst y; exact (Y.map_id _).symm

private lemma pull_eq {J K : Type*} [Category* J] [HasProjections J] [Category* K]
    [HasProjections K]
    {U V : J ⥤ K} (e : U = V) (su : PreservesCuts U) (sv : PreservesCuts V) (Y : SplitDiagram K C) :
    su.pullObj Y = sv.pullObj Y := by
  subst V; rfl

private lemma app_eq {J : Type*} [Category* J] [HasProjections J]
    {X Y : SplitDiagram J C} (e : X = Y) (x : J) :
    (eqToHom e).app x = eqToHom (congrArg (fun R => R.obj x) e) := by
  subst Y; rfl

namespace SubstitutionMap

variable (r : SubstitutionMap p) (Y : SplitDiagram (TermContext B) C)

def formatted :
    r.preservesSlots_raw.toPreservesCuts.pullObj Y ⟶ r.preservesSlots.toPreservesCuts.pullObj Y :=
  eqToHom (pull_eq (by unfold functor; rw [TermContext.normalization_eq_id]; rfl) _ _ Y)

lemma formatted_app (x : TermContext A) :
    (r.formatted Y).app x = Y.map (r.raw.obj x).active_toNormalized := by
  rw [formatted, app_eq]
  simp only [TermContext.toNormalized_eq]
  exact map_eq _ (r.raw.obj x).normalize_eq.symm

end SubstitutionMap

end

end OAI.CategoryTheory.DG
