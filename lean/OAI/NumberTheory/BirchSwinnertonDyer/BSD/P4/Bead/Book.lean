module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.PagesWin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BeadWick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.HubRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr

/-!
# Sheet and band gauges

Integral VP gauges at the master scroll, for sheets (`Book`) and
bands. The band also has gauge at datum from bead family.
Use bands as integral intermediary to make restrictions rational,
but splittings still integral.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 P3 Log SharedCat Scroll

variable {C : Context}

/-- A gauge on the master scroll. -/
structure Leaf (x : (hub C).Box) where
  vp : Hub C
  concrete : vp.IsConcrete
  rep : RepBy x.sec vp

variable {P Q : Width}


abbrev through (g : Glass C.R) : Hub C ⥤ (hub C).vpG g :=
  g.pushVP (hub C)

abbrev hubQ (C : Context) := through (.rat C.R) (C := C)

namespace Leaf

variable {x : (hub C).Box}

theorem available (h : x.Sound) : Nonempty (Leaf x) := by
  obtain ⟨_,c,⟨r⟩⟩ := Forge.has_concrete_rep (h.blank.pm.repr h.conc)
  exact ⟨⟨_,c,r⟩⟩

abbrev more (A : Leaf x) (g : Glass C.R) :
    RepBy (x.secG g) ((through g).obj A.vp) :=
  x.moreRep (g := .clear _) g A.rep

variable {u : (hub C).Tray} {d e : (hub C).T}

section Go

variable (A : Leaf (u.box d)) (B : Leaf (u.box e)) (l : d ≤ e)

def go : A.vp ⟶ B.vp :=
  A.rep.send B.rep ((Γ u.slot).go l)

theorem rel_go :
    A.rep.Rel B.rep ((Γ u.slot).go l) (A.go B l) :=
  A.rep.rel_send ..

theorem more_go (g : Glass C.R) :
    (A.more g).Rel (B.more g)
      ((Γ (u.slotG g)).go l) ((through g).map (A.go B l)) :=
  ((u.box d).along_more (g := .clear _) g A.rep).rel ((u.box e).along_more (g := .clear _) g B.rep)
    (A.rel_go B l) (u.go_more (.clear _) g l)


theorem more_go_iso (g : Glass C.R) (h : IsIso ((Γ (u.slotG g)).go l)) :
    IsIso ((through g).map (A.go B l)) := by
  rw [← (A.more_go B l g).send]
  infer_instance

end Go

section Restrict

variable (B : Leaf (u.box d)) (A : Leaf (u.leaf.box d))

def take : A.vp ⟶ B.vp :=
  A.rep.send B.rep ((Γmap u.π).app d)

theorem rel_take :
    A.rep.Rel B.rep ((Γmap u.π).app d) (B.take A) :=
  A.rep.rel_send ..

theorem more_take (g : Glass C.R) :
    (A.more g).Rel (B.more g)
      ((Γmap (u.πG g)).app d) ((through g).map (B.take A)) :=
  ((u.leaf.box d).along_more (g := .clear _) g A.rep).rel ((u.box d).along_more (g := .clear _) g B.rep)
    (B.rel_take A) (u.π_more (.clear _) g d)

end Restrict

end Leaf

variable (C) (s : Spec) (w : Wrd Unit)

abbrev ground (τ : ℕ) : Hub C := (family C s).word w τ 0

abbrev groundLeaf (τ) : Leaf (box C s w τ) :=
  ⟨ground C s w τ, (family C s).word_concrete .., boxRep C s w τ⟩

def bandLeaf (P) (τ) : Leaf ((tray C s w τ).box ((master C).twist P)) :=
  Classical.choice (Leaf.available (tray_sound ..))

abbrev bandVP (P τ) := (bandLeaf C s w P τ).vp

abbrev bandRep (P τ) := (bandLeaf C s w P τ).rep

abbrev elevate (hp : nominal C ≤ P) (τ : ℕ) : ground C s w τ ⟶ bandVP C s w P τ :=
  Leaf.go (u := tray C s w τ)
    (groundLeaf C s w τ) (bandLeaf C s w P τ) ((master C).datum_le hp)

theorem elevate_iso (hp : nominal C ≤ P) (τ) : IsIso ((hubQ C).map (elevate C s w hp τ)) :=
  Leaf.more_go_iso (u := tray C s w τ) (groundLeaf C s w τ)
    (bandLeaf C s w P τ) ((master C).datum_le hp) (.rat _)
    ((master C).band_datum_iso s w τ hp)

structure Book where
  vp (P : Width) : Hub C
  concrete (P : Width) : (vp P).IsConcrete
  rep {P : Width} (hp : eaves C s w ≤ P) :
    RepBy ((master C).sheet w P).sec (vp P)

theorem exists_book : Nonempty (Book C s w) := by
  have ex (P : Width) : ∃ x : Hub C, x.IsConcrete ∧
      (eaves C s w ≤ P → Nonempty (RepBy ((master C).sheet w P).sec x)) := by
    by_cases hp : eaves C s w ≤ P
    · obtain ⟨A⟩ := Leaf.available (eaves_sound hp)
      exact ⟨A.vp,A.concrete,fun _ => ⟨A.rep⟩⟩
    · exact ⟨_,(groundLeaf C s w 1).concrete,fun h => (hp h).elim⟩
  choose vp hc hr using ex
  exact ⟨⟨vp,hc,fun hp => Classical.choice (hr _ hp)⟩⟩

def wireBook : Book C s 1 where
  vp P := (master C).wireVP P
  concrete := (master C).wireVP_concrete
  rep hp := (master C).wireRep ((eaves_nominal _ _ _).trans hp)

def primaryBook (V : Primary) : Book C s (plus V s.lo) :=
  Classical.choice (exists_book ..)

namespace Book

variable {C s w} (A : Book C s w)

abbrev leaf (hp : eaves C s w ≤ P) : Leaf ((master C).sheet w P) :=
  ⟨_, A.concrete P, A.rep hp⟩

abbrev take (hp : eaves C s w ≤ P) (τ) : A.vp P ⟶ bandVP C s w P τ :=
  (bandLeaf C s w P τ).take (A.leaf hp)

theorem rel_take (hp : eaves C s w ≤ P) (τ) :
    (A.rep hp).Rel (bandRep C s w P τ)
      ((Γmap (tray C s w τ).π).app ((master C).twist P)) (A.take hp τ) :=
  (bandLeaf C s w P τ).rel_take (A.leaf hp)

theorem split_take (hp : eaves C s w ≤ P) {τ} (ht : τ = 1 ∨ τ = 2) :
    IsSplitEpi (A.take hp τ) := by
  have := eaves_split hp ht
  exact (A.rel_take hp τ).epi.mp (IsSplitEpi.epi _ (hf := this))

open Classical in
def restrict (P : Width) (τ) :
    (hubQ C).obj (A.vp P) ⟶ (hubQ C).obj (ground C s w τ) :=
  if hp : eaves C s w ≤ P then
    have := elevate_iso C s w ((eaves_nominal _ _ _).trans hp) τ
    (hubQ C).map (A.take hp τ) ≫ inv ((hubQ C).map (elevate C s w ((eaves_nominal _ _ _).trans hp) τ))
  else 0

theorem restrict_elevate (hp : eaves C s w ≤ P) (τ) :
    A.restrict P τ ≫ (hubQ C).map (elevate C s w ((eaves_nominal _ _ _).trans hp) τ) =
      (hubQ C).map (A.take hp τ) := by
  rw [restrict, dite_eq_left hp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

open Classical in
def split (P : Width) (τ) : ground C s w τ ⟶ A.vp P :=
  if h : eaves C s w ≤ P ∧ (τ = 1 ∨ τ = 2) then
    have := A.split_take h.1 h.2
    elevate C s w ((eaves_nominal _ _ _).trans h.1) τ ≫ section_ (A.take h.1 τ)
  else 0

theorem split_restrict (hp : eaves C s w ≤ P) {τ} (ht : τ = 1 ∨ τ = 2) :
    (hubQ C).map (A.split P τ) ≫ A.restrict P τ = 𝟙 _ := by
  have := A.split_take hp ht
  have := elevate_iso C s w ((eaves_nominal _ _ _).trans hp) τ
  rw [← cancel_mono ((hubQ C).map (elevate C s w ((eaves_nominal _ _ _).trans hp) τ)),
    Category.assoc, A.restrict_elevate hp τ, ← Functor.map_comp,
    split, dite_eq_left ⟨hp, ht⟩, Category.assoc, IsSplitEpi.id, Category.comp_id, Category.id_comp]

abbrev go (hp : eaves C s w ≤ P) (le : P ≤ Q) : A.vp P ⟶ A.vp Q :=
  Leaf.go (u := (master C).sheetTray w) (A.leaf hp) (A.leaf (hp.trans le)) ((master C).twist_mono le)

theorem rel_go (hp : eaves C s w ≤ P) (le : P ≤ Q) :
    (A.rep hp).Rel (A.rep (hp.trans le))
      ((Γ ((master C).room w)).go ((master C).twist_mono le)) (A.go hp le) :=
  Leaf.rel_go (u := (master C).sheetTray w) (A.leaf hp) (A.leaf (hp.trans le)) _

end Book

abbrev bandGo (τ) (le : P ≤ Q) : bandVP C s w P τ ⟶ bandVP C s w Q τ :=
  Leaf.go (u := tray C s w τ) (bandLeaf C s w P τ) (bandLeaf C s w Q τ) ((master C).twist_mono le)

theorem rel_bandGo (τ) (le : P ≤ Q) :
    (bandRep C s w P τ).Rel (bandRep C s w Q τ)
      ((Γ (tray C s w τ).slot).go ((master C).twist_mono le)) (bandGo C s w τ le) :=
  Leaf.rel_go (u := tray C s w τ) (bandLeaf C s w P τ) (bandLeaf C s w Q τ) _

theorem rel_elevate (hp : nominal C ≤ P) (τ) :
    (boxRep C s w τ).Rel (bandRep C s w P τ)
      ((Γ (tray C s w τ).slot).go ((master C).datum_le hp)) (elevate C s w hp τ) :=
  Leaf.rel_go (u := tray C s w τ) (groundLeaf C s w τ) (bandLeaf C s w P τ) _

theorem elevate_bandGo (hp : nominal C ≤ P) (le : P ≤ Q) (τ) :
    elevate C s w hp τ ≫ bandGo C s w τ le = elevate C s w (hp.trans le) τ := by
  have he := (rel_elevate C s w hp τ).comp (rel_bandGo C s w τ le)
  rw [CategoryTheory.Functor.go_go] at he
  exact he.unique (rel_elevate C s w (hp.trans le) τ)

namespace Book

variable {C s w} (A : Book C s w)

theorem go_take (hp : eaves C s w ≤ P) (le : P ≤ Q) (τ) :
    A.go hp le ≫ A.take (hp.trans le) τ = A.take hp τ ≫ bandGo C s w τ le := by
  have he := (A.rel_go hp le).comp (A.rel_take (hp.trans le) τ)
  erw [(Γmap (tray C s w τ).π).go_naturality ((master C).twist_mono le)] at he
  exact he.unique ((A.rel_take hp τ).comp (rel_bandGo C s w τ le))

theorem go_restrict (hp : eaves C s w ≤ P) (le : P ≤ Q) (τ) :
    (hubQ C).map (A.go hp le) ≫ A.restrict Q τ = A.restrict P τ := by
  have np : nominal C ≤ P := (eaves_nominal _ _ _).trans hp
  have := elevate_iso C s w (np.trans le) τ
  rw [← cancel_mono ((hubQ C).map (elevate C s w (np.trans le) τ)),
    Category.assoc, A.restrict_elevate (hp.trans le), ← elevate_bandGo C s w np le,
    CategoryTheory.Functor.map_comp, ← Category.assoc, A.restrict_elevate hp,
    ← CategoryTheory.Functor.map_comp, go_take, CategoryTheory.Functor.map_comp]

end Book

lemma wireBook_go (hp : eaves C s 1 ≤ P) (le : P ≤ Q) :
    (wireBook C s).go hp le = (master C).wireGo le :=
  ((wireBook C s).rel_go hp le).unique ((master C).wireRep_go ((eaves_nominal _ _ _).trans hp) le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
