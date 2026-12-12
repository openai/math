import OAI.CategoryTheory.DG.HasObjectLabels
import OAI.CategoryTheory.DG.SeamSubstitution
import OAI.Geometry.Skein.Collar.PlacementClasses

/-!
An active unary arrow of placement classes admits a geometric lift tracking its action on collar
points.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology

open EnhancedSewing
open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.BarGluing
  OAI.CategoryTheory.DG.SubstitutionSystem

variable {h : PhaseMode} {a b d : BoundaryColor h} {x y z : TermContext (BoundaryColor h)}

structure PlacementLift (t : Term x b) where
  placement : Placement x.color b
  fits : placement.erase = t

namespace PlacementLift
variable {t : Term x b}

theorem used_placement (s : PlacementLift t) : s.placement.used = used t :=
  s.placement.used_erase.symm.trans (congrArg (SubstitutionSystem.used (x := x) (c := b)) s.fits)

variable (f : y ⟶ x) (u : ∀ i, PlacementLift (f.term i))

private theorem disjointUses : Placement.disjointUses (fun i => (u i).placement) := by
  simp only [Placement.disjointUses, used_placement]
  exact f.apart

def subst (s : PlacementLift t) : PlacementLift (sub t f.term f.apart) where
  placement := s.placement.sub _ (disjointUses f u)
  fits := by
    have h := (Placement.disjointUses_erase_iff _).mpr (disjointUses f u)
    refine (Placement.erase_sub _ _ _ h).trans ?_
    change sub (x := x) s.placement.erase (fun i => (u i).placement.erase) h = _
    simp only [PlacementLift.fits]

def ofVariable (x : TermContext (BoundaryColor h)) (i : x.Pos) {d : BoundaryColor h}
    (e : x.color i = d) :
    PlacementLift (x.asVar i d e) :=
  by subst d; exact ⟨.var x.color i,Placement.erase_var x.color i⟩

abbrev InteriorPoint (a : BoundaryColor h) := a.region.chamber.inside.X

def Connects (s : PlacementLift t) (i : x.Pos) (p : InteriorPoint (x.color i))
    (q : InteriorPoint b) :=
  ∃ h : i ∈ s.placement.used, (s.placement.leg h).ambient.f p = q

theorem selvage_way (x : TermContext (BoundaryColor h)) (i : x.Pos) {d : BoundaryColor h}
    (e : x.color i = d) (p : InteriorPoint (x.color i)) :
    (ofVariable x i e).Connects i p (e ▸ p) := by
  subst d; exact ⟨rfl, rfl⟩

theorem weave_way (s : PlacementLift t) (j : y.Pos) (i : x.Pos) {p q r}
    (hu : (u i).Connects j p q) (hs : s.Connects i q r) :
    (s.subst f u).Connects j p r := by
  obtain ⟨hj, rfl⟩ := hu
  obtain ⟨hi, rfl⟩ := hs
  unfold Connects subst
  refine ⟨⟨⟨i, hi⟩, hj⟩, ?_⟩
  change (((s.placement.sub _ (disjointUses f u)).leg (i := j) _).ambient.f _) = _
  rw [Placement.leg_sub (hi := hi) (hj := hj)]
  rfl

end PlacementLift

abbrev ArrowLift (f : BarGluing.ActiveMap x ctx⟦a⟧) :=
  PlacementLift (t := f.underlying.term (0 : Fin 1))

namespace ArrowLift
variable {f : BarGluing.ActiveMap x ctx⟦a⟧}

theorem hits (s : ArrowLift f) (i : x.Pos) : i ∈ s.placement.used := by
  obtain ⟨j, hj⟩ := (TermContext.active_iff _).mp f.active i
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  rwa [s.used_placement]

open PlacementLift (InteriorPoint)

abbrev route (s : ArrowLift f) (i : x.Pos) : InteriorPoint (x.color i) → InteriorPoint a :=
  (s.placement.leg (s.hits i)).ambient.f

theorem align {g : BarGluing.ActiveMap x ctx⟦a⟧} (s : ArrowLift f) (t : ArrowLift g)
    (h : ∀ i p, s.route i p = t.route i p) : f = g := by
  apply ActiveCat.Hom.ext
  have e : s.placement = t.placement := Placement.ext
    (Set.ext fun i => iff_of_true (s.hits i) (t.hits i))
    (fun i _ _ => Embedding.ext (funext (h i)))
  apply TermContext.hom_ext; intro j
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  exact s.fits.symm.trans ((congrArg Placement.erase e).trans t.fits)

def refl (a : BoundaryColor h) : ArrowLift (a := a) (𝟙 _) :=
  PlacementLift.ofVariable ctx⟦a⟧ (0 : Fin 1) rfl

private theorem way (s : ArrowLift f) (i p) : s.Connects i p (s.route i p) :=
  ⟨s.hits i, rfl⟩

private theorem via (s : ArrowLift f) (i p q) (h : s.Connects i p q) : s.route i p = q :=
  h.choose_spec

private def one (s : ArrowLift f) : ∀ i, PlacementLift (f.underlying.term i) :=
  Fin.cases s (fun i => Fin.elim0 i)

/-- `ArrowLift` unary composition. -/
def after {g : BarGluing.ActiveMap ctx⟦a⟧ ctx⟦b⟧} (t : ArrowLift g) (s : ArrowLift f) :
    ArrowLift (f ≫ g) :=
  t.subst f.underlying s.one

theorem after_route {g : BarGluing.ActiveMap ctx⟦a⟧ ctx⟦b⟧} (t : ArrowLift g) (s : ArrowLift f)
    (i p) :
    (t.after s).route i p = t.route (0 : Fin 1) (s.route i p) :=
  via _ _ _ _ (t.weave_way f.underlying s.one i (0 : Fin 1) (s.way i p) (t.way (0 : Fin 1) _))

variable (c : ContextPartition x y z)
variable {u : BarGluing.ActiveMap y ctx⟦a⟧} {v : BarGluing.ActiveMap z ctx⟦b⟧}
variable {k : BarGluing.ActiveMap ctx⟦a, b⟧ ctx⟦d⟧}

private def two (l : ArrowLift u) (r : ArrowLift v) :
    ∀ i, PlacementLift ((splitMap c u v).underlying.term i) :=
  Fin.cases
    (l.subst c.fst fun i => PlacementLift.ofVariable x (c.leftIndex i) (c.left_color i))
    (Fin.cases
      (r.subst c.snd fun i => PlacementLift.ofVariable x (c.rightIndex i) (c.right_color i))
      (fun i => Fin.elim0 i))

def precompPair (g : ArrowLift k) (l : ArrowLift u) (r : ArrowLift v) :
    ArrowLift (splitMap c u v ≫ k) :=
  g.subst (splitMap c u v).underlying (two c l r)

theorem precompPair_left (g : ArrowLift k) (l : ArrowLift u) (r : ArrowLift v) (i p) :
    (g.precompPair c l r).route (c.leftIndex i) p =
      g.route (0 : Fin 2) (l.route i (c.left_color i ▸ p)) :=
  via _ _ _ _ (g.weave_way (splitMap c u v).underlying (two c l r) _ (0 : Fin 2)
    (l.weave_way c.fst (fun j => PlacementLift.ofVariable x _ (c.left_color j)) _ i
      (PlacementLift.selvage_way x _ (c.left_color i) p) (l.way i _))
    (g.way (0 : Fin 2) _))

theorem precompPair_right (g : ArrowLift k) (l : ArrowLift u) (r : ArrowLift v) (i p) :
    (g.precompPair c l r).route (c.rightIndex i) p =
      g.route (1 : Fin 2) (r.route i (c.right_color i ▸ p)) :=
  via _ _ _ _ (g.weave_way (splitMap c u v).underlying (two c l r) _ (1 : Fin 2)
    (r.weave_way c.snd (fun j => PlacementLift.ofVariable x _ (c.right_color j)) _ i
      (PlacementLift.selvage_way x _ (c.right_color i) p) (r.way i _))
    (g.way (1 : Fin 2) _))

end ArrowLift

namespace Placement

def toArrow (t : Placement x.color a) (ht : t.used = univ) : BarGluing.ActiveMap x ctx⟦a⟧ where
  underlying := termArrow t.erase
  active := active_termArrow _ (t.used_erase.trans ht)

end Placement

end

end OAI.Geometry.Skein.Collar
