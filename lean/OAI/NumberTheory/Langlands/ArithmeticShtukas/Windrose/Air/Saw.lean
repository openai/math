module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Reel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Vane
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Tuning

/-!
# Turnover issues vanes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero _root_.CategoryTheory PIT

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false


abbrev aperture (G : Face) (pin : Col) (c : ℚ) (z : Qty) :=
  G.White z ∧ c ≤ z pin

abbrev channel (b : Spark g) (w : Coord g) (c : ℚ) : Channel :=
  ⟨aperture w.lhs b.hub c, aperture w.rhs b.twin.hub c⟩

variable {x y : Swatch g} {i j : A.Pad}
  (k : Fitment e x i) (m : Fitment e y j)

namespace Fitment

abbrev port : Port A i.data x.shape := ⟨k.star⟩

abbrev plain {c} (l : (k.scope c).Eye) : k.port.Eye :=
  Objective.Scope.widen ((k.scope c).top) l

lemma widen {c} {pin : Col} (eq : k.pin.val = pin) (l : (k.scope c).Eye) :
    aperture x.shape pin c (k.plain l).w := by
  rw [← eq]
  exact ⟨l.ok.live,l.ok.sel⟩

lemma sharpen {l : k.port.Eye} {c} (h : c ≤ l.w k.pin) :
    ∃ l' : (k.scope c).Eye, k.plain l' = l :=
  ⟨⟨l.p,l.rank,⟨l.ok.live,h⟩⟩,rfl⟩

variable {u : (A.obj x i).venue.C ⟶ (A.obj y j).venue.C}
    {pin : Col} {c : ℚ} (r : Reel (aperture x.shape pin c) k.port m.port u)

private lemma glow
    (l : Lens k.star.focus) (n : Lens m.star.focus)
    (t : Matinee (A.obj x i).seed (A.obj y j).seed)
    (i : (k.scope c).Eye) (j : (m.scope c).Eye)
    (δ : IsoA (A.f.see mainU (l.wire i)) (A.f.see mainU (n.wire j))) :
    (l.album _).Glows (n.album _) t (k.plain i) (m.plain j) δ →
    (l.album _).Glows (n.album _) t i j δ :=
  id

lemma flows_glow (l : (k.scope c).Eye) (n : (m.scope c).Eye) (δ)
    (h : r.flow (k.plain l) (m.plain n) δ) :
    (k.album c).Glows (m.album c) r.flick.reel l n δ ∧
    GlowClean e.d (A.f.zone mainU) δ.hom :=
  ⟨glow k m _ _ _ _ _ _ (r.glow h), Flick.clean e k.star.sharp m.star.sharp (r.glow h)⟩

@[instance_reducible]
def vane : Vane k m c where
  movie := r.flick.reel
  flow j l := r.flow (k.plain j) (m.plain l)
  glows _ _ _ h := (flows_glow k m r _ _ _ h).1
  clean _ _ _ h := (flows_glow k m r _ _ _ h).2

omit [Serre.Available] [Db.Law] in
private lemma directs_on {C D : DGCat.{0}} [DG.Stable C] [DG.Stable D]
    {x : C.triCat.ac} {y : D.triCat.ac} {a : Matinee x y} {d : C ⟶ D}
    (h : Directs a d) : a.On d :=
  let ⟨i⟩ := h
  ⟨{ app := fun X => acIso (i.app (C.triCat.unpack X))
     natural := fun f => i.hom.naturality f.untri }⟩

lemma vane_on : (k.vane m r).On u :=
  directs_on r.flick.directs

private lemma sweep {l : (k.scope c).Eye} {n : (m.scope c).Eye}
    (h : aperture x.shape pin c (k.plain l).w) (eq : (k.plain l).w = (m.plain n).w) :
    ∃ δ, (k.vane m r).flow l n δ := by
  obtain ⟨δ,d⟩ := r.moves h eq
  exact ⟨δ,d⟩

variable (hx : k.pin.val = pin) (hy : m.pin.val = pin)
include hx hy

lemma ahead : (k.vane m r).Ahead := by
  intro i
  have g := k.widen hx i
  obtain ⟨l,eq⟩ := r.target g
  obtain ⟨j,rfl⟩ := m.sharpen (c := c) (l := l) (by rw [eq,hy]; exact g.2)
  exact ⟨j,sweep k m r g eq.symm⟩

lemma astern (same : x.shape = y.shape) : (k.vane m r).Astern := by
  intro j
  have g : aperture x.shape pin c (m.plain j).w := same.symm ▸ m.widen hy j
  obtain ⟨l,eq⟩ := r.source g
  obtain ⟨i,rfl⟩ := k.sharpen (c := c) (l := l) (by rw [eq,hx]; exact g.2)
  exact ⟨i,sweep k m r (k.widen hx _) eq⟩

end Fitment
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
