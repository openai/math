module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Winch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Boarding
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture.Moonbeam

/-!
# Zooming out

In the special case of an inclusion, the lamp at the small dock
compares with the lamp at the large dock, with exact ink at every
live tick. No equivalence assumption.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {A : Dock z F L}

variable {N : Layout S} {D : Dock z F N}

namespace Winch

variable (w : Winch z F L N) (D : Dock z F N)

@[instance_reducible] def batch :
    (z.plate F L).graph.Rep D.D.Obj where
  obj u := w.load D u.y u.X
  map f := D.send (w.turn (Bow.read f))

variable {w D}

namespace Tight

variable (h : w.Tight A D)
variable {R : DGCat.{0}} (f : Enh D.D R)

@[instance_reducible] def patch :
    A.batch.post (f.comp (w.send A D)).h ≅ (w.batch D).post f.h :=
  DG.Graph.Rep.isoMk (fun u => f.h.mapIso (h.grip u.y u.X)) <| by
    intro u v e
    change (f.comp (w.send A D)).h.map _ ≫ f.h.map (w.line A D v.y v.X) =
      f.h.map _ ≫ f.h.map _
    erw [DGCat.Obj.comp_h_map, ← f.h.map_comp, h.edge e, f.h.map_comp]
    rfl

variable [SealLaw] [Stable R]

include h in
theorem patch_in
    {p : (F → ℂ) → Price R.triCat} {r s}
    (c : ∀ ⦃z⦄, z ∈ (Lab.orthant F).tube → A.mode.Complete (p z))
    {g : Enh A.D R} (left : A.Runs p r (DMap.mk g))
    (right : A.Runs p s (DMap.mk (f.comp (w.send A D))))
    (i : A.batch.post g.h ≅ (w.batch D).post f.h) :
    ∃ j : g ≅ f.comp (w.send A D), ∀ u : z.Cell F L,
      atV j.hom (A.cell u.y u.X) ≫ f.h.map (w.line A D u.y u.X) = i.hom.app u := by
  let b := h.patch f
  obtain ⟨j, e⟩ := Dock.compare h.clear.port.ready c left right (i ≪≫ b.symm)
  refine ⟨j, fun u => ?_⟩
  let t := DG.Graph.Rep.isoAt b u
  change atV j.hom (A.batch.obj u) ≫ t.hom = _
  rw [e]
  change (i.hom.app u ≫ t.inv) ≫ t.hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Tight
end Winch

namespace Aperture

variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {m : S.Move} {k : Wind L N}

theorem Inked.runs [PricingAPI] (h : a.Inked A m) (g : x.metal.Good)
    {c : Course F σ} (r : c.Runs a.stencil) :
    A.Runs (c.price d g) 1 (DMap.mk (a.lamp A m)) := by
  rw [lamp, DMap.mk_rep]
  exact c.runs g r h.shines

/-- A zooming comparison of two lamps. -/
structure Zoom (a : Aperture z F d) (A : Dock z F L) (D : Dock z F N)
    (k : Wind L N) (m : S.Move) where
  iso : a.lamp A m ≅ (a.lamp D m).comp ((Winch.boost k).send A D)
  ink (v X t) : a.Sees v t →
    a.ink A m v X t ≫
        atV (atV iso.hom (A.cell v X)) (corner d t.level) ≫
          (a.snapshot D m t).map ((Winch.boost k).line A D v X) =
      a.ink D m (v.enlarge k.roles) X t

private theorem mirror_zoom (h : a.Inked D m)
    (r : L.rolesSeed ⊆ N.rolesSeed) (g : L.regionSeed ≤ N.regionSeed) :
    Mirror (R := a.log m L)
      (X := ((Winch.boost (Wind.byLe r g)).batch D).post (a.lamp D m).h)
      (fun u t => a.ink D m (u.y.enlarge r) u.X t) where
  iso u t := h.iso (u.y.enlarge r) u.X t
  tick u _ _ f := h.tick (u.y.enlarge r) u.X f
  edge e t := h.send ((Winch.boost (Wind.byLe r g)).turn (Bow.read e)) t

variable [SealLaw] [PrismLaw] [PricingAPI] [InkLaw] [U.CI]

theorem exists_zoom (e : k.motion = none)
    (h : (Winch.boost k).Tight A D)
    (i : a.Inked A m) (j : a.Inked D m) :
    Nonempty (a.Zoom A D k m) := by
  obtain ⟨r, s, rfl⟩ : ∃ r s, k = Wind.byLe r s := by
    obtain ⟨m, r, s⟩ := k
    change m = _ at e
    subst m
    exact ⟨r, (S.one_act _).ge.trans s, rfl⟩
  let k := Wind.byLe r s
  obtain ⟨q, n⟩ := i.mirror.align (mirror_zoom j r s) x.good (log_positive i.opens m)
  obtain ⟨c, f⟩ := Course.exists_runs i.opens.cover
  have b : A.Runs (c.price d x.good) (1*1)
      (DMap.mk ((a.lamp D m).comp ((Winch.boost k).send A D))) := by
    rw [DMap.mk_comp]
    exact fun _ t => (h.shows one_pos t).trans (j.runs x.good f t)
  obtain ⟨l, o⟩ := h.patch_in (a.lamp D m)
    (fun _ => c.complete x.good A.mode) (i.runs x.good f) b q
  refine ⟨⟨l, fun v X t ht => ?_⟩⟩
  have t₀ := congrArg (atV · (corner d t.level)) (o ⟨v, X⟩)
  rw [atV_comp] at t₀
  exact (congrArg (a.ink A m v X t ≫ ·) t₀).trans (n ⟨v, X⟩ _ ht)

end Aperture
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
