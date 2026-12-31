module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Zoom
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture.Moonbeam

/-!
# Winch collar and mirror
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

variable {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {m n : S.Move} {w : Winch z F L N}
    {r : Press.Recipe x.Ws x.Ws}

namespace Aperture

abbrev beat (a : Aperture z F d) {q} (v : z.Lad F q) (X : x.Spool) {t u : Line ℚ d} (f : t ⟶ u) :=
  x.Ws.F.map (X ◁ₐ a.tick v f)

end Aperture

namespace Winch

variable (w : Winch z F L N)

@[instance_reducible] def rise : (z.plate F L).graph.Map (z.plate F N).graph where
  obj u := ⟨w.word u.y, w.wire u.X⟩
  map e := z.write F N (w.turn (Bow.read e))

/-- Collar around a winch. Left side is ink at outlet a on the new load.
Right side is ink at inlet `w.inlet a`, then apply the recipe `r`.
Inlet and outlet at bays m and n respectively. -/
structure Collar (a : Aperture z F d) (m n : S.Move) (r : Press.Recipe x.Ws x.Ws) where
  zip (v : z.Y F L) (X : x.Spool) (t : Line ℚ d) :
    x.Ws.arr (w.wire X ⊗ₒ a.page (w.word v) t)
      (r.obj (X ⊗ₒ (w.inlet a).page v t))
  iso (v X t) : (w.inlet a).Sees v t → (zip v X t).IsIso
  tick (v X) {t u : Line ℚ d} (f : t ⟶ u) :
    (w.inlet a).Sees v t → (w.inlet a).Sees v u →
    a.beat (w.word v) (w.wire X) f ≫ₐ zip v X u =
      zip v X t ≫ₐ r.map ((w.inlet a).beat v X f)
  turn {u v X Y} (f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩) (t) :
    (w.inlet a).Sees u t → (w.inlet a).Sees v t →
    a.stroke n (w.turn f) t ≫ₐ zip v Y t =
      zip u X t ≫ₐ r.map ((w.inlet a).stroke m f t)

variable {w} [Db.Law]

omit [Db.Law] in
theorem lift_square {s : Enh x.C x.C} (i : r.Fit s)
    {X Y X' Y'} {f : x.Ws.arr X Y} {g : x.Ws.arr X' Y'}
    {p : x.Ws.arr X (r.obj X')} {q : x.Ws.arr Y (r.obj Y')}
    (e : f ≫ₐ q = p ≫ₐ r.map g) :
    dye f ≫ dye q ≫ (i.cmp _).hom =
      (dye p ≫ (i.cmp _).hom) ≫ s.h.map (dye g) := by
  erw [← Category.assoc, ← dye_seq, e, dye_seq, Category.assoc,
    Category.assoc]
  exact congrArg (dye p ≫ ·) (i.comm g)

namespace Collar

variable (c : w.Collar a m n r)
    {s : Enh x.C x.C} (i : r.Fit s)

theorem aligned [PrismLaw] [InkLaw] [U.CI]
    (h : (w.inlet a).Inked A m) (k : a.Inked D n) :
    ∃ j : A.batch.post
        ((s.post (shape ℚ d)).comp ((w.inlet a).lamp A m)).h ≅
        (w.batch D).post (a.lamp D n).h,
      ∀ v X t, (w.inlet a).Sees v t →
        ((dye (c.zip v X t) ≫ (i.cmp _).hom) ≫ s.h.map ((w.inlet a).ink A m v X t)) ≫
          atV (j.hom.app ⟨v, X⟩) (corner d t.level) =
          a.ink D n (w.word v) (w.wire X) t := by
  let R := (a.log n N).pre w.rise
  let r : Badge R ((w.batch D).post (a.lamp D n).h) :=
    fun u => a.ink D n (w.word u.y) (w.wire u.X)
  have right : Mirror r := {
    iso u := k.iso (w.word u.y) (w.wire u.X)
    tick u _ _ := k.tick (w.word u.y) (w.wire u.X)
    edge e := k.send (w.turn (Bow.read e)) }
  have l (u : z.Cell F L) (t) := (w.sees a u.y t).mpr
  have left₀ := (h.mirror.post s).adjust (R' := R) l
    (fun u t => dye (c.zip u.y u.X t) ≫ (i.cmp _).hom)
    (fun u t e => by
      have := dye_isIso (c.iso u.y u.X t (l u t e))
      refine @IsIso.comp_isIso _ _ _ _ _ _ _ this ?_
      exact Iso.isIso_hom (i.cmp _))
    (fun u _ _ f e e' => lift_square i (c.tick u.y u.X f (l u _ e) (l u _ e')))
    (fun {u v} f t e e' => lift_square i
      (c.turn (Bow.read f) t (l u _ e) (l v _ e')))
  have left : Mirror (R := R) (X := A.batch.post
      ((s.post (shape ℚ d)).comp ((w.inlet a).lamp A m)).h)
      (fun u t => (dye (c.zip u.y u.X t) ≫ (i.cmp _).hom) ≫
        s.h.map ((w.inlet a).ink A m u.y u.X t)) := {
    iso := left₀.iso
    tick := left₀.tick
    edge := by
      intro u v e t g h
      dsimp only [DG.Graph.Rep.post]
      rw [DGCat.Obj.comp_h_map]
      exact left₀.edge e t g h }
  have p : (x.metal.portrait d).Positive R :=
    ⟨fun u => k.opens.high (w.word u.y),
      fun {u t} _ => Db.lands x.E (x.Ws.F (a.row (w.rise.obj u) t))⟩
  obtain ⟨j, q⟩ := left.align right x.good p
  exact ⟨j, fun v X t e => q ⟨v, X⟩ t ((w.sees a v t).mp e)⟩

end Collar

variable [PrismLaw] [PricingAPI] [ComparisonAPI] [InkLaw] [U.CI]
    {e : Course F σ}
    {s : Enh x.C x.C} (i : r.Fit s)

omit [PrismLaw] [ComparisonAPI] in
theorem outlet
    (k : a.Inked D n) (he : e.Runs (w.inlet a).stencil)
    {z} (hz : z ∈ (Lab.orthant F).tube) :
    (DMap.mk (a.lamp D n)).Shows (D.price (w.forward z)) (e.price d x.good z) 1 := by
  rw [Aperture.lamp, DMap.mk_rep]
  have u : a.stencil.route (e.point z) = w.forward z :=
    (w.forward_route a _).symm.trans (congrArg _ (he hz))
  rw [← u]
  exact (k.shines (e.safe hz) (u.symm ▸ w.safe hz)).shows x.good

omit [PrismLaw] in
include i in
theorem inlet_runs (h : (w.inlet a).Inked A m) (he : e.Runs (w.inlet a).stencil)
    (hp : 0 < w.weight) (scale : r.Measures w.weight) :
    A.Runs (e.price d x.good) w.weight
      (DMap.mk ((s.post (shape ℚ d)).comp ((w.inlet a).lamp A m))) := by
  intro _ hz
  rw [DMap.mk_comp, ← one_mul w.weight]
  exact (h.runs x.good he hz).trans (e.shows_post x.good x.good
    (Press.Recipe.Fit.shows i hp scale) hz)

namespace Collar

variable [SealLaw]

theorem snaps (c : w.Collar a m n r)
    (tight : w.Tight A D) (hp : 0 < w.weight) (scale : r.Measures w.weight)
    (h : (w.inlet a).Inked A m) (k : a.Inked D n) :
    ∃ j : (s.post (shape ℚ d)).comp ((w.inlet a).lamp A m) ≅
      (a.lamp D n).comp (w.send A D),
      ∀ v X t, (w.inlet a).Sees v t →
        dye (c.zip v X t) ≫ (i.cmp _).hom ≫ s.h.map ((w.inlet a).ink A m v X t) ≫
          atV (atV j.hom (A.cell v X)) (corner d t.level) ≫
          (a.snapshot D n t).map (w.line A D v X) =
          a.ink D n (w.word v) (w.wire X) t := by
  obtain ⟨e, he⟩ := Course.exists_runs h.opens.cover
  obtain ⟨l, u⟩ := c.aligned i h k
  obtain ⟨j, g⟩ := tight.patch_in (a.lamp D n)
    (fun _ => e.complete x.good A.mode)
    (inlet_runs i h he hp scale)
    (fun _ hz => by
      rw [DMap.mk_comp]
      exact (tight.shows hp hz).trans (outlet k he hz)) l
  refine ⟨j, fun v X t f => ?_⟩
  have p := congrArg (atV · (corner d t.level)) (g ⟨v, X⟩)
  rw [atV_comp] at p
  erw [← Category.assoc (dye _), ← Category.assoc]
  exact (congrArg (_ ≫ ·) p).trans (u v X t f)

end Collar
end Winch
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
