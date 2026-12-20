module
public import OAI.NumberTheory.EllipticRank.Arrow.AtHome
public import OAI.NumberTheory.EllipticRank.Ambient.Souvenirs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Playhouse
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod Knobs.pi

variable (z : Playhouse) (v : View) (r : Rack)

private theorem forward {G : Scale} {kx : HX.Sig G} {C : HX G kx}
    {X Y : C.Obj} [X.Whole] [Y.Whole] {a : X ⟶ₕ X} {b : Y ⟶ₕ Y}
    {r} (h : (X.byMap Y r).Links a b) (U : X.Sub) (ha : a.image U ≤ U)
    (V : Y.Sub) (hv : V.zone = U.zone.image r) :
    b.image V ≤ V := by
  have : V = (X.byMap Y r).image U := by
    apply Sub.zone_inj.mp
    rw [hv,zone_byMap_image]
  rw [this]
  exact h.image ha

/-- Solo projection of sharp-mask inscription is still invariant,
since the pad projection intertwines. -/
theorem keeps_pins {u} (hu : (z.showing v).Sharp u) (k)
    (U : (z.box v ×ₕ z.box v).Sub) (h : U.zone = z.pins v u) :
    ((z.boxBeat v k).prod (z.boxBeat v k)).image U ≤ U := by
  have q := (z.showing v).link_pick (z.fuel v).toMill 0 k
  have e := q.prod q
  unfold solo at e
  rw [← Hom.byMap_prod] at e
  exact forward e _ ((z.showing v).strike_keeps _ k hu) U h

private theorem fst_link {G : Scale} {kx : HX.Sig G} {C : HX G kx}
    {X Y : C.Obj} [X.Whole] [Y.Whole] (a : X ⟶ₕ X) (b : Y ⟶ₕ Y) :
    ((X ×ₕ Y).byMap X (Knobs.fst ..)).Links (a.prod b) a := by
  have : (X ×ₕ Y).byMap X (Knobs.fst ..) = Hom.fst X Y := by
    ext; apply El.raw_inj.mp; simp
  rw [this]; unfold Hom.Links; ext; simp

theorem keeps_pin {u} (hu : (z.showing v).Sharp u) (k)
    (V : (z.box v).Sub) (h : V.zone = z.pin v u) :
    (z.boxBeat v k).image V ≤ V :=
  forward (fst_link (z.boxBeat v k) (z.boxBeat v k))
    ((z.box v ×ₕ z.box v).subzone (z.pins v u))
    (z.keeps_pins v hu k _ rfl) V h

end OAI.NumberTheory.EllipticRank.Casting.Playhouse
