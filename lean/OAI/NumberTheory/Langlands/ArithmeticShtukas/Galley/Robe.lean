module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Swab
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Collar
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.DG.PostH
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Swabbing a row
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

namespace Brine

@[instance_reducible] def hoist (P : x.Spool) : Press.Recipe x.Ws x.Ws where
  obj X := P ⊗ₒ X
  map := x.Ws.A.wl P

theorem lawful_hoist (P : x.Spool) : (hoist P).Lawful :=
  ⟨fun _ => x.Ws.A.wl_aid .., fun _ _ => x.Ws.A.wl_seq .., fun _ _ => x.Ws.A.wl_add ..⟩

theorem measures_hoist (P : x.Spool) : (hoist P).Measures (x.Ws.rank P) :=
  fun X => x.Ws.port.rank_tensor P X

theorem shows_swab (X P Y : x.Spool) {c : x.Bundle} (e : Y.1 = c) :
    Shows (x.Ws.F.map (swab X P Y).hom)
      (fun i => (x.B i).F.map (swab (X.1 i) (P.1 i) (c i)).hom) := by
  subst c
  exact shows_wire (swab ..).hom

end Brine

namespace Aperture
omit [Fintype σ]

variable [S.Pulls] (a : Aperture z F d) {u v : z.Y F L} {X Y : x.Spool}
    {t : Line ℚ d}

theorem stroke_swab [Rollout.Tools] (hm : Bay L m)
    (f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩) (P : x.Spool)
    (hu : a.Fits u t) (hv : a.Fits v t) :
    a.stroke m (Wind.lay P f) t ≫ₐ x.Ws.F.map (swab ..).hom =
      x.Ws.F.map (swab ..).hom ≫ₐ x.Ws.A.wl P (a.stroke m f t) := by
  apply x.Ws.stored.move_injective (U.std m)
  dsimp only
  rw [Stored.move_seq, Stored.move_seq, Stored.move_passive, Stored.move_passive, Stored.move_wl]
  exact ((a.receipt hm (Wind.lay P f) hu hv).seq (shows_swab _ _ _ hv)).eq
    ((shows_swab _ _ _ hu).seq ((a.receipt hm f hu hv).wl rfl))
    (.of_forall fun i => swab_turn z.M i (a.stamp i) (a.reel.packet t i)
      (f.atYear i) (P.1 i))

theorem full (f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩) (hu : a.Fits u t) (hv : a.Fits v t) :
    Shows (a.stroke 1 f t) (a.rawStroke f t) :=
  have h := a.receipt (bay_one L) f hu hv
  have e : x.Ws.stored.move (U.std 1) (a.stroke 1 f t) = _ := x.Ws.stored.move_one _
  (e ▸ h : Shows (a.stroke 1 f t) _)

theorem stroke_drift (k : Wind L N) (f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩)
    (hu : a.Fits u t) (hv : a.Fits v t) :
    x.Ws.stored.move (U.std k.ν) (a.stroke 1 f t) = a.stroke 1 (k.drift f) t :=
  ((a.full f hu hv).move (fun _ => k.ν)).eq
    (a.full (k.drift f) hu hv) (.of_forall fun i =>
      Rollout.stroke_zone z.M i (a.stamp i) (a.reel.packet t i)
        (Bench.Zone.sent _ k.ν) (Wind.blow_arr _ f.shoot i).symm)

omit [S.Pulls] in
theorem beat_swab (u : z.Y F L) (X P : x.Spool) {t t'} (f : t ⟶ t') :
    a.beat u (X ⊗ₒ P) f ≫ₐ x.Ws.F.map (swab ..).hom =
      x.Ws.F.map (swab ..).hom ≫ₐ x.Ws.A.wl P (a.beat u X f) := by
  unfold beat
  rw [← x.Ws.A.wl_passive, ← x.Ws.A.wl_passive]
  exact swab_page ..

end Aperture

namespace Winch

variable [S.Pulls] [Rollout.Tools]

@[instance_reducible] def layStill (o : a.Opens A) (hm : Bay L m) (P : x.Spool) :
    (lay (Wind.id L) P).Collar a m m (hoist P) where
  zip _ _ _ := x.Ws.F.map (swab ..).hom
  iso _ _ _ _ := x.Ws.F.map_isIso (swab ..).hom_isIso
  tick v X _ _ f _ _ := a.beat_swab v X P f
  turn f _ l r := a.stroke_swab hm f P (Aperture.fits_live o l) (Aperture.fits_live o r)

end Winch

namespace Brine

abbrev harness [Db.Law] (P : x.Spool) : (hoist P).Fit (hoist P).stir :=
  (hoist P).dye (lawful_hoist P)

end Brine

namespace Aperture

open Winch

variable [Db.Law]

/-- A robe transports hoist action (adding P on left) past the
lamp, as a stationary lay on the right. Use with `i := Brine.harness P`
or with any other enhancement with footprint. -/
structure Robe (a : Aperture z F d) (A : Dock z F L) (m : S.Move)
    (P : x.Spool) {s : Enh x.C x.C} (i : (hoist P).Fit s) where
  iso : (s.post (shape ℚ d)).comp (a.lamp A m) ≅
    (a.lamp A m).comp ((lay (Wind.id L) P).send A A)
  ink (v X t) : a.Sees v t →
    dye (x.Ws.F.map (swab X P _).hom) ≫
      (i.cmp _).hom ≫ s.h.map (a.ink A m v X t) ≫
      atV (atV iso.hom (A.cell v X)) (corner d t.level) ≫
      (a.snapshot A m t).map ((lay (Wind.id L) P).line A A v X) =
      a.ink A m v (X ⊗ₒ P) t

variable {s : Enh x.C x.C} {P : x.Spool} {i : (hoist P).Fit s}

@[instance_reducible] def Zoom.snap {k} (r : a.Zoom A D k m) (t) :
    a.snapshot A m t ≅ ((boost k).send A D).h ⋙ a.snapshot D m t :=
  NatIso.ofComponents
    (fun X => isoV (isoV r.iso X) (corner d t.level))
    (by
      intro X Y f
      have e := congrArg (atV · (corner d t.level)) (atV_nat r.iso.hom f)
      rw [atV_comp, atV_comp, DGCat.Obj.comp_h_map] at e
      exact e)

@[instance_reducible] def Robe.snap (r : a.Robe A m P i) (t) :
    a.snapshot A m t ⋙ s.h ≅
      ((lay (Wind.id L) P).send A A).h ⋙ a.snapshot A m t :=
  NatIso.ofComponents
    (fun X => isoV (isoV r.iso X) (corner d t.level))
    (by
      intro X Y f
      have e := congrArg (atV · (corner d t.level)) (atV_nat r.iso.hom f)
      rw [atV_comp, atV_comp, DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map,
        atV_post_enh] at e
      exact e)

theorem Inked.robe [S.Pulls] [U.CI] [SealLaw] [InkLaw]
    [PricingAPI] [PrismLaw] [ComparisonAPI] [Rollout.Tools]
    (h : a.Inked A m) (hm : Bay L m) (i : (hoist P).Fit s)
    (pos : 0 < x.Ws.rank P) (tight : (lay (Wind.id L) P).Tight A A) :
    Nonempty (a.Robe A m P i) := by
  obtain ⟨j, q⟩ := (layStill h.opens hm P).snaps i tight pos (measures_hoist P) h h
  exact ⟨⟨j, q⟩⟩

end Aperture
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
