module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot.Exposure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers.Photogram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Roll
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Exposure on a star
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject

namespace BSD.P4.Splice
open Local Gel SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable {p : Nat.Primes} {X : ℕᵒᵖ ⥤ C} {U : ℝ → ℝ → Levels X} (z : Roll p U)

structure Lit extends Dye p X where
  commute (i k) : z.x k ≫ e i = e i ≫ z.x k
  gain (i k r t n) : MapsTo ((z.x k ≫ e i).app n)
    (U r t n) (U r (t + 0.99*i.η*k * Real.log (p : ℕ)) n)
  loss (i k r t n) : MapsTo ((e i ≫ inv (z.x k)).app n)
    (U r (t + 1.01*i.η*k * Real.log (p : ℕ)) n) (U r t n)

variable {z}
variable [HasLimitsOfShape ℕᵒᵖ C] [SubobjectComplete C]

local instance : (lim (J := ℕᵒᵖ) (C := C)).Additive :=
  Functor.additive_of_preserves_binary_products _

variable [Replete C] [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]

def Lit.exposure (l : Lit z) (s : Shoal p U) (β : ℝ) : (s.slot z β).Exposure where
  toDye := l.toDye.image lim
  commute i k := by
    change lim.map _ ≫ lim.map _ = lim.map _ ≫ lim.map _
    rw [← lim.map_comp, ← lim.map_comp,l.commute]
  gain i k r t := by
    rw [Shoal.slot_U,Shoal.slot_U,depth_add]
    change MapsTo (lim.map _ ≫ lim.map _) _ _
    rw [← lim.map_comp]
    exact bed.map_lim _ (l.gain i k r _)
  loss i k r t := by
    rw [Shoal.slot_U,Shoal.slot_U,depth_add]
    change MapsTo (lim.map _ ≫ inv (lim.map (z.x k))) _ _
    rw [← lim.map_inv, ← lim.map_comp]
    exact bed.map_lim _ (l.loss i k r _)

end BSD.P4.Splice

namespace BSD.P3.Raw.Cabin.Seats
open P4 Local Gel Wide Sound

variable {C : Context} {a b : C.Coast} {r : Cabin C}
variable (e : r.Seats a) (Y : Primary) (p : Nat.Primes)

def sheets (c) : Dye p (((C.buoy Y a).toShore.waveNet p (.finite p)).obj c) :=
  .bundle (fun n => (e.covers.photo Y c p n.unop).image (Band.laurent _))
    (fun i _ _ u => by
      have t := congrArg (Band.laurent _).map (e.covers.photo_melt Y c p i u)
      rw [Functor.map_comp,Functor.map_comp] at t
      exact t)

def negative (i : Gel p) :
    (C.buoy Y a).toShore.waveNet p (.finite p) ⟶ (C.buoy Y a).toShore.waveNet p (.finite p) where
  app c := (e.sheets Y p c).e i
  naturality c _ f := NatTrans.ext <| funext fun n => by
    have t := congrArg (Band.laurent _).map
      (e.covers.photo_res Y c p n.unop i e.covers le_rfl le_rfl rfl (leOfHom f))
    rw [Functor.map_comp,Functor.map_comp] at t
    exact t.symm

def shade : Dye p ((C.buoy Y a).toShore.wave p (.finite p)) :=
  .joint ((C.buoy Y a).toShore.waveι p (.finite p)) (e.sheets Y p)
    (fun _ _ h => NatTrans.ext <| funext fun n => Shore.wave_ext _ _ fun c => NatTrans.congr_app (h c) n)
    (fun i => poolMap (e.negative Y p i))
    (fun c i => NatTrans.ext <| funext (pool_map (e.negative Y p i) c))

@[reassoc] lemma waveι_shade (i c n) :
    waveHull a Y p c n ≫ ((e.shade Y p).e i).app n =
      ((e.covers.photo Y c p n.unop).e i).mapL ≫ waveHull a Y p c n :=
  pool_map (e.negative Y p i) c n

@[reassoc] lemma waveι_reverse (k c n) :
    waveHull a Y p c n ≫ (inv ((e.roll Y p).x k)).app n =
      (inv (e.covers.turn Y c p n.unop k)).mapL ≫ waveHull a Y p c n := by
  rw [← cancel_mono (((e.roll Y p).x k).app n), assoc, ← NatTrans.comp_app,
    IsIso.inv_hom_id, NatTrans.id_app, comp_id,assoc,waveι_roll,
    ← Band.Hom.mapL_comp_assoc, IsIso.inv_hom_id,Band.Hom.mapL_id,id_comp]

lemma grain (c n) {f : ((C.buoy Y a).toShore.wave p (.finite p)).obj n ⟶
    ((C.buoy Y a).toShore.wave p (.finite p)).obj n}
    {g : (Sheet.base C).hull a.val.uniform Y c p n.unop ⟶
      (Sheet.base C).hull a.val.uniform Y c p n.unop}
    {s t} (h : g.Allows s t)
    (sq : waveHull a Y p c n ≫ f = g.mapL ≫ waveHull a Y p c n) :
    MapsTo f ((C.buoy Y a).toShore.shingle p (.finite p) c s n)
      ((C.buoy Y a).toShore.shingle p (.finite p) c t n) := by
  erw [MapsTo,Shore.shingle,Shore.shingle, ← push_comp,sq,push_comp]
  exact push_mono _ (push_le_iff_le_pull.mpr (g.mapL_depth h))

def lit : Splice.Lit (e.roll Y p) where
  toDye := e.shade Y p
  commute i k := NatTrans.ext <| funext fun n => Shore.wave_ext _ _ fun c => by
    change waveHull a Y p c n ≫ _ = waveHull a Y p c n ≫ _
    rw [NatTrans.comp_app,NatTrans.comp_app,waveι_roll_assoc,waveι_shade,waveι_shade_assoc,
      waveι_roll, ← Band.Hom.mapL_comp_assoc,Covers.photo_comm,Band.Hom.mapL_comp_assoc]
  gain i k c s n := grain Y p c n (e.covers.photo_gain Y c p n.unop i k s) (by
    rw [NatTrans.comp_app,waveι_roll_assoc,waveι_shade,Band.Hom.mapL_comp_assoc])
  loss i k c s n := grain Y p c n (e.covers.photo_loss Y c p n.unop i k s) (by
    rw [NatTrans.comp_app,waveι_shade_assoc,waveι_reverse,Band.Hom.mapL_comp_assoc])

lemma lit_cArr (j : r.Seats b) (d : a ≤ b) (w : a.center = b.center) (i) :
    (e.lit Y p).e i ≫ (C.cArr Y d w).carry.mapWave p (.finite p) =
      (C.cArr Y d w).carry.mapWave p (.finite p) ≫ (j.lit Y p).e i := by
  refine NatTrans.ext <| funext fun n => Shore.wave_ext _ _ fun c => ?_
  have sq : waveHull a Y p c n ≫ ((C.cArr Y d w).carry.mapWave p (.finite p)).app n =
      (((Sheet.base C).deckRes (.base C) a.val.uniform b.val.uniform
        Y c c p n.unop).localMap (.finite p)).mapL ≫ waveHull b Y p c n :=
    ((C.cArr Y d w).rep c).waveι_smooth p (.finite p) n
  change waveHull a Y p c n ≫ ((e.shade Y p).e i).app n ≫ _ =
    waveHull a Y p c n ≫ ((C.cArr Y d w).carry.mapWave p (.finite p)).app n ≫ ((j.shade Y p).e i).app n
  rw [waveι_shade_assoc,sq,reassoc_of% sq,waveι_shade,
    ← Band.Hom.mapL_comp_assoc,e.covers.photo_res Y c p n.unop i j.covers
      le_rfl (C.rock_star d) w le_rfl,Band.Hom.mapL_comp_assoc]

end BSD.P3.Raw.Cabin.Seats

end OAI.NumberTheory.BirchSwinnertonDyer
