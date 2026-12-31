module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Bay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Brine.Loops
public import OAI.NumberTheory.Langlands.LatticeModifications.GalleyGain
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture

/-!
# Aperture tracks

The page, passive tick arrow and strokes at all live levels, relative
to any bay. Includes the actual `Press` print and clock for color users.

Strokes are computed via `Rollout.stroke` on *uncompressed* traces:
move them back into the bay to read the original evaluation. The
payoff is that for snug bays one gets the full staff structure.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S}

namespace Aperture

variable {σ : Type} {d : σ → ℕ}
variable (a : Aperture z F d)

abbrev rawPage {r} (y : z.Lad F r) (t : Line ℚ d) : x.Bundle :=
  z.M.value (a.box y (tUnit _) t)

abbrev Fits {r} (y : z.Lad F r) (t : Line ℚ d) :=
  (a.page y t).1 = a.rawPage y t

theorem fits_live [Fintype σ] {a : Aperture z F d} {b : Dock z F L} (h : a.Opens b)
    {y : z.Y F L} {t} (e : a.Sees y t) :
    a.Fits y t := congrArg Subtype.val (x.wind_pos (h.short _ e))

abbrev row (u : z.Cell F L) (t : Line ℚ d) := u.X ⊗ₒ a.page u.y t

abbrev rawRow (u : z.Cell F L) (t : Line ℚ d) : x.Bundle :=
  fun i => u.X.1 i ⊗ₒ a.rawPage u.y t i

open Bow Brine

variable (m : S.Move) {u v w : z.Cell F L}

/-- The underlying shoot in uncompressed coordinates. -/
def out (f : z.Arrow F L u v) (i) :
    Ent (z.gear i) (x.B i).A (z.atom F L u i) (z.atom F L v i) :=
  Car.mk (free (x.B i).s m (f.atYear i).arr)

abbrev rawStroke (f : z.Arrow F L u v) (t : Line ℚ d) :
    Thick (a.rawRow u t) (a.rawRow v t) :=
  fun i => Rollout.stroke z.M i (a.stamp i) (a.reel.packet t i) (f.atYear i)

abbrev annual (f : z.Arrow F L u v) (t : Line ℚ d) :
    Thick (a.rawRow u t) (a.rawRow v t) :=
  fun i => Rollout.stroke z.M i (a.stamp i) (a.reel.packet t i) (out m f i)

def stroke (f : z.Arrow F L u v) (t : Line ℚ d) :
    x.Ws.arr (a.row u t) (a.row v t) := loop _ _ (a.annual m f t)

variable {t : Line ℚ d}

theorem fits_row (h : a.Fits u.y t) :
    (a.row u t).1 = a.rawRow u t := by unfold rawRow; rw [←h]; rfl

theorem view (f : z.Arrow F L u v) (hu : a.Fits u.y t) (hv : a.Fits v.y t) :
    Shows (a.stroke m f t) (a.annual m f t) :=
  shows_loop (a.fits_row hu) (a.fits_row hv) _

section
variable [S.Pulls] {m} (hm : Bay L m)
include hm

theorem receipt (f : z.Arrow F L u v) (hu : a.Fits u.y t) (hv : a.Fits v.y t) :
    Shows (x.Ws.stored.move (U.std m) (a.stroke m f t)) (a.rawStroke f t) := by
  apply ((a.view m f hu hv).move (fun _ => m)).congr
  filter_upwards [f.legal.supports] with i hi
  exact Rollout.stroke_zone (f := out m f i) (t := f.atYear i)
    z.M i (a.stamp i) (a.reel.packet t i) (Bench.Zone.sent _ m)
    (move_free (x.B i).s m (f.atYear i).arr (hi.mono hm))

theorem restore (f : z.Arrow F L u v) (hu : a.Fits u.y t) (hv : a.Fits v.y t) :
    x.Ws.stored.move (U.std m) (a.stroke m f t) = a.stroke 1 f t := by
  have e := (a.receipt hm f hu hv).eq (a.receipt (bay_one L) f hu hv) (.of_forall (fun _ => rfl))
  exact e.trans (Stored.move_one ..)

variable [Rollout.Tools]

theorem stroke_seq (f : z.Arrow F L u v) (g : z.Arrow F L v w)
    (hu : a.Fits u.y t) (hv : a.Fits v.y t) (hw : a.Fits w.y t) :
    a.stroke m (f.seq g) t = a.stroke m f t ≫ₐ a.stroke m g t := by
  apply x.Ws.stored.move_injective (U.std m)
  dsimp only
  rw [Stored.move_seq]
  exact (a.receipt hm (f.seq g) hu hw).eq ((a.receipt hm f hu hv).seq (a.receipt hm g hv hw))
    (.of_forall fun i => Rollout.stroke_seq
      z.M i (a.stamp i) (a.reel.packet t i) (f.atYear i) (g.atYear i))

theorem stroke_lay (f : z.Arrow F L u v) (V : x.Spool)
    (hu : a.Fits u.y t) (hv : a.Fits v.y t) :
    a.stroke m (f.lay V) t ≫ₐ x.Ws.F.map (tAssoc ..).hom =
    x.Ws.F.map (tAssoc ..).hom ≫ₐ x.Ws.A.wl V (a.stroke m f t) := by
  apply x.Ws.stored.move_injective (U.std m)
  dsimp only
  rw [Stored.move_seq, Stored.move_seq, Stored.move_passive, Stored.move_passive, Stored.move_wl]
  refine ((a.receipt hm (f.lay V) hu hv).seq (shows_assoc rfl rfl hv)).eq
    ((shows_assoc rfl rfl hu).seq ((a.receipt hm f hu hv).wl rfl)) ?_
  exact .of_forall fun i => Rollout.stroke_lay
    z.M i (a.stamp i) (a.reel.packet t i) (f.atYear i) (V.1 i)

theorem stroke_parcel (y : z.Y F L) {V W : x.Spool} (f : Parcel L V W)
    (hy : a.Fits y t) :
    x.Ws.stored.move (U.std m) (a.stroke m (f.arrow y) t) =
      x.Ws.A.wr f.arr (a.page y t) := by
  have k : Shows f.arr f.val := (shows_iff ..).mpr rfl
  exact (a.receipt hm (f.arrow y) hy hy).eq (k.wr hy) (.of_forall fun i =>
    Rollout.stroke_plus z.M i (a.stamp i) (a.reel.packet t i) (deg (y.w i)) (f.val i))

end

theorem stroke_steer {m} (hm : Snug L m) (n : (store S U).Move)
    (f : z.Arrow F L u v) (hu : a.Fits u.y t) (hv : a.Fits v.y t) :
    a.stroke m (Bow.steer hm n f) t = x.Ws.stored.move n (a.stroke m f t) := by
  let r := UFrame.Germ.rep n
  have e : U.cls r = n := UFrame.Germ.cls_rep _
  have k := (a.view m f hu hv).move r
  rw [e] at k
  refine (a.view m (Bow.steer hm n f) hu hv).eq k (.of_forall fun i => Eq.symm ?_)
  apply Rollout.stroke_zone (f := out m f i) (t := out m (Bow.steer hm n f) i)
    z.M i (a.stamp i) (a.reel.packet t i) (Bench.Zone.sent _ (r i))
  exact (free_move _ m _).symm

section tick

variable {r : Set ℕ} (y : z.Lad F r) {t t' : Line ℚ d}

abbrev rawTick (f : t ⟶ t') : Thick (a.rawPage y t) (a.rawPage y t') :=
  fun i => Rollout.ray z.M i (a.stamp i) ⟨deg (y.w i), tUnit _⟩ ((a.reel.map f).val i ())

open Classical in
def tick (f : t ⟶ t') : Mor (a.page y t) (a.page y t') :=
  coil _ _ (a := a.rawPage y t) (b := a.rawPage y t')
    (fun i => Function.invFun ((x.B i).F.map) (a.rawTick y f i))

theorem shows_tick (p : a.Passive) (f : t ⟶ t') (h : a.Fits y t) (h' : a.Fits y t') :
    Shows (x.Ws.F.map (a.tick y f)) (a.rawTick y f) := by
  unfold tick
  apply (shows_coil h h' _).congr
  filter_upwards [p f] with i hi
  refine Function.invFun_eq ?_
  exact Rollout.passive_ray z.M i (a.stamp i) (a.reel.packet t i)
    (f := (a.reel.map f).val i ()) hi _

end tick

/-- The aperture photograph on `plate` at this compression. -/
@[instance_reducible] def photo (L : Layout S) : Press.Print x.Ws (z.plate F L) (σ → ℚ) where
  page y i := a.page y (bundle d i)
  stroke e i := a.stroke m (read e) (bundle d i)

def clock (L : Layout S) : (a.photo m L).Clock (fun i j => bundle d i ⟶ bundle d j) where
  line y _ _ := a.tick y

def High (L : Layout S) : Prop :=
  ∀ y : z.Y F L, ∀ᶠ i in atTop, a.Fits y (bundle d i)

variable {a m}

theorem Opens.photo_high [Fintype σ] {b : Dock z F L} (h : a.Opens b) : a.High L :=
  fun y => (h.high y).mono fun _ => fits_live h

variable [S.Pulls] [Rollout.Tools]

theorem High.chain (h : a.High L) (hm : Bay L m) :
    (z.chain F L).Clear (a.photo m L) := by
  intro u v w e f
  filter_upwards [h u.y, h v.y, h w.y] with i hu hv hw
  exact a.stroke_seq hm (read e) (read f) hu hv hw

theorem High.staff (h : a.High L) (hm : Snug L m) :
    (z.staff F L hm).Clear (a.photo m L) where
  emit y _ _ f := by
    filter_upwards [h y] with i hy
    change a.stroke m ((Parcel.pack _ f).arrow y) _ = x.Ws.A.wr f (a.page y _)
    apply x.Ws.stored.move_injective (U.std m)
    dsimp only
    rw [stroke_parcel a hm.le _ _ hy, Parcel.arr_pack, Stored.move_wr]
  move n u v e := by
    filter_upwards [h u.y, h v.y] with i hu hv
    exact a.stroke_steer hm n (read e) hu hv
  lay V u v e := by
    filter_upwards [h u.y, h v.y] with i hu hv
    exact a.stroke_lay hm.le (read e) V hu hv

end Aperture
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
