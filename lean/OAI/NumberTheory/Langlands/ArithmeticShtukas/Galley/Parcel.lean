module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Ink
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Sending parcels

Arrows supported in the seed region induce maps between cells,
translated by any lamp at its own compression. The map is independent
of how the arrow is presented, by detection.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S}
open Brine
variable {V W : x.Spool}

abbrev StoredHere (L : Layout S) (f : x.Ws.arr V W) :=
  x.Ws.stored.Supports (U.std L.regionSeed) f

theorem represented (h : L.Valid) {f : x.Ws.arr V W} (hf : StoredHere L f) :
    ∃ p : Parcel L V W, p.arr = f := by
  have bank : (store S U).Bank (U.std L.regionSeed) :=
    (U.store_bank _ _).mpr (.of_forall fun _ => h.regionSeed)
  obtain ⟨g, k, e⟩ := x.lift_supports V W (fun _ => L.regionSeed) bank f hf
  exact ⟨⟨g, .of_forall k⟩, e⟩

def Dock.parcel (b : Dock z F L) (y : z.Y F L) (f : x.Ws.arr V W) :
    b.cell y V ⟶ b.cell y W :=
  Classical.epsilon fun g => ∃ p : Parcel L V W, p.arr = f ∧ b.send (p.arrow y) = g

theorem Dock.ship (b : Dock z F L) (h : L.Valid) (y : z.Y F L)
    {f : x.Ws.arr V W} (hf : StoredHere L f) :
    ∃ p : Parcel L V W, p.arr = f ∧ b.send (p.arrow y) = b.parcel y f := by
  obtain ⟨p, e⟩ := represented h hf
  exact Classical.epsilon_spec (p := fun g => ∃ p : Parcel L V W,
    p.arr = f ∧ b.send (p.arrow y) = g) ⟨_, p, e, rfl⟩

variable [Db.Law]

namespace Aperture

variable {σ : Type} [Fintype σ] {d : σ → ℕ}
    (a : Aperture z F d) (b : Dock z F L) (m : S.Move)

variable (y : z.Y F L)

/-- Readout as spectator transport. -/
def Sticker (g : b.cell y V ⟶ b.cell y W) (f : x.Ws.arr V W) : Prop :=
  ∀ t, a.Sees y t →
    dye (x.Ws.A.wr f (a.page y t)) ≫ a.ink b m y W t =
      a.ink b m y V t ≫ (a.snapshot b m t).map g

theorem sticker_id (V : x.Spool) : a.Sticker b m y (𝟙 _) (aid (x.Ws.F V)) := by
  intro t _
  rw [CategoryTheory.Functor.map_id, Active.wr_aid, dye_aid, Category.id_comp, Category.comp_id]

variable {a b m y} {g : b.cell y V ⟶ b.cell y W} {f : x.Ws.arr V W}

theorem Sticker.seq (h : a.Sticker b m y g f) {Y : x.Spool} {g' : _ ⟶ b.cell y Y} {f'}
    (h' : a.Sticker b m y g' f') :
    a.Sticker b m y (g ≫ g') (f ≫ₐ f') := by
  intro t e
  rw [Functor.map_comp, Active.wr_seq, dye_seq, Category.assoc, h' t e,
    ← Category.assoc, h t e, Category.assoc]

theorem Sticker.add (h : a.Sticker b m y g f) {g' f'} (h' : a.Sticker b m y g' f') :
    a.Sticker b m y (g + g') (f + f') := by
  intro t e
  rw [Functor.map_add, Active.wr_add, dye_add, Preadditive.add_comp, Preadditive.comp_add,
    h t e, h' t e]

theorem Sticker.eq [PrismLaw] [PricingAPI] [InkLaw] [U.CI]
    (h : a.Sticker b m y g f) {g'} (h' : a.Sticker b m y g' f) (w : a.Inked b m) :
    g = g' := by
  apply w.shines.detect x.good w.opens.cover (w.lit y V) (w.lit y W)
  have k : ∀ᶠ i in atTop, a.Sees y (bundle d i) := w.opens.high y
  refine k.mono fun i e => ?_
  have := w.iso y V _ e
  exact (cancel_epi (a.ink b m y V _)).mp ((h _ e).symm.trans (h' _ e))

variable [S.Pulls] [Rollout.Tools]

namespace Inked

theorem arrow (w : a.Inked b m) (hm : Bay L m) (y : z.Y F L)
    (p : Parcel L V W) (e : x.Ws.stored.move (U.std m) f = p.arr) :
    a.Sticker b m y (b.send (p.arrow y)) f := by
  intro t u
  have l : x.Ws.A.wr f (a.page y t) = a.stroke m (p.arrow y) t :=
    x.Ws.stored.move_injective (U.std m) (by
      dsimp only
      rw [Stored.move_wr, e, a.stroke_parcel hm _ _ (fits_live w.opens u)])
  rw [l]
  exact w.send (p.arrow y) t u u

theorem parcel (w : a.Inked b m) (hm : Bay L m) (h : L.Valid) (y : z.Y F L)
    {f f' : x.Ws.arr V W} (hf : StoredHere L f) (e : x.Ws.stored.move (U.std m) f' = f) :
    a.Sticker b m y (b.parcel y f) f' := by
  obtain ⟨p, i, j⟩ := b.ship h y hf
  rw [←j]
  exact w.arrow hm y p (e.trans i.symm)

theorem parcel_one (w : a.Inked b 1) (h : L.Valid) (y : z.Y F L)
    {f : x.Ws.arr V W} (hf : StoredHere L f) :
    a.Sticker b 1 y (b.parcel y f) f :=
  w.parcel (bay_one L) h y hf (Stored.move_one ..)

end Inked
end Aperture

namespace Dock.Open

variable [PrismLaw] [PricingAPI] [InkLaw] [U.CI] [S.Pulls] [Rollout.Tools]
    {b : Dock z F L} (h : b.Open) (y : z.Y F L)
include h

theorem realized (p : Parcel L V W) :
    b.send (p.arrow y) = b.parcel y p.arr := by
  obtain ⟨_, _, _, _, o⟩ := h.watch
  have w := o.inked h.ready (bay_one L)
  exact (w.arrow (bay_one L) y p (Stored.move_one ..)).eq
    (w.parcel_one h.valid y p.supports_arr) w

theorem parcel_id (V : x.Spool) : b.parcel y (aid (x.Ws.F V)) = 𝟙 _ := by
  obtain ⟨_, _, _, _, o⟩ := h.watch
  have w := o.inked h.ready (bay_one L)
  exact (w.parcel_one h.valid y (Stored.supports_aid ..)).eq (Aperture.sticker_id _ b _ y V) w

theorem parcel_seq {Y : x.Spool} {f : x.Ws.arr V W} {g : x.Ws.arr W Y}
    (hf : StoredHere L f) (hg : StoredHere L g) :
    b.parcel y (f ≫ₐ g) = b.parcel y f ≫ b.parcel y g := by
  obtain ⟨_, _, _, _, o⟩ := h.watch
  have w := o.inked h.ready (bay_one L)
  exact (w.parcel_one h.valid y (hf.seq hg)).eq
    ((w.parcel_one h.valid y hf).seq (w.parcel_one h.valid y hg)) w

theorem parcel_add {f : x.Ws.arr V W} {g : x.Ws.arr V W}
    (hf : StoredHere L f) (hg : StoredHere L g) :
    b.parcel y (f + g) = b.parcel y f + b.parcel y g := by
  obtain ⟨_, _, _, _, o⟩ := h.watch
  have w := o.inked h.ready (bay_one L)
  exact (w.parcel_one h.valid y (hf.add hg)).eq
    ((w.parcel_one h.valid y hf).add (w.parcel_one h.valid y hg)) w

end Dock.Open
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
