module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Defect
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Wire Wire.Register

open scoped Alphabet

class PackKit (M : World) : Prop extends FeeKit M where
  caps {a : ★ Arena} {A : Wire} {B : Wire} {t : Temp} (x : A.Register a) (y : B.Register a) :
    x.Caps t → y.Caps t → (x.pack y).Caps t
  heat {a : ★ Arena} {A : Wire} {B : Wire} (t : Temp) (x : A.Register a) (y : B.Register a) :
    temp t (x.pack y) = temp t x + temp t y
  pos {a : ★ Arena} {A : Wire} {B : Wire} (x : A.Register a) (y : B.Register a) :
    fee (.id _) (x.pack y) (x.pack y) = fee (.id _) x x + fee (.id _) y y
  neg {a : ★ Arena} {A : Wire} {B : Wire} (x : A.Register a) (y : B.Register a) :
    fee (-Hom.id _) (x.pack y) (x.pack y) = fee (-Hom.id _) x x + fee (-Hom.id _) y y
  inl {a : ★ Arena} {A : Wire} {B : Wire} (x : A.Register a) (y : B.Register a) :
    fee (.inl A B) x (x.pack y) ≤ fee (.id A) x x
  fst {a : ★ Arena} {A : Wire} {B : Wire} (x : A.Register a) (y : B.Register a) :
    fee (.fst A B) (x.pack y) x ≤ fee (.id A) x x
  inr {a : ★ Arena} {A : Wire} {B : Wire} (x : A.Register a) (y : B.Register a) :
    fee (.inr A B) y (x.pack y) ≤ fee (.id B) y y
  snd {a : ★ Arena} {A : Wire} {B : Wire} (x : A.Register a) (y : B.Register a) :
    fee (.snd A B) (x.pack y) y ≤ fee (.id B) y y

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

open Arena DigitWindows.PairedData in
theorem PackKit.event : ∀ᵂ M, PackKit M := by
  eventually M =>
  refine' { toFeeKit := ‡FeeKit.event, .. }
  all_goals transfer

  · intros _ _ _ _ _ _ h k
    exact (caps_pack ..).mpr ⟨h,k⟩
  · intro a A B t x y
    rw [length_pack, show width (A.prod B).X = width A.X + width B.X from width_prod ..]
    ring
  · intro a A B x y
    rw [tr_id,tr_id,tr_id]
    exact defect_pack id id x y x y
  · intro a A B x y
    rw [tr_neg,tr_id,tr_neg,tr_id,tr_neg,tr_id]
    exact defect_pack Neg.neg Neg.neg x y x y
  · intro a A B x y
    rw [tr_inl,tr_id]
    exact (defect_pack_src id x y x).le
  · intro a A B x y
    rw [tr_fst,tr_id]
    exact (defect_pack_tgt id x x y).le
  · intro a A B x y
    rw [tr_inr,tr_id]
    simpa only [defect_zero,zero_add] using! defect_row (fun _ => 0) (fun b => b) x y y
  · intro a A B x y
    rw [tr_snd,tr_id]
    simpa only [defect_zero,zero_add] using! defect_col (fun _ => 0) id y x y

variable [M : World] [Arith M] [PackKit M] {ρ : ★ ℝ} {t : Temp}
variable {a : ★ Arena} {A B C : Wire} {x : A.Register a} {y : B.Register a}

lemma Live.pack (h : Live ρ t x) (k : Live ρ t y) : Live ρ t (x.pack y) := by
  refine ⟨PackKit.caps _ _ h.caps k.caps, ?_, ?_⟩
  · rw [Free,PackKit.pos,add_div]; exact Tiny.add h.free k.free
  · rw [Free,PackKit.neg,add_div]; exact Tiny.add h.free_neg k.free_neg

lemma Live.inl (h : Live ρ t x) (y : B.Register a) :
    Free ρ (.inl A B) x (x.pack y) :=
  .of_le (PackKit.inl ..) h.free

lemma Live.inr (h : Live ρ t y) (x : A.Register a) :
    Free ρ (.inr A B) y (x.pack y) :=
  .of_le (PackKit.inr ..) h.free

lemma Live.fst (h : Live ρ t x) (y : B.Register a) :
    Free ρ (.fst A B) (x.pack y) x :=
  .of_le (PackKit.fst ..) h.free

lemma Live.snd (h : Live ρ t y) (x : A.Register a) :
    Free ρ (.snd A B) (x.pack y) y :=
  .of_le (PackKit.snd ..) h.free

open ValuedLattice

lemma RegisterModel.Rep.pack {b : RegisterModel ρ a t} {X : b.Obj A} {Y : b.Obj B} (h : b.Rep x X) (k : b.Rep y Y) :
    b.Rep (x.pack y) (prod X Y) := by
  have m := b.rep_obj (h.live.pack k.live)
  refine ⟨m.live, le_antisymm ?_ ?_⟩
  · rw [le_prod]
    exact ⟨(m.arr h _).mpr (h.live.fst _),(m.arr k _).mpr (k.live.snd _)⟩
  · rw [prod_le]
    exact ⟨(h.arr m _).mpr (h.live.inl _),(k.arr m _).mpr (k.live.inr _)⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid
