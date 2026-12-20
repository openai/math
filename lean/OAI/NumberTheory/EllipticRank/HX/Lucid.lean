module
public import OAI.NumberTheory.RankCircuits.HX.Image

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

namespace Obj

/-- Bottom denominator. -/
class Lucid (X : C.Obj) : Prop where den (X) : X.den = ⊥
/-- Greatest numerator, bottom denominator (we don't globally assume a greatest zone). -/
class Whole (X : C.Obj) : Prop extends Lucid X where le (X) (U : C.Zone X.wire) : U ≤ X.num

instance [X.Lucid] [Y.Lucid] : Lucid (no_index (X ×ₕ Y)) := ⟨by
  change X.den.prod Y.den = ⊥
  ext; simp [Lucid.den X,Lucid.den Y,Pin.ext_iff]⟩

instance [X.Whole] [Y.Whole] : Whole (no_index (X ×ₕ Y)) where
  le U := by
    change U ≤ X.num.prod Y.num
    intro t z hz
    exact Zone.mem_prod.mpr ⟨Whole.le X _ (Zone.act_mem_image (Knobs.fst ..) hz),
      Whole.le Y _ (Zone.act_mem_image (Knobs.snd ..) hz)⟩

section
variable [X.Lucid] [Y.Lucid] [Z.Lucid]

theorem Lucid.dim (X : C.Obj) [X.Lucid] : X.dim = X.num.dim := by
  simp [Obj.dim,Sub.dim,Lucid.den]

theorem Sub.dim_zone (U : X.Sub) : U.dim = U.zone.dim := by
  simp [Sub.dim,Lucid.den]

namespace El

/-- Underlying pin. -/
def raw (x : X.El s) : C.Pin s X.wire :=
  Obj.lift (fun p _ => p) (by simp [Lucid.den,sub_eq_zero]) x

@[simp] theorem raw_view (p : C.Pin s X.wire) (h) : (X.view p h).raw = p := rfl

@[simp] theorem raw_num (x : X.El s) : x.raw ∈ₕ X.num := by
  induction x using El.ind; assumption

@[simp] theorem view_raw (x : X.El s) : X.view _ x.raw_num = x := by
  induction x using El.ind; rfl

@[legal] theorem legal_raw : Legal (@raw G kx C s) := by
  legal_intro I X hX l hl x hx
  obtain ⟨p,hp,h,rfl⟩ := plot_el hx
  exact hp

@[simp] theorem raw_inj {x y : X.El s} : x.raw = y.raw ↔ x = y := by
  induction x using El.ind; induction y using El.ind; simp [Lucid.den,sub_eq_zero]

@[simp] theorem raw_zero : (0 : X.El s).raw = 0 := rfl

@[simp] theorem raw_add (x y : X.El s) : (x+y).raw = x.raw + y.raw := by
  induction x using El.ind; induction y using El.ind; rfl

@[simp] theorem raw_neg (x : X.El s) : (-x).raw = -x.raw := by
  induction x using El.ind; rfl

@[simp] theorem raw_sub (x y : X.El s) : (x-y).raw = x.raw - y.raw := by
  induction x using El.ind; induction y using El.ind; rfl

@[simp] theorem raw_fst (z : (X ×ₕ Y).El s) : z.fst.raw = z.raw.fst := by
  induction z using El.ind; rfl
@[simp] theorem raw_snd (z : (X ×ₕ Y).El s) : z.snd.raw = z.raw.snd := by
  induction z using El.ind; rfl
@[simp] theorem raw_pair (x : X.El s) (y : Y.El s) : (x.pair y).raw = x.raw.pair y.raw := by
  induction x using El.ind; induction y using El.ind; rfl

@[simp] theorem raw_hom {f} (h : Descends X Y f) (x : X.El s) :
    (h.hom x).raw = C.act f x.raw := by
  induction x using El.ind; simp

@[simp] theorem raw_sub_mem (x : X.El s) (U : X.Sub) : x.raw ∈ₕ U.zone ↔ x ∈ₕ U := by
  induction x using El.ind; simp

end El

end

variable (X Y) [X.Whole] [Y.Whole]

/-- Any zone gives a subobject. -/
def subzone (U : C.Zone X.wire) : X.Sub :=
  ⟨U,by rw [Lucid.den]; exact bot_le,Whole.le X U⟩

@[legal] theorem legal_subzone : Legal (@subzone G kx C) := by unfold subzone; legal

@[simp] theorem zone_subzone (U) : (X.subzone U).zone = U := rfl

@[simp] theorem dim_subzone (U) : (X.subzone U).dim = U.dim := Sub.dim_zone _

@[simp] theorem mem_subzone (U) (x : X.El s) : x ∈ₕ X.subzone U ↔ x.raw ∈ₕ U :=
  (El.raw_sub_mem x _).symm

theorem descends (f) : Descends X Y f :=
  ⟨Whole.le Y _, by rw [Lucid.den X,Zone.image_bot]; exact bot_le⟩

/-- Any wire map descends. -/
def byMap (f : kx.Arr X.wire Y.wire) : X ⟶ₕ Y := (X.descends Y f).hom

@[legal] theorem legal_byMap : Legal (@byMap G kx C) := by unfold byMap; legal

@[simp] theorem raw_byMap (f) (x : X.El s) :
    (X.byMap Y f x).raw = C.act f x.raw := El.raw_hom _ _

@[simp] theorem zone_byMap_image (f) (U : X.Sub) :
    ((X.byMap Y f).image U).zone = U.zone.image f := by
  simp [byMap,Descends.zone_image,Lucid.den]

theorem byMap_comp (Z : C.Obj) [Z.Whole] (f) (g) :
    X.byMap Z (Knobs.Arr.comp g f) = (Y.byMap Z g).comp (X.byMap Y f) := by
  apply Hom.ext; intro; rw [← El.raw_inj]; simp

@[simp] theorem byMap_id : X.byMap X (Knobs.id _) = Hom.id X := rfl

@[simp] theorem byMap_zero : X.byMap Y 0 = 0 := rfl

@[simp] theorem byMap_add (f g) :
    X.byMap Y (f+g) = X.byMap Y f + X.byMap Y g := by
  apply Hom.ext; intro
  apply El.raw_inj.mp; rw [Hom.add_apply]; simp

end Obj
end OAI.NumberTheory.RankCircuits.HX
