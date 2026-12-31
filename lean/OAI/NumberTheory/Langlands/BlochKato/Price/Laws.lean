module

public import OAI.NumberTheory.Langlands.BlochKato.Price.VenueBasic
import OAI.NumberTheory.Langlands.AcBasic

/-! # Rank basics -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac NNReal
variable {O P : Type} [CommRing O] [CommRing P]

namespace Venue

variable (C : Venue O) {X Y : C}

lemma scale_zero (a : O) : C.scale a (0 : Mor X Y) = 0 := by
  have := C.scale_add a (0 : Mor X Y) 0
  rw [add_zero] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

lemma zero_scale (f : Mor X Y) : C.scale 0 f = 0 := by
  have := C.add_scale 0 0 f
  rw [add_zero] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

abbrev scalar (a : O) : Mor (tUnit C) (tUnit C) := C.scale a (aid _)

end Venue

namespace Rank

section
variable {C D : Ac} [Tensor C] [Tensor D]
variable {X Y Z W : C} (r : Rank C)

lemma le_dim_dom (f : Mor X Y) : r.val f ≤ r.dim X := by
  simpa only [Mor.aid_seq] using r.seq_left (aid X) f

lemma le_dim_cod (f : Mor X Y) : r.val f ≤ r.dim Y := by
  simpa only [Mor.seq_aid] using r.seq_right f (aid Y)

lemma before_iso (e : IsoA X Y) (f : Mor Y Z) : r.val (e.hom ≫ₐ f) = r.val f := by
  refine le_antisymm (r.seq_right _ _) ?_
  simpa only [IsoA.inv_hom_seq] using r.seq_right e.inv (e.hom ≫ₐ f)

lemma after_iso (f : Mor X Y) (e : IsoA Y Z) : r.val (f ≫ₐ e.hom) = r.val f := by
  refine le_antisymm (r.seq_left _ _) ?_
  simpa only [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid] using r.seq_left (f ≫ₐ e.hom) e.inv

lemma same {f : Mor X Y} {g : Mor Z W} (i : IsoA X Z) (j : IsoA Y W)
    (h : f ≫ₐ j.hom = i.hom ≫ₐ g) : r.val f = r.val g := by
  rw [← r.after_iso f j, h, r.before_iso]

lemma dim_iso (i : IsoA X Y) : r.dim X = r.dim Y :=
  r.same i i (by rw [Mor.aid_seq, Mor.seq_aid])

lemma dim_bip (X Y : C) : r.dim (bip X Y) = r.dim X + r.dim Y := by
  rw [dim, ← bip.map_aid, r.block]

lemma dim_mul (X Y : C) : r.dim (X ⊗ₒ Y) = r.dim X * r.dim Y := by
  rw [dim, ← tMap_aid, r.mul]

lemma dim_zero : r.dim 0 = 0 := by rw [dim, Mor.aid_zero, r.zero]

lemma neg (f : Mor X Y) : r.val (-f) = r.val f := by
  have mono (g : Mor X Y) : r.val (-g) ≤ r.val g := by
    simpa only [Mor.neg_seq, Mor.aid_seq] using r.seq_right (-aid X) g
  exact le_antisymm (mono _) (by simpa only [neg_neg] using mono (-f))

lemma lift (f : Mor X Y) (g : Mor X Z) :
    r.val (bip.lift f g) ≤ r.val f + r.val g := by
  have h : bip.lift f g = bip.lift (aid X) (aid X) ≫ₐ bip.map f g := by
    apply bip.ext_in <;> simp
  rw [h, ← r.block]
  exact r.seq_right _ _

lemma desc (f : Mor X Z) (g : Mor Y Z) :
    r.val (bip.desc f g) ≤ r.val f + r.val g := by
  have h : bip.desc f g = bip.map f g ≫ₐ bip.desc (aid Z) (aid Z) := by
    apply bip.ext_out <;> simp
  rw [h, ← r.block]
  exact r.seq_left _ _

lemma add (f g : Mor X Y) : r.val (f + g) ≤ r.val f + r.val g := by
  apply le_trans _ (r.lift f g)
  simpa only [bip.lift_desc, Mor.seq_aid] using
    r.seq_left (bip.lift f g) (bip.desc (aid Y) (aid Y))

/-- Restriction of a rank along a tensor functor. -/
def pull (t : Rank D) (F : TFun C D) : Rank C where
  val f := t.val (F.map f)
  zero X Y := by rw [AF.map_zero, t.zero]
  seq_left f g := by rw [AF.map_seq]; exact t.seq_left _ _
  seq_right f g := by rw [AF.map_seq]; exact t.seq_right _ _
  block {X Y X' Y'} f g := by
    rw [← t.block]
    apply t.same (F.bipIso X X') (F.bipIso Y Y')
    apply bip.ext_in
    · rw [Mor.seq_assoc, AF.bipIso_hom_fst, ← AF.map_seq, bip.map_fst,
        AF.map_seq, Mor.seq_assoc, bip.map_fst, AF.bipIso_hom_fst_seq]
    · rw [Mor.seq_assoc, AF.bipIso_hom_snd, ← AF.map_seq, bip.map_snd,
        AF.map_seq, Mor.seq_assoc, bip.map_snd, AF.bipIso_hom_snd_seq]
  unit := by
    rw [AF.map_aid, ← t.unit]
    exact t.dim_iso F.unit.symm
  mul f g := by
    rw [← t.mul]
    exact (t.same (F.mul _ _) (F.mul _ _) (F.mul_nat _ _)).symm

lemma Keeps.dim {r : Rank C} {t : Rank D} {F : TFun C D} (h : r.Keeps t F) (X : C) :
    t.dim (F X) = r.dim X := by
  simpa only [AF.map_aid] using h (aid X)

end

variable {C : Venue O} {X Y : C}

lemma scale (r : Rank C) (a) (f : Mor X Y) :
    r.val (C.scale a f) = r.val (C.scalar a) * r.val f := by
  rw [← r.mul]
  refine (r.same (tLUnit X) (tLUnit Y) ?_).symm
  rw [Venue.scalar, C.scale_tMap, ← C.tMap_scale, tLUnit_nat]

lemma Keeps.scalar {D : Venue O} {r : Rank C} {t : Rank D} {F : TFun C D}
    (h : r.Keeps t F) (l : VLinear F) (a) :
    t.val (D.scalar a) = r.val (C.scalar a) := by
  rw [← h]
  apply t.same F.unit F.unit
  rw [Venue.scalar, Venue.scalar, l _ _, AF.map_aid, D.scale_seq, D.seq_scale,
    Mor.aid_seq, Mor.seq_aid]

end Rank

/-- The ungrounded convention (with canonical ℤ-linearity). -/
@[instance_reducible]
def Venue.plain (B : Ac) [Tensor B] : Venue ℤ where
  ac := B
  scale a f := a • f
  scale_add := smul_add
  add_scale := add_smul
  mul_scale := mul_smul
  one_scale := one_smul ℤ
  scale_seq a f g := by exact (Mor.postHom g).map_zsmul a f
  seq_scale a f g := by exact (Mor.preHom f).map_zsmul a g
  scale_tMap {X Y X' Y'} a f g := by
    let p : Mor X Y →+ Mor (X ⊗ₒ X') (Y ⊗ₒ Y') :=
      AddMonoidHom.mk' (fun f => f ⊗ₐ g) (fun _ _ => add_tMap _ _ _)
    exact p.map_zsmul a f
  tMap_scale {X Y X' Y'} a f g := by
    let p : Mor X' Y' →+ Mor (X ⊗ₒ X') (Y ⊗ₒ Y') :=
      AddMonoidHom.mk' (fun g => f ⊗ₐ g) (tMap_add _)
    exact p.map_zsmul a g

lemma venue_plain_linear {A B : Ac} [Tensor A] [Tensor B]
    (F : TFun (Venue.plain A) (Venue.plain B)) :
    VLinear F :=
  fun X Y a f => (F.mapHom X Y).map_zsmul a f

end OAI.NumberTheory.Langlands.BlochKato.Price
