module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Term
public import OAI.NumberTheory.Langlands.AF.Amp.Separates
public import OAI.NumberTheory.Langlands.AF.Image
public import OAI.NumberTheory.Langlands.TensorBattery
import OAI.NumberTheory.Langlands.ATBasic
import OAI.CategoryTheory.Langlands.TensorScaling

/-!
Mixed arrow field. Extension from wires by coefficient words.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Arena

open CategoryTheory.Langlands

open scoped Ac

variable {N I L K : Ac.{0}} [Tensor N] [Tensor I] [Tensor L] [Tensor K]
  {i : TFun N I} {l : TFun N L} (R : Arena i l K) {X Y Z : N}

@[expose] def arrows (X Y : N) : AddSubgroup (Mor (R.wire X) (R.wire Y)) where
  carrier := Set.range (R.sub.eval (X := X) (Y := Y))
  zero_mem' := ⟨.wire 0, by rw [R.eval_wire, AF.map_zero]⟩
  add_mem' := by rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨p.add q,rfl⟩
  neg_mem' := by
    rintro _ ⟨p,rfl⟩
    refine ⟨p.seq (.wire (-aid _)),?_⟩
    rw [Subst.eval_seq, R.eval_wire, AF.map_neg, AF.map_aid, Mor.seq_neg, Mor.seq_aid]

@[expose] def ofWire (f : Mor X Y) : R.arrows X Y :=
  ⟨R.wire.map f, .wire f, R.eval_wire f⟩

theorem mem_seq {f g} (hf : f ∈ R.arrows X Y) (hg : g ∈ R.arrows Y Z) :
    (f ≫ₐ g) ∈ R.arrows X Z := by
  obtain ⟨p,rfl⟩ := hf
  obtain ⟨q,rfl⟩ := hg
  exact ⟨p.seq q,rfl⟩

@[expose] def Field : Ac where
  Carrier := N
  Hom X Y := R.arrows X Y
  id X := ⟨aid _, .wire (aid _), by rw [R.eval_wire, AF.map_aid]⟩
  seq f g := ⟨f.val ≫ₐ g.val, R.mem_seq f.property g.property⟩
  id_seq _ := Subtype.ext (Mor.aid_seq _)
  seq_id _ := Subtype.ext (Mor.seq_aid _)
  seq_assoc _ _ _ := Subtype.ext (Mor.seq_assoc _ _ _)
  add_seq _ _ _ := Subtype.ext (Mor.add_seq _ _ _)
  seq_add _ _ _ := Subtype.ext (Mor.seq_add _ _ _)
  zero := 0
  id_zero := Subtype.ext R.wire.toAF.Image.id_zero
  plus := bip
  fst := R.ofWire bip.fst
  snd := R.ofWire bip.snd
  inl := R.ofWire bip.inl
  inr := R.ofWire bip.inr
  inl_fst X Y := Subtype.ext (R.wire.toAF.Image.inl_fst X Y)
  inl_snd X Y := Subtype.ext (R.wire.toAF.Image.inl_snd X Y)
  inr_fst X Y := Subtype.ext (R.wire.toAF.Image.inr_fst X Y)
  inr_snd X Y := Subtype.ext (R.wire.toAF.Image.inr_snd X Y)
  total X Y := Subtype.ext (R.wire.toAF.Image.total X Y)


@[expose] def inside : AF N R.Field where
  obj X := X
  map := R.ofWire
  map_aid X := Subtype.ext (R.wire.map_aid X)
  map_seq f g := Subtype.ext (R.wire.map_seq f g)
  map_add f g := Subtype.ext (R.wire.map_add f g)

@[expose] def field : AF R.Field K where
  obj X := R.wire X
  map f := f.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

theorem field_word (f : Mor (R.inside X) (R.inside Y)) :
    ∃ p : Word i l X Y, R.sub.eval p = R.field.map f := f.2

@[expose] def ofWord (p : Word i l X Y) : Mor (R.inside X) (R.inside Y) :=
  ⟨R.sub.eval p,p,rfl⟩

private theorem mem_whisker {f} (hf : f ∈ R.arrows X Y) (Z : N) :
    armWhisker R.wire f Z ∈ R.arrows (X ⊗ₒ Z) (Y ⊗ₒ Z) := by
  obtain ⟨p,rfl⟩ := hf
  exact ⟨p.whisker Z,by rw [armWhisker, ← R.eval_whisker, IsoA.inv_hom_seq]⟩


def right (Z : N) : AF R.Field R.Field where
  obj X := R.inside ((tRight Z) X)
  map f := ⟨_,R.mem_whisker f.2 Z⟩
  map_aid X := by
    apply Subtype.ext
    change armWhisker R.wire (aid (R.wire X)) Z = aid _
    erw [armWhisker, tMap_aid, Mor.aid_seq, IsoA.inv_hom]
  map_seq {X Y W} f g := by
    apply Subtype.ext
    change armWhisker R.wire (f.1 ≫ₐ g.1) Z =
      armWhisker R.wire _ _ ≫ₐ armWhisker R.wire _ _
    simp [armWhisker,wr_seq]
  map_add f g := by
    apply Subtype.ext
    change armWhisker R.wire (f.1 + g.1) Z =
      armWhisker R.wire _ _ + armWhisker R.wire _ _
    erw [armWhisker, add_tMap,Mor.add_seq,Mor.seq_add]
    rfl


private def whiskerIso {V W : K} (e : IsoA V W) : AI (tRight V) (tRight W) where
  app X := IsoA.tensor (.refl X) e
  natural _ := (wr_seq_wl _ _).trans (wl_seq_wr _ _).symm

private def whiskerAssoc (V W : K) : AI ((tRight V).seq (tRight W)) (tRight (V ⊗ₒ W)) where
  app X := tAssoc X V W
  natural f := by simpa only [tMap_aid] using! tAssoc_nat f (aid V) (aid W)

variable [Abel K] [Measured K]

def amp (v : {V : N // len K (R.wire V) = 1}) : AF.Amp R.wire.toAF R.field where
  b := R.wire v.1
  pos := zero_lt_one.trans_eq v.2.symm
  proxy := (tRight v.1).seq R.inside
  iso := ⟨fun X => R.wire.mul X v.1, fun f => R.wire.mul_nat_right f v.1⟩

variable [TensorMeasured K]

def ampMap (V : N) : CutMap R.field R.field where
  wire := R.right V
  amb := tRight (R.wire V)
  iso := ⟨fun X => R.wire.mul X V, fun f => by
    change _ = _ ≫ₐ armWhisker R.wire f.1 V
    erw [armWhisker, IsoA.hom_inv_seq]
    try rfl⟩
  scales := ⟨_,tRight_scales _⟩


theorem amp_le (u v : {V : N // len K (R.wire V) = 1}) (h : FitsIn u.1 v.1) :
    R.amp u ≤ R.amp v := by
  obtain ⟨Z,⟨e⟩⟩ := h
  let f := R.wire
  apply (R.amp u).le_of_factor (R.amp v) (R.ampMap Z)
    ((whiskerAssoc _ _).trans (whiskerIso ((f.mul u.1 Z).trans (f.iso e))))
    (fun X => R.inside.map ((tAssoc X u.1 Z).hom ≫ₐ X ◁ₐ e.hom))
  intro X
  change ((f.mul X u.1).hom ▷ₐ f Z ≫ₐ (f.mul _ Z).hom) ≫ₐ
      f.map ((tAssoc _ _ _).hom ≫ₐ X ◁ₐ e.hom) =
    ((tAssoc (f X) (f u.1) (f Z)).hom ≫ₐ f X ◁ₐ ((f.mul u.1 Z).hom ≫ₐ f.map e.hom)) ≫ₐ
      (f.mul X v.1).hom
  rw [f.map_seq, ← Mor.seq_assoc, Mor.seq_assoc _ _ (f.map (tAssoc ..).hom),
      f.assoc, wl_seq]
  simp only [Mor.seq_assoc, f.mul_nat_left]


@[expose] def Stable {X} (p : Sb (R.wire X)) :=
  ∃ v : {V : N // len K (R.wire V) = 1},
    R.field.Approximable (X := R.inside (X ⊗ₒ v.1))
      ((R.wire.mul X v.1).hom.push ((tRight (R.wire v.1)).sub p))

omit [TensorMeasured K] in
theorem stable_iff {X} (p : Sb (R.wire X)) :
    R.Stable p ↔ AF.Amp.Stable R.amp p := by rfl

theorem covered
    (obj : ∀ X Y : K, ∃ (a : K) (x y : N), 0 < len K a ∧
      Nonempty (IsoA (X ⊗ₒ a) (R.wire x)) ∧ Nonempty (IsoA (Y ⊗ₒ a) (R.wire y)))
    (hd : AF.Amp.DirectedFamily R.amp)
    (hs : ∀ X (p : Sb (R.wire X)), R.Stable p) :
    R.field.FormatCovered := by
  apply AF.FormatCovered.of_wires (w := R.wire.toAF) obj
  intro n x p
  obtain ⟨v,hv⟩ := hd.separates (p := p) fun _ => (R.stable_iff _).mp (hs _ _)
  exact ⟨_,hv⟩

theorem cyl {X : N} {p : Sb (R.wire X)}
    (hp : R.field.Approximable (X := R.inside X) p) (V : N) :
    R.field.Approximable (X := R.inside (X ⊗ₒ V))
      ((R.wire.mul X V).hom.push ((tRight (R.wire V)).sub p)) :=
  (R.ampMap V).approx hp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Arena
