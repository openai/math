module

public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Full image category

`F.Image` objects are source objects, arrows between images.
`F.toImage`, `F.fromImage` the factorization. Identity/composition
of arrows are the same as in target; biproducts as in source.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

universe u

variable {C D : Ac.{u}} (F : AF C D)

@[instance_reducible] def Image : Ac where
  Carrier := C
  Hom X Y := Mor (F X) (F Y)
  id X := aid (F X)
  seq := Mor.seq
  id_seq := Mor.aid_seq
  seq_id := Mor.seq_aid
  seq_assoc := Mor.seq_assoc
  add_seq := Mor.add_seq
  seq_add := Mor.seq_add
  zero := 0
  id_zero := by rw [← F.map_aid, Mor.aid_zero, F.map_zero]
  plus := bip
  fst := F.map bip.fst
  snd := F.map bip.snd
  inl := F.map bip.inl
  inr := F.map bip.inr
  inl_fst _ _ := by rw [← F.map_seq, bip.inl_fst, F.map_aid]
  inl_snd _ _ := by rw [← F.map_seq, bip.inl_snd, F.map_zero]
  inr_fst _ _ := by rw [← F.map_seq, bip.inr_fst, F.map_zero]
  inr_snd _ _ := by rw [← F.map_seq, bip.inr_snd, F.map_aid]
  total _ _ := by rw [← F.map_seq, ← F.map_seq, ← F.map_add, bip.total, F.map_aid]

@[instance_reducible] def toImage : AF C F.Image where
  obj X := X
  map := F.map
  map_aid := F.map_aid
  map_seq := F.map_seq
  map_add := F.map_add

@[instance_reducible] def fromImage : AF F.Image D where
  obj X := F X
  map f := f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

theorem fromImage_full : F.fromImage.Full := fun _ _ f => ⟨f,rfl⟩

theorem fromImage_faithful : F.fromImage.Faithful := fun _ _ _ _ h => h

@[instance_reducible] def imageIso {X Y : F.Image} (e : IsoA (F.fromImage X) (F.fromImage Y)) :
    IsoA X Y :=
  ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩

end OAI.NumberTheory.Langlands.AF
