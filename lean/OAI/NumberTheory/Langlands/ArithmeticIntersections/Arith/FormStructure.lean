module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
public import OAI.NumberTheory.Langlands.AbelShear

/-!
# Forms and structural isomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

variable (R) {A B C D : R.B}

theorem gen_map_lift (f : Mor A B) (g : Mor A C) :
    R.gen.map (bip.lift f g) = bip.lift (R.gen.map f) (R.gen.map g) := by
  simp only [bip.lift, AF.map_add, AF.map_seq, gen_map_inl, gen_map_inr]

theorem gen_map_desc (f : Mor A C) (g : Mor B C) :
    R.gen.map (bip.desc f g) = bip.desc (R.gen.map f) (R.gen.map g) := by
  simp only [bip.desc, AF.map_add, AF.map_seq, gen_map_fst, gen_map_snd]

theorem gen_map_bip (f : Mor A C) (g : Mor B D) :
    R.gen.map (bip.map f g) = bip.map (R.gen.map f) (R.gen.map g) := by
  simp only [bip.map, gen_map_lift, AF.map_seq, gen_map_fst, gen_map_snd]

theorem gen_iso_bip (e : IsoA A C) (f : IsoA B D) :
    R.gen.iso (bip.iso e f) = bip.iso (R.gen.iso e) (R.gen.iso f) :=
  IsoA.ext (R.gen_map_bip e.hom f.hom)

theorem gen_iso_shear (f : Mor A B) :
    R.gen.iso (bip.shear f) = bip.shear (R.gen.map f) := by
  apply IsoA.ext
  simp only [AF.iso, bip.shear, gen_map_lift, AF.map_add, AF.map_seq,
    gen_map_fst, gen_map_snd]

theorem gen_iso_tensor (e : IsoA A C) (f : IsoA B D) :
    R.gen.iso (e.tensor f) = (R.gen.iso e).tensor (R.gen.iso f) :=
  IsoA.ext (R.gen_map_tMap e.hom f.hom)

theorem gen_iso_assoc (A B C : R.B) :
    R.gen.iso (bip.assoc A B C) =
      bip.assoc (R.gen A) (R.gen B) (R.gen C) := by
  apply IsoA.ext
  simp only [AF.iso, bip.assoc, gen_map_lift, AF.map_seq, gen_map_fst, gen_map_snd]

theorem gen_iso_swap (A B : R.B) :
    R.gen.iso (bip.swap A B) =
      bip.swap (R.gen A) (R.gen B) := by
  apply IsoA.ext
  simp only [AF.iso, bip.swap, gen_map_lift, gen_map_fst, gen_map_snd]

theorem gen_iso_bipTensor (A B C : R.B) :
    R.gen.iso ((tRight C).bipIso A B) =
      (tRight (R.gen C)).bipIso (R.gen A) (R.gen B) := by
  apply IsoA.ext
  simp only [AF.iso, AF.bipIso, tRight, gen_map_lift,
    gen_map_tMap, AF.map_aid, gen_map_fst, gen_map_snd]

theorem gen_iso_tensorBip (A B C : R.B) :
    R.gen.iso ((tLeft A).bipIso B C) =
      (tLeft (R.gen A)).bipIso (R.gen B) (R.gen C) := by
  apply IsoA.ext
  simp only [AF.iso, AF.bipIso, tLeft, gen_map_lift,
    gen_map_tMap, AF.map_aid, gen_map_fst, gen_map_snd]

theorem gen_iso_tAssoc (A B C : R.B) :
    R.gen.iso (tAssoc A B C) = tAssoc (R.gen A) (R.gen B) (R.gen C) :=
  IsoA.ext (R.gen_map_tAssoc_hom A B C)

theorem gen_iso_tLUnit (A : R.B) :
    R.gen.iso (tLUnit A) = tLUnit (R.gen A) :=
  IsoA.ext (R.gen_map_tLUnit_hom A)

theorem gen_iso_tRUnit (A : R.B) :
    R.gen.iso (tRUnit A) = tRUnit (R.gen A) :=
  IsoA.ext (R.gen_map_tRUnit_hom A)

theorem gen_iso_tBraid (A B : R.B) :
    R.gen.iso (tBraid A B) = tBraid (R.gen A) (R.gen B) :=
  IsoA.ext (R.gen_map_tBraid_hom A B)

namespace Form

variable {R} {P Q S : R.G} (L : Form P) (M : Form Q) (N : Form S)

theorem reframe_assoc :
    ((L.bip M).bip N).reframe (bip.assoc P Q S) = L.bip (M.bip N) := by
  induction L using Form.induction; rename_i A
  induction M using Form.induction; rename_i B
  induction N using Form.induction; rename_i C
  simp only [Bundle.bip_form]
  have h := R.reframe_gen_iso (bip.assoc A.inB B.inB C.inB)
  rw [R.gen_iso_assoc] at h
  exact h

theorem reframe_swap :
    (L.bip M).reframe (bip.swap P Q) = M.bip L := by
  induction L using Form.induction; rename_i A
  induction M using Form.induction; rename_i B
  simp only [Bundle.bip_form]
  have h := R.reframe_gen_iso (bip.swap A.inB B.inB)
  rw [R.gen_iso_swap] at h
  exact h

theorem reframe_bipTensor :
    ((L.bip M).tensor N).reframe ((tRight S).bipIso P Q) = (L.tensor N).bip (M.tensor N) := by
  induction L using Form.induction; rename_i A
  induction M using Form.induction; rename_i B
  induction N using Form.induction; rename_i C
  simp only [Bundle.bip_form, Bundle.tensor_form]
  have h := R.reframe_gen_iso ((tRight C.inB).bipIso A.inB B.inB)
  rw [R.gen_iso_bipTensor] at h
  exact h

theorem reframe_tensorBip :
    (L.tensor (M.bip N)).reframe ((tLeft P).bipIso Q S) = (L.tensor M).bip (L.tensor N) := by
  induction L using Form.induction; rename_i A
  induction M using Form.induction; rename_i B
  induction N using Form.induction; rename_i C
  simp only [Bundle.bip_form, Bundle.tensor_form]
  have h := R.reframe_gen_iso ((tLeft A.inB).bipIso B.inB C.inB)
  rw [R.gen_iso_tensorBip] at h
  exact h

end Form
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
