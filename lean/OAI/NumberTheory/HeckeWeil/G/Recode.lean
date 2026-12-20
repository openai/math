module
public import OAI.NumberTheory.HeckeWeil.G.Frame

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Toolkit for recodings

For diagrams including a recoding r: expand mapped gates into the
new frame (using zips) and chase a label, presenting a label on
`r (A ▣ B)` through the zip.
-/

namespace Frame

variable {F : Frame} {A B C : F}

@[simp] lemma seq_cancel_left (g : A ⟶ᵍ B) (h i : B ⟶ᵍ C) :
    (g ≫ᵍ h = g ≫ᵍ i) ↔ h = i := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  simpa [← seq_seq] using congrArg (g⁻¹ᵍ ≫ᵍ ·) e

@[simp] lemma seq_cancel_right (g h : A ⟶ᵍ B) (i : B ⟶ᵍ C) :
    (g ≫ᵍ i = h ≫ᵍ i) ↔ g = h := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  simpa [seq_seq] using congrArg (· ≫ᵍ i⁻¹ᵍ) e

lemma seq_eq_iff_inv (g : A ⟶ᵍ B) (h : B ⟶ᵍ C) (i : A ⟶ᵍ C) :
    (g ≫ᵍ h = i) ↔ h = g⁻¹ᵍ ≫ᵍ i := by
  rw [← seq_cancel_left g h, ← seq_seq, seq_inv, id_seq]

lemma seq_eq_iff_inv' (g : A ⟶ᵍ B) (h : B ⟶ᵍ C) (i : A ⟶ᵍ C) :
    (g ≫ᵍ h = i) ↔ g = i ≫ᵍ h⁻¹ᵍ := by
  rw [← seq_cancel_right g _ h, seq_seq, inv_seq_self, seq_id]

end Frame

namespace Recode

open Frame

variable {F G H : Frame} {A B C D : F}
variable (r : Recode F G)

lemma map_inv (g : A ⟶ᵍ B) :
    r.map g⁻¹ᵍ = (r.map g)⁻¹ᵍ :=
  eq_inv_of_seq _ _ (by rw [← map_seq, seq_inv, map_id])

lemma map_par (g : A ⟶ᵍ B) (h : C ⟶ᵍ D) :
    r.map (g ⊠ᵍ h) =
      (r.zip A C)⁻¹ᵍ ≫ᵍ r.map g ⊠ᵍ r.map h ≫ᵍ r.zip B D :=
  (seq_eq_iff_inv ..).mp (r.zip_par ..)

lemma map_swap (A B : F) :
    r.map (F.swap A B) =
      (r.zip A B)⁻¹ᵍ ≫ᵍ G.swap (r A) (r B) ≫ᵍ r.zip B A :=
  (seq_eq_iff_inv ..).mp (r.zip_swap ..)

lemma map_assoc (A B C : F) :
    r.map (F.assoc A B C) =
      (r.zip _ C)⁻¹ᵍ ≫ᵍ (r.zip A B ⊠ᵍ G.id _)⁻¹ᵍ ≫ᵍ G.assoc _ _ _ ≫ᵍ
        G.id _ ⊠ᵍ r.zip B C ≫ᵍ r.zip A _ :=
  (seq_eq_iff_inv ..).mp ((seq_eq_iff_inv ..).mp (r.zip_assoc ..))

lemma map_unitor (A : F) :
    r.map (F.unitor A) =
      (r.zip A _)⁻¹ᵍ ≫ᵍ (G.id _ ⊠ᵍ r.start)⁻¹ᵍ ≫ᵍ G.unitor _ :=
  (seq_eq_iff_inv ..).mp ((seq_eq_iff_inv ..).mp (r.zip_unitor ..))

lemma forall_zip {ω} (p : G.L (r (A ▣ B)) ω → Prop) :
    (∀ z, p z) ↔ ∀ x y, p (G.eval (r.zip A B) ω (G.pack (x, y))) := by
  rw [← (G.eval (r.zip A B) ω).forall_congr_right, forall_pack]

lemma forall_start {ω} (p : G.L (r F.unit) ω → Prop) :
    (∀ z, p z) ↔ p (G.eval r.start ω (G.dot ω)) := by
  rw [← (G.eval r.start ω).forall_congr_right, forall_dot]

end Recode

open Lean Parser Tactic

/- Related macro boilerplate in Mathlib includes `ghost_simp` in
`Mathlib.RingTheory.WittVector.IsPoly`. No direct adaptation is known. -/
/-- On a goal of gate equality, apply faithfulness and simplify. Chases
a label; also handles recoding gates. Use `chase_gate [extra_simp_lemmas]`
to unfold definitions, give the simplifier additional facts about the action
on labels, etc. -/
scoped syntax "chase_gate" (" [" Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| chase_gate $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic|
      (apply Frame.faithful
       simp [Frame.forall_pack, Frame.forall_dot, Recode.forall_zip, Recode.forall_start,
         Recode.map_par, Recode.map_assoc, Recode.map_unitor, Recode.map_swap,
         Recode.map_seq, Recode.map_id, Recode.map_inv, $args,*]))

namespace Recode

open Frame

variable {F G H : Frame} {A B C D : F}
variable (r : Recode F G)

lemma zip_shuffle (A B C D : F) :
    r.zip A B ⊠ᵍ r.zip C D ≫ᵍ r.zip _ _ ≫ᵍ r.map (F.shuffle A B C D) =
      G.shuffle _ _ _ _ ≫ᵍ r.zip A C ⊠ᵍ r.zip B D ≫ᵍ r.zip _ _ := by
  chase_gate [Frame.shuffle]

@[implicit_reducible] def trans (r : Recode F G) (s : Recode G H) : Recode F H where
  obj A := s (r A)
  map g := s.map (r.map g)
  zip A B := s.zip (r A) (r B) ≫ᵍ s.map (r.zip A B)
  start := s.start ≫ᵍ s.map r.start
  map_id A := by rw [map_id, map_id]
  map_seq g h := by rw [map_seq, map_seq]
  zip_par g h := by
    rw [seq_seq, ← map_seq, r.zip_par, s.map_seq, ← seq_seq, s.zip_par, seq_seq]
  zip_swap A B := by
    rw [seq_seq, ← map_seq, r.zip_swap, s.map_seq, ← seq_seq, s.zip_swap, seq_seq]
  zip_assoc A B C := by chase_gate
  zip_unitor A := by chase_gate

variable (s : Recode G H)

lemma trans_obj (A) : r.trans s A = s (r A) := rfl

lemma trans_map (g : A ⟶ᵍ B) : (r.trans s).map g = s.map (r.map g) := rfl

lemma trans_zip (A B) :
    (r.trans s).zip A B = s.zip (r A) (r B) ≫ᵍ s.map (r.zip A B) := rfl

lemma trans_start : (r.trans s).start = s.start ≫ᵍ s.map r.start := rfl

/-- Extensionality, convenient to use when the object maps are definitionally equal. -/
lemma ext {r r' : Recode F G} (obj : r.obj = r'.obj)
    (ma : ∀ {A B} (g : A ⟶ᵍ B), r.map g ≍ r'.map g)
    (zip : ∀ A B, r.zip A B ≍ r'.zip A B)
    (start : r.start ≍ r'.start) : r = r' := by
  cases r; cases r'; cases obj
  simp only [heq_eq_eq] at ma zip start
  congr
  · funext A B g; exact ma _
  · funext A B; exact zip ..

lemma trans_assoc {K : Frame} (t : Recode H K) :
    (r.trans s).trans t = r.trans (s.trans t) := by
  refine ext rfl (fun _ => HEq.rfl) ?_ ?_
  · intro A B
    simp [trans, seq_seq, map_seq]
  · simp [trans, seq_seq, map_seq]

@[simp] lemma trans_refl : r.trans (refl G) = r := by
  refine ext rfl (fun _ => HEq.rfl) ?_ ?_ <;> simp [trans, refl]

@[simp] lemma refl_trans : (refl F).trans r = r := by
  refine ext rfl (fun _ => HEq.rfl) ?_ ?_ <;> simp [trans, refl, map_id]

end OAI.NumberTheory.HeckeWeil.G.Recode
