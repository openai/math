module
public import OAI.NumberTheory.HeckeWeil.G.UP
public import OAI.NumberTheory.HeckeWeil.G.Frame

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Ultraproduct frame -/

namespace Ultra

open Filter

variable {ι : Type 1} (U : Ultrafilter ι) (F : ι → Frame)

namespace Aux

abbrev Reg := ∀ i, (F i)
abbrev Ω := ∀ i, (F i).Ω

variable {F}

abbrev box (A B : Reg F) : Reg F := fun i => A i ▣ B i
abbrev Gs (A B : Reg F) := UP U fun i => A i ⟶ᵍ B i
abbrev L (A : Reg F) (ω : Ω F) := UP U fun i => (F i).L (A i) (ω i)

variable {U} {A B C D : Reg F} {ω : Ω F}

/-- Packing of labels. -/
def pack : L U A ω × L U B ω ≃ L U (box A B) ω where
  toFun ab := UP.map₂ (fun i a b => (F i).pack (a, b)) ab.1 ab.2
  invFun z := (UP.map (fun i z => ((F i).pack.symm z).1) z,
               UP.map (fun i z => ((F i).pack.symm z).2) z)
  left_inv := by
    rintro ⟨a, b⟩
    induction a, b using UP.cases₂
    simp
  right_inv z := by cases z using UP.cases; simp

lemma pack_mk (p : Patch U)
    (a : p.Sec (fun i => (F i).L (A i) (ω i)))
    (b : p.Sec (fun i => (F i).L (B i) (ω i))) :
    pack (UP.mk p a, UP.mk p b) =
      UP.mk p (fun i h => (F i).pack (a i h, b i h)) := by simp [pack]

def eval (g : Gs U A B) (ω : Ω F) : L U A ω ≃ L U B ω where
  toFun := UP.map₂ (fun i g x => (F i).eval g (ω i) x) g
  invFun := UP.map₂ (fun i g y => ((F i).eval g (ω i)).symm y) g
  left_inv x := by induction g, x using UP.cases₂; simp
  right_inv y := by induction g, y using UP.cases₂; simp

lemma eval_mk (p : Patch U) (g : p.Sec (fun i => A i ⟶ᵍ B i))
    (x : p.Sec (fun i => (F i).L (A i) (ω i))) :
    eval (UP.mk p g) ω (UP.mk p x) =
      UP.mk p (fun i h => (F i).eval (g i h) (ω i) (x i h)) := by simp [eval]

lemma faithful (g k : Gs U A B)
    (eq : ∀ ω x, eval g ω x = eval k ω x) : g = k := by
  induction g, k using UP.cases₂
  rename_i p g k
  rw [UP.mk_eq]
  -- Choose a label detecting any difference, at each index.
  have h (i : ι) : ∃ (w : (F i).Ω) (x : (F i).L (A i) w),
      ∀ s : p i, (F i).eval (g i s) w x = (F i).eval (k i s) w x → g i s = k i s := by
    by_contra! bad
    have w : (F i).Ω := Classical.choice inferInstance
    obtain ⟨s, _, ne⟩ := bad w (Classical.choice inferInstance)
    apply ne
    exact (F i).faithful fun w a => (bad w a).choose_spec.1
  choose w x good using h
  specialize eq w (UP.mk p fun i _ => x i)
  rw [eval_mk, eval_mk, UP.mk_eq] at eq
  exact eq.mono fun i h s t => good i s (h s t)

lemma all_labels (p : Patch U) (P : L U A ω → Prop) :
    (∀ x, P x) ↔ ∀ y, P (UP.mk p y) :=
  (UP.mk_surjective p).forall

end Aux

open Aux

attribute [local simp] pack_mk eval_mk

/-- All register sequences; gates are partial, up to eventual
equality; faithful semantics via ultraproducts of labels. -/
@[implicit_reducible] def frame : Frame where
  Reg := Reg F
  box := box
  unit := fun i => (F i).unit
  Gate := Gs U
  Ω := Ω F
  L := L U
  pack := pack
  eval := eval
  faithful h := faithful _ _ h
  id A := UP.all U fun i => (F i).id (A i)
  inv := UP.map fun _ g => g⁻¹ᵍ
  seq := UP.map₂ fun _ g h => g ≫ᵍ h
  par := UP.map₂ fun _ g h => g ⊠ᵍ h
  swap A B := UP.all U fun i => (F i).swap (A i) (B i)
  assoc A B C := UP.all U fun i => (F i).assoc (A i) (B i) (C i)
  unitor A := UP.all U fun i => (F i).unitor (A i)
  eval_id := by
    intro A ω
    rw [all_labels ⊤]
    simp [UP.all]
  eval_inv := by
    intro A B g ω
    apply Equiv.ext
    intro x
    induction g, x using UP.cases₂
    simp [eval, Frame.eval_inv]
  eval_seq := by
    intro A B C g k ω
    induction g, k using UP.cases₂
    rename_i p g k
    rw [all_labels p]
    simp
  eval_par := by
    intro A B C D g k ω
    induction g, k using UP.cases₂
    rename_i p g k
    simp [all_labels p]
  eval_swap := by intro A B ω; simp [all_labels ⊤, UP.all]
  eval_assoc := by intro A B C ω; simp [all_labels ⊤, UP.all]
  eval_unitor := by intro A ω; simp [all_labels ⊤, UP.all]

variable {U F} {A B C D : frame U F}

/-- Sections of gates over p. -/
abbrev Sections (p : Patch U) (A B : frame U F) :=
  p.Sec fun i => A i ⟶ᵍ B i

/-- Gate represented on a patch. -/
def gate (p : Patch U) (g : Sections p A B) : A ⟶ᵍ B :=
  UP.mk p g

/-- Gate from total representative. -/
def total (U : Ultrafilter ι) {A B : frame U F} (g : ∀ i, A i ⟶ᵍ B i) : A ⟶ᵍ B :=
  gate ⊤ fun i _ => g i

@[elab_as_elim] lemma gate_cases {P : (A ⟶ᵍ B) → Prop} (f : A ⟶ᵍ B)
    (h : ∀ p g, P (gate p g)) : P f :=
  UP.cases f h

@[elab_as_elim] lemma gate_cases₂ {P : (A ⟶ᵍ B) → (C ⟶ᵍ D) → Prop}
    (f : A ⟶ᵍ B) (k : C ⟶ᵍ D)
    (h : ∀ p g k, P (gate p g) (gate p k)) : P f k :=
  UP.cases₂ f k h

lemma gate_eq {p q : Patch U} {g : Sections p A B} {k : Sections q A B} :
    gate p g = gate q k ↔ ∀ᶠ i in U, ∀ s t, g i s = k i t :=
  UP.mk_eq

lemma total_gate (p : Patch U) (g : ∀ i, A i ⟶ᵍ B i) :
    total U g = gate p (fun i _ => g i) :=
  UP.all_mk p g

lemma total_eq {g k : ∀ i, A i ⟶ᵍ B i} :
    total U g = total U k ↔ ∀ᶠ i in U, g i = k i :=
  UP.all_eq

lemma id_total (A : frame U F) :
    (frame U F).id A = total U (fun i => (F i).id (A i)) := rfl

lemma swap_total (A B : frame U F) :
    (frame U F).swap A B = total U (fun i => (F i).swap (A i) (B i)) := rfl

lemma assoc_total (A B C : frame U F) :
    (frame U F).assoc A B C = total U (fun i => (F i).assoc (A i) (B i) (C i)) := rfl

lemma unitor_total (A : frame U F) :
    (frame U F).unitor A = total U (fun i => (F i).unitor (A i)) := rfl

lemma inv_gate (p : Patch U) (g : Sections p A B) :
    (gate p g)⁻¹ᵍ = gate p (fun i s => (g i s)⁻¹ᵍ) := rfl

lemma seq_gate (p : Patch U) (g : Sections p A B) (h : Sections p B C) :
    gate p g ≫ᵍ gate p h = gate p (fun i s => g i s ≫ᵍ h i s) :=
  UP.map₂_mk (fun _ x y => x ≫ᵍ y) p g h

lemma par_gate (p : Patch U) (g : Sections p A B) (h : Sections p C D) :
    gate p g ⊠ᵍ gate p h = gate p (fun i s => g i s ⊠ᵍ h i s) :=
  UP.map₂_mk (fun _ x y => x ⊠ᵍ y) p g h

lemma inv_total (g : ∀ i, A i ⟶ᵍ B i) :
    (total U g)⁻¹ᵍ = total U (fun i => (g i)⁻¹ᵍ) := rfl

lemma seq_total (g : ∀ i, A i ⟶ᵍ B i) (h : ∀ i, B i ⟶ᵍ C i) :
    total U g ≫ᵍ total U h = total U (fun i => g i ≫ᵍ h i) :=
  seq_gate ⊤ _ _

lemma par_total (g : ∀ i, A i ⟶ᵍ B i) (h : ∀ i, C i ⟶ᵍ D i) :
    total U g ⊠ᵍ total U h = total U (fun i => g i ⊠ᵍ h i) :=
  par_gate ⊤ _ _

section

attribute [local simp] id_total swap_total assoc_total unitor_total
  inv_total seq_total par_total

lemma shuffle_total (A B C D : frame U F) :
    (frame U F).shuffle A B C D =
      total U (fun i => (F i).shuffle (A i) (B i) (C i) (D i)) := by
  simp [Frame.shuffle]
  rfl

/-- Recode from a fixed frame into an ultraproduct. -/
@[implicit_reducible] def into (U : Ultrafilter ι) {G : Frame}
    (r : ∀ i, Recode G (F i)) : Recode G (frame U F) where
  obj A i := r i A
  map g := total U fun i => (r i).map g
  zip A B := total U fun i => (r i).zip A B
  start := total U fun i => (r i).start
  map_id A := by rw [id_total]; exact total_eq.mpr (Eventually.of_forall fun i => (r i).map_id A)
  map_seq g h := by
    rw [seq_total]; exact total_eq.mpr (Eventually.of_forall fun i => (r i).map_seq g h)
  zip_par g h := by
    rw [par_total, seq_total, seq_total]
    exact total_eq.mpr (Eventually.of_forall fun i => (r i).zip_par g h)
  zip_swap A B := by
    rw [swap_total, seq_total, seq_total]
    exact total_eq.mpr (Eventually.of_forall fun i => (r i).zip_swap A B)
  zip_assoc A B C := by
    simp only [assoc_total, id_total, par_total, seq_total]
    exact total_eq.mpr (Eventually.of_forall fun i => (r i).zip_assoc A B C)
  zip_unitor A := by
    rw [unitor_total, id_total, par_total, seq_total, seq_total]
    exact total_eq.mpr (Eventually.of_forall fun i => (r i).zip_unitor A)

end

/-- Constant embedding. -/
abbrev diag (U : Ultrafilter ι) (G : Frame) :
    Recode G (frame U fun _ => G) :=
  into U (fun _ => Recode.refl G)

end OAI.NumberTheory.HeckeWeil.G.Ultra
