module

public import OAI.NumberTheory.Langlands.ALab.Rows

/-!
# Wires: using rows to name arbitrary labels up to isomorphism

The product of wires is strict on both the row side and the label
side. We use `Plan.Wire` when arbitrary labels are needed (especially
for chip actions), to work in one fixed small category and still have
these defeqs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ALab.Plan

open scoped Ac

variable {K : LabelKit} (P : Plan K)

/-- Presentation of an additive label on the plan. -/
structure Wire (A : ALab K) where
  row : P.rows
  equiv : P.label row ≃+ A
  isMap : (P.label row).lab.IsMap A.lab equiv

/-- A plan containing all additive labels up to isomorphism. -/
def Full : Prop := ∀ A, Nonempty (P.Wire A)

def Full.wire {P : Plan K} (h : P.Full) (A) : P.Wire A :=
  Classical.choice (h A)

/-- Trivial presentation. -/
@[instance_reducible] def wire (x : P.rows) : P.Wire (P.label x) :=
  ⟨x, .refl _, .id _⟩

namespace Wire

variable {P} {A B C : ALab K}
variable (a : P.Wire A) (b : P.Wire B) (c : P.Wire C)

def gate : (P.label a.row).lab.Gate A.lab := ⟨a.equiv, a.isMap⟩

theorem isMap_symm : A.lab.IsMap (P.label a.row).lab a.equiv.symm :=
  a.gate.symm.isMap

def hom : Hom (P.label a.row) A := ⟨a.equiv, a.isMap⟩
def inv : Hom A (P.label a.row) := ⟨a.equiv.symm, a.isMap_symm⟩

@[simp] theorem gate_apply (x : P.label a.row) : a.gate x = a.equiv x := rfl
@[simp] theorem gate_symm_apply (x : A) : a.gate.symm x = a.equiv.symm x := rfl
@[simp] theorem hom_apply (x : P.label a.row) : a.hom x = a.equiv x := rfl
@[simp] theorem inv_apply (x : A) : a.inv x = a.equiv.symm x := rfl

/-- Product presentation. `(a.prod b).row` is `bip a.row b.row`. -/
@[instance_reducible] def prod : P.Wire (A.prod B) where
  row := bip a.row b.row
  equiv := a.equiv.prodCongr b.equiv
  isMap := (a.gate.prod b.gate).isMap

theorem prod_row : (a.prod b).row = bip a.row b.row := rfl
theorem prod_gate : (a.prod b).gate = a.gate.prod b.gate := rfl

theorem prod_equiv_apply (x : P.label (a.prod b).row) :
    (a.prod b).equiv x = (a.equiv x.1, b.equiv x.2) := rfl

theorem prod_equiv_symm_apply (x : A.prod B) :
    (a.prod b).equiv.symm x = (a.equiv.symm x.1, b.equiv.symm x.2) := rfl

/-- Approximate map in row coordinates. -/
def rep : Approx P.N A B ≃+ Approx P.N (P.label a.row) (P.label b.row) where
  toFun f := (.comp (.exact _ b.inv) (.comp f (.exact _ a.hom)))
  invFun f := (.comp (.exact _ b.hom) (.comp f (.exact _ a.inv)))
  left_inv f := Approx.ext fun _ => by simp
  right_inv f := Approx.ext fun _ => by simp
  map_add' f g := Approx.ext fun _ => by simp

@[simp] theorem rep_apply (f : Approx P.N A B) (x : P.label a.row) :
    a.rep b f x = b.equiv.symm (f (a.equiv x)) := rfl

@[simp] theorem rep_symm_apply (f : Approx P.N (P.label a.row) (P.label b.row)) (x : A) :
    (a.rep b).symm f x = b.equiv (f (a.equiv.symm x)) := rfl

/-- Dual map on the wires. -/
def dual : Approx P.N A B →+ Mor b.row a.row :=
  (P.dual a.row b.row).comp (a.rep b).toAddMonoidHom

theorem dual_def (f : Approx P.N A B) :
    a.dual b f = P.dual _ _ (a.rep b f) := rfl

theorem dual_surjective : Function.Surjective (a.dual b) :=
  (P.dual_surjective _ _).comp (a.rep b).surjective

theorem dual_eq {f g : Approx P.N A B} :
    a.dual b f = a.dual b g ↔ Small P.N A.lab B.lab (fun x => f x - g x) := by
  rw [dual_def, dual_def, P.dual_eq]
  constructor
  · intro h
    exact ((h.pre a.isMap_symm).post b.isMap).congr fun _ => by simp
  · intro h
    exact ((h.pre a.isMap).post b.isMap_symm).congr fun _ => by simp

theorem dual_id : a.dual a (.id P.N A) = aid a.row := by
  rw [dual_def, ← P.dual_id]
  apply congrArg
  exact Approx.ext fun _ => by simp

theorem dual_comp (g : Approx P.N B C) (f : Approx P.N A B) :
    a.dual c (g.comp f) = b.dual c g ≫ₐ a.dual b f := by
  rw [dual_def, dual_def, dual_def, ← P.dual_comp]
  apply congrArg
  exact Approx.ext fun _ => by simp

def exact (f : Hom A B) : Mor b.row a.row := a.dual b (.exact P.N f)

theorem exact_id : a.exact a (.id A) = aid a.row := a.dual_id

theorem exact_zero : a.exact b 0 = 0 := (a.dual b).map_zero

theorem exact_comp (g : Hom B C) (f : Hom A B) :
    a.exact c (g.comp f) = b.exact c g ≫ₐ a.exact b f :=
  a.dual_comp b c (.exact P.N g) (.exact P.N f)

theorem exact_def (f : Hom A B) :
    a.exact b f = P.exact a.row b.row (b.inv.comp (f.comp a.hom)) := rfl

theorem dual_pair (f : Approx P.N A B) (g : Approx P.N A C) :
    a.dual (b.prod c) (f.pair g) = bip.desc (a.dual b f) (a.dual c g) :=
  P.dual_pair (a.rep b f) (a.rep c g)

theorem exact_pair (f : Hom A B) (g : Hom A C) :
    a.exact (b.prod c) (f.pair g) = bip.desc (a.exact b f) (a.exact c g) :=
  a.dual_pair b c (.exact P.N f) (.exact P.N g)

theorem exact_inl : a.exact (a.prod b) (.inl A B) = bip.fst := by
  rw [Hom.inl, exact_pair, exact_id, exact_zero]
  simp [bip.desc]

theorem exact_inr : b.exact (a.prod b) (.inr A B) = bip.snd := by
  rw [Hom.inr, exact_pair, exact_id, exact_zero]
  simp [bip.desc]

theorem exact_fst : (a.prod b).exact a (.fst A B) = bip.inl := by
  show _ = P.exact (a.prod b).row a.row (.fst (P.label a.row) (P.label b.row))
  rw [exact_def]
  exact congrArg _ (Hom.ext fun x => a.equiv.symm_apply_apply x.1)

theorem exact_snd : (a.prod b).exact b (.snd A B) = bip.inr := by
  show _ = P.exact (a.prod b).row b.row (.snd (P.label a.row) (P.label b.row))
  rw [exact_def]
  exact congrArg _ (Hom.ext fun x => b.equiv.symm_apply_apply x.2)

/-- Canonical comparison of choices. -/
def iso (a' : P.Wire A) : IsoA a.row a'.row where
  hom := a'.exact a (.id A)
  inv := a.exact a' (.id A)
  hom_inv := by rw [← exact_comp]; exact a.exact_id
  inv_hom := by rw [← exact_comp]; exact a'.exact_id

end Wire

theorem wire_row (x : P.rows) : (P.wire x).row = x := rfl

theorem wire_bip (x y : P.rows) :
    P.wire (bip x y) = (P.wire x).prod (P.wire y) := rfl

theorem wire_gate (x : P.rows) :
    (P.wire x).gate = .refl (P.label x).lab := rfl

theorem wire_dual (x y : P.rows) : (P.wire x).dual (P.wire y) = P.dual x y := rfl

end OAI.NumberTheory.Langlands.ALab.Plan
