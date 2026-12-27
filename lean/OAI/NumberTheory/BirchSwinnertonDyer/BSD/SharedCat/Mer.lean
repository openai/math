module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Credit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits
open scoped Cut

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G H K : T ⥤ C} {d d' e e' : T} {p q : Cut T}

namespace Mer

variable (D : AddSubmonoid (Cut T))

@[expose] section

def Bound (d : T) : Prop := ∃ p ∈ D, d ≤ p.val

/-- A fee can be paid either way. -/
def Fee (d : T) : Prop := Bound D d ∧ Bound D (-d)

def Regular (G : T ⥤ C) : Prop := ∀ ⦃p⦄, p ∈ D → QSlot.Reg G p

variable {D}

lemma Bound.mono (h : Bound D d) (l : e ≤ d) : Bound D e :=
  let ⟨p,h,u⟩ := h
  ⟨p,h,l.trans u⟩

lemma Bound.zero : Bound D 0 := ⟨_,D.zero_mem,le_rfl⟩

lemma Bound.add (h : Bound D d) (k : Bound D e) : Bound D (d+e) :=
  let ⟨p,h,x⟩ := h
  let ⟨q,k,y⟩ := k
  ⟨p+q,D.add_mem h k,add_le_add x y⟩

lemma Bound.add_le (h : Bound D (d-e)) : ∃ p ∈ D, d ≤ e+p :=
  let ⟨p,h,l⟩ := h
  ⟨p,h,sub_le_iff_le_add'.mp l⟩

namespace Fee
lemma zero : Fee D 0 := ⟨.zero, by rw [neg_zero]; exact .zero⟩

lemma of_mem (h : p ∈ D) : Fee D p :=
  ⟨⟨p,h,le_rfl⟩, .mono .zero (neg_nonpos.mpr p.property)⟩

lemma add (h : Fee D d) (k : Fee D e) : Fee D (d+e) :=
  ⟨h.1.add k.1, by rw [neg_add]; exact h.2.add k.2⟩

lemma neg (h : Fee D d) : Fee D (-d) := ⟨h.2, by rw [neg_neg]; exact h.1⟩

lemma sub (h : Fee D d) (k : Fee D e) : Fee D (d-e) := by rw [sub_eq_add_neg]; exact h.add k.neg

lemma flip (h : Fee D (d-e)) : Fee D (e-d) := by rw [← neg_sub]; exact h.neg

end Fee
end

@[expose]
def Below (f : Sat F G d) (g : Sat F G e) : Prop :=
  ∃ p ∈ D, f.Refines g p

variable {D}
variable {f : Sat F G d} {g : Sat F G e}

namespace Below

lemma refl (f : Sat F G d) : Below D f f :=
  ⟨_,D.zero_mem,.refl _ _⟩

lemma bound (h : Below D f g) : Bound D (e-d) :=
  let ⟨p,h,x⟩ := h
  ⟨p,h,sub_le_iff_le_add'.mpr x.le⟩

lemma trans {a : Sat F G d'} (h : Below D f g) (k : Below D g a) : Below D f a :=
  let ⟨_,hp,x⟩ := h
  let ⟨_,hq,y⟩ := k
  ⟨_,D.add_mem hp hq,x.trans y⟩

lemma comp {a : Sat G H d'} {b : Sat G H e'} (h : Below D f g) (k : Below D a b) :
    Below D (f.comp a) (g.comp b) :=
  let ⟨_,hp,x⟩ := h
  let ⟨_,hq,y⟩ := k
  ⟨_,D.add_mem hp hq,x.comp y⟩

lemma symm (h : Below D f g) (r : Bound D (d-e)) : Below D g f := by
  obtain ⟨p,hp,x⟩ := h
  obtain ⟨q,hq,y⟩ := r.add_le
  have u : d+p ≤ e+(q+p : Cut T) :=
    (add_le_add_left y _).trans (add_assoc ..).le
  have v : d ≤ d+p := le_add_of_nonneg_right p.2
  refine ⟨_, D.add_mem hq hp, .ctor (v.trans u) ?_⟩
  change (g.relax x.le).relax u = _
  rw [← x.eq_relax, Sat.relax_relax]

lemma relax (f : Sat F G d) (l : d ≤ e) : Below D (f.relax l) f :=
  ⟨_,D.zero_mem,(Sat.Refines.refl _ _).relax l⟩

end Below

variable (D)
def setoid (F G : T ⥤ C) : Setoid (Σ d, Sat F G d) where
  r f g := Below D f.2 g.2 ∧ Below D g.2 f.2
  iseqv := {
    refl _ := ⟨.refl _,.refl _⟩
    symm h := h.symm
    trans h k := ⟨h.1.trans k.1,k.2.trans h.2⟩
  }

end Mer

variable (D : AddSubmonoid (Cut T))

def Mer (F G : T ⥤ C) := Quotient (Mer.setoid D F G)

namespace Mer

def ofSat (f : Sat F G d) : Mer D F G := Quotient.mk _ ⟨d,f⟩

@[expose] def id (F : T ⥤ C) := ofSat D (.id F)

@[expose] def ofNat (f : F ⟶ G) := ofSat D (.ofNat f)

variable {D}
variable {f : Sat F G d} {g : Sat F G e}

lemma ofSat_eq_iff : ofSat D f = ofSat D g ↔ Below D f g ∧ Below D g f :=
  Quotient.eq

lemma Below.eq (h : Below D f g) (r : Bound D (d-e)) : ofSat D f = ofSat D g :=
  ofSat_eq_iff.mpr ⟨h,h.symm r⟩

lemma fee_of_eq (h : ofSat D f = ofSat D g) : Fee D (d-e) :=
  let k := ofSat_eq_iff.mp h
  ⟨k.2.bound, by rw [neg_sub]; exact k.1.bound⟩

lemma ofSat_relax (f : Sat F G d) (l : d ≤ e) (r : Bound D (e-d)) :
    ofSat D (f.relax l) = ofSat D f := (Below.relax _ _).eq r

lemma ofSat_congr (f : Sat F G d) (h : d = e) :
    ofSat D (f.relax h.le) = ofSat D f := by subst e; rfl

lemma ofSat_eq_of_relax (h : d ≤ d') (k : e ≤ d') (r : Bound D (d'-d)) (s : Bound D (d'-e))
    (p : f.relax h = g.relax k) :
    ofSat D f = ofSat D g := by
  rw [← ofSat_relax f h r, ← ofSat_relax g k s, p]

lemma ofSat_advance [HasZeroMorphisms C] (f : Sat F G d)
    (h : Sat.Credit G (e-d)) (r : Fee D (e-d)) :
    ofSat D (f.advance e) = ofSat D f :=
  let ⟨p,k,l⟩ := r.flip.1.add_le
  Below.eq ⟨p,k,h.refines f l⟩ r.1

lemma Regular.app (h : Regular D G) (k : ofSat D f = ofSat D g)
    {x y} (l : x+d ≤ y) (l' : x+e ≤ y) :
    f.app x y l = g.app x y l' :=
  let ⟨_,hp,w⟩ := (ofSat_eq_iff.mp k).1
  (w _ _ l).exact l' (h hp)

lemma Regular.eq (h : Regular D G) {g : Sat F G d} (k : ofSat D f = ofSat D g) : f = g :=
  Sat.ext fun _ _ _ => h.app k _ _

lemma Regular.relax_eq (h : Regular D G) (k : ofSat D f = ofSat D g)
    (l : d ≤ d') (l' : e ≤ d') : f.relax l = g.relax l' :=
  Sat.ext fun _ _ _ => h.app k _ _

@[elab_as_elim, induction_eliminator]
theorem induction {motive : Mer D F G → Prop} (m : Mer D F G)
    (ofSat : ∀ d (f : Sat F G d), motive (ofSat D f)) : motive m :=
  Quotient.inductionOn m fun _ => ofSat _ _

def comp : Mer D F G → Mer D G H → Mer D F H :=
  Quotient.lift₂ (fun f g => ofSat D (f.2.comp g.2)) fun _ _ _ _ h k =>
    ofSat_eq_iff.mpr ⟨h.1.comp k.1,h.2.comp k.2⟩

lemma ofSat_comp (f : Sat F G d) (g : Sat G H e) :
    ofSat D (f.comp g) = (ofSat D f).comp (ofSat D g) := by rfl

@[simp]
lemma id_comp (f : Mer D F G) : (id D F).comp f = f := by
  induction f with | ofSat =>
    rw [id, ← ofSat_comp, Sat.id_comp]
    exact ofSat_congr _ (zero_add _).symm

@[simp]
lemma comp_id (f : Mer D F G) : f.comp (id D G) = f := by
  induction f with | ofSat =>
    rw [id, ← ofSat_comp, Sat.comp_id]
    exact ofSat_congr _ (add_zero _).symm

lemma assoc (f : Mer D F G) (g : Mer D G H) (h : Mer D H K) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  induction f; induction g; induction h
  rw [← ofSat_comp, ← ofSat_comp, ← ofSat_comp, ← ofSat_comp, Sat.assoc]
  exact ofSat_congr _ (add_assoc ..).symm

lemma ofNat_id (F : T ⥤ C) : ofNat D (𝟙 F) = id D F := by rw [ofNat, Sat.ofNat_id, id]

lemma ofNat_comp (a : F ⟶ G) (b : G ⟶ H) :
    ofNat D (a ≫ b) = (ofNat D a).comp (ofNat D b) := by
  rw [ofNat, Sat.ofNat_comp, ofNat, ofNat, ← ofSat_comp]
  exact ofSat_congr _ (add_zero _)

lemma ofSat_append (f : Sat F G d) (g : G ⟶ H) :
    ofSat D (f.append g) = (ofSat D f).comp (ofNat D g) := by
  rw [ofNat, ← ofSat_comp, ← ofSat_congr (f.comp (.ofNat g)) (add_zero _)]
  apply congrArg
  ext x y h
  rw [Sat.relax_app, Sat.comp_app _ _ h (add_zero _).le]
  simp

lemma ofSat_prepend (f : Sat F G d) (g : H ⟶ F) :
    ofSat D (f.prepend g) = (ofNat D g).comp (ofSat D f) := by
  rw [ofNat, ← ofSat_comp, ← ofSat_congr ((Sat.ofNat g).comp f) (zero_add _)]
  apply congrArg
  ext x y h
  rw [Sat.relax_app, Sat.comp_app _ _ (add_zero _).le h]
  simp

/-- Joint detection. -/
lemma detect {ι : Sort*} [Nonempty ι] {H : ι → T ⥤ C} (test : ∀ i, G ⟶ H i)
    (reg : ∀ i, Regular D (H i))
    (det : ∀ d (f g : Sat F G d), (∀ i, f.append (test i) = g.append (test i)) → f = g)
    {f g : Mer D F G} (eq : ∀ i, f.comp (ofNat D (test i)) = g.comp (ofNat D (test i))) :
    f = g := by
  induction f with | ofSat d f =>
    induction g with | ofSat e g =>
      simp only [← ofSat_append] at eq
      have r : Fee D (d-e) := fee_of_eq (eq (Classical.arbitrary ι))
      obtain ⟨p,h,l⟩ := r.1.add_le
      have t : Fee D (e+p-e) := by simpa using Fee.of_mem h
      have u : Fee D (e+p-d) := by simpa only [sub_add_sub_cancel] using t.add r.flip
      refine ofSat_eq_of_relax l (le_add_of_nonneg_right p.2) u.1 t.1 (det _ _ _ fun i => ?_)
      exact (reg i).relax_eq (eq i) l (le_add_of_nonneg_right p.2)

section
variable {B : Type*} [Category* B] {F' G' : T ⥤ B}
variable (M : ∀ {d}, Sat F G d → Sat F' G' d)
variable (k : ∀ {d e} (f : Sat F G d) (h : d ≤ e), M (f.relax h) = (M f).relax h)

include k in
lemma Below.lift (h : Below D f g) : Below D (M f) (M g) := by
  obtain ⟨p,h,x⟩ := h
  refine ⟨p,h,.ctor x.le ?_⟩
  rw [← k, ← k, x.eq_relax]

def lift : Mer D F G → Mer D F' G' :=
  Quotient.lift (fun f => ofSat D (M f.2)) fun _ _ h =>
    ofSat_eq_iff.mpr ⟨h.1.lift M k,h.2.lift M k⟩

lemma lift_ofSat (f : Sat F G d) : lift M k (ofSat D f) = ofSat D (M f) := by rfl
end

/-! ## Restriction and descent -/

variable [Preadditive C] [HasCokernels C] {ps qs rs : List (Cut T)}

@[expose]
def res (D) (h : QSlot.Restr F ps qs) : Mer D (QSlot F ps) (QSlot F qs) :=
  ofNat D (QSlot.res _ _ _ h)

lemma res_res (h : QSlot.Restr F ps qs) (k : QSlot.Restr F qs rs) :
    (res D h).comp (res D k) = res D (h.trans k) := by
  rw [res, res, ← ofNat_comp, QSlot.res_comp]
  rfl

lemma res_self (h : QSlot.Restr F ps ps) : res D h = id D _ := by
  rw [res, QSlot.res_self, ofNat_id]

variable (hF : QSlot.Restr F ps qs) (hG : QSlot.Restr G ps qs)
variable (f : Mer D (QSlot F ps) (QSlot G ps))

def descend (f : Mer D (QSlot F ps) (QSlot G ps))
    (hF : QSlot.Restr F ps qs) (hG : QSlot.Restr G ps qs) :
    Mer D (QSlot F qs) (QSlot G qs) :=
  lift (·.descend hF hG) (fun _ _ => Sat.descend_relax ..) f

lemma descend_ofSat (s : Sat (QSlot F ps) (QSlot G ps) d) :
    (ofSat D s).descend hF hG = ofSat D (s.descend hF hG) := by rw [descend, lift_ofSat]

lemma res_descend : (res D hF).comp (f.descend hF hG) = f.comp (res D hG) := by
  induction f
  rw [descend_ofSat, res, res, ← ofSat_prepend, ← ofSat_append]
  congr 1
  exact Sat.ext fun _ _ _ => Sat.res_descend ..

lemma descend_comp (hH : QSlot.Restr H ps qs) (g : Mer D (QSlot G ps) (QSlot H ps)) :
    (f.comp g).descend hF hH = (f.descend hF hG).comp (g.descend hG hH) := by
  induction f; induction g
  rw [← ofSat_comp, descend_ofSat, descend_ofSat, descend_ofSat, ← ofSat_comp,
    ← Sat.descend_comp]

lemma descend_id : (id D _).descend hF hF = id D _ := by
  rw [id, descend_ofSat, Sat.descend_id, id]

lemma descend_descend (kF : QSlot.Restr F qs rs) (kG : QSlot.Restr G qs rs) :
    (f.descend hF hG).descend kF kG = f.descend (hF.trans kF) (hG.trans kG) := by
  induction f
  rw [descend_ofSat, descend_ofSat, Sat.descend_descend, descend_ofSat]

lemma descend_self (h : QSlot.Restr F ps ps) (k : QSlot.Restr G ps ps) :
    f.descend h k = f := by
  induction f; rw [descend_ofSat, Sat.descend_self]

end Mer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
