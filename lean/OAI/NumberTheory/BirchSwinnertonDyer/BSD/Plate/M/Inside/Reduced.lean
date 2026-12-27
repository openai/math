module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Raw

/-!
# Reduced arrows

Quotient raw arrows by the ideal of ghosts with no edge.
This is an intermediate step on the way to the effective category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

open Function

variable {X Y Z W : Obj}

namespace Raw

structure Reduction (X Y : Obj) where
  space : Type 1
  [add : AddCommGroup space]
  q : (X ⟶ᵈ Y) →+ space
  surj : Surjective q
  zero (f) : q f = 0 ↔ b f = 0 ∧ edge f = 0

opaque reduction (X Y : Obj) : Reduction X Y :=
  let N : AddSubgroup (X ⟶ᵈ Y) :=
    { carrier := {f | b f = 0 ∧ edge f = 0}
      zero_mem' := ⟨b_zero,edge_zero⟩
      add_mem' := fun ⟨h,k⟩ ⟨l,m⟩ => ⟨by simp [h,l], by rw [edge_add h l,k,m,add_zero]⟩
      neg_mem' := fun ⟨h,k⟩ => ⟨by simp [h], by rw [edge_neg h,k,neg_zero]⟩ }
  { space := (X ⟶ᵈ Y) ⧸ N
    q := QuotientAddGroup.mk' N
    surj := QuotientAddGroup.mk'_surjective _
    zero := fun _ => QuotientAddGroup.eq_zero_iff _ }

end Raw

def Red (X Y : Obj) := (Raw.reduction X Y).space

namespace Red

instance : AddCommGroup (Red X Y) := (Raw.reduction X Y).add

def q : (X ⟶ᵈ Y) →+ Red X Y := (Raw.reduction X Y).q


lemma surj : Surjective (q (X := X) (Y := Y)) := (Raw.reduction X Y).surj

lemma q_zero {f : X ⟶ᵈ Y} :
    q f = 0 ↔ Raw.b f = 0 ∧ Raw.edge f = 0 :=
  (Raw.reduction X Y).zero _

@[no_expose] def rep (f : Red X Y) := (surj f).choose

@[simp] lemma q_rep (f : Red X Y) : q f.rep = f := (surj f).choose_spec

@[no_expose] def b (f : Red X Y) : H Y ⇒ᶜ H X :=
  Raw.b f.rep

@[no_expose] def edge (f : Red X Y) : (H Y).Ext (H X) :=
  Raw.edge f.rep

@[simp] lemma b_q (f : X ⟶ᵈ Y) : (q f).b = Raw.b f := by
  have h : q ((q f).rep - f) = 0 := by simp
  unfold b
  simpa [sub_eq_zero] using (q_zero.mp h).1

@[simp] lemma edge_q (f : X ⟶ᵈ Y) : (q f).edge = Raw.edge f := by
  have e : Raw.b (q f).rep = Raw.b f := b_q f
  unfold edge
  by_cases h : Raw.b f = 0
  · have d : q ((q f).rep - f) = 0 := by simp
    have k := (q_zero.mp d).2
    rwa [Raw.edge_sub (e.trans h) h,sub_eq_zero] at k
  · rw [Raw.edge_non h,Raw.edge_non (e ▸ h)]

@[no_expose] def comp (f : Red X Y) (g : Red Y Z) : Red X Z :=
  q (f.rep ≫ᵈ g.rep)

def id (X : Obj) : Red X X := q X.id

end Red

scoped infixr:80 " ≫ʳ " => Red.comp

namespace Red

@[simp] lemma q_comp (f : X ⟶ᵈ Y) (g : Y ⟶ᵈ Z) :
    q f ≫ʳ q g = q (f ≫ᵈ g) := by
  unfold comp
  refine Eq.trans (b := q (f ≫ᵈ (q g).rep)) ?_ ?_
  · have d : q ((q f).rep - f) = 0 := by simp
    obtain ⟨h,k⟩ := q_zero.mp d
    rw [← sub_eq_zero,← map_sub,← Dia.Hom.sub_post]
    exact q_zero.mpr ⟨by rw [Raw.b_post,h,CM.zero_comp], by rw [Raw.edge_left h,k,map_zero]⟩
  · have d : q ((q g).rep - g) = 0 := by simp
    obtain ⟨h,k⟩ := q_zero.mp d
    rw [← sub_eq_zero,← map_sub,← Dia.Hom.post_sub]
    exact q_zero.mpr ⟨by rw [Raw.b_post,h,CM.comp_zero], by rw [Raw.edge_right _ h,k,map_zero]⟩

lemma assoc (f : Red X Y) (g : Red Y Z) (h : Red Z W) :
    (f ≫ʳ g) ≫ʳ h = f ≫ʳ g ≫ʳ h := by
  rw [← q_rep f, ← q_rep g, ← q_rep h, q_comp,q_comp,q_comp,q_comp,Dia.Hom.post_assoc]

@[simp] lemma id_comp (f : Red X Y) : id _ ≫ʳ f = f := by
  obtain ⟨x,rfl⟩ := surj f; simp [id]

@[simp] lemma comp_id (f : Red X Y) : f ≫ʳ id _ = f := by
  obtain ⟨x,rfl⟩ := surj f; simp [id]

variable (f f' : Red X Y) (g g' : Red Y Z)

@[simp] lemma add_comp : (f+f') ≫ʳ g = f ≫ʳ g + f' ≫ʳ g := by
  rw [← q_rep f, ← q_rep f', ← q_rep g, ← map_add,
    q_comp,q_comp,q_comp,Dia.Hom.add_post,map_add]

@[simp] lemma comp_add : f ≫ʳ (g+g') = f ≫ʳ g + f ≫ʳ g' := by
  rw [← q_rep f, ← q_rep g, ← q_rep g', ← map_add,
    q_comp,q_comp,q_comp,Dia.Hom.post_add,map_add]

def after : Red X Y →+ Red X Z := AddMonoidHom.mk' (· ≫ʳ g) (add_comp · · g)
def before : Red Y Z →+ Red X Z := AddMonoidHom.mk' (f ≫ʳ ·) (comp_add f)

@[simp] lemma zero_comp : (0 : Red X Y) ≫ʳ g = 0 := map_zero g.after
@[simp] lemma neg_comp : (-f) ≫ʳ g = -(f ≫ʳ g) := map_neg g.after _
@[simp] lemma sub_comp : (f-f') ≫ʳ g = f ≫ʳ g - f' ≫ʳ g := map_sub g.after _ _

@[simp] lemma comp_zero : f ≫ʳ (0 : Red Y Z) = 0 := map_zero f.before
@[simp] lemma comp_neg : f ≫ʳ (-g) = -(f ≫ʳ g) := map_neg f.before _
@[simp] lemma comp_sub : f ≫ʳ (g-g') = f ≫ʳ g - f ≫ʳ g' := map_sub f.before _ _

@[simp] lemma b_id (X) : (id X).b = CM.id _ := by simp [id]
@[simp] lemma b_comp : (f ≫ʳ g).b = f.b ⊚ g.b := by
  obtain ⟨x,rfl⟩ := surj f
  obtain ⟨y,rfl⟩ := surj g
  simp
@[simp] lemma b_add : (f+f').b = f.b + f'.b := by
  rw [← q_rep f, ← q_rep f', ← map_add,b_q,b_q,b_q,Raw.b_add]
@[simp] lemma b_zero : (0 : Red X Y).b = 0 :=
  map_zero (AddMonoidHom.mk' b b_add)
@[simp] lemma b_neg : (-f).b = -f.b :=
  map_neg (AddMonoidHom.mk' b b_add) f
@[simp] lemma b_sub : (f-f').b = f.b - f'.b :=
  map_sub (AddMonoidHom.mk' b b_add) f f'

lemma degree (i) : proj X i ⊚ f.b = f.b ⊚ proj Y i :=
  Raw.degree₀ f.rep i

@[simp] lemma edge_zero : (0 : Red X Y).edge = 0 := by
  rw [← map_zero q,edge_q,Raw.edge_zero]

variable {f f' g g'}

lemma detect (h : f.b = 0) (k : f.edge = 0) : f = 0 := by
  rw [← q_rep f]
  exact q_zero.mpr ⟨h,k⟩

lemma edge_degree (h : f.b = 0) (i) :
    (proj X (i-1)).push f.edge = (proj Y i).pull f.edge :=
  Raw.edge_degree (f := f.rep) h i

lemma edge_left (h : f.b = 0) (g : Red Y Z) :
    (f ≫ʳ g).edge = g.b.pull f.edge := by
  rw [comp, edge_q,Raw.edge_left h]
  rfl

lemma edge_right (f : Red X Y) (h : g.b = 0) :
    (f ≫ʳ g).edge = f.b.push g.edge := by
  rw [comp, edge_q,Raw.edge_right _ h]
  rfl

lemma edge_add (h : f.b = 0) (h' : f'.b = 0) :
    (f+f').edge = f.edge + f'.edge := by
  rw [← q_rep f, ← q_rep f', ← map_add,edge_q,edge_q,edge_q]
  exact Raw.edge_add h h'

lemma edge_neg (h : f.b = 0) : (-f).edge = -f.edge := by
  rw [← q_rep f, ← map_neg,edge_q,edge_q]
  exact Raw.edge_neg h

/-- Cone-lifting consequence for reduced arrows. -/
lemma pull_zero {k : Red Z X} (z : k ≫ʳ f = 0)
    (ex : Exact f.b k.b) (ks : Surjective k.b)
    {P : CR} (p : P ⇒ᶜ H Y) (hp : f.b ⊚ p = 0)
    {a : Red W X} (ha : (a ≫ʳ f).b = 0) :
    p.pull (a ≫ʳ f).edge = 0 := by
  obtain ⟨bk,ek⟩ := q_zero.mp (show q (k.rep ≫ᵈ f.rep) = 0 from z)
  rw [comp,b_q] at ha
  rw [comp,edge_q]
  exact Raw.pull_zero (Raw.cone_lift bk ek ex ks p hp) ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Red
