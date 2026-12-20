module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Shape
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Weave
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Sends

/-!
# Shape wiring

"A ribbon" here just means a family of wires, not additional ribbon
structure on a category. Tensor product by graded assembly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

def Ribbon (X Y : Shape c) :=
  (a : c.g.G) → Wire (c.g.R a) (X.Slot a) (Y.Slot a)

namespace Ribbon

def mk (u : (a : c.g.G) → Wire (c.g.R a) (X.Slot a) (Y.Slot a)) : Ribbon X Y := u

@[ext] lemma ext {u v : Ribbon X Y} (h : ∀ a, u a = v a) : u = v :=
  congrArg mk (funext h)

instance : AddCommGroup (Ribbon X Y) :=
  inferInstanceAs (AddCommGroup ((a : c.g.G) → Wire (c.g.R a) (X.Slot a) (Y.Slot a)))

def comp (u : Ribbon Y Z) (v : Ribbon X Y) : Ribbon X Z :=
  mk fun a => u a * v a

def unit (X : Shape c) : Ribbon X X := mk fun _ => 1

def scal (X : Shape c) (q : ℚ) : Ribbon X X := mk fun _ => q • 1

def cast (h : X = Y) : Ribbon X Y :=
  mk fun a => Wire.fwd _ (Shape.castSlot h a)

lemma cast_rfl : cast (rfl : X = X) = unit X := ext fun _ => Wire.fwd_id

lemma comp_apply (u : Ribbon Y Z) (v : Ribbon X Y) (a) : comp u v a = u a * v a := rfl

lemma unit_apply (X : Shape c) (a) : unit X a = 1 := rfl
lemma zero_apply (a) : (0 : Ribbon X Y) a = 0 := rfl
lemma add_apply (u v : Ribbon X Y) (a) : (u + v) a = u a + v a := rfl
lemma cast_apply (h : X = Y) (a) : cast h a = Wire.fwd _ (Shape.castSlot h a) := rfl
lemma scal_apply (X : Shape c) (q : ℚ) (a) : scal X q a = q • 1 := rfl

lemma unit_comp (u : Ribbon X Y) : comp (unit Y) u = u := ext fun _ => Matrix.one_mul _
lemma comp_unit (u : Ribbon X Y) : comp u (unit X) = u := ext fun _ => Matrix.mul_one _

variable {X' Y' Z' : Shape c}

open Wire

def tensor (u : Ribbon X X') (v : Ribbon Y Y') : Ribbon (X*Y) (X'*Y') :=
  mk fun d => (exists_sections (X.divides Y d) (X'.divides Y' d)
    (fun p => Wire.tensor (c.g.zip p.2) (u _) (v _))).choose

lemma sec (u : Ribbon X X') (v : Ribbon Y Y') (p : a*b=d) :
    Section (X.cat Y p) (X'.cat Y' p) (Wire.tensor (c.g.zip p) (u a) (v b)) (tensor u v d) :=
  (exists_sections (X.divides Y d) (X'.divides Y' d)
    (fun p => Wire.tensor (c.g.zip p.2) (u _) (v _))).choose_spec ⟨(a,b),p⟩

lemma tensor_eq (u : Ribbon X X') (v : Ribbon Y Y') (w : Ribbon (X*Y) (X'*Y'))
    (h : ∀ a b d (p : a*b=d),
      Section (X.cat Y p) (X'.cat Y' p) (Wire.tensor (c.g.zip p) (u a) (v b)) (w d)) :
    tensor u v = w :=
  ext fun d => eq_of_cover (X.divides Y d) _ _ (fun p =>
    (sec u v p.2).col.trans (h _ _ _ p.2).col.symm)

lemma tensor_unit (X Y : Shape c) : tensor (unit X) (unit Y) = unit (X*Y) := by
  apply tensor_eq
  intro a b d p
  simp only [unit_apply,tensor_id]
  exact Section.one

lemma tensor_add (u : Ribbon X X') (v w : Ribbon Y Y') :
    tensor u (v+w) = tensor u v + tensor u w := by
  apply tensor_eq
  intro a b d p
  have e : Wire.tensor (c.g.zip p) (u a) ((v+w) b) =
      Wire.tensor (c.g.zip p) (u a) (v b) + Wire.tensor (c.g.zip p) (u a) (w b) := by
    ext j i : 1
    simp [add_apply,tensor_apply]
  rw [e]
  exact (sec u v p).add (sec u w p)

lemma tensor_comp (u : Ribbon X Y) (v : Ribbon Y Z)
    (u' : Ribbon X' Y') (v' : Ribbon Y' Z') :
    tensor (comp v u) (comp v' u') = comp (tensor v v') (tensor u u') := by
  apply tensor_eq
  intro a b d p
  simp only [comp_apply,tensor_mul]
  exact (sec v v' p).mul (sec u u' p)

lemma tensor_entry (u : Ribbon X X') (v : Ribbon Y Y') (p : a*b=d)
    (i j i' j') :
    tensor u v d (X'.cat Y' p (i',j')) (X.cat Y p (i,j)) =
      Wire.pair (c.g.zip p) (u a i' i) (v b j' j) := by
  rw [(sec u v p).column, fwd_mul_at _ (X'.cat_inj Y' p),tensor_apply]

lemma cast_sq {u : Ribbon X X'} {v : Ribbon Y Y'} (p : X = Y) (q : X' = Y')
    (e : ∀ a j i, u a ((Shape.castSlot q a).symm j) ((Shape.castSlot p a).symm i) = v a j i) :
    comp (cast q) u = comp v (cast p) := by
  subst Y Y'
  rw [cast_rfl,cast_rfl,unit_comp,comp_unit]
  exact ext fun a => Matrix.ext (e a)

lemma tensor_one (u : Ribbon X Y) :
    comp (cast (mul_one Y)) (tensor u (unit 1)) = comp u (cast (mul_one X)) := by
  apply cast_sq
  intro a j i
  rw [← ((Equiv.eq_symm_apply _).mpr (X.cast_cat_one i)),
    ← ((Equiv.eq_symm_apply _).mpr (Y.cast_cat_one j)),tensor_entry,unit_apply,
    Matrix.one_apply_eq,c.g.pair_right]

lemma one_tensor (u : Ribbon X Y) :
    comp (cast (one_mul Y)) (tensor (unit 1) u) = comp u (cast (one_mul X)) := by
  apply cast_sq
  intro a j i
  rw [← ((Equiv.eq_symm_apply _).mpr (X.cast_one_cat i)),
    ← ((Equiv.eq_symm_apply _).mpr (Y.cast_one_cat j)),tensor_entry,unit_apply,
    Matrix.one_apply_eq,c.g.pair_left]

lemma sec_assoc (X Y Z : Shape c)
    {e f g : c.g.G} (p : a*b=e) (q : e*d=g) (r : b*d=f) (s : a*f=g) :
    Section
      (fun i => (X*Y).cat Z q (Prod.map (X.cat Y p) id i))
      (fun j => X.cat (Y*Z) s (Prod.map id (Y.cat Z r) j))
      (fwd (c.g.R g) (Equiv.prodAssoc ..))
      (cast (mul_assoc X Y Z) g) :=
  section_fwd _ (Shape.castSlot (mul_assoc X Y Z) g)
    fun _ => X.cast_cat_assoc Y Z p q r s _ _ _

lemma tensor_assoc (u : Ribbon X X') (v : Ribbon Y Y') (w : Ribbon Z Z') :
    comp (cast (mul_assoc X' Y' Z')) (tensor (tensor u v) w) =
      comp (tensor u (tensor v w)) (cast (mul_assoc X Y Z)) := by
  apply ext
  intro g
  ext j k : 1
  obtain ⟨e,d,q,x,h,rfl⟩ := (X*Y).cat_cover Z k
  obtain ⟨a,b,p,i,t,rfl⟩ := X.cat_cover Y x
  have r : b*d=b*d := rfl
  have s : a*(b*d)=g := by rw [← mul_assoc,p,q]
  have lhs := (sec_assoc X' Y' Z' p q r s).mul
    (((sec u v p).tensor (c.g.zip q) (Section.refl (w d))).trans (sec _ w q))
  have rhs := (((Section.refl (u a)).tensor (c.g.zip s) (sec v w r)).trans
    (sec u _ s)).mul (sec_assoc X Y Z p q r s)
  have link : Section (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
      (Wire.tensor (c.g.zip q) (Wire.tensor (c.g.zip p) (u a) (v b)) (w d))
      (Wire.tensor (c.g.zip s) (u a) (Wire.tensor (c.g.zip r) (v b) (w d))) :=
    (section_equiv ..).mpr (fun _ _ => (c.g.pair_assoc p q r s _ _ _).symm)
  rw [link.col] at rhs
  exact lhs.test rhs ((i,t),h) j

lemma tensor_sends {u : Ribbon X X'} {v : Ribbon Y Y'} (p : a*b=d)
    {i j i' j' x y} (h : Sends (u a) i i' x) (k : Sends (v b) j j' y) :
    Sends (tensor u v d) (X.cat Y p (i,j)) (X'.cat Y' p (i',j'))
      (Wire.pair (c.g.zip p) x y) :=
  (sec u v p).sends (h.tensor _ k)

end Ribbon
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
