module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SatDefs


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.SharedCat
noncomputable section

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [IsDirectedOrder T] [Category* C]
variable {F G H K : T ⥤ C} {d e : T}

def Sat.motionSetoid (F G : T ⥤ C) : Setoid (Σ d, Sat F G d) where
  r a b := ∃ (d : T) (ha : a.1 ≤ d) (hb : b.1 ≤ d), a.2.relax ha = b.2.relax hb
  iseqv := {
    refl := fun _ => ⟨_, le_rfl, le_rfl, rfl⟩
    symm := fun ⟨_, _, _, h⟩ => ⟨_, _, _, h.symm⟩
    trans := by
      rintro _ _ _ ⟨d, ha, _, ab⟩ ⟨e, _, hc, bc⟩
      obtain ⟨t, hd, he⟩ := directed_of (· ≤ ·) d e
      exact ⟨t, ha.trans hd, hc.trans he,
        (congrArg (·.relax hd) ab).trans (congrArg (·.relax he) bc)⟩
  }

/-- Degreeless hom from F to G. -/
def Motion (F G : T ⥤ C) := Quotient (Sat.motionSetoid F G)

def Sat.motion (f : Sat F G d) : Motion F G := Quotient.mk _ ⟨d, f⟩

lemma Sat.motion_eq (f : Sat F G d) (g : Sat F G e) :
    f.motion = g.motion ↔
    ∃ (t : T) (hf : d ≤ t) (hg : e ≤ t), f.relax hf = g.relax hg :=
  Quotient.eq

@[simp] lemma Sat.relax_motion (f : Sat F G d) (h : d ≤ e) :
    (f.relax h).motion = f.motion :=
  (motion_eq ..).2 ⟨_, le_rfl, h, rfl⟩

namespace Motion

/-- Having a representative in the given degree. -/
def Admits (x : Motion F G) (d : T) : Prop := ∃ f : Sat F G d, f.motion = x

def repr (x : Motion F G) (h : x.Admits d) : Sat F G d := h.choose

@[simp] lemma repr_motion (x : Motion F G) (h : x.Admits d) :
    (x.repr h).motion = x := h.choose_spec

lemma admits_motion (x : Sat F G d) : x.motion.Admits d := ⟨x, rfl⟩

lemma Admits.mono {x : Motion F G} (hx : x.Admits d) (h : d ≤ e) : x.Admits e :=
  ⟨(x.repr hx).relax h, by simp⟩

@[elab_as_elim, induction_eliminator]
lemma inductionOn {motive : Motion F G → Prop} (x : Motion F G)
    (motion : ∀ (d) (f : Sat F G d), motive f.motion) : motive x :=
  Quotient.inductionOn x (fun _ => motion _ _)

lemma exists_admits (x : Motion F G) : ∃ d, x.Admits d :=
  x.inductionOn fun _ f => ⟨_, admits_motion f⟩

@[elab_as_elim]
lemma inductionOn₂ {motive : Motion F G → Motion F G → Prop} (x y : Motion F G)
    (motion : ∀ (d) (f g : Sat F G d), motive f.motion g.motion) : motive x y := by
  obtain ⟨d, hx⟩ := x.exists_admits
  obtain ⟨e, hy⟩ := y.exists_admits
  obtain ⟨t, hd, he⟩ := directed_of (· ≤ ·) d e
  obtain ⟨_, rfl⟩ := hx.mono hd
  obtain ⟨_, rfl⟩ := hy.mono he
  exact motion _ _ _

@[elab_as_elim]
lemma inductionOn₃ {motive : Motion F G → Motion F G → Motion F G → Prop}
    (x y z : Motion F G)
    (motion : ∀ (d) (f g h : Sat F G d), motive f.motion g.motion h.motion) : motive x y z := by
  induction x, y using inductionOn₂ with | motion d f g =>
  induction z with | motion e h =>
  obtain ⟨_, hd, he⟩ := directed_of (· ≤ ·) d e
  simpa using motion _ (f.relax hd) (g.relax hd) (h.relax he)

/-- Define a function by representatives. -/
def lift {α : Sort*} (f : (d : T) → Sat F G d → α)
    (h : ∀ ⦃d e : T⦄ (p : d ≤ e) (x), f e (x.relax p) = f d x) :
    Motion F G → α := Quotient.lift
  (fun a => f _ a.2)
  (by rintro _ _ ⟨_, pa, pb, eq⟩; exact (h pa _).symm.trans ((congrArg (f _) eq).trans (h pb _)))

@[simp] lemma lift_motion {α : Sort*} (f h) (x : Sat F G d) :
    lift (α := α) f h x.motion = f _ x := rfl

def id (F : T ⥤ C) : Motion F F := (Sat.id F).motion

def comp : Motion F G → Motion G H → Motion F H :=
  lift (fun _ f => lift (fun _ g => (f.comp g).motion) (by
    intro _ _ h g
    apply (Sat.motion_eq ..).2
    exact ⟨_, le_rfl, add_le_add_right h _, rfl⟩))
  (by
    intro d _ h f
    funext y
    induction y with | motion _ g =>
    simp only [lift_motion]
    apply (Sat.motion_eq ..).2
    refine ⟨_, le_rfl, add_le_add_left h _, ?_⟩
    ext x y p
    simp only [Sat.relax_app]
    rw [Sat.comp_app' (f.relax h), Sat.relax_app,
        Sat.comp_app f g (add_le_add_right h _) (by rwa [add_assoc])])

lemma motion_id : (Sat.id F).motion = id F := rfl

lemma motion_comp (f : Sat F G d) (g : Sat G H e) :
    (f.comp g).motion = f.motion.comp g.motion := rfl

@[simp] lemma id_comp (x : Motion F G) : (id F).comp x = x := by
  induction x with | motion d f =>
  rw [← motion_id, ← motion_comp]
  apply (Sat.motion_eq ..).2
  refine ⟨d, (zero_add _).le, le_rfl, ?_⟩
  ext x y p
  simp

@[simp] lemma comp_id (x : Motion F G) : x.comp (id G) = x := by
  induction x with | motion d f =>
  rw [← motion_id, ← motion_comp]
  apply (Sat.motion_eq ..).2
  refine ⟨d, (add_zero _).le, le_rfl, ?_⟩
  ext x y p
  simp

lemma comp_assoc (x : Motion F G) (y : Motion G H) (z : Motion H K) :
    (x.comp y).comp z = x.comp (y.comp z) := by
  induction x with | motion d f =>
  induction y with | motion e g =>
  induction z with | motion t h =>
  simp only [← motion_comp]
  apply (Sat.motion_eq ..).2
  refine ⟨_, (add_assoc _ _ _).le, le_rfl, ?_⟩
  ext x y p
  rw [Sat.relax_app, Sat.relax_app]
  rw [Sat.comp_app (f.comp g) h (add_assoc x d e).ge (by simpa [add_assoc] using p)]
  simp

instance : Monoid (Motion F F) where
  one := id F
  mul y x := x.comp y
  one_mul := comp_id
  mul_one := id_comp
  mul_assoc _ _ _ := (comp_assoc ..).symm

lemma comp_eq_mul (x y : Motion F F) : x.comp y = y * x := rfl

@[simp] lemma motion_id' : (Sat.id F).motion = 1 := rfl

@[simp] lemma motion_comp' (f : Sat F F d) (g : Sat F F e) :
    (f.comp g).motion = g.motion * f.motion := rfl

lemma Admits.one : Admits (1 : Motion F F) 0 := admits_motion (Sat.id _)

lemma Admits.comp {x : Motion F G} {y : Motion G H}
    (hx : x.Admits d) (hy : y.Admits e) : (x.comp y).Admits (d + e) :=
  ⟨(x.repr hx).comp (y.repr hy), by rw [motion_comp, repr_motion, repr_motion]⟩

lemma Admits.mul {x y : Motion F F}
    (hx : x.Admits d) (hy : y.Admits e) : (x * y).Admits (d + e) := by
  rw [add_comm]; exact hy.comp hx

variable [Preadditive C]

instance : Zero (Motion F G) := ⟨(0 : Sat F G 0).motion⟩
instance : Neg (Motion F G) := ⟨lift (fun _ f => (-f).motion)
  (fun _ _ h f => Sat.relax_motion (-f) h)⟩

@[simp] lemma motion_zero : (0 : Sat F G d).motion = 0 := by
  change _ = (0 : Sat F G 0).motion
  obtain ⟨_, hd, he⟩ := directed_of (· ≤ ·) d 0
  exact (Sat.motion_eq ..).2 ⟨_, hd, he, rfl⟩

@[simp] lemma motion_neg (f : Sat F G d) : (-f).motion = -f.motion := rfl

lemma exists_add (x y : Motion F G) : ∃ z : Motion F G,
    ∀ d (f g : Sat F G d), f.motion = x → g.motion = y → (f+g).motion = z := by
  induction x, y using inductionOn₂ with | motion d f g =>
  refine ⟨(f+g).motion, ?_⟩
  intro d' f' g' ef eg
  obtain ⟨t,p₁,p₂,h⟩ := (Sat.motion_eq ..).1 ef
  obtain ⟨u,p₃,p₄,k⟩ := (Sat.motion_eq ..).1 eg
  obtain ⟨v,pt,pu⟩ := directed_of (· ≤ ·) t u
  apply (Sat.motion_eq ..).2
  refine ⟨v,p₁.trans pt,p₂.trans pt,?_⟩
  exact congrArg₂ (fun a b => a.relax pt + b.relax pu) h k

instance : Add (Motion F G) := ⟨fun x y => (exists_add x y).choose⟩

@[simp] lemma motion_add (f g : Sat F G d) : (f + g).motion = f.motion + g.motion :=
  (exists_add ..).choose_spec d f g rfl rfl

instance : AddCommGroup (Motion F G) where
  add_assoc := fun x y z => inductionOn₃ x y z fun d f g h => by
    simpa using congrArg Sat.motion (add_assoc f g h)
  add_comm := fun x y => inductionOn₂ x y fun _ f g => by
    simpa using congrArg Sat.motion (add_comm f g)
  zero_add := fun x => inductionOn x fun d f => by
    simpa only [motion_add, motion_zero] using congrArg Sat.motion (zero_add f)
  add_zero := fun x => inductionOn x fun d f => by
    simpa only [motion_add, motion_zero] using congrArg Sat.motion (add_zero f)
  neg_add_cancel := fun x => inductionOn x fun d f => by
    simpa only [motion_add,motion_neg,motion_zero] using congrArg Sat.motion (neg_add_cancel f)
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma add_comp (x y : Motion F G) (z : Motion G H) :
    (x + y).comp z = x.comp z + y.comp z := by
  induction x, y using inductionOn₂ with | motion _ f g =>
  induction z with | motion _ h =>
  simp only [← motion_add, ← motion_comp]
  apply congrArg; ext; simp [Preadditive.add_comp]

lemma comp_add (x : Motion F G) (y z : Motion G H) :
    x.comp (y + z) = x.comp y + x.comp z := by
  induction x with | motion _ f =>
  induction y, z using inductionOn₂ with | motion _ g h =>
  simp only [← motion_add, ← motion_comp]
  apply congrArg; ext; simp [Preadditive.comp_add]

@[simp] lemma zero_comp (x : Motion G H) : (0 : Motion F G).comp x = 0 :=
  (by simpa only [add_zero, left_eq_add] using (add_comp (0 : Motion F G) 0 x))

@[simp] lemma comp_zero (x : Motion F G) : x.comp (0 : Motion G H) = 0 :=
  (by simpa only [add_zero, left_eq_add] using (comp_add x (0 : Motion G H) 0))

instance : Ring (Motion F F) where
  left_distrib _ _ _ := add_comp ..
  right_distrib _ _ _ := comp_add ..
  zero_mul := comp_zero
  mul_zero := zero_comp

@[simps]
def motionHom : Sat F G d →+ Motion F G where
  toFun := Sat.motion
  map_zero' := motion_zero
  map_add' := motion_add

@[simp] lemma motion_sum {ι : Type*} (s : Finset ι) (f : ι → Sat F G d) :
    (∑ i ∈ s, f i).motion = ∑ i ∈ s, (f i).motion :=
  map_sum motionHom f s

@[simp] lemma motion_sub (f g : Sat F G d) : (f - g).motion = f.motion - g.motion :=
  map_sub motionHom f g

@[simp] lemma motion_nsmul (n : ℕ) (f : Sat F G d) :
    (n • f).motion = n • f.motion := map_nsmul motionHom n f

@[simp] lemma motion_zsmul (n : ℤ) (f : Sat F G d) :
    (n • f).motion = n • f.motion := map_zsmul motionHom n f

namespace Admits

lemma zero : Admits (0 : Motion F G) d := ⟨0, motion_zero⟩

variable {x y : Motion F G}

lemma add (hx : x.Admits d) (hy : y.Admits d) : (x + y).Admits d :=
  ⟨x.repr hx + y.repr hy, by simp⟩

lemma neg (hx : x.Admits d) : (-x).Admits d := ⟨-x.repr hx, by simp⟩

lemma sub (hx : x.Admits d) (hy : y.Admits d) : (x - y).Admits d := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma nsmul (hx : x.Admits d) (n : ℕ) : (n • x).Admits d :=
  ⟨n • x.repr hx, by simp⟩

lemma zsmul (hx : x.Admits d) (n : ℤ) : (n • x).Admits d :=
  ⟨n • x.repr hx, by simp⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Motion F G}
    (h : ∀ i ∈ s, (f i).Admits d) : (∑ i ∈ s, f i).Admits d :=
  Finset.sum_induction f (fun x => x.Admits d) (fun _ _ => add) zero h

end Admits
end Motion

namespace Sat

class Monic (F : T ⥤ C) : Prop where
  mono : ∀ ⦃x y⦄ (f : x ⟶ y), Mono (F.map f)

lemma motion_injective [Monic G] :
    Function.Injective (motion : Sat F G d → _) := by
  intro f g eq
  obtain ⟨t, p, _, h⟩ := (motion_eq ..).1 eq
  apply ext'; intro x
  have := Monic.mono (F := G) (homOfLE (add_le_add_right p x))
  rw [← cancel_mono (G.map (homOfLE (add_le_add_right p x))), post, post]
  exact congrArg (fun f => f.app x _ le_rfl) h

@[simp] lemma motion_repr [Monic G] (x : Sat F G d) (h : x.motion.Admits d) :
    x.motion.repr h = x := motion_injective (by simp)

end Sat

end
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
