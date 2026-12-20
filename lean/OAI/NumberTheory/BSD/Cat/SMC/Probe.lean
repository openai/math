module
public import OAI.NumberTheory.BSD.Cat.SMC.Sq

/-!
# Probes of a symmetric monoidal category

Points, an arithmetic device for proving tensor identities. These form an
additive group and can be tensored. A probe is a system of such points; it
`Separates` if pure tensors suffice to test equality of linear computations on
points. Existence will be proved using coherence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cat.SMC
open Obj

universe u v

/-- A symmetric lax monoidal functor to abelian groups. -/
structure Probe (C : SMC.{u,v}) [C.Tensor] where
  Pt : C.Obj → Type (max u v)
  [group (X) : AddCommGroup (Pt X)]
  act {X Y} (f : X ⟶ˢ Y) : Pt X → Pt Y
  tens {X Y} : Pt X → Pt Y → Pt (X ⊗ˢ Y)
  unit : Pt C.unit
  act_id {X} (x : Pt X) : act X.id x = x
  act_comp {X Y Z} (g : Y ⟶ˢ Z) (f : X ⟶ˢ Y) (x : Pt X) :
    act (g ∘ˢ f) x = act g (act f x)
  act_add {X Y} (f : X ⟶ˢ Y) (x x' : Pt X) :
    act f (x + x') = act f x + act f x'
  add_tens {X Y} (x x' : Pt X) (y : Pt Y) :
    tens (x + x') y = tens x y + tens x' y
  tens_add {X Y} (x : Pt X) (y y' : Pt Y) :
    tens x (y + y') = tens x y + tens x y'
  act_tens {X X' Y Y'} (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') (x : Pt X) (y : Pt Y) :
    act (f ⊗ʰ g) (tens x y) = tens (act f x) (act g y)
  act_assoc {X Y Z} (x : Pt X) (y : Pt Y) (z : Pt Z) :
    act (X.assoc Y Z).hom (tens (tens x y) z) = tens x (tens y z)
  act_braid {X Y} (x : Pt X) (y : Pt Y) :
    act (X.braid Y).hom (tens x y) = tens y x
  act_unitLeft {X} (x : Pt X) :
    act X.unitLeft.hom (tens unit x) = x
  act_unitRight {X} (x : Pt X) :
    act X.unitRight.hom (tens x unit) = x

namespace Probe

attribute [instance] group
attribute [simp] act_id act_comp act_add add_tens tens_add
  act_tens act_assoc act_braid act_unitLeft act_unitRight

variable {C : SMC} [C.Tensor] (P : Probe C)
variable {W X Y Z : C.Obj}

/-- Functions on points with a linear occurrence of their input in the
tensor calculus, using any points for constants. -/
inductive Linear : (P.Pt X → P.Pt Y) → Prop
  | raw {Z : C.Obj} (f : Z ⊗ˢ X ⟶ˢ Y) (z : P.Pt Z) :
    Linear (fun x => P.act f (P.tens z x))
  | zero : Linear (fun _ => 0)
  | add {g h} : Linear g → Linear h → Linear (fun x => g x + h x)
  | neg {g} : Linear g → Linear (fun x => -g x)

class Separates : Prop where
  faithful {X Y : C.Obj} {f g : X ⟶ˢ Y} :
    (∀ x, P.act f x = P.act g x) → f = g
  ext_tens {X Y Z : C.Obj} {f g : P.Pt (X ⊗ˢ Y) → P.Pt Z} :
    P.Linear f → P.Linear g →
    (∀ x y, f (P.tens x y) = g (P.tens x y)) → ∀ t, f t = g t
  ext_unit {X : C.Obj} {f g : P.Pt C.unit → P.Pt X} :
    P.Linear f → P.Linear g →
    f P.unit = g P.unit → ∀ t, f t = g t

export Separates (faithful ext_tens ext_unit)

@[simp] theorem act_inv_hom (e : X ≅ˢ Y) (x : P.Pt X) :
    P.act e.inv (P.act e.hom x) = x := by rw [← act_comp, e.inv_hom, act_id]

@[simp] theorem act_hom_inv (e : X ≅ˢ Y) (y : P.Pt Y) :
    P.act e.hom (P.act e.inv y) = y := by rw [← act_comp, e.hom_inv, act_id]

theorem act_inv_of (e : X ≅ˢ Y) {x : P.Pt X} {y : P.Pt Y}
    (h : P.act e.hom x = y) : P.act e.inv y = x := h ▸ P.act_inv_hom e x

def actHom (f : X ⟶ˢ Y) : P.Pt X →+ P.Pt Y :=
  AddMonoidHom.mk' _ (P.act_add f)

def tensLeft (x : P.Pt X) (Y : C.Obj) : P.Pt Y →+ P.Pt (X ⊗ˢ Y) :=
  AddMonoidHom.mk' _ (P.tens_add x)

def tensRight (y : P.Pt Y) (X : C.Obj) : P.Pt X →+ P.Pt (X ⊗ˢ Y) :=
  AddMonoidHom.mk' (fun x => P.tens x y) (fun x x' => P.add_tens x x' y)

@[simp] theorem actHom_apply (f : X ⟶ˢ Y) (x : P.Pt X) :
    P.actHom f x = P.act f x := rfl
@[simp] theorem tensLeft_apply (x : P.Pt X) (y : P.Pt Y) :
    P.tensLeft x Y y = P.tens x y := rfl
@[simp] theorem tensRight_apply (y : P.Pt Y) (x : P.Pt X) :
    P.tensRight y X x = P.tens x y := rfl

@[simp] theorem act_zero (f : X ⟶ˢ Y) :
    P.act f (0 : P.Pt X) = 0 := map_zero (P.actHom f)

@[simp] theorem act_neg (f : X ⟶ˢ Y) (a : P.Pt X) :
    P.act f (-a) = -P.act f a := map_neg (P.actHom f) a

@[simp] theorem act_sub (f : X ⟶ˢ Y) (a b : P.Pt X) :
    P.act f (a - b) = P.act f a - P.act f b := map_sub (P.actHom f) a b

@[simp] theorem act_sum (f : X ⟶ˢ Y)
    {ι : Type*} (s : Finset ι) (a : ι → P.Pt X) :
    P.act f (∑ i ∈ s, a i) = ∑ i ∈ s, P.act f (a i) :=
  map_sum (P.actHom f) a s

@[simp] theorem tens_zero (x : P.Pt Y) :
    P.tens x (0 : P.Pt X) = 0 := map_zero (P.tensLeft x X)

@[simp] theorem tens_neg (x : P.Pt Y) (a : P.Pt X) :
    P.tens x (-a) = -P.tens x a := map_neg (P.tensLeft x X) a

@[simp] theorem tens_sub (x : P.Pt Y) (a b : P.Pt X) :
    P.tens x (a - b) = P.tens x a - P.tens x b := map_sub (P.tensLeft x X) a b

@[simp] theorem tens_sum (x : P.Pt Y)
    {ι : Type*} (s : Finset ι) (a : ι → P.Pt X) :
    P.tens x (∑ i ∈ s, a i) = ∑ i ∈ s, P.tens x (a i) :=
  map_sum (P.tensLeft x X) a s

@[simp] theorem zero_tens (y : P.Pt Y) :
    P.tens (0 : P.Pt X) y = 0 := map_zero (P.tensRight y X)

@[simp] theorem neg_tens (y : P.Pt Y) (a : P.Pt X) :
    P.tens (-a) y = -P.tens a y := map_neg (P.tensRight y X) a

@[simp] theorem sub_tens (y : P.Pt Y) (a b : P.Pt X) :
    P.tens (a - b) y = P.tens a y - P.tens b y := map_sub (P.tensRight y X) a b

@[simp] theorem sum_tens (y : P.Pt Y)
    {ι : Type*} (s : Finset ι) (a : ι → P.Pt X) :
    P.tens (∑ i ∈ s, a i) y = ∑ i ∈ s, P.tens (a i) y :=
  map_sum (P.tensRight y X) a s

@[simp] theorem act_assoc_inv (x : P.Pt X) (y : P.Pt Y) (z : P.Pt Z) :
    P.act (X.assoc Y Z).inv (P.tens x (P.tens y z)) = P.tens (P.tens x y) z :=
  P.act_inv_of _ (P.act_assoc x y z)

@[simp] theorem act_braid_inv (y : P.Pt Y) (x : P.Pt X) :
    P.act (X.braid Y).inv (P.tens y x) = P.tens x y :=
  P.act_inv_of _ (P.act_braid x y)

@[simp] theorem act_unitLeft_inv (x : P.Pt X) :
    P.act X.unitLeft.inv x = P.tens P.unit x :=
  P.act_inv_of _ (P.act_unitLeft x)

@[simp] theorem act_unitRight_inv (x : P.Pt X) :
    P.act X.unitRight.inv x = P.tens x P.unit :=
  P.act_inv_of _ (P.act_unitRight x)

namespace Linear

variable {P}

theorem congr {f g : P.Pt X → P.Pt Y} (hf : P.Linear f)
    (h : ∀ x, f x = g x) : P.Linear g := funext h ▸ hf

theorem map_add {f : P.Pt X → P.Pt Y} (h : P.Linear f) (x x' : P.Pt X) :
    f (x + x') = f x + f x' := by
  induction h with
  | raw => simp
  | zero => simp
  | add _ _ ih jh => dsimp only; rw [ih,jh, add_add_add_comm]
  | neg _ ih => dsimp only; rw [ih, neg_add]

theorem sub {f g : P.Pt X → P.Pt Y} (hf : P.Linear f) (hg : P.Linear g) :
    P.Linear (fun x => f x - g x) :=
  (hf.add hg.neg).congr (fun _ => (sub_eq_add_neg ..).symm)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → P.Pt X → P.Pt Y}
    (hf : ∀ i ∈ s, P.Linear (f i)) : P.Linear (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (X := X) (Y := Y) (P := P))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem act_post {f : P.Pt X → P.Pt Y} (hf : P.Linear f) (g : Y ⟶ˢ Z) :
    P.Linear (fun x => P.act g (f x)) := by
  induction hf with
  | raw h z =>
    exact (raw (g ∘ˢ h) z).congr (fun _ => P.act_comp ..)
  | zero => exact zero.congr (fun _ => (P.act_zero _).symm)
  | add _ _ ih jh => exact (ih.add jh).congr (fun _ => (P.act_add ..).symm)
  | neg _ ih => exact ih.neg.congr (fun _ => (P.act_neg ..).symm)

theorem tens_left {f : P.Pt X → P.Pt Y} (hf : P.Linear f) (z : P.Pt Z) :
    P.Linear (fun x => P.tens z (f x)) := by
  induction hf with
  | @raw U h u =>
    exact (raw (Z.id ⊗ʰ h ∘ˢ (Z.assoc U X).hom) (P.tens z u)).congr (fun x => by simp)
  | zero => exact zero.congr (fun _ => (P.tens_zero _).symm)
  | add _ _ ih jh => exact (ih.add jh).congr (fun _ => (P.tens_add ..).symm)
  | neg _ ih => exact ih.neg.congr (fun _ => (P.tens_neg ..).symm)

theorem tens_right {f : P.Pt X → P.Pt Y} (hf : P.Linear f) (z : P.Pt Z) :
    P.Linear (fun x => P.tens (f x) z) :=
  ((hf.tens_left z).act_post (Z.braid Y).hom).congr (fun _ => P.act_braid ..)

theorem comp {f : P.Pt X → P.Pt Y} {g : P.Pt Y → P.Pt Z}
    (hg : P.Linear g) (hf : P.Linear f) : P.Linear (fun x => g (f x)) := by
  induction hg with
  | raw h u => exact (hf.tens_left u).act_post h
  | zero => exact .zero
  | add _ _ ih jh => exact ih.add jh
  | neg _ ih => exact ih.neg

theorem id : P.Linear (fun x : P.Pt X => x) :=
  (raw X.unitLeft.hom P.unit).congr P.act_unitLeft

theorem act (f : X ⟶ˢ Y) : P.Linear (P.act f) := id.act_post f

end Linear

variable {α : Type*} {β : Type*}

/-- Families of test inputs. -/
def Spans (x : α → P.Pt X) : Prop :=
  ∀ ⦃Y : C.Obj⦄ ⦃f g : P.Pt X → P.Pt Y⦄,
    P.Linear f → P.Linear g → (∀ i, f (x i) = g (x i)) → ∀ t, f t = g t

theorem test [P.Separates] {f g : X ⟶ˢ Y} {x : α → P.Pt X} (hx : P.Spans x)
    (h : ∀ i, P.act f (x i) = P.act g (x i)) : f = g :=
  faithful (P := P) (hx (.act f) (.act g) h)

namespace Spans

variable {P}

theorem mono {x : α → P.Pt X} {x' : β → P.Pt X} (hx : P.Spans x)
    (h : ∀ i, ∃ j, x i = x' j) : P.Spans x' := by
  intro Y f g hf hg h'
  exact hx hf hg fun i => by obtain ⟨j,hj⟩ := h i; rw [hj]; exact h' j

theorem iso {x : α → P.Pt X} (e : X ≅ˢ Y) (hx : P.Spans x) :
    P.Spans (fun i => P.act e.hom (x i)) := by
  intro Z f g hf hg h t
  rw [← P.act_hom_inv e t]
  exact hx (hf.comp (.act e.hom)) (hg.comp (.act e.hom)) h _

theorem all : P.Spans (fun x : P.Pt X => x) := by
  intro _ _ _ _ _; exact id

variable [P.Separates]

theorem unit : P.Spans (fun _ : Unit => P.unit) := by
  intro _ _ _ hf hg h
  exact ext_unit hf hg (h ())

theorem tens {x : α → P.Pt X} {y : β → P.Pt Y} (hx : P.Spans x) (hy : P.Spans y) :
    P.Spans (fun z : α × β => P.tens (x z.1) (y z.2)) := by
  intro Z f g hf hg h
  apply ext_tens hf hg
  intro a b
  exact hx (hf.comp (.tens_right .id b)) (hg.comp (.tens_right .id b))
    (fun i => hy (hf.comp (.tens_left .id (x i))) (hg.comp (.tens_left .id (x i)))
      (fun j => h (i,j)) b) a

end Spans

variable {n : ℕ} {ι : Type*} [Finite ι]

def fold : {n : ℕ} → {X : Fin n → C.Obj} → (∀ i, P.Pt (X i)) → P.Pt (Obj.fold X)
  | 0, _, _ => P.unit
  | _+1, _, x => P.tens (x 0) (fold fun i => x i.succ)

def pack {X : Fin n → C.Obj} (x : ∀ i, P.Pt (X i)) : P.Pt (Obj.pack X) :=
  P.act (packFoldIso X).hom (P.fold x)

def tensor {X : ι → C.Obj} (x : ∀ i, P.Pt (X i)) : P.Pt (Obj.tensor X) :=
  P.pack (fun i => x (enumFin ι i))

@[simp] theorem act_packFoldIso {X : Fin n → C.Obj} (x : ∀ i, P.Pt (X i)) :
    P.act (packFoldIso X).hom (P.fold x) = P.pack x := rfl

@[simp] theorem act_packFoldIso_inv {X : Fin n → C.Obj} (x : ∀ i, P.Pt (X i)) :
    P.act (packFoldIso X).inv (P.pack x) = P.fold x :=
  P.act_inv_of _ (P.act_packFoldIso x)

@[simp] theorem act_packZero {X : Fin 0 → C.Obj} (x : ∀ i, P.Pt (X i)) :
    P.act (packZero X).hom (P.pack x) = P.unit :=
  (P.act_packFoldIso_inv x).trans (by rw [fold])

@[simp] theorem act_packZero_inv (X : Fin 0 → C.Obj) :
    P.act (packZero X).inv P.unit = P.pack (fun i => Fin.elim0 i) :=
  P.act_inv_of _ (P.act_packZero _)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem act_packSucc {X : Fin (n+1) → C.Obj} (x : ∀ i, P.Pt (X i)) :
    P.act (packSucc X).hom (P.pack x) = P.tens (x 0) (P.pack fun i => x i.succ) := by
  change P.act ((X 0).id ⊗ʰ (packFoldIso fun i => X i.succ).hom ∘ˢ (packFoldIso X).inv) _ = _
  have h : P.act (Y := X 0 ⊗ˢ Obj.fold (fun i => X i.succ)) (packFoldIso X).inv (P.pack x)
      = P.tens (x 0) (P.fold (fun i => x i.succ)) :=
    (P.act_packFoldIso_inv x).trans (by rw [fold])
  rw [act_comp,h]
  exact (P.act_tens _ _ _ _).trans (by rw [act_id, act_packFoldIso])

@[simp] theorem act_packSucc_inv (X : Fin (n+1) → C.Obj)
    (x : P.Pt (X 0)) (y : ∀ i : Fin n, P.Pt (X i.succ)) :
    P.act (packSucc X).inv (P.tens x (P.pack y)) = P.pack (Fin.cons x y) := by
  apply P.act_inv_of
  simp

@[simp] theorem act_fold {X Y : Fin n → C.Obj}
    (f : ∀ i, X i ⟶ˢ Y i) (x : ∀ i, P.Pt (X i)) :
    P.act (Hom.fold f) (P.fold x) = P.fold (fun i => P.act (f i) (x i)) := by
  induction n with
  | zero =>
    rw [Hom.fold_zero, fold, fold]
    exact P.act_id _
  | succ n ih =>
    rw [Hom.fold_succ, fold, fold]
    exact (P.act_tens _ _ _ _).trans (by rw [ih])

@[simp] theorem act_pack {X Y : Fin n → C.Obj}
    (f : ∀ i, X i ⟶ˢ Y i) (x : ∀ i, P.Pt (X i)) :
    P.act (Hom.pack f) (P.pack x) = P.pack (fun i => P.act (f i) (x i)) := by
  simp [Hom.pack]

@[simp] theorem act_tensor {X Y : ι → C.Obj}
    (f : ∀ i, X i ⟶ˢ Y i) (x : ∀ i, P.Pt (X i)) :
    P.act (Hom.tensor f) (P.tensor x) = P.tensor (fun i => P.act (f i) (x i)) :=
  P.act_pack (fun i => f (enumFin ι i)) _

namespace Spans

variable {P} [P.Separates]

theorem fold {X : Fin n → C.Obj} {I : Fin n → Type*} {x : ∀ i, I i → P.Pt (X i)}
    (hx : ∀ i, P.Spans (x i)) :
    P.Spans (fun z : ∀ i, I i => P.fold (fun i => x i (z i))) := by
  induction n with
  | zero =>
    refine unit.mono (fun _ => ⟨fun i => Fin.elim0 i, ?_⟩)
    rw [Probe.fold]
  | succ n ih =>
    refine ((hx 0).tens (ih (x := fun i => x i.succ) (fun i => hx i.succ))).mono
      (fun z => ⟨Fin.cons z.1 z.2, ?_⟩)
    conv => rhs; rw [Probe.fold]
    simp

theorem pack {X : Fin n → C.Obj} {I : Fin n → Type*} {x : ∀ i, I i → P.Pt (X i)}
    (hx : ∀ i, P.Spans (x i)) :
    P.Spans (fun z : ∀ i, I i => P.pack (fun i => x i (z i))) :=
  (fold hx).iso (packFoldIso X)

theorem tensor {X : ι → C.Obj} {I : ι → Type*} {x : ∀ i, I i → P.Pt (X i)}
    (hx : ∀ i, P.Spans (x i)) :
    P.Spans (fun z : ∀ i, I i => P.tensor (fun i => x i (z i))) := by
  refine (pack (x := fun i => x (enumFin ι i)) (fun i => hx (enumFin ι i))).mono ?_
  intro z
  obtain ⟨z, rfl⟩ := ((enumFin ι).symm.piCongrLeft' I).surjective z
  exact ⟨z, rfl⟩

end Spans

example [P.Separates] (Y : ι → C.Obj) :
    Hom.tensor (fun i => (X.braid (Y i)).hom) =
    Hom.tensor (fun i => ((Y i).braid X).inv) := by
  refine P.test (.tensor fun _ => .tens .all .all) ?_
  intro x
  simp

end Probe
end OAI.NumberTheory.BSD.Cat.SMC
