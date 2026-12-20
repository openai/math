module
public import OAI.NumberTheory.BSD.Cat.Exact
public import OAI.NumberTheory.BSD.Cat.NaryBasic
public import OAI.NumberTheory.BSD.Cat.SMC.Generics

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open BSD.Cat Obj
variable {C : Stage} [C.Tensor]

instance : C.smc.Preadd where
  group X Y := inferInstanceAs (AddCommGroup (Obj.Hom X Y))
  comp_add := Hom.comp_add
  add_comp := Hom.add_comp
  tens_add := Hom.tens_add
  add_tens := Hom.add_tens

def probe (C : Stage) [C.Tensor] : C.smc.Probe :=
  C.smc.exists_regular_probe.choose

instance : C.probe.Regular := C.smc.exists_regular_probe.choose_spec

namespace Obj
variable {X X' Y Y' Z : C.Obj}

/-- Tensor probe points, distinct from stage elements. They model the additive
tensor calculus. Arrows equal if tested on a spanning family of these.
Typical such family: all pure tensors. -/
def TPt (X : C.Obj) : Type 2 := C.probe.Pt X

instance (X : C.Obj) : AddCommGroup X.TPt := C.probe.group X

/-- Action on tensor points. -/
def Hom.pt (f : X ⟶ₒ Y) (x : X.TPt) : Y.TPt := C.probe.act f x

def TPt.unit : C.unit.TPt := C.probe.unit
def TPt.tens (x : X.TPt) (y : Y.TPt) : (X ⊗ₒ Y).TPt := C.probe.tens x y

scoped infixr:72 " ⊗ᵖ " => TPt.tens

theorem Hom.pt_ext {f g : X ⟶ₒ Y} (h : ∀ x, f.pt x = g.pt x) : f = g :=
  SMC.Probe.faithful (P := C.probe) h

@[simp] theorem id_pt (x : X.TPt) : X.id.pt x = x := C.probe.act_id x

@[simp] theorem Hom.comp_pt (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) (x : X.TPt) :
    (g ∘ₒ f).pt x = g.pt (f.pt x) := C.probe.act_comp g f x

@[simp] theorem Iso.trans_pt (e : X ≅ₒ Y) (f : Y ≅ₒ Z) (x : X.TPt) :
    (e.trans f).hom.pt x = f.hom.pt (e.hom.pt x) := Hom.comp_pt f.hom e.hom x

@[simp] theorem Iso.symm_pt_pt (e : X ≅ₒ Y) (x : X.TPt) :
    e.symm.hom.pt (e.hom.pt x) = x := C.probe.act_inv_hom e.toSMC x

@[simp] theorem Iso.pt_symm_pt (e : X ≅ₒ Y) (y : Y.TPt) :
    e.hom.pt (e.symm.hom.pt y) = y := C.probe.act_hom_inv e.toSMC y

theorem Iso.symm_pt_of (e : X ≅ₒ Y) {x : X.TPt} {y : Y.TPt} (h : e.hom.pt x = y) :
    e.symm.hom.pt y = x := h ▸ e.symm_pt_pt x

@[simp] theorem Hom.tens_pt (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (x : X.TPt) (y : Y.TPt) :
    (f ⊗ₕ g).pt (x ⊗ᵖ y) = f.pt x ⊗ᵖ g.pt y := C.probe.act_tens f g x y

@[simp] theorem assoc_pt (x : X.TPt) (y : Y.TPt) (z : Z.TPt) :
    (assoc X Y Z).hom.pt ((x ⊗ᵖ y) ⊗ᵖ z) = x ⊗ᵖ y ⊗ᵖ z :=
  C.probe.act_assoc x y z

@[simp] theorem assoc_symm_pt (x : X.TPt) (y : Y.TPt) (z : Z.TPt) :
    (assoc X Y Z).symm.hom.pt (x ⊗ᵖ y ⊗ᵖ z) = (x ⊗ᵖ y) ⊗ᵖ z :=
  Iso.symm_pt_of _ (assoc_pt x y z)

@[simp] theorem braid_pt (x : X.TPt) (y : Y.TPt) :
    (braid X Y).hom.pt (x ⊗ᵖ y) = y ⊗ᵖ x :=
  C.probe.act_braid x y

@[simp] theorem braid_symm_pt (x : X.TPt) (y : Y.TPt) :
    (braid X Y).symm.hom.pt (y ⊗ᵖ x) = x ⊗ᵖ y :=
  Iso.symm_pt_of _ (braid_pt x y)

@[simp] theorem unitLeft_pt (x : X.TPt) :
    (unitLeft X).hom.pt (TPt.unit ⊗ᵖ x) = x :=
  C.probe.act_unitLeft x

@[simp] theorem unitLeft_symm_pt (x : X.TPt) :
    (unitLeft X).symm.hom.pt x = TPt.unit ⊗ᵖ x :=
  Iso.symm_pt_of _ (unitLeft_pt x)

@[simp] theorem unitRight_pt (x : X.TPt) :
    (unitRight X).hom.pt (x ⊗ᵖ TPt.unit) = x :=
  C.probe.act_unitRight x

@[simp] theorem unitRight_symm_pt (x : X.TPt) :
    (unitRight X).symm.hom.pt x = x ⊗ᵖ TPt.unit :=
  Iso.symm_pt_of _ (unitRight_pt x)

def Hom.ptHom (f : X ⟶ₒ Y) :
    X.TPt →+ Y.TPt :=
  C.probe.actHom f

@[simp] theorem Hom.ptHom_apply (f : X ⟶ₒ Y) (a : X.TPt) :
    Hom.ptHom f a = f.pt a := rfl

@[simp] theorem Hom.pt_zero (f : X ⟶ₒ Y) :
    f.pt (0 : X.TPt) = 0 :=
  map_zero (Hom.ptHom f)

@[simp] theorem Hom.pt_neg (f : X ⟶ₒ Y) (a : X.TPt) :
    f.pt (-a) = -(f.pt a) :=
  map_neg (Hom.ptHom f) a

@[simp] theorem Hom.pt_add (f : X ⟶ₒ Y) (a b : X.TPt) :
    f.pt (a + b) = f.pt a + f.pt b :=
  map_add (Hom.ptHom f) a b

@[simp] theorem Hom.pt_sub (f : X ⟶ₒ Y) (a b : X.TPt) :
    f.pt (a - b) = f.pt a - f.pt b :=
  map_sub (Hom.ptHom f) a b

@[simp] theorem Hom.pt_sum (f : X ⟶ₒ Y)
    {ι : Type*} (s : Finset ι) (a : ι → X.TPt) :
    f.pt (∑ i ∈ s, a i) = ∑ i ∈ s, f.pt (a i) :=
  map_sum (Hom.ptHom f) a s

def Hom.ptOn (x : X.TPt) (Y : C.Obj) :
    (X ⟶ₒ Y) →+ Y.TPt :=
  C.probe.actOn x Y

@[simp] theorem Hom.ptOn_apply (x : X.TPt) (a : X ⟶ₒ Y) :
    Hom.ptOn x Y a = Hom.pt a x := rfl

@[simp] theorem Hom.zero_pt (x : X.TPt) :
    Hom.pt (0 : X ⟶ₒ Y) x = 0 :=
  map_zero (Hom.ptOn x Y)

@[simp] theorem Hom.neg_pt (x : X.TPt) (a : X ⟶ₒ Y) :
    Hom.pt (-a) x = -(Hom.pt a x) :=
  map_neg (Hom.ptOn x Y) a

@[simp] theorem Hom.add_pt (x : X.TPt) (a b : X ⟶ₒ Y) :
    Hom.pt (a + b) x = Hom.pt a x + Hom.pt b x :=
  map_add (Hom.ptOn x Y) a b

@[simp] theorem Hom.sub_pt (x : X.TPt) (a b : X ⟶ₒ Y) :
    Hom.pt (a - b) x = Hom.pt a x - Hom.pt b x :=
  map_sub (Hom.ptOn x Y) a b

@[simp] theorem Hom.sum_pt (x : X.TPt)
    {ι : Type*} (s : Finset ι) (a : ι → X ⟶ₒ Y) :
    Hom.pt (∑ i ∈ s, a i) x = ∑ i ∈ s, Hom.pt (a i) x :=
  map_sum (Hom.ptOn x Y) a s

def TPt.tensLeft (x : X.TPt) (Y : C.Obj) :
    Y.TPt →+ (X ⊗ₒ Y).TPt :=
  C.probe.tensLeft x Y

@[simp] theorem TPt.tensLeft_apply (x : X.TPt) (a : Y.TPt) :
    TPt.tensLeft x Y a = x ⊗ᵖ a := rfl

@[simp] theorem TPt.tens_zero (x : X.TPt) :
    x ⊗ᵖ (0 : Y.TPt) = 0 :=
  map_zero (TPt.tensLeft x Y)

@[simp] theorem TPt.tens_neg (x : X.TPt) (a : Y.TPt) :
    x ⊗ᵖ (-a) = -(x ⊗ᵖ a) :=
  map_neg (TPt.tensLeft x Y) a

@[simp] theorem TPt.tens_add (x : X.TPt) (a b : Y.TPt) :
    x ⊗ᵖ (a + b) = x ⊗ᵖ a + x ⊗ᵖ b :=
  map_add (TPt.tensLeft x Y) a b

@[simp] theorem TPt.tens_sub (x : X.TPt) (a b : Y.TPt) :
    x ⊗ᵖ (a - b) = x ⊗ᵖ a - x ⊗ᵖ b :=
  map_sub (TPt.tensLeft x Y) a b

@[simp] theorem TPt.tens_sum (x : X.TPt)
    {ι : Type*} (s : Finset ι) (a : ι → Y.TPt) :
    x ⊗ᵖ (∑ i ∈ s, a i) = ∑ i ∈ s, x ⊗ᵖ (a i) :=
  map_sum (TPt.tensLeft x Y) a s

def TPt.tensRight (y : Y.TPt) (X : C.Obj) :
    X.TPt →+ (X ⊗ₒ Y).TPt :=
  C.probe.tensRight y X

@[simp] theorem TPt.tensRight_apply (y : Y.TPt) (a : X.TPt) :
    TPt.tensRight y X a = a ⊗ᵖ y := rfl

@[simp] theorem TPt.zero_tens (y : Y.TPt) :
    (0 : X.TPt) ⊗ᵖ y = 0 :=
  map_zero (TPt.tensRight y X)

@[simp] theorem TPt.neg_tens (y : Y.TPt) (a : X.TPt) :
    (-a) ⊗ᵖ y = -(a ⊗ᵖ y) :=
  map_neg (TPt.tensRight y X) a

@[simp] theorem TPt.add_tens (y : Y.TPt) (a b : X.TPt) :
    (a + b) ⊗ᵖ y = a ⊗ᵖ y + b ⊗ᵖ y :=
  map_add (TPt.tensRight y X) a b

@[simp] theorem TPt.sub_tens (y : Y.TPt) (a b : X.TPt) :
    (a - b) ⊗ᵖ y = a ⊗ᵖ y - b ⊗ᵖ y :=
  map_sub (TPt.tensRight y X) a b

@[simp] theorem TPt.sum_tens (y : Y.TPt)
    {ι : Type*} (s : Finset ι) (a : ι → X.TPt) :
    (∑ i ∈ s, a i) ⊗ᵖ y = ∑ i ∈ s, (a i) ⊗ᵖ y :=
  map_sum (TPt.tensRight y X) a s

theorem Hom.pt_injective {f : X ⟶ₒ Y} (hf : Function.Injective f) :
    Function.Injective f.pt :=
  SMC.Probe.act_injective (P := C.probe) f
    (fun {_ _ _} e => (Hom.cancel_left hf).mp e)

theorem Iso.pt_injective (e : X ≅ₒ Y) : Function.Injective e.hom.pt :=
  Hom.pt_injective e.bijective.injective

def Iso.ptEquiv (e : X ≅ₒ Y) : X.TPt ≃+ Y.TPt where
  toFun := e.hom.pt
  invFun := e.symm.hom.pt
  left_inv := e.symm_pt_pt
  right_inv := e.pt_symm_pt
  map_add' := e.hom.pt_add

@[simp] theorem Iso.ptEquiv_apply (e : X ≅ₒ Y) (x : X.TPt) :
    e.ptEquiv x = e.hom.pt x := rfl
@[simp] theorem Iso.ptEquiv_symm_apply (e : X ≅ₒ Y) (y : Y.TPt) :
    e.ptEquiv.symm y = e.symm.hom.pt y := rfl

theorem _root_.OAI.NumberTheory.ShaFiniteness.Stage.Sq.w_pt {a : X ⟶ₒ Y} {b : X' ⟶ₒ Y'}
    {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} (h : Sq a b f g) (x : X.TPt) :
    b.pt (f.pt x) = g.pt (a.pt x) := by rw [← Hom.comp_pt, ← Hom.comp_pt, h.w]

namespace TPt

/-- Linear computations (use input linearly in tensor calculus). Stronger
than additivity. -/
def Linear (f : X.TPt → Y.TPt) : Prop := C.probe.Linear f

namespace Linear
variable {f g : X.TPt → Y.TPt}

theorem congr (hf : Linear f) (e : ∀ x, f x = g x) : Linear g :=
  funext e ▸ hf

theorem id : Linear (fun x : X.TPt => x) := SMC.Probe.Linear.id

theorem pt (f : X ⟶ₒ Y) : Linear f.pt := SMC.Probe.Linear.act (P := C.probe) f

theorem zero : Linear (fun _ : X.TPt => (0 : Y.TPt)) :=
  SMC.Probe.Linear.zero

theorem add (hf : Linear f) (hg : Linear g) : Linear (fun x => f x + g x) :=
  SMC.Probe.Linear.add hf hg

theorem neg (hf : Linear f) : Linear (fun x => -f x) :=
  SMC.Probe.Linear.neg hf

theorem sub (hf : Linear f) (hg : Linear g) : Linear (fun x => f x - g x) :=
  SMC.Probe.Linear.sub hf hg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X.TPt → Y.TPt}
    (hf : ∀ i ∈ s, Linear (f i)) : Linear (fun x => ∑ i ∈ s, f i x) :=
  SMC.Probe.Linear.sum hf

theorem comp {g : Y.TPt → Z.TPt} (hg : Linear g) (hf : Linear f) :
    Linear (fun x => g (f x)) := SMC.Probe.Linear.comp hg hf

theorem pt_post (hf : Linear f) (g : Y ⟶ₒ Z) :
    Linear (fun x => g.pt (f x)) := (pt g).comp hf

theorem tens_left (hf : Linear f) (z : Z.TPt) :
    Linear (fun x => z ⊗ᵖ f x) := SMC.Probe.Linear.tens_left hf z

theorem tens_right (hf : Linear f) (z : Z.TPt) :
    Linear (fun x => f x ⊗ᵖ z) := SMC.Probe.Linear.tens_right hf z

theorem map_add (hf : Linear f) (x x' : X.TPt) :
    f (x + x') = f x + f x' := SMC.Probe.Linear.map_add hf x x'

def toAdd (hf : Linear f) : X.TPt →+ Y.TPt := AddMonoidHom.mk' f hf.map_add

@[simp] theorem toAdd_apply (hf : Linear f) (x : X.TPt) : hf.toAdd x = f x := rfl

theorem map_zero (hf : Linear f) : f 0 = 0 := _root_.map_zero hf.toAdd
theorem map_neg (hf : Linear f) (x : X.TPt) : f (-x) = -f x := _root_.map_neg hf.toAdd x
theorem map_sub (hf : Linear f) (x y : X.TPt) :
    f (x - y) = f x - f y := _root_.map_sub hf.toAdd x y
theorem map_sum (hf : Linear f) {ι : Type*} (s : Finset ι) (x : ι → X.TPt) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, f (x i) := _root_.map_sum hf.toAdd x s

end Linear

variable {α : Type*} {β : Type*}

/-- A family of points spans if it suffices to test equality of linear
computations. -/
def Spans (x : α → X.TPt) : Prop :=
  ∀ ⦃Y : C.Obj⦄ ⦃f g : X.TPt → Y.TPt⦄, Linear f → Linear g →
    (∀ i, f (x i) = g (x i)) → ∀ t, f t = g t

namespace Spans

theorem all : Spans (fun x : X.TPt => x) := by
  intro _ _ _ _ _; exact _root_.id

theorem mono {x : α → X.TPt} {y : β → X.TPt} (hx : Spans x)
    (h : ∀ i, ∃ j, x i = y j) : Spans y :=
  SMC.Probe.Spans.mono (P := C.probe) hx h

theorem comp {x : α → X.TPt} {f : X.TPt → Y.TPt}
    (hf : Spans f) (lf : Linear f) (hx : Spans x) :
    Spans (fun i => f (x i)) := by
  intro _ _ _ la lb h
  exact hf la lb (hx (la.comp lf) (lb.comp lf) h)

theorem iso {x : α → X.TPt} (e : X ≅ₒ Y) (hx : Spans x) :
    Spans (fun i => e.hom.pt (x i)) :=
  SMC.Probe.Spans.iso (P := C.probe) e.toSMC hx

theorem unit : Spans (fun _ : Unit => (TPt.unit : C.unit.TPt)) :=
  SMC.Probe.Spans.unit (P := C.probe)

theorem tens {x : α → X.TPt} {y : β → Y.TPt} (hx : Spans x) (hy : Spans y) :
    Spans (fun z : α × β => x z.1 ⊗ᵖ y z.2) :=
  SMC.Probe.Spans.tens (P := C.probe) hx hy

theorem pt {f : X ⟶ₒ Y} (hf : Function.Surjective f) :
    Spans f.pt := by
  refine SMC.Probe.spans_act (P := C.probe) f ?_
  change ∀ (Z : C.Obj) ⦃W : C.Obj⦄ ⦃g g' : Z ⊗ₒ Y ⟶ₒ W⦄,
    g ∘ₒ Z.id ⊗ₕ f = g' ∘ₒ Z.id ⊗ₕ f → g = g'
  exact fun Z {_ _ _} h => (Hom.cancel_right (Hom.id_tens_surjective hf Z)).mp h

theorem epi {x : α → X.TPt} {f : X ⟶ₒ Y} (hf : Function.Surjective f) (hx : Spans x) :
    Spans (fun i => f.pt (x i)) := (pt hf).comp (.pt f) hx

end Spans

theorem test_lin {f g : X.TPt → Y.TPt} {x : α → X.TPt} (hx : Spans x)
    (hf : Linear f) (hg : Linear g)
    (h : ∀ i, f (x i) = g (x i)) : ∀ t, f t = g t :=
  hx hf hg h

/-- Prove an arrow equality testing points from a spanning family.
E.g. `refine TPt.test (.tens .all .all) ?_; rintro ⟨x,y⟩; simp`. -/
theorem test {f g : X ⟶ₒ Y} {x : α → X.TPt} (hx : Spans x)
    (h : ∀ i, f.pt (x i) = g.pt (x i)) : f = g :=
  Hom.pt_ext (hx (.pt f) (.pt g) h)

theorem test_iso {f g : X ≅ₒ Y} {x : α → X.TPt} (hx : Spans x)
    (h : ∀ i, f.hom.pt (x i) = g.hom.pt (x i)) : f = g :=
  Iso.ext_hom (test hx h)

theorem test_sq {a : X ⟶ₒ Y} {b : X' ⟶ₒ Y'}
    {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} {x : α → X.TPt} (hx : Spans x)
    (h : ∀ i, b.pt (f.pt (x i)) = g.pt (a.pt (x i))) : Sq a b f g :=
  ⟨test hx fun i => by rw [Hom.comp_pt, Hom.comp_pt]; exact h i⟩

end TPt

theorem Hom.unit_pt_ext {f g : C.unit ⟶ₒ X}
    (h : f.pt TPt.unit = g.pt TPt.unit) : f = g :=
  TPt.test .unit (fun _ => h)

theorem Hom.tens_pt_ext {f g : X ⊗ₒ Y ⟶ₒ Z}
    (h : ∀ x y, f.pt (x ⊗ᵖ y) = g.pt (x ⊗ᵖ y)) : f = g :=
  TPt.test (.tens .all .all) fun _ => h _ _

variable {n : ℕ} {ι : Type*} [Finite ι]

section
variable {X Y : Fin n → C.Obj}

def TPt.fold (x : ∀ i, (X i).TPt) : (Obj.fold X).TPt :=
  C.probe.fold (X := X) x

@[simp] theorem Hom.fold_pt (f : ∀ i, X i ⟶ₒ Y i) (x : ∀ i, (X i).TPt) :
    (Hom.fold f).pt (TPt.fold x) = TPt.fold (fun i => (f i).pt (x i)) :=
  C.probe.act_fold (X := X) (Y := Y) f x

theorem TPt.Spans.fold {α : Fin n → Type*} {x : ∀ i, α i → (X i).TPt}
    (hx : ∀ i, TPt.Spans (x i)) :
    TPt.Spans (fun z : ∀ i, α i => TPt.fold (fun i => x i (z i))) :=
  SMC.Probe.Spans.fold (P := C.probe) (X := X) hx

theorem Hom.fold_pt_ext {f g : Obj.fold X ⟶ₒ Z}
    (h : ∀ x, f.pt (TPt.fold x) = g.pt (TPt.fold x)) : f = g :=
  TPt.test (.fold (fun _ => .all)) h

end

section
variable {X Y : Fin n → C.Obj}

def TPt.pack (x : ∀ i, (X i).TPt) : (Obj.pack X).TPt :=
  C.probe.pack (X := X) x

@[simp] theorem Hom.pack_pt (f : ∀ i, X i ⟶ₒ Y i) (x : ∀ i, (X i).TPt) :
    (Hom.pack f).pt (TPt.pack x) = TPt.pack (fun i => (f i).pt (x i)) :=
  C.probe.act_pack (X := X) (Y := Y) f x

theorem TPt.Spans.pack {α : Fin n → Type*} {x : ∀ i, α i → (X i).TPt}
    (hx : ∀ i, TPt.Spans (x i)) :
    TPt.Spans (fun z : ∀ i, α i => TPt.pack (fun i => x i (z i))) :=
  SMC.Probe.Spans.pack (P := C.probe) (X := X) hx

theorem Hom.pack_pt_ext {f g : Obj.pack X ⟶ₒ Z}
    (h : ∀ x, f.pt (TPt.pack x) = g.pt (TPt.pack x)) : f = g :=
  TPt.test (.pack (fun _ => .all)) h

end

section
variable {X Y : ι → C.Obj}

def TPt.tensor (x : ∀ i, (X i).TPt) : (Obj.tensor X).TPt :=
  C.probe.tensor (X := X) x

@[simp] theorem Hom.tensor_pt (f : ∀ i, X i ⟶ₒ Y i) (x : ∀ i, (X i).TPt) :
    (Hom.tensor f).pt (TPt.tensor x) = TPt.tensor (fun i => (f i).pt (x i)) :=
  C.probe.act_tensor (X := X) (Y := Y) f x

theorem TPt.Spans.tensor {α : ι → Type*} {x : ∀ i, α i → (X i).TPt}
    (hx : ∀ i, TPt.Spans (x i)) :
    TPt.Spans (fun z : ∀ i, α i => TPt.tensor (fun i => x i (z i))) :=
  SMC.Probe.Spans.tensor (P := C.probe) (X := X) hx

theorem Hom.tensor_pt_ext {f g : Obj.tensor X ⟶ₒ Z}
    (h : ∀ x, f.pt (TPt.tensor x) = g.pt (TPt.tensor x)) : f = g :=
  TPt.test (.tensor (fun _ => .all)) h

end

@[simp] theorem packFoldIso_pt {X : Fin n → C.Obj} (x : ∀ i, (X i).TPt) :
    (packFoldIso X).hom.pt (TPt.fold x) = TPt.pack x := rfl

@[simp] theorem packFoldIso_symm_pt {X : Fin n → C.Obj} (x : ∀ i, (X i).TPt) :
    (packFoldIso X).symm.hom.pt (TPt.pack x) = TPt.fold x :=
  Iso.symm_pt_of _ (packFoldIso_pt x)

@[simp] theorem packZero_pt {X : Fin 0 → C.Obj} (x : ∀ i, (X i).TPt) :
    (packZero X).hom.pt (TPt.pack x) = TPt.unit :=
  C.probe.act_packZero (X := X) x

@[simp] theorem packZero_symm_pt (X : Fin 0 → C.Obj) :
    (packZero X).symm.hom.pt TPt.unit = TPt.pack (fun i => Fin.elim0 i) :=
  Iso.symm_pt_of _ (packZero_pt _)

@[simp] theorem packSucc_pt {X : Fin (n+1) → C.Obj} (x : ∀ i, (X i).TPt) :
    (packSucc X).hom.pt (TPt.pack x) = x 0 ⊗ᵖ TPt.pack (fun i => x i.succ) :=
  C.probe.act_packSucc (X := X) x

@[simp] theorem packSucc_symm_pt (X : Fin (n+1) → C.Obj)
    (x : (X 0).TPt) (y : ∀ i : Fin n, (X i.succ).TPt) :
    (packSucc X).symm.hom.pt (x ⊗ᵖ TPt.pack y) = TPt.pack (Fin.cons x y) := by
  apply Iso.symm_pt_of
  simp

end Obj
end OAI.NumberTheory.ShaFiniteness.Stage
