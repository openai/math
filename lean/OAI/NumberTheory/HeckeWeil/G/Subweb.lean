module
public import OAI.NumberTheory.HeckeWeil.G.Latitude
public import OAI.NumberTheory.HeckeWeil.G.Copies
public import OAI.NumberTheory.HeckeWeil.AR.Subspace

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR

/-!
# Subwebs

Inheritance toolkit on top of `AR.Region`.

Use `W.sub s` for any family of subsets `s` satisfying `Region.Pointed`
and `Subweb`. Properties inherited assuming pointwise Region classes;
blocks use additional closure assumptions.
-/

variable {F : Frame} {A B : F} {W : Web F}

/-- Closed under gates and tensor product. -/
class Subweb (s : ∀ A : F, Set (W A)) : Prop where
  act {A B : F} (g : A ⟶ᵍ B) {x : W A} : x ∈ s A → g ▷ᵍ x ∈ s B
  ten {A B : F} {x : W A} {y : W B} :
    x ∈ s A → y ∈ s B → x ⊗ᵍ y ∈ s (A ▣ B)

@[implicit_reducible] def Web.sub (W : Web F) (s : ∀ A, Set (W A))
    [∀ A, Region.Pointed (s A)] [Subweb s] : Web F where
  Pt A := Region (s A)
  act g x := ⟨_, Subweb.act g x.mem⟩
  ten x y := ⟨_, Subweb.ten x.mem y.mem⟩
  act_id x := Region.ext (W.act_id x.val)
  act_seq g h x := Region.ext (W.act_seq g h x.val)
  act_par g h x y := Region.ext (W.act_par g h x.val y.val)
  act_swap x y := Region.ext (W.act_swap x.val y.val)
  act_assoc x y z := Region.ext (W.act_assoc x.val y.val z.val)
  act_unitor x := Region.ext (W.act_unitor x.val)
  act_zero g := Region.ext (W.act_zero g)
  dist_act g x y := W.dist_act g x.val y.val
  ten_zero A B := Region.ext (W.ten_zero A B)
  dist_ten_r x x' y := W.dist_ten_r x.val x'.val y.val

namespace Subweb

/-- Closure under stacks and mixing. -/
class ArrayClosed [Copies F] [BlockData W] (s : ∀ A, Set (W A)) : Prop where
  stack_mem (I : Slots) {A : F} (x : I → W A) (hx : ∀ i, x i ∈ s A) :
    stack I x ∈ s (F.copy I ▣ A)
  mix_mem (I : Slots) {A : F} (g : I.GLQ) {x : W (F.copy I ▣ A)}
      (hx : x ∈ s (F.copy I ▣ A)) :
    mix I g x ∈ s (F.copy I ▣ A)

variable {s : ∀ A, Set (W A)} [∀ A, Region.Pointed (s A)] [Subweb s]

@[simp] lemma val_act (g : A ⟶ᵍ B) (x : W.sub s A) :
    (g ▷ᵍ x).val = g ▷ᵍ x.val := rfl

@[simp] lemma val_ten (x : W.sub s A) (y : W.sub s B) :
    (x ⊗ᵍ y).val = x.val ⊗ᵍ y.val := rfl

lemma center_val (x : W.sub s A) : Center x.val ↔ Center x := Iff.rfl

@[simp] lemma val_powPt (x : W.sub s A) (n : ℕ) :
    (powPt x n).val = powPt x.val n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change x.val ⊗ᵍ (powPt x n).val = x.val ⊗ᵍ powPt x.val n
    rw [ih]

@[simp] lemma val_zero : (0 : W.sub s A).val = 0 := rfl

instance [Curved W] : Curved (W.sub s) where
  ambient A := by
    obtain ⟨X, c, f, h⟩ := Curved.ambient (W := W) A
    exact ⟨X, c, _, h.comp Region.isometry_val⟩

instance [CompleteCat W] [∀ A, Region.Geo (s A)] : CompleteCat (W.sub s) where
  comparison A := inferInstanceAs (OAI.NumberTheory.Transcendence.Schanuel.CAT.Space (Region (s A)))
  complete A := inferInstanceAs (CompleteSpace (Region (s A)))

@[simp] lemma val_chord [CompleteCat W] [∀ A, Region.Geo (s A)] (x y : W.sub s A) (t) :
    (chord x y t).val = chord x.val y.val t :=
  Region.val_chord ..

section
variable [Copies F] [BlockData W] [ArrayClosed s]

instance : BlockData (W.sub s) where
  stack I _ x := ⟨_, ArrayClosed.stack_mem I (fun i => (x i).val) (fun i => (x i).mem)⟩
  mix I _ g x := ⟨_, ArrayClosed.mix_mem I g x.mem⟩

@[simp] lemma val_stack (I : Slots) (x : I → W.sub s A) :
    (stack I x).val = stack I (fun i => (x i).val) := rfl

@[simp] lemma val_mix (I : Slots) (g : I.GLQ) (x : W.sub s (F.copy I ▣ A)) :
    (mix I g x).val = mix I g x.val := rfl

/-- The Bool stack initially uses pattern matching. -/
lemma val_pairStack (x y : W.sub s A) :
    (x ⊕ᵍ y).val = (x.val ⊕ᵍ y.val) := by
  unfold pairStack
  rw [val_stack]
  congr 1
  funext i
  cases i <;> rfl

private lemma val_stack_only (I : Slots) (i : I) (x u : W.sub s A) :
    (stack I (I.only i x u)).val = stack I (I.only i x.val u.val) := by
  rw [val_stack]
  congr 1
  funext j
  unfold Slots.only
  split <;> rfl

end

variable [Lat W] [∀ A, Region.Geo (s A)] [∀ A, Region.Lat (s A)]
  [∀ A, Region.ShiftClosed (s A)]

instance : Lat (W.sub s) where
  kit A := LatKit.of (Region (s A))
  rate_one A := Lat.rate_one (W := W) A
  act_inf g x y := Region.ext (Lat.act_inf g x.val y.val)
  act_shift g x t := Region.ext (Lat.act_shift g x.val t)
  inf_ten x x' y := Region.ext (Lat.inf_ten x.val x'.val y.val)
  sup_ten x x' y := Region.ext (Lat.sup_ten x.val x'.val y.val)
  shift_ten x t y := Region.ext (Lat.shift_ten x.val t y.val)

instance [∀ A, Region.NoTail (s A)] : AllTight (W.sub s) where
  tight {A} x := bt_tight (X := Region (s A)) x

instance [Conic W] [∀ A, Region.DilClosed (s A)] : Conic (W.sub s) where
  cone A := ConeKit.of (Region (s A))

instance [TrivialCenter W] : TrivialCenter (W.sub s) where
  center x hx := TrivialCenter.center x.val hx

@[simp] lemma val_inf (x y : W.sub s A) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] lemma val_sup (x y : W.sub s A) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] lemma val_shift (x : W.sub s A) (t) : (shift x t).val = shift x.val t := rfl
@[simp] lemma val_anchor (t) : (anchor t : W.sub s A).val = anchor t := rfl

@[simp] lemma val_dil [Conic W] [∀ A, Region.DilClosed (s A)]
    (t) (x : W.sub s A) : (dil t x).val = dil t x.val := rfl

variable [Copies F] [Blocks W] [ArrayClosed s]

instance : Blocks (W.sub s) where
  stack_inf I _ x y := Region.ext (Blocks.stack_inf I (fun i => (x i).val) (fun i => (y i).val))
  stack_sup I _ x y := Region.ext (Blocks.stack_sup I (fun i => (x i).val) (fun i => (y i).val))
  stack_shift I _ x t := Region.ext (Blocks.stack_shift I (fun i => (x i).val) t)
  dist_stack I _ x y := Blocks.dist_stack I (fun i => (x i).val) (fun i => (y i).val)
  stack_const I _ x := Region.ext (Blocks.stack_const I x.val)
  stack_ten I _ _ x y := Region.ext (Blocks.stack_ten I (fun i => (x i).val) y.val)
  ctrl_stack I _ _ g x := Region.ext (Blocks.ctrl_stack I g (fun i => (x i).val))
  perm_stack I J _ e x := Region.ext (Blocks.perm_stack I J e (fun i => (x i).val))
  fuse_stack I J _ x := Region.ext (Blocks.fuse_stack I J (fun i j => (x i j).val))
  mix_id I _ x := Region.ext (Blocks.mix_id I x.val)
  mix_trans I _ g h x := Region.ext (Blocks.mix_trans I g h x.val)
  mix_inf I _ g x y := Region.ext (Blocks.mix_inf I g x.val y.val)
  mix_shift I _ g x t := Region.ext (Blocks.mix_shift I g x.val t)
  dist_mix I _ g x y := Blocks.dist_mix I g x.val y.val
  mix_act I _ _ g e x := Region.ext (Blocks.mix_act I g e x.val)
  mix_ten I _ _ g x y := Region.ext (Blocks.mix_ten I g x.val y.val)
  mix_const I _ g x := Region.ext (Blocks.mix_const I g x.val)
  mix_only I _ g i j hg x u h := by
    apply Region.ext
    rw [val_mix, val_stack_only, val_stack_only]
    exact Blocks.mix_only I g i j hg x.val u.val h
  shear_elim x y u v h₁ h₂ h₃ h₄ := by
    have h := Blocks.shear_elim x.val y.val u.val v.val h₁ h₂ h₃ h₄
    constructor
    · apply Region.ext
      simpa only [val_inf, shear, val_mix, val_pairStack] using h.1
    · apply Region.ext
      simpa only [val_sup, shear, val_mix, val_pairStack] using h.2

end Subweb

/-- Center subset. -/
def centerSet (W : Web F) (A : F) : Set (W A) := {x | Center x}

instance : Region.Pointed (centerSet W A) := ⟨center_zero⟩
instance [CompleteCat W] : Region.Geo (centerSet W A) :=
  ⟨isClosed_center, fun _ h _ k t => Center.chord h k t⟩

instance [CompleteCat W] : Subweb (centerSet W) where
  act g _ h := Center.act h g
  ten := Center.ten

abbrev Web.center (W : Web F) [CompleteCat W] : Web F := W.sub (centerSet W)

instance [Lat W] : Subweb (fun A => tightSet (W A)) where
  act g _ h := Tight.gact h g
  ten := Tight.gten

abbrev Web.tight (W : Web F) [Lat W] : Web F := W.sub fun A => tightSet (W A)

end OAI.NumberTheory.HeckeWeil.G
