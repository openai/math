module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Class of control structures on an additive group. -/
class Controls (P : Type*) [AddCommGroup P] where
  controlled : ∀ {I : Type}, (I → ℝ) → (I → P) → Prop
  const : ∀ {I : Type} (u : I → ℝ) (x : P), controlled u (fun _ => x)
  add : ∀ {I : Type} {u : I → ℝ} {f g : I → P},
    controlled u f → controlled u g → controlled u (fun i => f i + g i)
  neg : ∀ {I : Type} {u : I → ℝ} {f : I → P}, controlled u f → controlled u (fun i => -f i)
  ite : ∀ {I : Type} {u : I → ℝ} {f g : I → P} (p : I → Prop) [DecidablePred p],
    controlled u f → controlled u g → controlled u (fun i => if p i then f i else g i)
  reindex : ∀ {I J : Type} {u : I → ℝ} {v : J → ℝ} {f : I → P} (r : J → I),
    Lin v (u ∘ r) → controlled u f → controlled v (f ∘ r)

variable {I J : Type} {u : I → ℝ} {v : J → ℝ}

variable {P : Type*} [AddCommGroup P] [Controls P]

def Controlled (u : I → ℝ) (f : I → P) : Prop := Controls.controlled u f

namespace Controlled

variable {f g : I → P}

theorem const (u : I → ℝ) (x : P) : Controlled u (fun _ => x) := Controls.const u x

theorem add (hf : Controlled u f) (hg : Controlled u g) :
    Controlled u (fun i => f i + g i) := Controls.add hf hg

theorem neg (hf : Controlled u f) : Controlled u (fun i => -f i) := Controls.neg hf

theorem sub (hf : Controlled u f) (hg : Controlled u g) :
    Controlled u (fun i => f i - g i) := by simpa [sub_eq_add_neg] using hf.add hg.neg

theorem congr (hf : Controlled u f) (h : ∀ i, f i = g i) : Controlled u g :=
  funext h ▸ hf

theorem ite (hf : Controlled u f) (hg : Controlled u g) (p : I → Prop) [DecidablePred p] :
    Controlled u (fun i => if p i then f i else g i) := Controls.ite _ hf hg

theorem reindex (hf : Controlled u f) (r : J → I) (hr : Lin v (u ∘ r)) :
    Controlled v (fun j => f (r j)) :=
  Controls.reindex r hr hf

theorem comp (hf : Controlled u f) (r : J → I) :
    Controlled (fun j => u (r j)) (fun j => f (r j)) :=
  hf.reindex r (Lin.refl _)

theorem mono (hf : Controlled u f) {t : I → ℝ} (h : Lin t u) : Controlled t f :=
  hf.reindex id h

end Controlled

instance : Controls ℝ where
  controlled u f := ExpLin u f
  const := ExpLin.const
  add := ExpLin.add
  neg := ExpLin.neg
  ite p := ExpLin.ite p
  reindex r hr h := (h.comp r).mono hr

theorem controlled_real {f : I → ℝ} : Controlled u f ↔ ExpLin u f := Iff.rfl

/-- Controlled families. -/
@[ext]
structure Ctrl (u : I → ℝ) (P : Type*) [AddCommGroup P] [Controls P] where
  val : I → P
  controlled : Controlled u val

namespace Ctrl

instance : CoeFun (Ctrl u P) (fun _ => I → P) := ⟨val⟩

@[simp]
theorem mk_apply (f : I → P) (h : Controlled u f) (i : I) :
    (Ctrl.mk f h) i = f i := rfl

theorem expLin (f : Ctrl u ℝ) : ExpLin u f := f.controlled

theorem inj : Function.Injective (val (u := u) (P := P)) := fun _ _ h => Ctrl.ext h

instance : Zero (Ctrl u P) := ⟨⟨0, Controlled.const _ _⟩⟩

instance : Add (Ctrl u P) := ⟨fun f g => ⟨f.val + g.val, f.controlled.add g.controlled⟩⟩

instance : Neg (Ctrl u P) := ⟨fun f => ⟨-f.val, f.controlled.neg⟩⟩

instance : Sub (Ctrl u P) := ⟨fun f g => ⟨f.val - g.val, f.controlled.sub g.controlled⟩⟩

def subgp (u : I → ℝ) : AddSubgroup (I → P) where
  carrier := {f | Controlled u f}
  add_mem' := Controlled.add
  zero_mem' := Controlled.const _ _
  neg_mem' := Controlled.neg

instance : SMul ℕ (Ctrl u P) :=
  ⟨fun n f => ⟨n • f.val, (subgp (u := u)).nsmul_mem f.controlled _⟩⟩

instance : SMul ℤ (Ctrl u P) :=
  ⟨fun n f => ⟨n • f.val, (subgp (u := u)).zsmul_mem f.controlled _⟩⟩

instance : AddCommGroup (Ctrl u P) :=
  inj.addCommGroup val rfl (by intros; rfl) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl)

@[simp] theorem zero_apply (i) : (0 : Ctrl u P) i = 0 := rfl
@[simp] theorem add_apply (f g : Ctrl u P) (i) : (f + g) i = f i + g i := rfl
@[simp] theorem neg_apply (f : Ctrl u P) (i) : (-f) i = -f i := rfl
@[simp] theorem sub_apply (f g : Ctrl u P) (i) : (f - g) i = f i - g i := rfl
@[simp] theorem nsmul_apply (n : ℕ) (f : Ctrl u P) (i) : (n • f) i = n • f i := rfl
@[simp] theorem zsmul_apply (n : ℤ) (f : Ctrl u P) (i) : (n • f) i = n • f i := rfl

def eval (u : I → ℝ) (i : I) : Ctrl u P →+ P :=
  ⟨⟨fun f => f i, rfl⟩, by intros; rfl⟩

@[simp] theorem sum_apply {K : Type*} (s : Finset K) (f : K → Ctrl u P) (i) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := map_sum (eval u i) f s

def const (u : I → ℝ) : P →+ Ctrl u P :=
  ⟨⟨fun p => ⟨_, Controlled.const u p⟩, rfl⟩, by intros; rfl⟩

@[simp] theorem const_apply (p : P) (i) : const u p i = p := rfl

def reindex (r : J → I) (hr : Lin v (u ∘ r)) : Ctrl u P →+ Ctrl v P :=
  ⟨⟨fun f => ⟨_, f.controlled.reindex r hr⟩, rfl⟩, by intros; rfl⟩

@[simp] theorem reindex_apply (r : J → I) (hr : Lin v (u ∘ r)) (f : Ctrl u P) (j) :
    reindex r hr f j = f (r j) := rfl

instance [PartialOrder P] : PartialOrder (Ctrl u P) := .lift val inj

theorem le_def [PartialOrder P] (f g : Ctrl u P) : f ≤ g ↔ ∀ i, f i ≤ g i := Iff.rfl

instance [PartialOrder P] [IsOrderedAddMonoid P] : IsOrderedAddMonoid (Ctrl u P) where
  add_le_add_left _ _ h f i := add_le_add_left (h i) (f i)

end Ctrl

class ControlsLattice (P : Type*) [AddCommGroup P] [Controls P] [Lattice P] : Prop where
  sup : ∀ {I : Type} {u : I → ℝ} {f g : I → P},
    Controlled u f → Controlled u g → Controlled u (fun i => f i ⊔ g i)
  inf : ∀ {I : Type} {u : I → ℝ} {f g : I → P},
    Controlled u f → Controlled u g → Controlled u (fun i => f i ⊓ g i)

instance : ControlsLattice ℝ where
  sup := ExpLin.max
  inf := ExpLin.min

namespace Ctrl
section Lattice

variable [Lattice P] [ControlsLattice P]

instance : Max (Ctrl u P) := ⟨fun f g => ⟨_, ControlsLattice.sup f.controlled g.controlled⟩⟩
instance : Min (Ctrl u P) := ⟨fun f g => ⟨_, ControlsLattice.inf f.controlled g.controlled⟩⟩

instance : Lattice (Ctrl u P) :=
  inj.lattice val Iff.rfl Iff.rfl (by intros; rfl) (by intros; rfl)

@[simp] theorem sup_apply (f g : Ctrl u P) (i) : (f ⊔ g) i = f i ⊔ g i := rfl
@[simp] theorem inf_apply (f g : Ctrl u P) (i) : (f ⊓ g) i = f i ⊓ g i := rfl
@[simp] theorem abs_apply (f : Ctrl u P) (i) : |f| i = |f i| := rfl

end Lattice

instance [Apart P] : Apart (Ctrl u P) where
  apart f g := ∀ i, apart (f i) (g i)
  symm _ _ h i := Apart.symm (h i)
  zero_left _ _ := Apart.zero_left _

instance [Nulls P] : Nulls (Ctrl u P) where
  subgroup :=
    { carrier := {f | ∀ i, f i ∈ nulls P}
      zero_mem' := fun _ => AddSubgroup.zero_mem _
      add_mem' := fun hf hg i => (nulls P).add_mem (hf i) (hg i)
      neg_mem' := fun hf i => (nulls P).neg_mem (hf i) }

end Ctrl

section Mass
variable [PartialOrder P] [Mass P ℝ]

variable (P) in
/-- Mass is moderate on controlled families. -/
class ControlsMass : Prop where
  mass_control : ∀ {I : Type} {u : I → ℝ} {f : I → P},
    Controlled u f → ExpLin u (fun i => mass (f i))

variable [ControlsMass P]

instance : Mass (Ctrl u P) (Ctrl u ℝ) where
  mass :=
    { toFun := fun f => ⟨_, ControlsMass.mass_control f.controlled⟩
      map_zero' := Ctrl.ext (funext fun _ => map_zero mass)
      map_add' := fun _ _ => Ctrl.ext (funext fun _ => map_add mass _ _)
      monotone' := fun _ _ h i => mass.monotone' (h i) }

@[simp] theorem Ctrl.mass_apply (f : Ctrl u P) (i) : mass f i = mass (f i) := rfl

end Mass

section Flip

variable [PartialOrder P] [SeamFlip P]

variable (P) in
class ControlsFlip : Prop where
  rev_control : ∀ {I : Type} {u : I → ℝ} {f : I → P},
    Controlled u f → Controlled u (fun i => rev (f i))

variable [ControlsFlip P]

instance : SeamFlip (Ctrl u P) where
  rev :=
    { toFun := fun f => ⟨_, ControlsFlip.rev_control f.controlled⟩
      map_zero' := Ctrl.ext (funext fun _ => map_zero rev)
      map_add' := fun _ _ => Ctrl.ext (funext fun _ => map_add rev _ _)
      monotone' := fun _ _ h i => rev.monotone' (h i) }
  rev_rev _ := Ctrl.ext (funext fun _ => SeamFlip.rev_rev _)

@[simp] theorem Ctrl.rev_apply (f : Ctrl u P) (i) : rev f i = rev (f i) := rfl

end Flip

namespace Ctrl

instance : One (Ctrl u ℝ) := ⟨const u 1⟩
instance : NatCast (Ctrl u ℝ) := ⟨fun n => const u n⟩
instance : IntCast (Ctrl u ℝ) := ⟨fun n => const u n⟩

instance : Mul (Ctrl u ℝ) :=
  ⟨fun f g => ⟨_, f.expLin.mul g.expLin⟩⟩
instance : Pow (Ctrl u ℝ) ℕ :=
  ⟨fun f n => ⟨_, f.expLin.pow n⟩⟩

instance : CommRing (Ctrl u ℝ) := by
  apply inj.commRing val <;> intros <;> rfl

@[simp] theorem one_apply (i) : (1 : Ctrl u ℝ) i = 1 := rfl
@[simp] theorem natCast_apply (n : ℕ) (i) : (n : Ctrl u ℝ) i = n := rfl
@[simp] theorem intCast_apply (n : ℤ) (i) : (n : Ctrl u ℝ) i = n := rfl
@[simp] theorem mul_apply (f g : Ctrl u ℝ) (i) : (f * g) i = f i * g i := rfl
@[simp] theorem pow_apply (f : Ctrl u ℝ) (n : ℕ) (i) : (f ^ n) i = (f i) ^ n := rfl

instance : IsOrderedRing (Ctrl u ℝ) where
  zero_le_one _ := zero_le_one
  mul_le_mul_of_nonneg_left _ h _ _ h' i := mul_le_mul_of_nonneg_left (h' i) (h i)
  mul_le_mul_of_nonneg_right _ h _ _ h' i := mul_le_mul_of_nonneg_right (h' i) (h i)

end Ctrl

section Module

variable [Module ℝ P]

variable (P) in
class ControlsSMul : Prop where
  smul_control : ∀ {I : Type} {u : I → ℝ} {c : I → ℝ} {f : I → P},
    ExpLin u c → Controlled u f → Controlled u (fun i => c i • f i)

instance : ControlsSMul ℝ where smul_control := ExpLin.mul

variable [ControlsSMul P]

instance : Module (Ctrl u ℝ) (Ctrl u P) where
  smul c f := ⟨_, ControlsSMul.smul_control c.expLin f.controlled⟩
  mul_smul _ _ _ := Ctrl.ext (funext fun _ => mul_smul _ _ _)
  one_smul _ := Ctrl.ext (funext fun _ => one_smul ℝ _)

  smul_zero _ := Ctrl.ext (funext fun _ => smul_zero _)
  zero_smul _ := Ctrl.ext (funext fun _ => zero_smul ℝ _)
  smul_add _ _ _ := Ctrl.ext (funext fun _ => smul_add _ _ _)
  add_smul _ _ _ := Ctrl.ext (funext fun _ => add_smul _ _ _)

def Ctrl.constRing (u : I → ℝ) : ℝ →+* Ctrl u ℝ where
  __ := Ctrl.const u
  map_one' := rfl
  map_mul' _ _ := rfl

instance : Module ℝ (Ctrl u P) := Module.compHom _ (Ctrl.constRing u)

@[simp] theorem Ctrl.smul_apply (c : Ctrl u ℝ) (f : Ctrl u P) (i) :
    (c • f) i = c i • f i := rfl

@[simp] theorem Ctrl.real_smul_apply (c : ℝ) (f : Ctrl u P) (i) :
    (c • f) i = c • f i := rfl

end Module
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
