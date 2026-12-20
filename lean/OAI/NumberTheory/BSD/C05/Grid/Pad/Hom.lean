module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Basic
public import OAI.NumberTheory.BSD.C05.Grid.Rep.Hom
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Morphisms of padded families
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Family
open ShaFiniteness Stage

variable {Λ : PadShape} {C : Stage} [C.Tensor] {Q : FamShape Λ} {Y : Padding Λ C}
  {D E F G : Family Q Y}

def id (D : Family Q Y) : D.Hom D where
  tier t := (D.tier t).id
  comm _ {_ _ _} _ := by simp

@[simp] lemma id_tier (D : Family Q Y) (t) : D.id.tier t = (D.tier t).id := rfl

namespace Hom

def comp (ψ : E.Hom F) (φ : D.Hom E) : D.Hom F where
  tier t := (ψ.tier t).comp (φ.tier t)
  comm e {_ _ _} s := by
    rw [Rep.Hom.comp_app, Rep.Hom.comp_app,
      ← Obj.Hom.assoc, ψ.comm e s, Obj.Hom.assoc, φ.comm e s,
      Obj.Hom.tens_comp_tens_assoc]
    rfl

lemma ext_tier {φ ψ : D.Hom E} (h : ∀ t, φ.tier t = ψ.tier t) : φ = ψ :=
  Hom.ext (funext h)

lemma comm_apply (φ : D.Hom E) (e : Edge) {x y z} (s : Q.VSplit e x y z)
    (a : (D.tier e.dst).obj z) :
    E.pads.split e s ((φ.tier e.dst).app z a) =
      ((φ.tier e.src).app x ⊗ₕ ((Y.layer e.layer).obj y).id) (D.pads.split e s a) :=
  DFunLike.congr_fun (φ.comm e s) a

instance : Zero (D.Hom E) := ⟨⟨fun _ => 0, by intros; ext; simp⟩⟩

instance : Add (D.Hom E) :=
  ⟨fun φ ψ => ⟨fun t => φ.tier t + ψ.tier t,
    by intros; ext; simp [Obj.Hom.add_tens, Obj.Iso.hom_apply, comm_apply]⟩⟩

instance : Neg (D.Hom E) :=
  ⟨fun φ => ⟨fun t => -φ.tier t,
    by intros; ext; simp [Obj.Hom.neg_tens, Obj.Iso.hom_apply, comm_apply]⟩⟩

instance : Sub (D.Hom E) :=
  ⟨fun φ ψ => ⟨fun t => φ.tier t - ψ.tier t,
    by intros; ext; simp [Obj.Hom.sub_tens, Obj.Iso.hom_apply, comm_apply]⟩⟩

instance : AddCommGroup (D.Hom E) where
  add_assoc f g h := ext_tier fun i => add_assoc (f.tier i) (g.tier i) (h.tier i)
  zero_add f := ext_tier fun i => zero_add (f.tier i)
  add_zero f := ext_tier fun i => add_zero (f.tier i)
  add_comm f g := ext_tier fun i => add_comm (f.tier i) (g.tier i)
  neg_add_cancel f := ext_tier fun i => neg_add_cancel (f.tier i)
  sub_eq_add_neg f g := ext_tier fun i => sub_eq_add_neg (f.tier i) (g.tier i)
  nsmul := nsmulRec
  zsmul := zsmulRec

def tierAdd (D E : Family Q Y) (i) : (D.Hom E) →+ (D.tier i ⟶ᵣ E.tier i) :=
  ⟨⟨fun φ => φ.tier i, rfl⟩, fun _ _ => rfl⟩

variable {ι : Type*}

@[simp] lemma zero_tier (i) : (0 : D.Hom E).tier i = 0 := rfl
@[simp] lemma add_tier (φ ψ : D.Hom E) (i) : (φ + ψ).tier i = φ.tier i + ψ.tier i := rfl
@[simp] lemma neg_tier (φ : D.Hom E) (i) : (-φ).tier i = -φ.tier i := rfl
@[simp] lemma sub_tier (φ ψ : D.Hom E) (i) : (φ - ψ).tier i = φ.tier i - ψ.tier i := rfl

@[simp] lemma nsmul_tier (n : ℕ) (φ : D.Hom E) (i) : (n • φ).tier i = n • φ.tier i :=
  map_nsmul (tierAdd D E i) n φ

@[simp] lemma zsmul_tier (n : ℤ) (φ : D.Hom E) (i) : (n • φ).tier i = n • φ.tier i :=
  map_zsmul (tierAdd D E i) n φ

@[simp] lemma sum_tier (s : Finset ι) (φ : ι → D.Hom E) (i) :
    (∑ j ∈ s, φ j).tier i = ∑ j ∈ s, (φ j).tier i :=
  map_sum (tierAdd D E i) φ s

@[simp] lemma comp_id (φ : D.Hom E) : φ.comp D.id = φ := rfl
@[simp] lemma id_comp (φ : D.Hom E) : E.id.comp φ = φ := rfl

lemma assoc (η : F.Hom G) (ψ : E.Hom F) (φ : D.Hom E) :
    (η.comp ψ).comp φ = η.comp (ψ.comp φ) := rfl

@[simp] lemma comp_tier (ψ : E.Hom F) (φ : D.Hom E) (i) :
    (ψ.comp φ).tier i = (ψ.tier i).comp (φ.tier i) := rfl

@[simp] lemma zero_comp (φ : D.Hom E) : (0 : E.Hom F).comp φ = 0 := rfl

@[simp] lemma comp_zero (ψ : E.Hom F) : ψ.comp (0 : D.Hom E) = 0 := by ext; simp

lemma add_comp (ψ ψ' : E.Hom F) (φ : D.Hom E) :
    (ψ + ψ').comp φ = ψ.comp φ + ψ'.comp φ := rfl

lemma comp_add (ψ : E.Hom F) (φ φ' : D.Hom E) :
    ψ.comp (φ + φ') = ψ.comp φ + ψ.comp φ' := by ext; simp

lemma sub_comp (ψ ψ' : E.Hom F) (φ : D.Hom E) :
    (ψ - ψ').comp φ = ψ.comp φ - ψ'.comp φ := rfl

lemma comp_sub (ψ : E.Hom F) (φ φ' : D.Hom E) :
    ψ.comp (φ - φ') = ψ.comp φ - ψ.comp φ' := by ext; simp

@[simp] lemma neg_comp (ψ : E.Hom F) (φ : D.Hom E) :
    (-ψ).comp φ = -ψ.comp φ := rfl

@[simp] lemma comp_neg (ψ : E.Hom F) (φ : D.Hom E) :
    ψ.comp (-φ) = -ψ.comp φ := by ext; simp

lemma sum_comp (s : Finset ι) (ψ : ι → E.Hom F) (φ : D.Hom E) :
    (∑ i ∈ s, ψ i).comp φ = ∑ i ∈ s, (ψ i).comp φ := by ext; simp

lemma comp_sum (ψ : E.Hom F) (s : Finset ι) (φ : ι → D.Hom E) :
    ψ.comp (∑ i ∈ s, φ i) = ∑ i ∈ s, ψ.comp (φ i) := by ext; simp

def Injective (φ : D.Hom E) : Prop := ∀ t, (φ.tier t).Injective
def Surjective (φ : D.Hom E) : Prop := ∀ t, (φ.tier t).Surjective
def Bijective (φ : D.Hom E) : Prop := ∀ t, (φ.tier t).Bijective

variable (φ : D.Hom E) (ψ : E.Hom F)

def Exact : Prop := ∀ t, (φ.tier t).Exact (ψ.tier t)
def LExact : Prop := ∀ t, (φ.tier t).LExact (ψ.tier t)
def RExact : Prop := ∀ t, (φ.tier t).RExact (ψ.tier t)
def Short : Prop := ∀ t, (φ.tier t).Short (ψ.tier t)

def iso (h : φ.Bijective) : D.Iso E where
  tier t := (φ.tier t).iso (h t)
  comm := φ.comm

variable {φ ψ}

lemma Injective.comp (hψ : ψ.Injective) (hφ : φ.Injective) :
    (ψ.comp φ).Injective := fun t => (hψ t).comp (hφ t)

lemma Injective.of_comp (h : (ψ.comp φ).Injective) : φ.Injective :=
  fun t => Rep.Hom.Injective.of_comp (ψ := ψ.tier t) (h t)

lemma Injective.cancel (h : ψ.Injective) {φ' : D.Hom E}
    (e : ψ.comp φ = ψ.comp φ') : φ = φ' :=
  ext_tier fun t => (h t).cancel (congrArg (·.tier t) e)

lemma Surjective.comp (hψ : ψ.Surjective) (hφ : φ.Surjective) :
    (ψ.comp φ).Surjective := fun t => (hψ t).comp (hφ t)

lemma Surjective.of_comp (h : (ψ.comp φ).Surjective) : ψ.Surjective :=
  fun t => Rep.Hom.Surjective.of_comp (φ := φ.tier t) (h t)

lemma Surjective.cancel (h : φ.Surjective) {ψ' : E.Hom F}
    (e : ψ.comp φ = ψ'.comp φ) : ψ = ψ' :=
  ext_tier fun t => (h t).cancel (congrArg (·.tier t) e)

lemma Exact.comp_zero (h : φ.Exact ψ) : ψ.comp φ = 0 :=
  ext_tier fun t => (h t).comp_zero

lemma LExact.left (h : φ.LExact ψ) : φ.Injective := fun t => (h t).left
lemma LExact.right (h : φ.LExact ψ) : φ.Exact ψ := fun t => (h t).right
lemma RExact.left (h : φ.RExact ψ) : φ.Exact ψ := fun t => (h t).left
lemma RExact.right (h : φ.RExact ψ) : ψ.Surjective := fun t => (h t).right
lemma Short.lexact (h : φ.Short ψ) : φ.LExact ψ := fun t => (h t).lexact
lemma Short.rexact (h : φ.Short ψ) : φ.RExact ψ := fun t => (h t).rexact

end Hom

namespace Iso

def refl (D : Family Q Y) : D.Iso D where
  tier _ := .refl _
  comm := D.id.comm

variable (u : D.Iso E)

def hom : D.Hom E where
  tier t := (u.tier t).hom
  comm := u.comm

lemma bijective : u.hom.Bijective := fun t => (u.tier t).bijective
lemma injective : u.hom.Injective := fun t => (u.tier t).injective
lemma surjective : u.hom.Surjective := fun t => (u.tier t).surjective

def trans (v : E.Iso F) : D.Iso F where
  tier t := (u.tier t).trans (v.tier t)
  comm := (v.hom.comp u.hom).comm

def symm : E.Iso D where
  tier t := (u.tier t).symm
  comm e {x y z} s := by
    have h : Sq (D.pads.split e s).hom (E.pads.split e s).hom
        ((u.tier e.dst).app z).hom
        (((u.tier e.src).app x).tens (.refl ((Y.layer e.layer).obj y))).hom :=
      ⟨u.comm e s⟩
    have k := h.hinv.w
    rw [Obj.Iso.tens_symm, Obj.Iso.symm_refl] at k
    exact k

@[simp] lemma hom_tier (t) : u.hom.tier t = (u.tier t).hom := rfl
@[simp] lemma symm_tier (t) : u.symm.tier t = (u.tier t).symm := rfl
@[simp] lemma refl_tier (t) : (refl D).tier t = .refl _ := rfl
@[simp] lemma trans_tier (v : E.Iso F) (t) :
    (u.trans v).tier t = (u.tier t).trans (v.tier t) := rfl

lemma refl_hom : (refl D).hom = D.id := rfl
lemma trans_hom (v : E.Iso F) : (u.trans v).hom = v.hom.comp u.hom := rfl

@[simp] lemma symm_hom_comp : u.symm.hom.comp u.hom = D.id :=
  Hom.ext_tier fun t => (u.tier t).symm_hom_comp

@[simp] lemma hom_symm_comp : u.hom.comp u.symm.hom = E.id :=
  Hom.ext_tier fun t => (u.tier t).hom_symm_comp

end Iso

end OAI.NumberTheory.BSD.C05.Family
