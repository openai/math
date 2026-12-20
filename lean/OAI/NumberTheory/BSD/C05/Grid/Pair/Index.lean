module

public import OAI.NumberTheory.BSD.C05.QEmb.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C05

abbrev DPair (α β : Type) : Bool → Type := Bool.rec α β

instance {α β : Type} [Finite α] [Finite β] (b : Bool) : Finite (DPair α β b) := by
  cases b
  · exact ‹Finite α›
  · exact ‹Finite β›

abbrev DPure (α : Type) : Bool → Type := fun _ => α

abbrev DSum (ι κ : Bool → Type) : Bool → Type := fun b => ι b ⊕ κ b

section
variable (ι κ σ : Bool → Type)

abbrev DInc := ∀ b : Bool, ι b ↪ κ b

abbrev DEquiv := ∀ b : Bool, ι b ≃ κ b

abbrev DEmb := ∀ b : Bool, QEmb (ι b) (κ b)

abbrev DIso := ∀ b : Bool, QIso (ι b) (κ b)

abbrev DSplit := DIso (DSum ι κ) σ

end

/-- Pair of elements by color (e.g. `show DWidth ι from dpair A B`). -/
def dpair {α : Bool → Sort*} (x : α false) (y : α true) : ∀ b, α b := Bool.rec x y

@[simp] theorem dpair_false {α : Bool → Sort*} (x : α false) (y : α true) :
    dpair (α := α) x y false = x := rfl

@[simp] theorem dpair_true {α : Bool → Sort*} (x : α false) (y : α true) :
    dpair (α := α) x y true = y := rfl

theorem dpair_ext {α : Bool → Sort*} {f g : ∀ b, α b}
    (h : f false = g false) (k : f true = g true) : f = g :=
  funext (dpair h k)

theorem dpair_eta {α : Bool → Sort*} (f : ∀ b, α b) : dpair (f false) (f true) = f :=
  dpair_ext rfl rfl

variable {ι κ σ τ : Bool → Type}

namespace DInc

def refl (ι : Bool → Type) : DInc ι ι :=
  fun b => .refl (ι b)

@[simp] theorem refl_apply (ι : Bool → Type) (b : Bool) :
    refl ι b = .refl (ι b) := rfl

def trans (e : DInc ι κ) (d : DInc κ σ) : DInc ι σ :=
  fun b => (e b).trans (d b)

@[simp] theorem trans_apply (e : DInc ι κ) (d : DInc κ σ) (b : Bool) :
    trans e d b = (e b).trans (d b) := rfl

def toEmb [∀ b, Finite (ι b)] (e : DInc ι κ) : DEmb ι κ :=
  fun b => QEmb.pad (e b)

@[simp] theorem toEmb_apply [∀ b, Finite (ι b)] (e : DInc ι κ) (b : Bool) :
    toEmb e b = QEmb.pad (e b) := rfl

def inl : DInc ι (DSum ι κ) :=
  fun _ => .inl

@[simp] theorem inl_apply (b : Bool) :
    (inl : DInc ι (DSum ι κ)) b = .inl := rfl

def inr : DInc κ (DSum ι κ) :=
  fun _ => .inr

@[simp] theorem inr_apply (b : Bool) :
    (inr : DInc κ (DSum ι κ)) b = .inr := rfl

def block (e : DInc ι σ) (d : DInc κ τ) : DInc (DSum ι κ) (DSum σ τ) :=
  fun b => (e b).sumMap (d b)

@[simp] theorem block_apply (e : DInc ι σ) (d : DInc κ τ) (b : Bool) :
    block e d b = (e b).sumMap (d b) := rfl

def left (e : DInc (DSum ι κ) σ) : DInc ι σ :=
  fun b => Function.Embedding.inl.trans (e b)

@[simp] theorem left_apply (e : DInc (DSum ι κ) σ) (b : Bool) :
    left e b = Function.Embedding.inl.trans (e b) := rfl

def right (e : DInc (DSum ι κ) σ) : DInc κ σ :=
  fun b => Function.Embedding.inr.trans (e b)

@[simp] theorem right_apply (e : DInc (DSum ι κ) σ) (b : Bool) :
    right e b = Function.Embedding.inr.trans (e b) := rfl

end DInc

namespace DEquiv

def refl (ι : Bool → Type) : DEquiv ι ι :=
  fun b => .refl (ι b)

@[simp] theorem refl_apply (ι : Bool → Type) (b : Bool) :
    refl ι b = .refl (ι b) := rfl

def trans (e : DEquiv ι κ) (d : DEquiv κ σ) : DEquiv ι σ :=
  fun b => (e b).trans (d b)

@[simp] theorem trans_apply (e : DEquiv ι κ) (d : DEquiv κ σ) (b : Bool) :
    trans e d b = (e b).trans (d b) := rfl

def symm (e : DEquiv ι κ) : DEquiv κ ι :=
  fun b => (e b).symm

@[simp] theorem symm_apply (e : DEquiv ι κ) (b : Bool) :
    symm e b = (e b).symm := rfl

def toInc (e : DEquiv ι κ) : DInc ι κ :=
  fun b => (e b).toEmbedding

@[simp] theorem toInc_apply (e : DEquiv ι κ) (b : Bool) :
    toInc e b = (e b).toEmbedding := rfl

def toIso [∀ b, Finite (ι b)] (e : DEquiv ι κ) : DIso ι κ :=
  fun b => QIso.reindex (e b)

@[simp] theorem toIso_apply [∀ b, Finite (ι b)] (e : DEquiv ι κ) (b : Bool) :
    toIso e b = QIso.reindex (e b) := rfl

def block (e : DEquiv ι σ) (d : DEquiv κ τ) : DEquiv (DSum ι κ) (DSum σ τ) :=
  fun b => (e b).sumCongr (d b)

@[simp] theorem block_apply (e : DEquiv ι σ) (d : DEquiv κ τ) (b : Bool) :
    block e d b = (e b).sumCongr (d b) := rfl

def sumComm (ι κ : Bool → Type) : DEquiv (DSum ι κ) (DSum κ ι) :=
  fun b => .sumComm (ι b) (κ b)

@[simp] theorem sumComm_apply (ι κ : Bool → Type) (b : Bool) :
    sumComm ι κ b = .sumComm (ι b) (κ b) := rfl

def sumAssoc (ι κ σ : Bool → Type) : DEquiv (DSum (DSum ι κ) σ) (DSum ι (DSum κ σ)) :=
  fun b => .sumAssoc (ι b) (κ b) (σ b)

@[simp] theorem sumAssoc_apply (ι κ σ : Bool → Type) (b : Bool) :
    sumAssoc ι κ σ b = .sumAssoc (ι b) (κ b) (σ b) := rfl

end DEquiv

namespace DEmb

def id (ι : Bool → Type) [∀ b, Finite (ι b)] : DEmb ι ι :=
  fun b => .id (ι b)

@[simp] theorem id_apply (ι : Bool → Type) [∀ b, Finite (ι b)] (b : Bool) :
    id ι b = .id (ι b) := rfl

variable [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]

def comp (e : DEmb κ σ) (d : DEmb ι κ) : DEmb ι σ :=
  fun b => (e b).comp (d b)

@[simp] theorem comp_apply (e : DEmb κ σ) (d : DEmb ι κ) (b : Bool) :
    comp e d b = (e b).comp (d b) := rfl

def left (e : DEmb (DSum ι κ) σ) : DEmb ι σ :=
  fun b => (e b).left

@[simp] theorem left_apply (e : DEmb (DSum ι κ) σ) (b : Bool) :
    left e b = (e b).left := rfl

def right (e : DEmb (DSum ι κ) σ) : DEmb κ σ :=
  fun b => (e b).right

@[simp] theorem right_apply (e : DEmb (DSum ι κ) σ) (b : Bool) :
    right e b = (e b).right := rfl

variable [∀ b, Finite (σ b)] [∀ b, Finite (τ b)]

def block (e : DEmb ι σ) (f : DEmb κ τ) : DEmb (DSum ι κ) (DSum σ τ) :=
  fun b => (e b).block (f b)

@[simp] theorem block_apply (e : DEmb ι σ) (f : DEmb κ τ) (b : Bool) :
    block e f b = (e b).block (f b) := rfl

end DEmb

namespace DIso

def id (ι : Bool → Type) [∀ b, Finite (ι b)] : DIso ι ι :=
  fun b => .id (ι b)

@[simp] theorem id_apply (ι : Bool → Type) [∀ b, Finite (ι b)] (b : Bool) :
    id ι b = .id (ι b) := rfl

def toEmb (e : DIso ι κ) : DEmb ι κ :=
  fun b => (e b).toQEmb

@[simp] theorem toEmb_apply (e : DIso ι κ) (b : Bool) :
    toEmb e b = (e b).toQEmb := rfl

variable [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]

def comp (e : DIso κ σ) (d : DIso ι κ) : DIso ι σ :=
  fun b => (e b).comp (d b)

@[simp] theorem comp_apply (e : DIso κ σ) (d : DIso ι κ) (b : Bool) :
    comp e d b = (e b).comp (d b) := rfl

def left (e : DIso (DSum ι κ) σ) : DEmb ι σ :=
  fun b => (e b).left

@[simp] theorem left_apply (e : DIso (DSum ι κ) σ) (b : Bool) :
    left e b = (e b).left := rfl

def right (e : DIso (DSum ι κ) σ) : DEmb κ σ :=
  fun b => (e b).right

@[simp] theorem right_apply (e : DIso (DSum ι κ) σ) (b : Bool) :
    right e b = (e b).right := rfl

def symm (e : DIso ι κ) : DIso κ ι :=
  fun b => (e b).symm

@[simp] theorem symm_apply (e : DIso ι κ) (b : Bool) :
    symm e b = (e b).symm := rfl

def dual (e : DIso ι κ) : DIso ι κ :=
  fun b => (e b).dual

@[simp] theorem dual_apply (e : DIso ι κ) (b : Bool) :
    dual e b = (e b).dual := rfl

variable [∀ b, Finite (σ b)] [∀ b, Finite (τ b)]

def block (e : DIso ι σ) (f : DIso κ τ) : DIso (DSum ι κ) (DSum σ τ) :=
  fun b => (e b).block (f b)

@[simp] theorem block_apply (e : DIso ι σ) (f : DIso κ τ) (b : Bool) :
    block e f b = (e b).block (f b) := rfl

end DIso

/-! ### Basic rewrite lemmas

Not simp lemmas. For further goals on pairs, the typical idiom is
`funext b; simp [single-axis lemmas]`, or `exact funext fun b => ...`.
-/

namespace DInc

theorem trans_assoc (e : DInc ι κ) (d : DInc κ σ) (c : DInc σ τ) :
    (e.trans d).trans c = e.trans (d.trans c) := rfl

theorem trans_refl (e : DInc ι κ) : e.trans (.refl κ) = e := rfl

theorem refl_trans (e : DInc ι κ) : (refl ι).trans e = e := rfl

theorem refl_toEmb [∀ b, Finite (ι b)] : (refl ι).toEmb = .id _ := rfl

theorem trans_toEmb [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] (e : DInc ι κ) (d : DInc κ σ) :
    (e.trans d).toEmb = d.toEmb.comp e.toEmb :=
  funext fun b => (QEmb.pad_trans (e b) (d b)).symm

end DInc

namespace DEquiv

theorem symm_trans_self (e : DEquiv ι κ) : e.symm.trans e = .refl κ :=
  funext fun b => Equiv.symm_trans_self (e b)

theorem self_trans_symm (e : DEquiv ι κ) : e.trans e.symm = .refl ι :=
  funext fun b => Equiv.self_trans_symm (e b)

theorem toIso_toEmb [∀ b, Finite (ι b)] (e : DEquiv ι κ) :
    e.toIso.toEmb = e.toInc.toEmb := rfl

end DEquiv

namespace DEmb
variable [∀ b, Finite (ι b)]

theorem comp_id (e : DEmb ι κ) : e.comp (.id ι) = e :=
  funext fun b => QEmb.comp_id (e b)

variable [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]

theorem id_comp (e : DEmb ι κ) : (id κ).comp e = e :=
  funext fun b => QEmb.id_comp (e b)

theorem comp_assoc (e : DEmb σ τ) (d : DEmb κ σ) (c : DEmb ι κ) :
    (e.comp d).comp c = e.comp (d.comp c) :=
  funext fun b => QEmb.comp_assoc (e b) (d b) (c b)

end DEmb

namespace DIso
variable [∀ b, Finite (ι b)]

theorem comp_id (e : DIso ι κ) : e.comp (.id ι) = e :=
  funext fun b => QIso.comp_id (e b)

variable [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]

theorem id_comp (e : DIso ι κ) : (id κ).comp e = e :=
  funext fun b => QIso.id_comp (e b)

theorem comp_assoc (e : DIso σ τ) (d : DIso κ σ) (c : DIso ι κ) :
    (e.comp d).comp c = e.comp (d.comp c) :=
  funext fun b => QIso.comp_assoc (e b) (d b) (c b)

theorem id_toEmb : (id ι).toEmb = .id ι := rfl

omit [∀ b, Finite (σ b)] in
theorem comp_toEmb (e : DIso κ σ) (d : DIso ι κ) :
    (e.comp d).toEmb = e.toEmb.comp d.toEmb := rfl

theorem symm_comp (e : DIso ι κ) : e.symm.comp e = .id ι :=
  funext fun b => QIso.symm_comp (e b)

theorem comp_symm (e : DIso ι κ) : e.comp e.symm = .id κ :=
  funext fun b => QIso.comp_symm (e b)

theorem symm_symm (e : DIso ι κ) : e.symm.symm = e :=
  funext fun b => QIso.symm_symm (e b)

end DIso

end OAI.NumberTheory.BSD.C05
