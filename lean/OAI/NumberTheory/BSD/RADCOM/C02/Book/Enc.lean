module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Flags
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open BookData

/-- Finite with power-of-two cardinal. -/
def Binary (α : Type*) : Prop := ∃ n : ℕ, Nat.card α = 2 ^ n

namespace Binary

variable {α β : Type*}

lemma card_pos (h : Binary α) : 0 < Nat.card α := by
  obtain ⟨n, e⟩ := h
  rw [e]; exact pow_pos (by decide) _

lemma finite (h : Binary α) : Finite α := (Nat.card_pos_iff.mp h.card_pos).2

lemma nonempty (h : Binary α) : Nonempty α := (Nat.card_pos_iff.mp h.card_pos).1

lemma equiv (h : Binary α) (e : α ≃ β) : Binary β :=
  h.imp fun _ hn => (Nat.card_congr e.symm).trans hn

lemma unique (α : Type*) [Unique α] : Binary α := ⟨0, by simp⟩

lemma bool : Binary Bool := ⟨1, by simp⟩

lemma wire (n : ℕ) : Binary (Wire n) := ⟨n, Wire.card _⟩

lemma prod (h : Binary α) (k : Binary β) : Binary (α × β) := by
  obtain ⟨m,em⟩ := h; obtain ⟨n,en⟩ := k
  exact ⟨m+n, by rw [Nat.card_prod, pow_add, em, en]⟩

lemma pi {β : α → Type*} [Finite α] (h : ∀ i, Binary (β i)) : Binary (∀ i, β i) := by
  cases nonempty_fintype α
  choose n e using h
  exact ⟨∑ i, n i, by rw [Nat.card_pi]; simp_rw [e, Finset.prod_pow_eq_pow_sum]⟩

lemma arrow (h : Binary β) (α : Type*) [Finite α] : Binary (α → β) := pi fun _ => h

lemma labeling (h : Binary α) : ∃ n : ℕ, Nonempty (α ≃ Wire n) := by
  have := h.finite
  obtain ⟨n,e⟩ := h
  exact ⟨n, Finite.card_eq.mp (e.trans (Wire.card n).symm)⟩

end Binary

namespace Coh.Book
open Sheet OAI.NumberTheory.HeckeWeil Information ProbabilityTheory
open scoped Real
variable {W : Coh} [W.Metric] (B : W.Book)

/-- Encoding a finite label alphabet as a binary register. -/
structure Enc (α : Type) where
  n : ℕ
  label : α ≃ Wire n
  box : W.C.Ob
  link : W.C.Arr
  on : link :ₒ box ⟶ B.bit ^ n
  iso : link.Iso

variable {α β : Type}

def decode {n} (label : α ≃ Wire n) : B.Enc α where
  n := n
  label := label
  box := B.bit ^ n
  link := (B.bit ^ n).id
  on := by wt
  iso := by wt

def encode (h : Binary α) : B.Enc α :=
  B.decode h.labeling.choose_spec.some

def unit : B.Enc Unit where
  n := 0
  label := Equiv.ofUnique _ _
  box := 1
  link := (1 : W.C.Ob).id
  on := by rw [pow_zero]; wt
  iso := by wt

@[simp] lemma box_unit : B.unit.box = 1 := rfl

namespace Enc
variable {B} (e : B.Enc α)

section
include e
lemma binary : Binary α := (Binary.wire e.n).equiv e.label.symm
lemma finite : Finite α := e.binary.finite
lemma nonempty : Nonempty α := e.binary.nonempty
end

def prod (f : B.Enc β) : B.Enc (α × β) where
  n := e.n + f.n
  label := (e.label.prodCongr f.label).trans (Wire.zip rfl)
  box := e.box * f.box
  link := e.link * f.link
  on := by rw [pow_add]; exact e.on.mul f.on
  iso := by exact e.iso.mul f.iso

@[simp] lemma box_prod (f : B.Enc β) : (e.prod f).box = e.box * f.box := rfl

/-- Relabel while keeping the same box. -/
def relabel (g : α ≃ β) : B.Enc β :=
  { e with label := g.symm.trans e.label }

@[simp] lemma box_relabel (g : α ≃ β) : (e.relabel g).box = e.box := rfl

/-- Use an isomorphic box. -/
def move {A : W.C.Ob} (j : W.C.Arr) (h : j :ₒ A ⟶ e.box) (i : j.Iso) : B.Enc α :=
  { e with
    box := A, link := e.link ⊚ j, on := by exact e.on.comp h,
    iso := by have := e.on; have := e.iso; wt }

@[simp] lemma box_move {A : W.C.Ob} (j : W.C.Arr) (h : j :ₒ A ⟶ e.box) (i : j.Iso) :
    (e.move j h i).box = A := rfl

/-! ### Actions and readings -/

/-- Extend the book action to heterogeneous wire lengths (necessarily equal). -/
def perm (B : W.Book) {n m} (g : Wire n ≃ Wire m) : W.C.Arr :=
  B.perm (g.trans (Equiv.cast (congrArg Wire (Wire.eq g).symm)))

opaque arrowAux (f : B.Enc β) (g : α ≃ β) :
    {a // a = (f.link.inv ⊚ perm B (e.label.symm.trans (g.trans f.label)) ⊚ e.link).back} :=
  ⟨_, rfl⟩

/-- Action on boxes (**contravariant**). -/
def arrow (f : B.Enc β) (g : α ≃ β) : W.C.Back.Arr :=
  (e.arrowAux f g).val

/-- Dualizing a flag by taking annihilators and negating scores. -/
def flip {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
    (x : X.Flag) : C.Back.NFlag :=
  X.back.flag fun t => X.perp
    (⨆ s > -t, (AR.cut x s : Set.Iic X.full) : Set.Iic X.full).val

opaque readAux (r : α → β) :
    {x // x = (W.Harr e.link.back).act (flip ((B.page e.n).read (r ∘ e.label.symm)))} :=
  ⟨_, rfl⟩

/-- Score flag of a balanced reading. -/
def read (r : α → β) : W.G.Back.NFlag :=
  (e.readAux r).val

/-! ### API -/

class Laws (B : W.Book) : Prop where
  register {α : Type} (e : B.Enc α) : W.Register e.box
  rank {α : Type} (e : B.Enc α) : W.r e.box = 1
  arrow_on {α β : Type} (e : B.Enc α) (f : B.Enc β)
      (g : α ≃ β) : e.arrow f g :ₒ f.box.back ⟶ e.box.back
  arrow_iso {α β : Type} (e : B.Enc α) (f : B.Enc β) (g : α ≃ β) : (e.arrow f g).Iso
  arrow_refl {α : Type} (e : B.Enc α) : e.arrow e (Equiv.refl _) = e.box.back.id
  arrow_trans {α β γ : Type} (e : B.Enc α) (f : B.Enc β) (h : B.Enc γ) (g : α ≃ β) (k : β ≃ γ) :
    e.arrow h (g.trans k) = e.arrow f g ⊚ f.arrow h k
  arrow_symm {α β : Type} (e : B.Enc α) (f : B.Enc β) (g : α ≃ β) :
    f.arrow e g.symm = (e.arrow f g).inv
  arrow_prod {α β α' β' : Type} (e : B.Enc α) (f : B.Enc β) (e' : B.Enc α') (f' : B.Enc β')
      (g : α ≃ α') (k : β ≃ β') :
    (e.prod f).arrow (e'.prod f') (g.prodCongr k) = e.arrow e' g * f.arrow f' k
  arrow_prodComm {α β : Type} (e : B.Enc α) (f : B.Enc β) :
    (e.prod f).arrow (f.prod e) (Equiv.prodComm _ _) = f.box.back.swap e.box.back
  arrow_prodAssoc {α β γ : Type} (e : B.Enc α) (f : B.Enc β) (h : B.Enc γ) :
    ((e.prod f).prod h).arrow (e.prod (f.prod h)) (Equiv.prodAssoc _ _ _) =
      ((e.box * f.box) * h.box).back.id
  arrow_prodPUnit {α : Type} (e : B.Enc α) :
    (e.prod B.unit).arrow e (Equiv.prodPUnit _) = e.box.back.id
  arrow_punitProd {α : Type} (e : B.Enc α) :
    (B.unit.prod e).arrow e (Equiv.punitProd _) = e.box.back.id
  arrow_relabel {α β : Type} (e : B.Enc α) (g : α ≃ β) :
    e.arrow (e.relabel g) g = e.box.back.id
  arrow_move {α : Type} (e : B.Enc α) {A : W.C.Ob} (j : W.C.Arr) (hj : j :ₒ A ⟶ e.box) (i : j.Iso) :
    (e.move j hj i).arrow e (Equiv.refl _) = j.back
  act_read {α β γ : Type} (e : B.Enc α) (f : B.Enc β) (g : α ≃ β) {r : β → γ} (hr : Uniform r) :
    (W.Harr (e.arrow f g)).act (f.read r) = e.read (r ∘ g)
  host_read {α β : Type} (e : B.Enc α) (r : α → β) : (e.read r).host = W.H e.box
  read_eq {α β γ : Type} (e : B.Enc α) {r : α → β} {s : α → γ} (hr : Uniform r) (hs : Uniform s)
      (hrs : ∀ a b, r a = r b ↔ s a = s b) :
    e.read r = e.read s
  read_map {α β γ : Type} (e : B.Enc α) {r : α → β} (hr : Uniform r) (g : β ≃ γ) :
    e.read (fun a => g (r a)) = e.read r
  read_joint {α β γ : Type} (e : B.Enc α)
      {r : α → β} {s : α → γ} (hrs : Uniform (fun a => (r a, s a))) :
    e.read (fun a => (r a, s a)) = e.read r + e.read s
  read_subsingleton {α β : Type} (e : B.Enc α) [Subsingleton β] (r : α → β) :
    e.read r = (W.H e.box).anchor 0
  read_fst {α β γ : Type} (e : B.Enc α) (f : B.Enc β) {r : α → γ} (hr : Uniform r) :
    (e.prod f).read (fun z => r z.1) = (e.read r).rr (W.H f.box)
  read_snd {α β γ : Type} (e : B.Enc α) (f : B.Enc β) {r : β → γ} (hr : Uniform r) :
    (e.prod f).read (fun z => r z.2) = (f.read r).ll (W.H e.box)
  read_prod {α β α' β' : Type} (e : B.Enc α) (f : B.Enc β)
      {r : α → α'} {s : β → β'} (hr : Uniform r) (hs : Uniform s) :
    (e.prod f).read (fun z => (r z.1, s z.2)) = e.read r * f.read s
  freeF_read {α β : Type} (e : B.Enc α) {r : α → β} (hr : Uniform r) :
    W.FreeF e.box (e.read r)
  law_read {α β : Type} (e : B.Enc α) {r : α → β} (hr : Uniform r) :
    (e.read r).law = gaussianReal 0 (Real.log (Nat.card β)).toNNReal
  mean_read {α β : Type} (e : B.Enc α) {r : α → β} (hr : Uniform r) :
    (e.read r).mean = 0
  size_read {α β : Type} (e : B.Enc α) {r : α → β} (hr : Uniform r) :
    (e.read r).size = √(Real.log (Nat.card β))
  opp_read {α β : Type} (e : B.Enc α) {r : α → β} (hr : Uniform r) :
    ∃ y, W.FreeF e.box y ∧ y.law = (e.read r).law ∧
      e.read r + y = (W.H e.box).anchor 0
  compl_read {α β : Type} (e : B.Enc α) {r : α → β} (hr : Uniform r) :
    ∃ Y : ℝ → W.G.Back.Cut, Monotone Y ∧ ∀ t, W.Free e.box (Y t) ∧
      Disjoint ((e.read r).cut t) (Y t) ∧
      (e.read r).cut t ⊔ Y t = (W.H e.box).full
  displ_read {α β γ : Type} (e : B.Enc α)
      {r : α → β} {s : α → γ} (hr : Uniform r) (hs : Uniform s) :
    (e.read r).displ (e.read s) =
      gaussianReal 0 ((e.read r).d₂ (e.read s) ^ 2).toNNReal
  d₂_le_info {α β : Type} (e : B.Enc α)
      [AddCommGroup β] {r s : α → β} (hr : Uniform r) (hs : Uniform s) :
    (e.read r).d₂ (e.read s) ≤ 8 * √(info (fun a => r a - s a))
  d₂_sq_le {α β : Type} (e : B.Enc α) {r s : α → β} (hr : Uniform r) (hs : Uniform s)
      {δ v : ℝ} (hδ : 0 < δ) (hv : Nat.card β ≤ v) :
    (e.read r).d₂ (e.read s) ^ 2 ≤
      64 * (δ + prob (fun a => r a ≠ s a) * (Real.log v - Real.log δ))
  d₂_le {α β : Type} (e : B.Enc α) {r s : α → β} (hr : Uniform r) (hs : Uniform s) :
    (e.read r).d₂ (e.read s) ≤
      1000 * (Real.log (Nat.card β) + 1) * √(√(prob (fun a => r a ≠ s a)))

attribute [wt] Laws.arrow_on Laws.arrow_iso Laws.host_read

export Laws (register rank arrow_on arrow_iso arrow_refl arrow_trans arrow_symm arrow_prod
  arrow_prodComm arrow_prodAssoc arrow_prodPUnit arrow_punitProd arrow_relabel arrow_move
  act_read host_read read_eq read_map read_joint read_subsingleton read_fst read_snd
  read_prod freeF_read law_read mean_read size_read opp_read compl_read displ_read d₂_le_info
  d₂_sq_le d₂_le)

end Enc

class EncAPI : Prop where
  laws {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] (B : W.Book) : Enc.Laws B

attribute [instance] EncAPI.laws

end Coh.Book
end OAI.NumberTheory.BSD.RADCOM
