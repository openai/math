module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistControl

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {ι κ : Type} {u : ι → ℝ} {v : κ → ℝ}
variable {P : Type*} [AddCommGroup P] [Controls P]

namespace Controlled

theorem zero : Controlled u (0 : ι → P) := const u 0

theorem sum {K : Type*} (s : Finset K) {f : K → ι → P}
    (h : ∀ k ∈ s, Controlled u (f k)) :
    Controlled u (fun i => ∑ k ∈ s, f k i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const u (0 : P)
  | insert _ _ hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa [hi] using h.1.add (ih h.2)

theorem sup [Lattice P] [ControlsLattice P] {f g : ι → P}
    (hf : Controlled u f) (hg : Controlled u g) :
    Controlled u (fun i => f i ⊔ g i) :=
  ControlsLattice.sup hf hg

theorem inf [Lattice P] [ControlsLattice P] {f g : ι → P}
    (hf : Controlled u f) (hg : Controlled u g) :
    Controlled u (fun i => f i ⊓ g i) :=
  ControlsLattice.inf hf hg

theorem mass_expLin [PartialOrder P] [Mass P ℝ] [ControlsMass P] {f : ι → P}
    (hf : Controlled u f) : ExpLin u (fun i => mass (f i)) :=
  ControlsMass.mass_control hf

theorem rev [PartialOrder P] [SeamFlip P] [ControlsFlip P] {f : ι → P}
    (hf : Controlled u f) : Controlled u (fun i => rev (f i)) :=
  ControlsFlip.rev_control hf

theorem smul [Module ℝ P] [ControlsSMul P] {f : ι → P}
    (hf : Controlled u f) {c : ι → ℝ} (hc : ExpLin u c) :
    Controlled u (fun i => c i • f i) :=
  ControlsSMul.smul_control hc hf

/-- A pointwise choice among finitely many controlled families. -/
theorem select {K : Type*} [Fintype K] {x : K → ι → P} (h : ∀ k, Controlled u (x k))
    {f : ι → P} (hf : ∀ i, ∃ k, x k i = f i) : Controlled u f := by
  classical
  choose k hk using hf
  have hsum : Controlled u (fun i => ∑ j, if j = k i then x j i else 0) := by
    apply sum (f := fun j i => if j = k i then x j i else 0)
    exact fun j _ => (h j).ite (const _ _) _
  exact hsum.congr (fun i => by simp [hk])

theorem of_finite_range {f : ι → P} (h : (Set.range f).Finite) : Controlled u f := by
  let := h.fintype
  exact select (fun x : Set.range f => const u x.val) (fun _ => ⟨⟨_,_,rfl⟩, rfl⟩)

end Controlled
variable {Q : Type*} [AddCommGroup Q] [Controls Q]

def PreservesControls (f : P → Q) : Prop :=
  ∀ ⦃ι : Type⦄ ⦃u : ι → ℝ⦄ ⦃x : ι → P⦄, Controlled u x → Controlled u (fun i => f (x i))

namespace Ctrl

def map (f : P → Q) (hf : PreservesControls f) (x : Ctrl u P) : Ctrl u Q :=
  ⟨_,hf x.controlled⟩

@[simp] theorem map_apply (f : P → Q) (hf : PreservesControls f) (x : Ctrl u P) (i) :
    map f hf x i = f (x i) := rfl

def piece (p : ι → Prop) [DecidablePred p] (x y : Ctrl u P) : Ctrl u P :=
  ⟨_,x.controlled.ite y.controlled p⟩

@[simp] theorem piece_apply (p : ι → Prop) [DecidablePred p] (x y : Ctrl u P) (i) :
    piece p x y i = if p i then x i else y i := rfl

@[simp] theorem eval_apply (i : ι) (x : Ctrl u P) : eval u i x = x i := rfl

theorem apart_def [Apart P] (x y : Ctrl u P) : apart x y ↔ ∀ i, apart (x i) (y i) :=
  Iff.rfl

theorem mem_nulls [Nulls P] (x : Ctrl u P) :
    x ∈ nulls (Ctrl u P) ↔ ∀ i, x i ∈ nulls P := Iff.rfl

variable [PartialOrder P]

def evalOrderHom (u : ι → ℝ) (i : ι) : Ctrl u P →+o P where
  __ := eval u i
  monotone' := fun _ _ h => h i

@[simp] theorem evalOrderHom_apply (i : ι) (x : Ctrl u P) :
    evalOrderHom u i x = x i := rfl

def constOrderHom (u : ι → ℝ) : P →+o Ctrl u P where
  __ := const u
  monotone' := fun _ _ h _ => h

@[simp] theorem constOrderHom_apply (x : P) :
    constOrderHom u x = const u x := rfl

def reindexOrderHom (r : κ → ι) (hr : Lin v (u ∘ r)) : Ctrl u P →+o Ctrl v P where
  __ := reindex r hr
  monotone' := fun _ _ h _ => h _

@[simp] theorem reindexOrderHom_apply (r : κ → ι) (hr : Lin v (u ∘ r)) (x : Ctrl u P) :
    reindexOrderHom r hr x = reindex r hr x := rfl

variable [PartialOrder Q]

def mapOrderHom (u : ι → ℝ) (f : P →+o Q) (hf : PreservesControls f) :
    Ctrl u P →+o Ctrl u Q where
  toFun := map f hf
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  monotone' := fun _ _ h _ => f.monotone' (h _)

@[simp] theorem mapOrderHom_apply (f : P →+o Q) (hf : PreservesControls f) (x : Ctrl u P) :
    mapOrderHom u f hf x = map f hf x := rfl

end Ctrl

namespace SwitchPair

structure Controlled (u : ι → ℝ) (t : ι → SwitchPair P) : Prop where
  plus (b : Bool) : P2.Controlled u (fun i => (t i).plus b)
  minus (b : Bool) : P2.Controlled u (fun i => (t i).minus b)

variable (t : SwitchPair (Ctrl u P))

def eval (i : ι) : SwitchPair P :=
  ⟨fun b => t.plus b i, fun b => t.minus b i⟩
@[simp] theorem eval_plus (i b) : (t.eval i).plus b = t.plus b i := rfl
@[simp] theorem eval_minus (i b) : (t.eval i).minus b = t.minus b i := rfl
theorem eval_part (i b) : (t.eval i).part b = t.part b i := rfl
theorem eval_total (i) : (t.eval i).total = t.total i := rfl

theorem controlled_eval : Controlled u t.eval where
  plus b := (t.plus b).controlled
  minus b := (t.minus b).controlled

theorem fits_ctrl_iff [PartialOrder P] [Apart P] [Nulls P] (x : Ctrl u P) :
    t.Fits x ↔ ∀ i, (t.eval i).Fits (x i) :=
  ⟨fun h i => ⟨fun _ => h.plus_nonneg _ i,fun _ => h.minus_nonneg _ i,
      fun _ => h.plus_packet _ i,fun _ => h.minus_packet _ i,h.apart_parts i⟩,
    fun h => ⟨fun _ i => (h i).plus_nonneg _,fun _ i => (h i).minus_nonneg _,
      fun _ i => (h i).plus_packet _,fun _ i => (h i).minus_packet _,fun i => (h i).apart_parts⟩⟩

theorem Fits.eval [PartialOrder P] [Apart P] [Nulls P] {t : SwitchPair (Ctrl u P)}
    {x : Ctrl u P} (h : t.Fits x) (i) : (t.eval i).Fits (x i) :=
  (fits_ctrl_iff _ _).mp h i

namespace Controlled

variable {t' : ι → SwitchPair P} (h : Controlled u t')

def bundle (h : Controlled u t') : SwitchPair (Ctrl u P) :=
  ⟨fun b => ⟨_,h.plus b⟩,fun b => ⟨_,h.minus b⟩⟩
@[simp] theorem eval_bundle (i) : h.bundle.eval i = t' i := rfl
@[simp] theorem bundle_plus (i b) : h.bundle.plus b i = (t' i).plus b := rfl
@[simp] theorem bundle_minus (i b) : h.bundle.minus b i = (t' i).minus b := rfl
@[simp] theorem bundle_part (i b) : h.bundle.part b i = (t' i).part b := rfl
@[simp] theorem bundle_total (i) : h.bundle.total i = (t' i).total := rfl

include h

theorem part (b) : P2.Controlled u (fun i => (t' i).part b) :=
  (h.bundle.part b).controlled

theorem total : P2.Controlled u (fun i => (t' i).total) :=
  h.bundle.total.controlled

theorem fits [PartialOrder P] [Apart P] [Nulls P] {x : Ctrl u P}
    (hf : ∀ i, (t' i).Fits (x i)) : h.bundle.Fits x :=
  (fits_ctrl_iff _ _).mpr hf

end Controlled
end SwitchPair

section

variable [PartialOrder P] [Apart P] [Nulls P] [Mass P ℝ] [ControlsMass P]
  [SeamFlip P] [ControlsFlip P]

theorem allowance_ctrl_iff {x : Ctrl u P} {a b : Ctrl u ℝ} :
    Allowance x a b ↔ ∃ t : ι → SwitchPair P, SwitchPair.Controlled u t ∧
      ∀ i, (t i).Fits (x i) ∧ mass (t i).total = a i ∧ mass (rev (t i).total) = b i := by
  constructor
  · rintro ⟨t,h,rfl,rfl⟩
    exact ⟨t.eval,t.controlled_eval,fun i => ⟨h.eval i,rfl,rfl⟩⟩
  · rintro ⟨_,h,hf⟩
    exact ⟨h.bundle,h.fits (fun i => (hf i).1),
      Ctrl.ext (funext fun i => (hf i).2.1), Ctrl.ext (funext fun i => (hf i).2.2)⟩

theorem Allowance.eval {x : Ctrl u P} {a b : Ctrl u ℝ} (h : Allowance x a b) (i) :
    Allowance (x i) (a i) (b i) := by
  obtain ⟨_,_,h⟩ := allowance_ctrl_iff.mp h
  exact ⟨_,h i⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
