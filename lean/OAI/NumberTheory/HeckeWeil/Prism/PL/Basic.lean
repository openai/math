module

public import OAI.NumberTheory.HeckeWeil.Prism.PL.Pair

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Generated from affine functions by max and min. -/
inductive IsPL : (V → ℝ) → Prop
  | pair (p : Pair V) : IsPL p
  | sup {f g} : IsPL f → IsPL g → IsPL (f ⊔ g)
  | inf {f g} : IsPL f → IsPL g → IsPL (f ⊓ g)

namespace IsPL

variable {f g : V → ℝ}

lemma zero : IsPL (V := V) 0 := by
  convert pair (V := V) 0
  ext; simp

lemma add (hf : IsPL f) (hg : IsPL g) : IsPL (f + g) := by
  induction hf with
  | pair p =>
    induction hg with
    | pair q =>
      convert pair (p + q)
      ext; simp
    | sup _ _ h k => rw [add_sup]; exact h.sup k
    | inf _ _ h k => rw [add_inf]; exact h.inf k
  | sup _ _ h k => rw [sup_add]; exact h.sup k
  | inf _ _ h k => rw [inf_add]; exact h.inf k

lemma neg (hf : IsPL f) : IsPL (-f) := by
  induction hf with
  | pair p =>
    convert pair (-p)
    ext; simp
  | sup _ _ h k => rw [neg_sup]; exact h.inf k
  | inf _ _ h k => rw [neg_inf]; exact h.sup k

lemma smul_nonneg (hf : IsPL f) {c : ℝ} (hc : 0 ≤ c) : IsPL (c • f) := by
  induction hf with
  | pair p =>
    convert pair (c • p)
    ext; simp
  | sup _ _ h k =>
    convert h.sup k
    ext; exact mul_max_of_nonneg _ _ hc
  | inf _ _ h k =>
    convert h.inf k
    ext; exact mul_min_of_nonneg _ _ hc

lemma smul (hf : IsPL f) (c : ℝ) : IsPL (c • f) := by
  rcases le_total 0 c with h | h
  · exact hf.smul_nonneg h
  · simpa using (hf.smul_nonneg (neg_nonneg.mpr h)).neg

lemma sub (hf : IsPL f) (hg : IsPL g) : IsPL (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma exists_lipschitz (hf : IsPL f) : ∃ K, LipschitzWith K f := by
  induction hf with
  | pair p => exact ⟨_, p.lipschitz⟩
  | sup _ _ h k => exact ⟨_, h.choose_spec.max k.choose_spec⟩
  | inf _ _ h k => exact ⟨_, h.choose_spec.min k.choose_spec⟩

end IsPL

/-- The vector lattice of piecewise affine functions on the momentum space. -/
structure PL (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- Function being certified. -/
  toFun : V → ℝ
  prop : IsPL toFun

instance : FunLike (PL V) V ℝ where
  coe := PL.toFun
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

/-- A pair as a (PL V) function. -/
def Pair.pl (p : Pair V) : PL V := ⟨p, .pair p⟩

@[simp] lemma Pair.pl_apply (p : Pair V) (P : V) : p.pl P = p P := rfl

namespace PL

variable (f g : PL V) (c : ℝ) (P : V)

@[ext] lemma ext {f g : PL V} (h : ∀ P, f P = g P) : f = g := DFunLike.ext _ _ h

@[simp] lemma mk_apply (g : V → ℝ) (h) (P) : PL.mk g h P = g P := rfl

lemma isPL : IsPL f := f.prop

instance : Zero (PL V) := ⟨⟨0, .zero⟩⟩

instance : Add (PL V) := ⟨fun f g => ⟨_, f.isPL.add g.isPL⟩⟩

instance : Neg (PL V) := ⟨fun f => ⟨_, f.isPL.neg⟩⟩

instance : Sub (PL V) := ⟨fun f g => ⟨_, f.isPL.sub g.isPL⟩⟩

instance : SMul ℝ (PL V) := ⟨fun c f => ⟨_, f.isPL.smul c⟩⟩

instance : SMul ℕ (PL V) :=
  ⟨fun n f => ⟨n • ⇑f, by simpa only [Nat.cast_smul_eq_nsmul] using f.isPL.smul n⟩⟩

instance : SMul ℤ (PL V) :=
  ⟨fun n f => ⟨n • ⇑f, by simpa only [Int.cast_smul_eq_zsmul] using f.isPL.smul n⟩⟩

instance : AddCommGroup (PL V) :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ (PL V) :=
  Function.Injective.module ℝ
    (⟨⟨DFunLike.coe, rfl⟩, fun _ _ => rfl⟩ : PL V →+ (V → ℝ))
    DFunLike.coe_injective (fun _ _ => rfl)

instance : Max (PL V) := ⟨fun f g => ⟨_, f.isPL.sup g.isPL⟩⟩

instance : Min (PL V) := ⟨fun f g => ⟨_, f.isPL.inf g.isPL⟩⟩

instance : LE (PL V) := ⟨fun f g => ∀ P, f P ≤ g P⟩

instance : LT (PL V) := ⟨fun f g => ⇑f < ⇑g⟩

instance : DistribLattice (PL V) :=
  DFunLike.coe_injective.distribLattice DFunLike.coe Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma le_def : f ≤ g ↔ ∀ P, f P ≤ g P := Iff.rfl

@[simp] lemma zero_apply : (0 : PL V) P = 0 := rfl

@[simp] lemma add_apply : (f + g) P = f P + g P := rfl

@[simp] lemma neg_apply : (-f) P = -f P := rfl

@[simp] lemma sub_apply : (f - g) P = f P - g P := rfl

@[simp] lemma smul_apply : (c • f) P = c * f P := rfl

@[simp] lemma nsmul_apply (n : ℕ) : (n • f) P = n • f P := rfl

@[simp] lemma zsmul_apply (n : ℤ) : (n • f) P = n • f P := rfl

@[simp] lemma sup_apply : (f ⊔ g) P = max (f P) (g P) := rfl

@[simp] lemma inf_apply : (f ⊓ g) P = min (f P) (g P) := rfl

instance : IsOrderedAddMonoid (PL V) where
  add_le_add_left _ _ h c P := add_le_add_left (h P) (c P)

instance : IsOrderedModule ℝ (PL V) where
  smul_le_smul_of_nonneg_left _ ha _ _ h P := mul_le_mul_of_nonneg_left (h P) ha
  smul_le_smul_of_nonneg_right _ hf _ _ h P := mul_le_mul_of_nonneg_right h (hf P)

/-- Linear evaluation. -/
def evalLinear (P : V) : PL V →ₗ[ℝ] ℝ where
  toFun f := f P
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation as a lattice homomorphism. -/
def evalLat (P : V) : LatticeHom (PL V) ℝ where
  toFun f := f P
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

@[simp] lemma evalLinear_apply : evalLinear P f = f P := rfl

@[simp] lemma evalLat_apply : evalLat P f = f P := rfl

section

variable {ι : Type*}

@[simp] lemma sum_apply (s : Finset ι) (f : ι → PL V) (P : V) :
    (∑ i ∈ s, f i) P = ∑ i ∈ s, f i P := map_sum (evalLinear P) f s

@[simp] lemma sup'_apply (s : Finset ι) (hs : s.Nonempty) (f : ι → PL V) (P : V) :
    s.sup' hs f P = s.sup' hs (fun i => f i P) := map_finset_sup' (evalLat P) hs f

@[simp] lemma inf'_apply (s : Finset ι) (hs : s.Nonempty) (f : ι → PL V) (P : V) :
    s.inf' hs f P = s.inf' hs (fun i => f i P) := map_finset_inf' (evalLat P) hs f

end

/-- Constant profile. -/
def const (c : ℝ) : PL V := ⟨fun _ => c, by
  convert IsPL.pair (V := V) ⟨0, c⟩ using 1
  ext; simp⟩

@[simp] lemma const_apply : const c P = c := rfl

@[simp] lemma const_zero : const (V := V) 0 = 0 := rfl

lemma exists_lipschitz : ∃ K, LipschitzWith K f := f.isPL.exists_lipschitz

lemma continuous : Continuous f := f.exists_lipschitz.choose_spec.continuous

open Filter Topology in
lemma persist {f g : PL V} {p} (h : f p < g p) : ∀ᶠ x in 𝓝 p, f x < g x :=
  f.continuous.continuousAt.eventually_lt g.continuous.continuousAt h

instance : ContinuousMapClass (PL V) V ℝ where
  map_continuous := continuous

/-- Lattice induction for (PL V) functions. -/
@[elab_as_elim]
lemma induction {motive : PL V → Prop} (f : PL V)
    (pair : ∀ p : Pair V, motive p.pl)
    (sup : ∀ f g, motive f → motive g → motive (f ⊔ g))
    (inf : ∀ f g, motive f → motive g → motive (f ⊓ g)) : motive f := by
  rcases f with ⟨f, h⟩
  induction h with
  | pair p => exact pair p
  | sup _ _ h k => exact sup _ _ h k
  | inf _ _ h k => exact inf _ _ h k

/-- Precompose by a scalar map. -/
def preScale (f : PL V) (t : ℝ) : PL V := ⟨fun P => f (t • P), by
  induction f using PL.induction with
  | pair p =>
    convert IsPL.pair ⟨t • p.site, p.b⟩ using 1
    ext; simp [Pair.apply_def, real_inner_smul_right, real_inner_smul_left]
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k⟩

@[simp] lemma preScale_apply : f.preScale c P = f (c • P) := rfl

/-- Scale frequency units (keep slopes unchanged when `t > 0`). -/
def rescale (f : PL V) (t : ℝ) : PL V := t⁻¹ • f.preScale t

@[simp] lemma rescale_apply : f.rescale c P = f (c • P) / c :=
  (div_eq_inv_mul ..).symm

@[simp] lemma rescale_one : f.rescale 1 = f := by ext; simp

/-- Convex (PL V): represented by a finite maximum of pairs. -/
def Cvx (f : PL V) : Prop :=
  ∃ (s : Finset (Pair V)) (hs : s.Nonempty), f = s.sup' hs Pair.pl

/-- Homogeneous of degree 1 under scaling by nonnegative reals. -/
def Homog (f : PL V) : Prop :=
  ∀ (a : ℝ), 0 ≤ a → ∀ P, f (a • P) = a * f P

instance : Inhabited (PL V) := ⟨0⟩

end PL

namespace Pair

variable (p q : Pair V) (r : ℝ)

lemma cvx : p.pl.Cvx :=
  ⟨{p}, Finset.singleton_nonempty _, by simp⟩

lemma homog (h : p.b = 0) : p.pl.Homog := by
  intro a _ P
  simp [apply_def, h, real_inner_smul_right]

@[simp] lemma pl_zero : (0 : Pair V).pl = 0 := by ext; simp

lemma pl_add : (p + q).pl = p.pl + q.pl := by ext; simp

lemma pl_neg : (-p).pl = -p.pl := by ext; simp

lemma pl_sub : (p - q).pl = p.pl - q.pl := by ext; simp

lemma pl_smul : (r • p).pl = r • p.pl := by ext; simp

end Pair

end OAI.NumberTheory.HeckeWeil.Prism
