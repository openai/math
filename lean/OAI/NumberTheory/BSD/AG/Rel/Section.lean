module
public import OAI.NumberTheory.BSD.AG.Rel.Shape
public import OAI.NumberTheory.BSD.AG.Rel.Detect
public import OAI.NumberTheory.BSD.AG.VB.Line

/-!
# Spaces of sections on the auxiliary powers

* `Γ L` and `Γ' L`: subspaces of functions, respectively on torsion
  or on all k-points, consisting of regular sections of the line bundle `L`.
* General interface `ΓOn τ L`, `τ : J → X.K` the samples.
* `Basic` (gap): good shapes are reduced; torsion is dense; map rigidity;
  finite-dimensional section spaces.
* `Rigid`: a strictness property allowing raw-scalar manipulations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
local notation "k" => Kalg
local notation "𝕜" => LR.of k

namespace AuxFast
/- Optional class search shortcuts (abbreviations for the synthesized
instances); useful given the concrete definition of our scalar field. -/

@[reducible] scoped instance (priority := high) : Module k k := inferInstance
@[reducible] scoped instance (priority := high) {J : Type*} : Module k (J → k) := inferInstance
@[reducible] scoped instance (priority := high) {J : Type*} : SMul k (J → k) := inferInstance

@[reducible] scoped instance (priority := high) {V : Type*} [AddCommGroup V] [Module k V] (W : Submodule k V) :
    Module k W := inferInstance
@[reducible] scoped instance (priority := high) {S : Space} [Over k S] : Module k (Val S) := inferInstance
@[reducible] scoped instance (priority := high) {S : Space} [Over k S] (L : Line S) : Module k L.Γ := inferInstance

end AuxFast
open scoped AuxFast

variable {X Y : Shape}

/-- Raw scalar evaluation. -/
def atK (x : X.K) : Val X.sp →ₐ[k] k where
  __ := Val.eval (X.val x)
  commutes' _ := rfl

theorem atK_eq (x : X.K) (s : Val X.sp) : atK x s = s (X.val x) := rfl

@[simp] theorem atK_pull (x : X.K) (s : Val Y.sp) (f : Map X Y) :
    atK x (f.hom.val s) = atK (f x) s := rfl

theorem atK_unit {s : Val X.sp} (hs : IsUnit s) (x : X.K) :
    atK x s ≠ 0 := (hs.map (atK x)).ne_zero

variable {J J' : Type}

/-- The simultaneous raw evaluations. -/
def values (τ : J → X.K) : Val X.sp →ₐ[k] (J → k) where
  toFun s i := atK (τ i) s
  map_one' := funext fun i => map_one (atK (τ i))
  map_zero' := funext fun i => map_zero (atK (τ i))
  map_mul' _ _ := funext fun i => map_mul (atK (τ i)) _ _
  map_add' _ _ := funext fun i => map_add (atK (τ i)) _ _
  commutes' _ := funext fun i => (atK (τ i)).commutes _

@[simp] theorem values_apply (τ : J → X.K) (s : Val X.sp) (i : J) :
    values τ s i = atK (τ i) s := rfl

def ΓOn (τ : J → X.K) (L : Line X.sp) : Submodule k (J → k) where
  carrier := {f | ∃ s : Val X.sp, L.Section s ∧ values τ s = f}
  zero_mem' := ⟨0, L.section_zero, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    exact ⟨_, hs.add ht, map_add ..⟩
  smul_mem' := by
    rintro c _ ⟨s,hs,rfl⟩
    exact ⟨_, hs.smul c, map_smul ..⟩

/-- k-vector space of regular sections evaluated on torsion. -/
abbrev Γ (L : Line X.sp) : Submodule k (X.T → k) := ΓOn X.pt L

/-- k-vector space of regular sections evaluated on all k-points. -/
abbrev Γ' (L : Line X.sp) : Submodule k (X.K → k) := ΓOn id L

namespace ΓOn
variable {τ : J → X.K} {L N : Line X.sp} {f g : J → k}

theorem mem_iff :
    f ∈ ΓOn τ L ↔ ∃ s : Val X.sp, L.Section s ∧ values τ s = f := Iff.rfl

theorem mem {s : Val X.sp} (h : L.Section s) (τ : J → X.K) :
    values τ s ∈ ΓOn τ L := ⟨s,h,rfl⟩

theorem one (τ : J → X.K) :
    1 ∈ ΓOn τ 0 := ⟨1,.one,map_one _⟩

theorem const (τ : J → X.K) (a : k) :
    (fun _ => a) ∈ ΓOn τ 0 := by
  have : a • (1 : J → k) = fun _ => a := funext fun _ => mul_one _
  rw [← this]
  exact Submodule.smul_mem _ _ (one _)

theorem mul (hf : f ∈ ΓOn τ L) (hg : g ∈ ΓOn τ N) :
    f * g ∈ ΓOn τ (L + N) := by
  obtain ⟨s,hs,rfl⟩ := hf
  obtain ⟨t,ht,rfl⟩ := hg
  exact ⟨_, hs.mul ht, map_mul ..⟩

theorem pow (hf : f ∈ ΓOn τ L) (n : ℕ) :
    f ^ n ∈ ΓOn τ (n • L) := by
  obtain ⟨s,hs,rfl⟩ := hf
  exact ⟨_, hs.pow n, map_pow ..⟩

theorem prod {ι : Type*} (u : Finset ι) {L : ι → Line X.sp}
    {f : ι → J → k} (hf : ∀ i ∈ u, f i ∈ ΓOn τ (L i)) :
    (∏ i ∈ u, f i) ∈ ΓOn τ (∑ i ∈ u, L i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using one τ
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul (hf i (Finset.mem_insert_self ..))
      (ih (fun _ h => hf _ (Finset.mem_insert_of_mem h)))

theorem iso (hf : f ∈ ΓOn τ L) (e : L.Iso N) :
    values τ e.val * f ∈ ΓOn τ N := by
  obtain ⟨s,hs,rfl⟩ := hf
  exact ⟨_, e.transport hs, map_mul ..⟩

@[simp] theorem iso_iff (e : L.Iso N) :
    values τ e.val * f ∈ ΓOn τ N ↔ f ∈ ΓOn τ L := by
  refine ⟨fun h => ?_, fun h => iso h e⟩
  have := iso h e.symm
  rwa [← mul_assoc, ← map_mul, Line.Iso.val_symm_mul, map_one, one_mul] at this

/-- Transport along a line isomorphism. -/
def equiv (τ : J → X.K) (e : L.Iso N) : ΓOn τ L ≃ₗ[k] ΓOn τ N where
  toFun f := ⟨_, iso f.property e⟩
  invFun g := ⟨_, iso g.property e.symm⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' _ _ := Subtype.ext (mul_smul_comm ..)
  left_inv f := Subtype.ext <| by
    change values τ e.symm.val * (values τ e.val * f.val) = _
    rw [← mul_assoc, ← map_mul, Line.Iso.val_symm_mul, map_one, one_mul]
  right_inv g := Subtype.ext <| by
    change values τ e.val * (values τ e.symm.val * g.val) = _
    rw [← mul_assoc, ← map_mul, Line.Iso.val_mul_symm, map_one, one_mul]

@[simp] theorem equiv_val (e : L.Iso N) (f : ΓOn τ L) :
    (equiv τ e f).val = values τ e.val * f.val := rfl

@[simp] theorem equiv_symm_apply (e : L.Iso N) (g : ΓOn τ N) :
    (equiv τ e).symm g = equiv τ e.symm g := rfl

theorem pull (hf : f ∈ ΓOn τ L) {σ : J' → Y.K} (p : Map Y X) {q : J' → J}
    (hq : ∀ j, p (σ j) = τ (q j)) :
    (fun j => f (q j)) ∈ ΓOn σ (L.pull p.hom) := by
  obtain ⟨s,hs,rfl⟩ := hf
  refine ⟨_, hs.pull p.hom, funext fun j => ?_⟩
  simp only [values_apply, atK_pull, hq]

/-- Restrict from all k points. -/
theorem restrict {f : X.K → k} (hf : f ∈ Γ' L) (τ : J → X.K) :
    (fun j => f (τ j)) ∈ ΓOn τ L := pull hf .id (fun _ => rfl)

/-- Evaluation as linear map from ordinary sections to sampled. -/
def eval (τ : J → X.K) (L : Line X.sp) : L.Γ →ₗ[k] ΓOn τ L where
  toFun s := ⟨values τ s.val, mem s.property _⟩
  map_add' _ _ := Subtype.ext (map_add (values τ) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (values τ) _ _)

@[simp] theorem eval_val (τ : J → X.K) (s : L.Γ) :
    (eval τ L s).val = values τ s.val := rfl

theorem eval_surjective (τ : J → X.K) (L : Line X.sp) :
    Function.Surjective (eval τ L) := by
  rintro ⟨_,s,hs,rfl⟩
  exact ⟨⟨s,hs⟩,rfl⟩

end ΓOn

variable {L N : Line X.sp}

theorem Γ.pull {f} (hf : f ∈ Γ L) {p : Map Y X} {q : Y.T → X.T} (hq : p.Acts q) :
    (fun j => f (q j)) ∈ Γ (L.pull p.hom) :=
  ΓOn.pull hf p hq

theorem Γ'.pull {f} (hf : f ∈ Γ' L) (p : Map Y X) :
    (fun y => f (p y)) ∈ Γ' (L.pull p.hom) :=
  ΓOn.pull hf p (fun _ => rfl)

theorem Γ.restrict {f} (hf : f ∈ Γ' L) :
    (fun t => f (X.pt t)) ∈ Γ L := ΓOn.restrict hf X.pt

/-- Strictly trivial along any rational point. -/
def Rigid (L : Line X.sp) : Prop := ∀ x, L.pull (X.inc x) = 0

namespace Rigid

protected theorem zero : Rigid (0 : Line X.sp) := fun _ => Line.zero_pull _

theorem add (h : Rigid L) (h' : Rigid N) : Rigid (L + N) := by
  intro x; rw [Line.add_pull, h, h', zero_add]

theorem neg (h : Rigid L) : Rigid (-L) := by
  intro x; rw [Line.neg_pull, h, neg_zero]

def subgroup (X : Shape) : AddSubgroup (Line X.sp) where
  carrier := {L | Rigid L}
  zero_mem' := Rigid.zero
  add_mem' := add
  neg_mem' := neg

theorem sub (h : Rigid L) (h' : Rigid N) : Rigid (L - N) :=
  (subgroup X).sub_mem h h'

theorem nsmul (h : Rigid L) (n : ℕ) : Rigid (n • L) :=
  (subgroup X).nsmul_mem h n

theorem zsmul (h : Rigid L) (n : ℤ) : Rigid (n • L) :=
  (subgroup X).zsmul_mem h n

theorem sum {ι : Type*} (s : Finset ι) {L : ι → Line X.sp} (h : ∀ i ∈ s, Rigid (L i)) :
    Rigid (∑ i ∈ s, L i) := (subgroup X).sum_mem h

theorem pull (h : Rigid L) (p : Map Y X) : Rigid (L.pull p.hom) := by
  intro y; rw [← Line.pull_comp, Map.hom_comp_inc, h]

theorem pull_const (h : Rigid L) (x : X.K) :
    L.pull (Map.const (X := Y) x).hom = 0 := by
  rw [Map.const_hom, Line.pull_comp, h, Line.zero_pull]

theorem pull_zero (h : Rigid L) :
    L.pull (0 : Map Y X).hom = 0 := by
  rw [← Map.const_zero, pull_const h]

theorem val_inc (h : Rigid L) (x : X.K) {s : Val X.sp} (hs : L.Section s) :
    (X.inc x).val s = algebraMap k _ (atK x s) := by
  have H := hs.pull (X.inc x)
  rw [h, Line.zero_section_iff] at H
  obtain ⟨a,ha⟩ := H (spec_plot_id k)
  have e : atK x s = a := by
    have := ha 𝕜 (RingHom.id k)
    change s (X.inc x (R := 𝕜) (RingHom.id k : Spec k 𝕜)) = a at this
    rwa [Shape.inc_id] at this
  rw [e]
  exact Val.ext _ _ (fun i => ha _ i)

theorem val_const (h : Rigid L) (x : X.K) {s : Val X.sp} (hs : L.Section s) :
    (Map.const (X := Y) x).hom.val s = algebraMap k _ (atK x s) :=
  congrArg (base k Y.sp).val (val_inc h x hs)

end Rigid

/-- Geometry needed even in degree zero. -/
class Basic : Prop where
  tors (X : Shape) [Good X] : DetectZero (Set.range fun t => X.point (X.pt t))
  dense (X : Shape) [Good X] : DetectClosed (Set.range X.point)
  pt_injective (X : Shape) [Good X] : Function.Injective X.pt
  map_ext {X Y : Shape} [Good X] [Good Y] {f g : Map X Y}
    (h : ∀ t, f (X.pt t) = g (X.pt t)) : f = g
  constants (X : Shape) [Good X] {s : Val X.sp} (h : Reg s) :
    ∃ a : k, s = algebraMap k _ a
  domain {X : Shape} [Good X] {L N : Line X.sp}
    {f g} (hf : f ∈ Γ L) (hg : g ∈ Γ N) (h : f * g = 0) : f = 0 ∨ g = 0
  finite {X : Shape} [Good X] (L : Line X.sp) : Module.Finite k (Γ L)

section
variable [Basic] [Good X]

theorem Shape.pt_injective (X : Shape) [Good X] : Function.Injective X.pt :=
  Basic.pt_injective X

theorem Map.ext [Good Y] {f g : Map X Y}
    (h : ∀ x, f x = g x) : f = g := Basic.map_ext fun _ => h _

theorem atK_ext_tors {s t : Val X.sp} (hs : L.Section s) (ht : L.Section t)
    (h : ∀ x, atK (X.pt x) s = atK (X.pt x) t) : s = t := by
  refine Val.ext _ _ fun {R} y => ?_
  let p : Point X.sp := ⟨R,y⟩
  have := (Basic.tors X).eq (hs p) (ht p) (Filter.Eventually.of_forall (by
    rintro _ ⟨x,rfl⟩
    exact congrArg (_ * ·) (h x)))
  exact (((L.frame p)⁻¹).isUnit.map (Val.eval p.x)).mul_right_inj.mp this

theorem atK_ext {s t : Val X.sp} (hs : L.Section s) (ht : L.Section t)
    (h : ∀ x, atK x s = atK x t) : s = t :=
  atK_ext_tors hs ht fun _ => h _

def Γ.equiv (L : Line X.sp) : L.Γ ≃ₗ[k] Γ L :=
  LinearEquiv.ofBijective (ΓOn.eval X.pt L)
    ⟨fun s t h => Subtype.ext (atK_ext_tors s.property t.property
      (fun x => congrArg (fun f => f.val x) h)), ΓOn.eval_surjective _ _⟩

@[simp] theorem Γ.equiv_apply (s : L.Γ) :
    (Γ.equiv L s).val = values X.pt s.val := rfl

def Γ'.equiv (L : Line X.sp) : L.Γ ≃ₗ[k] Γ' L :=
  LinearEquiv.ofBijective (ΓOn.eval id L)
    ⟨fun s t h => Subtype.ext (atK_ext s.property t.property
      (fun x => congrArg (fun f => f.val x) h)), ΓOn.eval_surjective _ _⟩

@[simp] theorem Γ'.equiv_apply (s : L.Γ) :
    (Γ'.equiv L s).val = values id s.val := rfl

theorem Γ'_ext {f g} (hf : f ∈ Γ' L) (hg : g ∈ Γ' L)
    (h : ∀ t, f (X.pt t) = g (X.pt t)) : f = g := by
  obtain ⟨s, hs, rfl⟩ := hf
  obtain ⟨t, ht, rfl⟩ := hg
  rw [atK_ext_tors hs ht h]

def restrictΓ (L : Line X.sp) : Γ' L ≃ₗ[k] Γ L :=
  (Γ'.equiv L).symm.trans (Γ.equiv L)

@[simp] theorem restrictΓ_apply (f : Γ' L) :
    (restrictΓ L f).val = fun t => f.val (X.pt t) := by
  obtain ⟨s,rfl⟩ := (Γ'.equiv L).surjective f
  simp only [restrictΓ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

omit [Basic] [Good X] in
theorem mem_Γ_iff {f} :
    f ∈ Γ L ↔ ∃ g ∈ Γ' L, f = fun t => g (X.pt t) := by
  constructor
  · rintro ⟨s,hs,rfl⟩; exact ⟨_, ΓOn.mem hs _, rfl⟩
  · rintro ⟨g,hg,rfl⟩; exact Γ.restrict hg

theorem Γ'.domain {f g} (hf : f ∈ Γ' L) (hg : g ∈ Γ' N)
    (h : f * g = 0) : f = 0 ∨ g = 0 := by
  rcases Basic.domain (Γ.restrict hf) (Γ.restrict hg)
    (funext fun t => congrFun h (X.pt t)) with h|h
  · exact .inl (Γ'_ext hf (Submodule.zero_mem _) (congrFun h))
  · exact .inr (Γ'_ext hg (Submodule.zero_mem _) (congrFun h))

theorem ΓOn.constants (τ : J → X.K) {f : J → k} :
    f ∈ ΓOn τ 0 ↔ ∃ a, f = fun _ => a := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨a,rfl⟩ := Basic.constants X (Line.zero_section_iff.mp hs)
    exact ⟨a,(values τ).commutes _⟩
  · rintro ⟨a,rfl⟩; exact ΓOn.const τ a

instance (L : Line X.sp) (τ : J → X.K) : Module.Finite k (ΓOn τ L) := by
  let := Basic.finite L
  let : Module.Finite k L.Γ := Module.Finite.equiv (Γ.equiv L).symm
  exact Module.Finite.of_surjective _ (ΓOn.eval_surjective τ L)

end

end OAI.NumberTheory.BSD.C11.AuxGeom
