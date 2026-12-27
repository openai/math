module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Periods
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.UnrCris

/-!
# Period modules

* `DR K V`: de Rham periods
* `Cris K V`: crystalline periods
* `ST K V`: semistable periods
* `IsDR K V`, `IsCris K V`, `IsST K V`: admissibility (including
  finite dimensionality of the ℚ_p-representation)
* `DR.fil K V`: filtration; `Tangent K V`: quotient by Fil^0
* `Weights K V lo hi`: bounds on pole weights

Many results are uniform in the choice of period ring (`k : Kind`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Module

namespace BSD.Common.Hodge

/-- Kind of period module. -/
inductive Kind where
  | dr
  | cris
  | st

namespace Kind

/-- The period ring. -/
abbrev ring (k : Kind) (p : Nat.Primes) : Subalgebra ℚ_[p] (BDR p) :=
  match k with
  | .dr => ⊤
  | .cris => BDR.cris p
  | .st => BDR.st p

variable (k : Kind) {p : Nat.Primes} (K : Base p)

/-- Coefficient field for periods. -/
abbrev coeff : Embedded p :=
  match k with
  | .dr => K.toEmbedded
  | .cris => K.unr
  | .st => K.unr

lemma coeff_le : k.coeff K ≤ K.toEmbedded := by
  cases k
  · exact le_rfl
  · exact K.unr.le K.toEmbedded
  · exact K.unr.le K.toEmbedded

lemma smul_coeff (g : GalAbs K) (a : k.coeff K) :
    K.iota g • algebraMap _ (BDR p) a = algebraMap _ (BDR p) a := by
  have h : algebraMap _ (PadicAlgCl p) a ∈ K.range :=
    k.coeff_le K ((k.coeff K).algebraMap_mem_range a)
  rw [IsScalarTower.algebraMap_apply _ (PadicAlgCl p), BDR.smul_algebraMap,
    (K.range.mem_fixingSubgroup_iff _).mp (K.iota_mem g) _ h]

end Kind

variable {p : Nat.Primes}

lemma Base.unr_mem_crisPlus (K : Base p) (x : K.unr) :
    algebraMap _ (BDR p) x ∈ BDR.crisPlus p := by
  rw [IsScalarTower.algebraMap_apply _ (PadicAlgCl p)]
  apply maxUnr_mem_crisPlus
  have h := K.unr.algebraMap_mem_range x
  rw [K.unr_range] at h
  exact h.2

variable (k : Kind) (K : Base p)

lemma Kind.coeff_mem (a : k.coeff K) :
    algebraMap _ (BDR p) a ∈ k.ring p := by
  cases k
  · trivial
  · exact BDR.crisPlus_le_cris p (K.unr_mem_crisPlus a)
  · exact BDR.crisPlus_le_st p (K.unr_mem_crisPlus a)

variable (V : CRep ℚ_[p] (GalAbs K))

/-- Space of periods: diagonal invariants with coefficients in the period ring. -/
def D.space : Submodule (k.coeff K) (Periods p V) where
  carrier := {x | (∀ g, Periods.gal K V g x = x) ∧ (∀ l, x l ∈ k.ring p)}
  zero_mem' := ⟨fun _ => map_zero _, fun _ => (k.ring p).zero_mem⟩
  add_mem' {x y} hx hy :=
    ⟨fun g => by rw [map_add, hx.1 g, hy.1 g],
     fun l => (k.ring p).add_mem (hx.2 l) (hy.2 l)⟩
  smul_mem' a x hx := by
    constructor
    · intro g
      rw [← IsScalarTower.algebraMap_smul (BDR p), Periods.gal_smul, Kind.smul_coeff, hx.1]
    · intro l
      rw [Periods.smul_apply, Algebra.smul_def]
      exact (k.ring p).mul_mem (k.coeff_mem K a) (hx.2 l)

/-- Period module. For `x : D k K V`, evaluate by `x.val l`. -/
structure D where
  val : Periods p V
  property : val ∈ D.space k K V

namespace D

variable {k K V}

lemma val_injective : Function.Injective (val (k := k) (K := K) (V := V)) := by
  rintro ⟨⟩ ⟨⟩ rfl; rfl

@[ext] lemma ext {x y : D k K V} (h : x.val = y.val) : x = y :=
  val_injective h

instance : Zero (D k K V) := ⟨⟨0, Submodule.zero_mem _⟩⟩

instance : Add (D k K V) :=
  ⟨fun x y => ⟨x.val + y.val, (space k K V).add_mem x.property y.property⟩⟩

instance : Sub (D k K V) :=
  ⟨fun x y => ⟨x.val - y.val, (space k K V).sub_mem x.property y.property⟩⟩

instance : Neg (D k K V) :=
  ⟨fun x => ⟨-x.val, (space k K V).neg_mem x.property⟩⟩

instance {S : Type*} [SMul S (Periods p V)] [SMul S (k.coeff K)]
    [IsScalarTower S (k.coeff K) (Periods p V)] : SMul S (D k K V) :=
  ⟨fun c x => ⟨c • x.val, (space k K V).smul_of_tower_mem c x.property⟩⟩

instance : AddCommGroup (D k K V) :=
  val_injective.addCommGroup val rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance {S : Type*} [Semiring S] [Module S (Periods p V)] [SMul S (k.coeff K)]
    [IsScalarTower S (k.coeff K) (Periods p V)] : Module S (D k K V) where
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

@[simp] lemma val_zero : (0 : D k K V).val = 0 := rfl

@[simp] lemma val_add (x y : D k K V) : (x+y).val = x.val + y.val := rfl

@[simp] lemma val_sub (x y : D k K V) : (x-y).val = x.val - y.val := rfl

@[simp] lemma val_neg (x : D k K V) : (-x).val = -x.val := rfl

variable {S T : Type*}
  [SMul S (Periods p V)] [SMul S (k.coeff K)] [IsScalarTower S (k.coeff K) (Periods p V)]
  [SMul T (Periods p V)] [SMul T (k.coeff K)] [IsScalarTower T (k.coeff K) (Periods p V)]

@[simp] lemma val_smul (a : S) (x : D k K V) :
    (a • x).val = a • x.val := rfl

instance [SMul S T] [IsScalarTower S T (Periods p V)] :
    IsScalarTower S T (D k K V) :=
  ⟨fun _ _ _ => ext (smul_assoc _ _ _)⟩

instance [SMulCommClass S T (Periods p V)] :
    SMulCommClass S T (D k K V) :=
  ⟨fun _ _ _ => ext (smul_comm _ _ _)⟩

end D

def D.incl : D k K V →ₗ[k.coeff K] Periods p V where
  toFun := val
  map_add' := val_add
  map_smul' := val_smul

lemma D.incl_apply (x : D k K V) : D.incl k K V x = x.val := rfl

variable {k K V} in
lemma D.val_sum {ι : Type*} (s : Finset ι) (x : ι → D k K V) :
    (∑ i ∈ s, x i).val = ∑ i ∈ s, (x i).val :=
  map_sum (D.incl k K V) _ _

abbrev DR := D .dr K V
abbrev Cris := D .cris K V
abbrev ST := D .st K V

-- Cache some common instances as shortcuts.
instance (priority := 1100) : Module (k.coeff K) (D k K V) := inferInstance
instance (priority := 1100) : SMul (k.coeff K) (D k K V) := inferInstance
instance (priority := 1100) : Module ℚ_[p] (D k K V) := inferInstance
instance (priority := 1100) : SMul ℚ_[p] (D k K V) := inferInstance
instance (priority := 1100) : Module K (DR K V) := inferInstance
instance (priority := 1100) : SMul K (DR K V) := inferInstance
instance (priority := 1100) : Module K.unr (Cris K V) := inferInstance
instance (priority := 1100) : SMul K.unr (Cris K V) := inferInstance
instance (priority := 1100) : Module K.unr (ST K V) := inferInstance
instance (priority := 1100) : SMul K.unr (ST K V) := inferInstance

abbrev DR.space : Submodule K (Periods p V) := D.space .dr K V

abbrev Cris.space : Submodule K.unr (Periods p V) := D.space .cris K V

abbrev ST.space : Submodule K.unr (Periods p V) := D.space .st K V

lemma mem_D (x : Periods p V) :
    x ∈ D.space k K V ↔ (∀ g, Periods.gal K V g x = x) ∧ (∀ l, x l ∈ k.ring p) :=
  Iff.rfl

lemma mem_DR (x : Periods p V) :
    x ∈ DR.space K V ↔ ∀ g, Periods.gal K V g x = x :=
  (mem_D .dr K V x).trans (and_iff_left (fun _ => trivial))

lemma mem_Cris (x : Periods p V) :
    x ∈ Cris.space K V ↔ x ∈ DR.space K V ∧ ∀ l, x l ∈ BDR.cris p := by
  rw [mem_DR]; rfl

lemma mem_ST (x : Periods p V) :
    x ∈ ST.space K V ↔ x ∈ DR.space K V ∧ ∀ l, x l ∈ BDR.st p := by
  rw [mem_DR]; rfl

lemma D_DR {x : Periods p V} (hx : x ∈ D.space k K V) : x ∈ DR.space K V :=
  (mem_DR K V x).mpr hx.1

lemma Cris_le_ST : Cris.space K V ≤ ST.space K V :=
  fun _ hx => ⟨hx.1, fun l => BDR.cris_le_st p (hx.2 l)⟩

def D.span : Submodule ℚ_[p] (Periods p V) :=
  Submodule.span _ {y | ∃ x ∈ D.space k K V, ∃ b ∈ k.ring p, b • x = y}

/-- Finite dimensional and periods generate over the period ring.

More precisely, every vector (as a pure period) belongs to the span
of periods with coefficients in that ring. Later we'll deduce the
comparison isomorphism. -/
structure IsAdm : Prop where
  finite : FiniteDimensional ℚ_[p] V
  spans (v : V) : Periods.pure p V v ∈ D.span k K V

abbrev IsDR : Prop := IsAdm .dr K V

abbrev IsCris : Prop := IsAdm .cris K V

abbrev IsST : Prop := IsAdm .st K V

/-- Potentially semistable: semistable after finite extension. -/
def IsPotST : Prop :=
  ∃ (L : Base p) (h : K ≤ L), IsST L (V.res (K.res L h))

/-- Decreasing de Rham filtration. -/
def DR.fil (i : ℤ) : Submodule K (DR K V) :=
  ((Periods.fil p V i).restrictScalars K).comap (D.incl .dr K V)

lemma DR.mem_fil (i : ℤ) (x : DR K V) :
    x ∈ DR.fil K V i ↔ x.val ∈ Periods.fil p V i :=
  Iff.rfl

lemma DR.fil_anti : Antitone (DR.fil K V) :=
  fun _ _ h _ hx => Periods.fil_anti p V h hx

private structure TangentPackage where
  T : Type
  [grp : AddCommGroup T]
  [mod : Module K T]
  π : DR K V →ₗ[K] T
  surj : Function.Surjective π
  ker : LinearMap.ker π = DR.fil K V 0

private opaque tangentPackage : TangentPackage K V :=
  { T := DR K V ⧸ DR.fil K V 0
    π := (DR.fil K V 0).mkQ
    surj := (DR.fil K V 0).mkQ_surjective
    ker := (DR.fil K V 0).ker_mkQ }
/-- Quotient by filtration step 0. -/
@[no_expose] def Tangent := (tangentPackage K V).T

namespace Tangent

@[no_expose] instance : AddCommGroup (Tangent K V) := (tangentPackage K V).grp

@[no_expose] instance : Module K (Tangent K V) :=
  (tangentPackage K V).mod

instance : Module ℚ_[p] (Tangent K V) :=
  Module.compHom _ (algebraMap _ K)

instance : IsScalarTower ℚ_[p] K (Tangent K V) :=
  ⟨fun a b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩

@[no_expose] def mk : DR K V →ₗ[K] Tangent K V :=
  (tangentPackage K V).π

lemma mk_surjective : Function.Surjective (mk K V) :=
  (tangentPackage K V).surj

lemma ker_mk : LinearMap.ker (mk K V) = DR.fil K V 0 :=
  (tangentPackage K V).ker

end Tangent

/-- Pole weights lie in [lo,hi]. Does not include de Rhamness. -/
def Weights (lo hi : ℤ) : Prop :=
  DR.fil K V (-hi) = ⊤ ∧ DR.fil K V (1-lo) = ⊥

/-- Multiplicity of a pole weight, for a finite dimensional period module. -/
def weightMult (a : ℤ) : ℕ :=
  finrank K (DR.fil K V (-a)) - finrank K (DR.fil K V (1-a))

/-- Total pole weight (for a finite dimensional period module). -/
def totalWeight : ℤ :=
  ∑ᶠ a : ℤ, a * (weightMult K V a : ℤ)

variable {K V} in
/-- Basis adapted to the filtration, with specified pole weights. -/
def DR.Adapted {ι : Type*} (b : Basis ι K (DR K V)) (w : ι → ℤ) : Prop :=
  ∀ (a : ℤ) (x : DR K V),
    x ∈ DR.fil K V (-a) ↔ ∀ i, a < w i → b.repr x i = 0

end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
