module

public import OAI.AlgebraicTopology.SingularChains.ExactSequence

namespace OAI

@[expose] public section
/-!
Subcomplexes and those commuting squares needed for inclusion/excision.
-/
namespace AlgebraicTopology.SingularChains
open Set Function
noncomputable section
variable {R : Type*} [CommRing R] {C D : ChainComplex R}
variable (C) in
@[ext] structure Subcomplex where
 scope (n : ℕ) : Submodule R (C.M n)
 domain : ∀ ⦃n x⦄, x ∈ scope (n+1) → C.d n x ∈ scope n

namespace Subcomplex
instance : PartialOrder (Subcomplex C) := PartialOrder.lift scope (fun _ _ t => Subcomplex.ext t)
lemma le_p {A B : Subcomplex C} : A ≤ B ↔ ∀ n, A.scope n ≤ B.scope n := Iff.rfl

instance : Max (Subcomplex C) := ⟨fun A B => ⟨fun n => A.scope n ⊔ B.scope n, fun n x l => by
 obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp l; rw [map_add]; exact Submodule.add_mem _ ((show A.scope n ≤ A.scope n⊔B.scope n from le_sup_left) (A.domain hy)) ((show B.scope n ≤ A.scope n⊔B.scope n from le_sup_right) (B.domain hz))⟩⟩
instance : Min (Subcomplex C) :=
    ⟨fun A B => ⟨fun n => A.scope n ⊓ B.scope n, fun _ _ t => ⟨A.domain t.1, B.domain t.2⟩⟩⟩
instance : Lattice (Subcomplex C) where
 sup := (· ⊔ ·)
 inf := (· ⊓ ·)
 le_sup_left _ _ _ := le_sup_left
 le_sup_right _ _ _ := le_sup_right
 sup_le _ _ _ h k n := sup_le (h n) (k n)
 inf_le_left _ _ _ := inf_le_left
 inf_le_right _ _ _ := inf_le_right
 le_inf _ _ _ h k n := le_inf (h n) (k n)
variable (A B : Subcomplex C)
lemma sup_degree (n) : (A⊔B).scope n = A.scope n ⊔ B.scope n := rfl
lemma inter_degree (n) : (A⊓B).scope n = A.scope n ⊓ B.scope n := rfl

def complex : ChainComplex R where
 M n := A.scope n
 d _ := (C.d _).restrict (fun _ x => A.domain x)
 sq n x := Subtype.ext (C.sq n x.val)
def inclusion : ChainMap A.complex C := ⟨fun _ => (A.scope _).subtype, fun _ _ => rfl⟩
/-- relative chains. -/
def quotientComplex : ChainComplex R where
 M n := C.M n ⧸ A.scope n
 d n := (A.scope (n+1)).mapQ (A.scope n) (C.d n) (fun _ h => A.domain h)
 sq n x := by
   obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (A.scope _) x; change (A.scope n).mkQ (C.d n (C.d (n+1) z)) = 0; rw [C.sq, map_zero]
def quotientMap : ChainMap C A.quotientComplex := ⟨fun _ => (A.scope _).mkQ, fun _ _ => rfl⟩
theorem shortExact : ShortExact A.inclusion A.quotientMap :=
    ⟨fun _ => Subtype.val_injective, fun n => (A.scope n).mkQ_surjective, fun _ => LinearMap.exact_subtype_mkQ _⟩
/-- preimage in co classes in chain coordinates. -/
lemma quotient_eq_zero_iff {n x} : A.quotientMap.f n x = 0 ↔ x ∈ A.scope n :=
    Submodule.Quotient.mk_eq_zero _
lemma quotientMap_eq_iff {n x y} :
    A.quotientMap.f n x = A.quotientMap.f n y ↔ x-y ∈ A.scope n := Submodule.Quotient.eq _

lemma relative_cycle_iff {n x} : A.quotientMap.f (n+1) x ∈ A.quotientComplex.Z
    (n+1) ↔ C.d n x ∈ A.scope n := by rw [ChainComplex.cycle_succ_iff, ← A.quotientMap.comm, A.quotient_eq_zero_iff]
lemma relative_boundary_iff {n x} :
    A.quotientMap.f n x ∈ A.quotientComplex.boundarySubmodule n ↔ ∃ y, x-C.d n y ∈ A.scope n := by
 constructor; rintro ⟨t, b⟩
 · obtain ⟨y, rfl⟩ := A.shortExact.sur _ t; rw [← A.quotientMap.comm] at b; exact ⟨_, A.quotientMap_eq_iff.mp b.symm⟩
 rintro ⟨y, h⟩; exact ⟨_, (A.quotientMap.comm n y).symm.trans (A.quotientMap_eq_iff.mpr h).symm⟩

variable {A B}
def inclusionOfLE (h : A ≤ B) : ChainMap A.complex B.complex :=
    ⟨fun n => Submodule.inclusion (h n), fun _ _ => rfl⟩
variable {F : Subcomplex D} {f : ChainMap C D}
section
/- degreewise maps of pairs -/
variable (w : ∀ n, A.scope n ≤ (F.scope n).comap (f.f n))
def mapSubcomplex : ChainMap A.complex F.complex :=
    ⟨fun n => (f.f n).restrict (w n), fun n x => Subtype.ext (f.comm n x.val)⟩
def quotientChainMap : ChainMap A.quotientComplex F.quotientComplex :=
 ⟨fun n => (A.scope n).mapQ (F.scope n) (f.f n) (w n), fun n x => by
   obtain ⟨u, rfl⟩ := A.shortExact.sur _ x; exact congrArg (F.scope n).mkQ (f.comm n u)⟩
lemma first : F.inclusion.comp (mapSubcomplex w) = f.comp A.inclusion := ChainMap.ext rfl
lemma quotient_commutes : F.quotientMap.comp f = (quotientChainMap w).comp A.quotientMap :=
    ChainMap.ext rfl
lemma quasi_tr (h : f.IsQuasiIso) (a : (mapSubcomplex w).IsQuasiIso) :
    (quotientChainMap w).IsQuasiIso :=
    A.shortExact.quasiIso_right F.shortExact (first w) (quotient_commutes w) a h
end
def extend (h : A ≤ B) : ChainMap A.quotientComplex B.quotientComplex :=
    quotientChainMap (f := ChainMap.id C) (fun n => h n)
lemma extend_quotient {n : ℕ} (h : A ≤ B) (x) : (extend h).f n
    (A.quotientMap.f n x) = B.quotientMap.f n x := rfl
end Subcomplex
end
end AlgebraicTopology.SingularChains

end

end OAI
