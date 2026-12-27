module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Shelf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Map

/-!
# API: computing étale H¹ and H² by Galois cochains
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet

open CategoryTheory Filter Common
open BSDSpec.Kato (Shelf Γ)
open Nat (Primes)

variable {p : Primes} {R : Type} [CommRing R] (s : Shelf p)

abbrev act (M : CRep R Γ) (g : Γ) : M →+ M :=
  (M.ρ g).toAddMonoidHom

def Et (s : Shelf p) (M : CRep R Γ) (i : ℕ) : Type := s.H (act M) i

instance (M : CRep R Γ) (i : ℕ) : AddCommGroup (Et s M i) :=
  inferInstanceAs (AddCommGroup (s.H (act M) i))

section maps

variable {M N V : CRep R Γ} (i : ℕ)

def actHom (f : M ⟶ N) : s.sheaf (act M) ⟶ s.sheaf (act N) :=
  s.hom f.hom.toAddMonoidHom f.comm

def etMap (f : M ⟶ N) : Et s M i →+ Et s N i :=
  s.map i f.hom.toAddMonoidHom f.comm

lemma etMap_id (x : Et s M i) : etMap s i (𝟙 M) x = x := by
  exact Sheaf.H.map_id_apply x

lemma etMap_comp (f : M ⟶ N) (g : N ⟶ V) (x : Et s M i) :
    etMap s i (f ≫ g) x = etMap s i g (etMap s i f x) :=
  Sheaf.H.map_comp_apply (actHom s f) (actHom s g) x

lemma etMap_add (f g : M ⟶ N) (x : Et s M i) :
    etMap s i (f + g) x = etMap s i f x + etMap s i g x :=
  Sheaf.H.map_add_apply (actHom s f) (actHom s g) x

lemma etMap_zero (x : Et s M i) : etMap s i (0 : M ⟶ N) x = 0 := by
  have := etMap_add s i (0 : M ⟶ N) 0 x
  rw [add_zero] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

instance (M : CRep R Γ) : Module R (Et s M i) where
  smul r x := etMap s i (r • 𝟙 M) x
  one_smul x := by change etMap s i _ _ = _; rw [one_smul, etMap_id]
  mul_smul a b x := by
    change etMap s i ((a * b) • 𝟙 M) x = etMap s i _ (etMap s i _ _)
    rw [← etMap_comp, Linear.comp_smul, Linear.smul_comp, Category.id_comp, mul_smul]
  add_smul a b x := by
    change etMap s i _ _ = etMap s i _ _ + etMap s i _ _
    rw [add_smul, etMap_add]
  zero_smul x := by change etMap s i _ _ = _; rw [zero_smul, etMap_zero]
  smul_add _ := map_add _
  smul_zero _ := map_zero _

lemma smul_et (a : R) (x : Et s M i) : a • x = etMap s i (a • 𝟙 M) x := rfl

def transfer (f : M ⟶ N) : Et s M i →ₗ[R] Et s N i :=
  { etMap s i f with
    map_smul' := fun r x => by
      change etMap s i _ (_ • _) = _ • etMap s i _ _
      rw [smul_et, smul_et, ← etMap_comp, ← etMap_comp, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, Category.comp_id, RingHom.id_apply] }

end maps

abbrev GroupAt (q : Primes) := GalAbs ℚ_[q]
abbrev loc (q : Primes) : GroupAt q →ₜ* Γ := (ratPlace q).loc
abbrev inertia (q : Primes) := localInertia ℚ_[q]

section cycles

variable (p) (M : CRep R Γ)

/-- Absolute 1-cocycles whose restrictions to inertia are principal away from p. -/
def Visits : Submodule R (M.Cochain 1) where
  carrier := {z | M.d 1 z = 0 ∧
    ∀ q, q ≠ p → ∃ x : M, ∀ g ∈ inertia q,
      z (fun _ => loc q g) = M.ρ (loc q g) x - x}
  zero_mem' := ⟨map_zero _, fun _ _ => ⟨0, by simp⟩⟩
  add_mem' := by
    rintro z t ⟨dz,hz⟩ ⟨dt,ht⟩
    refine ⟨by rw [map_add, dz, dt, add_zero], fun q h => ?_⟩
    obtain ⟨x,hx⟩ := hz q h
    obtain ⟨y,hy⟩ := ht q h
    refine ⟨x+y, fun g hg => ?_⟩
    rw [ContinuousMap.add_apply, hx g hg, hy g hg, map_add]; abel
  smul_mem' := by
    rintro r z ⟨dz,hz⟩
    refine ⟨by rw [map_smul, dz, smul_zero], fun q h => ?_⟩
    obtain ⟨x,hx⟩ := hz q h
    refine ⟨r • x, fun g hg => ?_⟩
    rw [ContinuousMap.smul_apply, hx g hg, map_smul, smul_sub]

abbrev Couple := M.Cochain 2 × ((q : Primes) → (M.res (loc q)).Cochain 1)

/-- Local primitive condition for a pair of an absolute cocycle and local cochains.
At p the second component is arbitrary. -/
def Pairs : Submodule R (Couple M) where
  carrier := {z | M.d 2 z.1 = 0 ∧
    (∀ q, q ≠ p → (M.res (loc q)).d 1 (z.2 q) = CRep.mapCochain (loc q) (𝟙 _) 2 z.1) ∧
    ∀ᶠ q in cofinite, ∀ g ∈ inertia q, z.2 q (fun _ => g) = z.2 q (fun _ => 1)}
  zero_mem' := ⟨map_zero _, fun _ _ => by simp, Eventually.of_forall (by simp)⟩
  add_mem' := by
    rintro z t ⟨dz,hz,ez⟩ ⟨dt,ht,et⟩
    refine ⟨by rw [Prod.fst_add, map_add, dz, dt, add_zero], fun q h => ?_, ?_⟩
    · rw [Prod.snd_add, Pi.add_apply, map_add, hz q h, ht q h, Prod.fst_add, map_add]
    · filter_upwards [ez, et] with q hz ht g hg
      rw [Prod.snd_add, Pi.add_apply, ContinuousMap.add_apply, ContinuousMap.add_apply, hz g hg, ht g hg]
  smul_mem' := by
    rintro r z ⟨dz,hz,ez⟩
    refine ⟨by rw [Prod.smul_fst, map_smul, dz, smul_zero], fun q h => ?_, ?_⟩
    · rw [Prod.smul_snd, Pi.smul_apply, map_smul, hz q h, Prod.smul_fst, map_smul]
    · filter_upwards [ez] with q hz g hg
      rw [Prod.smul_snd, Pi.smul_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply, hz g hg]

def PairsNull (z : Couple M) : Prop :=
  ∃ c : M.Cochain 1, M.d 1 c = z.1 ∧
    ∀ q, q ≠ p → ∃ x : M, ∀ g ∈ inertia q,
      c (fun _ => loc q g) - z.2 q (fun _ => g) = M.ρ (loc q g) x - x

variable {p M} {N : CRep R Γ} (f : M ⟶ N)

abbrev push (n : ℕ) := CRep.mapCochain (ContinuousMonoidHom.id Γ) (M := M) f n

def Visits.send (z : Visits p M) : Visits p N := ⟨push f 1 z, by
  refine ⟨?_, fun q h => ?_⟩
  · rw [push, CRep.d_map, z.property.1, map_zero]
  · obtain ⟨x,hx⟩ := z.property.2 q h
    refine ⟨f x, fun g hg => ?_⟩
    change f (z.val (fun _ => loc q g)) = _
    rw [hx g hg, map_sub, f.comm]⟩

def Pairs.send (z : Pairs p M) : Pairs p N :=
  ⟨(push f 2 z.val.1,
    fun q => CRep.mapCochain (ContinuousMonoidHom.id _) (M := M.res (loc q))
      (f.res (loc q)) 1 (z.val.2 q)), by
    refine ⟨?_, fun q h => ?_, ?_⟩
    · dsimp; rw [push, CRep.d_map, z.property.1, map_zero]
    · rw [CRep.d_map, z.property.2.1 q h]; rfl
    · filter_upwards [z.property.2.2] with q hz g hg
      exact congrArg f (hz g hg)⟩

end cycles

variable (R) in
/-- The simultaneous natural presentations we construct for étale cohomology. -/
structure Reading (s : Shelf p) where
  one (M : CRep R Γ) [Finite M] [DiscreteTopology M] : Visits p M →ₗ[R] Et s M 1
  two (M : CRep R Γ) [Finite M] [DiscreteTopology M] : Pairs p M →ₗ[R] Et s M 2
  one_onto (M : CRep R Γ) [Finite M] [DiscreteTopology M] : Function.Surjective (one M)
  two_onto (M : CRep R Γ) [Finite M] [DiscreteTopology M] : Function.Surjective (two M)
  one_zero {M : CRep R Γ} [Finite M] [DiscreteTopology M] (z : Visits p M) :
    one M z = 0 ↔ ∃ c, M.d 0 c = z
  two_zero {M : CRep R Γ} [Finite M] [DiscreteTopology M] (z : Pairs p M) :
    two M z = 0 ↔ PairsNull p M z
  one_transfer {M N : CRep R Γ} [Finite M] [DiscreteTopology M] [Finite N] [DiscreteTopology N]
    (f : M ⟶ N) (z : Visits p M) :
    transfer s 1 f (one M z) = one N (Visits.send f z)
  two_transfer {M N : CRep R Γ} [Finite M] [DiscreteTopology M] [Finite N] [DiscreteTopology N]
    (f : M ⟶ N) (z : Pairs p M) :
    transfer s 2 f (two M z) = two N (Pairs.send f z)
  records {M : CRep R Γ} [Finite M] [DiscreteTopology M] (z : Visits p M) :
    s.Records (act M) (fun g => z.val (fun _ => g)) (one M z)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet
