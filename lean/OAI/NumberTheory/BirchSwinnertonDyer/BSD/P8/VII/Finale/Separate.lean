module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Rich
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Room
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Arena
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Field disjointness by ramification
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Common BSDSpec BSDSpec.Abelian BSDSpec.Conductor BSDSpec.P8.VII
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

open Law BSDSpec.P8.Law

variable (J : AV ℚ)
variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Places F]
  (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure F)

/-- The layer and torsion field (with roots of unity) are linearly disjoint. -/
lemma separate (h : Room J F) :
    ∀ᶠ p : Nat.Primes in cofinite, (GalAbs.restrict i).range ⊔
      ((J.ρₙ p.val).ker ⊓ (cycMod ℚ p.val).ker) = ⊤ := by
  let H := (GalAbs.restrict i).range
  have : H.Normal := normal i
  have o : IsOpen (H : Set (GalAbs ℚ)) := GalAbs.isOpen_range_restrict i
  have ev : ∀ᶠ p : Nat.Primes in cofinite, (ratPlace p).inertia ≤ H :=
    FPlace.eventually_inertia_le o
  filter_upwards [ev] with p hp
  let K := (J.ρₙ p.val).ker ⊓ (cycMod ℚ p.val).ker
  change H ⊔ K = ⊤
  refine top_unique ?_
  rw [← P3.DyadExample.mink_subgroup]
  refine GalRam.subgroup_le (Subgroup.isClosed_of_isOpen _ <| Subgroup.isOpen_of_mem_nhds _
    (mem_of_superset (o.mem_nhds (one_mem H)) (le_sup_left : H ≤ H ⊔ K))) ?_
  intro v _
  by_cases e : p = v.p
  · subst p; exact hp.trans le_sup_left
  rcases h.doors v with ⟨b⟩ | ⟨g,-⟩
  · apply le_trans _ le_sup_left
    rintro _ ⟨σ,-,rfl⟩
    exact split_range i v b.some _
  · refine (le_inf (J.unram_ρₙ v g p e) ?_).trans le_sup_right
    have nd : ¬ v.p.val ∣ p.val := fun d =>
      e (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.prop p.prop).mp d).symm)
    exact fun _ => cycMod_inertia v nd

lemma often_rich (h : Room J F) (big : ∀ᶠ p in cofinite, Nonempty (Big J p)) :
    ∀ᶠ p in cofinite, Nonempty (Rich J i p) := by
  filter_upwards [big,separate J i h] with p b sep
  refine ⟨⟨b.some,fun L l => ?_⟩⟩
  obtain ⟨σ,c,rfl⟩ := l
  obtain ⟨_,⟨τ,rfl⟩,g,⟨kg,cg⟩,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (sep.ge (Subgroup.mem_top σ))
  exact ⟨τ,(mem_split ..).mpr ((Subgroup.mul_mem_cancel_right _ cg).mp c),
    by rw [map_mul,MonoidHom.mem_ker.mp kg,mul_one]; rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
