module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Finale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Ground
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree

/-!
# Representing the arena
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Common BSDSpec BSDSpec.Abelian BSDSpec.Conductor BSDSpec.P8.VII
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

open Law BSDSpec.P8.Law

variable (J : AV ℚ) {F : Type} [Field F] [NumberField F]
  (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure F) (p : Nat.Primes)

@[expose] def Arena : Set (GalAbs ℚ) :=
  split p ∩ (GalAbs.restrict i).range ∩ {f | fixedCount J.spec p f ∈ Icc 1 p.val}

variable [IsGalois ℚ F]

open GalAbs

lemma normal : (restrict i).range.Normal := by
  refine ⟨?_⟩
  intro f hf g
  rw [mem_range_restrict] at hf ⊢
  obtain ⟨τ,hτ⟩ := exists_gal_precomp (embedding i) (g.symm.toAlgHom.comp (embedding i))
  change ∀ x, _ = g⁻¹ ((embedding i) x) at hτ
  intro x
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hτ, hf,hτ]
  simp

lemma split_range (v : FPlace ℚ) (b : F →ₐ[ℚ] v.Completion)
    (σ : GalAbs v.Completion) : v.loc σ ∈ (restrict i).range := by
  let e := v.prolong.comp (embedding i)
  let a := IsScalarTower.toAlgHom ℚ v.Completion (AlgebraicClosure v.Completion)
  obtain ⟨τ,hτ⟩ := exists_gal_precomp (a.comp b) e
  apply (mem_range_restrict ..).mpr
  intro x
  apply embedding_injective v.prolong
  rw [v.loc_apply]
  change σ (e x) = e x
  erw [← hτ]
  exact AlgEquiv.commutes _ _

private lemma split_test :
    ∀ᶠ v : FPlace ℚ in cofinite,
      Nonempty (F →ₐ[ℚ] v.Completion) ↔ v.arithFrob ∈ (restrict i).range := by
  have ho := isOpen_range_restrict i
  filter_upwards [FPlace.eventually_inertia_le ho] with v hv
  let e := v.prolong.comp (embedding i)
  let a := IsScalarTower.toAlgHom ℚ v.Completion (AlgebraicClosure v.Completion)
  constructor
  · rintro ⟨b⟩
    exact split_range i v b _
  intro hf
  have all (σ : GalAbs v.Completion) : v.loc σ ∈ (restrict i).range :=
    local_induction σ (fun τ h => hv ⟨τ,h,rfl⟩) hf
      (fun g h x y => (map_mul v.loc g h).symm ▸ mul_mem x y)
      (((restrict i).range.isClosed_of_isOpen ho).preimage v.loc.continuous)
  refine ⟨(AlgEquiv.ofInjective a a.injective).symm.toAlgHom.comp (e.codRestrict _ ?_)⟩
  intro x
  change e x ∈ Set.range (algebraMap _ _)
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
  intro σ
  dsimp [e]
  rw [← v.loc_apply,(mem_range_restrict ..).mp (all σ)]

private lemma arena_conj : Invariant (Arena J i p) := by
  have h (g f : GalAbs ℚ) (hf : f ∈ Arena J i p) : g*f*g⁻¹ ∈ Arena J i p := by
    have hs := (split_conj p g f).mpr hf.1.1
    refine ⟨⟨hs,(normal i).conj_mem _ hf.1.2 _⟩, ?_⟩
    rw [_root_.Set.mem_ofPred, fixed_linear (σ := f) ⟨hs, g⁻¹, ?_⟩]
    · exact hf.2
    simp [← mul_assoc]
  exact fun g f => ⟨fun hf => by simpa [← mul_assoc] using h g⁻¹ _ hf, h g f⟩

theorem represented (ne : (Arena J i p).Nonempty) :
    Represents (Arena J i p) (arena J.spec F p) where
  clopen := by
    have ho := isOpen_range_restrict i
    refine ((clopen_split p).inter ⟨(restrict i).range.isClosed_of_isOpen ho,ho⟩).inter ?_
    simp_rw [fixedCount_eq]
    exact clopen_of_lc (J.lc_ρₙ _) (fun y => Nat.card (J.invSpace p.val y) ∈ _)
  conj := arena_conj J i p
  nonempty := ne
  eventual := by
    have st : ∀ᶠ q in cofinite,
        Nonempty (F →ₐ[ℚ] ℚ_[q.val]) ↔ (ratPlace q).arithFrob ∈ (restrict i).range :=
      split_test i
    filter_upwards [(represents_split J p).eventual, st] with q hs hi
    simp only [arena, Arena, _root_.Set.mem_ofPred, mem_inter_iff, SetLike.mem_coe, ← hs, ← hi,and_assoc]
    refine and_congr_right fun hq => and_congr_right fun _ => ?_
    rw [← fixed_prime ((linear_fits _).mpr ⟨hq,hs.mp hq,1,by simp⟩)]
    rw [show p.val • AddMonoidHom.id _ = nsmulAddMonoidHom (α := J.spec.pts ℚ_[q]) p.val by ext; simp]
    unfold Modn GS.pts Points.pts
    dsimp only [GS.spec]
    exact Iff.rfl

lemma huge (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val :=
  Subtype.val_injective.tendsto_cofinite.eventually (by rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
