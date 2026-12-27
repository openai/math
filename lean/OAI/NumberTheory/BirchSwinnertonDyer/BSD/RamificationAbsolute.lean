module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Herbrand

/-!
# Absolute upper groups

By compactness and Herbrand's theorem, the upper filtration on the
absolute group maps onto the filtration at each finite Galois level.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open IntermediateField Common.Herbrand
open scoped LocalNorm

-- Ease algebra instances on local intermediate fields
variable {F : Type*} [NontriviallyNormedField F] [LocalFld F]
    {E : Type*} [NontriviallyNormedField E] [LocalFld E]
    [NormedAlgebra F E] [FiniteDimensional F E] [IsGalois F E]

local notation "Lev" => FiniteGaloisIntermediateField F (AlgebraicClosure F)

lemma compact_exists {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [SemilatticeSup ι] [Nonempty ι] (S : ι → Set X) (hc : ∀ i, IsClosed (S i))
    (ha : Antitone S) (hn : ∀ i, (S i).Nonempty) : ∃ x, ∀ i, x ∈ S i := by
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun i j ↦ ⟨i ⊔ j, ha le_sup_left, ha le_sup_right⟩) hn
    (fun i ↦ (hc i).isCompact) hc
  exact ⟨x,Set.mem_iInter.mp hx⟩

private def W (r : ℝ) (L : Lev) :=
  (localUpperOver F L r).comap (GalAbs.quotient L.val).toMonoidHom

private lemma map_aux {L : Type*} [NontriviallyNormedField L] [LocalFld L]
    [NormedAlgebra F L] [FiniteDimensional F L] [IsGalois F L]
    (r : ℝ) (i : E →ₐ[F] L) (j : L →ₐ[F] AlgebraicClosure F) :
    ((localUpperOver F L r).comap (GalAbs.quotient j).toMonoidHom).map
      (GalAbs.quotient (j.comp i)).toMonoidHom = localUpperOver F E r := by
  let φ : Gal(L/F) →* Gal(E/F) := galRestrictHom i
  have hφ : ∀ σ x, i (φ σ x) = σ (i x) := galRestrictHom_apply i
  rw [← quotient_factor i j φ hφ, ← Subgroup.map_map,
    Subgroup.map_comap_eq_self_of_surjective, map_localUpperOver i φ hφ]
  exact GalAbs.quotient_surjective _

private lemma W_map (r : ℝ) (L : Lev) (i : E →ₐ[F] L) :
    (W r L).map (GalAbs.quotient (L.val.comp i)).toMonoidHom = localUpperOver F E r := by
  exact map_aux r i L.val

private lemma W_anti (r : ℝ) : Antitone (W (F := F) r) := by
  intro L M h
  refine Subgroup.map_le_iff_le_comap.mp ?_
  exact (W_map r M (show L →ₐ[F] M from inclusion h)).le

private lemma closed_W (r : ℝ) (L : Lev) :
    IsClosed (W r L : Set (GalAbs F)) :=
  (Set.toFinite (localUpperOver F L r : Set Gal(L/F))).isClosed.preimage (GalAbs.quotient L.val).continuous

theorem map_localUpper (i : E →ₐ[F] AlgebraicClosure F) (r : ℝ) :
    (localUpper F r).map (GalAbs.quotient i).toMonoidHom = localUpperOver F E r := by
  let e : E ≃ₐ[F] i.fieldRange := AlgEquiv.ofInjectiveField i
  have := e.toLinearEquiv.finiteDimensional
  have := IsGalois.of_algEquiv e
  let L₀ : Lev := ⟨i.fieldRange⟩
  have hi (L : Lev) (h : L₀ ≤ L) :
      (W r L).map (GalAbs.quotient i).toMonoidHom = localUpperOver F E r :=
    W_map r L (i.codRestrict L.toSubalgebra fun x ↦ h ⟨x,rfl⟩)
  refine le_antisymm ((Subgroup.map_mono (show localUpper F r ≤ W r L₀ from
    iInf_le _ _)).trans_eq (hi L₀ le_rfl)) ?_
  intro τ hτ
  obtain ⟨σ,hσ⟩ := compact_exists
    (fun L : Lev ↦ (W r L : Set (GalAbs F)) ∩ {σ | GalAbs.quotient i σ = τ})
    (fun L ↦ (closed_W r L).inter (isClosed_eq (GalAbs.quotient i).continuous continuous_const))
    (fun _ _ h _ hx ↦ ⟨W_anti r h hx.1,hx.2⟩)
    (fun L ↦ by
      obtain ⟨σ,hσ,e⟩ := (hi (L ⊔ L₀) le_sup_right).ge hτ
      exact ⟨σ, W_anti r le_sup_left hσ, e⟩)
  exact ⟨σ,Subgroup.mem_iInf.mpr fun L ↦ (hσ L).1,(hσ L₀).2⟩

lemma level_map_localUpper (L : Lev) (r : ℝ) :
    (localUpper F r).map (GalAbs.quotient L.val).toMonoidHom = localUpperOver F L r := by
  exact map_localUpper L.val r

variable (F)

lemma localWild_le_inertia : localWild F ≤ localInertia F := by
  rw [← localUpper_nonpos F le_rfl]
  intro σ hσ
  rw [mem_localWild] at hσ
  rw [mem_localUpper]
  intro L
  rw [localUpperOver_nonpos F L le_rfl]
  exact (isLower_localLower F L).anti (Nat.zero_le _) (hσ L)

lemma localUpper_le_wild {r : ℝ} (hr : 0 < r) : localUpper F r ≤ localWild F := by
  intro σ hσ
  rw [mem_localUpper] at hσ
  rw [mem_localWild]
  intro L
  exact (isLower_localLower F L).anti (Nat.one_le_iff_ne_zero.mpr
    (mt (psi_eq_zero (localLower F L)).mp hr.not_ge)) (hσ L)

lemma level_map_localWild (L : Lev) :
    (localWild F).map (GalAbs.quotient L.val).toMonoidHom = localLower F L 1 := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr (iInf_le _ _)) ?_
  have h : 0 < phi (localLower F L) 1 :=
    (phi_zero _).symm.trans_lt (strictMono_phi _ Nat.zero_lt_one)
  apply le_trans _ (Subgroup.map_mono (localUpper_le_wild F h))
  rw [level_map_localUpper L,localUpperOver,upper_eq,psi_phi]

instance normal_localUpper (r : ℝ) : (localUpper F r).Normal where
  conj_mem σ hσ g := by
    rw [mem_localUpper] at hσ ⊢
    intro L

    rw [map_mul,map_mul,map_inv]
    exact (normal_localUpperOver F L r).conj_mem _ (hσ L) _

instance normal_localWild : (localWild F).Normal where
  conj_mem σ hσ g := by
    rw [mem_localWild] at hσ ⊢
    intro L
    rw [map_mul,map_mul,map_inv]
    exact (normal_localLower F L 1).conj_mem _ (hσ L) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
