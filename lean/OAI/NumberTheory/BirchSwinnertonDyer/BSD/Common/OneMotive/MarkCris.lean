module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.KummerMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LeftExact

/-!
# Frobenius-fixed lift of a mark

Admissibility of the marked coefficient, unique lift of each bounded
mark, and its tangent. Also uniqueness even when other marks are
unbounded.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.OneMotive

open P4 Hodge

variable {Y : GS ℚ} [Y.IsSemiAV] {a : Shape} (M : OneMotive Y a) (p : Nat.Primes)

lemma mark_hasPrimitive_st (i : a) :
    HasPrimitive .st (base p) (Y.cof.localRep p).V (M.markCocycleV p p i) :=
  Y.cof_hasPrimitive_st p _ _ (M.isKummerLoc_mark p p i)

theorem mark_hasLog (i : a) (hi : M.point i ∈ Y.boundedAt p) :
    HasLog (base p) (Y.cof.localRep p).V (M.markCocycleV p p i)
      ((Y.cofLieChart p).symm (Y.padicLogOver ℚ_[p]
        ⟨Y.extend ℚ ℚ_[p] (M.point i), hi⟩)) :=
  Y.cof_hasLog p _ _ (M.isKummerLoc_mark p p i)

private theorem cof_extension {k : Kind} (h : IsAdm k (base p) (Y.cof.localRep p).V)
    (hm : ∀ i, HasPrimitive k (base p) (Y.cof.localRep p).V (M.markCocycleV p p i)) :
    IsAdm k (base p) (M.cof.localRep p).V := by
  apply h.extension (M.ι.localV p) (M.π.localV p).hom
    (M.exact_atPrimeV p p).linearMap_ker_eq.le (Pi.basisFun ℚ_[p] a).span_eq
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply]
  exact ⟨_, _, M.π_atPrimeV_mark p p i, M.mark_shiftV p p i, hm i⟩

theorem cof_isPotST : IsPotST (base p) (M.cof.localRep p).V := by
  apply (Y.cof_isPotST p).extension (M.ι.localV p) (M.π.localV p).hom
    (M.exact_atPrimeV p p).linearMap_ker_eq.le (Pi.basisFun ℚ_[p] a).span_eq
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply]
  exact ⟨_, _, M.π_atPrimeV_mark p p i, M.mark_shiftV p p i, M.mark_hasPrimitive_st p i⟩

theorem cof_isDR : IsDR (base p) (M.cof.localRep p).V :=
  M.cof_extension p (Y.cof_isDR p) fun i => (M.mark_hasPrimitive_st p i).mono le_top

theorem cof_isCris (h : IsCris (base p) (Y.cof.localRep p).V)
    (hm : ∀ i, M.point i ∈ Y.boundedAt p) :
    IsCris (base p) (M.cof.localRep p).V :=
  M.cof_extension p h fun i => (M.mark_hasLog p i (hm i)).hasPrimitive

local notation "πC" => Cris.map (base p) (M.π.localV p)

theorem cris_phi_ext (d d' : Cris (base p) (M.cof.localRep p).V)
    (hd : Cris.phi (base p) _ d = d) (hd' : Cris.phi (base p) _ d' = d')
    (h : πC d = πC d') : d = d' := by
  obtain ⟨v, hv⟩ :=
    (D.map_exact .cris (M.injective_ι_atPrimeV p p) (M.exact_atPrimeV p p) (d - d')).mp
      ((map_sub πC d d').trans (sub_eq_zero.mpr h))
  change Cris.map (base p) (M.ι.localV p) v = d - d' at hv
  have hφ : Cris.phi (base p) _ v = v := by
    refine D.map_injective .cris (f := M.ι.localV p) (M.injective_ι_atPrimeV p p) ?_
    rw [← Cris.phi_map, hv, map_sub, hd, hd']
  rw [Y.cof_noCrisFixed p v hφ, map_zero] at hv
  exact sub_eq_zero.mp hv.symm

private theorem exists_primCris (i : a) :
    ∃ d : Cris (base p) (M.cof.localRep p).V, Cris.phi (base p) _ d = d ∧
      ∀ hi : M.point i ∈ Y.boundedAt p,
        (πC d).val = Periods.pure p _ (Pi.single i 1) ∧
        Tangent.mk (base p) _ (Cris.toDR (base p) _ d) =
          Tangent.map (base p) (M.ι.localV p)
            ((Y.cofLieChart p).symm (Y.padicLogOver ℚ_[p]
              ⟨Y.extend ℚ ℚ_[p] (M.point i), hi⟩)) := by
  by_cases hi : M.point i ∈ Y.boundedAt p
  · obtain ⟨d, hd, hπ, ht⟩ := (M.mark_hasLog p i hi).lift (M.ι.localV p) _
      (M.mark_shiftV p p i) (M.π.localV p) (M.atPrimeV_zero p p)
    exact ⟨d, hd, fun _ => ⟨hπ.trans (congrArg _ (M.π_atPrimeV_mark p p i)), ht⟩⟩
  · exact ⟨0, map_zero _, fun h => (hi h).elim⟩

/-- Primitive at mark i: Frobenius-fixed lift when i is bounded. -/
@[no_expose] def primCris (i : a) : Cris (base p) (M.cof.localRep p).V :=
  (M.exists_primCris p i).choose

lemma phi_primCris (i : a) : Cris.phi (base p) _ (M.primCris p i) = M.primCris p i :=
  (M.exists_primCris p i).choose_spec.1

variable {i : a}

lemma π_primCris (hi : M.point i ∈ Y.boundedAt p) :
    (πC (M.primCris p i)).val = Periods.pure p _ (Pi.single i 1) :=
  ((M.exists_primCris p i).choose_spec.2 hi).1

theorem tangent_primCris (hi : M.point i ∈ Y.boundedAt p) :
    Tangent.mk (base p) _ (Cris.toDR (base p) _ (M.primCris p i)) =
      Tangent.map (base p) (M.ι.localV p)
        ((Y.cofLieChart p).symm (Y.padicLogOver ℚ_[p]
          ⟨Y.extend ℚ ℚ_[p] (M.point i), hi⟩)) :=
  ((M.exists_primCris p i).choose_spec.2 hi).2

lemma eq_primCris (hi : M.point i ∈ Y.boundedAt p) (d : Cris (base p) (M.cof.localRep p).V)
    (hd : Cris.phi (base p) _ d = d) (hπ : (πC d).val = Periods.pure p _ (Pi.single i 1)) :
    d = M.primCris p i :=
  M.cris_phi_ext p d _ hd (M.phi_primCris p i) (D.ext (hπ.trans (M.π_primCris p hi).symm))

variable {Z : GS ℚ} [Z.IsSemiAV]

lemma map_primCris (N : OneMotive Z a) (f : M.cof ⟶ N.cof) (h : f ≫ N.π = M.π)
    (hi : M.point i ∈ Y.boundedAt p) (hi' : N.point i ∈ Z.boundedAt p) :
    Cris.map (base p) (f.localV p) (M.primCris p i) = N.primCris p i := by
  apply N.eq_primCris p hi'
  · rw [Cris.phi_map, phi_primCris]
  · rw [← LinearMap.comp_apply, ← D.map_comp, ← Coeff.comp_localV, h]
    exact M.π_primCris p hi

lemma map_primCris_absolute (f : M.cof ⟶ Z.cof) (i : a) :
    Cris.map (base p) (f.localV p) (M.primCris p i) = 0 :=
  Z.cof_noCrisFixed p _ (by rw [Cris.phi_map, phi_primCris])

end BSD.Common.OneMotive

end OAI.NumberTheory.BirchSwinnertonDyer
