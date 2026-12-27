module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOverDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition

/-! The action on absolute places; origin and stabilizer. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

variable {F L : Level}

lemma Level.below_smul (h : F ≤ L) (g : L.G) (x : Place L) :
    below h (g • x) = restr h g • below h x :=
  letI : Algebra F L := (incl h).toAlgebra
  x.below_smul_restrictNormal F g

namespace AbsPlace

lemma abs_res (x : AbsPlace) (a : F) : (x.res F).abs a = x.abs a :=
  (x.abs_coe a).symm

lemma abs_base (x : AbsPlace) (q : ℚ) : x.abs q = x.base.abs q := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  rw [← x.below F, ← Place.abs_algebraMap, abs_res]
  rfl

lemma ext_abs {x y : AbsPlace} (h : ∀ a, x.abs a = y.abs a) : x = y :=
  ext fun F => Place.ext_abs fun a => by rw [abs_res, abs_res, h]

lemma AbsoluteImpl.below_res (x : AbsPlace) (h : F ≤ L) :
    Level.below h (x.res L) = x.res F := by
  let : Algebra F L := (Level.incl h).toAlgebra
  apply Place.ext_abs
  intro a
  change ((x.res L).below F).abs a = _
  rw [← Place.abs_algebraMap, abs_res, abs_res]
  rfl

instance : SMul GQ AbsPlace where
  smul g x :=
    { base := x.base
      abs := x.abs.comp g.symm.toAlgHom.toRingHom.injective
      res F := F.res g • x.res F
      below F := by rw [Place.below_smul, below]
      abs_coe {F} a := by
        change x.abs (g⁻¹ a) = (F.res g • x.res F).abs a
        rw [Place.abs_smul, abs_res, ← F.coe_res g⁻¹ a, map_inv]
        rfl }

@[simp] lemma base_smul (g : GQ) (x : AbsPlace) : (g • x).base = x.base := rfl

@[simp] lemma res_smul (g : GQ) (x : AbsPlace) (F : Level) :
    (g • x).res F = F.res g • x.res F := rfl

lemma abs_smul (g : GQ) (x : AbsPlace) (a : Qbar) :
    (g • x).abs a = x.abs (g⁻¹ a) := rfl

lemma abs_smul_apply (g : GQ) (x : AbsPlace) (a : Qbar) :
    (g • x).abs (g a) = x.abs a :=
  congrArg x.abs (g.symm_apply_apply a)

instance : MulAction GQ AbsPlace where
  one_smul x := ext fun _ => by rw [res_smul, map_one, one_smul]
  mul_smul g h x := ext fun _ => by rw [res_smul, res_smul, res_smul, map_mul, mul_smul]

instance : ContinuousSMul GQ AbsPlace where
  continuous_smul := continuous_induced_rng.mpr (continuous_pi fun F =>
    (continuous_of_discreteTopology (f := fun p : F.G × Place F => p.1 • p.2)).comp
      ((F.continuous_res.comp continuous_fst).prodMk
        ((continuous_res F).comp continuous_snd)))

@[simp] lemma isArch_smul (g : GQ) (x : AbsPlace) :
    (g • x).IsArch ↔ x.IsArch := Iff.rfl

lemma exists_smul_eq {x y : AbsPlace} (h : x.base = y.base) :
    ∃ g : GQ, g • x = y := by
  let s (F : Level) := {g : GQ | (g • x).res F = y.res F}
  have smono : Antitone s := by
    intro F L h g hg
    show (g • x).res F = y.res F
    simpa only [AbsoluteImpl.below_res] using congrArg (Level.below h)
      (show (g • x).res L = y.res L from hg)
  have scl (F) : IsClosed (s F) :=
    isClosed_eq ((continuous_res F).comp (continuous_id'.smul continuous_const)) continuous_const
  have sne (F) : (s F).Nonempty := by
    obtain ⟨g,hg⟩ := Place.exists_smul_eq
      (show (x.res F).below ℚ = (y.res F).below ℚ by rw [below, below, h])
    obtain ⟨σ,rfl⟩ := F.surjective_res g
    exact ⟨σ,hg⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    s smono.directed_ge sne (fun F => (scl F).isCompact) scl
  exact ⟨g, ext (Set.mem_iInter.mp hg)⟩

end AbsPlace

variable {v : Place ℚ}

namespace PlaceOver

/-- Basepoint determined by the choices of prolongations in the field API. -/
def origin (v : Place ℚ) : PlaceOver v :=
  ⟨{ base := v
     abs := v.absClosure
     res F := v.over F.toIntermediateField.val
     below _ := v.below_over _
     abs_coe {F} a := (v.abs_over F.toIntermediateField.val a).symm },
   rfl⟩

lemma res_origin (v : Place ℚ) (F : Level) :
    (origin v).val.res F = v.over F.toIntermediateField.val := rfl

instance : Nonempty (PlaceOver v) := ⟨origin v⟩

instance : MulAction GQ (PlaceOver v) where
  smul g x := ⟨g • x.1, x.2⟩
  one_smul x := Subtype.ext (one_smul GQ x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

@[simp] lemma val_smul (g : GQ) (x : PlaceOver v) :
    (g • x).val = g • x.1 := rfl

instance : ContinuousSMul GQ (PlaceOver v) where
  continuous_smul := continuous_induced_rng.mpr
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))

instance : MulAction.IsPretransitive GQ (PlaceOver v) where
  exists_smul_eq x y :=
    let ⟨g,hg⟩ := AbsPlace.exists_smul_eq (x.2.trans y.2.symm)
    ⟨g,Subtype.ext hg⟩

instance : CompactSpace (PlaceOver v) :=
  Function.Surjective.compactSpace (continuous_id'.smul continuous_const)
    (MulAction.exists_smul_eq GQ (origin v))

end PlaceOver

lemma AbsPlace.abs_origin (v : Place ℚ) (a : Qbar) :
    (PlaceOver.origin v).val.abs a = v.absClosure a := rfl

namespace PlaceOver

lemma smul_origin_eq_iff {g : GQ} :
    g • origin v = origin v ↔ g ∈ v.decomp := by
  rw [Subtype.ext_iff, val_smul, v.mem_decomp_iff]
  constructor
  · intro h a
    have he := AbsPlace.abs_smul_apply g (origin v).val a
    rw [h, AbsPlace.abs_origin, AbsPlace.abs_origin] at he
    exact he
  · intro h
    apply AbsPlace.ext_abs
    intro a
    obtain ⟨a,rfl⟩ := g.surjective a
    rw [AbsPlace.abs_smul_apply, AbsPlace.abs_origin, AbsPlace.abs_origin, h]

lemma stabilizer_origin (v : Place ℚ) :
    MulAction.stabilizer GQ (origin v) = v.decomp :=
  Subgroup.ext fun _ => smul_origin_eq_iff

lemma loc_smul_origin (v : Place ℚ) (σ : GalAbs v.Completion) :
    v.loc σ • origin v = origin v :=
  smul_origin_eq_iff.mpr ⟨σ,rfl⟩

end PlaceOver

namespace AbsPlace

instance : TotallyDisconnectedSpace AbsPlace :=
  isEmbedding_res.isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)

lemma isClopen_base (v : Place ℚ) : IsClopen {x : AbsPlace | x.base = v} :=
  (isClopen_discrete {v}).preimage continuous_base

lemma isClopen_res (F : Level) (w : Place F) : IsClopen {x : AbsPlace | x.res F = w} :=
  (isClopen_discrete {w}).preimage (continuous_res F)

lemma isCompact_base (v : Place ℚ) : IsCompact {x : AbsPlace | x.base = v} :=
  isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (PlaceOver v))

lemma isCompact_res (F : Level) (w : Place F) : IsCompact {x : AbsPlace | x.res F = w} :=
  (isCompact_base (w.below ℚ)).of_isClosed_subset (isClopen_res F w).isClosed <| by
    rintro x (rfl : x.res F = w)
    exact (x.below F).symm

instance : WeaklyLocallyCompactSpace AbsPlace :=
  ⟨fun x => ⟨_, isCompact_base x.base, (isClopen_base _).isOpen.mem_nhds rfl⟩⟩

open scoped LocalNorm PlaceNorm

lemma exists_algHom {x : AbsPlace} {v : Place ℚ} (h : x.base = v) :
    ∃ σ : Qbar →ₐ[ℚ] AlgebraicClosure v.Completion, ∀ a, ‖σ a‖ = x.abs a := by
  obtain ⟨g,rfl⟩ := exists_smul_eq ((PlaceOver.origin v).property.trans h.symm)
  exact ⟨v.prolong.comp g.symm.toAlgHom, fun _ => rfl⟩

lemma exists_embedding {x : AbsPlace} {v : Place ℚ} (h : x.base = v)
    (M : Type*) [NormedField M] [CharZero M] [IsAlgClosed M]
    [NormedAlgebra v.Completion M] :
    ∃ σ : Qbar →ₐ[ℚ] M, ∀ a, ‖σ a‖ = x.abs a := by
  obtain ⟨i,hi⟩ := exists_algHom h
  let j : AlgebraicClosure v.Completion →ₐ[v.Completion] M := IsAlgClosed.lift
  exact ⟨(j.restrictScalars ℚ).comp i, fun a => (norm_algHom j _).trans (hi a)⟩

lemma exists_padic {x : AbsPlace} {p : Nat.Primes} (h : x.base = .finite (ratPlace p))
    (M : Type*) [NormedField M] [CharZero M] [IsAlgClosed M]
    [NormedAlgebra ℚ_[p] M] :
    ∃ σ : Qbar →ₐ[ℚ] M, ∀ a, ‖σ a‖ = x.abs a :=
  exists_embedding h M

lemma IsArch.exists_complex {x : AbsPlace} (h : x.IsArch) :
    ∃ σ : Qbar →ₐ[ℚ] ℂ, ∀ a, ‖σ a‖ = x.abs a :=
  exists_embedding h ℂ

end AbsPlace

namespace PlaceOver

section Embedding

variable (v) {M : Type*} [NormedField M] [CharZero M] [IsAlgClosed M]
  [NormedAlgebra v.Completion M]

lemma exists_embedding (i : Qbar →ₐ[ℚ] M) :
    ∃ x : PlaceOver v, ∀ a, x.val.abs a = ‖i a‖ := by
  obtain ⟨j,hj⟩ := AbsPlace.exists_embedding (origin v).property M
  let := j.toAlgebra
  refine ⟨(i.restrictNormal' Qbar)⁻¹ • origin v, fun a => ?_⟩
  rw [val_smul, AbsPlace.abs_smul, inv_inv, ← hj]
  exact congrArg norm (i.restrictNormal_commutes Qbar a)

/-- Place induced by an embedding. -/
def ofEmbedding (i : Qbar →ₐ[ℚ] M) : PlaceOver v :=
  (exists_embedding v i).choose

lemma abs_ofEmbedding (i : Qbar →ₐ[ℚ] M) (a) :
    (ofEmbedding v i).val.abs a = ‖i a‖ :=
  (exists_embedding v i).choose_spec a

lemma surjective_ofEmbedding :
    Function.Surjective (ofEmbedding v (M := M)) := by
  intro x
  obtain ⟨i,hi⟩ := AbsPlace.exists_embedding x.property M
  exact ⟨i, Subtype.ext (AbsPlace.ext_abs fun a => by rw [abs_ofEmbedding, hi])⟩

end Embedding
end PlaceOver
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
