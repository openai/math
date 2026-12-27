module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed.Raise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.LocalRep

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo

/-! # Artin source for the octahedral seed -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed

open Common Filter

variable (X : Start three)

lemma openKer : IsOpen (((finiteLift X).toMonoidHom.ker) : Set Gℚ) :=
  Subgroup.isOpen_mono (show X.r.toMonoidHom.ker ≤ _ from by
    intro g hg
    change X.r g = 1 at hg
    exact show finiteLift X g = 1 from
      (finiteLift_eq X (hg.trans (map_one X.r).symm)).trans (map_one _))
    ((isOpen_discrete {1}).preimage X.r.continuous)

def oct : ArtinRep ℚ :=
  ArtinRep.fromMatrix _ (arch three) (openKer X)

lemma dim : (oct X).dim = 2 := ArtinRep.dim_fromMatrix ..

lemma char (g) : (oct X).character g = arch three ((finiteLift X).tr g) :=
  ArtinRep.char_fromMatrix ..


lemma integral (n : ℕ) : ∃ x, arch three x = (oct X).a n := by
  let i := archQ three
  have h g : (oct X).character g ∈ i.fieldRange := by rw [char]; exact ⟨_,rfl⟩
  obtain ⟨y,hy⟩ := (oct X).a_mem _ h n
  have hi : IsIntegral ℤ y :=
    (isIntegral_algHom_iff i.toIntAlgHom i.injective).mp (by
      change IsIntegral ℤ (i y)
      rw [hy]; exact (oct X).integral_a (dim X) n)
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (show IsIntegral ℤ_[three] y from hi.tower_top)
  exact ⟨x,(congrArg i hx).trans hy⟩

lemma inj : Function.Injective (arch three) :=
  (archQ three).injective.comp (IsFractionRing.injective _ _)

lemma invDim : (oct X).invDim = 0 := by
  obtain ⟨x,y,-,-,hne⟩ := X.big
  rw [← map_mul,← map_mul] at hne
  apply ArtinRep.invDim_fromMatrix (x:=x*y) (y:=y*x)
  change arch three (finiteLift X _ - finiteLift X _).det ≠ 0
  rw [Ne, ← map_zero (arch three),inj.eq_iff]
  intro hz
  have := congrArg mod₃ hz
  rw [RingHom.map_det,map_sub,map_zero] at this
  apply hne
  rw [← finiteLift_mod, ← finiteLift_mod]
  exact this

lemma ker (g) (h : X.r g = 1) : g ∈ (oct X).ρ.ker :=
  ArtinRep.ker_fromMatrix _ _ _ ((finiteLift_eq X (h.trans (map_one X.r).symm)).trans (map_one _))


lemma det {q} (hq : q ≠ three) :
    LinearMap.det ((oct X).ρ (Frob q)) = arch three (ω₃ q.val) := by
  rw [oct,ArtinRep.det_fromMatrix]
  exact congrArg _ ((finiteLift_det X _).trans (by rw [cyc_Frob hq,map_natCast]))

/-- Artin source for the octahedral seed. -/
public theorem source (X : Start three) :
    ∃ N : ℕ, N ≠ 0 ∧
      (∀ q ≠ three, X.r.UnramAt q → N.factorization q = 0) ∧
      (∀ q ≠ three, (X.r.loc q).Tame → N.factorization q ≤ 2) ∧
      ∃ f a, WeightOne X N f a := by
  refine ⟨_,(oct X).N_ne,fun q _ hu => ?_,fun q _ ht => ?_,?_⟩
  · rw [← Nat.cast_eq_zero (R:=ℝ), (oct X).factorization_N,(oct X).conductor_eq_zero]
    rintro _ ⟨σ,hσ,rfl⟩
    exact ker X _ (hu σ hσ)
  · apply (Nat.cast_le (α:=ℝ)).mp
    rw [(oct X).factorization_N, ← dim X]
    apply ArtinRep.conductor_le
    rintro r hr _ ⟨σ,hσ,rfl⟩
    exact ker X _ (ht σ (localUpper_le_wild _ hr hσ))

  choose a ha using integral X
  refine ⟨_,a, ?_, ?_,(oct X).controlled (dim X), ?_,?_⟩
  · rw [show arch three ∘ a = (oct X).a from funext ha]
    exact (oct X).qseries (dim X)
  · exact inj (by simp [ha])
  · intro γ hγ
    have hc : (oct X).character qbarConj = 0 := by
      rw [char,GRep.tr,finiteLift_conj]
      simp [signMat,Matrix.trace_fin_two]
    exact (oct X).transform (fun z => arch three (ω₃ z)) (dim X) hc (invDim X)
      (fun z hz => by rw [← map_pow,ω₃_sq hz.ne_zero,map_one])
      ((eventually_cofinite_ne three).mono (fun _ => det X))
      (dvd_mul_right ..) (dvd_mul_left ..) hγ

  · filter_upwards [eventually_cofinite_ne three,ArtinRep.almost_not_dvd (oct X).N_pos]
      with q hq hgood n
    apply inj
    rw [map_add,map_mul,map_mul, ← char,apply_ite (arch three),ha,ha,map_zero,ha,
      ← det X hq, ← (oct X).δ_unram q (dim X) hgood, (oct X).a_rec,
      (oct X).τ_unram q hgood,sub_add_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed
