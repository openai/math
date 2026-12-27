module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent

/-!
# Complex conjugation on periods
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

variable {R : Type} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  (G : GS R)

local notation "c" => Complex.conjAe.restrictScalars R

lemma conj_sq : c * c = 1 := AlgEquiv.ext fun _ => star_star _

@[simp] lemma conj_extend_real (x : G.pts ℝ) :
    c • G.extend ℝ ℂ x = G.extend ℝ ℂ x := by
  rw [smul_pts]
  change G.map _ _ (G.map _ _ _) = G.map _ _ _
  rw [map_map]
  exact G.map_congr (RingHom.ext fun r => Complex.conj_ofReal r) x

@[simp] lemma conj_lieExtend_real (x : G.LieOver ℝ) :
    c • G.lieExtendOver ℝ ℂ x = G.lieExtendOver ℝ ℂ x := by
  rw [smul_lie]
  simp only [lieExtendOver_apply, lieMapOver_apply]
  exact G.lieMap_lieMap_eq (RingHom.ext fun r => Complex.conj_ofReal r) x

variable [G.IsSmooth]

lemma conj_lie_eq (x : G.LieOver ℂ) :
    c • x = x ↔ x ∈ Set.range (G.lieExtendOver ℝ ℂ) := by
  refine ⟨fun h => (G.mem_range_lieExtendOver x).mpr (fun u => ?_),
    fun ⟨y,hy⟩ => hy ▸ G.conj_lieExtend_real y⟩
  rw [smul_lie] at h
  have e := G.lieDualOver_lieMapOver u (c).toAlgHom x
  rw [h] at e
  exact ⟨_,Complex.conj_eq_iff_re.mp e.symm⟩

lemma conj_exp (x : G.LieOver ℂ) :
    c • G.expOver ℂ x = G.expOver ℂ (c • x) :=
  G.smul_expOver c Complex.continuous_conj x

lemma conj_mem_betti (x : G.LieOver ℂ) :
    c • x ∈ G.betti ↔ x ∈ G.betti := by
  rw [mem_betti, mem_betti, ← conj_exp, smul_eq_zero_iff_eq]

/-- Conjugation involution on Betti. -/
def bettiConj : Module.End ℤ G.betti :=
  ((G.lieMapOver (c).toAlgHom).restrictScalars ℤ).restrict
    fun x hx => (G.conj_mem_betti x).mpr hx

@[simp] lemma bettiConj_coe (x : G.betti) :
    (G.bettiConj x : G.LieOver ℂ) = c • (x : G.LieOver ℂ) := rfl

@[simp] lemma bettiConj_bettiConj (x : G.betti) :
    G.bettiConj (G.bettiConj x) = x := by
  ext1
  rw [bettiConj_coe, bettiConj_coe, ← mul_smul, conj_sq, one_smul]

@[simp] lemma bettiConj_sq : G.bettiConj ^ 2 = 1 := by
  rw [sq]
  ext1
  exact G.bettiConj_bettiConj _

lemma lieExtend_real_mem_betti (x : G.LieOver ℝ) :
    G.lieExtendOver ℝ ℂ x ∈ G.betti ↔ x ∈ G.realLattice := by
  rw [mem_betti, ← G.extend_expOver, mem_realLattice,
    ← map_zero (G.extend ℝ ℂ), (G.extend_injective ℝ ℂ).eq_iff]

/-- Real periods inside Betti. -/
def realToBetti : G.realLattice →ₗ[ℤ] G.betti :=
  ((G.lieExtendOver ℝ ℂ).restrictScalars ℤ).restrict
    fun x hx => (G.lieExtend_real_mem_betti x).mpr hx

@[simp] lemma realToBetti_coe (x : G.realLattice) :
    (G.realToBetti x : G.LieOver ℂ) = G.lieExtendOver ℝ ℂ x := rfl

lemma realToBetti_injective : Function.Injective G.realToBetti :=
  fun _ _ h => Subtype.ext (G.lieExtendOver_injective ℝ ℂ (congrArg Subtype.val h))

@[simp] lemma bettiConj_realToBetti (x : G.realLattice) :
    G.bettiConj (G.realToBetti x) = G.realToBetti x :=
  Subtype.ext (G.conj_lieExtend_real x)

lemma mem_range_realToBetti (x : G.betti) :
    x ∈ LinearMap.range G.realToBetti ↔ G.bettiConj x = x := by
  constructor
  · rintro ⟨a,rfl⟩; exact G.bettiConj_realToBetti a
  · intro h
    obtain ⟨y,hy⟩ := (G.conj_lie_eq x).mp (congrArg Subtype.val h)
    exact ⟨⟨y,(G.lieExtend_real_mem_betti y).mp (hy.symm ▸ x.property)⟩,Subtype.ext hy⟩

lemma exact_realToBetti :
    Function.Exact G.realToBetti (⇑(G.bettiConj - 1)) := fun x =>
  sub_eq_zero.trans (G.mem_range_realToBetti x).symm

variable {G} {H : GS R} [H.IsSmooth]

lemma NatHom.onBetti_bettiConj (u : G ⟶ H) (x : G.betti) :
    u.onBetti (G.bettiConj x) = H.bettiConj (u.onBetti x) :=
  Subtype.ext (u.lieOver_smul c x)

lemma NatHom.onBetti_realToBetti (u : G ⟶ H) (x : G.realLattice) :
    u.onBetti (G.realToBetti x) = H.realToBetti (u.onRealLattice x) :=
  Subtype.ext (u.lieOver_lieExtendOver (S := ℝ) (T := ℂ) x)

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
