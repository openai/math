module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ArchDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BoundedLifts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.CSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ExpSeq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeReal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Periods.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeTorus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.splitTorus.LieSplitTorus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochSemi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Lattice


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Periods
open Common CategoryTheory Function Module

variable (A : AV ℚ)

public theorem exists_isBlochMult (Q : Fin A.rank → A.dual.pts ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ m : ℕ, 0 < m → d ∣ m → A.IsBlochMult Q m := by
  obtain ⟨d,hd,h⟩ := A.exists_bounded_lifts Q
  refine ⟨2*d,mul_pos (by decide) hd, fun m hm hm' => ?_⟩
  obtain ⟨h₁,h₂⟩ := h m ((dvd_mul_left ..).trans hm')
  exact ⟨hm, even_iff_two_dvd.mpr ((dvd_mul_right ..).trans hm'), h₁, h₂⟩

variable (Q : Fin A.rank → A.dual.pts ℚ) {m : ℕ}

private theorem exp_double (Y : GS ℚ) [Y.IsSplitSemiAV] (x : Y.pts ℝ) :
    x + x ∈ (Y.expOver ℝ).range := by
  rw [GS.range_expOver_real]
  exact ⟨x, two_smul _ _⟩

private theorem real_basis :
    Nonempty (Basis (Fin A.dim) ℤ A.realLattice) := by
  refine ⟨Module.finBasisOfFinrankEq _ _ ?_⟩
  rw [ZLattice.rank ℝ A.realLattice, GS.finrank_lie, GS.dim_bc]

private theorem comparison (hm : Even m) :
    Set.BijOn ((A.blochProj (m • Q)).lieOver ℝ) (A.bloch (m • Q)).realLattice A.realLattice ∧
    (A.bloch (m • Q)).realComponents = 2 ^ A.rank * A.realComponents := by
  let T := GS.splitTorus ℚ (Fin A.rank)
  have e : T.realLattice = ⊥ := GS.realLattice_splitTorus
  have hc : T.realComponents = 2 ^ A.rank := by simp [T]
  rw [← hc]
  have h := A.bloch_smoothExact (m • Q)
  obtain ⟨s,hs,hs'⟩ := A.bloch_csplit Q hm
  let P := A.blochProj (m • Q)
  let G := A.bloch (m • Q)
  have sur : Surjective P.onRealLattice := by
    intro x
    obtain ⟨y,hy⟩ := (G.mem_range_realToBetti (s (A.realToBetti x))).mpr (by
      rw [← hs', A.bettiConj_realToBetti])
    exact ⟨y, A.realToBetti_injective (by rw [← P.onBetti_realToBetti,hy,hs])⟩
  have inj : Injective P.onRealLattice := (injective_iff_map_eq_zero _).mpr fun x hx => by
    obtain ⟨y,rfl⟩ := (h.exact_onRealLattice x).mp hx
    have : y = 0 := Subtype.ext (show y.val ∈ (⊥ : Submodule ℤ (T.LieOver ℝ)) from e ▸ y.property)
    rw [this,map_zero]
  refine ⟨?_, h.realComponents_of_split s hs (fun x => (hs' x).symm)⟩
  refine ⟨fun x hx => (P.onRealLattice ⟨x,hx⟩).property,
      fun x hx y hy h => congrArg Subtype.val
        (inj (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) (Subtype.ext h)), fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := sur ⟨x,hx⟩
  exact ⟨y,y.property,congrArg Subtype.val hy⟩

/-- To give the basis `lie` of `ArchFrame`, it suffices to choose
arbitrary lifts of the Néron basis. -/
public theorem blochLie_basis (q : Fin A.rank → A.dual.pts ℚ) (n : Basis (Fin A.dim) ℚ A.Lie)
    (v : Fin A.dim → (A.bloch q).Lie) (hv : ∀ i, (A.blochProj q).lie (v i) = n i) :
    ∃ b : Basis A.MarkIdx ℚ (A.bloch q).Lie, (∀ i, b (.inl i) = v i) ∧
      ∀ i, b (.inr i) =
        (GS.piι (fun _ => GS.Gm ℚ) i ≫ A.blochIncl q).lie ((GS.Gm.dlog ℚ).symm 1) := by
  have he := A.bloch_smoothExact q
  obtain ⟨b, h, h'⟩ := lift_basis (GS.splitTorus.lieBasis ℚ _) n
    he.injective_lie he.exact_lie v hv
  refine ⟨b,h,fun i => ?_⟩
  rw [h', GS.splitTorus.lieBasis_eq, GS.comp_lie]; rfl

public theorem frame (hm : Even m)
    (lifts : Fin A.rank → (A.bloch (m • Q)).pts ℚ) :
    Nonempty (A.ArchFrame (m • Q) lifts) := by
  obtain ⟨b⟩ := real_basis A
  let e : (A.bloch (m • Q)).realLattice ≃ₗ[ℤ] A.realLattice :=
    LinearEquiv.ofBijective
      ((((A.blochProj (m • Q)).lieOver ℝ).restrictScalars ℤ).restrict
        (p := (A.bloch (m • Q)).realLattice) (q := A.realLattice)
        (fun _ h => (comparison A Q hm).1.mapsTo h))
      (comparison A Q hm).1.bijective
  have he := A.bloch_smoothExact (m • Q)
  choose v hv using fun i => he.surjective_lie (A.neronBasis i)
  obtain ⟨l, hl₁, hl₂⟩ := blochLie_basis A _ A.neronBasis v hv
  have hlog (i : Fin A.rank) :
      ∃ y, (A.bloch (m • Q)).expOver ℝ y = (A.bloch (m • Q)).extend ℚ ℝ (2 • lifts i) := by
    rw [two_smul, map_add]
    exact exp_double (A.bloch (m • Q)) _
  choose y hy using hlog
  refine ⟨⟨_, A.neronBasis_spec, l, ?_, hl₂, b.map e.symm, y, hy⟩⟩
  intro i; rw [hl₁, hv]

public theorem archFacts [s : A.BlochSetup] : A.ArchFacts :=
  ⟨inferInstance, A.bloch_smoothExact _, (comparison A s.Q s.good.even).2,
   (comparison A s.Q s.good.even).1, fun _ => (A.G.extend_expOver ..).symm⟩

public theorem exists_setup : ∃ s : A.BlochSetup, A.dual.torsCount ∣ s.m := by
  obtain ⟨P,hP⟩ := A.exists_isMWBasis
  obtain ⟨Q,hQ⟩ := A.dual.exists_isMWBasis_of_rank A.rank_dual
  obtain ⟨d,hd,h⟩ := exists_isBlochMult A Q
  let m := d * A.dual.torsCount
  have hm := h m (mul_pos hd A.dual.torsCount_pos) (dvd_mul_right ..)
  choose l h₁ h₂ using fun i => hm.global_lift (P i)
  obtain ⟨f⟩ := frame A Q hm.even l
  exact ⟨⟨P,Q,hP,hQ,m,hm,l,h₁,h₂,f⟩, dvd_mul_left ..⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Periods
