module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike.Terrain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Pin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.KummerPin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteHeightTate

/-!
# From polar part to Kummer coordinates

For elliptic curves the log is scalar-valued; just one direction over
the model field generates. Apply the path calculation to this direction
times parameters in the larger field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike
open Common Hodge _root_.CategoryTheory CategoryTheory
open scoped LocalIntAlgebra

open Filter Topology
open BSDSpec.Kato Cubic
open scoped Classical

variable {p : Nat.Primes}

-- Cf. OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/Placement.lean.
open scoped LocalNorm in
private lemma at_height (E : EC ℚ) (p : Nat.Primes) :
    ∃ K : Base p, (Stratum E K).HasFiniteHeightModel := by
  obtain ⟨K, hK, hf, hm⟩ :=
    (E.toGS.bc (algebraMap ℚ ℚ_[p])).potential_finiteHeight (PadicAlgCl p)
  let L := Base.ofField K
  change (E.toGS.bc ((algebraMap ℚ_[p] K).comp (algebraMap ℚ _))).HasFiniteHeightModel at hm
  rw [Subsingleton.elim ((algebraMap ℚ_[p] K).comp (algebraMap ℚ _)) (algebraMap ℚ K)] at hm
  exact ⟨L, hm⟩

variable {K : Base p}

private lemma direction (E : EC ℚ) (M : Post E K) [M.scheme.IsSmooth] [IsIso M.generic] :
    ∃ w, rate M w ≠ 0 := by
  by_contra! h
  have z : E.readingOver K = 0 := by
    refine M.isBaseChange_lie.algHom_ext _ _ fun w =>
      (mul_eq_zero.mp (h w)).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero))
  obtain ⟨x, hx⟩ := E.exists_level K
  change E.readingOver K _ = _ at hx
  rw [z] at hx
  exact zero_ne_one hx

private abbrev via {F L : Type} [NontriviallyNormedField F] [NontriviallyNormedField L]
    (f : F →+* L) (hf : Isometry f) : NormedAlgebra F L :=
  letI := f.toAlgebra
  { norm_smul_le := by
      intro x y
      change ‖f x * y‖ ≤ _
      rw [norm_mul, hf.norm_map_of_map_zero (map_zero f)] }

variable {W : WeierstrassCurve ℤ} [(W.baseChange ℚ).IsElliptic]

local notation "E" => ec (W.baseChange ℚ)

-- Take as input the slopes c computed in Ridge. For any s,
-- set path parameter b with b * rate = p^m * s.
private lemma walk (R : Rig E W p)
    (speed : R.F.speed = adjust (W.baseChange ℚ))
    (torsion : ∀ v n, R.F.torsion v n = (π _).symm ((E).tateCofEquiv p v n))
    {M : Post E K} [M.scheme.IsSmooth] [M.scheme.Separated] (st : Sturdy M)
    (e : M.scheme.CharPairing K)
    (w : M.scheme.Lie) (hw : rate M w ≠ 0)
    (c : (E).cofShape → Cp p)
    (hc : ∀ i, algebraMap K (Cp p) (rate M w) * c i = p^2 * incline M e w i)
    (H : Type) [NontriviallyNormedField H] [CharZero H] [IsUltrametricDist H]
    [CompleteSpace H] [IsAlgClosed H]
    (f : Cp p →+* H) (hf : Isometry f) :
    KummerCoordinates R.F (f.comp (algebraMap _ _)) (f ∘ c) := by
  let := via f hf
  let := NormedAlgebra.restrictScalars K (Cp p) H
  have : IsScalarTower K (Cp p) H := .of_algebraMap_eq fun _ => rfl
  have hp := norm_small K H
  have := FormalBase.localInt p hp
  let r := algebraMap K H (rate M w)
  have hr : r ≠ 0 := (map_ne_zero _).mpr hw
  intro s
  have hs : Tendsto (fun n : ℕ => (p : H)^n * s / r) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul_const s).div_const r
  obtain ⟨m,hm⟩ := (hs.norm.eventually (gt_mem_nhds (by simp : ‖(0 : H)‖ < 1))).exists
  let b : LocalInt H := ⟨_, le_of_lt hm⟩
  have hb : (b : H) * algebraMap K H (rate M w) = p^m * s := div_mul_cancel₀ _ hr
  obtain ⟨u, hu, hd⟩ := reach st e w b
  refine ⟨m, (π _).symm (out M (stroll M w b)), u, ?_, fun i => ?_, fun n => ?_⟩
  · rw [speed, ← hb]
    exact terrain _ M w b
  · have h : algebraMap K H (rate M w) * f (c i) =
        p^2 * algebraMap (Cp p) H (incline M e w i) := by
      simpa only [map_mul, map_pow, map_natCast] using! congrArg f (hc i)
    rw [Function.comp_apply, ← hb, mul_comm (f (c i)), mul_assoc, h, mul_left_comm]
    exact hu i
  · obtain ⟨y,hy,v,hv,j⟩ := hd n
    refine ⟨(π _).symm y, by rw [← map_nsmul, hy], v, hv, fun σ hi hl hs' => ?_⟩
    have hf' (x) : σ (f x) = f x := (Cp.denseRange p).induction_on x
      (isClosed_eq (hi.continuous.comp hf.continuous) hf.continuous) hl
    have hb' : σ b = b := by
      have hr' : σ r = r := hf' _
      change σ (_ / _) = _
      rw [map_div₀, map_mul, map_pow, map_natCast, hs', hr']
    obtain ⟨z,hz,g⟩ := j σ.toRingHom hi hb' hf'
    refine ⟨z, (π _).injective ?_, g⟩
    rw [map_sub, natural, natural, torsion, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact hz

theorem arrive (R : Rig E W p)
    (speed : R.model.speed = adjust (W.baseChange ℚ))
    (torsion : ∀ v n, R.model.torsion v n =
      (π _).symm ((E).tateCofEquiv p v n))
    (d) : KummerPin R.F d := by
  obtain ⟨K, M, hs, hfin, hsep, iso, hm⟩ := at_height E p
  have st : Sturdy M :=
    ⟨GS.FiniteHeight.of_iso (asIso M.generic).symm GS.FiniteHeight.charZero, hm⟩
  have good := M.scheme.intTateResults K st.1 st.2
  obtain ⟨e⟩ := good.pairing
  obtain ⟨w, hw⟩ := direction E M

  -- Compute those slopes via the period in the given Pin.
  have hv : Fixture E p R.F.v R.F.s :=
    ⟨R.F.nonzero, R.x, R.z, rfl, R.kummer.symm, rfl⟩
  obtain ⟨I⟩ := (d.B.uniqueness (fontaine p)).1
  obtain ⟨x, hx, hx'⟩ := Calibration.principal E K hv d I

  let z i := BDR.t p * Periods.col p x.val i
  let c i := BDR.residue (z i)
  have ridge i := ridge_first M e good w hw x hx' i
  have iz (i) : I.e (d.B.t * d.x i) = z i := by
    rw [map_mul, I.t, hx, RingEquiv.apply_symm_apply]
    rfl
  have plus (i) : d.B.t * d.x i ∈ d.B.plus := by
    rw [← I.plus, iz]
    exact (ridge i).1
  have cp (i) : I.c (d.B.θ ⟨_, plus i⟩) = c i := by
    rw [I.θ]
    exact congrArg BDR.residue (iz i)

  refine ⟨plus, ?_⟩
  intro H _ _ _ _ _ j hj
  let f : Cp p →+* H := j.comp I.c.symm.toRingHom
  have ef (b) : j b = f (I.c b) := congrArg j (I.c.symm_apply_apply b).symm
  have hf : Isometry f := by
    intro a b
    obtain ⟨a, rfl⟩ := I.c.surjective a
    obtain ⟨b, rfl⟩ := I.c.surjective b
    erw [← ef, ← ef, hj, I.isometry]
  have he : j.comp d.B.emb = f.comp (algebraMap _ _) :=
    RingHom.ext fun a => (ef _).trans (congrArg f (I.emb a))
  have hc : (fun i => j (d.B.θ ⟨_, plus i⟩)) = f ∘ c :=
    funext fun i => (ef _).trans (congrArg f (cp i))
  rw [he, hc]
  exact walk R speed torsion st e w hw c (fun i => (ridge i).2) H f hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Hike
