module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Ref
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Reduction

/-!
# Real period of the whole family
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open scoped West

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Module
open scoped ComplexConjugate

namespace RealWave

private abbrev f := Complex.ofRealAm.toRingHom.toRatAlgHom

private def pulse : ℝ →+ refE.pts ℝ :=
  (flatExp (W 1) ℝ).comp (AddMonoidHom.mulLeft Omega)

private theorem map_pulse (r : ℝ) :
    refE.mapPts f (pulse r) = wave r := by
  change refE.mapPts f (flatExp (W 1) ℝ (Omega*r)) = _
  rw [map_flatExp _ f Complex.continuous_ofReal, map_mul]
  rfl

private theorem pulse_zero (r : ℝ) :
    pulse r = 0 ↔ ∃ n : ℤ, (n:ℝ)=r := by
  rw [← (refE.mapPts_injective f).eq_iff, map_pulse, map_zero, wave_eq_zero]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.re, by simpa using congrArg Complex.re ha⟩
  rintro ⟨n, rfl⟩
  exact ⟨n, by simp⟩

private theorem pulse_mem (P : refE.pts ℝ) (z : ℂ)
    (h : wave z = refE.mapPts f P) :
    P ∈ pulse.range ↔ ∃ n : ℤ, (n:ℝ)=z.im := by
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨a, ha⟩ := (wave_eq_zero (z - r)).mp (by rw [map_sub, h, map_pulse, sub_self])
    exact ⟨a.im, by simpa using congrArg Complex.im ha⟩
  rintro ⟨n, hn⟩
  refine ⟨z.re, refE.mapPts_injective f ?_⟩
  rw [map_pulse, ←h, eq_comm, ←sub_eq_zero, ←map_sub, wave_eq_zero]
  exact ⟨⟨0, n⟩, Complex.ext (by simp) (by simp [hn])⟩

private theorem pulse_two : pulse.range.index = 2 := by
  let w : ℂ := (1 + Complex.I)/2
  have wi : w.im = 1/2 := by simp [w]
  have wd : wave w = refE.mapPts f (D 1 ℝ) := by rw [map_D, wave_D]
  rw [AddSubgroup.index_eq_two_iff_exists_notMem_and]
  refine ⟨D 1 ℝ, ?_, fun P => ?_⟩
  · rw [pulse_mem _ _ wd, wi]
    rintro ⟨n, hn⟩
    have : n*2 = 1 := by exact_mod_cast (show (n:ℝ)*2=1 by linarith)
    omega
  obtain ⟨z, hz⟩ := wave_surjective (refE.mapPts f P)
  obtain ⟨a, ha⟩ := (wave_eq_zero (z - conj z)).mp (by
    rw [map_sub, ← map_wave_conj, hz, GS.mapPts_mapPts,
      show waveConj.comp f = f by ext; simp [f, waveConj],
      sub_self])
  have hz2 := congrArg Complex.im ha
  simp at hz2
  rcases Int.even_or_odd a.im with ⟨k, hk⟩|⟨k, hk⟩
  · exact Or.inr ((pulse_mem _ _ hz).mpr ⟨k, by rw [hk, Int.cast_add] at hz2; linarith⟩)
  left
  rw [pulse_mem _ (z+w) (by rw [map_add, map_add, hz, wd])]
  refine ⟨k+1, ?_⟩
  rw [hk] at hz2
  push_cast at *
  rw [Complex.add_im, wi]
  linarith

variable (d : ℕ) [NeZero d]

private def transport : refE.pts ℝ ≃+ (E d).pts ℝ :=
  twist 1 d (Real.sqrt d) (by rw [show 4 =2*2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]; simp)

private theorem pos : 0 < Omega / Real.sqrt d :=
  div_pos Omega_pos (by have := NeZero.pos d; positivity)

private def stretch : ℝ ≃ₗ[ℝ] (E d).LieOver ℝ :=
  (LinearEquiv.smulOfNeZero ℝ ℝ _ (pos d).ne').trans (dtOver (W d) ℝ).symm

private theorem flow (r : ℝ) :
    (E d).expOver ℝ (stretch d r) = transport d (pulse r) := by
  change flatExp (W d) ℝ (Omega / Real.sqrt d * r) = transport d (flatExp (W 1) ℝ (Omega*r))
  rw [transport, twist_flatExp, div_eq_inv_mul, mul_assoc]

theorem components : (E d).realComponents = 2 := by
  have : ((E d).expOver ℝ).range = pulse.range.map (transport d) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨r, rfl⟩ := (stretch d).surjective x
      exact ⟨_, ⟨r, rfl⟩, (flow d r).symm⟩
    rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨_, flow d r⟩
  rw [GS.realComponents_eq_index, this, AddSubgroup.index_map_equiv, pulse_two]

private theorem lattice (r : ℝ) :
    stretch d r ∈ (E d).realLattice ↔ ∃ n : ℤ, (n:ℝ)=r := by
  rw [GS.mem_realLattice, flow, EmbeddingLike.map_eq_zero_iff, pulse_zero]

private theorem exists_basis :
    ∃ b : Basis Unit ℤ (E d).realLattice, (b ()).val = stretch d 1 := by
  let f : ℤ →ₗ[ℤ] (E d).realLattice :=
    (((stretch d).toLinearMap.restrictScalars ℤ).comp
      (LinearMap.toSpanSingleton ℤ ℝ (1:ℝ))).codRestrict _ (fun n => by
      change stretch d (n • (1:ℝ)) ∈ _
      exact (lattice ..).mpr ⟨n, by simp⟩)
  have val (n : ℤ) : (f n).val = stretch d n := by
    change stretch d (n • (1:ℝ)) = _
    simp
  have bij : Function.Bijective f := by
    constructor
    · intro n m h
      have : (n:ℝ) = m := (stretch d).injective (by rw [← val, ← val, h])
      exact_mod_cast this
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := (stretch d).surjective x
    obtain ⟨n, rfl⟩ := (lattice ..).mp hx
    exact ⟨n, Subtype.ext (val n)⟩
  exact ⟨(Basis.singleton ..).map (.ofBijective _ bij), by simp [val]⟩

end RealWave

open RealWave

theorem period_eq {d : ℕ} [NeZero d] (hs : Squarefree d) :
    (E d).period = 2 * Omega / Real.sqrt d := by
  obtain ⟨b, hb⟩ := exists_basis d
  obtain ⟨b₀, h₀, hn⟩ := exists_dt_basis d hs
  let r := Omega / Real.sqrt d
  let b' := (E d).lieBasisOver ℝ b₀
  have vec : (fun i => (b i).val) = fun i => r • b' i := by
    funext i
    cases i
    rw [hb]
    apply (dtOver (W d) ℝ).injective
    change dtOver (W d) ℝ ((dtOver (W d) ℝ).symm (r*1)) = _
    rw [LinearEquiv.apply_symm_apply, map_smul,
      GS.lieBasisOver_apply, smul_eq_mul]
    congr 1
    exact ((dtOver_extend _ _).trans (by rw [h₀, map_one])).symm
  rw [(E d).period_eq_det' b b₀ hn, components, vec, mul_div_assoc]
  change _ * |b'.det _| = 2*r
  rw [AlternatingMap.map_smul_univ _ (fun _=>r), b'.det_self]
  simp [show 0≤r from (pos d).le]

theorem half_period : (E 1).period / 2 = Omega := by
  rw [period_eq squarefree_one]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
