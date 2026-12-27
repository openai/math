module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Dyadic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Fleet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Wheel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.CabinDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geometric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeHodge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobTracks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BridgePeriod

/-!
# Hodge rotations of a Betti marking in a cohomological system
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn P6.Higher Filter TensorProduct
open scoped _root_.Topology

open Common Sing _root_.Matrix Matrix Module
open scoped Common.Analytic ComplexConjugate

namespace Night

variable (A : AV ℚ)

private abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

local notation "inc" => (PadicInt.Coe.ringHom (p := 2))
local notation "r" => algebraMap ℚ Qbar
local notation "b" => arch r

private abbrev Y := (Betti (A.pt b) ℚ).slice 1
private abbrev L : Rzn (Y A) := A.qp.realizeN r 1

private def read (i : A.cofShape) : Dual ℚ (Y A) where
  toFun x := A.skim b ℚ x.val i
  map_add' := by intros; simp
  map_smul' := by intros; simp [GS.skim_smul]

private def seed (t : A.cofShape → ℚ) : Y A := ⟨_, A.deg_unskim b t⟩

private theorem read_seed (i t) : read A i (seed A t) = t i :=
  congrFun (A.skim_unskim b t) i

private theorem view {K : Type} [Field K] [CharZero K] (i : A.cofShape) (x) :
    BC.row (read A i) x = A.skim b K (inflateN (A.pt b) K 1 x).val i := by
  induction x using induction_emb with
  | emb =>
    rw [row_emb, inflateN_emb]
    change _ = A.skim _ _ (bCoeff _ _ _) _
    rw [GS.skim_bCoeff]
    rfl
  | add => simp [*]
  | smul => simp [GS.skim_smul, *]

private theorem ext {x y : ℂ ⊗[ℚ] Y A}
    (h : ∀ i, BC.row (read A i) x = BC.row (read A i) y) : x = y := by
  simp only [view] at h
  apply inflateN_injective (A.pt b) ℂ 1
  exact Subtype.ext (A.skim_ext b (inflateN _ _ _ x).prop
    (inflateN _ _ _ y).prop (funext h))

private theorem moveAt (σ τ : Qbar →+* ℂ)
    {s t} (hs : σ.comp r = s) (ht : τ.comp r = t) (x) :
    A.skim t ℚ_[2] (A.qp.galAt ℚ_[2] r σ τ hs ht x) =
      ((A.cof.act two (swapGal τ σ)).map inc)ᵀ *ᵥ A.skim s ℚ_[2] x := by
  subst s t
  exact A.skim_gal r σ τ two inc x

private theorem move (g x) :
    A.skim b ℚ_[2] (A.qp.gact r ℚ_[2] g x) =
      ((A.cof.act two g⁻¹).map inc)ᵀ *ᵥ A.skim b ℚ_[2] x := by
  have hg : g ∈ fixer r := Subsingleton.elim ..
  rw [← QP.galAt_eq_gact _ _ _ hg, moveAt, ← inv_swapGal, swapGal_qbar]

private theorem back (t : A.cofShape → ℚ) (g i) :
    BC.row (read A i) ((L A).rhoC g⁻¹ (emb ℂ (seed A t))) =
      ∑ k, little.z (A.cof.act little.ℓ g k i) * (t k : ℂ) := by
  rw [← changeV_emb dy, rhoC_changeV, row_changeV, view]
  erw [A.qp.inflateN_realizeN_ρ r 1]
  change dy (A.skim _ _ (A.qp.gact _ _ _ _) _) = _
  rw [move, inv_inv]
  simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  erw [← view A k, row_emb, read_seed, map_ratCast]
  rfl

private theorem sunrise_raw (s : ℚ →+* ℂ) (m : Dual ℂ (A.LieOver ℂ)) :
    ∃ y : (Betti (A.pt s) ℂ).slice 1,
      y.val ∈ (A.qp.MH s).F 1 ∧
      ∀ i, A.skim s ℂ y.val i = m (A.perFrame i) := by
  obtain rfl := Subsingleton.elim s (algebraMap ℚ ℂ)
  let s := algebraMap ℚ ℂ
  let G := A.toGS.bc s
  refine ⟨⟨_, G.deg_period_ensign m⟩, ?_, fun i => ?_⟩
  · change (G.scene (.id ℂ)).period (G.ensign m) ∈ _
    rw [Stage.period_def, Stage.record_cl _ (G.holds_ensign m)]
    exact (A.qp.dRF_tracks_bc s (A.qp_proj.bc _) 1).cl_mem
      (G.high_ensign m) (G.holds_ensign m).cycle
  · have h : (Room (A.LieOver ℂ)).Smooth (G.scene (.id ℂ)).toStage (A.expB s) := by
      rw [GS.expB_algebraMap_hom]
      exact G.hol_exp.smooth
    have p : (Room (A.LieOver ℂ)).pull (G.scene (.id ℂ)).toStage
        (A.expB s) (G.ensign m) = (Room _).df m := by
      rw [GS.expB_algebraMap_hom]
      exact G.pull_exp_ensign m
    rw [GS.skim_apply]
    refine (evalLoop_period h (G.holds_ensign m)
      (Scene.hol_linear m).smooth p (map_zero _) (A.expB_perZ s (Pi.single i 1))
      (.mk (Path.segment _ _))).trans ?_
    rw [map_zero, sub_zero, GS.perFrame_apply, GS.perZ_single_one]

private theorem sunrise (m : Dual ℂ (A.LieOver ℂ)) :
    ∃ x ∈ (L A).F 1, ∀ i, BC.row (read A i) x = m (A.perFrame i) := by
  obtain ⟨y, hy, h⟩ := sunrise_raw A b m
  obtain ⟨x, rfl⟩ := (A.qp.inflateN_bijective ℂ b 1).surjective y
  exact ⟨x, (A.qp.mem_realizeN_F r 1 1 x).mpr hy,
    fun i => (view A i x).trans (h i)⟩

private theorem hol {x} (hx : x ∈ (L A).F 1) :
    ∃ f : Dual ℂ (A.LieOver ℂ), ∀ i, BC.row (read A i) x = f (A.perFrame i) := by
  obtain ⟨f, g, h⟩ := halves A.perFrame (fun i => BC.row (read A i) x)
  obtain ⟨y, hy, fy⟩ := sunrise A f
  obtain ⟨z, hz, gz⟩ := sunrise A g
  have eq : x - y = changeV conj z := by
    apply ext A
    intro i
    rw [map_sub, row_changeV, h i, fy, gz, add_sub_cancel_left]
  have mem : x - y ∈ (L A).F 1 ⊓ (L A).H.G 1 :=
    ⟨Submodule.sub_mem _ hx hy, eq.symm ▸ (A.qp.bar_realizeN r 1).f 1 hz⟩
  have w := QP.Estimates.pure A.qp r 1 A.qp_proj
  have sep : (L A).F 1 ⊓ (L A).H.G 1 = ⊥ := w.sep_iff.mp (L A).good.sep 1
  rw [sep, Submodule.mem_bot, sub_eq_zero] at mem
  exact ⟨f, mem.symm ▸ fy⟩

private theorem north {p} (high : 1 < p) : (L A).F p = ⊥ := QP.Estimates.f_bot _ _ high

end Night

open Night Abelian
namespace Mark.Cabin

variable {K : Type} [Field K] [NumberField K] [Places K] [Algebra K ℂ]
  {A : Points K} {η : AlgebraicClosure K →ₐ[K] ℂ} {M : Mark A η}
  (s : M.Cabin)

private def post (i : Fin M.n) : Y s.X :=
  seed s.X (s.R.castInt ℚ i)

private def get (i : Fin M.n) : Dual ℚ (Y s.X) :=
  ∑ k, s.I k i • read s.X k

private theorem split (i j) : get s i (post s j) = (if i = j then 1 else 0) := by
  have h := Matrix.ext_iff.mpr s.retract j i
  simpa [get, post, LinearMap.sum_apply, read_seed, mul_comm, one_apply,
    eq_comm, apply_ite (Int.cast (R := ℚ)), mul_apply] using
    congrArg (Int.cast (R := ℚ)) h

private theorem get_row (x : ℂ ⊗[ℚ] Y s.X) (i) :
    BC.row (get s i) x = ∑ k, (s.I k i : ℂ) * BC.row (read s.X k) x := by
  induction x using induction_emb with
  | emb => simp [row_emb, get, LinearMap.sum_apply]
  | add => simp [*, mul_add, Finset.sum_add_distrib]
  | smul a x ih =>
    simp only [map_smul, ih, smul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

private theorem fil (p : ℤ) (x) (hx : x ∈ (L s.X).F p) :
    Voiced M.periods.P p (fun i => BC.row (get s i) x) := by
  rcases le_or_gt p 0 with h|h
  · exact voiced_nonpos h
  rcases eq_or_lt_of_le (show 1 ≤ p by omega) with rfl|hp
  · obtain ⟨f, hf⟩ := hol s.X hx
    obtain ⟨m, hm⟩ := s.i_lie
    refine ⟨f.comp m, 0, by omega, fun _ => rfl, fun i => ?_⟩
    simp only [get_row, hf, GS.perFrame_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, map_zero, add_zero]
    have h := hm (Pi.single i 1)
    rw [mulVec_single_one, mulVec_single_one] at h
    rw [show m (M.periods.P i) = _ from h]
    rw [GS.per, OneMotive.per_apply, map_sum]
    simp only [map_smul]
    rfl
  · rw [north s.X hp, Submodule.mem_bot] at hx
    exact ⟨0, 0, fun _ => rfl, fun _ => rfl, fun _ => by simp [hx]⟩

private theorem gal (g i) :
    (L s.X).rhoC (s.j g)⁻¹ (emb ℂ (post s i)) =
      ∑ k, (M.rho little g) i k • emb ℂ (post s k) := by
  apply Night.ext
  intro a
  rw [map_sum]
  simp only [map_smul, row_emb, post, read_seed, back, smul_eq_mul]
  have e := Matrix.ext_iff.mpr (s.r_move little.ℓ g) i a
  have h := congrArg little.z e.symm
  simp only [mul_apply, map_sum, map_mul] at h
  convert h using 1
  · exact Finset.sum_congr rfl fun k _ => by
      rw [mul_comm]
      simp
  · exact Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (by simp)

public theorem cloak :
    Nonempty (Cloak s.j 1 (M.rho little) (wheel M.periods.P)) :=
  ⟨{ real := wheel_real _
     start := wheel_start _
     A := (L s.X).pack
     eligible := s.X.qp.realizeN_eligible _ _
     post := post s
     read := get s
     split := split s
     gal := Eventually.of_forall (gal s)
     fil := fun p x h => (fil s p x h).starts }⟩

end Mark.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
