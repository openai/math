module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Survey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Basin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Lift.Run
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta.Cubic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.MakeRig

/-!
# Supplying the survey and log-lattice comparison

Including the normalization by the chart limit.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
open BSDSpec.Kato BSDSpec.Mazur
open Nat (Primes)
open Common Comparator.Kato
open Comparator.Kato.Compass (tide)
open scoped Classical LocalNorm

namespace Supply

open Lift Cubic Filter

variable (p : Primes) (V : WeierstrassCurve ℚ)

lemma chart_map {F L : Type} [Field F] [Field L] [CharZero F] [CharZero L]
    (i : F →+* L) (x : Points V F) (u v : F) (h : chart x = some (u,v)) :
    chart (mapPoint i x) = some (i u,i v) := by
  cases x with
  | zero =>
    cases h
    rw [map_zero]
    rfl
  | some a b _ =>
    rw [chart] at h
    split at h
    · cases h
    rename_i hb
    cases h
    rw [map_div₀,map_div₀,map_neg,map_one]
    exact _root_.ite_eq_right ((map_ne_zero i).mpr hb)

variable [V.IsElliptic]

lemma chart_smul {F L : Type} [Field F] [Field L] [CharZero F] [CharZero L]
    [DecidableEq F] [DecidableEq L]
    (i : F →ₐ[ℚ] L) (x : Points V F) (y : Points V L)
    (hy : (ec V).mapPts i (π V x) = π V y)
    (u v : F) (m n : ℕ) (h : chart (m • n • x) = some (u,v)) :
    chart (m • n • y) = some (i u,i v) := by
  have e : mapPoint i.toRingHom (m • n • x) = m • n • y := by
    apply (π V).injective
    rw [natural]
    change (ec V).mapPts i _ = _
    simp only [map_nsmul,hy]
  rw [← e]
  exact chart_map V _ _ _ _ h

lemma spec :
    IsLog ((skyLog p (ec V) (adjust V)).comp (π V).toAddMonoidHom) := by
  intro x
  obtain ⟨n,y,hy⟩ := (lifts p (ec V) (π V x)).exists
  let i := emb p n
  have hp : ‖(p.val : tide p n)‖ < 1 := by
    rw [← map_natCast (algebraMap (K p) (tide p n))]
    exact (norm_algebraMap' (tide p n) (p.val : K p)).trans_lt Padic.norm_p_lt_one
  obtain ⟨m,hm,u,v,hu,hv,h⟩ := log_spec V p hp ⟨y,allBounded _ _⟩
  rw [← stageLog_apply] at hu
  have e :
      ((skyLog p (ec V) (adjust V)).comp (π V).toAddMonoidHom) x = i (stageLog (ec V) (adjust V) y) := by
    change skyLog p (ec V) (adjust V) (π V x) = _
    rw [← hy,sky_incl]
    rfl
  have halg : Algebra.IsAlgebraic (K p) (Sky p) := inferInstance
  have hz z : spectralNorm (K p) _ (i z) = ‖z‖ := by
    exact (@NormedAlgebra.norm_eq_spectralNorm (K p) _ _ (Sky p) _ inferInstance halg _ (i z)).symm.trans (emb_norm _ z)
  refine ⟨m,hm,i ∘ u,i ∘ v,?_,?_,?_⟩
  · rw [e]
    convert (tendsto_iff_norm_sub_tendsto_zero.mp hu) using 1
    funext k
    rw [← hz]
    rw [map_sub, map_div₀, map_pow, map_natCast, map_mul,map_natCast]
    rfl
  · convert (tendsto_zero_iff_norm_tendsto_zero.mp hv) using 1
    funext k
    rw [← hz,map_div₀,map_pow,map_natCast]
    rfl
  · filter_upwards [h] with k hk
    refine chart_smul V (i.restrictScalars ℚ) _ x ?_ _ _ _ _ hk
    rw [AddEquiv.apply_symm_apply]
    exact hy

public theorem release (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    (m : IsMinimal W) (p : Primes) (good : (W.baseChange (ZMod p)).Δ ≠ 0) :
    ∃ (E : EC ℚ) (s : Survey E W p), IsLog s.logPoints ∧
      (∀ α : Z p, UnitRoot (ap W p) α → Earns (α : K p) 0 s.t) ∧
      ((p.val : ℤ) ∣ ap W p → pile (ap W p : K p) (-1) = s.t.floor) := by
  let E := ec (W.baseChange ℚ)
  let v := adjust (W.baseChange ℚ)
  obtain ⟨R,hR,_⟩ := many_rigs W m
  let r := R p
  have hr : r.F.speed = v := hR p
  obtain ⟨⟨M⟩,orbit⟩ := Delta.good_manifest p W good v (reading_neg_dg _)
  obtain ⟨t,ht⟩ := basin_exists _ (full p E v (adjust_ne _)) (stable p E v)
  let s : Survey E W p := {
    r
    π := fun _ => π _
    natural := fun i x => natural _ i.toRingHom x
    t
    log := skyLog p E v
    gal := sky_spin p E v
    floor := by rw [ht]; exact Lift.floor p E v
    orbit
    fin := fin M
    step := by rw [hr]; exact sky_incl p E v
  }
  exact ⟨E,s,spec p _,(launch M).learn t ht (a := ap W p) rfl⟩

end Supply
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
