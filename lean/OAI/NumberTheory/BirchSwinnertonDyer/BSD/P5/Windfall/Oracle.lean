module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DawnGlassDawn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Note
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Extend

/-!
# The large-prime horizon and its sensor

Send primes to infinity, take length-ultraproduct of the ordinary
prime sensors. Thus our eventual arrows are read without the need to
choose any single prime on which all seeds are placed. The resulting
evaluation preserves rank exactly. It extends to the rank-hull of
the rational coefficient ring by extending its action on the unit,
still reading matrix ranks exactly.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open scoped ENNReal

namespace BSD.P5.Windfall

open P2 P4 Log SharedCat

variable (R : Realization)

private abbrev IX := Nat.Primes × ℕ
private abbrev pp (p : Nat.Primes) : IX := (p,1)

private def testU : Ultra (fun _ : IX => R.sat.RAb) where
  u := (hyperfilter Nat.Primes).map pp
  L := R.eyes.len

private lemma ht : Tendsto (fun p : Nat.Primes => p.val) (hyperfilter Nat.Primes) atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Subtype.val_injective.tendsto_cofinite.mono_left hyperfilter_le_cofinite

private lemma hup : Tendsto (fun i : IX => i.1.val) (testU R).u atTop := by
  rw [show ((testU R).u : Filter IX) = Filter.map pp (hyperfilter Nat.Primes) from rfl]
  exact tendsto_map'_iff.mpr ht

private instance : CountablyIncomplete (testU R).u := ⟨_,hup R⟩

private abbrev integralEval :=
  Functor.pi' R.eyes.eval ⋙ (testU R).rawQ

private lemma eval_ok {X Y} (f : X ⟶ Y) :
    erk ((integralEval R).map f) = ENNReal.ofReal (R.rankA.raw f) := by
  refine tendsto_nhds_unique ((testU R).tendsto_erk ((integralEval R).obj X)
    ((integralEval R).obj Y) (fun i => (R.eyes.eval i).map f)) ?_
  change Tendsto _ (Filter.map pp (hyperfilter Nat.Primes)) _
  apply tendsto_map'_iff.mpr
  have tend : Tendsto (fun p : Nat.Primes => p.val ^ 1) (hyperfilter Nat.Primes) atTop := by
    simpa using ht
  exact (ENNReal.tendsto_ofReal (R.tendsto_rk_test f _ tend)).congr fun p =>
    (R.eyes_rk_test p 1 f one_ne_zero).symm

private def cone : Horizon.{1,1} R where
  D := Unit
  C _ := (testU R).Raw
  size := ⟨fun _ => LengthInf.std _⟩
  gate _ := (testU R).rawQ
  len_le _ X := le_of_tendsto ((testU R).tendsto_raw ((testU R).rawQ.obj X))
    (Eventually.of_forall fun i => le_iSup (fun p => R.eyes.len p (X p)) i)
  through := (testU R).u
  congr _ {_ _} _ _ h := (testU R).rawArrow_congr _ _ h

public section

/-- An extension test at a large-prime horizon. -/
structure Plumb {B : Type} [Ring B] (i : R.A →+* B) (r : Rank B)
    extends Horizon.{1,1} R where
  high (N : ℕ) : ∀ᶠ p in through, N ≤ p.1.val
  eval (d : D) : Raw B ⥤ C d
  [additive : ∀ d, (eval d).Additive]
  along (d : D) : Raw.baseChange i ⋙ eval d ≅ Functor.pi' R.eyes.eval ⋙ gate d
  faithful : size.Faithful
  measures : (SensorSystem.mk size eval).Measures r

attribute [instance] Plumb.additive

open scoped ERankMetric in
private lemma exists_plumb {B : Type} [Ring B] [Algebra ℚ B] {i : R.A →+* B}
    {r : Rank B} (melt : Melt i r)
    (mat : ∀ {s t : Type} [Fintype s] [Fintype t] (x : Matrix s t R.A),
      r.mat (x.map i) = R.rankA.mat x) :
    ∃ z : Plumb R i r, z.toHorizon = cone R := by
  obtain ⟨G,gadd,⟨η⟩,ok⟩ := melt.extend (integralEval R) (by
    intro X Y f
    rw [mat]
    exact eval_ok R f)
  exact ⟨{
    toHorizon := cone R
    high N := (hup R).eventually (eventually_ge_atTop N)
    eval := fun _ => G
    additive := fun _ => gadd
    along := fun _ => η
    faithful := fun _ => LengthInf.faithful (C:=(testU R).Raw)
    measures := by
      intro X Y f
      change (⨆ _ : Unit, erk (G.map f)) = _
      simp [ok]
  },rfl⟩


private lemma vein_melt : Melt (vein R) (tested R) := by
  refine ⟨vein_injective R, fun x => ?_⟩
  let := R.rankΛ.addNorm
  let S := RatSpan.span (vein R).range
  have sub : Algebra.adjoin ℚ (Set.range R.W.toΛ) ≤ S.map (oreAlg R) :=
    Algebra.adjoin_le (by
      rintro _ ⟨a,rfl⟩
      exact ⟨vein R a, RatSpan.cleared_of_mem ⟨a,rfl⟩, rfl⟩)
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (show ore R x ∈ closure
    (Algebra.adjoin ℚ (Set.range R.W.toΛ) : Set R.Λ) from ore_mem R x)
  choose v hv eq using fun j => sub (hu j)
  refine ⟨v,hv, ?_⟩
  simp_rw [tested_scalar,map_sub]
  refine (R.rankΛ.tendsto_addNorm.mp ht).congr fun j => ?_
  rw [← eq j]; rfl

private lemma exists_zenith :
    ∃ z : Plumb R (vein R) (tested R), z.toHorizon = cone R :=
  exists_plumb R (vein_melt R) (tested_mat_vein R)

/-- Prime limit and rational evaluation. -/
def zenith : Plumb R (vein R) (tested R) :=
  (exists_zenith R).choose

abbrev horizon := (zenith R).toHorizon

private lemma zenith_cone : horizon R = cone R :=
  (exists_zenith R).choose_spec

lemma horizon_through {N : ℕ} : ∀ᶠ p in (horizon R).through, N ≤ p.1.val :=
  (zenith R).high N

/-- The sharp-insertion setting. -/
@[expose, instance_reducible]
def dawn : Dawn (horizon R) where
  A := Metal R
  plot := fund R true
  base := patch R
  change := drain R true
  mem := vein_patch R
  eval := (zenith R).eval
  changeIso := (zenith R).along
  rank := tested R
  faithful := (zenith R).faithful
  measures := (zenith R).measures
  complete := fund_complete R
  closed := patch_closed R

end
end BSD.P5.Windfall

end OAI.NumberTheory.BirchSwinnertonDyer
