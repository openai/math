module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Fleet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Ports
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ScalarAssembly.Scalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TrialProject
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Taper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape

/-!
# Packing the scalar master-ultrafilter grid using top-width trials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace ScalarAssembly

open Arith Filter

variable [LMS.RevalueAPI.{0}] {B : Base} {P : Pool B} {T : PlaceTower}

omit [LMS.RevalueAPI.{0}] in
private theorem covers (T : PlaceTower) (F : GField) :
    ∀ᶠ o in atTop, F ≤ T.K (o : O).2 := by
  obtain ⟨n,hn⟩ := T.cofinal F
  filter_upwards [cofinal.eventually (eventually_ge_atTop n)] with o ho
  exact hn.trans (T.mono ho)

private theorem outer_trial
    [B.Regular] [Full B.R] [TrialProject] [HighAPI]
    (o : O) {z : Ports B} (hz : z.Valid P T (T.K o.2))
    {m : ℕ → Marking B} (can : ∀ k, (m k).Canopy) (le : ∀ k, z.ink k ≤ m k)
    {p : Nat.Primes} {F : GField} {ι : F →+* Cp p}
    {r : Request F} {w} (fit : r.Fits p w) (loc : r.Local ι)
    (hp : p ≠ prime o) (hF : F ≤ T.K o.2) (a) {ε : ℝ} (he : 0 < ε)
    (j : (block o).Cell) :
    ∀ᶠ k : ℕ in atTop, Offers (m k) T ι r
      (((z.hub k).child (index w (o,k) j)).target p r) a ε := by
  obtain ⟨b,grow⟩ := exists_widen fit loc a
  let t := (block o).pos j p
  have ht : 0 ≤ t := Atlas.nonneg o j p
  obtain ⟨S, ⟨fit',fee⟩, trials⟩ :=
    ((Taper.eventually_stair r fit ht he).and (hz.trials hF fit loc b t ht)).exists
  filter_upwards [trials,raw_inner o fit.width_pos.le] with k htrial hlarge
  exact (TrialProject.project (can k) (hz.foundation k) (Large.index_hop hlarge j)
    hF loc fit' (index_apply hlarge hp j).symm grow
    (htrial.mono le_rfl le_rfl (le k))).mono le_rfl fee le_rfl

theorem rig [B.Regular] [Full B.R] [TrialProject] [HighAPI] (h : P.Inundated T) :
    ∃ f : Fleet B cell, f.Valid U P T := by
  choose z hz using h
  choose m le can using fun n k => ((hz n).joint k).exists_canopy
  let g : I → ℕ := fun i => i.1.2
  let x (i : I) := (z (g i)).hub i.2
  let f : Fleet B cell :=
    { splice := splice x
      ink := fun i => m (g i) i.2
      aux := fun i => (z (g i)).aux i.2
      fields := fun i => Set.Iic (T.K (g i))
      goal := g }
  have ok i : (x i).Rooted B.pal (f.fields i) 1 (width i) :=
    ((hz _).foundation _).toRooted
  refine ⟨f,{
    toValid := splice_valid zero_lt_one (.of_forall ok)
    live := ?_
    bot := fun i => (show ⊥ ≤ T.K (g i) from bot_le)
    cofinal := fun F => (Atlas.fst _).eventually (covers T F)
    canopy := fun _ => can _ _
    le := fun _ => ((hz _).le _).trans (le _ _)
    mem := fun _ => (hz _).mem _
    tends := cofinal'
    supply := ?_ }⟩
  · intro i w hw
    change ∃ v, 0 < v ∧ ∀ j, ((x i).child (index w i j)).Works _ _ _ v
    by_cases hi : Large w i
    · exact ⟨w,hw,fun j => (ok i).child (hi.index_hop j)⟩
    · refine ⟨_, width_pos i, fun j => ?_⟩
      rw [index, ite_eq_right hi]
      exact (ok i).child (.zero (width_pos i).le)
  · intro p F ι r w fit loc
    apply Atlas.eventually
    filter_upwards [fresh p,covers T F] with o hp hF
    change ∀ᶠ k in atTop, ∀ j : (block o).Cell, _
    rw [eventually_all]
    exact outer_trial o (hz _) (can _) (le _) fit loc hp hF (.horizon o.2) (goalFee_pos o.2)

end ScalarAssembly

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
