module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Fleet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TrialTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TrialAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape

/-!
# Closing the assembly grid through averaging and trial passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter Cardinal
open scoped Topology

private theorem goalFee_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, goalFee n ≤ ε :=
  tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hε)

theorem Avg.exists_valid {R : Arith} {J : Type} [Finite J] [Nonempty J]
    (neutrals : ∀ r : ℝ, 0 < r → ∃ X : R.Bundle, X.Neutral ∧ X.rank = r) :
    ∃ d : Avg R J, d.Valid := by
  obtain ⟨t,ht⟩ := Fold.exists_bijective J
  obtain ⟨X,h1,h2⟩ := neutrals (1 / Nat.card J) (one_div_pos.mpr (Nat.cast_pos.mpr Nat.card_pos))
  exact ⟨⟨t,ht,X⟩,h1,h2⟩

namespace Fleet.Valid

variable [LMS.RevalueAPI.{0}] {I : Type} {U : UFrame I} {J : I → Type}
  {B : Base} [B.Regular] [Full B.R] {P : Pool B} {f : Fleet B J} {T : PlaceTower}
  (hf : f.Valid U P T)
  (s : B.Home U) (d : ∀ i, Avg B.R (J i))

section

variable (ha : (Agg.mk (R := fun _ => B.R) s.p d).CanAssemble (fun _ => B.pal) f.fields B.pal Set.univ)

include hf ha

theorem exact [TrialAverage] [TrialTransfer] [Avg.HubAPI] [Base.ConstPathsAPI] :
    ∃ y : Flow B ((Agg.mk (R := fun _ => B.R) s.p d).spindle f.splice), y.Exact (smoke s f.ink) T := by
  apply Flow.exact_exists
  intro p F ι r w fit loc
  let x i := (d i).hub (f.splice.grid w i)
  have hw := hf.works fit.width_pos.le
  have hw' : ∀ᶠ i in U.f, (x i).Works B.pal (f.fields i) 1 w := ha.hubs (x := f.splice.grid w) (r := 1) (w := w) hw
  have pos i : 0 < (x i).X.rank := by
    obtain ⟨v,hv,hi⟩ := hf.live i fit.width_pos
    have W : (x i).Works B.pal (f.fields i) 1 v :=
      Avg.HubAPI.avg (ha.reaches.src i) hi (ha.ready.valid i)
    rw [W.rank]
    exact mul_pos zero_lt_one hv
  have off : ∀ᶠ i in U.f, Offers (f.ink i) T ι r ((x i).target p r)
      (.horizon (f.goal i)) (goalFee (f.goal i)) := by
    filter_upwards [hf.supply fit loc] with i hi
    exact TrialAverage.avg (hf.canopy i) (ha.ready.valid i) hi
  let Y (i) := Classical.epsilon (fun y : Stream p (B.prime p) (x i).X =>
    y.Trial (f.ink i) T ι r ((x i).target p r) (.horizon (f.goal i)) (goalFee (f.goal i)))
  have good a ε (he : 0 < ε) :
      ∀ᶠ i in U.f, (Y i).Trial (f.ink i) T ι r ((x i).target p r) a ε := by
    filter_upwards [off,hf.tends.eventually (Scope.eventually_horizon a),
      hf.tends.eventually (goalFee_eventually ε he)] with i h h1 h2
    exact Stream.Trial.mono (Classical.epsilon_spec h) h1 h2 le_rfl
  have ui := (ha.transfer.controlled hw').1
  exact ⟨_,TrialTransfer.trial (Base.ConstPathsAPI.paths s T) ha.reaches pos hw'
      (ha.transfer.traced hw' ui) fit loc good⟩

end
include hf
theorem spools
    [HaveCanSpec] [Avg.HubAPI] [Agg.API] [HubTransferAPI]
    [TrialAverage] [TrialTransfer] [Marking.TransportAPI] [Base.ConstPathsAPI]
    [U.CI] [∀ i, Finite (J i)] [∀ i, Nonempty (J i)]
    (small : #I ≤ 𝔠)
    (neutrals : ∀ r : ℝ, 0 < r → ∃ X : B.R.Bundle, X.Neutral ∧ X.rank = r)
    (g : P.Gathers) : P.Spools T := by
  obtain ⟨home, -, carry⟩ := g U small
  choose d hd using fun i => Avg.exists_valid (J := J i) neutrals
  let a := Agg.mk (R := fun _ => B.R) home.p d
  have reaches := Palettes.reaches home
  have ha : a.CanAssemble (fun _ => B.pal) f.fields B.pal Set.univ := by
    apply Agg.canAssemble
    · exact ⟨hd,fun _ => inferInstance⟩
    exact {
      reaches with
      src i := ⟨hf.bot i, fun _ => (reaches.src i).spec trivial⟩
      fields := fun _ => hf.cofinal _
    }
  obtain ⟨m,hmem,hlift⟩ := carry f.aux hf.mem
  obtain ⟨flow,hflow⟩ := hf.exact home d ha
  refine ⟨m,hmem,_,flow,ha.spindle hf.toValid,hflow.good,?_⟩
  apply (smoke_joint home f.ink (.of_forall fun i => (hf.canopy i).joint)).mono
  exact sup_le hflow.marking_le ((smoke_iff ..).mp (hlift.mono (.of_forall hf.le) le_rfl))

end Fleet.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
