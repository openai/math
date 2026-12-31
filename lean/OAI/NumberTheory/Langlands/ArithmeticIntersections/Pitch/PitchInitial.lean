module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pitch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sections
import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryGeom
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.CAT0Line

/-! # Ordinary movements play one padded profile -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pitch

open Digit Arith ProbabilityTheory BLine
variable {o : OrdFrame} (p : Nat.Primes) (D : o.replica)

abbrev Slots : Type := OShell p (fun i => D.seq i)
local notation "g" => OrdFrame.digit o p D

open Classical in def trim (U : Slots p D) : Slots p D :=
  if (g).valid U then U else (g).std

def profile (t : PosReal) (U V : Slots p D) : ℝ :=
  t.val * (g).dSq (trim p D U) (trim p D V)

variable [∀ i, PPower p (D.seq i)]

section
open EN Meters Ordinary

lemma profile_dist [API] {G : Geo o.kit} {Y : Shots o.kit} {E : Extra o Y}
    {P : Acting (script o Y E) p (State G)}
    (h : P.GoodAt o.labScale.rate 1 .always) (v : (model P).Valid 1) (U V) :
    dist ((model P).read D U) ((model P).read D V) ^ 2 =
      (g).dSq (trim p D U) (trim p D V) := by
  classical
  let : o.digitScale.Rate (fun i => D.seq i) := ⟨o.finiteRate D⟩
  have hd (X) : (g).valid (trim p D X) ∧
      (model P).read D (trim p D X) = (model P).read D X := by
    unfold trim
    split_ifs with a
    · exact ⟨a,rfl⟩
    refine ⟨(g).valid_std, ?_⟩
    rw [(v.laws D).std]
    symm
    apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    let i : Name o p := ⟨D,X⟩
    have hi : ¬ i.ok := fun hi => a hi.2
    simpa only [script,samples,ite_eq_right hi,mul_zero] using! (h.sample i).1
  rw [← one_mul ((g).dSq ..), ← (v.laws D).dSq (hd U).1 (hd V).1,(hd U).2,(hd V).2]

end

variable [HaveSun] {B : Base} [Full B.R] {T : PlaceTower} {C : GField → ℝ}
  {X : BX.Ordinary B T C o} (t : PosReal)

theorem plays_ord [API] (h : X.Correct) :
    Plays (profile p D t) (g).std (X.printed t p D) := by
  have := h.lift
  have := X.lift.blue
  have hp := Set.mem_univ p
  have hv := Place.sector_self (B.prime p)
  have reg := h.screen.reg_ordModel hp hv D
  have v := h.screen.ordModel hp hv
  unfold BX.Ordinary.printed
  refine ⟨?_, fun i => (X.lift.sections_iff t).mpr (reg i), ?_, ?_⟩
  · rw [(v.laws D).std]
    exact (X.lift.loc t _).map_zero _
  · intro i j
    refine ((X.lift.loc t _).dist_sq _ _).trans ?_
    exact congrArg (t.val * ·) (profile_dist p D (h.screen.good_loc hp hv) v i j)
  · intro i j e
    rw [X.lift.rep_loc_law t e (reg i) (reg j)]
    exact congrArg (fun z => gaussianReal 0 (t.val*z).toNNReal)
      (profile_dist p D (h.screen.good_evalLoc hp hv e)
        (h.screen.ordModelAt hp hv e) i j)

theorem played_ord {m : Marking B} (h : X.PrintedMoves m)
    {S : Study (Tilt p (Cp p))} {V} (d : S.Domain V) {u : _ → Slots p D}
    (hu : BranchMovesOn o.digitScale S V u) :
    Played m (X.printed t p D) S V u :=
  ⟨(h t d (.inr hu)).1, (h t d (.inr hu)).2 hu⟩

open _root_.Filter
variable {Y : Type} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y]

omit [HaveSun]

private lemma glides {f k : ℝ → Y} (hf : IsGeoLine f) (hk : IsGeoLine k)
    (h : ∀ r, dist (f r) (k r) = dist (f 0) (k 0)) :
    GeoParallel f (k 0) ∧ ∀ r, k r = slide f (k 0) r := by
  have e : titsEnd f = titsEnd k := by
    apply Tits.unique_asymptotic (f 0) (k 0)
    exact (tendsto_const_nhds.div_atTop tendsto_id).congr' (by
      filter_upwards [eventually_ge_atTop 0] with r hr
      rw [hf.ray.titsEnd_ray hr,hk.ray.titsEnd_ray hr,h]; rfl)
  have b : titsBack f = titsBack k := by
    apply Tits.unique_asymptotic (f 0) (k 0)
    exact (tendsto_const_nhds.div_atTop tendsto_id).congr' (by
      filter_upwards [eventually_ge_atTop 0] with r hr
      rw [hf.back_ray _ hr,hk.back_ray _ hr,h]; rfl)
  have i : slide f = slide k := by unfold slide; rw [e,b]
  rw [hf.parallel_iff zero_lt_one,i, ← hk.parallel_iff zero_lt_one]
  exact ⟨hk.parallel _, fun r => by rw [hk.slide_line,zero_add]⟩

theorem thermal [API] (x : Slots p D → Y)
    (m : ∀ i j, dist (x i) (x j) ^ 2 = profile p D t i j) :
    let f := fun r => x ((g).delta r (g).std)
    IsGeoLine f ∧ ∀ i, (g).valid i →
      GeoParallel f (x i) ∧ ∀ r, x ((g).delta r i) = slide f (x i) r := by
  classical
  let : o.digitScale.Rate (fun i => D.seq i) := ⟨o.finiteRate D⟩
  let L i := fun r => x ((g).delta r i)
  have square i j (hi : (g).valid i) (hj : (g).valid j) r s :=
    (m ((g).delta r i) ((g).delta s j)).trans (by
      unfold profile trim
      rw [ite_eq_left ((g).valid_delta _ hi),ite_eq_left ((g).valid_delta _ hj),
        (g).dSq_delta_delta hi hj])
  have line i (hi : (g).valid i) : IsGeoLine (L i) := by
    intro r s
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    unfold L
    rw [square i i hi hi,mul_pow,square i i hi hi,sq_abs,(g).dSq_self hi]
    ring
  refine ⟨line _ (g).valid_std, fun i hi => ?_⟩
  have q := glides (line _ (g).valid_std) (line i hi) (by
    intro r
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    unfold L
    rw [square _ _ (g).valid_std hi,square _ _ (g).valid_std hi]
    ring)
  simpa only [L,(g).delta_zero] using q
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pitch
