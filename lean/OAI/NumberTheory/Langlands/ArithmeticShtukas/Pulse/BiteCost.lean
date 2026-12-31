module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.FoldAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.FoldRate
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
import OAI.NumberTheory.Langlands.Fr.Span
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Twist
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Separate
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap
import OAI.NumberTheory.Langlands.Digit.Geometry.Chase
import OAI.NumberTheory.Langlands.Digit.Geometry.Gap
import OAI.Analysis.Langlands.TurnsIntegral

/-!
# Cost of contact through bite depth
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Analysis.Langlands ArithmeticGeometry.Langlands

open LatticeModifications Period Digit Fr Sheet MeasureTheory Real Set Digit.Geometry.Chase

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {g b : GL ι ℚ_[p]} {t : ℝ}
  [Fr.API p] [ShellAPI] [PPower p (Rel g b)]

local notation "G" => physical p (Rel g b)
local notation "P" => logP p

private lemma raw_charge {X : DShell p (Rel g b)} {u : ℝ} (hu : u ∈ slit p)
    (hx : (G).valid X)
    {M : ℝ → Fr p ι} (hm : Bounds g b M t) (one : deg (M u) = deg (rat g) + 1)
    {d} (hd : 0 ≤ d) (le : d ≤ t * exp (-u))
    (sub : X u ≤ raw g b (M u) d) :
    d ≤ boxGap p (std p _) (X u) := by
  have up := (hm.upper u hu).mono le
  have low := (hm.lower u hu).mono le
  have inc : raw g b (rat g) d ≤ std p _ := by
    rintro _ ⟨a,_,rfl⟩
    exact ⟨present g b a, rfl⟩
  have h := boxOut_mono inc sub
  rw [raw, raw, boxOut_shape hm.le le_rfl low.span deep_le_span, boxOut_span hd up, one,
    Int.cast_add, Int.cast_one, add_sub_cancel_left, mul_one] at h
  change IsShellOn X _ _ at hx
  exact (ENNReal.ofReal_le_iff_le_toReal (FiberFacts.finite (isLat_std ..) (hx.isLat hu))).mp h

variable {U : Fr p ι} {θ : Equiv.Perm ι} {j : ι} {a z : ℝ}

local notation "M" => Sheet.path (single j a z) p θ U g

lemma contact_cost (ht : 0 ≤ t) (hm : Bounds g b M t) (width : z - a ≤ P)
    {Y : DShell p (Rel g b)} (hy : (G).Window 0 t Y)
    {B : ℝ → ℝ} (hi : IntegrableOn B (Ioc a z))
    (meet : ∀ u ∈ slit p, ∀ n ∈ turns P a z u, 0 < B (u+n*P) →
      B (u+n*P) ≤ t ∧ Y u ≤ raw g b (M u) (B (u+n*P) * exp (-u))) :
    (∫ r in Ioc a z, B r) ≤ (G).cost (Y ⊔ Fr.path g b M t) := by
  let X := Y ⊔ Fr.path g b M t
  have hx : (G).Window 0 t X := window_sup hy ((path_ray hm).window ⟨ht,le_rfl⟩)
  change _ ≤ (G).cost X
  rw [Geometry.cost, cold hx, sub_zero]
  obtain ⟨h1,h2⟩ := integral_sum_turns (logP_pos p) (-P) hi
  rw [neg_add_cancel] at h1 h2
  rw [← h2]
  have xvalid : IsShellOn X (-P) 0 := hx.valid
  apply setIntegral_mono_on h1 (ShellFacts.integrable_gap isShellOn_std xvalid) measurableSet_Ioc
  intro u hu
  have nn : 0 ≤ exp u * boxGap p (std p _) (X u) :=
    mul_nonneg (exp_pos _).le ENNReal.toReal_nonneg
  rcases (turns P a z u).eq_empty_or_nonempty with e|⟨n,hn⟩
  · rw [e, Finset.sum_empty]
    exact nn
  rw [turns_of_short width hn, Finset.sum_singleton]
  rcases le_or_gt (B (u+n*P)) 0 with nonpos|pos
  · exact nonpos.trans nn
  obtain ⟨le,h⟩ := meet u hu n hn pos
  rw [← div_le_iff₀' (exp_pos _), div_eq_mul_inv, ← exp_neg]
  have le' := mul_le_mul_of_nonneg_right le (exp_pos (-u)).le
  refine raw_charge hu hx.valid hm ?_ (by positivity) le' (sup_le h (raw_anti g b le'))
  rw [deg_path]
  simp [single, turns_of_short width hn]

variable {κ : Type} [Fintype κ]

lemma prev_cost (hm : Bounds g b M t) (width : z - a ≤ P)
    (high : P * exp (z - P) ≤ t) (split : FrSplit U g)
    {Y : DShell p (Rel g b)} (hy : (G).Window 0 t Y)
    {E : Set ℝ} (hE : MeasurableSet E)
    (cover : ∀ r ∈ Ioc a z, r ∈ E → ∃ S : Sheet ι κ,
      0 < S.count (r - P) (θ j) ∧ Y ≤ Fr.path g b (S.path p θ U g) t) :
    (∫ r in Ioc a z, E.indicator (fun x => P * exp (x-P)) r) ≤
      (G).cost (Y ⊔ Fr.path g b M t) := by
  have ht := (mul_pos (logP_pos p) (exp_pos _)).le.trans high
  refine contact_cost ht hm width hy (IntegrableOn.indicator
    (Continuous.integrableOn_Ioc (by fun_prop)) hE) ?_
  intro u _ n hn pos
  have mem : u+n*P ∈ E := by
    by_contra h
    rw [indicator_of_notMem h] at pos
    exact lt_irrefl _ pos
  have hu := (mem_turns (logP_pos p)).mp hn
  obtain ⟨S,hS,le⟩ := cover _ hu mem
  rw [indicator_of_mem mem]
  have ht' : P * exp (u+n*P-P) ≤ t :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub_right hu.2 P)) (logP_pos p).le).trans high
  refine ⟨ht', (le u).trans ?_⟩
  apply (raw_anti g b (mul_le_mul_of_nonneg_right ht' (exp_pos (-u)).le)).trans
  have e := contact_time p (n-1) u
  rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc] at e
  rw [e]
  exact (prev_bite S θ split j width hn hS).raw_le g b

lemma collision_bound (S : Sheet ι κ) (split : FrSplit U g)
    (width : z - a ≤ P) (high : P * exp (z - P) ≤ t)
    (hS : Bounds g b (S.path p θ U g) t) (hm : Bounds g b M t) :
    (∫ r in Ioc a z, if 0 < S.count (r-P) (θ j) then P * exp (r-P) else 0) ≤
      (G).cost (Fr.path g b (S.path p θ U g) t ⊔ Fr.path g b M t) := by
  let E := {r | 0 < S.count (r-P) (θ j)}
  have hE : MeasurableSet E := by
    simp only [E, Sheet.count_pos, ofPred_exists, ofPred_and]
    refine MeasurableSet.iUnion fun i => .inter (MeasurableSet.const _)
      (measurableSet_Ioc.preimage (by fun_prop))
  have ht := (mul_pos (logP_pos p) (exp_pos _)).le.trans high
  refine le_trans (le_of_eq ?_) (prev_cost (κ := κ) hm width high split
    ((path_ray hS).window ⟨ht,le_rfl⟩) hE (fun _ _ h => ⟨S,h,le_rfl⟩))
  simp [E, indicator]

lemma tag_bound (k : ℕ) (split : FrSplit U g)
    (width : z - a ≤ P) (high : k * P * exp z ≤ t)
    (h : Bounds g b (fun _ => rat (uniform p ι ^ k * g)) t) (hm : Bounds g b M t) :
    (∫ r in Ioc a z, k * P * exp r) ≤
      (G).cost (Fr.path g b (fun _ => rat (uniform p ι ^ k * g)) t ⊔ Fr.path g b M t) := by
  have hp := logP_pos p
  have ht : 0 ≤ t := le_trans (by positivity) high
  refine contact_cost ht hm width ((path_ray h).window ⟨ht,le_rfl⟩)
    (Continuous.integrableOn_Ioc (by fun_prop)) ?_
  intro u _ n hn pos
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at pos)
  have ht' : k * P * exp (u+n*P) ≤ t :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((mem_turns hp).mp hn).2) (by positivity)).trans high
  refine ⟨ht', (raw_anti g b (mul_le_mul_of_nonneg_right ht' (exp_pos (-u)).le)).trans ?_⟩
  rw [mul_assoc (k : ℝ), mul_assoc (k : ℝ), contact_time]
  exact (tag_bite θ split j width hn k hk).raw_le g b

omit [ShellAPI] in
private lemma clipped_price {X : Type} [Lattice X] {H : Geometry X} [H.Laws]
    {r C : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hc : 0 ≤ C)
    {x : ℝ → X} (hx : H.Ray t r x) {z} (hz : H.valid z)
    (sub : H.gap (x t) z = 0) (shift : H.gap (H.delta C H.std) z = 0) :
    H.cost z ≤ C*r := by
  have at_t := (hx.window ⟨ht,le_rfl⟩).valid
  rcases le_total t C with low|high
  · apply (H.cost_le at_t hz sub).trans
    rw [hx.cost ⟨ht,le_rfl⟩]
    exact mul_le_mul_of_nonneg_right low hr
  · rw [← hx.cost ⟨hc,high⟩]
    have at_c := (hx.window ⟨hc,high⟩).valid
    apply H.cost_le at_c hz
    have valid := H.valid_delta C H.valid_std
    rw [H.gap_congr_left at_c (H.valid_sup at_t valid) hz (hx.rank_clip hc high le_rfl)]
    exact via_sup H at_t valid hz sub shift

theorem foldAPI (power : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (g b : GL ι ℚ_[p]), PPower p (Rel g b)) : FoldAPI p where
  trivial _ := split_one
  laws {ι} _ _ θ {U g} split := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun S => S.step_path ..
    · exact fun S => S.rate ..
    · exact fun S _ u _ => S.upper θ split u
    · exact fun le _ u _ => Sheet.ordered _ θ split u le
    · exact fun i _ _ _ le => short_bounds θ split i le
    · exact fun i _ _ le u _ => last_turn θ split i le u
    · intro _ _ _ _ S Z disj
      obtain ⟨C,hc,h⟩ := separate θ S Z split disj
      refine ⟨C * Fr.rate g (S.path p θ U g), fun b t ht hs hz => ?_⟩
      have := power g b
      let H := physical p (Rel g b)
      have x := (path_ray hs).window ⟨ht,le_rfl⟩
      have y := (path_ray hz).window ⟨ht,le_rfl⟩
      have z := window_sup x y
      refine clipped_price ?_ ht hc (path_ray hs) z.valid (H.gap_of_le x.valid z.valid le_sup_left)
        (gapOn_of_le (H.valid_delta _ H.valid_std) z.valid (h b t))
      rw [S.rate]
      exact Finset.sum_nonneg fun _ _ => le_max_right _ _
    · intro _ _ S i a z t w high b
      have := power g b
      exact collision_bound S split w high
    · intro k i a z t w high b
      have := power g b
      exact tag_bound k split w high

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
