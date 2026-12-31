module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalDebt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Density
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RankAnalytic

/-!
# Window bound

At fixed width and bounded window durations (on δ scale), we pay
for debt over lowered and fixed profiles, allowing a small common
tolerance per unit δ. This residual tolerance handles all compact
families via a finite cover by small balls.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Filter _root_.MeasureTheory Multiplicative TimeGroup
open scoped Topology
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : PrimeMotion P G}

public lemma PrePhase.validAt (h : l.PrePhase m) {p} (hp : p ∈ m.retained) :
    l.ValidAt p (m.h p) :=
  ⟨h.tape,h.label,h.subset hp,h.localAt hp⟩

variable {C D η w : ℝ}

structure Bill (P : PrimePlaces R) (C : ℝ) where
  E : ℝ → (p : Nat.Primes) → P.Eval p → ℝ
  cont : ∀ n p, Continuous (E n p)
  nn : ∀ n p e, 0 ≤ E n p e
  cheap : Tendsto (fun n =>
    ∑ p ∈ returnWindow n (Icc (-C) C), ∫ e, E n p e ∂P.law p) atTop (𝓝 0)

lemma Bill.int (B : Bill P C) (n p) : Integrable (B.E n p) (P.law p) :=
  (B.cont n p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def Bill.free : Bill P C where
  E _ _ _ := 0
  cont _ _ := continuous_const
  nn _ _ _ := le_rfl
  cheap := by simp

def Bill.add (A B : Bill P C) : Bill P C where
  E n p e := A.E n p e + B.E n p e
  cont _ _ := (A.cont ..).add (B.cont ..)
  nn _ _ _ := add_nonneg (A.nn ..) (B.nn ..)
  cheap := by
    simpa only [integral_add (A.int ..) (B.int ..), Finset.sum_add_distrib, add_zero]
      using A.cheap.add B.cheap

/-- Bills covering maximal-duration debts on moving sets. -/
def Covers (l : t.Label G) (m : PrimeMotion P G) (C D η w : ℝ) (U : ℝ → Set (Profile G)) :=
  ∃ B : Bill P C, ∀ n p, p ∈ m.retained → ∀ e f, f ∈ U n →
    l.evalDebt p w 0 (D * deltaPrime p) f e ≤ B.E n p e + deltaPrime p * (D * (t.mult * η))

variable {U V : ℝ → Set (Profile G)}

lemma Covers.union (hu : Covers l m C D η w U) (hv : Covers l m C D η w V) :
    Covers l m C D η w (fun n => U n ∪ V n) := by
  obtain ⟨A,a⟩ := hu
  obtain ⟨B,b⟩ := hv
  refine ⟨A.add B, fun n p hp e f hf => ?_⟩
  rcases hf with h|h
  · exact (a n p hp e f h).trans (add_le_add_left (le_add_of_nonneg_right (B.nn ..)) _)
  · exact (b n p hp e f h).trans (add_le_add_left (le_add_of_nonneg_left (A.nn ..)) _)

lemma Covers.compact (F : ℝ → Profile G → Profile G) {K : Set (Profile G)}
    (hk : IsCompact K) (pos : 0 < η)
    (local_ : ∀ f, Covers l m C D η w (fun n => F n '' Metric.ball f (η/2))) :
    Covers l m C D η w (fun n => F n '' K) := by
  refine hk.induction_on (p := fun K => Covers l m C D η w (fun n => F n '' K))
    ⟨Bill.free, by simp⟩ ?_ ?_ ?_
  · rintro S T sub ⟨A,a⟩
    exact ⟨A, fun n p hp e f hf => a n p hp e f (image_mono sub hf)⟩
  · intro S T u v
    simp only [image_union]
    exact Covers.union u v
  · exact fun f _ => ⟨_,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds f (half_pos pos)),
      local_ f⟩

open Classical in
def fee (l : t.Label G) (m : PrimeMotion P G) (D w : ℝ) (g : Profile G)
    (p) (e : P.Eval p) : ℝ :=
  if p ∈ m.retained then l.evalDebt p w 0 (D * deltaPrime p) g e else 0

lemma fee_nn (g p e) : 0 ≤ l.fee m D w g p e := by
  unfold fee
  split
  · exact evalDebt_nonneg ..
  · exact le_rfl

namespace Phase
variable [LengthComplete R.G] (h : l.Phase m)
include h

lemma make_cover [EvalRank] (hw : 0 ≤ w) (hd : 0 < D)
    (g : ℝ → Profile G) (close : ∀ n f, f ∈ U n → dist f (g n) ≤ η)
    (cheap : Tendsto (fun n =>
      ∑ p ∈ returnWindow n (Icc (-C) C), ∫ e, l.fee m D w (g n) p e ∂P.law p) atTop (𝓝 0)) :
    Covers l m C D η w U := by
  classical
  have cont : ∀ n p, Continuous (l.fee m D w (g n) p) := by
    intro n p
    by_cases hp : p ∈ m.retained
    · unfold fee
      simp only [ite_eq_left hp]
      exact l.evalDebt_continuous p w 0 (D * deltaPrime p) (g n)
    · unfold fee
      simp only [ite_eq_right hp]
      exact continuous_const
  refine ⟨⟨_,cont, fun _ => fee_nn _,cheap⟩, fun n p hp e f hf => ?_⟩
  refine ((h.validAt hp).evalDebt_lip hw _ _ _ (g n) _).trans (add_le_add ?_ ?_)
  · exact le_of_eq (ite_eq_left hp).symm
  · rw [width, sub_zero, max_eq_left (mul_nonneg hd.le (deltaPrime_positive _).le),
      mul_comm D (deltaPrime _), ← mul_assoc (deltaPrime _) D]
    gcongr
    · exact mul_nonneg (deltaPrime_positive _).le hd.le
    · exact h.tape.mult_pos.le
    · exact close n f hf

variable [T2Space G] [SecondCountableTopology G] [HaveTapeRank] [R.Excess]

lemma cheap_fee (hw : 0 ≤ w) {g c} (tarf : l.Tariff w g c) (S : Finset Nat.Primes) :
    ∑ p ∈ S, (∫ e, l.fee m D w g p e ∂P.law p) ≤ c * t.mult := by
  classical
  refine le_trans (le_of_eq ?_) (tarf.sum_debt_le h.label h.tape h.interpolates hw
    (S.filter (· ∈ m.retained)) (fun _ => 0) (fun p => D * deltaPrime p)
    (fun p hp => ⟨_,h.validAt (Finset.mem_filter.mp hp).2⟩))
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split
  · rename_i hp
    simpa [fee,hp] using (h.validAt hp).integral_evalDebt hw 0 (D * deltaPrime p) g
  · rename_i hp
    simp [fee,hp]

variable [EvalRank]

lemma both (hw : 0 < w) (hd : 0 < D) (pos : 0 < η) {K : Set (Profile G)}
    (hk : IsCompact K) :
    Covers l m C D η w (fun n => K ∪ (·.right (tauBack n)) '' K) := by
  apply Covers.union
  · suffices q : Covers l m C D η w (fun _ => id '' K) by simpa using q
    apply Covers.compact (fun _ => id) hk pos
    intro f
    obtain ⟨c,z⟩ := h.separation.approx_tariff h.label h.tape hw f (half_pos pos)
    obtain ⟨g,_,tarf,d⟩ := z 0
    change dist g (f.right 1) < _ at d
    rw [right_one] at d
    refine h.make_cover hw.le hd (fun _ => g) ?_
      (tendsto_sum_returnWindow bddBelow_Icc
        (fun _ => integral_nonneg (fun e => fee_nn ..)) (h.cheap_fee hw.le tarf))
    rintro n _ ⟨x,hx,rfl⟩
    rw [dist_comm] at d
    exact (dist_triangle x f g).trans (by linarith [Metric.mem_ball.mp hx])
  · apply Covers.compact (fun n f => f.right (tauBack n)) hk pos
    intro f
    obtain ⟨c,z⟩ := h.separation.approx_tariff h.label h.tape hw f (half_pos pos)
    choose g _ tarf d using z
    refine h.make_cover hw.le hd (fun n => g (-n)) ?_ ?_
    · rintro n _ ⟨x,hx,rfl⟩
      refine (dist_triangle _ (f.right (tauBack n)) _).trans ?_
      rw [dist_right]
      have : dist (f.right (tauBack n)) (g (-n)) < η / 2 := by
        rw [dist_comm]
        exact d _
      linarith [Metric.mem_ball.mp hx]
    · refine squeeze_zero (fun _ => Finset.sum_nonneg (fun _ _ =>
        integral_nonneg (fun _ => fee_nn ..))) (fun n => h.cheap_fee hw.le (tarf (-n)) _) ?_
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul c).mul_const t.mult

public theorem window_proof [WindowTranslation] : l.Window m := by
  intro w hw K hk C D _ hd ε hε
  rcases hw.eq_or_lt with rfl|hw
  · filter_upwards with n
    refine ⟨fun _ _ => 0,fun _ => continuous_const,fun _ _ => le_rfl,
      by simpa using hε.le, ?_⟩
    intro p _ hp e a b _ f _
    have z : rk (⊤ : (t.T 0).Cut) = 0 :=
      (Sb.rk_top _).trans ((h.tape.rank le_rfl).trans (mul_zero _))
    have k : l.kernel 0 f = ⊤ := eq_of_le_of_rk_ge le_top (z.trans_le (rk_nonneg _))
    rw [spKernel,k,h.tape.places.sp_top (h.subset hp),Place.Eval.gap,inf_top_eq,sub_self]
  obtain ⟨c,pos,bd⟩ := returnWindow_bound C
  have mp := h.tape.mult_pos
  let η := (ε / 2) / (c * (D * t.mult))
  have yp : 0 < η := by unfold η; positivity
  have yp' : 0 ≤ D * (t.mult * η) := by positivity
  obtain ⟨B,b⟩ := h.both (C := C) hw hd yp hk
  filter_upwards [bd,B.cheap.eventually (ge_mem_nhds (half_pos hε))] with n wn bn
  refine ⟨fun p e => B.E n p e + deltaPrime p * (D * (t.mult * η)),
    fun p => (B.cont ..).add continuous_const, fun p e =>
      add_nonneg (B.nn ..) (mul_nonneg (deltaPrime_positive _).le yp'), ?_, ?_⟩
  · simp only [integral_add (B.int ..) (integrable_const _), integral_const,
      probReal_univ,one_smul,Finset.sum_add_distrib,← Finset.sum_mul]
    have eq : ε / 2 + c * (D * (t.mult * η)) = ε := by
      unfold η
      field_simp
      ring
    exact (add_le_add bn (mul_le_mul_of_nonneg_right wn yp')).trans_eq eq
  · intro p _ hp e x y lt f hf
    have le : y-x ≤ D * deltaPrime p - 0 := by simpa using lt
    exact ((h.validAt hp).evalDebt_mono hw.le le _ _).trans (b _ _ hp _ _ hf)

end Phase
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
