module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Support
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity

/-!
# The ideal of arrows admitting finite supports

Postcomposition via graphs with varying columns;
rapid approximation via amplification (geometrically coded sum).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open _root_.CategoryTheory CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

variable {J : Type*} {X Y Z : Fam J P} {f : Ar X Y}

/-! ## Taking supports increasing -/

open Finset Real

private theorem cumulative (p : Envelope) :
    BelowExp (fun n => ∑ k ∈ range (n+1), p k) := by
  intro ε he
  obtain ⟨m,h⟩ := eventually_atTop.mp (p.below _ (half_pos he))
  let c := ∑ k ∈ range m, p k
  have dyb (n : ℕ) : n + 1 ≤ dy n := by unfold dy; exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  have d : BelowExp dy := by
    have := (Envelope.poly Bound.Growth.id).below
    convert this
    funext n
    simp [Envelope.poly, dy]
  filter_upwards [BelowExp.const c _ (half_pos he), d _ (half_pos he)] with n hc hd
  have b k (hk : k ∈ range (n+1)) : p k ≤ exp (ε/2 * 2^n) := by
    have : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rcases lt_or_ge k m with l|l
    · exact le_trans (single_le_sum (fun i _ => p.nonneg i) (mem_range.mpr l)) hc
    · refine (h k l).trans ?_
      gcongr
      norm_num
  refine (sum_le_sum b).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  refine (mul_le_mul_of_nonneg_right ((dyb n).trans hd) (exp_pos _).le).trans ?_
  rw [← exp_add,← add_mul,add_halves]

def Rising (A : Foot Y) : Prop := ∀ j, Monotone (A.space j)

variable [P.Saturated]

private theorem larger (A : Foot Y) : ∃ B, A ≤ B ∧ Rising B := by
  let S j n := (range (n+1)).sup (A.space j)
  have bd : ∃ p : Envelope, ∀ j n, (S j n).rank ≤ ENNReal.ofReal (p n) := by
    obtain ⟨p,h⟩ := A.bound
    refine ⟨Envelope.of (cumulative p),fun j n =>
      le_trans ?_ (ENNReal.ofReal_le_ofReal (Envelope.le_of _ _))⟩
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => p.nonneg i)]
    exact (Ban.Space.rank_finset_sup_le ..).trans (sum_le_sum fun _ _ => h ..)
  exact ⟨⟨S,bd⟩,
    fun _ n => le_sup (mem_range.mpr (Nat.lt_succ_self n)),
    fun _ _ _ h => sup_mono (range_mono (Nat.succ_le_succ h))⟩

private def shove (A : Foot Y) (g : Ar Y Z) : Foot Z where
  space j n := (A.space j n).push (g j)
  bound := A.bound.imp fun _ h _ _ => (Ban.Space.rank_push_le ..).trans (h _ _)

private theorem Rising.shove {A : Foot Y} (ha : Rising A) (g : Ar Y Z) :
    Rising (shove A g) :=
  fun j => (Ban.Space.push_mono (g j)).comp (ha j)

/-! ## Postcomposition by a tight family -/

omit [P.Saturated] in
private theorem overlap {U V W : Obj G P} {p : Raw U V} {q : Raw V W}
    {a b} (hp : Graph p a) (hq : Direct q b) (h : (p.comp q).Tight) :
    Graph (p.comp q) (a ≫ b) := by
  have : (p.comp q).germ = a ≫ b := by
    ext ξ
    obtain ⟨x,r,t⟩ := hp.lift ξ
    have w := hq t
    rw [← Raw.comp_run] at w
    exact (h.graph.rep r w.bdd).unique w
  rw [← this]
  exact h.graph

namespace Test

variable (s : Test J)

private abbrev proj (A : Foot Y) :=
  Raw.proj (Y := s.obj Y) (fun i => A.space (s.row i.row) i.n)

private theorem tight_proj (hf : Tight f) {B : Foot Y} (hb : Rising B) :
    ((s.raw f).comp (s.proj B)).Tight := by
  let v (j n) := ocost (f j ≫ (B.space j n).π)
  have e (i : s.grid.I) :
      ((s.obj X).std i).gap
        ((Raw.quotient _).std.pull ((s.raw f).comp (s.proj B)) i) = v (s.row i.row) i.n := by
    funext t
    rw [Profile.gap,Obj.std_apply,Profile.ball_apply,exp_zero]
    unfold v
    rw [Ban.ocost_preimage]
    rfl
  constructor
  · intro ε he
    obtain ⟨t,h⟩ := hf.exists he
    refine ⟨t,fun i => ?_⟩
    rw [e]
    specialize h (s.row i.row)
    exact le_trans (by simpa using ocost_comp (f _) (B.space (s.row i.row) i.n).π t 0) h
  · simp only [e]
    exact fun r _ _ h t => cost_proj_mono _ (hb _ h) t

private theorem seq (A : Foot Y) : SeqOK (s.inc A.fence 0) (s.proj A).germ :=
  Raw.seqOK (s.isometric A.isometric 0).strict (Raw.projects_proj _) (fun _ =>
    (Ban.Space.ker_π _).trans (Ban.Space.range_ι _).symm)

private theorem push (hf : Tight f) {A : Foot X} (ha : Rising A) {ξ}
    (hξ : ξ ∈ Set.range (s.inc A.fence 0)) :
    s.germ f ξ ∈ Set.range (s.inc (shove A f).fence 0) := by
  let B := shove A f
  have hp : Graph _ (s.germ f ≫ (s.proj B).germ) :=
    overlap (s.graph hf) (Raw.projects_proj _).direct (s.tight_proj hf (ha.shove f))
  have e : s.inc A.fence 0 ≫ s.germ f ≫ (s.proj B).germ = 0 := by
    apply (s.isometric A.isometric 0).strict.direct.graph.comp_zero hp
    refine Raw.ext fun i => ?_
    exact show (A.space _ _).ι ≫ f (s.row i.row) ≫ (B.space _ _).π = 0 from by
      rw [← Category.assoc, ← Ban.range_le_ker_iff, Ban.Space.ker_π, Ban.Space.range_ι_comp]
      exact le_rfl
  obtain ⟨_,rfl⟩ := hξ
  exact (s.seq B).range (app_congr e _)

end Test

theorem tamed_comp_right {g : Ar Y Z} (hf : Tamed f) (hg : Tight g) :
    Tamed (fun j => f j ≫ g j) := by
  obtain ⟨A,h⟩ := eventually_atTop.mp hf.eventually
  obtain ⟨B,l,r⟩ := larger A
  have t := hf.tight.comp hg
  refine ⟨t,_,Test.holds t (shove B g).isometric fun s ξ => ?_⟩
  rw [s.comp hf.tight hg]
  exact s.push hg r (s.captures hf.tight B.isometric (h B l) 0 ξ)

/-! ## Amplification via iterated lower bound -/

section
variable {M N : Ban ℝ P}

omit [P.Saturated] in
/-- `S 0` inside `B 0`. Use k independent sections in `S 0`,
coding a sum in the same ball by the recursion
`code = exp(-1) × head + exp(t-2) × code(tail)`.
Impose `B (k*(t-2))` on the total; head must be in `B t`, and on
the slice head=0 we're imposing `B ((k-1)*(t-2))` on the tail. -/
theorem Profile.amplify (S B : Profile M) (h : ∀ a, S a ≤ B a)
    {t : ℝ} (ht : t ≤ 0) (k : ℕ) :
    k * S.gap B t ≤ S.gap B (k*(t-2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, add_comm]
    refine le_trans (add_le_add le_rfl ih) ?_
    have w : S (-1) + S (t-2) ≤ S 0 := by
      refine (add_le_add le_rfl (S.mono (show t-2 ≤ -1 by linarith))).trans ?_
      simpa using S.plus_self (-1)
    have v : B ((k+1:ℝ)*(t-2)) - S (t-2) ≤ B (t-1) := by
      have l : (k+1:ℝ)*(t-2) ≤ t-2 := by nlinarith [(show (0:ℝ) ≤ k by positivity)]
      rw [sub_eq_add_neg, S.symm]
      refine (add_le_add (B.mono l) (h _)).trans ((B.plus_self _).trans (B.mono ?_))
      linarith
    refine le_trans ?_ ((h_shear ..).trans (h_mono_left w _))
    refine le_trans ?_ (add_le_add (h_anti_right _ v) le_rfl)
    rw [S.h_eq_gap, S.h_eq_gap, sub_neg_eq_add, sub_add_cancel, add_mul, one_mul, add_sub_cancel_right]

open RAb.Part

/-- Cost of quotient outputs from unit graph ball. -/
def unit (p : M ⟶ N) (A : N.Space) (t : ℝ) : ℝ≥0∞ :=
  h ((Fence.output p).image A.π.hom) (A.quot.ball (exp t))

theorem unit_le (p : M ⟶ N) (A : N.Space) (t) :
    unit p A t ≤ ocost (p ≫ A.π) t := by
  unfold unit
  rw [Ban.ocost_preimage, ← h_image, Ban.comp_hom, image_comp]
  exact h_mono_left (image_mono _ inf_le_left) _

theorem unit_amp (p : M ⟶ N) (A : N.Space) {t b : ℝ} (ht : t ≤ 0)
    (k : ℕ) (hl : b ≤ k*(t-2)) :
    k * unit p A t ≤ unit p A b := by
  let S := (((Profile.ball M).push p) ⊓ Profile.ball N).push A.π
  let B := Profile.ball A.quot
  have h (a) : S a ≤ B a :=
    le_trans (image_mono _ inf_le_right) (A.image_le_quot _)
  have e : unit p A = S.gap B := by
    funext a; simp [Profile.gap, S, B, unit, Fence.output]
  rw [e]
  exact (S.amplify B h ht k).trans (S.gap_anti B hl)

private theorem combined (A : N.Space) (r) :
    A.part + N.ball r = ((N.ball r).image A.π.hom).preimage A.π.hom := by
  rw [preimage_image, add_comm]
  congr 1
  exact (congrArg Ban.Space.part A.ker_π.symm).trans (Ban.part_ker _)

end

open RAb.Part

theorem holds_iff (A : Foot Y) :
    A.fence.Holds f ↔
    ∀ a < (0:ℝ), Faint (fun j n => unit (f j) (A.space j n) (a*2^n)) := by
  constructor
  · refine fun h a _ => (h a).mono fun j n => ?_
    rw [unit, h_image, A.shadow, combined]
    exact h_anti_right _ (preimage_mono _ (Ban.Space.image_le_quot ..))
  · intro h a
    obtain ⟨b,hb⟩ := exists_lt (min a 0)
    rw [lt_min_iff] at hb
    refine (h b hb.2).mono fun j n => ?_
    rw [unit, h_image, A.shadow, combined]
    exact h_anti_right _ (preimage_mono _ (Ban.Space.quot_le_image _
      (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hb.1 (by positivity)))))

private abbrev gain (n : ℕ) : ℝ := n * (n+1:ℝ)

private theorem small_amp {u d : ℝ} (hu : 0 < u) (hd : 0 ≤ d) :
    Grid.Small (fun i : G.I => ENNReal.ofReal (d / (gain i.n / u))) := by
  refine Grid.small_drop (fun n => ENNReal.ofReal (d / (gain n / u))) (fun n => ENNReal.ofReal (d*u/n)) ?_ ?_
  · have t := (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x := d*u)).div_atTop tendsto_natCast_atTop_atTop)
    simpa using! t
  · filter_upwards [eventually_gt_atTop 0] with i hi
    simp only [gain, Nat.cast_add, Nat.cast_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by field_simp; ring))

private theorem room {a : ℝ} (ha : a < 0) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ n in atTop,
      -overshoot n ≤ ⌈gain n / u⌉₊*(a*2^n-2) := by
  let u := 4*(2-a)
  have hu : 0 < u := by unfold u; linarith
  refine ⟨u,hu,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u)]
    with n hn
  change _ ≤ (n:ℝ) at hn
  rw [neg_le, ← mul_neg, neg_sub, overshoot, log_pow]
  calc
    _ ≤ ⌈gain n / u⌉₊*((u/4)*2^n) := by
      gcongr
      unfold u
      have := dy_one n
      unfold dy at this
      linarith
    _ = 2^n * ((⌈gain n / u⌉₊*u)/4) := by ring
    _ ≤ 2^n * ((gain n+u)/4) := by
      gcongr
      have := Nat.ceil_lt_add_one (show 0 ≤ gain n / u by unfold gain; positivity)
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ hu] at this
      linarith
    _ ≤ 2^n * (((n+1:ℝ)/2)^2) := by
      gcongr
      unfold gain
      linarith
    _ ≤ _ := by
      have h : 1/2 ≤ log 2 :=
        le_trans (by norm_num) (one_sub_inv_le_log_of_pos (by norm_num))
      gcongr
      linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ) by positivity)]

theorem holds_of_approximating {A : Foot Y} {d : ℝ≥0∞} (hd : d ≠ ⊤)
    (h : ∀ᶠ n in atTop, ∀ j, unit (f j) (A.space j n) (-overshoot n) ≤ d) :
    A.fence.Holds f := by
  refine (holds_iff A).mpr fun a ha => faint_of_test fun s => ?_
  obtain ⟨u,hu,w⟩ := room ha
  refine (small_amp hu (ENNReal.toReal_nonneg (a := d))).mono ?_
  filter_upwards [s.grid.tendsto_n.eventually (w.and (h.and (eventually_gt_atTop 0)))]
    with i ⟨wi,hi,hn⟩
  have hpos : 0 < gain i.n / u := by unfold gain; positivity
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_toReal hd,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hpos).ne') (.inl ENNReal.ofReal_ne_top),
    mul_comm]
  refine le_trans ?_ (hi (s.row i.row))
  refine le_trans ?_ (unit_amp _ _ (mul_nonpos_of_nonpos_of_nonneg ha.le (by positivity)) _ wi)
  gcongr
  simpa using ENNReal.ofReal_le_ofReal (Nat.le_ceil (gain i.n / u))

theorem tamed_of_approx (hf : WideApprox f) (ht : Tight f) : Tamed f := by
  obtain ⟨p,d,hd,h⟩ := wideApprox_iff.mp hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have w j n : ∃ S : (Y j).Space,
      S.rank ≤ ENNReal.ofReal (p n) ∧ (N ≤ n → unit (f j) S (-overshoot n) ≤ d) := by
    by_cases hn : N ≤ n
    · obtain ⟨S,k,u⟩ := hN n hn j
      exact ⟨S,k,fun _ => (unit_le ..).trans u⟩
    · exact ⟨⊥,by simp [hn]⟩
  choose S k u using w
  let A : Foot Y := ⟨S,p,k⟩
  exact ⟨ht,A.fence,holds_of_approximating hd
    ((eventually_ge_atTop N).mono fun n hn j => u j n hn)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
