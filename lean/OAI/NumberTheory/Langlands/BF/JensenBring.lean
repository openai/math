module

public import OAI.NumberTheory.Langlands.Jensen.MarkOn
public import OAI.NumberTheory.Langlands.BF.RackBring
import OAI.NumberTheory.Langlands.BF.BringClosure
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-!
# Playing on a curve

If an arrow family is composed using marked graphs, it plays on each
test. Its floored images are continuous at classical points, first on
scalar-bounded inputs via reading against graphs, then by density and
the uniform Lipschitz estimate. This gives preservation of SignedOn.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BF

open CategoryTheory.Langlands

open Filter Topology Rack
open scoped Ac

universe u

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}]
  {A B : Row (FB C)}

private lemma plume_reading (f g : Wire A B)
    (x : FB.system C A) (y : FB.system C B)
    (n : ℝ) (hx : x ≤ shift 0 n) (hy : shift 0 (-n) ≤ y) :
    gap (bring f x y) (bring g x y) ≤
      ((fbSame A B).sum.dim / B.dim) * gap (plume g n) (plume f n) := by
  let z := bring g x y
  have sup : bring f x y ⊔ z = bring f x z := by
    rw [← bring_sup_right, sup_eq_right.mpr (le_bring g x y)]
  have err : plumeError n x z = 0 := by
    rw [plumeError, gap_eq_zero.mpr hx, gap_eq_zero.mpr (hy.trans (le_bring g x y))]
    ring
  have v := (read_plume g n x z).2
  have u := (read_plume f n x z).1
  rw [err, add_zero, show bring g x z = z from bring_self ..] at v
  change gap _ z ≤ _
  rw [gap_eq, sup]
  refine (sub_le_sub u v).trans ?_
  rw [viaPlume, viaPlume, sub_sub_sub_cancel_right, ← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mpr (gap_triangle ..))
    (div_nonneg (fbSame A B).sum.dim_pos.le B.dim_pos.le)

variable {Ω : Type*} [TopologicalSpace Ω] {f : Ω → Wire A B} {w : Ω}

/-- Joint continuity at w in the arrow parameter. -/
@[expose] def MovingAt (f : Ω → Wire A B) (w : Ω) : Prop :=
  ∀ (x : Ω → FB.system C A) (y : Ω → FB.system C B),
    ContinuousAt x w → ContinuousAt y w →
    ContinuousAt (fun z => bring (f z) (x z) (y z)) w

lemma movingAt_test
    (test : ∀ x y n, x ≤ shift 0 n → shift 0 (-n) ≤ y →
      ContinuousAt (fun z => bring (f z) x y) w) :
    MovingAt f w := by
  intro x y hx hy
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨a, b, ha, hb, h⟩ : ∃ a b, IsScalarBound 0 a ∧ IsScalarBound 0 b ∧
      A.dim / B.dim * dist (x w) a ^ 2 + dist (y w) b ^ 2 < (ε / 3)^2 := by
    let U := {p : FB.system C A × FB.system C B |
      A.dim / B.dim * dist (x w) p.1 ^ 2 + dist (y w) p.2 ^ 2 < (ε / 3)^2}
    have o : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have non : U.Nonempty := ⟨(x w, y w), by simp [U]; positivity⟩
    obtain ⟨⟨a, b⟩, h, ha, hb⟩ := ((dense_isScalarBound 0).prod (dense_isScalarBound 0))
      |>.inter_open_nonempty U o non
    exact ⟨a, b, ha, hb, h⟩
  obtain ⟨s, -, ha⟩ := ha
  obtain ⟨t, hb, -⟩ := hb
  have r : 0 < ε / 3 := by positivity
  have near : ∀ᶠ z in 𝓝 w, dist (bring (f z) (x z) (y z)) (bring (f z) a b) < ε / 3 := by
    have t : ContinuousAt
        (fun z => A.dim / B.dim * dist (x z) a ^ 2 + dist (y z) b ^ 2) w := by fun_prop
    filter_upwards [t.tendsto.eventually (gt_mem_nhds h)] with z hz
    exact lt_of_pow_lt_pow_left₀ 2 r.le ((dist_sq_bring ..).trans_lt hz)
  have k := test a b (max s t)
    (ha.trans (shift_mono le_rfl (le_max_left ..)))
    ((shift_mono le_rfl (neg_le_neg (le_max_right ..))).trans hb)
  filter_upwards [near, Metric.tendsto_nhds.mp k _ r] with z hz hz'
  exact (dist_triangle4 ..).trans_lt
    ((add_lt_add (add_lt_add hz hz')
      ((dist_comm ..).trans_lt near.self_of_nhds)).trans_eq (by ring))

lemma movingAt_plume {c} (bound : ∀ᶠ z in 𝓝 w, Bound (f z) c)
    (p : ∀ n, ContinuousAt (fun z => plume (f z) n) w) :
    MovingAt f w := by
  apply movingAt_test
  intro x y n hx hy
  have i : ∀ᶠ z in 𝓝 w, bring (f z) x y ∈ Set.Icc y (y ⊔ shift 0 (c+n)) :=
    bound.mono fun z hz => ⟨le_bring ..,
      (bring_mono _ hx le_rfl).trans (bring_floor_bound _ hz _ _)⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply (BTMetric.tendsto_dist_iff_of_mem_Icc i (.of_forall fun _ => i.self_of_nhds)).mpr
  have t : Tendsto (fun z => rdist (plume (f w) n) (plume (f z) n)) (𝓝 w) (𝓝 0) := by
    have k := BTMetric.continuous_rdist.continuousAt.tendsto.comp
      (tendsto_const_nhds (x := plume (f w) n) |>.prodMk_nhds (p n))
    simpa [Function.comp_def] using k
  have t' := t.const_mul ((fbSame A B).sum.dim / B.dim)
  rw [mul_zero] at t'
  refine squeeze_zero (fun _ => rdist_nonneg ..) (fun z => ?_) t'
  rw [rdist, rdist, mul_add]
  exact add_le_add (plume_reading _ _ x y n hx hy) (plume_reading _ _ x y n hx hy)

lemma MovingAt.seq {D : Row (FB C)} {g : Ω → Wire B D} {c}
    (mf : MovingAt f w) (mg : MovingAt g w) (bound : ∀ᶠ z in 𝓝 w, Bound (g z) c) :
    MovingAt (fun z => f z ≫ₐ g z) w := by
  apply movingAt_test
  intro x y n _ hy
  let u : FB.system C B := shift 0 (-n-c)
  apply (mg _ (fun _ => y)
    (mf (fun _ => x) (fun _ => u) continuousAt_const continuousAt_const)
    continuousAt_const).congr
  filter_upwards [bound] with z hz
  have e : bring (g z) u y = y := by
    refine le_antisymm ((bring_floor_bound _ hz _ _).trans (sup_le le_rfl ?_)) (le_bring ..)
    rwa [add_sub_cancel]
  rw [bring_seq, e]

lemma Player.movingAt {U} {m} (p : Player U m f)
    (cont : ∀ ⦃D x⦄, x ∈ m D → ContinuousAt x w) (o : U ∈ 𝓝 w) :
    MovingAt f w := by
  induction p with
  | fixed => exact movingAt_test fun _ _ _ _ _ => continuousAt_const
  | plume b p =>
    obtain ⟨_, b⟩ := b
    exact movingAt_plume (eventually_of_mem o b) (fun n => cont (p n))
  | seq _ h i j =>
    obtain ⟨_, b⟩ := h.bounded
    exact i.seq j (eventually_of_mem o b)

open BLine

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {V : Set (BLine K)}

variable {f : K → Wire A B} {x : K → FB.system C A} {y : K → FB.system C B}

lemma Player.regOn {m} (h : Player (pt ⁻¹' V) m f) (o : IsOpen V)
    (reg : ∀ ⦃D z⦄, z ∈ m D → Jensen.RegOn V z)
    (hx : Jensen.RegOn V x) (hy : Jensen.RegOn V y) :
    Jensen.RegOn V (fun z => bring (f z) (x z) (y z)) where
  cont z hz :=
    h.movingAt (fun _ _ k => (reg k).cont z hz)
      ((o.preimage continuous_pt).mem_nhds hz) _ _ (hx.cont z hz) (hy.cont z hz)
  bounded z hz := by
    obtain ⟨c, b⟩ := h.bounded
    let a : FB.system C B := shift 0 c
    obtain ⟨r, r'⟩ := hx.bounded z hz
    obtain ⟨s, s'⟩ := hy.bounded z hz
    refine ⟨√(A.dim / B.dim * r^2 + (s + dist 0 a)^2) + dist a 0, ?_⟩
    filter_upwards [r', s', (tendsto_pt_cn z).eventually (o.eventually_mem hz)] with u hr hs hu
    refine (dist_triangle _ a 0).trans (add_le_add_left (Real.le_sqrt_of_sq_le ?_) _)
    have h := dist_sq_bring (f u) (x u) 0 (y u) a
    rw [le_antisymm ((bound_iff_bring ..).mp (b u hu)) (le_bring ..)] at h
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hr _)
        (div_nonneg A.dim_pos.le B.dim_pos.le))
      (pow_le_pow_left₀ dist_nonneg ((dist_triangle _ 0 _).trans (add_le_add_left hs _)) _))

open Jensen

variable {g : Gens (FB.system C) K}
    (h : Player (pt ⁻¹' V) (fun _ => {z | MarkOn _ V g z}) f)
include h

lemma Player.castMember {b : Box K} (hb : b.set ⊆ V) (t : b.Test) :
    CastMember t.test (sample g b) (fun z => f z) :=
  h.pull _ (fun z _ => hb z.2) (fun _ _ k => MarkOn.mark k hb t)

lemma Player.signedOn (o : IsOpen V)
    (hx : SignedOn _ V g .pos x) (hy : SignedOn _ V g .pos y) :
    SignedOn _ V g .pos (fun z => bring (f z) (x z) (y z)) :=
  ⟨h.regOn o (fun _ _ k => MarkOn.reg k) hx.reg hy.reg,
    fun hb t => (h.castMember hb t).signed (hx.signed hb t) (hy.signed hb t)⟩

end OAI.NumberTheory.Langlands.BF
