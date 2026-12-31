module

import OAI.NumberTheory.Langlands.LMSStable
import OAI.NumberTheory.Langlands.LMS.Centered

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Cap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sweep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.BuildAPI
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Deriving the Busemann budget

Use sweep comparison at a generic threshold. Collapse slots on either side,
then apply a two-block calculation. The cost charged at this threshold is
the low-mask projection cost.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Sweep
open Filter MeasureTheory
open scoped Ac
set_option autoImplicit false

variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {A D : Row C}

private theorem binary (S : LMS C) (h : A.Same D) {a : S A} {b : S D}
    {x : S A} {y : S D} {z : S h.sum} {r : ℝ}
    (bz : brackets z (S.sum h a b) r) (lx : x ≤ shift a (-r)) (hy : shift b r ≤ y)
    (lx' : x ≤ a) (hy' : b ≤ y) :
    gap z (S.sum h x y) - gap (S.sum h a b) (S.sum h x y) =
      (A.dim * rk (S.proj h z) - A.dim * rk a) / h.sum.dim := by
  obtain ⟨l,u⟩ := bz
  rw [← S.sum_shift] at l u
  rw [gap_eq,gap_eq,wide_fork S h ((S.sum_mono h lx le_rfl).trans l)
    (u.trans (S.sum_mono h le_rfl hy)), ← S.sum_sup,
    sup_of_le_left lx', sup_of_le_right hy',
    sub_sub_sub_cancel_right, eq_div_iff h.sum.dim_ne_zero,
    mul_comm _ h.sum.dim, mul_sub, S.rk_sum, S.rk_sum, add_sub_add_right_eq_sub]

variable {I : Type*} {T : I → LMS C}
variable {y : ∀ i, ℝ → T i A}

private theorem all_low {s : ℝ} (hy : Run T (· < s) y) (i : I) (x : T i A)
    (hx : IsScalarBound (y i 0) x) :
    ∀ᶠ t in atTop, call (y i 0) x (y i t) t s = rk x - rk (y i 0) := by
  obtain ⟨r,l,_⟩ := hx
  filter_upwards [hy.low s (fun _ => id) i (-r), hy.low s (fun _ => id) i 0] with t h k
  rw [shift_zero] at k
  rw [call, gap, gap, inf_of_le_right (h.trans l), inf_of_le_right k]
  ring

private theorem all_high {s : ℝ} (hy : Run T (s < ·) y) (i : I) (x : T i A)
    (hx : IsScalarBound (y i 0) x) :
    ∀ᶠ t in atTop, call (y i 0) x (y i t) t s = 0 := by
  obtain ⟨r,_,u⟩ := hx
  filter_upwards [hy.high s (fun _ => id) i r, hy.high s (fun _ => id) i 0] with t h k
  rw [shift_zero] at k
  rw [call, gap_eq_zero.mpr (u.trans h), gap_eq_zero.mpr k, sub_self]

private theorem mixed {s : ℝ} (p : A.Fork)
    {l : ∀ i, ℝ → T i p.L} {r : ∀ i, ℝ → T i p.R}
    (hl : Run T (· < s) l) (hr : Run T (s < ·) r)
    (e : ∀ i t, (T i).act p.iso (y i t) = (T i).sum p.same (l i t) (r i t))
    (i : I) (x : T i A) (hx : IsScalarBound (y i 0) x) :
    ∀ᶠ t in atTop, call (y i 0) x (y i t) t s =
      (toll (T i) x p - p.L.dim * rk (l i 0)) / A.dim := by
  obtain ⟨b,u,v⟩ := hx
  replace u := (T i).act_mono p.iso u
  replace v := (T i).act_mono p.iso v
  rw [LMS.act_shift, e] at u v
  filter_upwards [hl.low s (fun _ => id) i (-b), hl.low s (fun _ => id) i 0,
    hr.high s (fun _ => id) i b, hr.high s (fun _ => id) i 0] with t a a' c c'
  rw [shift_zero] at a' c'
  rw [call, ← (T i).gap_act p.iso x, ← (T i).gap_act p.iso (y i 0), LMS.act_shift,
    e, e, ← LMS.sum_shift, binary (T i) p.same ⟨u,v⟩ a c a' c', p.iso.dim_eq, toll]

open Finset

variable {ι : Type*} [Fintype ι] {F : Frame A ι} {v : ι → ℝ}
variable {w : ∀ {A D : Row C}, A.Proj D → ℝ}

/-- Sweeping comparison along an edge. The two systems are indexed i and j
(before and after the transition). -/
theorem compare_fits [DecorKit] (h : CostRules w)
    (fit : Fits T F v y) {i j} {x : T i A} {z : T j A} {c : ℝ}
    (hx : IsScalarBound (y i 0) x)
    (hz : IsScalarBound (y j 0) z)
    (eq : rk x - rk (y i 0) = rk z - rk (y j 0))
    (hc : 0 ≤ c)
    (price : ∀ p : A.Fork, toll (T j) z p ≤ toll (T i) x p + c * w p.proj) :
    B (y j 0) z (y j) ≤ B (y i 0) x (y i) + c * h.charge F v := by
  classical
  have grow (i) : ∃ H : ℝ, ∀ t : ℝ, 0 ≤ t → brackets (y i t) (y i 0) (t*H) := by
    obtain ⟨H,hH⟩ := (Set.finite_range (fun k => |v k|)).bddAbove
    exact ⟨H, fun t ht => (fit.run (fun r => |r| ≤ H) (fun k => hH ⟨k,rfl⟩)).range _ _ _ ht
      (fun _ => id)⟩
  have hn s : 0 ≤ c * h.rate F (low v s) :=
    mul_nonneg hc (div_nonneg (h.wt_nonneg _) A.dim_pos.le)
  rw [CostRules.charge, fee, ← integral_const_mul]
  refine compare (wide_of_growth hx (grow i)) (wide_of_growth hz (grow j)) eq
    (((h.rules F).integrable v).const_mul c) hn ?_
  have ha : ∀ᵐ s : ℝ, s ∉ Set.range v :=
    compl_mem_ae_iff.mpr ((Set.finite_range v).measure_zero _)
  filter_upwards [ha] with s hs
  let S := low v s
  have lo : ∀ k ∈ S, v k < s := fun _ => mem_low.mp
  have hi : ∀ k ∈ Sᶜ, s < v k := fun k hk =>
    lt_of_le_of_ne (le_of_not_gt (mt mem_low.mpr (mem_compl.mp hk)))
      (fun e => hs ⟨k,e.symm⟩)
  rcases S.eq_empty_or_nonempty with empty|n
  · rw [empty,compl_empty] at hi
    have r := fit.run (s < ·) (fun k => hi k (mem_univ _))
    exact ⟨_, _, le_add_of_nonneg_right (hn s), (all_high r i x hx).and (all_high r j z hz)⟩
  rcases (Sᶜ).eq_empty_or_nonempty with full|n'
  · have full' : S = univ := by simpa using congrArg (·ᶜ) full
    rw [full'] at lo
    have r := fit.run (· < s) (fun k => lo k (mem_univ _))
    exact ⟨_, _, eq.ge.trans (le_add_of_nonneg_right (hn s)),
      (all_low r i x hx).and (all_low r j z hz)⟩
  obtain ⟨p,pe,l,hl,ml⟩ := fit.collapse (· < s) n lo
  obtain ⟨q,qe,r,hr,mr⟩ := fit.collapse (s < ·) n' hi
  have apart := F.apart disjoint_compl_right pe qe
  have total : p.e + q.e = aid _ := by
    rw [pe,qe,Frame.mask,Frame.mask,sum_add_sum_compl,F.total]
  let π := apart.fork total
  have call_eq := mixed π hl hr (fun i t => (ml i t).fork (mr i t) apart total)
  refine ⟨_, _, ?_, (call_eq i x hx).and (call_eq j z hz)⟩
  have proj : π.proj = p.proj := by
    suffices ∀ {D : Row C} (u v : A.Proj D), u.hom = v.hom → u = v from
      this _ _ (bip.lift_fst p.out q.out)
    rintro _ ⟨_,_,_⟩ ⟨_,_,_⟩ e
    congr
  have rate : h.rate F (low v s) = w π.proj / A.dim := by
    rw [CostRules.rate, ← pe, CostRules.wt_e, proj]
    rfl
  erw [hl.rk_eq i j,rate,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ A.dim_pos.le
  rw [sub_add_eq_add_sub]
  exact sub_le_sub (price π) le_rfl

end Sweep

namespace Route

open LMS
set_option autoImplicit false
variable {F B : Type} [Field F] {s : Assay F B}
variable [DecorKit] {S : LMS s.fabric.C} {A : Row (decor S).C} {X : Floor s S}

private lemma test_common (X : Floor s S) (m : Test A) :
    ∃ z : S ((decor S).drop A), ∀ i,
      Rebase.view (X.emb i) (m.eval (X.system i)) = X.emb i z := by
  induction m with
  | zero A => exact ⟨Decor.mark A, fun _ => rfl⟩
  | shift _ r ih =>
    obtain ⟨x,h⟩ := ih
    refine ⟨shift x r, fun i => ?_⟩
    rw [Embedding.map_shift, ← h]
    rfl
  | sum e _ _ ih ih' =>
    obtain ⟨x,h⟩ := ih
    obtain ⟨y,k⟩ := ih'
    refine ⟨S.sum ((decor S).same e) x y, fun i => ?_⟩
    erw [Embedding.map_sum, ← h, ← k]
    rfl
  | act e _ ih =>
    obtain ⟨x,h⟩ := ih
    refine ⟨S.act ((decor S).dropIso e) x, fun i => ?_⟩
    erw [Embedding.map_act, ← h]
    rfl

variable [NumberField F] {U : Ultrafilter ℕ+} {v : FinPlace F} {c : s.CostLaw U}
variable {y : ∀ i, ℝ → X.system i A} {b : ℝ}

lemma budget (r : Route U v X) (h : X.Cap c y b) (m : Test A)
    {i j d} (e : Step.Edge v.toPlace.weight i j d) :
    buse (y j) (m.eval (X.system j)) ≤ buse (y i) (m.eval (X.system i)) + d * b := by
  obtain ⟨z,hz⟩ := test_common X m
  let q (k) := s.fabric.view (X.emb k z)
  have q_eq (k) : X.view k (m.eval (X.system k)) = q k := hz k
  have o_eq (k) : X.lift y k 0 = X.view k (0 : X.system k A) := by rw [Floor.lift, h.zero]
  have ev (k) :
      buse (y k) (m.eval (X.system k)) =
        Sweep.B (X.lift y k 0) (q k) (X.lift y k) := by rw [o_eq, ← q_eq]; rfl
  have bound (k) : IsScalarBound (X.lift y k 0) (q k) := by
    obtain ⟨H,hH⟩ := (X.cap_test c m).candidate.bounded
    specialize hH k 1 zero_le_one
    rw [m.path_one] at hH
    rw [o_eq, ← q_eq]
    exact ⟨_,hH⟩
  have rk_eq (k) :
      rk (q k) - rk (X.lift y k 0) = rk z - rk (Decor.mark A) := by
    rw [o_eq]
    change rk (X.emb k z) - rk (X.emb k (Decor.mark A)) = _
    rw [Embedding.rk_map, Embedding.rk_map]
  obtain ⟨_,_,_,_,fit,bill⟩ := h.bound
  have d0 := e.nonneg v.toPlace.weight_pos.le
  rw [ev,ev]
  exact (Sweep.compare_fits c.rules fit (bound i) (bound j) ((rk_eq i).trans (rk_eq j).symm)
    d0 (r.price e z)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left bill d0))

lemma factory (r : Route U v X) (c : s.CostLaw U)
    (pure : ∀ n, (X.system (.geo n)).Pure) : Nonempty (Factory U v X) := by
  let flow : Flow X.system v.toPlace.weight := {
    pos := v.toPlace.weight_pos
    pure := pure
    cap := X.Cap c
    candidate := Floor.Cap.candidate
    nonneg := Floor.Cap.nonneg
    cap_dilate := Floor.Cap.dilate
    mul := Floor.Cap.mul
    test := X.cap_test c
    budget := fun h m n => ⟨by simpa using r.budget h m (.down n),
      by simpa only [div_mul_eq_mul_div, mul_div_assoc] using r.budget h m (.up n)⟩
  }
  exact ⟨r.raw, flow, X.cap_graph c⟩

end Route
namespace Floor
variable {F B : Type} [Field F] {s : Assay F B}
variable [DecorKit] {S : LMS s.fabric.C}

theorem pure (X : Floor s S) (i) (h : (X.T i).Pure) : (X.system i).Pure where
  centered {A} x hx := by
    let raw := X.view i x
    let base := X.view i (0 : X.system i A)
    have e : rk raw - rk base = 0 := hx
    unfold LMS.Centered
    rw [← (X.system i).mul_zero_zero A A]
    change dist ((X.T i).mul raw raw) ((X.T i).mul base base) ^ 2 = 2 * dist raw base ^ 2
    rw [(X.T i).dist_mul_sq_of_pure,e]
    ring

end Floor

theorem flagAPI : FlagAPI where
  factory c _ _ r := r.factory c fun n => Floor.pure _ _ (r.pure n)

theorem decorKit : DecorKit where
  law S := {
    zero := S.stable_zero
    add a b := LMS.Stable.add a b
    neg := LMS.Stable.neg
    seq := LMS.Stable.seq
    tensor a b := LMS.Stable.tensor a b
    inl := S.stable_inl
    inr := S.stable_inr
    fst := S.stable_fst
    snd := S.stable_snd
    iso e x y := S.stable_iso x y e
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
