module

public import OAI.NumberTheory.BSD.C09.Derivative.Spec
import OAI.NumberTheory.BSD.C09.Derivative.Sweep
import OAI.NumberTheory.BSD.C09.Center.Properties
import OAI.NumberTheory.BSD.C09.Wave.Trim
import OAI.NumberTheory.BSD.C09.Quaternion.Sums
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section

open Filter Topology
open scoped Quaternion

namespace OAI.NumberTheory.BSD.C09.Derivative

open QHerm (rankOne)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {N : Numerics} {ord : ι → ℕ} {B : WGraph ι}
variable {G : PhaseGroup} {C : Cost G}

/-! ### Identifying the price on rank-one matrices -/

section
variable {W d : ℕ → ℝ} {x : QCol ι} {p : ℕ → ι → WaveSum}

private lemma Plan.budget (hp : Plan ord W d x p)
    (hG : G.Standard) (hE : C.WaveBound N.a N.C) (i) :
    Tendsto (fun s => budget (mark C (W s) (p s)) i) atTop
      (𝓝 (N.width (rankOne x) i)) := by
  simp only [Numerics.width, QHerm.diag_rankOne, budget_mark hG (hp.ready _) i]
  have h (s) := hE (p s i) (W s - (p s i).mass) (sub_pos.mpr ((hp.ready s).gt_mass i))
  simp only [hp.mixed, norm_star] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun s => (h s).1)
    (fun s => (h s).2)
  simpa using (((hp.err i).pow 2).const_mul N.C).const_add (N.a * ‖x i ()‖^2)

open scoped Matrix.Norms.Frobenius in
private lemma Plan.rank (hp : Plan ord W d x p)
    (hG : G.Standard) (hE : C.WaveBound N.a N.C) :
    Tendsto (fun s => matrix N (mark C (W s) (p s))) atTop (𝓝 (rankOne x)) := by
  apply QHerm.isometry_m.isEmbedding.isInducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  refine tendsto_pi_nhds.mpr fun j => ?_
  simp only [Function.comp_def]
  rcases eq_or_ne i j with rfl|hne
  · simp only [diagonal_matrix, ← QHerm.coe_diag (rankOne x)]
    apply (Quaternion.continuous_coe.tendsto _).comp
    simpa only [Numerics.width, mul_div_cancel_left₀ _ N.a_pos.ne'] using
      (hp.budget hG hE i).div_const (N.a : ℝ)
  simp [off_mark hne, hp.mixed, QHerm.rankOne_apply]

end

private lemma center_of_key {D : QHerm ι} {α : Type} {l : Filter α} {u : α → State ι}
    (h : Tendsto (fun n => ((u n).key N, (u n).err ord)) l (𝓝 (D,0))) :
    N.Centering l ord (fun n => (u n).A) (fun n => (u n).k) D where
  width i := (tendsto_pi_nhds.mp ((N.continuous_width.tendsto _).comp h.fst_nhds) i).congr
    fun n => by
      simp only [Function.comp_apply, Numerics.width, QHerm.diag, State.key_diag, Quaternion.re_coe,
        mul_div_cancel₀ _ N.a_pos.ne']
  q {i j} hij := (((QHerm.continuous_m.matrix_elem j i).tendsto _).comp h.fst_nhds).congr
    fun n => (u n).key_off N hij
  err i j := squeeze_zero (fun _ => WaveSum.err_nonneg _) (fun n => (u n).err_le ord i j) h.snd_nhds
  forward hij := squeeze_zero (fun _ => WaveSum.comass_nonneg _) (fun n => (u n).comass_le ord hij)
    h.snd_nhds

private lemma cv (N : Numerics) [N.Centered] (B : WGraph ι) (ho : Function.Injective ord) :
    Centering (State.key N) (State.err ord) (State.value N B) (N.V B) where
  nonneg s := s.err_nonneg ord
  dense D := by
    let A := Numerics.canon ord D
    let s (n) : State ι := ⟨A n, N.width D + (A n).mass⟩
    have h := N.canon_spec D ho
    refine ⟨s, tendsto_const_nhds.congr fun n => ?_, ?_⟩
    · symm; change (s n).key N = D
      ext i j : 2
      rcases eq_or_ne i j with rfl|hne
      · have e : (s n).k = N.width D := add_sub_cancel_right ..
        rw [State.key_diag, e, Numerics.width]
        rw [mul_div_cancel_left₀ _ N.a_pos.ne', QHerm.coe_diag]
      rw [State.key_off N _ hne.symm]
      exact Numerics.q_canon D n ho hne.symm
    · exact fault_zero ord (F := fun n => (s n).pack) h.err (fun _ _ => h.forward)
  center D := N.V_tendsto B (center_of_key (u := id) (ord := ord) tendsto_comap)

private lemma inner_lim {X : Type} {m : Filter X} {α : Type} {l : Filter α}
    {f : α × ℕ × ℕ → X} (h : ∀ a s, Tendsto (fun n => f (a,s,n)) atTop m) :
    Tendsto f (l.curry (atTop.curry atTop)) m :=
  fun _ hu => eventually_curry_iff.mpr (.of_forall fun a =>
    eventually_curry_iff.mpr (.of_forall fun s => h a s hu))

section
variable (N ord B) (D : QHerm ι)

private abbrev near : Filter (Trial N ord B) :=
  comap Contact.point (𝓝 (D,0))
/-- Triple filter: trials near D, plan step s, state step n. -/
private abbrev triple : Filter (Trial N ord B × ℕ × ℕ) :=
  (near N ord B D).curry (atTop.curry atTop)

private lemma triple_base :
    N.Centering (triple N ord B D) ord
      (fun t => (t.1.x t.2.2).A) (fun t => (t.1.x t.2.2).k) D := by
  apply center_of_key (l := triple N ord B D) (u := fun t => t.1.x t.2.2)
  apply tendsto_iff_forall_eventually_mem.mpr
  intro U hU
  apply eventually_curry_iff.mpr
  have h : Tendsto Contact.point (near N ord B D) (𝓝 (D,0)) := tendsto_comap
  filter_upwards [h (eventually_eventually_nhds.mpr hU)] with T hT
  exact eventually_curry_iff.mpr (.of_forall fun _ => T.tends hT)

private lemma triple_s :
    Tendsto (fun t => t.2.1) (triple N ord B D) atTop := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro U hu
  exact eventually_curry_iff.mpr (.of_forall fun _ =>
    eventually_curry_iff.mpr (Eventually.mono hu fun _ hs => .of_forall fun _ => hs))

variable {ord}
variable {W d : ℕ → ℝ} {x : QCol ι} {p : ℕ → ι → WaveSum}

private lemma triple_probe (hp : Plan ord W d x p) :
    ∃ o, N.Centering (triple N ord B D) o
      (fun t => (t.1.x t.2.2).A.aug (t.1.newP t.2.2 (p t.2.1)))
      (fun t => Sum.elim (t.1.newK t.2.2 (p t.2.1)) 0)
      (N.aug D x 0) := by
  have h := triple_base N ord B D
  have hk : Tendsto (fun t => t.1.newK t.2.2 (p t.2.1)) (triple N ord B D) (𝓝 (N.width D)) := by
    rw [← add_zero (N.width D)]
    unfold Trial.newK
    refine h.widths.add ?_
    apply inner_lim
    intro T s; simpa using T.ep_lim.smul_const (refund (p s))
  refine ⟨_, (h.changeWidths hk (fun _ _ _ => rfl)).withProbe 0
    ((Finset.univ.sup ord)+1) ?_ ?_ ?_ ?_⟩
  · intro i; simp [Trial.newP, hp.mixed]
    exact tendsto_const_nhds
  · intro i
    simpa [Trial.newP, Function.comp_def] using (hp.err i).comp (triple_s N ord B D)
  · intro i _
    refine inner_lim fun T s => ?_
    simpa [Trial.newP, Real.exp_log (T.ep_pos _)] using T.ep_lim.mul_const (p s i).comass
  · intro i hi
    exact ((Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))).not_ge hi).elim

private lemma triple_width (hp : Plan ord W d x p) :
    Tendsto (fun t => width (p t.2.1) (W t.2.1) / t.1.ep t.2.2) (triple N ord B D) atTop := by
  apply inner_lim
  intro T s
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(T.ep_lim.const_mul b).eventually_lt_const
    (show b*0 < width (p s) (W s) by simpa using (hp.ready s).width_pos)] with n hn
  exact (le_div_iff₀ (T.ep_pos n)).mpr hn.le

end

private structure Slopes (N : Numerics) : Prop where
  both {ι : Type} [Fintype ι] [DecidableEq ι] (B : WGraph ι) (D : QHerm ι) (x : QCol ι) :
    Forward (fun t => N.V B (D + t • rankOne x) - N.V B D) (N.R B D x) ∧
    ∀ ε > (0:ℝ),
      Forward (fun t => -(N.V B (D + t • rankOne x) - N.V B D))
        (-N.R B (D + ε • 1) x)

/--
Around D, limiting-contact prices on the given rank-one direction are squeezed
asymptotically by R(D,x) and R(D+εI,x), thanks to the ordinary loss squeeze
(`Trial.loss_lim`) and the centering bounds on the triple filter. Propagation
yields the forward slopes in the same interval.
-/
private theorem slopes [N.Basic] [N.Centered] (H : Input C) (hE : C.WaveBound N.a N.C)
    (L : LayerModel N C) : Slopes N := by
  constructor
  intro ι _ _ B D x
  obtain ⟨ord, ho⟩ := Countable.exists_injective_nat ι
  obtain ⟨W,d,p,q,hp,hq,hpq⟩ := plans ord x
  obtain ⟨_,hc⟩ := triple_probe N B D hp
  have lim (T : Trial N ord B) := T.loss_lim L H ho hp hq hpq (hp.rank H.phase hE)
    (by simpa using hq.rank H.phase hE)
  have : (atTop.curry atTop : Filter (ℕ × ℕ)).NeBot := by
    rw [← frequently_true_iff_neBot, frequently_curry_iff]; simp; infer_instance
  constructor
  · conv => arg 1; ext; rw [← one_mul (_ - _)]
    apply forward_of_contacts (cv N B ho) (rankOne x) (Or.inl rfl)
    intro b hb
    obtain ⟨c,hb,hc'⟩ := exists_between hb
    obtain ⟨t₀,h⟩ := N.loss_eventually_gt B hc hc'
    have lower : ∀ᶠ t in triple N ord B D, c ≤ t.1.loss (W t.2.1) (p t.2.1) t.2.2 := by
      filter_upwards [h, (triple_width N B D hp).eventually (eventually_ge_atTop t₀)] with t ht hw
      rw [Trial.loss_eq]; exact (ht _ hw).le
    simp only [one_smul]
    exact (eventually_curry_iff.mp lower).mono fun T hl => hb.trans_le (ge_of_tendsto (lim T) hl)
  intro ε hε
  simp only [← neg_one_mul (_ - _)]
  apply forward_of_contacts (cv N B ho) (rankOne x) (Or.inr rfl)
  intro b hb
  have swap {x y : ℝ} (h : x < -y) : y < -x := by linarith only [h]
  obtain ⟨c,hc',hb⟩ := exists_between (swap hb)
  rw [← QHerm.diagonal_const] at hc'
  have upper : ∀ᶠ t in triple N ord B D, t.1.loss (W t.2.1) (p t.2.1) t.2.2 ≤ c := by
    filter_upwards [N.loss_eventually_lt B hc hε hc'] with t ht
    rw [Trial.loss_eq]; exact (ht _).le
  simp only [neg_one_smul, map_neg]
  exact (eventually_curry_iff.mp upper).mono fun T hu =>
    swap ((le_of_tendsto (lim T) hu).trans_lt hb)

/-! ### Consequences of the slope estimates -/

private lemma Forward.smul_nonneg {f : ℝ → ℝ} {p : ℝ} (hf : Forward f p)
    {c : ℝ} (hc : 0 ≤ c) : Forward (fun t => c * f t) (c*p) := by
  rcases hc.eq_or_lt with rfl|hc
  · simp only [zero_mul]
    intro b hb; filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hb.le
  exact hf.smul_pos hc

private lemma monotone {f : QHerm ι → ℝ} (hc : Continuous f)
    (h : ∀ D x, Forward (fun t => f (D + t • rankOne x) - f D) 0) : Monotone f := by
  have step (D x) : f D ≤ f (D + rankOne x) := by
    simpa using Forward.chord (f := fun t => f (D + t • rankOne x)) (p := 0)
      (by fun_prop) zero_le_one (fun t _ => by
        simp only [add_smul, ← add_assoc]; exact h _ _)
  intro D E hle
  obtain ⟨v,e⟩ := QHerm.exists_sum_rankOne (sub_nonneg.mpr hle)
  rw [sub_eq_iff_eq_add'.mp e]
  induction (Finset.univ (α := ι)) using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, add_comm (rankOne _), ← add_assoc]
    exact ih.trans (step _ _)

namespace Slopes

variable (H : Slopes N) (B)

private def left (N : Numerics) (B : WGraph ι) (e : ℝ) (D : QHerm ι) :=
  N.V B (D - e • 1)

include H in
private lemma upper (D : QHerm ι) (x : QCol ι) {e : ℝ} (he : 0 < e) :
    Forward (fun t => -(left N B e (D + t • rankOne x) - left N B e D)) (-N.R B D x) := by
  simpa only [left, add_sub_right_comm, sub_add_cancel] using (H.both B (D - e • 1) x).2 _ he

omit [Fintype ι] [DecidableEq ι] in
private lemma aug_step (D : QHerm ι) (x y : QCol ι) (s t : ℝ) :
    N.aug (D + t • rankOne x) y s = N.aug D y s +
      t • rankOne (Matrix.of (Sum.elim (fun i => x i) 0)) := by
  ext i j : 2
  cases i <;> cases j <;> simp [Numerics.aug, QHerm.rankOne_apply, -QHerm.rankOne_m]

variable [N.Centered]

private lemma continuous_left (N : Numerics) [N.Centered] (e) : Continuous (left N B e) :=
  (N.V_continuous B).comp (continuous_id.sub continuous_const)

private lemma left_lim (N : Numerics) [N.Centered] (D) :
    Tendsto (fun e => left N B e D) (𝓝[>] 0) (𝓝 (N.V B D)) := by
  unfold left
  apply (N.V_continuous B |>.tendsto D).comp
  have ht : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using (ht.smul_const 1).const_sub D

include H

private lemma monoV : Monotone (N.V B) :=
  monotone (N.V_continuous B) fun D x => (H.both B D x).1.weaken (N.R_nonneg B D x)

private lemma shifted (y : QCol ι) {s e : ℝ} (hs : 0 ≤ s) (he : 0 < e) :
    Monotone (fun D => s * N.V B D - left N (B.aug 0) e (N.aug D y s)) := by
  apply monotone
  · exact (continuous_const.mul (N.V_continuous B)).sub
      ((continuous_left _ _ _).comp (N.continuous_aug.comp (continuous_id.prodMk (continuous_const (y := (y,s))))))
  intro D x
  simp only [aug_step]
  conv => arg 1; ext; rw [sub_sub_sub_comm, ← mul_sub, sub_eq_add_neg]
  apply (((H.both B D x).1.smul_nonneg hs).add (H.upper _ _ _ he)).weaken
  rw [← sub_eq_add_neg, sub_nonneg]
  exact N.R_aug_le _ _ _ _ hs

private lemma monoRt (y : QCol ι) {s : ℝ} (hs : 0 ≤ s) :
    Monotone (fun D => N.Rt B D y s) := by
  intro D E h
  exact le_of_tendsto_of_tendsto ((left_lim _ _ _).const_sub _) ((left_lim _ _ _).const_sub _)
    (mem_of_superset self_mem_nhdsWithin (fun _ he => H.shifted B y hs he h))

private lemma monoR (x : QCol ι) : Monotone (fun D => N.R B D x) := by
  intro D E h
  exact le_of_tendsto_of_tendsto (N.Rt_tendsto ..) (N.Rt_tendsto ..)
    ((eventually_ge_atTop 0).mono fun _ ht => H.monoRt B x ht h)

private lemma sec (D : QHerm ι) (x : QCol ι) {t : ℝ} (ht : 0 ≤ t) :
    N.V B (D + t • rankOne x) - N.V B D ∈
      Set.Icc (t * N.R B D x) (t * N.R B (D + t • rankOne x) x) := by
  have cont : Continuous (fun s : ℝ => D + s • rankOne x) := by fun_prop
  have m : Monotone (fun s : ℝ => N.R B (D + s • rankOne x) x) := fun _ _ h =>
    H.monoR B x (add_le_add le_rfl (smul_le_smul_of_nonneg_right h (QHerm.rankOne_nonneg x)))
  constructor
  · have h := Forward.chord (p := N.R B D x) ((N.V_continuous B).comp cont) ht
    simp only [Function.comp_apply, zero_smul, add_zero, add_smul, ← add_assoc] at h
    exact h fun s hs => (H.both ..).1.weaken (by simpa using m hs.1)
  apply le_of_tendsto ((left_lim B N _).sub (left_lim B N _))
  filter_upwards [self_mem_nhdsWithin] with e he
  have h := Forward.chord (p := -N.R B (D + t • rankOne x) x) ((continuous_left B N e).comp cont).neg ht
  simp only [Pi.neg_apply, Function.comp_apply, zero_smul, add_zero, add_smul, ← add_assoc,
    show ∀ a b : ℝ, -a - -b = -(a-b) by intros; ring, mul_neg, neg_le_neg_iff] at h
  exact h fun s hs => (H.upper B _ x he).weaken (neg_le_neg (m hs.2.le))

private lemma secant (D : QHerm ι) (x : QCol ι) {s t : ℝ} (hst : s < t) :
    (N.V B (D + t • rankOne x) - N.V B (D + s • rankOne x)) / (t-s) ∈
    Set.Icc (N.R B (D + s • rankOne x) x) (N.R B (D + t • rankOne x) x) := by
  have h := sub_pos.mpr hst
  rw [Set.mem_Icc, le_div_iff₀' h, div_le_iff₀' h]
  have sec := H.sec B (D + s • rankOne x) x h.le
  rw [add_assoc, ← add_smul, add_sub_cancel] at sec
  exact sec

private lemma convex (D : QHerm ι) (x : QCol ι) :
    ConvexOn ℝ Set.univ (fun t : ℝ => N.V B (D + t • rankOne x)) :=
  convexOn_of_slope_mono_adjacent (convex_univ) fun _ _ h h' =>
    (H.secant B D x h).2.trans (H.secant B D x h').1

private lemma derivative (D : QHerm ι) (x : QCol ι) (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ => N.V B (D + s • rankOne x))
      (N.R B (D + t • rankOne x) x) (Set.Iic t) t := by
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  set l := 𝓝[Set.Iic t \ {t}] t
  have lt : ∀ᶠ s in l, s < t := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact lt_of_le_of_ne hs.1 hs.2
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have h : Tendsto (fun s => (D + s • rankOne x, x)) l (𝓝 (D + t • rankOne x, x)) := by
      have : Continuous (fun s : ℝ => (D + s • rankOne x, x)) := by fun_prop
      exact (this.tendsto _).mono_left nhdsWithin_le_nhds
    filter_upwards [h.eventually (N.R_lsc B _ b hb), lt] with s hs hst
    rw [slope_comm, slope_def_field]
    exact hs.trans_le (H.secant B D x hst).1
  · filter_upwards [lt] with s hs
    rw [slope_comm, slope_def_field]
    exact (H.secant B D x hs).2.trans_lt hb

private theorem varies : N.Varies := by
  classical
  constructor
  · intro; exact H.monoV
  · intro; exact H.monoRt
  · intro; exact H.monoR
  · intro; exact H.sec
  · intro; exact H.derivative
  · intro; exact H.convex

end Slopes

public theorem proof : API where
  varies N _ _ _ hG C hC hr hE L := by
    refine (slopes ⟨hG,hC,hr,?_⟩ hE L).varies
    exact fun p => ⟨p.trim, p.inside_trim _, p.tendsto_trim_mass.prodMk_nhds
      (p.tendsto_trim_comass.prodMk_nhds (p.tendsto_trim_q.prodMk_nhds p.tendsto_trim_err))⟩

end OAI.NumberTheory.BSD.C09.Derivative
