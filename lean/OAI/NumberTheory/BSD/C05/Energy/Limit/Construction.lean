module
public import OAI.NumberTheory.BSD.C05.Energy.Limit.LimitAPI
import OAI.NumberTheory.BSD.C05.Energy.Limit.Selection
import OAI.NumberTheory.BSD.C05.Energy.Limit.Modulus
import OAI.NumberTheory.BSD.C05.Energy.Limit.FeePenalty
import OAI.NumberTheory.BSD.C05.Energy.Limit.TailEnergy
import OAI.NumberTheory.BSD.Prob.Penalty.Endpoint

/-!
# Limit construction

Combines trace selection and uniform modulus of continuity
for convergence of calls, including on intervals.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree
open HeckeWeil.AR Filter Topology

variable {P : Paint} {ι : Type*} {U : Ultrafilter ι}
    {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]
    {R : RLim U 1 L K}
    {D : ∀ i, MatrixDegree P (L i)} {E : MatrixDegree P K}


include R in
lemma totals : Tendsto (fun i => total (L i)) U (𝓝 (total K)) := by
  simpa using R.tendsto_top

structure Adequate (U : Ultrafilter ι) (D : ∀ i, MatrixDegree P (L i)) where
  e : P.Euler
  f : ι → P.Euler
  C : ℝ
  tends : Tendsto f U (𝓝 e)
  basic : ∀ᶠ i in (U : Filter ι), (D i).Basic (f i)
  quad : ∀ᶠ i in (U : Filter ι), (D i).Quadratic C

lemma Fit.prepare {e : P.Euler} (h : Fit U D e) :
    Nonempty (Adequate U D) := by
  obtain ⟨f,t,g⟩ := h.ei
  obtain ⟨X,hX,M,hM⟩ := h.bdd
  obtain ⟨c,hc,hcX⟩ := hX.one_le_smul
  obtain ⟨B,hB⟩ := exists_gt ‖e‖
  refine ⟨e,f,c^2*M + B*(c*‖X‖+1),t,g.mono fun _ hi => hi.toBasic,?_⟩
  filter_upwards [g,hM,t.norm.eventually (ge_mem_nhds hB)] with i hi hm hb
  exact hi.toBasic.quadratic hX.nonneg hc.le hcX hm hb

namespace Adequate
variable (h : Adequate U D)

include h in
lemma bdd (B : ℝ) :
    ∃ C, ∀ᶠ i in (U : Filter ι), ∀ X, 0 ≤ X → ‖X‖ ≤ B → ((D i).view X).Bound C := by
  refine ⟨h.C * B^2,?_⟩
  filter_upwards [h.basic,h.quad] with i g q X hx k
  exact Degree.bound_iff.mpr ⟨g.finite hx,(q.2 hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k _) q.1)⟩

include h in
lemma rank_limit (uf : UFree U) : ∃ E, RankLimit R D E := by
  apply rankLimit_exists R uf (h.basic.mono fun _ g => g.draft_good)
  · obtain ⟨B,hB⟩ := exists_gt ‖h.e‖
    exact ⟨B, h.tends.norm.eventually (ge_mem_nhds hB)⟩
  · obtain ⟨M,hM⟩ := exists_gt (total K)
    refine ⟨(h.C + M) • 1,?_⟩
    filter_upwards [h.basic,h.quad,(totals (R := R)).eventually (ge_mem_nhds hM)]
      with i g q m x hx
    exact q.d_le g.finite m hx
  · exact ⟨_,h.quad.mono fun _ q => q.2 P.one_nonneg⟩

/-! ## Calls -/

variable (k : RankLimit R D E)
    {J : Type} [Fintype J] {V : ∀ i, J → L i} {W : J → K}
    (hv : ∀ j, Rec R D E (fun i => V i j) (W j)) (a : J → ℝ)
    {T : ι → P.Swatch} {X : P.Swatch} (ht : Tendsto T U (𝓝 X))
    (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i) {s : ι → ℝ} {t : ℝ} (hs : Tendsto s U (𝓝 t))

section Calls
include k hv hs

omit k hv hs in
lemma witness {M : Type*} [RankLat M] {f : Degree M} {s r : ℝ} (h : r < f.call s) :
    ∃ x, f.reg x ∧ r < f.d x - s * len x := by
  by_contra! w
  exact h.not_ge (f.call_le w)

include ht hp in
lemma lower {r : ℝ} (hr : r < ((E.view X).fee W a).call t) :
    ∀ᶠ i in (U : Filter ι), r < (((D i).view (T i)).fee (V i) a).call (s i) := by
  obtain ⟨x,hx,kx⟩ := witness hr
  obtain ⟨u,hu⟩ := k.recover hx
  have z := (hu.d_view_fee ht hp (fun j => (hv j).lim) a).sub (hs.mul hu.len)
  filter_upwards [z.eventually (lt_mem_nhds kx),hu.eventually_reg] with i hi ri
  exact lt_of_lt_of_le hi (Degree.le_call _ ri _)

lemma upper_pd (hx : P.PD X) {r : ℝ} (hr : ((E.view X).fee W a).call t < r) :
    ∀ᶠ i in (U : Filter ι), (((D i).view X).fee (V i) a).call (s i) ≤ r := by
  classical
  by_contra! w
  let B i := ((D i).view X).fee (V i) a
  let u i := Classical.epsilon fun x => (B i).reg x ∧ r < (B i).d x - s i * len x
  let x := R.lim u
  let v := r + t * len x - Degree.receipt W a x
  have len' : Tendsto (fun i => len (u i)) U (𝓝 (len x)) := by simpa using R.tendsto_len u
  have tnd := ((hs.mul len').const_add r).sub
    (R.tendsto_receipt (fun j => (hv j).lim) a (show R.lim u = x from rfl))
  have pays : Degree.Pays U 1 (fun i => (D i).view X) u v := by
    intro b hb
    filter_upwards [w,tnd.eventually (le_mem_nhds hb)] with i hi ki
    obtain ⟨ri,li⟩ : (B i).reg (u i) ∧ r < (B i).d (u i) - s i * len (u i) :=
      Classical.epsilon_spec (witness hi)
    unfold B at li
    rw [Degree.d_fee_eq ((D i).view X) _ _ ri] at li
    refine ⟨ri,le_trans ki ?_⟩
    rw [Pi.one_apply,one_mul,sub_le_iff_le_add]
    exact (lt_sub_iff_add_lt.mp li).le
  obtain ⟨rx,d⟩ := (Degree.coe_le_extd _).mp ((k.view_relax hx).upper pays)
  apply hr.not_ge
  apply le_trans _ (Degree.le_call ((E.view X).fee W a) rx _)
  rw [Degree.d_fee_eq _ _ _ rx,le_sub_iff_add_le]
  exact sub_le_iff_le_add.mp d

omit k hv hs in
set_option maxHeartbeats 800000 in
lemma target_shift (hx : 0 ≤ X) {B : P.Swatch} (hb : ∀ x, E.reg x → E.d x ≤ B)
    {z : ℝ} (hz : 0 < z) :
    ((E.view (X + z • 1)).fee W a).call t ≤
      ((E.view X).fee W a).call t + z * (1 ⬝ₘ B) := by
  apply Degree.call_le
  intro x rx
  apply le_trans _ (add_le_add (((E.view X).fee W a).le_call rx _) le_rfl)
  rw [Degree.d_fee_eq (E.view _) _ _ rx, Degree.d_fee_eq (E.view X) _ _ rx,
    E.d_view (P.pd_add_smul_one hx hz).nonneg, E.d_view hx, Paint.dot_add_left,
    Paint.dot_smul_left]
  linear_combination z * P.dot_mono_right P.one_nonneg (hb x rx)

include ht hp h
lemma upper (ha : 0 ≤ a) {r : ℝ} (hr : ((E.view X).fee W a).call t < r) :
    ∀ᶠ i in (U : Filter ι), (((D i).view (T i)).fee (V i) a).call (s i) < r := by
  let v j := E.d (W j)
  let err Y := Real.sqrt (total K) * Real.sqrt (2 * upError h.C (total K) a v h.e X Y)
  obtain ⟨B,hB⟩ := E.bdd
  have hx := P.isClosed_nonneg.mem_of_tendsto ht hp
  have small : Tendsto (fun z : ℝ =>
      ((E.view X).fee W a).call t + z * (1 ⬝ₘ B) + err (X + z • 1))
      (𝓝[>] 0) (𝓝 (((E.view X).fee W a).call t)) := by
    have id : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    have shift : Tendsto (fun z : ℝ => X + z • 1) (𝓝[>] 0) (𝓝 X) := by
      simpa using (id.smul (tendsto_const_nhds (x := (1 : P.Swatch)))).const_add X
    have er : Tendsto (fun z : ℝ => err (X + z • 1)) (𝓝[>] 0) (𝓝 (err X)) :=
      ((tendsto_upError h.C a (m := fun _ => total K) (v := fun _ => v)
        (f := fun _ => h.e) (x := fun _ => X) (v' := v) tendsto_const_nhds
        (fun j => tendsto_const_nhds) tendsto_const_nhds tendsto_const_nhds
        shift).const_mul 2).sqrt.const_mul (Real.sqrt (total K))
    simpa [err] using ((id.mul_const (1 ⬝ₘ B)).const_add (((E.view X).fee W a).call t)).add er
  have pos : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  obtain ⟨z,hz,zsmall⟩ := (pos.and (small.eventually (gt_mem_nhds hr))).exists
  let Y := X + z • 1
  have gap : ((E.view Y).fee W a).call t < r - err Y :=
    (target_shift a hx hB hz).trans_lt (lt_sub_iff_add_lt.mpr zsmall)
  obtain ⟨b,hb,br⟩ := exists_between gap
  have errConv := (totals (R := R)).sqrt.mul
    ((tendsto_upError h.C a (v' := v) (v := fun i j => (D i).d (V i j))
      (totals (R := R)) (fun j => (hv j).d) h.tends ht
      (tendsto_const_nhds (x := Y))).const_mul 2).sqrt
  have reg : ∀ᶠ i in (U : Filter ι), ∀ j, (D i).reg (V i j) :=
    eventually_all.mpr fun j => (hv j).eventually_reg
  filter_upwards [upper_pd k hv a hs (P.pd_add_smul_one hx hz) hb,
    errConv.eventually (gt_mem_nhds (lt_sub_comm.mp br)),
    ht.eventually_swatch_le hz, hp, h.basic, h.quad, reg]
    with i pd err' le pi bi qi vi
  exact (sub_le_iff_le_add.mp ((bi.up_error qi pi le ha vi).2 (s i))).trans_lt
    ((add_lt_add_of_lt_of_le err' pd).trans_eq (sub_add_cancel _ _))

lemma calls_nonneg_weights (ha : 0 ≤ a) :
    Tendsto (fun i => (((D i).view (T i)).fee (V i) a).call (s i)) U
      (𝓝 (((E.view X).fee W a).call t)) :=
  tendsto_order.mpr ⟨fun _ => lower k hv a ht hp hs, fun _ => h.upper k hv a ht hp hs ha⟩

end Calls

lemma fee_pos {M : Type*} [RankLat M] (f : Degree M) (V : J → M) :
    f.fee V (a ⊔ 0) = f.fee V a := by
  ext x hx
  · rfl
  rw [Degree.d_fee_eq f _ _ hx,Degree.d_fee_eq f _ _ hx]
  simp [Degree.receipt]

include h k hv ht hp hs in
lemma calls :
    Tendsto (fun i => (((D i).view (T i)).fee (V i) a).call (s i)) U
      (𝓝 (((E.view X).fee W a).call t)) := by
  simpa only [fee_pos] using h.calls_nonneg_weights k hv (a ⊔ 0) ht hp hs le_sup_right

/-! ## Interval calls -/

section Nudge

include h k ht hp hs

lemma pressure_push {F : ∀ i, Bool → L i} {G : Bool → K}
    (fg : ∀ j, Rec R D E (fun i => F i j) (G j)) (p : Penalty Bool) :
    Tendsto (fun i => ((D i).view (T i)).pressure (s i) (p.push (F i))) U
      (𝓝 ((E.view X).pressure t (p.push G))) := by
  simp only [Degree.pressure_push_eq_fee]
  exact h.calls k (fun j => fg (p.target j)) _ ht hp (hs.const_sub _)

variable {A B : ∀ i, L i} {x y : K}
    (ha : Rec R D E A x) (hb : Rec R D E B y)
    (hab : ∀ᶠ i in (U : Filter ι), A i ≤ B i)
include ha hb

lemma nudge (b : ℝ) :
    Tendsto (fun i => ((D i).view (T i)).nudge (A i) (B i) (s i) 0 b) U
      (𝓝 ((E.view X).nudge x y t 0 b)) := by
  let F i (j : Bool) := if j then A i else B i
  let G (j : Bool) := if j then x else y
  have fg (j) : Rec R D E (fun i => F i j) (G j) := by
    cases j
    · exact hb
    · exact ha
  have g := h.pressure_push k ht hp (hs.add_const b) (F := F) fg (pairPen 0 true false b)
  simp only [push_pairPen,Penalty.zero_push] at g
  simp only [Degree.nudge, Penalty.zero_cost, sub_zero]
  exact (g.sub (ha.len.const_mul b)).sub ((ha.d_view ht hp).add (hs.mul ha.len))

include hab
lemma interval :
    Tendsto (fun i => ((D i).view (T i)).callBetween (A i) (B i) (s i)) U
      (𝓝 ((E.view X).callBetween x y t)) := by
  have le := ha.le hb hab
  apply tendsto_order.mpr
  constructor
  · intro r hr
    by_contra! w
    apply hr.not_ge
    apply Degree.callBetween_le _ ha.reg le
    intro z rz xz zy
    obtain ⟨C,hc,i⟩ := k.recover_between ha hb hab rz xz zy
    apply le_of_tendsto (((hc.d_view ht hp).sub (ha.d_view ht hp)).sub
      (hs.mul (hc.len.sub ha.len)))
    filter_upwards [w,i,hc.eventually_reg] with j wj ij rj
    exact le_trans (((D j).view (T j)).le_callBetween rj ij.1 ij.2 _) wj
  · intro r hr
    have usc := k.rusc.view (P.isClosed_nonneg.mem_of_tendsto ht hp)
    have tn := (E.view X).tendsto_nudge ha.reg le hb.reg
      (usc x ha.reg) (usc y hb.reg) (-t) 0
    rw [Degree.pressureBetween_zero,neg_neg] at tn
    obtain ⟨b,bpos,bok⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (tn.eventually (gt_mem_nhds hr))).exists
    filter_upwards [(h.nudge k ht hp hs.neg ha hb b).eventually (gt_mem_nhds bok),
      ha.eventually_reg,hab] with i gi ri li
    have n := ((D i).view (T i)).pressureBetween_le_nudge ri li (-s i) 0 bpos
    rw [Degree.pressureBetween_zero,neg_neg] at n
    exact n.trans_lt gi

end Nudge

include h k

lemma finite (hx : 0 ≤ X) : (E.view X).Finite := by
  have hp : ∀ᶠ _ : ι in (U : Filter ι), 0 ≤ X := .of_forall fun _ => hx
  have c (s) : Tendsto (fun i => ((D i).view X).call s) U (𝓝 ((E.view X).call s)) :=
    h.interval k tendsto_const_nhds hp tendsto_const_nhds (rec_bot ..)
      k.rec_top (.of_forall fun _ => bot_le)
  have g : Degree.TailLimit U (fun i => (D i).view X) (E.view X) := by
    intro s
    simp only [Degree.tailDensity,Degree.put_eq]
    exact (c s).add (((c (-s)).sub (k.rec_top.d_view tendsto_const_nhds hp)).add
      ((totals (R := R)).const_mul _))
  obtain ⟨B,hB⟩ := h.bdd ‖X‖
  exact (g.of_bound (hB.mono fun _ hi => hi X hx le_rfl)).finite

lemma isLimit : IsLimit R D E where
  toRankLimit := k
  finite_view := h.finite k
  eventually_finite_view := h.basic.mono fun _ g _ hx => g.finite hx
  bdd_energy B := by
    obtain ⟨C,g⟩ := h.bdd B
    exact ⟨C,g.mono fun _ hi X hx bx => (hi X hx bx).energy_le⟩
  drift_energy ht hp :=
    drift_energy_pair h.basic h.quad (totals (R := R)) h.tends ht tendsto_const_nhds hp
      (.of_forall fun _ => P.isClosed_nonneg.mem_of_tendsto ht hp)
  tendsto_call_fee ht hp _ _ _ _ hv a _ _ hs := h.calls k hv a ht hp hs
  tendsto_callBetween ha hb hab _ _ ht hp _ _ hs := h.interval k ht hp hs ha hb hab

end Adequate

public theorem Fit.exists_limit [UFree U] {e : P.Euler} (g : Fit U D e) :
    ∃ E, IsLimit R D E := by
  obtain ⟨h⟩ := g.prepare
  obtain ⟨E,k⟩ := h.rank_limit (R := R) ‹_›
  exact ⟨E,h.isLimit k⟩

end OAI.NumberTheory.BSD.Paints.MatrixDegree
