module

public import OAI.NumberTheory.BSD.C04.G.A.Main
public import OAI.NumberTheory.BSD.C04.G.I.Estimates
public import OAI.NumberTheory.BSD.Chebotarev
public import OAI.NumberTheory.BSD.C04.G.B.Geometry

import OAI.NumberTheory.BSD.C04.G.A.Budgets
import OAI.NumberTheory.BSD.C04.G.A.Charge
import OAI.NumberTheory.BSD.C04.Down.Rep
import OAI.NumberTheory.ShaFiniteness.Green.Height

noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open RankCircuits RankCircuits.EC ShaFiniteness C02 HeckeWeil.AR Real Filter
open scoped Round

variable {E : Geo} {b : GRW} {C : ℝ} (g : Game E b C)
  (j : g.r.J)
  {B : Box} {c : Selector} {P : Fin b.g → Pt} {s : Fin b.g → ℝ}
  {d : ℕ} {x : ℝ} {p : ProbeGen E b}

lemma shape_anti (B : Box) (hs : 0 ≤ s) : Antitone (shapeScore B.h s) :=
  shapeScore_antitone B.pos.le hs

lemma cut_rep_le {S T : LowerSet (Age (Fin b.g))}
    (h : ∀ y ∈ ageBox B.h (fun _ : Fin b.g => b.R), y ∈ S → y ∈ T) :
    (g.probes.rep B c P).cut S ≤ (g.probes.rep B c P).cut T :=
  (g.probes.rep ..).cut_le h

lemma cap [GeometryGap] (hs : 0 ≤ s) : InCap 0 1 (g.probes.shape B c P s) :=
  g.geom.shape_cap _ _ _ hs

lemma level [GeometryGap] (hs : 0 ≤ s) {t : ℝ} (ht : 0 < t) :
    cut (g.probes.shape B c P s) t =
      (g.probes.rep B c P).cut (Age.atLeast (shapeScore B.h s) t) :=
  g.geom.cut_shape _ _ _ hs ht

lemma shape_split [GeometryGap] (hm : B.m ≤ b.W) (hc : c.Ok g.K)
    (hP : g.PointsOK P) (hs : 0 ≤ s) :
    Split (g.probes.shape B c P s) :=
  g.geom.split_shape hm hc hP hs

lemma old_len [GeometryGap] {t : g.r.Trial} (hP : g.PointsOK t.P) :
    len (g.old j t) = g.r.m j :=
  g.geom.small_len _ _ hP

/-! ## State -/

def retained (p : ProbeGen E b) (x : ℝ) (P : Fin b.g → Pt) : F g.A.L :=
  g.probes.shape (keep g.r j x) g.sel P (slopes p)

/-- Valid state after moving bands and then d axes. -/
def State (p : ProbeGen E b) (d : Fin b.D) (Y : Layer g.B.L) : Prop :=
  ∃ x P, g.PointsOK P ∧
    Y = layer g j (d.val+1) (moved g.r x P d) (retained g j p x P)

lemma moved_good (x : ℝ) (d : ℕ) (hP : g.PointsOK P) :
    g.Good (d+1) (moved g.r x P d) where
  valid := moved.all (fun _ h => g.tor_ok (g.r.mem_torList.mp h)) hP
  card := moved.card

lemma moved_lo {t} (ht : t ∈ (moved g.r x P d).trials g.r) :
    x - g.r.ell j ≤ t.lo j ∧ t.lo j ≤ x := by
  rw [← moved.center ht]
  exact t.lo_bounds j

lemma inside {t} (ht : t ∈ (moved g.r x P d).trials g.r) :
    g.r.smallBox j (t.lo j) ≤ keep g.r j x :=
  ⟨⟨(moved_lo g j ht).1, add_le_add (moved_lo g j ht).2 le_rfl⟩,
    show g.r.ell j ≤ (g.r.N:ℝ)⁻¹ from by money⟩

lemma zero_ok : g.PointsOK 0 := fun _ => (Defined ..).zero_mem

lemma free : ∀ Q ∈ g.r.torList, height E Q = 0 :=
  fun _ h => height_grid E (g.r.mem_torList.mp h)

lemma auto_tor (σ) {Q} (hQ : Q ∈ g.r.torList) :
    E.auto σ Q ∈ g.r.torList := by
  rw [g.r.mem_torList, mem_grid] at hQ ⊢
  rw [← map_nsmul, hQ, map_zero]

lemma shape_finite (hm : B.m ≤ b.W) (hc : c.Ok g.K)
    (hP : g.PointsOK P) (hs : 0 ≤ s) :
    g.A.h (g.probes.shape B c P s) ≠ ⊤ :=
  ((g.law.shape_height hm hc hP hs).trans_lt (WithTop.coe_lt_top _)).ne

lemma slopes_small : 0 ≤ g.r.smallSlope j := fun _ => (g.r.smallSlope_pos ..).le

/-! ## High prediction -/

section
variable [GeometryGap]

lemma shape_eq (hm : B.m ≤ b.W) (hc : c.Ok g.K)
    (hs : 0 ≤ s)
    {Q} (hP : g.PointsOK P) (hQ : g.PointsOK Q)
    (agree : ∀ i, s i ≠ 0 → P i = Q i) :
    g.probes.shape B c P s = g.probes.shape B c Q s := by
  refine cut_ext (fun t => ?_)
  rcases le_or_gt t 0 with h|h
  · rw [(cap g hs).cut_top h, (cap g hs).cut_top h]
  · rw [level g hs h, level g hs h]
    apply g.law.rep_congr hm hc hP hQ
    intro u y y' e
    rw [Age.mem_atLeast (shape_anti B hs), Age.mem_atLeast (shape_anti B hs),
      shape_ignores (y' := y') (fun i hi => e i (agree i hi))]

    exact id

lemma retained_le (p : ProbeGen E b) (hB : keep g.r j x ≤ B)
    (hm : B.m ≤ b.W) (hc : c.Ok g.K)
    (hsub : g.sel.colors g.sel_ok ⊆ c.colors hc)
    (hP : g.PointsOK P) :
    retained g j p x P ≤ g.probes.shape B c P (slopes p) := by
  have hs := slopes_nonneg p
  unfold retained
  refine le_iff_cut.mpr fun t => ?_
  rcases le_or_gt t 0 with h|h
  · rw [(cap g (B := B) hs).cut_top h]
    exact le_top
  · rw [level g hs h, level g hs h]
    apply le_trans _ (g.law.rep_mono hB hm g.sel_ok hc hsub hP _)
    apply cut_rep_le
    intro y hy
    rw [Age.mem_atLeast (shape_anti _ hs), Age.mem_atLeast (shape_anti _ hs)]
    exact fun m => m.trans (shape_thicker (Box.pos _) hB.2 (mem_ageBox.mp hy).1.1.le)

lemma full_shape (hP : g.PointsOK P)
    (hm : B.m ≤ b.W) (hB : keep g.r j x ≤ B)
    (hc : c.Ok g.K)
    (hsub : g.sel.colors g.sel_ok ⊆ c.colors hc)
    (hs : 0 ≤ s) (le : ∀ i, s i ≤ g.r.k)
    {Q} (hQ : g.PointsOK Q)
    (agree : ∀ t ∈ (moved g.r x P d).trials g.r, ∀ i, s i ≠ 0 → Q i = t.P i) :
    Full g j (moved g.r x P d) (g.probes.shape B c Q s) := by
  refine ⟨cap g hs, fun t ht => ?_⟩
  have ok := (moved_good g x d hP).valid.trial ht
  have pos : 0 < 1 - auxErr g.r := by money only
  rw [shape_eq g hm hc hs hQ ok (agree t ht), pair_comm, ← old_len g j ok]
  unfold Game.old Game.small
  have hs' := slopes_small g j
  apply pair_bound_level (cap g hs) (cap g hs') pos
  intro u hu
  rw [level g hs' hu, level g hs pos]
  apply le_trans _ (g.law.rep_mono ((inside g j ht).trans hB) hm g.sel_ok hc hsub ok _)
  apply cut_rep_le
  intro y hy
  obtain ⟨hu',hy'⟩ := mem_ageBox.mp hy
  rw [Age.mem_atLeast (shape_anti _ hs'), Age.mem_atLeast (shape_anti _ hs)]
  exact fun m => shape_high g.r j le hB.2 hu'.1.le (fun i => (hy' i).1.le) (hu.trans_le m)

lemma last [EstimatesGap] (ready : Ready g.r.k g.Fx p) (Y)
    (hy : State g j p (Fin.last b.g) Y) :
    Terminal g.r.k Y := by
  obtain ⟨x,P,hP,rfl⟩ := hy
  refine Full.terminal ?_ (moved_good g x _ hP)
  apply full_shape g j hP (keep_mass ..) le_rfl g.sel_ok le_rfl
    (slopes_nonneg _) ready.slopes_le hP
  exact fun t ht i _ => congrFun (moved.final ht).symm i

end

/-! ## Moving a point -/

section
variable (i : Fin b.g) {l : Filter Pt}

lemma update_ok (hP : g.PointsOK P)
    {Q} (hQ : Q ∈ Defined E g.K.field) :
    g.PointsOK (Function.update P i Q) := by
  intro k
  by_cases h : k = i
  · rwa [h, Function.update_self]
  · rw [Function.update_of_ne h]
    exact hP k

lemma point_cmps (esc : Escape E g.K (g.r.N:ℝ)⁻¹ l)
    (hm : B.m ≤ b.W)
    (lo : x - g.r.ell j ≤ B.band.lo)
    (hP : g.PointsOK P) (hs : 0 ≤ s)
    {m} (thick : B.h ≤ (s i)⁻¹)
    (rate : m ≤ pivotRate g.r (s i)⁻¹) :
    ∀ᶠ Q in l, ∀ pred, pred (g.probes.shape B g.sel (Function.update P i Q) s) →
      Cmps g (pointM E b x Q) m (g.probes.shape B g.sel P s) pred := by
  have pos := B.pos.trans_le thick
  have pool := esc.pivot j (hP i) x B lo pos rate
    (g.law.change_pt hm g.sel_ok hP hs i thick (show 0 < tiny g.r by money only))
  filter_upwards [pool, esc.defined] with Q avail hQ pred hp
  apply pool_comparisons _ avail
  rintro v ⟨cmp,dep⟩
  refine ⟨mul_nonneg (mul_nonneg pos.le B.band.lower_pos.le) dep.le, _, hp, ?_⟩
  specialize cmp _ (update_ok g i hP hQ) (fun k h => (Function.update_of_ne h ..).symm)
  rw [Function.update_self] at cmp
  exact cmp dep

lemma point_trial (esc : Escape E g.K (g.r.N:ℝ)⁻¹ l)
    (hP : g.PointsOK P)
    {t} (ht : t ∈ (moved g.r x P i).trials g.r) :
    ∀ᶠ Q in l,
      Cmps g (pointM E b x Q) (pay g.r * g.r.v j i.succ)
        (g.old j t) (Nearby g j (moved g.r x (Function.update P i Q) (i.val+1))) := by
  have ok := (moved_good g x _ hP).valid.trial ht
  rw [g.r.v_succ]
  have rate : pay g.r * (g.r.ap j i / b.R) ≤ pivotRate g.r (g.r.smallSlope j i)⁻¹ := by
    rw [Round.smallSlope, inv_inv]
    exact pivot_pay (g.r.ap_pos j i).le
  filter_upwards [point_cmps g j i esc (g.r.smallBox_m_le j (t.lo j))
    (moved_lo g j ht).1 ok (slopes_small g j)
    (by rw [Round.smallBox_h]; money only) rate] with Q cmp
  apply cmp
  exact ⟨_,moved.next ht Q,t.lo j,rfl,
    show |t.lo j - t.lo j| ≤ _ by rw [sub_self,abs_zero]; money only⟩

/-- Auxiliary for point motion: use only axis i of the retained box, with
aperture complementary to the trial. -/
def side (k : Fin b.g) :=
  if k = i then (b.R - g.r.ap j i)⁻¹ else 0

lemma side_nonneg : 0 ≤ side g j i := by
  intro k
  simp only [Pi.zero_apply, side]
  split <;> money

lemma side_le (k) : side g j i k ≤ g.r.k := by
  unfold side
  split <;> money

lemma side_ap : (side g j i i)⁻¹ = b.R - g.r.ap j i := by simp [side]

lemma disjoint_prefix (hm : B.m ≤ b.W)
    (hP : g.PointsOK P) (hn : P i ≠ 0) :
    Disjoint
      ((g.probes.rep B g.sel P).cut (Age.yPrefix i (g.r.ap j i)))
      ((g.probes.rep B g.sel 0).cut (Age.yPrefix i (b.R - g.r.ap j i))) := by
  exact (g.law.prefix_indep hm g.sel_ok
    (fun e : Bool => cond e P 0)
    (fun e => cond e (g.r.ap j i) (b.R - g.r.ap j i))
    i
    (by rintro (_|_); exact zero_ok g; exact hP)
    (by rintro (_|_) <;> simp only [Bool.cond_false, Bool.cond_true] <;> money only)
    (by simp)
    (by rintro (_|_) (_|_) <;> simp [hn,Ne.symm hn])).pairwiseDisjoint (show true ≠ false by decide)

lemma pointM_tendsto (esc : Escape E g.K (g.r.N:ℝ)⁻¹ l) (x) :
    Tendsto (pointM E b x) l atTop :=
  esc.high.const_mul_atTop (by money)

variable [GeometryGap]

lemma prefix_support (hs : 0 ≤ s) (hi : 0 < s i)
    {u} (hu : 0 < u) :
    cut (g.probes.shape B c P s) u ≤
      (g.probes.rep B c P).cut (Age.yPrefix i (s i)⁻¹) := by
  rw [level g hs hu]
  apply cut_rep_le
  intro y hy m
  obtain ⟨hu',hy'⟩ := mem_ageBox.mp hy
  exact shape_y hs B.pos.le hu'.1.le (fun k => (hy' k).1.le)
    (hu.trans_le ((Age.mem_atLeast (shape_anti B hs)).mp m)) i hi

lemma side_low (hP : g.PointsOK P)
    {t} (ht : t ∈ (moved g.r x P d).trials g.r) (hn : t.P i ≠ 0) :
    pair (g.old j t)
      (g.probes.shape (keep g.r j x) g.sel 0 (side g j i)) ≤ 0 := by
  have ok := (moved_good g x d hP).valid.trial ht
  unfold Game.old Game.small
  apply pair_disjoint (cap g (slopes_small g j)) (cap g (side_nonneg g j i))
    (disjoint_prefix g j i (keep_mass g.r j x) ok hn)
  · intro u hu
    apply le_trans _ (g.law.rep_mono (inside g j ht) (keep_mass ..)
      g.sel_ok g.sel_ok le_rfl ok _)
    rw [show g.r.ap j i = (g.r.smallSlope j i)⁻¹ by simp [Round.smallSlope]]
    exact prefix_support g i (slopes_small g j) (g.r.smallSlope_pos ..) hu
  · intro u hu
    rw [← side_ap]
    exact prefix_support g i (side_nonneg g j i) (by rw [side, ite_eq_left rfl]; money only) hu

lemma point_test (ready : Ready g.r.k g.Fx p)
    (esc : Escape E g.K (g.r.N:ℝ)⁻¹ l) (x : ℝ) (hP : g.PointsOK P) :
    ∀ᶠ Q in l, Test g (pointM E b x Q) (p.w i.succ)
      (retained g j p x P) (retained g j p x (Function.update P i Q)) := by
  have hm := keep_mass g.r j x
  have hs := slopes_nonneg p
  rcases (hs i).eq_or_lt with hz|hi
  · filter_upwards [esc.defined] with Q hQ
    refine Or.inl ⟨by rw [slopes_w, ← hz, mul_zero], ?_⟩
    apply shape_eq g hm g.sel_ok hs (update_ok g i hP hQ) hP
    intro k hk
    exact Function.update_of_ne (by rintro rfl; exact hk hz.symm) _ _
  · have wpos : 0 < p.w i.succ := by rw [slopes_w]; money only [hi]
    have thick : (keep g.r j x).h ≤ (slopes p i)⁻¹ := by
      change (g.r.N:ℝ)⁻¹ ≤ _
      money only [hi,ready.slopes_le i]
    have rate : pay g.r / p.w i.succ ≤ pivotRate g.r (slopes p i)⁻¹ := by
      rw [slopes_w, div_eq_mul_inv, mul_inv_rev, ← div_eq_mul_inv (slopes p i)⁻¹]
      exact pivot_pay (by positivity)
    filter_upwards [esc.defined,
      point_cmps g j i esc hm le_rfl hP hs thick rate] with Q hQ cmp
    exact Or.inr ⟨by money only [wpos,ready.width i.succ],
      shape_split g hm g.sel_ok (update_ok g i hP hQ) hs,
      cap g hs, cmp _ ⟨cap g hs, le_rfl⟩⟩

variable [EstimatesGap]

lemma point_aux (esc : Escape E g.K (g.r.N:ℝ)⁻¹ l)
    (x : ℝ) (hP : g.PointsOK P) :
    ∀ᶠ Q in l, Aux g j (pointM E b x Q)
      (moved g.r x (Function.update P i Q) (i.val+1)) := by
  have hs := side_nonneg g j i
  have hm := keep_mass g.r j x
  have thick : (keep g.r j x).h ≤ (side g j i i)⁻¹ := by
    rw [side_ap]
    change (g.r.N:ℝ)⁻¹ ≤ _
    money only
  have rate : 1 - auxErr g.r ≤ pivotRate g.r (side g j i i)⁻¹ := by
    rw [side_ap]
    exact pivot_aux j i
  filter_upwards [esc.defined,
    esc.high.eventually (eventually_gt_atTop (height E 0)),
    cheap_eventually g j (pointM_tendsto g esc x)
      (shape_finite g hm g.sel_ok (zero_ok g) hs),
    point_cmps g j i esc hm le_rfl (zero_ok g) hs thick rate] with Q hQ high cheap cmp
  have ok := update_ok g i hP hQ
  refine ⟨_, cheap, cap g hs, fun t ht => side_low g j i ok ht ?_, cmp _ ?_⟩
  · rw [moved.current ht]
    exact ne_of_apply_ne (height E) high.ne'
  · apply full_shape g j ok hm le_rfl g.sel_ok le_rfl hs
      (side_le g j i) (update_ok g i (zero_ok g) hQ)
    intro t ht k hk
    have : k = i := by_contra fun hn => hk (ite_eq_right hn)
    rw [this, Function.update_self, moved.current ht]

/-- Move point i to a high point. -/
lemma point (hc : C ≤ g.r.k) (ready : Ready g.r.k g.Fx p)
    (Y) (hy : State g j p i.castSucc Y) :
    ∃ Z, State g j p i.succ Z ∧ MoveOK g.r.k (p.w i.succ) Y Z := by
  obtain ⟨x,P,hP,rfl⟩ := hy
  obtain ⟨l,ne,esc⟩ := escaping g.fallback_ok g.fallback_pos
    (show 0 < (g.r.N:ℝ)⁻¹ by money)
  have before := moved_good g x i hP
  have mt := pointM_tendsto g esc x
  have go : ∀ᶠ Q in l,
      g.PointsOK (Function.update P i Q) ∧
      Hit g j i.succ (pointM E b x Q) (p.w i.succ)
        (moved g.r x P i) (moved g.r x (Function.update P i Q) (i.val+1))
        (retained g j p x P) (retained g j p x (Function.update P i Q)) := by
    filter_upwards [
      esc.defined,
      mt.eventually (eventually_gt_atTop 0),
      cheap_eventually g j mt (shape_finite g (keep_mass g.r j x)
        g.sel_ok hP (slopes_nonneg p)),
      cheap_old_eventually g j mt before.valid,
      (eventually_all_finset _).mpr (fun t ht => point_trial g j i esc (x := x) hP ht),
      point_test g j i ready esc x hP,
      point_aux g j i esc x hP,
      esc.high.eventually (pointPremium j x (∑ k, |height E (P k)|))] with
      Q hQ pos cheap cheapOld trials test aux premium
    have ok := update_ok g i hP hQ
    have after_ := moved_good g x (i.val+1) ok
    refine ⟨ok,pos,before,after_,cheap,cheapOld,?_,trials,test,aux⟩
    intro t ht
    apply ((g.est j).small_cost hc _ (after_.valid.trial ht)).trans
    exact WithTop.coe_le_coe.mpr (premium _ (moved.sum_next (free g) ht) _ (moved_lo g j ht).2)
  obtain ⟨Q,hP',hit⟩ := go.exists
  exact ⟨_, ⟨x,_,hP',rfl⟩,hit.ok⟩

end

/-! ## Moving bands -/

section

lemma bandM_pos (x) : 0 < bandM b x := by unfold bandM; money

lemma bandM_tendsto : Tendsto (bandM b) atTop atTop :=
  tendsto_exp_atTop.const_mul_atTop (by money)

lemma all_ok : Selector.all.Ok g.K := trivial

lemma sub_all : g.sel.colors g.sel_ok ⊆ Selector.all.colors (all_ok g) :=
  Finset.subset_univ _

lemma disjoint_ramp {t : g.r.Trial} (ok : g.PointsOK t.P)
    (hx : 1 ≤ t.x) :
    Disjoint
      ((g.probes.rep (g.r.smallBox j (t.lo j)) g.sel t.P).cut ⊤)
      ((g.probes.rep (ramp g.r) .all 0).cut ⊤) := by
  have apart : (g.r.smallBox j (t.lo j)).Apart (ramp g.r) :=
    Or.inr (show (g.r.N:ℝ)⁻¹ ≤ t.lo j by money)
  refine (g.law.rep_indep
    (fun e : Bool => cond e (g.r.smallBox j (t.lo j)) (ramp g.r))
    (fun e => cond e g.sel .all)
    (fun e => cond e t.P 0)
    (by rintro (_|_); exact ramp_mass _; exact g.r.smallBox_m_le ..)
    (by rintro (_|_); exact all_ok g; exact g.sel_ok)
    (by rintro (_|_); exact zero_ok g; exact ok)
    ?_ ?_).pairwiseDisjoint (show true ≠ false by decide)
  · rintro (_|_) (_|_) ne
    · exact absurd rfl ne
    · exact Or.inl apart.symm
    · exact Or.inl apart
    · exact absurd rfl ne
  · rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_true, Bool.cond_false, Bool.cond_false,
      Round.smallBox_m, g.sel_deg, show Selector.all.deg = 1 from rfl, Nat.cast_one, mul_one]
    rw [add_comm]
    calc
      _ ≤ (ramp g.r).m / b.W + g.r.ell j ^ 2 / b.W := add_le_add le_rfl (by money only)
      _ ≤ 1 := by rw [← add_div]; exact (div_le_one (by money)).mpr (ramp_room g.r j)

/-- Rotate to cover. -/
lemma cover_cmps [Chebotarev]
    (hm : B.m ≤ b.W) (hc : c.Ok g.K)
    (hP : g.PointsOK P) (hs : 0 ≤ s)
    (thick : (g.r.N:ℝ)⁻¹ ≤ B.h)
    {m} (fee : Fee b c.deg B.h m (g.r.ell j - B.band.ell) (-g.r.ell j))
    (pred : ℝ → F g.A.L → Prop)
    (hp : ∀ (x : ℝ) (σ : g.K.Gal), σ ∈ c.colors hc →
      ∀ (V : Box), V.m ≤ b.W → keep g.r j x ≤ V →
      pred x (g.probes.shape V (c.act hc σ⁻¹)
        (fun i => E.auto (Spec.above σ⁻¹) (P i)) s)) :
    ∀ᶠ x in atTop, Cmps g (bandM b x) m (g.probes.shape B c P s) (pred x) := by
  filter_upwards [rotation B hc fee
    (g.law.cross hm hc hP hs (show 0 < tiny g.r by money only))] with x pool
  apply pool_comparisons _ pool
  rintro v ⟨hv,win,cmp⟩
  exact ⟨(turn_pos B v).le, _, hp x _ hv _ (by simpa using hm) (covers g.r j thick _ _ win), cmp⟩

/-- Each trial uses every bin window and returns near an actual trial. -/
lemma band_trial [Chebotarev] (P : Fin b.g → Pt)
    {xs} {t} (ht : t ∈ (g.r.initialFamily xs).trials g.r) :
    ∀ᶠ x in atTop,
      Cmps g (bandM b x) (pay g.r * g.r.v j 0)
        (g.old j t) (Nearby g j (moved g.r x P 0)) := by
  have tor : ∀ i, t.P i ∈ g.r.torList := (Family.mem_trials.mp ht).2
  have ok : g.PointsOK t.P := fun i => g.tor_ok (g.r.mem_torList.mp (tor i))
  have cross := g.law.cross (g.r.smallBox_m_le j (t.lo j)) g.sel_ok ok
    (slopes_small g j) (show 0 < tiny g.r by money only)
  filter_upwards [bin_rotation g.r j (g.r.smallBox j (t.lo j)) rfl g.sel_ok g.sel_deg cross] with x pool
  apply pool_comparisons _ pool
  rintro v ⟨hv,⟨bin,k,close⟩,cmp⟩
  refine ⟨(turn_pos _ v).le, _, ?_, cmp⟩
  have eq : g.sel.act g.sel_ok (frobeniusAt v.2)⁻¹ = g.sel :=
    act_match (c := g.tint) g.sel_ok _ hv
  rw [eq, Round.smallBox_shift]
  exact ⟨_,moved.bands_start _ (fun i => auto_tor g _ (tor i)) bin k,_,rfl,close⟩

variable [GeometryGap]

lemma shape_support (hs : 0 ≤ s) (u) (hu : 0 < u) :
    cut (g.probes.shape B c P s) u ≤ (g.probes.rep B c P).cut ⊤ := by
  rw [level g hs hu]
  exact cut_rep_le g (fun _ _ _ => trivial)

lemma band_aux [Chebotarev] [EstimatesGap] (hP : g.PointsOK P) :
    ∀ᶠ x in atTop, Aux g j (bandM b x) (moved g.r x P 0) := by
  have hm := ramp_mass g.r
  have hc := all_ok g
  have hs : (0 : Fin b.g → ℝ) ≤ 0 := le_rfl
  have thick : (g.r.N:ℝ)⁻¹ ≤ (ramp g.r).h := by
    change _ ≤ b.W * (g.r.N - 1:ℝ)
    money
  have cm : ∀ᶠ x in atTop, Cmps g (bandM b x) (1 - auxErr g.r)
      (g.probes.shape (ramp g.r) .all 0 0) (Full g j (moved g.r x P 0)) := by
    apply cover_cmps g j hm hc (zero_ok g) hs thick
    · rw [show Selector.all.deg = 1 from rfl, Nat.cast_one]
      exact ramp_fee ..
    · intro x σ _ V hV le
      simp only [Pi.zero_apply, map_zero]
      exact full_shape g j hP hV le hc (sub_all g) hs (fun _ => Nat.cast_nonneg _)
        (zero_ok g) (fun _ _ _ hn => absurd rfl hn)
  filter_upwards [eventually_ge_atTop 1, cm,
    cheap_eventually g j bandM_tendsto (shape_finite g hm hc (zero_ok g) hs)]
    with x hx cmp cheap
  refine ⟨_,cheap,cap g hs,?_,cmp⟩
  intro t ht
  have sm := slopes_small g j
  exact pair_disjoint (cap g sm) (cap g hs)
    (disjoint_ramp g j ((moved_good g _ _ hP).valid.trial ht) (hx.trans_eq (moved.center ht).symm))
    (shape_support g sm) (shape_support g hs)

lemma retained_test (p : ProbeGen E b)
    (hP : g.PointsOK P)
    (cmps : Cmps g (bandM b x) (pay g.r / p.w 0)
      (g.probes.eval p)
      (fun f => InCap 0 1 f ∧ retained g j p x P ≤ f)) :
    Test g (bandM b x) (p.w 0) (g.probes.eval p) (retained g j p x P) :=
  Or.inr ⟨le_trans (by money only) p.w_zero_one_le,
    shape_split g (keep_mass ..) g.sel_ok hP (slopes_nonneg p),
    cap g (slopes_nonneg p), cmps⟩

lemma digit_test (p : Nat.Primes) (hp : 2 < p.val) (large : logp p ≤ g.r.k)
    (x : ℝ) :
    let test : ProbeGen E b := .digit p hp
    Test g (bandM b x) (test.w 0) (g.probes.eval test)
      (retained g j test x 0) := by
  intro test
  let B := keep g.r j x
  let a := (b.W:ℝ) * B.band.lower
  have hB : B.h * logp p ≤ b.W := by
    change (g.r.N:ℝ)⁻¹ * _ ≤ _
    money only [large]
  obtain ⟨f,cap,le,eq⟩ := g.law.digit_compare p (g.unram_aux _ hp) B hB
  have ret := (retained_le g j test le_rfl (keep_mass g.r j x)
    (all_ok g) (sub_all g) (zero_ok g)).trans le
  have ap : 0 ≤ a := mul_nonneg (by positivity) B.band.lower_pos.le
  apply retained_test g j test (zero_ok g)
  refine ⟨({p} : Finset Nat.Primes).sigma (fun _ => Finset.univ), fun _ => a, ?_, ?_⟩
  · rw [Finset.sum_sigma, Finset.sum_singleton, ← Finset.sum_mul, g.K.sum_wt, one_mul]
    change bandM b x * (pay g.r / 1) ≤ b.W * exp (x - g.r.ell j)
    rw [sub_eq_add_neg, exp_add, ← mul_assoc, div_one]
    apply mul_le_mul_of_nonneg_left _ (bandM_pos x).le
    exact le_trans (by money only) (add_one_le_exp _)
  · intro v hv
    refine ⟨ap,f,⟨cap,ret⟩,?_⟩
    have hvp : v.1 = p := Finset.mem_singleton.mp (Finset.mem_sigma.mp hv).1
    rw [show g.probes.eval test = g.probes.digit p from rfl, eq v hvp, dist_self]
    exact mul_nonneg ap (by money only)

variable [Chebotarev]

lemma band_test (ready : Ready g.r.k g.Fx p) :
    g.A.h (g.probes.eval p) ≠ ⊤ ∧
    ∃ P, g.PointsOK P ∧
      ∀ᶠ x in atTop, Test g (bandM b x) (p.w 0)
        (g.probes.eval p) (retained g j p x P) := by
  cases p with
  | digit p hp =>
    refine ⟨?_, 0, zero_ok g, .of_forall (digit_test g j p hp ready.fits)⟩
    simp [Probes.eval, g.law.digit_height]
  | shape B c P s hm hP hs =>
    let test : ProbeGen E b := .shape B c P s hm hP hs
    obtain ⟨sub,height,width⟩ := ready.fits
    have hc : c.F ≤ g.K := sub.trans g.Fx_le
    have ok : g.PointsOK P := fun i => Defined.mono hc (hP i)
    let Q := fun i => E.auto (Spec.above c.g⁻¹) (P i)
    have hQ : g.PointsOK Q := fun i => Defined.mono hc (stable _ (hP i))
    have thick : (g.r.N:ℝ)⁻¹ ≤ B.h := by money only [height,B.pos]
    have pos : 0 < 1 - exp (-B.band.ell) :=
      sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr B.band.ell_pos))
    have fee : Fee b (Selector.tint c).deg B.h (pay g.r / test.w 0)
        (g.r.ell j - B.band.ell) (-g.r.ell j) :=
      test_fee g.r j B (by money only [pos,width]) (sel_pos _)
    refine ⟨shape_finite g (c := .tint c) hm hc ok hs, Q,hQ, ?_⟩
    refine Eventually.mono ?_ (fun x => retained_test g j test hQ)
    apply cover_cmps g j hm (c := .tint c) hc ok hs thick fee
    intro x σ hσ V hV le
    have eq : (fun i => E.auto (Spec.above σ⁻¹) (P i)) = Q :=
      funext fun i => point_match hc σ hσ (hP i)
    rw [act_match hc σ hσ, eq]
    exact ⟨cap g hs, retained_le g j test le hV (c := white c.F) hc
      (white_refine sub g.Fx_le) hQ⟩

def start (xs : Finset ℝ) (p : ProbeGen E b) :=
  layer g j 0 (g.r.initialFamily xs) (g.probes.eval p)

variable [EstimatesGap] {xs : Finset ℝ}

/-- Move all bands to one high region. -/
lemma band (hc : C ≤ g.r.k) (ready : Ready g.r.k g.Fx p)
    (hx : xs.card = g.r.count 0) :
    ∃ Y, State g j p 0 Y ∧ MoveOK g.r.k (p.w 0) (start g j xs p) Y := by
  obtain ⟨fin,P,hP,tests⟩ := band_test g j ready
  have before := g.initial_good hx
  have go : ∀ᶠ x in atTop,
      Hit g j 0 (bandM b x) (p.w 0)
        (g.r.initialFamily xs) (moved g.r x P 0)
        (g.probes.eval p) (retained g j p x P) := by
    filter_upwards [cheap_eventually g j bandM_tendsto fin,
      cheap_old_eventually g j bandM_tendsto before.valid,
      (eventually_all_finset _).mpr (fun t ht => band_trial g j P (xs := xs) ht),
      tests, band_aux g j hP] with x cheap cheapOld trials test aux
    have after_ := moved_good g x 0 hP
    refine ⟨bandM_pos x, before, after_, cheap, cheapOld, ?_,trials,test,aux⟩
    intro t ht
    apply ((g.est j).small_cost hc _ (after_.valid.trial ht)).trans
    exact WithTop.coe_le_coe.mpr
      (bandPremium j (moved_lo g j ht).2 (moved.sum_zero (free g) ht))
  obtain ⟨x,hit⟩ := go.exists
  exact ⟨_, ⟨x,P,hP,rfl⟩, hit.ok⟩

lemma play (hc : C ≤ g.r.k) (ready : Ready g.r.k g.Fx p)
    (hx : xs.card = g.r.count 0) :
    Path g.r.k p.w (start g j xs p) :=
  Path.of_steps (State g j p) (band g j hc ready hx)
    (fun i => point g j i hc ready) (last g j ready)

end

/-! ## Conclusion -/

public theorem reverseMain [GeometryGap] [EstimatesGap] [Chebotarev] : ReverseMain where
  run {E b C _} u g j xs exh hk hx := by
    intro J a low
    have high := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
    have paths (p : ProbeGen E b) :
        ∀ᶠ i in u, Path (g i).r.k p.w (start (g i) (j i) (xs i) p) := by
      filter_upwards [hx, ready_eventually exh high p,
        high.eventually (eventually_ge_atTop C)] with i hx ready hc
      exact play _ _ hc ready hx
    have rose (p : ProbeGen E b) :=
      path_limit high p.w_nonneg (path := paths p) (low := by
        intro z e he
        filter_upwards [low z e he, hx] with i hl hi
        rw [← sub_le_iff_le_add, Layer.mass]
        exact (le_div_iff₀'
          (layer_good _ _ ((g i).initial_good hi) _).pos).mpr hl)
    let test : ProbeGen E b := .digit ⟨3, Nat.prime_three⟩ (by decide)
    exact ⟨(rose test).1, fun p => (rose p).2⟩

end OAI.NumberTheory.BSD.C04.G.Move
