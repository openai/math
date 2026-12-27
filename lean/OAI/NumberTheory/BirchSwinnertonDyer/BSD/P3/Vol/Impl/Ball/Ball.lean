module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Gain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.Auto
import Mathlib.Topology.Algebra.Module.Cardinality


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

namespace Impl

variable {X : P.RAb} {U : P.C}

namespace Ball

variable (B : Gauge X)

/-! ### Ultralimit construction -/

def ultra : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] 0)

def test (t r : ℝ) : EReal :=
  (h (B.ball t) (B.ball r) : EReal) + -(h (B.ball 1) (B.ball r) : EReal)

def b (t : ℝ) : EReal :=
  (ultra.map (test B t)).lim

private theorem tendsto (t : ℝ) : Tendsto (test B t) ultra (𝓝 (b B t)) :=
  (ultra.map _).le_nhds_lim

theorem mono : Monotone (b B) := by
  intro t s h
  exact le_of_tendsto_of_tendsto' (tendsto B t) (tendsto B s) fun _ =>
    add_le_add (EReal.coe_ennreal_strictMono.monotone
      (h_mono_left (B.ball_mono h) _)) le_rfl

def bad : Set ℝ := {t | ¬ ContinuousAt (b B) t}

theorem countable : (bad B).Countable := (mono B).countable_not_continuousAt

def Good (t : ℝ) : Prop := 0 < t ∧ ContinuousAt (b B) t

variable {t s : ℝ}

theorem between {D : Set ℝ} (hD : D.Countable) (ht : 0 ≤ t) (hs : t < s) :
    ∃ u, t < u ∧ u < s ∧ Good B u ∧ u ∉ D := by
  obtain ⟨u, hu, h, h'⟩ := (((countable B).union hD).dense_compl ℝ).exists_between hs
  simp only [bad, Set.mem_compl_iff, Set.mem_union, _root_.Set.mem_ofPred_eq, not_or, not_not] at hu
  exact ⟨u, h, h', ⟨ht.trans_lt h, hu.1⟩, hu.2⟩

theorem exists_small (hs : 0 < s) : ∃ u, Good B u ∧ u < s := by
  obtain ⟨u, _, h, hu, -⟩ := between B Set.countable_empty le_rfl hs
  exact ⟨u, hu, h⟩

variable {B} (hB : B.IsLC)
include hB

theorem lower (t : ℝ) (hs : 0 < s) :
    b B t ≤ (h (B.ball t) (B.ball s) : EReal) + b B s := by
  refine le_of_tendsto_of_tendsto' (tendsto B t)
    ((EFin.enn.mpr (hB.h_ball t hs)).tendsto_add tendsto_const_nhds (tendsto B s)) fun r => ?_
  rw [test, test, ← add_assoc, ← EReal.coe_ennreal_add]
  exact add_le_add (EReal.coe_ennreal_strictMono.monotone (h_triangle ..)) le_rfl

private theorem norm_one : b B 1 = 0 := by
  refine tendsto_nhds_unique (tendsto B 1) (tendsto_const_nhds.congr' ?_)
  refine (Ultrafilter.of_le (𝓝[>] (0:ℝ))) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [test, ← (EFin.enn.mpr (hB.h_ball 1 hr)).real, ← EReal.coe_neg, ← EReal.coe_add]
  simp

theorem finite (ht : 0 < t) : EFin (b B t) := by
  have h1 : EFin (b B 1) := norm_one hB ▸ EFin.zero
  refine ⟨(EReal.add_ne_bot_iff.mp (ne_bot_of_le_ne_bot h1.1 (lower hB 1 ht))).2,
    ne_top_of_le_ne_top ?_ (lower hB t zero_lt_one)⟩
  exact ((EFin.enn.mpr (hB.h_ball _ zero_lt_one)).add h1).2

private theorem upper_lt (ht : 0 < t) {u : ℝ} (hu : 0 < u) (hus : u < s) :
    (h (B.ball t) (B.ball s) : EReal) + b B u ≤ b B (t+s) := by
  refine le_of_tendsto_of_tendsto
    ((EFin.enn.mpr (hB.h_ball t (hu.trans hus))).tendsto_add tendsto_const_nhds
      (tendsto B u)) (tendsto B (t+s)) ?_
  refine (Ultrafilter.of_le (𝓝[>] (0:ℝ))) ?_
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr hus)] with r hr
  rw [test, test, ← add_assoc, ← EReal.coe_ennreal_add]
  refine add_le_add (EReal.coe_ennreal_strictMono.monotone ?_) le_rfl
  have hl : B.ball r - B.ball u ≤ B.ball s := by
    rw [sub_eq_add_neg, B.neg_ball]
    exact (B.add_ball hr.1.le hu.le).trans (B.ball_mono (le_sub_iff_add_le.mp hr.2))
  refine (add_le_add (h_anti_right _ hl) le_rfl).trans ((h_shear ..).trans ?_)
  exact h_mono_left ((B.add_ball ht.le hu.le).trans
    (B.ball_mono (add_le_add le_rfl hus.le))) _

theorem upper (ht : 0 < t) (hs : Good B s) :
    (h (B.ball t) (B.ball s) : EReal) + b B s ≤ b B (t+s) := by
  refine le_of_tendsto ((EFin.enn.mpr (hB.h_ball t hs.1)).tendsto_add tendsto_const_nhds
    (hs.2.tendsto.mono_left (show 𝓝[<] s ≤ _ from nhdsWithin_le_nhds))) ?_
  filter_upwards [Ioo_mem_nhdsLT hs.1] with u hu
  exact upper_lt hB ht hu.1 hu.2

omit hB
variable (B)

/-! ### Provisional gains and limit through continuity radii -/

def G : Score X := Score.infScore B (b B) (bad B)

theorem val_le_iff (x : X U) (a : EReal) :
    a ≤ (G B).val x ↔
    ∀ t, Good B t → a ≤ ((B.ball t).cost x : EReal) + b B t := by
  simp [G, Score.val_infScore, bad, Good]

variable {B}

theorem val_le (x : X U) (ht : Good B t) :
    (G B).val x ≤ ((B.ball t).cost x : EReal) + b B t :=
  (val_le_iff ..).mp le_rfl _ ht

theorem val_le_b (ht : Good B t) {x : X U} (hx : B.ball t x) : (G B).val x ≤ b B t := by
  simpa [Part.cost_eq_zero hx] using val_le x ht

theorem val_neg (B : Gauge X) (x : X U) : (G B).val (-x) = (G B).val x :=
  Score.infScore_neg ..

include hB

theorem val_ne_top (x : X U) : (G B).val x ≠ ⊤ := by
  obtain ⟨t, ht, -⟩ := exists_small B zero_lt_one
  exact ne_top_of_le_ne_top
    ((EFin.enn.mpr (hB.positive ht.1 x)).add (finite hB ht.1)).2 (val_le x ht)

theorem val_lim {r : ℕ → ℝ} (hr : ∀ n, Good B (r n)) (hr0 : Tendsto r atTop (𝓝 0))
    (x : X U) : Tendsto (fun n => ((B.ball (r n)).cost x : EReal) + b B (r n))
    atTop (𝓝 ((G B).val x)) := by
  refine tendsto_order.mpr
    ⟨fun _ ha => .of_forall fun _ => ha.trans_le (val_le _ (hr _)), ?_⟩
  intro a ha
  rw [gt_iff_lt, ← not_le, val_le_iff] at ha
  push Not at ha
  obtain ⟨t, ht, ha⟩ := ha
  have hrt : Tendsto (fun n => t + r n) atTop (𝓝 t) := by simpa using hr0.const_add t
  filter_upwards [((EFin.enn.mpr (hB.positive ht.1 x)).tendsto_add tendsto_const_nhds
    (ht.2.tendsto.comp hrt)).eventually (gt_mem_nhds ha)] with n hn
  refine lt_of_le_of_lt ?_ hn
  refine (add_le_add (EReal.coe_ennreal_strictMono.monotone
    (Part.cost_triangle x (B.ball t) _)) le_rfl).trans ?_
  rw [EReal.coe_ennreal_add, add_assoc]
  exact add_le_add le_rfl (upper hB ht.1 (hr n))

omit hB

theorem good_seq (B : Gauge X) {D : Set ℝ} (hD : D.Countable) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ n, Good B (r n)) ∧ ∀ n, r n ∉ D := by
  choose r hr hr' hg h using fun n : ℕ => between B hD le_rfl
    (by positivity : 0 < 1/(n+1:ℝ))
  exact ⟨r, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hr n).le)
    (fun n => (hr' n).le), hg, h⟩

/-! ### Realizing continuity balls

At a continuity radius t, target any gain lower bound a strictly
less than b(t). Choose a much smaller continuity radius s and a
section in the (t-3s)-ball such that

a ≤ c(x : B_s) + a',    a' < b(s).

Continue with s and a'. This version uses slack in the target gains
instead of separately keeping track of summable errors.
-/

private structure State (B : Gauge X) where
  t : ℝ
  good : Good B t
  a : EReal
  lt : a < b B t

private def Step (i j : State B) : Prop :=
  3 * j.t ≤ i.t ∧
  ∃ U, ∃ x : X U, B.ball (i.t - 3*j.t) x ∧
    i.a ≤ ((B.ball j.t).cost x : EReal) + j.a

include hB

private theorem exists_step (i : State B) : ∃ j, Step i j := by
  obtain ⟨u, ⟨hu, hu'⟩, hu''⟩ :=
    ((show ∀ᶠ u in 𝓝[<] i.t, 0 < u ∧ u < i.t from Ioo_mem_nhdsLT i.good.1).and
      ((i.good.2.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds i.lt))).exists
  obtain ⟨s, hs, hs'⟩ := exists_small B (by linarith : 0 < (i.t - u)/3)
  have h : ∃ U, ∃ x : X U, B.ball u x ∧ i.a < ((B.ball s).cost x : EReal) + b B s := by
    by_contra! h
    exact (hu''.trans_le (lower hB u hs.1)).not_ge (e_h_add_le h)
  obtain ⟨U, x, hx, hx'⟩ := h
  have h : ∃ a < b B s, i.a ≤ ((B.ball s).cost x : EReal) + a := by
    by_contra! h
    refine hx'.not_ge (EReal.add_le_of_forall_lt (fun _ hv _ hw => ?_))
    exact (add_le_add hv.le le_rfl).trans (h _ hw).le
  obtain ⟨a, ha, ha'⟩ := h
  change 0 < u at hu
  change u < i.t at hu'
  exact ⟨⟨s, hs, a, ha⟩, show 3*s ≤ i.t by linarith, U, x,
    B.mono_mem (by change _ ≤ i.t - 3*s; linarith) hx, ha'⟩

omit hB

private theorem radius_bound {t : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (hd : ∀ n, 3*t (n+1) ≤ t n) :
    Summable t ∧ Summable (fun n => t n - 3*t (n+1)) ∧
      ∀ n, (∑' k, (t (k+n) - 3*t (k+n+1))) < t n - t (n+1) := by
  have hs : Summable t := by
    refine summable_of_ratio_norm_eventually_le (by norm_num : (1/3:ℝ) < 1)
      (.of_forall fun n => ?_)
    simpa [Real.norm_of_nonneg (ht _).le] using (show t (n+1) ≤ 1/3 * t n by linarith [hd n])
  refine ⟨hs, hs.sub (((summable_nat_add_iff _).mpr hs).mul_left _), fun n => ?_⟩
  let s (k : ℕ) := t (k+n)
  have hs₀ : Summable s := (summable_nat_add_iff _).mpr hs
  have hs₁ : Summable (s <| · + 1) := (summable_nat_add_iff _).mpr hs₀
  have h : s 1 ≤ ∑' k, s (k+1) := hs₁.le_tsum 0 (fun _ _ => (ht _).le)
  simp only [add_right_comm _ n 1]
  change (∑' k, (s k - 3*s (k+1))) < _
  rw [hs₀.tsum_sub (hs₁.mul_left _), tsum_mul_left, hs₀.tsum_eq_zero_add,
      show s 0 = t n by simp [s]]
  rw [show s 1 = t (n+1) by simp [s, add_comm]] at h
  linarith [ht (n+1)]

private theorem lower_digit {V W : P.C} (x : X U) (y : X V)
    (e : W ≅ P.k.prod V U)
    (hs : 0 < s) (hst : s ≤ t)
    (hy : B.ball (t-s) y) :
    (B.ball t).cost x + (B.ball s).cost y ≤
      (B.ball s).cost (X.res (e.hom ≫ P.k.fst) y + X.res (e.hom ≫ P.k.snd) x) := by
  refine le_cost fun a ha => le_trans (add_le_add (cost_le _ ?_) le_rfl)
    (loss_add' _ y x e a ha)
  simpa [add_comm] using B.sub_mem hs.le (sub_nonneg.mpr hst) ha
    ((B.ball _).res (a ≫ e.hom ≫ P.k.fst) hy)

include hB

private theorem realize [P.Saturated] (i : ℕ → State B)
    (hi : ∀ n, Step (i n) (i (n+1))) :
    (i 0).a ≤ (G B).volume (B.ball (i 0).t) := by
  let r n := (i n).t
  have rp (n) : 0 < r n := (i n).good.1
  have rd (n) : 3*r (n+1) ≤ r n := (hi n).1
  have ra : Antitone r :=
    antitone_nat_of_succ_le fun n => by linarith [rd n, rp (n+1)]
  choose U x hx hx' using fun n => (hi n).2
  obtain ⟨hs, hs', bound⟩ := radius_bound rp rd
  obtain ⟨T, e, y, recurs, hy⟩ :=
    combine_tails B x (fun n => sub_nonneg.mpr (rd n)) hs' hx
  refine le_trans ?_ ((G B).val_le (B.mono_mem (sub_le_self _ (rp _).le) (hy 0 _ (bound 0))))
  have hlim := val_lim hB (r := r) (fun n => (i n).good) hs.tendsto_atTop_zero (y 0)
  refine ge_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr hlim) (.of_forall fun n => ?_)
  suffices ∀ k ≤ n, (i k).a ≤ ((B.ball (r (n+1))).cost (y k) : EReal) + b B (r (n+1))
    from this 0 (Nat.zero_le _)
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [recurs]
    exact (hx' _).trans (add_le_add (EReal.coe_ennreal_strictMono.monotone
      (cost_add_right ..)) (i _).lt.le)
  | of_succ k hk ih =>
    rw [recurs]
    refine (hx' _).trans ((add_le_add le_rfl ih).trans ?_)
    rw [← add_assoc, ← EReal.coe_ennreal_add]
    refine add_le_add (EReal.coe_ennreal_strictMono.monotone ?_) le_rfl
    exact lower_digit _ _ _ (rp _) (ra (show k+1 ≤ n+1 by omega)) (B.mono_mem
      (sub_le_sub_left (ra (show k+1+1 ≤ n+1 by omega)) _) (hy _ _ (bound (k+1))))

variable [P.Saturated]

theorem volume_eq (ht : Good B t) : (G B).volume (B.ball t) = b B t := by
  refine le_antisymm ((G B).volume_le_iff.mpr fun _ _ => val_le_b ht) ?_
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  choose next hn using exists_step hB
  let i : ℕ → State B := Nat.rec ⟨t, ht, a, ha'⟩ (fun _ => next)
  exact ha.not_ge (realize hB i (fun n => hn (i n)))

theorem volume_ball (ht : 0 < t) : EFin ((G B).volume (B.ball t)) := by
  obtain ⟨s, hs, hs'⟩ := exists_small B ht
  obtain ⟨u, hu', -, hu, -⟩ := between B Set.countable_empty ht.le (lt_add_one t)
  have L := (G B).volume_mono (B.ball_mono hs'.le)
  have R := (G B).volume_mono (B.ball_mono hu'.le)
  rw [volume_eq hB hs] at L
  rw [volume_eq hB hu] at R
  exact ⟨ne_bot_of_le_ne_bot (finite hB hs.1).1 L, ne_top_of_le_ne_top (finite hB hu.1).2 R⟩

theorem gainOff_eq (x : X U) {D : Set ℝ} (hD : D.Countable) :
    gainOff B (G B).volume x D = (G B).val x := by
  obtain ⟨r, hr0, hr, hr'⟩ := good_seq B hD
  refine le_antisymm (ge_of_tendsto (val_lim hB hr hr0 x) (.of_forall fun n => ?_))
    (le_iInf fun s => le_iInf fun hs => le_iInf fun _ => (G B).restrict (hB.positive hs x))
  exact iInf_le_of_le (r n) (iInf_le_of_le (hr n).1 (iInf_le_of_le (hr' n)
    (by rw [volume_eq hB (hr n)])))

end Ball
end Impl
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
