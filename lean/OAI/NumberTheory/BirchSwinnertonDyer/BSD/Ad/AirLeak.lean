module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Air
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Leak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Congr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place.Jacobians
import OAI.NumberTheory.BirchSwinnertonDyer.Loose

/-!
# Leakage on active systems

We need only square admitted operators. The passage through spectators is
just by tensor invariance. Also record a general scalar lifting principle,
also used for tails.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.World
open _root_.Filter Filter Topology H.Row H2

variable {S : World} {A B C : Slot} [Live A] [Live B] [Live C]

theorem Space.Rep.air_dist {x y : S.Air A} {w : S.Layout} {a b : w.Shot A}
    (ha : x.val.Rep w a) (hb : y.val.Rep w b) :
    Tendsto (fun n => S.μ * dist (a n) (b n)) deep (𝓝 (dist x y)) :=
  ha.dist_lim hb

theorem air_zero_rep (w : S.Layout) :
    (0 : S.Air A).val.Rep w (fun n => (0 : Core S.e A) ⊗ₛ w.seat n) := air_rep ..

namespace Air

/-- A scalar observable on payloads, allowing spectator slots. -/
abbrev Meter (S : World) (A : Slot) [Live A] :=
  ∀ {T : Slot} [Live T], Core S.e (A*T) → Core S.e (A*T) → ℝ

structure Reads (F : Meter S A) : Prop where
  perm {T U : Slot} [Live T] [Live U] (p : Reindex T U) (x y : Core S.e (A*T)) :
    F ((Reindex.refl A).mul p ◂ₛ x) ((Reindex.refl A).mul p ◂ₛ y) = F x y
  pad {T U : Slot} [Live T] [Live U] (x y : Core S.e (A*T)) (z : Core S.e U) :
    F ((.assoc A T U) ◂ₛ (x ⊗ₛ z)) ((.assoc A T U) ◂ₛ (y ⊗ₛ z)) = F x y
  base : ∃ r : ℝ, ∀ {T : Slot} [Live T] (z : Core S.e T),
    F ((0 : Core S.e A) ⊗ₛ z) ((0 : Core S.e A) ⊗ₛ z) = r
  lip {T : Slot} [Live T] (x y x' y' : Core S.e (A*T)) :
    |F x y - F x' y'| ≤ dist x x' + dist y y'

def AtReading (F : Meter S A) (x y : S.Air A) (r : ℝ) : Prop :=
  ∀ (w : S.Layout) (a b : w.Shot A), x.val.Rep w a → y.val.Rep w b →
    Tendsto (fun n => S.μ * F (a n) (b n)) deep (𝓝 r)

def reading (F : Meter S A) (x y : S.Air A) : ℝ :=
  Classical.epsilon (AtReading F x y)

variable {F : Meter S A}

private lemma Reads.bound (h : Reads F) (x y x' y' : Core S.e (A*B)) :
    dist (S.μ * F x y) (S.μ * F x' y') ≤ S.μ * dist x x' + S.μ * dist y y' := by
  rw [Real.dist_eq, ←mul_sub, abs_mul, abs_of_pos S.μ_pos, ←mul_add]
  exact mul_le_mul_of_nonneg_left (h.lip ..) S.μ_pos.le

private lemma Reads.cluster (h : Reads F) {x y : S.Air A} {w : S.Layout} {a b : w.Shot A}
    (ha : x.val.Rep w a) (hb : y.val.Rep w b) :
    ∃ r, Tendsto (fun n => S.μ * F (a n) (b n)) deep (𝓝 r) := by
  obtain ⟨r,hr⟩ := h.base
  have t := (ha.air_dist (air_zero_rep w)).add (hb.air_dist (air_zero_rep w))
  obtain ⟨d,hd⟩ := exists_gt (dist x 0 + dist y 0)
  have e : (deep.map (fun n => S.μ * F (a n) (b n))).toFilter ≤
      𝓟 (Metric.closedBall (S.μ * r) d) := by
    apply le_principal_iff.mpr
    change ∀ᶠ n in deep, dist (S.μ * F (a n) (b n)) (S.μ * r) ≤ d
    filter_upwards [t.eventually_le_const hd] with n hn
    rw [←hr (w.seat n)]
    exact (h.bound ..).trans hn
  obtain ⟨v,_,hv⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds _ e
  exact ⟨v,hv⟩

private lemma Reads.exists_reading (h : Reads F) (x y : S.Air A) :
    ∃ r, AtReading F x y r := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  obtain ⟨r,hr⟩ := h.cluster ha hb
  refine ⟨r,fun v a' b' ha' hb' => hr.congr_dist ?_⟩
  have t := ((ha.pad v).air_dist (ha'.pad' w)).add ((hb.pad v).air_dist (hb'.pad' w))
  rw [dist_self, dist_self, add_zero] at t
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) t
  have e := h.bound (w.pad v a n) (w.pad v b n) (w.pad' v a' n) (w.pad' v b' n)
  have eq : F (w.pad v a n) (w.pad v b n) = F (a n) (b n) := h.pad ..
  have eq' : F (w.pad' v a' n) (w.pad' v b' n) = F (a' n) (b' n) :=
    (h.perm _ (v.pad w a' n) (v.pad w b' n)).trans (h.pad ..)
  rwa [eq,eq'] at e

lemma Reads.limit (h : Reads F) {x y : S.Air A} {w : S.Layout} {a b : w.Shot A}
    (ha : x.val.Rep w a) (hb : y.val.Rep w b) :
    Tendsto (fun n => S.μ * F (a n) (b n)) deep (𝓝 (reading F x y)) :=
  Classical.epsilon_spec (h.exists_reading x y) w _ _ ha hb

/-! ## Leakage -/

open Cloud

private def leakMeter (f : Op A A) : Meter S A :=
  fun x y => x.val.leak (f ⍟ 1) y.val

/-- Leakage on active slots, D units. -/
def leak (x : S.Air A) (f : Op A A) (y : S.Air A) : ℝ :=
  reading (leakMeter f) x y

variable {f g : Op A A} {x y : S.Air A}

private lemma gap_le (x y : Core S.e A) : gap x.val y.val ≤ dist x y := by
  simpa using gap_le_dist x.val y.val

private lemma sub_le (hf : S.e.Admits f) (x y x' y' : Core S.e A) :
    x.val.leak f y.val - x'.val.leak f y'.val ≤ dist x x' + dist y y' := by
  have h := Cloud.leak_lip hf x.val x'.val y.val y'.val
  rw [Place.ratio_self, one_mul] at h
  rw [dist_comm y]
  linarith only [h,gap_le x x',gap_le y' y]

private lemma leakReads (hf : S.e.Admits f) : Reads (S:=S) (leakMeter f) where
  perm p x y := by
    simp only [leakMeter, Core.val_perm]
    refine (Matches.perm ..).leak (Matches.perm ..) (hf.kron .one) ?_
    simp [Mat.kron_mm]
  pad x y z := by
    simp only [leakMeter, Core.val_perm, Core.val_ten]
    refine ((Matches.perm ..).leak (Matches.perm ..)
      ((hf.kron .one).kron .one) ?_).trans (leak_ten (hf.kron .one) ..)
    simp [Reindex.assoc_nat]
  base := ⟨Cloud.leak (0 : Cloud S.e A) f 0, fun _ => by
    simp only [leakMeter, Core.val_ten]
    exact leak_ten hf ..⟩
  lip x y x' y' := by
    apply abs_sub_le_iff.mpr
    refine ⟨sub_le (hf.kron .one) .., ?_⟩
    rw [dist_comm x, dist_comm y]
    exact sub_le (hf.kron .one) ..

lemma leak_lim (hf : S.e.Admits f) {w : S.Layout} {a b : w.Shot A}
    (ha : x.val.Rep w a) (hb : y.val.Rep w b) :
    Tendsto (fun n => S.μ * (a n).val.leak (f ⍟ 1) (b n).val)
      deep (𝓝 (x.leak f y)) :=
  (leakReads hf).limit ha hb

lemma leak_core (hf : S.e.Admits f) (a b : Core S.e A) :
    (S.air a).leak f (S.air b) = S.μ * a.val.leak f b.val := by
  apply tendsto_nhds_unique (leak_lim hf (air_rep a default) (air_rep b _))
  simp [leak_ten hf]

lemma leak_nonneg (hf : S.e.Admits f) (x y : S.Air A) : 0 ≤ x.leak f y := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  exact ge_of_tendsto' (leak_lim hf ha hb) fun n =>
    mul_nonneg S.μ_pos.le (Cloud.leak_nonneg (hf.kron .one) ..)

lemma leak_mm (hf : S.e.Admits f) (hg : S.e.Admits g) (x y z : S.Air A) :
    x.leak (g ◆ f) z ≤ x.leak f y + y.leak g z := by
  obtain ⟨w,a,b,c,ha,hb,hc⟩ := x.val.common₃ y.val z.val
  refine le_of_tendsto_of_tendsto' (leak_lim (hg.mm hf) ha hc)
    ((leak_lim hf ha hb).add (leak_lim hg hb hc)) fun n => ?_
  rw [←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ S.μ_pos.le
  simpa [Mat.kron_mm] using Cloud.leak_mm (hf.kron .one) (hg.kron .one)
    (a n).val (b n).val (c n).val

lemma leak_one_le (x y : S.Air A) : x.leak 1 y ≤ dist x y := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  refine le_of_tendsto_of_tendsto' (leak_lim .one ha hb) (ha.air_dist hb) fun n => ?_
  refine mul_le_mul_of_nonneg_left ?_ S.μ_pos.le
  simpa using gap_le (a n) (b n)

@[simp] lemma leak_one_self (x : S.Air A) : x.leak 1 x = 0 :=
  le_antisymm ((leak_one_le ..).trans_eq (dist_self _)) (leak_nonneg .one ..)

lemma leak_add (hf : S.e.Admits f) (hg : S.e.Admits g) (x y : S.Air A) :
    x.leak (f + g) y ≤ x.leak f y + x.leak g y := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  refine le_of_tendsto_of_tendsto' (leak_lim (hf.add hg) ha hb)
    ((leak_lim hf ha hb).add (leak_lim hg ha hb)) fun n => ?_
  rw [←mul_add, Mat.add_kron]
  exact mul_le_mul_of_nonneg_left (Cloud.leak_add (hf.kron .one) (hg.kron .one) ..) S.μ_pos.le

private lemma leak_nonpos (hf : S.e.Admits f) (h : ∀ᶠ i in S.e.u, f i = 0) (x y : S.Air A) :
    x.leak f y ≤ 0 := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  refine le_of_tendsto' (leak_lim hf ha hb) fun n => ?_
  rw [((FreeArrow.of_eventually hf.peers h).kron_one _ _).no_leak,mul_zero]

private lemma leak_mono (hf : S.e.Admits f) (hg : S.e.Admits g)
    (h : ∀ᶠ i in S.e.u, f i = g i) (x y : S.Air A) : x.leak f y ≤ x.leak g y := by
  have hm := hf.add hg.neg
  have he : ∀ᶠ i in S.e.u, (f + -g) i = 0 := h.mono fun i hi => by simp [hi]
  simpa using (leak_add hm hg x y).trans (add_le_add (leak_nonpos hm he x y) le_rfl)

lemma leak_congr (hf : S.e.Admits f) (hg : S.e.Admits g)
    (h : ∀ᶠ i in S.e.u, f i = g i) (x y : S.Air A) : x.leak f y = x.leak g y :=
  le_antisymm (leak_mono hf hg h ..) (leak_mono hg hf (h.mono fun _ => Eq.symm) ..)

lemma leak_perm (p : Reindex A A) (x y : S.Air A) :
    x.leak (p.mat ℂ) y ≤ dist (p ◂ₛ x) y := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  have t := Space.Rep.air_dist (x:=p ◂ₛ x) (ha.perm p) hb
  refine le_of_tendsto_of_tendsto' (leak_lim (Env.Ready.perm p).admits ha hb) t fun n => ?_
  refine mul_le_mul_of_nonneg_left ?_ S.μ_pos.le
  have u := Env.Ready.perm (e:=S.e) (p.mul (.refl (w.slot n)))
  have v := gap_le (p.mul (.refl (w.slot n)) ◂ₛ a n) (b n)
  rw [Core.val_perm, Cloud.perm, ←leak_act u] at v
  simpa using v

end Air
end BSD.Ad.World

/-! ## Bounds for modest gates -/

namespace BSD.Ad

open _root_.Filter Filter Topology H.Row H2

variable {e : Env} {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]
variable {p q : ℝ}

namespace Gate

structure Modest (g : Gate e A B) (p : ℝ) : Prop where
  cost : e.Cost g.mat p
  back : e.Cost g.symm.mat p

namespace Modest

variable {g : Gate e A B}

lemma mono (h : g.Modest p) (hp : p ≤ q) : g.Modest q :=
  ⟨h.cost.mono hp,h.back.mono hp⟩

lemma symm (h : g.Modest p) : g.symm.Modest p := ⟨h.back,h.cost⟩

lemma refl : (refl (e:=e) A).Modest 0 := ⟨.one,.one⟩

lemma trans (h : g.Modest p) {f : Gate e B C} (k : f.Modest q) :
    (g.trans f).Modest (p+q) :=
  ⟨(k.cost.mm h.cost).mono (add_comm _ _).le,h.back.mm k.back⟩

lemma kron (h : g.Modest p) {f : Gate e C D} (k : f.Modest q) :
    (g.kron f).Modest (p+q) :=
  ⟨h.cost.kron k.cost,h.back.kron k.back⟩

lemma perm (r : Reindex A B) : (perm (e:=e) r).Modest 0 :=
  ⟨.perm r, .perm r.symm⟩

lemma pad (h : g.Modest p) : (g.kron (.refl C)).Modest p := by simpa using h.kron refl

open Cloud

lemma act_zero_upper (h : g.Modest p) : act (e:=e) g.change 0 ≤ shift p 0 :=
  (carry_act_iff g.ready).mp (Carry.cost g.ready.admits.peers h.cost)

lemma act_zero_lower (h : g.Modest p) : shift (-p) 0 ≤ act (e:=e) g.change 0 := by
  have H : act (e:=e) g.change.symm 0 ≤ shift p 0 := h.symm.act_zero_upper
  replace H := (act_le g.ready).mpr H
  rw [act_act_symm g.ready,act_shift g.ready] at H
  exact le_shift_iff.mp H

lemma drift (h : g.Modest p) : |e.drift g.change| ≤ p := by
  rw [abs_le]
  constructor
  · simpa [vol_act g.ready] using vol_mono h.act_zero_lower
  · simpa [vol_act g.ready] using vol_mono h.act_zero_upper

lemma nonneg (h : g.Modest p) : 0 ≤ p := (abs_nonneg _).trans h.drift

lemma dist_cloud (h : g.Modest p) : dist (act (e:=e) g.change 0) 0 ≤ p := by
  have t := dist_sq_add_of_le h.act_zero_lower h.act_zero_upper
  rw [dist_shift_line, dist_comm (shift _ _),dist_sq_shift_right,
    dist_sq_shift_right] at t
  simp only [mass_eq,Real.sqrt_one,mul_one,sq_abs] at t
  exact le_of_sq_le_sq (by linarith only [t]) h.nonneg

lemma dist_core (h : g.Modest p) : dist ((0 : Core e A).act g) 0 ≤ p := by
  have t := core_lipschitz.dist_le_mul (act (e:=e) g.change 0) (0 : Core e B).val
  rw [core_val, Core.val_zero,NNReal.coe_one,one_mul] at t
  exact t.trans h.dist_cloud

lemma gap_core (h : g.Modest p) (x : Core e A) (y : Core e B) :
    gap (x.act g).val y.val ≤ x.val.leak g.mat y.val + p := by
  rw [Core.val_act,Gate.mat,leak_act g.ready, add_comm]
  refine (gap_triangle _ (x.val.act g.change) _).trans (add_le_add ?_ le_rfl)
  exact (gap_le_dist ..).trans (by simpa [dist_shift_self] using h.drift)

variable {S : World}

lemma dist_air {g : Gate S.e A B} (h : g.Modest p) :
    dist ((0 : S.Air A).act g) 0 ≤ S.μ * p := by
  rw [←World.air_zero, ← World.air_zero (S:=S) (A:=B), ←World.air_act, World.dist_air]
  exact mul_le_mul_of_nonneg_left h.dist_core S.μ_pos.le

lemma leak_air {g : Gate S.e A A} (h : g.Modest p) (x y : S.Air A) :
    (x.act g).leak 1 y ≤ x.leak g.mat y + S.μ * p := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  have hx : (x.act g).val.Rep w (fun n => (a n).act (g.kron (.refl _))) :=
    ha.act _
  refine le_of_tendsto_of_tendsto' (World.Air.leak_lim .one hx hb)
    ((World.Air.leak_lim (f:=g.mat) g.ready.admits ha hb).add_const (S.μ*p)) fun n => ?_
  rw [←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ S.μ_pos.le
  simpa using h.pad.gap_core (a n) (b n)

end Modest
end Gate
end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer
