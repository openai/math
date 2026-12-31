module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Maximum estimates and high regularity restoration

Consequences of the slab estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

open scoped Accelerate FastAdditive

set_option autoImplicit false

public section
noncomputable section

open scoped Price VDom

open Wave Set

variable {ι : Type}
local notation "Zone" => (Set (X 4))

variable [Fintype ι]
  {j k : ℕ}

/-! ### The supremum argument on a past half-axis -/

lemma shift_cost {γ G s t W : ℝ} (hg : |γ| ≤ G) (h : |s-t| ≤ W) :
    Real.exp (γ*s) ≤ Real.exp (G*W) * Real.exp (γ*t) := by
  rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, ← mul_sub]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul hg h (abs_nonneg _) ((abs_nonneg _).trans hg))

lemma shift_dom {γ s t : ℋ ℝ} (hg : ordinary.Dom γ 1)
    (h : ordinary.Dom (s-t) 1) :
    ordinary.Dom (Real.exp (γ*s)) (Real.exp (γ*t)) := by
  obtain ⟨g, hg⟩ := hg
  obtain ⟨w, hw⟩ := h
  refine ⟨Real.exp (g*w), ?_⟩
  evt [hg, hw]
  simpa only [Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_pos (Real.exp_pos _)] using
    shift_cost (γ := γ) (G := g) (s := s) (t := t) (W := w)
      (by simpa using hg) (by simpa using hw)

-- Turn pointwise domination on a set of times into an internal bound
-- valid on the whole set, allowing exponential weight.

lemma sup_exp {K : Scale} {γ : ℋ ℝ} {b : ℝ} {I : ℋ (Set ℝ)}
    {p : ℋ (ℝ → ℝ)}
    (h : ∀ t : ℋ ℝ, Ev (t ∈ I) → K.g.Dom (p t) (Real.exp (γ*t) * K.val ^ b)) :
    ∃ R : ℋ ℝ, K.Bd b R ∧
      Ev (0 < R ∧ ∀ t ∈ I, p t ≤ Real.exp (γ*t) * R) := by
  obtain ⟨c, hc, hb⟩ := Gauge.Dom.uniform (p := (· ∈ I)) (x := p)
    (a := fun t => Real.exp (γ*t) * K.val ^ b) h
  refine ⟨c * K.val ^ b, by vdom [hc], ?_⟩
  evt [hb]
  have hp := Real.rpow_pos_of_pos K.pos b
  refine ⟨mul_pos (zero_lt_one.trans_le hb.1) hp, fun t ht => ?_⟩
  refine (le_abs_self _).trans ((hb.2 t ht).trans (le_of_eq ?_))
  rw [abs_of_pos (by positivity), mul_left_comm]

@[expose] def PastFinite (T γ : ℝ) (u : ℝ → ℝ) :=
  ∃ B, ∀ t ≤ T, u t ≤ B * Real.exp (γ*t)

section
variable [DecidableEq ι]
  {D : ℋ Zone} {A : ℋ (LinearEq ι)} {γ : ℋ ℝ}

/-- Maximum principle on a whole past, with one sample point on the right.

End a fixed-length slab at a half-peak p of the weighted energy.
By choice of length the initial term pays at most half this energy;
therefore some cost on this slab also pays at least half (up to constants).
The weight is comparable throughout the slab. -/
lemma maximum (hs : Stable D A j γ) :
    ∃ C > (0 : ℝ), Ev (
      ∀ (T : ℝ) (u f : Field ι), Solves (past D T) A u f →
      PastFinite T γ (y D j u) →
      ∃ r ≤ T, ∀ t ≤ T, y D j u t * Real.exp (γ*r) ≤
        C * cost D A j u f r * Real.exp (γ*t)) := by
  obtain ⟨W, ⟨C, hC, hl⟩, hw⟩ := ((hs.long (by norm_num : (0 : ℝ) < 1/4)).and
    (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨G, hg⟩ := hs.gamma
  refine ⟨4 * C * Real.exp (G*W), by positivity, ?_⟩
  evt [hl, hg]
  have hg : |γ| ≤ G := by simpa using hg
  rintro T u f hu ⟨B, hb⟩
  obtain ⟨p, hp, near⟩ := peak (I := Iic T) nonempty_Iic
    (u := fun t => y D j u t / Real.exp (γ*t))
    (fun _ => div_nonneg y_nn (Real.exp_pos _).le)
    ⟨B, fun t ht => (div_le_iff₀ (Real.exp_pos _)).mpr (hb t ht)⟩
  have cross (t) (ht : t ≤ T) :
      y D j u t * Real.exp (γ*p) ≤ 2 * y D j u p * Real.exp (γ*t) := by
    have h := near t ht
    rw [← mul_div_assoc] at h
    exact (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).mp h
  obtain ⟨r, hr, est⟩ := hl T u f hu (p-W) p hp (sub_sub_cancel ..)
  have gain := cross (p-W) ((sub_le_self _ hw.le).trans hp)
  rw [show γ*p = γ*W + γ*(p-W) by ring, Real.exp_add, ← mul_assoc] at gain
  have gain := le_of_mul_le_mul_right gain (Real.exp_pos _)
  have money : y D j u p ≤ 2*C*cost D A j u f r := by
    linear_combination 2*est + gain/2
  refine ⟨r, hr.2.trans hp, fun t ht => ?_⟩
  have slack := shift_cost hg (show |r-p| ≤ W by price only [hr.1, hr.2])
  have : 0 ≤ y D j u t := y_nn
  linear_combination
    (y D j u t)*slack + (Real.exp (G*W))*(cross t ht) +
    (Real.exp (G*W)*Real.exp (γ*t)*2)*money
end

section
variable [DecidableEq ι]
  {D : ℋ Zone} {A : ℋ (LinearEq ι)} {γ : ℋ ℝ}
  {T V : ℋ ℝ} {u f : ℋ (Field ι)} {G : Gauge}

-- Thus it suffices to pay at one time where the lower-order data
-- already control the top-order energy.

lemma Stable.energy (hs : Stable D A j γ)
    (hu : Ev (Solves (past D T) A u f)) (hfin : Ev (PastFinite T γ (y D j u)))
    (pay : ∀ s : ℋ ℝ, Ev (s ≤ T) → ∀ C > (0 : ℝ),
      Ev (y D j u s ≤ C * cost D A j u f s) →
      G.Dom (cost D A j u f s) (Real.exp (γ*s) * V)) :
    ∀ t : ℋ ℝ, Ev (t ≤ T) → G.Dom (y D j u t) (Real.exp (γ*t) * V) := by
  obtain ⟨C, hC, hm⟩ := maximum hs
  obtain ⟨s, h⟩ := Ev.exists_iff.mp
    (((hu.and hfin).and hm).mono fun h => h.2 T u f h.1.1 h.1.2)
  have b := pay s (h.mono And.left) C hC (h.mono fun h =>
    le_of_mul_le_mul_right (h.2 s h.1) (Real.exp_pos _))
  intro t ht
  have d := (h.and ht).mono fun h => h.1.2 t h.2
  vdom [b, d, Ev.all (show 0 ≤ y D j u t from y_nn)]

lemma past_fin (hs : Stable D A j γ)
    (hu : Ev (Solves (past D T) A u f)) (hr : Ev (Retarded D u)) :
    Ev (PastFinite T γ (y D j u)) := by
  evt [hs.domain, hu, hr] with hd hu hr
  exact y_through hd hu.smooth hr j γ
end

/-! ### Uniform cone properties for regularity renewal and smoothing -/

private lemma harbor {D : Zone} {r : ℝ} {dirs : Zone}
    (hc : IsClosed D) (h : CKCones D dirs r (r/4)) :
    Harbor.Valid ⟨D, r/4, none⟩ := by
  have le : r/4 ≤ r := by price only [h.rpos]
  refine ⟨hc, h.apos, h.ale, fun x _ => ?_⟩
  obtain ⟨v, hv, cone⟩ := h.cone x
  exact ⟨v, hv, fun y hy hxy w hw t ht =>
      (cone w hw).2 y hy (hxy.trans le) t ⟨ht.1, ht.2.trans le⟩,
    fun _ hi => by cases hi⟩

variable {D : ℋ Zone} {A : ℋ (LinearEq ι)} {γ T : ℋ ℝ}
  {K : Scale} {x b : ℝ}

section
variable [DecidableEq ι]

lemma Stable.safe (K : Scale) (hs : Stable D A j γ) :
    ∃ δ : ℝ, K.Safe ⟨D, δ, none⟩ ∧
      ∀ T : ℋ ℝ, K.Safe ⟨past D T, δ, none⟩ := by
  obtain ⟨d, hd, hc⟩ := hs.cones
  let r := min d 1
  have hr : 0 < r := lt_min hd zero_lt_one
  have hlo := (K.const_mag (by positivity : r/4 ≠ 0)).lo
  refine ⟨r/4, ⟨?_, hlo⟩, fun T => ⟨?_, hlo⟩⟩
  · evt [hc, hs.domain] with hc hd
    exact harbor hd.closed ((hc.mono (min_le_left ..)).ck hr (min_le_right ..))
  · evt [hc, hs.domain] with hc hd
    exact harbor (hd.closed.inter (isClosed_le (continuous_apply _) continuous_const))
      ((hc.mono (min_le_left ..)).ck_lower hr (min_le_right ..) (isLowerSet_Iic T))

lemma Stable.reg_view (hs : Stable D A j γ) : (view K D γ).Reg x := by
  obtain ⟨_, safe, _⟩ := hs.safe K
  exact safe.reg.growth (by vdom [hs.gamma])

lemma view_past :
    (view K (past D T) γ).Sub (view K D γ) :=
  fun p (hp : Ev (p ∈ past D T)) => ⟨hp.mono fun h => h.1, .refl⟩

lemma Stable.reg_past (hs : Stable D A j γ) :
    (view K (past D T) γ).Reg x := by
  obtain ⟨_, _, h⟩ := hs.safe K
  exact (h T).reg.growth (by vdom [hs.gamma])

end

/-! ### Band recovery -/

variable {u f : ℋ (Field ι)}

/-- Recover Low from the energy. Also local on a slab. -/
lemma recover_low {d : View K (X 4)} {m : ℕ}
    (hg : Geometry D)
    (hu : Ev (Solves (past D T) A u f))
    (ha : d.bare.Low (m-2) 0 A)
    (hf : d.Low (m-2) b f)
    (hy : ∀ p : ℋ (X 4), d.has p →
      Ev (p ∈ past D T) ∧ K.g.Dom (y D (m+2) u (p 0)) (d.w p * K.val ^ b)) :
    d.Low m b u := by
  intro p hp
  obtain ⟨hq, hy⟩ := hy p hp
  apply recover hg hu hq (L := 1) (Ev.all le_rfl) _ (hf p hp)
  · intro i hi
    simpa using y_lower_dom (Nat.add_le_add_right hi 2) hy
  · simpa [View.bare, View.weigh] using ha p hp

variable [DecidableEq ι]

lemma energy_low (hs : Stable D A j γ)
    (hu : Ev (Solves (past D T) A u f))
    (ha : (View.of K (past D T)).Low (j-4) 0 A)
    (hf : (view K (past D T) γ).Low (j-4) b f)
    (hy : ∀ t : ℋ ℝ, Ev (t ≤ T) →
      K.g.Dom (y D j u t) (Real.exp (γ*t) * K.val ^ b)) :
    (view K (past D T) γ).Low (j-2) b u := by
  have hj := hs.order
  rw [show j-4 = j-2-2 by omega] at ha hf
  refine recover_low hs.geom hu ha hf ?_
  rw [show j-2+2 = j by omega]
  exact fun p (hp : Ev (p ∈ past D T)) => ⟨hp, hy (p 0) (hp.mono fun h => h.2)⟩

/-- Restore high derivatives, from an energy bound and bands for the
coefficients and forcing.

Start with the maximum estimate at higher energy levels: we can pay
a frequency power `max x 0` per extra derivative. Use this only to show
a cap. The band itself then follows by renewal and the given energy. -/
theorem restore (ready : ∀ k ≥ j, Stable D A k γ)
    (hu : Ev (Solves (past D T) A u f)) (hr : Ev (Retarded D u))
    (ha : (View.of K (past D T)).Band (j-4) x 0 A)
    (hf : (view K (past D T) γ).Band (j-4) x b f)
    (hy : ∀ t : ℋ ℝ, Ev (t ≤ T) →
      K.g.Dom (y D j u t) (Real.exp (γ*t) * K.val ^ b)) :
    (view K (past D T) γ).Band (j-2) x b u := by
  have hs := ready j le_rfl
  have hj := hs.order
  -- For orders k ≤ i+2 aim uniformly for power i; feed in the
  -- previous energy at k-1 (and base energy at 5).
  have energy (i k : ℕ) (hk : k ≤ i+2) : ∀ t : ℋ ℝ, Ev (t ≤ T) →
      K.g.Dom (y D k u t) (Real.exp (γ*t) * K.val ^ (b + i*max x 0)) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases le_or_gt k j with le | gt
      · intro t ht
        have le' : b ≤ b + i*max x 0 :=
          le_add_of_nonneg_right (by positivity)
        vdom [y_lower_dom le (hy t ht), le']
      refine (ready k gt.le).energy hu (past_fin (ready k gt.le) hu hr) fun t ht _ _ _ => ?_
      have hlo : 1 ≤ j-4 := by omega
      have hle : k-1 ≤ i+1 := by omega
      have hf' := h_low_through hs.sub ((hf.lower hlo _).lower hle) ht
      have ha' := h_low_of hs.sub ((ha.lower hlo _).lower hle) (W := 1) (t := t) (fun p hp =>
        ⟨show Ev (p ∈ past D T) by
          evt [hp, ht]
          exact ⟨hp.1, hp.2 ▸ ht⟩,
        Ev.all rfl⟩)
      have h5 := y_lower_dom (by omega : 5 ≤ j) (hy t ht)
      refine hf'.add (.add (ih (k-1) (by omega) (by omega) t ht) ?_)
      refine (ha'.mul h5).congr_right (Ev.all fun [Cur] => ?_)
      rw [Nat.add_sub_cancel, zero_add, one_mul, mul_comm, mul_assoc, ← Real.rpow_add K.pos]
  -- Convert to cap and renew.
  refine hs.reg_past.renew ⟨b, ?_⟩ (energy_low hs hu ha.low hf.low hy)
  refine View.Band.weaken (x := max x 0) ?_ .refl le_rfl
    (max_le le_rfl (le_max_right ..)) le_rfl
  apply View.Band.of_sym
  intro p hp
  change Ev (p ∈ past D T) at hp
  change K.g.Sym ⊤ u p _ (Real.exp (γ * p 0) * K.val ^ b)
  refine ⟨.of_ev (by evt [hu, hp]; exact hu.smooth _ hp), fun w hw hall => ?_⟩
  have ha' := ha.floor.set_sym (le_max_right ..) p hp
  simp only [Real.rpow_zero] at ha'
  have full := recover (m := w.length) hs.geom hu hp
    (Ev.all (Real.one_le_rpow K.one_lt.le (le_max_right ..)))
    (ha'.lower le_top) ((hf.sym_max p hp).lower le_top) (fun i _ => by
      change K.g.Dom _ ((Real.exp (γ * p 0) * K.val ^ b) * _)
      refine (energy i _ le_rfl (p 0) (hp.mono fun h => h.2)).congr_right
        (Ev.all fun [Cur] => ?_)
      rw [Real.rpow_add K.pos, mul_comm (i : ℝ), Real.rpow_mul_natCast K.pos.le, mul_assoc])
  exact full.bound w le_rfl hall

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax
