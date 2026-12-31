module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Leg
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Slots
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots.SlotLattice
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Profile.StepApprox
import OAI.NumberTheory.Langlands.StepInduction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular

/-!
# Epoch wire ready for a motion

Weak strip estimates imply cheap approximation and the tiny-strip law.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Packet TimeGroup Set _root_.MeasureTheory Filter Multiplicative
open scoped Topology

variable {R : Arith}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Finite G] [DiscreteTopology G]

lemma leg_right (x ℓ : ℝ) (g : G) (a : ℝ) (z : TimeGroup G) :
    (leg x ℓ g a).right z = leg (x + z.1.toAdd) ℓ (g * z.2) a := by
  ext t
  rw [Profile.right_apply, leg_apply, leg_apply, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
    toAdd_mul, toAdd_inv, mul_inv_eq_iff_eq_mul, add_right_comm x z.1.toAdd ℓ]
  congr 1
  exact propext (and_congr (by rw [mem_Ioc,mem_Ioc,← sub_eq_add_neg,lt_sub_iff_add_lt, sub_le_iff_le_add]) Iff.rfl)

lemma leg_right_time (x ℓ : ℝ) (g : G) (a t : ℝ) :
    (leg x ℓ g a).right (ofAdd t,1) = leg (x + t) ℓ g a := by
  simpa using leg_right x ℓ g a (ofAdd t,1)


lemma narrow_exists {w : ℝ} (hw : 0 < w) (M : ℝ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 0.54 ∧ ∀ {a ℓ}, a ≤ M → 0 < ℓ → ℓ < d → a * ℓ < w := by
  have hp : 0 < max M 1 := lt_max_of_lt_right one_pos
  refine ⟨min 0.54 (w / max M 1), by positivity, min_le_left .., ?_⟩
  intro a ℓ ha hl hs
  rw [mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ha.trans (le_max_left M 1)) hl.le)
    ((lt_div_iff₀ hp).mp (lt_of_lt_of_le hs (min_le_right ..)))

variable {X : R.Bundle} {S : Profile G → X.Cut} {r w : ℝ}

/-- Upper bound in translated coordinates. -/
lemma StripBound.leg_right {ℓ C : ℝ} (h : StripBound X r w S ℓ C)
    (x : ℝ) (g : G) {a : ℝ} (ha : 0 < a) (hw : a * ℓ < w) (t : ℝ) :
    -X.d (S ((leg x ℓ g a).right (ofAdd t,1))) ≤
      ((r * (leg x ℓ g a).moment * (w + a*C) * Real.exp t : ℝ) : EReal) := by
  have e : r * (leg x ℓ g a).moment * (w + a*C) * Real.exp t =
      r * ((leg x ℓ g a).right (ofAdd t,1)).moment * (w + a*C) := by
    simp; ring
  rw [e, leg_right_time]
  exact h (x+t) a g ha hw


lemma IsSlots.cheap_step (h : IsSlots X r w S) (hc : WeakCheap X r w S)
    (hw : 0 < w) {f : Profile G} (hf : f.Step) :
    ∃ C : ℝ, ∀ t, -X.d (S (f.right (ofAdd t,1))) ≤ ((C * Real.exp t : ℝ) : EReal) := by
  obtain ⟨M,hM⟩ := f.bdd
  obtain ⟨d,hd,hs,hfit⟩ := narrow_exists hw M
  let P (f : Profile G) := ∃ C : ℝ, ∀ t, -X.d (S (f.right (ofAdd t,1))) ≤ ((C * Real.exp t : ℝ) : EReal)
  have hz : P 0 := ⟨0, fun t => by simp [h.slot_zero]⟩
  refine hf.induction P hd hz ?_ ?_
  · intro x y hl hd' g _
    rw [← show leg x (y-x) g (f (ofAdd y,g)) = Profile.colored x y {g} (f (ofAdd y,g)) by rw [leg,add_sub_cancel]]
    rcases (f.nonneg (ofAdd y,g)).eq_or_lt with he|ha
    · change 0 = f (ofAdd y,g) at he
      rwa [← he, leg_zero]
    have hw' := hfit ((Real.le_norm_self _).trans (hM (ofAdd y,g))) (sub_pos.mpr hl) hd'
    obtain ⟨C,hC⟩ := hc _ (sub_pos.mpr hl) (hd'.le.trans hs)
    exact ⟨_, hC.leg_right x g ha hw'⟩
  · rintro f g _ _ _ _ _ ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨C+D, fun t => ?_⟩
    rw [Profile.right_sup,h.slot_sup, EReal.neg_le, add_mul,EReal.coe_add, EReal.neg_add]
    exact ((add_le_add (EReal.neg_le.mp (hC t)) (EReal.neg_le.mp (hD t))).trans

      (X.d_add_d_le _ _)).trans (add_le_of_nonpos_right (h.neutral.nonpos _))
    all_goals simp [-EReal.coe_mul]

lemma IsSlots.wire_cheap (h : IsSlots X r w S) (hc : WeakCheap X r w S)
    (hr : 0 < r) (hw : 0 < w) :
    (EpochWire.mk X S).Cheap := by
  intro f ε hε
  obtain ⟨g,hg,hd⟩ := Profile.dense_step.exists_dist_lt f (div_pos hε hr)
  obtain ⟨C,hC⟩ := h.cheap_step hc hw hg
  refine ⟨C, fun t => ⟨_, ?_, hC t⟩⟩
  change rk (_ ⊔ S (f.right (ofAdd t,1))) - rk (_ ⊓ S (f.right (ofAdd t,1))) ≤ ε
  rw [← rdist_eq]
  refine (h.dist_slot_le ..).trans ?_
  rw [Profile.dist_right, dist_comm, mul_comm]
  exact ((lt_div_iff₀ hr).mp hd).le


/-- A packet cell consisting of one leg (cell is the interior). -/
structure IsLeg (c : Cell G) (x ℓ : ℝ) (g : G) : Prop where
  pos : 0 < ℓ
  eq : c.set = (toAdd ⁻¹' Ioo x (x + ℓ)) ×ˢ {g}

variable {c : Cell G} {x ℓ : ℝ} {g : G} {z : TimeGroup G}

lemma IsLeg.closure_mem (hc : IsLeg c x ℓ g)
    (hz : z.1.toAdd ∈ Icc x (x+ℓ)) (hg : z.2 = g) :
    z ∈ closure c.set := by
  rw [hc.eq, closure_prod_eq, closure_singleton]
  refine ⟨?_,hg⟩
  change z.1.toAdd ∈ closure (Ioo x (x + ℓ))
  rwa [closure_Ioo (ne_of_lt (lt_add_of_pos_right _ hc.pos))]

lemma IsLeg.start (hc : IsLeg c x ℓ g) :
    (ofAdd x, g) ∈ closure c.set :=
  hc.closure_mem ⟨le_rfl, le_add_of_nonneg_right hc.pos.le⟩ rfl

lemma IsLeg.closure_mem_of_ne (hc : IsLeg c x ℓ g)
    {a : ℝ} (hz : leg x ℓ g a z ≠ 0) : z ∈ closure c.set :=
  let h := mem_of_leg_ne_zero hz
  hc.closure_mem ⟨h.1.1.le,h.1.2⟩ h.2


lemma fine_legs {d : ℝ} (hd : 0 < d) :
    Cell.Fine (fun c : Cell G => ∃ x ℓ g, IsLeg c x ℓ g ∧ ℓ < d) := by
  rintro ⟨u,g⟩
  let s := Ioo (u.toAdd - d/2) (u.toAdd + d/2)
  refine ⟨(toAdd ⁻¹' s) ×ˢ {g}, prod_mem_nhds ?_ (by simp), ?_⟩
  · exact Ioo_mem_nhds (x := u.toAdd) (by linarith) (by linarith)
  intro c hc
  obtain ⟨x,y,t,_,_,e⟩ := c.rect
  obtain ⟨z,hz⟩ := c.nonempty
  rw [e] at hz
  have ht (i) (hi : i ∈ t) : i = g :=
    (hc (subset_closure (show (z.1,i) ∈ c.set from e.symm ▸ ⟨hz.1, hi⟩))).2
  have et : t = {g} := Subset.antisymm (fun i => ht i)
      (singleton_subset_iff.mpr (ht _ hz.2 ▸ hz.2))
  have hxy := hz.1.1.trans hz.1.2
  have hl : IsLeg c x (y-x) g :=
    ⟨sub_pos.mpr hxy, by rwa [add_sub_cancel, ← et]⟩
  refine ⟨_, _, _, hl, ?_⟩
  have hx : x ∈ s := (hc hl.start).1
  have hy : y ∈ s := (hc (hl.closure_mem (z := (ofAdd y,g)) (by rw [add_sub_cancel]; exact ⟨hxy.le,le_rfl⟩) rfl)).1
  linarith [hx.1,hy.2]


lemma cell_apply {a : ℝ} (ha : 0 ≤ a) (hz : z ∈ c.set) :
    c.strip a z = a := by
  simp only [Cell.strip, Profile.coe_strip, indicator_of_mem hz, Real.coe_toNNReal a ha]

lemma IsLeg.ae (hc : IsLeg c x ℓ g) {a : ℝ} (ha : 0 ≤ a) :
    (c.strip a) =ᵐ[kappa G] (leg x ℓ g a) := by
  filter_upwards [c.jordanSet.closure_ae_eq] with z hz
  by_cases hs : z ∈ c.set
  · rw [cell_apply ha hs]
    rw [hc.eq] at hs
    exact (leg_of_mem ⟨hs.1.1,hs.1.2.le⟩ hs.2 ha).symm
  · have e : leg x ℓ g a z = 0 :=
      of_not_not fun h => hs (hz.mp (hc.closure_mem_of_ne h))
    simp [Cell.strip, hs, e]

lemma IsSlots.shift_cell (h : IsSlots X r w S) (hc : IsLeg c x ℓ g) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (EpochWire.mk X S).shift t (c.strip a) = S (leg (x+t) ℓ g a) := by
  rw [← leg_right_time]
  apply h.slot_eq_of_ae
  rw [← Profile.dist_eq_zero_iff, Profile.dist_right, Profile.dist_eq_zero_iff]

  exact hc.ae ha

lemma IsSlots.wire_tiny (h : IsSlots X r w S) (hc : WeakCheap X r w S) (hw : 0 < w) :
    (EpochWire.mk X S).Tiny w := by
  intro z
  obtain ⟨U,hU,hleg⟩ := fine_legs (G := G) (d := 0.54) (by norm_num) z
  refine ⟨U,hU,?_⟩
  intro c hsub ε hε
  obtain ⟨x,ℓ,g,hl,hs⟩ := hleg c hsub
  obtain ⟨C,hC⟩ := hc ℓ hl.pos hs.le
  let T := Real.exp (x + ℓ) - Real.exp x
  have hlt : ∀ᶠ a : ℝ in 𝓝 0, a * ℓ < w ∧ C * (a * T / Nat.card G) < w * ε :=
    by
      rw [eventually_and]
      exact ⟨(isOpen_lt (by fun_prop) continuous_const).mem_nhds (show 0 * ℓ < w by simpa),
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds
          (show C * (0 * T / Nat.card G) < w * ε by simpa using mul_pos hw hε)⟩
  filter_upwards [hlt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with a ha ha'
  change 0 < a at ha'
  intro t
  refine ⟨_, le_rfl, ?_, ?_⟩
  · change _ * R.rank (S _).obj ≤ X.rank * _
    rw [h.slot_rank, h.rank, Profile.mass_right, mul_comm w, mul_right_comm]
    exact mul_le_mul_of_nonneg_left ((min_le_right ..).trans (le_add_of_nonneg_right (by positivity)))
      (mul_nonneg h.mult_nonneg hw.le)
  · have e : (c.strip a).moment = (leg x ℓ g a).moment :=
      integral_congr_ae <| by filter_upwards [hl.ae ha'.le] with z hz; rw [hz]
    rw [h.shift_cell hl ha'.le, e, ← leg_right_time]

    refine (hC.leg_right x g ha' ha.1 t).trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [h.rank]
    let m := (leg x ℓ g a).moment
    have hs : C * m ≤ w * ε := by
      unfold m; rw [moment_leg _ _ hl.pos.le ha'.le]; exact ha.2.le
    calc
      _ = r * Real.exp t * (m*w + a*(C*m)) := by unfold m; ring
      _ ≤ r * Real.exp t * (m*w + a*(w*ε)) := by
        have := h.mult_nonneg
        gcongr
      _ = _ := by unfold m; ring

theorem IsSlots.wire_ready (h : IsSlots X r w S) (hc : WeakCheap X r w S)
    (hr : 0 < r) (hw : 0 < w) :
    (EpochWire.mk X S).Ready w where
  neutral := h.neutral
  rank_pos := h.rank.trans_gt (mul_pos hr hw)
  width_pos := hw
  slot_rank f := by
    change R.rank (S _).obj = X.rank * _
    rw [h.slot_rank,h.rank,mul_assoc,mul_min_of_nonneg _ _ hw.le,mul_one,mul_div_cancel₀ _ hw.ne']
  slot_sup := h.slot_sup
  cheap := h.wire_cheap hc hr hw
  tiny := h.wire_tiny hc hw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
