module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Switching at the polar cap

Inner-zone hinge construction (*relay*, Pole).

On a grazing chord we have two Wall depth functions. Need a smooth,
monotone switch from 0 to 1 near a minimum of the max of these depths.
The governing depth can change; also, we may control monotonicity not
of the derivative but of a suitably normalized rate.

Here is an explicit smooth pointwise construction for this. It substitutes
for smoothing the max. We give its one-dimensional comparison properties
in the zoom field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Hinge

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Set

open scoped KArith

/-! ## Definition -/

variable {R : Type} [Field R]

def leanTo (b x y : R) := b * x + (1-b) * y

/-- Vote, prioritizing side 1 (rate argument `f`). -/
def vote (r : R → R) (η f g : R) :=
  leanTo (r (g / η + 1)) (r (f / η + 1)) (r (f / η))

/-- Merge. `x,y` depths, `f,g` rates, `η>0` small. Prioritize the (near) winner. -/
def merge (r : R → R) (η x y f g : R) :=
  leanTo (r ((x-y)/η)) (vote r η f g) (vote r η g f)

/-! ## Vote algebra -/

variable [Zoom] {b b' x y x' y' : K}

theorem leanTo_swap (b x y : K) : leanTo b x y = leanTo (1-b) y x := by
  unfold leanTo
  karith

theorem leanTo_mono (hb : b ∈ Icc 0 1) (hx : x ≤ x') (hy : y ≤ y') :
    leanTo b x y ≤ leanTo b x' y' := by
  unfold leanTo
  exact add_le_add (mul_le_mul_of_nonneg_left hx hb.1)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hb.2))

theorem leanTo_favor (hy : y ≤ x) (h : b ≤ b') :
    leanTo b x y ≤ leanTo b' x y := by
  unfold leanTo
  karith [hy * h]

@[simp] theorem leanTo_self (b x : K) : leanTo b x x = x := by
  unfold leanTo
  karith

theorem leanTo_mem (hb : b ∈ Icc 0 1) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    leanTo b x y ∈ Icc 0 1 :=
  ⟨by simpa using leanTo_mono hb hx.1 hy.1, by simpa using leanTo_mono hb hx.2 hy.2⟩

theorem leanTo_mono_of_le (hb : b ∈ Icc 0 1) (hb' : b' ∈ Icc 0 1)
    (hx : x ≤ x') (hy : y ≤ y') (h : b ≤ b')
    (c : x < y → x' < y' → b' ≤ b) :
    leanTo b x y ≤ leanTo b' x' y' := by
  rcases le_or_gt y x with a | a
  · exact (leanTo_favor a h).trans (leanTo_mono hb' hx hy)
  rcases le_or_gt y' x' with a' | a'
  · exact (leanTo_mono hb hx hy).trans (leanTo_favor a' h)
  rw [h.antisymm (c a a')]
  exact leanTo_mono hb' hx hy

private theorem sub_mem (hb : b ∈ Icc 0 1) : 1 - b ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr hb.2, sub_le_self _ hb.1⟩

theorem leanTo_mono' (hb : b ∈ Icc 0 1) (hb' : b' ∈ Icc 0 1)
    (hx : x ≤ x') (hy : y ≤ y')
    (c : y < x → y' < x' → b ≤ b') (c' : x < y → x' < y' → b' ≤ b) :
    leanTo b x y ≤ leanTo b' x' y' := by
  rcases le_total b b' with h | h
  · exact leanTo_mono_of_le hb hb' hx hy h c'
  rw [leanTo_swap b, leanTo_swap b']
  exact leanTo_mono_of_le (sub_mem hb) (sub_mem hb') hy hx
    (sub_le_sub_left h _) (fun h₁ h₂ => sub_le_sub_left (c h₁ h₂) _)

-- If merge nonzero, some priority voted nonzero *and was relevant*.
-- Also with 1 instead of 0.

theorem leanTo_ne {c : K} (h : leanTo b x y ≠ c) : b ≠ 0 ∧ x ≠ c ∨ b ≠ 1 ∧ y ≠ c := by
  by_cases e : b = 0
  · subst b
    exact .inr ⟨zero_ne_one, by simpa [leanTo] using h⟩
  by_cases h' : x = c
  · subst x
    exact .inr ⟨by rintro rfl; simp [leanTo] at h, by rintro rfl; simp at h⟩
  exact .inl ⟨e, h'⟩

local notation "r" => K.smoothTransition
local notation "mono" => K.smoothTransition.monotone

theorem rise_mem (x : K) : r x ∈ Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

theorem vote_mem (η f g : K) : vote r η f g ∈ Icc 0 1 :=
  leanTo_mem (rise_mem _) (rise_mem _) (rise_mem _)

variable {η f g f' g' : K}

theorem vote_mono (hη : 0 < η) (hf : f ≤ f') (hg : g ≤ g') :
    vote r η f g ≤ vote r η f' g' := by
  have e := div_le_div_of_nonneg_right hf hη.le
  have e' := div_le_div_of_nonneg_right hg hη.le
  unfold vote
  exact (leanTo_mono (rise_mem _) (mono (add_le_add e le_rfl)) (mono e)).trans
    (leanTo_favor (mono (le_add_of_nonneg_right zero_le_one))
      (mono (add_le_add e' le_rfl)))

theorem vote_zero (hη : 0 < η) (h : f ≤ -η) : vote r η f g = 0 := by
  have a : f / η + 1 ≤ 0 := by
    rw [← le_sub_iff_add_le, div_le_iff₀ hη]; karith [h]
  rw [vote, K.smoothTransition.zero_of_nonpos a,
    K.smoothTransition.zero_of_nonpos ((le_add_of_nonneg_right zero_le_one).trans a),
    leanTo_self]

theorem vote_one (hη : 0 < η) (h : η ≤ f) : vote r η f g = 1 := by
  have a : 1 ≤ f / η := (le_div_iff₀ hη).mpr (by simpa)
  rw [vote, K.smoothTransition.one_of_one_le a,
    K.smoothTransition.one_of_one_le (a.trans (le_add_of_nonneg_right zero_le_one)),
    leanTo_self]

/-- Key point of the design: the weight only matters when the two rates have
*opposite* signs. -/
theorem vote_sign (hη : 0 < η) (h : vote r η g f < vote r η f g) :
    0 < f ∧ g < 0 := by
  have a : 0 ≤ (1-r (f/η+1))*r (g/η) :=
    mul_nonneg (sub_mem (rise_mem _)).1 (rise_mem _).1
  have b : 0 < (1-r (g/η+1))*r (f/η) := by
    unfold vote leanTo at h
    karith [h,a]
  refine ⟨lt_of_not_ge (fun hf => ?_), lt_of_not_ge (fun hg => ?_)⟩
  · rw [K.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hf hη.le),
      mul_zero] at b
    exact lt_irrefl _ b
  · rw [K.smoothTransition.one_of_one_le
      (le_add_of_nonneg_left (div_nonneg hg hη.le)), sub_self, zero_mul] at b
    exact lt_irrefl _ b

theorem merge_mem (η x y f g : K) : merge r η x y f g ∈ Icc 0 1 :=
  leanTo_mem (rise_mem _) (vote_mem _ _ _) (vote_mem _ _ _)

-- both directions

theorem merge_ne {c : K} (hη : 0 < η) (h : merge r η x y f g ≠ c) :
    max x y ≤ x + η ∧ vote r η f g ≠ c ∨ max x y ≤ y + η ∧ vote r η g f ≠ c := by
  rcases leanTo_ne h with ⟨b,f⟩ | ⟨b,g⟩
  · have : y ≤ x := le_of_not_gt fun h => b (K.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hη.le))
    exact .inl ⟨(max_le le_rfl this).trans (le_add_of_nonneg_right hη.le), f⟩
  · have : x ≤ y + η := le_of_not_gt fun h => b (K.smoothTransition.one_of_one_le
      ((le_div_iff₀ hη).mpr (by karith [h])))
    exact .inr ⟨max_le this (le_add_of_nonneg_right hη.le), g⟩

theorem merge_zero (hη : 0 < η) (hf : f ≤ -η) (hg : g ≤ -η) : merge r η x y f g = 0 := by
  rw [merge, vote_zero hη hf, vote_zero hη hg, leanTo_self]

theorem merge_one (hη : 0 < η) (hf : η ≤ f) (hg : η ≤ g) : merge r η x y f g = 1 := by
  rw [merge, vote_one hη hf, vote_one hη hg, leanTo_self]

/-! ## Two-point comparisons -/

/-- Secant test. Models two depths x and x' **of one Wall family** at
two points in order on the chord. `f,f'` are normalized rates. -/
structure Sec (x x' f f' : K) : Prop where
  le : f ≤ f'
  slope : ∃ c ∈ Icc (0 : K) 10, c*f ≤ x'-x ∧ x'-x ≤ c*f'

theorem Sec.incr (h : Sec x x' f f') (hf : 0 ≤ f) : x ≤ x' := by
  obtain ⟨_, p,q,_⟩ := h.slope
  exact sub_nonneg.mp ((mul_nonneg p.1 hf).trans q)

theorem Sec.decr (h : Sec x x' f f') (hf : f' ≤ 0) : x' ≤ x := by
  obtain ⟨_, p,_,q⟩ := h.slope
  exact sub_nonpos.mp (q.trans (mul_nonpos_of_nonneg_of_nonpos p.1 hf))

theorem Sec.to_right (h : Sec x x' f f') (hη : 0 ≤ η) (hf : -η ≤ f) :
    x ≤ x' + 10*η := by
  obtain ⟨_, p,q,_⟩ := h.slope
  karith [q, hf * p.1, p.2 * hη]

theorem Sec.to_left (h : Sec x x' f f') (hη : 0 ≤ η) (hf : f' ≤ η) :
    x' ≤ x + 10*η := by
  obtain ⟨_, p,_,q⟩ := h.slope
  karith [q, hf * p.1, p.2 * hη]

theorem merge_mono (hη : 0 < η) (hx : Sec x x' f f') (hy : Sec y y' g g') :
    merge r η x y f g ≤ merge r η x' y' f' g' := by
  refine leanTo_mono' (rise_mem _) (rise_mem _) (vote_mono hη hx.le hy.le)
    (vote_mono hη hy.le hx.le) (fun a b => ?_) (fun a b => ?_)
  · exact mono (div_le_div_of_nonneg_right
      (sub_le_sub (hx.incr (vote_sign hη a).1.le) (hy.decr (vote_sign hη b).2.le))
      hη.le)
  · exact mono (div_le_div_of_nonneg_right
      (sub_le_sub (hx.decr (vote_sign hη b).2.le) (hy.incr (vote_sign hη a).1.le))
      hη.le)

/-- Backing up from right endpoint to hinge: exteriority (max Wall depth
small) preserved, up to η-scale loss. -/
theorem merge_from_right (hη : 0 < η) (hx : Sec x x' f f') (hy : Sec y y' g g')
    (h : merge r η x y f g ≠ 0) : max x y ≤ max x' y' + 11*η := by
  rcases merge_ne hη h with ⟨a,b⟩ | ⟨a,b⟩
  · have hf : -η < f := lt_of_not_ge fun h => b (vote_zero hη h)
    karith [a, hx.to_right hη.le hf.le, le_max_left x' y']
  · have hg : -η < g := lt_of_not_ge fun h => b (vote_zero hη h)
    karith [a, hy.to_right hη.le hg.le, le_max_right x' y']

theorem merge_from_left (hη : 0 < η) (hx : Sec x x' f f') (hy : Sec y y' g g')
    (h : merge r η x' y' f' g' ≠ 1) : max x' y' ≤ max x y + 11*η := by
  rcases merge_ne hη h with ⟨a,b⟩ | ⟨a,b⟩
  · have hf : f' < η := lt_of_not_ge fun h => b (vote_one hη h)
    karith [a, hx.to_left hη.le hf.le, le_max_left x y]
  · have hg : g' < η := lt_of_not_ge fun h => b (vote_one hη h)
    karith [a, hy.to_left hη.le hg.le, le_max_right x y]

/-! ## Application by MVT -/

variable [IntegrationTheory] {a b : K} {d k q : K → K}

theorem sec_of_dif (hab : a ≤ b) (hlen : b-a ≤ 1)
    (hd : LiftsOn d (Icc a b))
    (hd' : ∀ u ∈ Ioo a b, HasDifZ d u 1 (k u * q u))
    (hk : ∀ u ∈ Ioo a b, k u ∈ Icc 0 10)
    (hq : MonotoneOn q (Icc a b)) : Sec (d a) (d b) (q a) (q b) := by
  refine ⟨hq (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab, ?_⟩
  rcases hab.eq_or_lt with rfl | hab'
  · exact ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩
  obtain ⟨u,hu,h⟩ := mean_valueZ (f' := fun x => k x * q x) hab' hd hd'
  let c := k u * (b-a)
  have hc : c ∈ Icc 0 10 := by
    have k' := hk u hu
    exact ⟨mul_nonneg k'.1 (sub_nonneg.mpr hab),
      (mul_le_of_le_one_right k'.1 hlen).trans k'.2⟩
  have h' : d b - d a = c * q u := h.trans (by unfold c; karith)
  rw [h']
  have hu' := Ioo_subset_Icc_self hu
  exact ⟨c, hc, mul_le_mul_of_nonneg_left (hq (left_mem_Icc.mpr hab) hu' hu.1.le) hc.1,
    mul_le_mul_of_nonneg_left (hq hu' (right_mem_Icc.mpr hab) hu.2.le) hc.1⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Hinge
