module

public import OAI.NumberTheory.HeckeWeil.JM.Layer
public import OAI.NumberTheory.ShaFiniteness.Flags.Lives

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C14.Many
open HeckeWeil.AR HeckeWeil.JM ShaFiniteness
open Filter MeasureTheory

section Lattice

variable {L : Type*} [RankLat L]

/-- Independence (in a normalized lattice). Ending in `· len y`. -/
def Apart (S T : CompleteSublattice L) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ T → len (x ⊓ y) = len x * len y

namespace Apart

variable {S T : CompleteSublattice L}

lemma symm (h : Apart S T) : Apart T S := by
  intro x y hx hy
  rw [inf_comm, h hy hx, mul_comm]

lemma mono {S' T' : CompleteSublattice L} (h : Apart S T)
    (hs : S' ≤ S) (ht : T' ≤ T) : Apart S' T' :=
  fun _ _ hx hy => h (hs hx) (ht hy)

lemma distr (h : Apart S T) {x y z}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ T) :
    (x ⊔ y) ⊓ z = x ⊓ z ⊔ y ⊓ z := by
  symm
  apply eq_of_len_eq (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  have a := len_val (x ⊓ z) (y ⊓ z)
  rw [show x ⊓ z ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z by
    rw [inf_assoc, inf_left_comm z, inf_idem, inf_assoc],
    h (S.inf_mem hx hy) hz, h hx hz, h hy hz] at a
  rw [h (S.sup_mem hx hy) hz]
  linear_combination a - len z * len_val x y

lemma iSup_le (h : Apart S T) {x y} (hx : x ∈ S)
    {ι : Type*} {f : ι → L} (hf : ∀ i, f i ∈ T) (hle : ∀ i, x ⊓ f i ≤ y) :
    x ⊓ (⨆ i, f i) ≤ y := by
  rw [inf_comm]
  apply le_of_tendsto' ((tendsto_finset_sup f).inf_nhds tendsto_const_nhds)
  intro s
  suffices s.sup f ∈ T ∧ (s.sup f) ⊓ x ≤ y from this.2
  exact Finset.sup_induction (p := fun t => t ∈ T ∧ t ⊓ x ≤ y) ⟨T.bot_mem, by simp⟩
    (fun a ha b hb => ⟨T.sup_mem ha.1 hb.1,
      by rw [h.symm.distr ha.1 hb.1 hx]; exact sup_le ha.2 hb.2⟩)
    (fun i _ => ⟨hf i, by rw [inf_comm]; exact hle i⟩)

end Apart

/-- The slice of `c/d` on support `x`. -/
def slab (d c x : L) : L := d ⊔ (c ⊓ x)

variable {d c x : L}

lemma len_slab (h : d ≤ c) (x : L) :
    len (slab d c x) = len d + len (c ⊓ x) - len (d ⊓ x) := by
  have k := len_val d (c ⊓ x)
  rw [← inf_assoc, inf_eq_left.mpr h] at k
  unfold slab
  linarith

lemma len_over (h : d ≤ c) (x : L) :
    len (c ⊓ (d ⊔ x)) - len d = len (c ⊓ x) - len (d ⊓ x) := by
  rw [inf_comm, sup_inf_assoc_of_le x h, inf_comm x, ← slab, len_slab h]
  ring

lemma slab_inf (h : d ≤ c) (x y : L) :
    len (slab d c x ⊓ y) - len (d ⊓ y) =
    len (c ⊓ (d ⊔ y) ⊓ x) - len (d ⊓ x) := by
  have e : slab d c x ⊓ (d ⊔ y) = slab d (c ⊓ (d ⊔ y)) x := by
    rw [slab, sup_inf_assoc_of_le _ le_sup_left, inf_right_comm, slab]
  rw [← len_over (show d ≤ slab d c x from le_sup_left), e,
    len_slab (le_inf h le_sup_left)]
  ring

lemma Apart.slab_le {S T : CompleteSublattice L} (h : Apart S T)
    {q y} (hd : d ∈ S) (hq : q ∈ S) (hc : c = d ⊔ q) (hy : y ∈ T)
    (hle : q ⊓ y ≤ d ⊔ x) :
    slab d c y ≤ slab d c x := by
  have hdc : d ≤ c := by rw [hc]; exact le_sup_left
  have he : slab d c x = (d ⊔ x) ⊓ c := by rw [sup_inf_assoc_of_le _ hdc, inf_comm x, slab]
  unfold slab at *
  rw [he]
  refine sup_le (le_inf le_sup_left hdc) (le_inf ?_ inf_le_left)
  rw [hc, h.distr hd hq hy]
  exact sup_le (inf_le_left.trans le_sup_left) hle

/-- Length increase through `d..c` if the subquotient image of `x` contains
the image of `q ⊓ y`, an external part (and `q` surjects generically). -/
lemma Apart.lower {S T : CompleteSublattice L} (h : Apart S T)
    {q y} (hd : d ∈ S) (hq : q ∈ S) (hc : c = d ⊔ q) (hy : y ∈ T)
    (hle : q ⊓ y ≤ d ⊔ x) :
    (len c - len d) * len y ≤ len (c ⊓ x) - len (d ⊓ x) := by
  subst c
  have k := len_mono (h.slab_le hd hq rfl hy hle)
  rw [len_slab le_sup_left, len_slab le_sup_left, h (S.sup_mem hd hq) hy, h hd hy] at k
  linarith

end Lattice

variable {X : Type*} [Flags X]

/-- ∆ through a cell, before intersecting with a test. -/
def rise (d c : Obj X) (p : X) := value c p - value d p

variable {d c : Obj X} {p q : X}

lemma rise_mono (h : d ≤ c) (hp : p ≤ q) : rise d c p ≤ rise d c q :=
  pair_mono_diff (ind_mono h) hp

variable [CutTheory X]

lemma rise_shift (d c : Obj X) (p : X) (t : ℝ) :
    rise d c (shift p t) = rise d c p + t * (len c - len d) := by
  rw [rise, value_shift, value_shift, rise]
  ring

lemma rise_le (h : d ≤ c) {s : ℝ} (hp : p ≤ anchor s) :
    rise d c p ≤ s * (len c - len d) := by
  refine (rise_mono h hp).trans_eq ?_
  rw [rise, value_anchor, value_anchor, mul_sub]

lemma rise_grade (h : d ≤ c) (x : Obj X) (p : X) :
    rise (d ⊓ x) (c ⊓ x) p ≤ rise d (slab d c x) p := by
  have t := pair_supermod (ind d) (ind (c ⊓ x)) p
  rw [← ind_inf, ← ind_sup, ← inf_assoc, inf_eq_left.mpr h] at t
  unfold rise value slab
  linarith

variable [ScoreTheory X]

lemma rise_slab (h : d ≤ c) (x : Obj X) (p : X)
    (hd : len (d ⊓ x) = len d * len x)
    (hc : len (c ⊓ x) = len c * len x)
    (hp : ∀ t, len (c ⊓ (d ⊔ cut p t) ⊓ x) = len (c ⊓ (d ⊔ cut p t)) * len x) :
    rise d (slab d c x) p = len x * rise d c p := by
  simp only [rise, value_integral]
  rw [← integral_sub (integrable_density ..) (integrable_density ..),
      ← integral_sub (integrable_density ..) (integrable_density ..),
      ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have a := slab_inf h x (cut p t)
  rw [hp, hd, ← sub_mul, len_over h] at a
  simp only [density, upper]
  split
  · rw [len_slab h, hc, hd]
    linear_combination a
  · linear_combination a

lemma Apart.rise_slab {S T : CompleteSublattice (Obj X)} (h : Apart S T)
    (hd : d ∈ S) (hc : c ∈ S) (le : d ≤ c) {x} (hx : x ∈ T)
    (hp : Lives S p) :
    rise d (slab d c x) p = len x * rise d c p :=
  Many.rise_slab le x p (h hd hx) (h hc hx) (fun t => h (S.inf_mem hc (S.sup_mem hd (hp t))) hx)

omit [CutTheory X] [ScoreTheory X] in
lemma value_bot (p : X) : value ⊥ p = 0 := by simp [value]

lemma Apart.value {S T : CompleteSublattice (Obj X)} (h : Apart S T)
    {x} (hx : x ∈ T) (hp : Lives S p) :
    value x p = len x * len p := by
  simpa only [rise, value_bot, value_top, sub_zero, slab, bot_sup_eq, top_inf_eq]
    using h.rise_slab S.bot_mem S.top_mem bot_le hx hp

lemma rise_lower {p : X} (hp : anchor 0 ≤ p) (q : X) (hq : anchor 0 ≤ q)
    (r : ℝ)
    (hle : ∀ t : ℝ, 0 < t →
      r * len (cut q t) ≤ len (c ⊓ cut p t) - len (d ⊓ cut p t)) :
    r * len q ≤ rise d c p := by
  rw [← value_top]
  simp only [rise, value_integral]
  rw [← integral_const_mul, ← integral_sub (integrable_density ..) (integrable_density ..)]
  apply integral_mono ((integrable_density ..).const_mul _) ((integrable_density ..).sub
    (integrable_density ..))
  intro t
  rcases le_or_gt t 0 with h|h
  · have p' := anchor_le_iff.mp ((anchor_mono h).trans hp)
    have q' := anchor_le_iff.mp ((anchor_mono h).trans hq)
    simp [density, upper, h, p', q']
  · simpa [density, upper, h.not_ge] using hle t h

/-- On a nonnegative flag with scores at most `r`, cut down by an indicator. -/
def mask (p : X) (x : Obj X) (r : ℝ) : X := p ⊓ dil r (ind x)

variable {r : ℝ}

omit [ScoreTheory X] in
lemma cut_mask (hp : InCap 0 r p) (x : Obj X) (t : ℝ) :
    cut (mask p x r) t = if t ≤ 0 then ⊤ else x ⊓ cut p t := by
  rw [mask, cut_inf, cut_dil_ind]
  split_ifs with h e
  · rw [hp.cut_top h, inf_top_eq]
  · rw [inf_comm]
  · rw [hp.cut_bot (lt_of_not_ge e), inf_bot_eq, inf_bot_eq]

omit [ScoreTheory X] in
lemma mask_nonneg (hp : InCap 0 r p) (x : Obj X) :
    anchor 0 ≤ mask p x r := by rw [anchor_le_iff, cut_mask hp, ite_eq_left le_rfl]

omit [ScoreTheory X] in
lemma lives_mask {S : CompleteSublattice (Obj X)}
    (hp : Lives S p) {x} (hx : x ∈ S) (r : ℝ) :
    Lives S (mask p x r) :=
  hp.inf ((lives_ind.mpr hx).dil r)

lemma len_mask (hp : InCap 0 r p) (x : Obj X) :
    len (mask p x r) = value x p := by
  rw [← value_top, value_integral, value_integral]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [density, upper, top_inf_eq, cut_mask hp]
  split
  · rw [hp.cut_top ‹_›, inf_top_eq, sub_self, sub_self]
  · rfl

open Topology

/-- Lift control on rectangles to a sum of two external flags. -/
lemma Apart.control {S T : CompleteSublattice (Obj X)} (h : Apart S T)
    {x} (hx : x ∈ S) (hp : Lives T p) (hq : Lives T q)
    (goal : ℝ → Obj X) (hc : ∀ t, ContinuousWithinAt goal (Set.Iic t) t)
    (rect : ∀ u v : ℝ, 0 < u + v → x ⊓ (cut p u ⊓ cut q v) ≤ goal (u + v))
    (t : ℝ) (ht : 0 < t) : x ⊓ cut (cadd p q) t ≤ goal t := by
  refine ge_of_tendsto ((hc t).mono Set.Iio_subset_Iic_self) ?_
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with s hs hs0
  change s < t at hs
  change 0 < s at hs0
  refine le_trans (inf_le_inf_left x (cut_cadd_le p q hs))
    (h.iSup_le hx (fun u => T.inf_mem (hp u) (hq _)) (fun u => ?_))
  simpa using rect u (s-u) (by simpa)

end OAI.NumberTheory.BSD.C14.Many
