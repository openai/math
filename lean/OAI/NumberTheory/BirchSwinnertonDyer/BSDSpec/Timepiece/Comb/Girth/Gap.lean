module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Girth.Injective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Actual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Split

/-!
# Detection via the path; small remaining gap

Pair-total proof. Use spectator subdivision for the comparison of
pair total with full total; combine the gaps from the resulting boxes
with a single gap on the pair.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

namespace Girth

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {p : Nat.Primes} {k : ℕ}
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}

/-- Spectator total. -/
def off {p : Nat.Primes} (a : V p → ℝ) : ℝ :=
  ∑ i ∈ inside p, a i

/-- Pair total plus spectator total. -/
lemma total_decomposition (x : V p → ℝ) :
    total x = total (restrict (ends p).emb x) + off x := by
  rw [total_bool]
  exact total_eq x

namespace Plan

variable (P : Plan p)

/-- Variation of spectator total in a box. -/
lemma variation {x a} (hx : x ∈ P.core a) :
    off a ≤ off x ∧ off x ≤ off a + highest p * P.step := by
  rw [mem_core] at hx
  refine ⟨Finset.sum_le_sum (fun i hi => (hx i hi).1), ?_⟩
  have e := Finset.sum_le_sum (fun i hi => (hx i hi).2.le)
  simpa [off, Finset.sum_add_distrib, card_inside] using e

lemma zero_of_core (D : Geometry (V p) X) (y : Series (V p) X)
    (h : ∀ a, a (first p) = 0 → (D.cut (P.core a)).act y = 0) :
    y = 0 := by
  apply Series.ext
  intro m
  apply (D.outside_cell m).mp
  apply D.outside.mpr
  refine D.narrow_many (inside p) ax P.step_pos (q := (· = 0)) rfl
    (by rintro _ _ rfl rfl; exact zero_add _)
    (fun _ _ => (D.bdd_cut (bdd_cell _ _) y).tight _) ?_
  intro z hz hbox
  let a i := if hi : i ∈ inside p then (hbox i hi).choose else 0
  have za : ∀ᶠ v in D.supp z, v ∈ P.core a := by
    simp only [mem_core, eventually_all]
    intro i hi
    rw [show a i = _ from _root_.dite_eq_left hi]
    exact (hbox i hi).choose_spec
  apply D.eq_zero
  have avoid := ((D.outside.mpr (h a (by simp [a, inside]))).filter_mono
    (hz.trans (D.supp_cut_le ..)))
  exact (avoid.and za).mono (fun _ k => k.1 k.2)

lemma zone_of_core (D : Geometry (V p) X) (y : Series (V p) X) (z : Zone (V p))
    (h : ∀ a, a (first p) = 0 → ∀ᶠ v in D.supp ((D.cut (P.core a)).act y), v ∈ z) :
    ∀ᶠ v in D.supp y, v ∈ z := by
  have H : (D.cut zᶜ).act y = 0 := P.zero_of_core D _ (fun a ha => by
    rw [D.act_comm, D.act_compl, D.zone.mp (h a ha), sub_self])
  rw [D.act_compl, sub_eq_zero] at H
  exact D.zone.mpr H.symm

/-! ## Gap test -/

/-- Region allowed by crude loss and strip support. -/
def coarse (s : ℝ) : Zone Bool :=
  high total s ⊓ slab (ax false) 0 P.r

/-- Price of detection: a single gap on the pair. -/
def slit (s t : ℝ) : Zone Bool :=
  slab (ax false) P.reach P.r ⊓ slab total s t

lemma slit_rank (D : Geometry Bool X) {s t} (h : s ≤ t) :
    RankEq (D.cut (P.slit s t)).act
      (D.density * (highest p * P.step) * (t-s)) := by
  rw [← P.gap]
  exact D.rank_band_of_le false P.reach_le h

/-- Convert a pair-total lower bound to a total lower bound on a box. -/
lemma high_core (D : Geometry (V p) X) {y s}
    (h : ∀ᶠ v in D.supp y, s ≤ total (restrict (ends p).emb v)) (a) :
    D.Depth ((D.cut (P.core a)).act y) (s + off a) := by
  unfold Geometry.Depth
  filter_upwards [D.supp_cut .., D.ev_cut _ h] with v hv k
  rw [total_decomposition]
  exact add_le_add k (P.variation hv).1

/-- If output vanishes on the gap and (on each spectator box) has
path restriction high enough, then output is itself high. -/
lemma detect (N : Net (V p) X)
    (found : Found N (phase p P.h))
    {s t u : ℝ} (hu : u + highest p * P.step ≤ t)
    {y : Series (V p) X}
    (hy : ∀ᶠ v in N.supp y, restrict (ends p).emb v ∈ P.coarse s ⊓ (P.slit s t)ᶜ)
    (hp : ∀ a, N.Depth ((P.route N).act ((N.cut (P.core a)).act y)) (t + off a)) :
    ∀ᶠ v in N.supp y, u ≤ total (restrict (ends p).emb v) := by
  change ∀ᶠ v in _, v ∈ (high total u).pull (restrict (ends p).emb)
  apply P.zone_of_core
  intro a ha
  have low := P.high_core N.toGeometry (hy.mono fun _ h => mem_high.mp h.1.1) a
  have high : N.Depth ((N.cut (P.core a)).act y) (t + off a) := by
    refine (P.detects N found a _ _).depth low ?_ (hp a)
    filter_upwards [N.supp_cut .., N.ev_cut _ hy] with v hv k
    intro small
    have pair : total (restrict (ends p).emb v) ∈ Set.Ico s t :=
      ⟨k.1.1, by rw [total_decomposition] at small; linarith only [small, (P.variation hv).1]⟩
    refine ⟨hv, ?_⟩
    have first := mem_slab.mp k.1.2
    apply mem_slab.mpr
    rw [ha, zero_add]
    exact ⟨first.1, lt_of_not_ge fun le =>
      k.2 ⟨mem_slab.mpr ⟨le, first.2⟩, mem_slab.mpr pair⟩⟩
  filter_upwards [N.supp_cut .., high.eventually] with v hv k
  change u ≤ total (restrict (ends p).emb v)
  rw [total_decomposition] at k
  linarith only [k, hu, (P.variation hv).2]

/-- Improved loss using the path. -/
def cap (B : ℝ) := B * (P.h + P.step)

lemma cap_le {B} (h : 0 ≤ B) : P.cap B ≤ B * P.r :=
  mul_le_mul_of_nonneg_left P.guard_le h

/-! ## Mask on a path -/

variable [Length.Complete C] {G : Grid (End X)} {W : Weft G} {F : G.Frame (V p)}
  {B : ℝ} (K : Colors p W F B)

/-- Using all widths along a suffix, path additivity and
the crude estimates give the improved loss (for restriction output). -/
lemma path_loss {Z : LM (V p) (End X)}
    (hz : F.geo.Raises Z total 0)
    (hk : k < (p : ℕ)) (hs : P.Saturated (W.net F) (k+1) Z) :
    F.geo.Raises (Z * onAxes (long k hk).emb (K.paint (long k hk).emb (P.length k)).mask)
      total (-P.cap B) := by
  have single (j : ℕ) (hj : j < (p : ℕ)) :
      F.geo.Raises (Z * onAxes (link j hj).emb (K.paint (link j hj).emb (P.width j)).mask)
        total (-P.cap B) :=
    hz.zero_mul ((F.loss_onAxes_iff _ (K.paint _ _).mask_supported).mp
      ((K.mask_loss _ _).mono (mul_le_mul_of_nonneg_left (P.width_le j) K.pos.le)))
  induction k with
  | zero =>
    rw [long_zero, length_zero]
    exact single _ hk
  | succ k ih =>
    have sw := hs.mono (Nat.le_succ _)
    rw [length_succ, K.add.factor (spans hk) (hs.first_link hk)
      (sw.endpoint (shorter hk)), mul_add]
    exact (single _ hk).add (ih (shorter hk) sw)

end Plan

variable [Length.Complete C] {G : Grid (End X)} {W : Weft G} {F : G.Frame (V p)}
  {B : ℝ} (K : Colors p W F B)

abbrev pairGeo (F : G.Frame (V p)) := (F.along (ends p).emb).geo
abbrev endMask (r : ℝ) := (K.paint (ends p).emb r).mask

namespace Plan

variable (P : Plan p)

lemma route_loss :
    F.geo.Raises (P.route (W.net F) * onAxes (ends p).emb (endMask K P.r))
      total (-P.cap B) := by
  rw [← P.length_full]
  exact P.path_loss K (P.route_filtered (W.net F)) (highest_lt p) (P.saturated _ _)

lemma coarse_out {x t} (hx : (pairGeo F).Depth x t) :
    ∀ᶠ v in (pairGeo F).supp ((endMask K P.r).act x), v ∈ P.coarse (t - B * P.r) := by
  simp only [coarse, Zone.mem_inf, eventually_and]
  refine ⟨(K.mask_loss _ _).depth hx, ?_⟩
  have rg := (K.paint (ends p).emb P.r).mask_range
  rw [Grid.Frame.strip_eq] at rg
  rw [(pairGeo F).zone, ← LM.act_mul, endMask, rg]

/-- Compare output to gap on the endpoint pair. -/
lemma gap_test (found : Found (W.net F) (phase p P.h))
    {t u} (hu : u + highest p * P.step ≤ t - P.cap B) {x}
    (hx : (pairGeo F).Depth x t)
    (gap : ((pairGeo F).cut (P.slit (t-B*P.r) (t-P.cap B))).act
      ((endMask K P.r).act x) = 0) :
    (pairGeo F).Depth ((endMask K P.r).act x) u := by
  apply (F.insert_zone (ends p).emb (s := high total u) (m := 0)).mp
  refine P.detect (W.net F) found (s := t-B*P.r) hu ?_ ?_
  · apply (F.insert_zone (ends p).emb).mpr
    simp only [Zone.mem_inf, Zone.mem_compl, eventually_and]
    exact ⟨P.coarse_out K hx, (pairGeo F).outside.mpr gap⟩
  · intro a
    have hx' := P.high_core F.geo
      ((F.insert_zone (ends p).emb (s := high total t) (m := 0)).mpr hx) a
    have c : Commute (onAxes (ends p).emb (endMask K P.r)) ((W.net F).cut (P.core a)) :=
      P.commute_core F.geo (fun _ h => F.level_spectator _
        (K.paint _ _).mask_supported (((ends p).away_iff _).mp h)) a
    rw [← LM.act_onAxes_insert, exchange c.symm, ← LM.act_mul]
    exact ((P.route_loss K).depth hx').mono (by linarith)

/-! ## Rank estimate and limit -/

/-- Across a drop larger than path loss plus spectator variation,
the rank of a block is bounded by the length of the gap. -/
lemma rank_bound (found : Found (W.net F) (phase p P.h))
    {t u} (hu : u + highest p * P.step ≤ t - P.cap B)
    {i o : Zone Bool} (bi : i.Bdd)
    (hi : i ≤ high total t) (ho : o ≤ (high total u)ᶜ)
    {d} (rank : RankEq ((pairGeo F).cut o * endMask K P.r * (pairGeo F).cut i).act d) :
    d ≤ (pairGeo F).density * (highest p * P.step) * (B*P.r - P.cap B) := by
  have slit := P.slit_rank (pairGeo F) (sub_le_sub_left (P.cap_le K.pos.le) t)
  rw [sub_sub_sub_cancel_left] at slit
  obtain ⟨g,hg⟩ := slit.sandwich_comp ((pairGeo F).rank_cut bi) (endMask K P.r).act
  refine le_trans (hg.ge_of_ker_le rank ?_) (hg.le_comp_left slit)
  intro x hx
  rw [LinearMap.mem_ker, LM.act_mul, LM.act_mul]
  have hy := P.gap_test K found hu
    (((pairGeo F).supp_cut i x).mono fun _ h => hi h) hx
  exact (pairGeo F).outside.mp (hy.eventually.mono fun _ hv h => (ho h) hv)

end Plan

open scoped Topology

lemma block_zero {h t u} (hh : 0 < h) (found : Found (W.net F) (phase p h))
    (hu : u < t - B*h) {i o : Zone Bool} (bi : i.Bdd) (bo : o.Bdd)
    (hi : i ≤ high total t) (ho : o ≤ (high total u)ᶜ) :
    (pairGeo F).cut o * endMask K (p*h) * (pairGeo F).cut i = 0 := by
  let P (j : ℕ) : Plan p :=
    { h := h
      pos := hh
      n := (p : ℕ) ^ (j+1)
      large := by
        calc
          (p : ℕ) = (p : ℕ)^1 := (pow_one _).symm
          _ ≤ _ := pow_le_pow_right₀ p.prop.pos (by omega)
      pow := ⟨_,rfl⟩ }
  have step : Tendsto (fun j => (P j).step) atTop (𝓝 0) := by
    simp only [Plan.step, P, Nat.cast_pow]
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
      (prime_gt_one p)).comp (tendsto_add_atTop_nat 1))
  have cost : Tendsto (fun j => (P j).cap B) atTop (𝓝 (B*h)) := by
    simpa only [Plan.cap, P, add_zero] using (step.const_add h).const_mul B
  have error : Tendsto (fun j => (highest p : ℝ) * (P j).step) atTop (𝓝 0) := by
    simpa using step.const_mul (highest p : ℝ)
  have limit : Tendsto
      (fun j => (pairGeo F).density * (highest p * (P j).step) * (B*(p*h) - (P j).cap B))
      atTop (𝓝 0) := by
    simpa using (error.const_mul (pairGeo F).density).mul (cost.const_sub (B*(p*h)))
  obtain ⟨d,hd⟩ : ∃ d, RankEq
      ((pairGeo F).cut o * endMask K (p*h) * (pairGeo F).cut i).act d := by
    rw [mul_assoc, LM.act_mul_eq, LM.act_mul_eq]
    exact ((pairGeo F).rank_cut bo).sandwich_comp ((pairGeo F).rank_cut bi) _
  have dz : d ≤ 0 := by
    apply ge_of_tendsto limit
    filter_upwards [(error.const_add u).eventually_lt (cost.const_sub t) (by simpa)] with j hj
    exact (P j).rank_bound K found hj.le bi hi ho hd
  apply LM.act_ext
  intro x
  rw [hd.eq_zero.mp (le_antisymm dz hd.nonneg), LM.act_zero]
  rfl

/-- Loss bound assuming we can find the phase in grading. -/
theorem endpoint_loss {h} (hh : 0 < h) (found : Found (W.net F) (phase p h)) :
    Loss (F.along (ends p).emb) (endMask K (p*h)) (B*h) := by
  rw [loss_iff]
  apply Geometry.raises_of_lt
  intro d hd
  rw [Geometry.raises_zero_iff]
  intro t
  let D := pairGeo F
  let a : Zone Bool := high total t
  let b : Zone Bool := (high total (t+d))ᶜ
  change D.cut b * _ * D.cut a = 0
  apply LM.ext
  intro m n
  have z := block_zero K hh found (t := t) (u := t+d) (by linarith)
    (i := a ⊓ cell D.c n) (o := cell D.c m ⊓ b)
    ((bdd_cell _ _).mono inf_le_right) ((bdd_cell _ _).mono inf_le_left)
    inf_le_left inf_le_right
  rw [Geometry.cut_inf, Geometry.cut_inf, D.cut_cell, D.cut_cell,
      ← mul_assoc, mul_assoc (LM.delta m), mul_assoc (LM.delta m)] at z
  simpa only [LM.entry_mul_delta, LM.entry_delta_mul, _root_.ite_true]
    using congrArg (fun Z => Z.entry m n) z

end Girth
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
