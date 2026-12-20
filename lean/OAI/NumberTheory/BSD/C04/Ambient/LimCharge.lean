module

public import OAI.NumberTheory.BSD.C04.Ambient.Charge
public import OAI.NumberTheory.BSD.C04.Ambient.Model
public import OAI.NumberTheory.BSD.C04.RLim.Surj

/-!
# Limit charges

Strong representatives on the restricted lattices. No local lattice
in rank limit needed.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.BSD.C02 Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RLim

open C04

variable {ι : Type*} {u : Ultrafilter ι} {k : ι → ℝ}
variable {L : ι → Type*} [∀ i, RankLat (L i)] {K : Type*} [RankLat K]
variable {r : RLim u k L K} {q : ∀ i, L i → F (L i) → ℝ}
variable {x : ∀ i, L i} {z : ∀ i, F (L i)} {z' : F K}

lemma FLim2.tendsto_bid (h : r.FLim2 z z') (x : ∀ i, L i) :
    Tendsto (fun i => k i * bid (x i) (z i)) u (𝓝 (bid (r.lim x) z')) :=
  (r.FLim2_indic x).tendsto_pair h


private lemma ch_tendsto (hq : ∀ᶠ i in u, IsCh (q i))
    (hz : r.FLim2 z z') (nz : ∀ i, 0 ≤ z i) (x : ∀ i, L i) :
    Tendsto (fun i => k i * q i (x i) (z i)) u
      (𝓝 (limUnder u (fun i => k i * q i (x i) (z i)))) := by
  refine ultra_tendsto ⟨0,eventually_map.mpr ?_⟩ ⟨len z' + 1, eventually_map.mpr ?_⟩
  · filter_upwards [hq, r.nonneg] with i h hk
    exact mul_nonneg hk (h.nonneg _ (nz i))
  · filter_upwards [hq, r.nonneg,
      hz.tendsto_len.eventually (ge_mem_nhds (lt_add_one _))] with i h hk hi
    exact (mul_le_mul_of_nonneg_left (h.le_len _ (nz i)) hk).trans hi

private lemma ch_le (hq : ∀ᶠ i in u, IsCh (q i))
    {w : ∀ i, F (L i)} (hz : r.FLim2 z z') (nz : ∀ i, 0 ≤ z i)
    (hw : r.FLim2 w z') (nw : ∀ i, 0 ≤ w i)
    {y : ∀ i, L i} (he : r.lim x = r.lim y) :
    limUnder u (fun i => k i * q i (x i) (z i)) ≤
      limUnder u (fun i => k i * q i (y i) (w i)) := by
  have nz' := r.FLim2_zero.le hz (.of_forall nz)
  rw [← sub_nonpos, ← gap_self z']
  apply ge_of_tendsto (tendsto_const_nhds.gap (bt_tight z').tendsto_clip)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hl : anchor (-t) ≤ z' ⊓ anchor t := by
    have d : anchor (-t) ≤ (0 : F K) := by rw [← anchor_zero]; exact anchor_mono (neg_nonpos.mpr ht)
    exact d.trans (le_inf nz' (anchor_nonneg ht))
  have h := ((hz.tendsto_gap (hw.inf (r.FLim2_anchor t)))).add
    ((r.tendsto_gap x y).const_mul t)
  rw [he, gap_self, mul_zero, add_zero] at h
  rw [clip, sup_eq_left.mpr hl]
  refine le_of_tendsto_of_tendsto ((ch_tendsto hq hz nz x).sub (ch_tendsto hq hw nw y)) h ?_
  filter_upwards [hq, r.nonneg] with i hi hk
  rw [← mul_sub, mul_left_comm t, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hi.diff ht (nz i) (nw i) _ _) hk

variable [UFree u]

/-- Charge against the positive part of a reference. -/
def limCh (r : RLim u k L K) (q : ∀ i, L i → F (L i) → ℝ) (x : K) (z : F K) : ℝ :=
  limUnder u (fun i => k i * q i (r.rep x i) (r.frep (z ⊔ 0) i ⊔ 0))

lemma tendsto_ch' (hq : ∀ᶠ i in u, IsCh (q i))
    (hz : r.FLim2 z z') (x : ∀ i, L i) :
    Tendsto (fun i => k i * q i (x i) (z i ⊔ 0)) u (𝓝 (r.limCh q (r.lim x) z')) := by
  have hv := hz.sup r.FLim2_zero
  have hw := (r.FLim2_frep (z' ⊔ 0)).sup r.FLim2_zero
  rw [sup_eq_left.mpr le_sup_right] at hw
  have nz (i) : 0 ≤ z i ⊔ 0 := le_sup_right
  have nw (i) : 0 ≤ r.frep (z' ⊔ 0) i ⊔ 0 := le_sup_right
  rw [limCh, le_antisymm (ch_le hq hw nw hv nz (r.lim_rep (r.lim x)))
    (ch_le hq hv nz hw nw (r.lim_rep (r.lim x)).symm)]
  exact ch_tendsto hq hv nz x

lemma tendsto_ch (hq : ∀ᶠ i in u, IsCh (q i))
    (hz : r.FLim2 z z') (nz : ∀ i, 0 ≤ z i) (x : ∀ i, L i) :
    Tendsto (fun i => k i * q i (x i) (z i)) u (𝓝 (r.limCh q (r.lim x) z')) :=
  (tendsto_ch' hq hz x).congr fun i => by rw [sup_eq_left.mpr (nz i)]


lemma surj_FLim2_nonneg (r : RLim u k L K) (hz : 0 ≤ z') :
    ∃ z, r.FLim2 z z' ∧ ∀ i, 0 ≤ z i := by
  have h := (r.FLim2_frep z').sup r.FLim2_zero
  rw [sup_eq_left.mpr hz] at h
  exact ⟨_, h, fun _ => le_sup_right⟩

lemma isCh_lim (r : RLim u k L K) (hq : ∀ᶠ i in u, IsCh (q i)) : IsCh (r.limCh q) where
  bot z := by
    rw [← r.lim_bot]
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_ch' hq (r.FLim2_frep z) _)
      tendsto_const_nhds (hq.mono fun i hi => ?_)
    dsimp only; rw [hi.bot, mul_zero]
  top hz := by
    obtain ⟨z, hz', nz⟩ := r.surj_FLim2_nonneg hz
    rw [← r.lim_top]
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_ch hq hz' nz _) hz'.tendsto_len
      (hq.mono fun i hi => by dsimp only; rw [hi.top (nz i)])
  anchor_eq ht x := by
    obtain ⟨x,rfl⟩ := r.surj x
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_ch hq (r.FLim2_anchor _) (fun _ => anchor_nonneg ht) x)
      ((r.tendsto_len x).const_mul _)
      (hq.mono fun i hi => by dsimp only; rw [hi.anchor_eq ht, mul_left_comm])

  inc {x y z w} hx hz := by
    obtain ⟨y,rfl⟩ := r.surj y
    obtain ⟨x,rfl,le⟩ := r.surj_below hx
    have a := r.FLim2_frep z
    have b := a.sup (r.FLim2_frep w)
    rw [sup_eq_right.mpr hz] at b
    refine le_of_tendsto_of_tendsto ((tendsto_ch' hq a y).sub (tendsto_ch' hq a x))
      ((tendsto_ch' hq b y).sub (tendsto_ch' hq b x)) ?_
    filter_upwards [hq,r.nonneg] with i hi hk
    rw [← mul_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hi.inc (le i) (sup_le_sup le_sup_left le_rfl)) hk
  bid_le x z := by
    obtain ⟨x,rfl⟩ := r.surj x
    have a := r.FLim2_frep z
    refine le_of_tendsto_of_tendsto (a.tendsto_bid _) (tendsto_ch' hq a x) ?_
    filter_upwards [hq,r.nonneg] with i hi hk
    exact mul_le_mul_of_nonneg_left ((hi.bid_le ..).trans (hi.mono _ le_sup_left)) hk
  stack {t} ht {z w} nz hzt nw x := by
    obtain ⟨x,rfl⟩ := r.surj x
    rw [← anchor_zero] at nz
    obtain ⟨z,hz,p⟩ := r.surj_FLim2_cap ht ⟨nz,hzt⟩
    obtain ⟨w,hw,nw⟩ := r.surj_FLim2_nonneg nw
    have nz (i) : 0 ≤ z i := by simpa using (p i).1
    refine le_of_tendsto_of_tendsto ((tendsto_ch hq hz nz x).add (tendsto_ch hq hw nw x))
      ((tendsto_ch hq (hz.sup hw) (fun i => (nz i).trans le_sup_left) x).add
        (hw.inf (r.FLim2_anchor t)).tendsto_len) ?_
    filter_upwards [hq,r.nonneg] with i hi hk
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hi.stack ht (nz i) (p i).2 (nw i) _) hk

end OAI.NumberTheory.BSD.RLim


namespace OAI.NumberTheory.BSD.C04

namespace CA

variable {K : NF} (A : CA K) (v : Sector)

/-- Average charge against specialization of a reference. -/
def avCh (x : A.L) (z : F A.L) : ℝ :=
  v.avg K (fun w => charge (A.R w) (indic x) (A.R w z))

lemma solar (w) : OrderedSolar (A.R w) := A.arith.ordered w

lemma isCh_avCh (h : v.F ≤ K) : IsCh (A.avCh v) :=
  .average (v.avg K) v.avg_mono (v.avg_const h) (fun w => .solar (A.solar w))

lemma avCh_indic {d : ℝ} (hd : 0 ≤ d) (x y) :
    A.avCh v x (dil d (indic y)) = A.sectorOverlap v d y x := by
  unfold avCh sectorOverlap
  exact congrArg _ (funext fun w =>
    (A.solar w).charge_ind x hd ((A.isSpec w).cap y hd))

/-- Same after changing score units: new number = s × old. -/
def unitCh (s : ℝ) (x : A.L) (z : F A.L) : ℝ :=
  s * A.avCh v x (dil s⁻¹ z)

lemma isCh_unitCh (h : v.F ≤ K) {s} (hs : 0 < s) : IsCh (A.unitCh v s) :=
  (A.isCh_avCh v h).scale hs

/-- After restriction. -/
def subCh (s : ℝ) (C : A.L) (x : Set.Iic C) (z : F (Set.Iic C)) : ℝ :=
  A.unitCh v s x (padPos z)


lemma isCh_subCh (h : v.F ≤ K) {s} (hs : 0 < s) (C) : IsCh (A.subCh v s C) :=
  (A.isCh_unitCh v h hs).restrict C

lemma subCh_indic {s} (hs : 0 < s) (C) {d : ℝ} (hd : 0 ≤ d) (x y) :
    A.subCh v s C x (dil d (indic y)) = s * A.sectorOverlap v (d / s) y x := by
  rw [subCh, padPos_dil_indic, unitCh, ← dil_mul (inv_pos.mpr hs).le hd, ← div_eq_inv_mul,
    A.avCh_indic v (div_nonneg hd hs.le)]

end CA

/-- Compatibility of a charge with local overlaps. -/
structure LocalCh {V : Type*} (A : Ambient V) (v : V) (q : A.L → F A.L → ℝ) : Prop
    extends IsCh q where
  charge_indic {d : ℝ} (hd : 0 ≤ d) (x y) :
    q x (dil d (indic y)) = A.overlap v d y x

namespace AmbientModel

variable {ι : Type} {u : Ultrafilter ι} {K : ι → NF}
variable {A : ∀ i, CA (K i)} {k s : ι → ℝ} {C : ∀ i, (A i).L}
variable (M : AmbientModel u A k s C) (v : Sector)

include M in
lemma event_isCh : ∀ᶠ i in u, IsCh ((A i).subCh v (s i) (C i)) :=
  (M.exhausts v.F).mono fun i hi => (A i).isCh_subCh v hi (M.s_pos i) _

variable [UFree u]

def ch : M.a.L → F M.a.L → ℝ :=
  M.r.limCh (fun i => (A i).subCh v (s i) (C i))


lemma tendsto_ch {z : ∀ i, F (Set.Iic (C i))} {z'}
    (hz : M.r.FLim2 z z') (nz : ∀ i, 0 ≤ z i) (x : ∀ i, Set.Iic (C i)) :
    Tendsto (fun i => k i * (A i).subCh v (s i) (C i) (x i) (z i)) u
      (𝓝 (M.ch v (M.r.lim x) z')) :=
  RLim.tendsto_ch (M.event_isCh v) hz nz x

lemma isCh : IsCh (M.ch v) := M.r.isCh_lim (M.event_isCh v)

lemma localCh : LocalCh M.a v (M.ch v) where
  toIsCh := M.isCh v
  charge_indic {d} hd x y := by
    obtain ⟨x,rfl⟩ := M.r.surj x
    obtain ⟨y,rfl⟩ := M.r.surj y
    refine tendsto_nhds_unique_of_eventuallyEq
      (M.tendsto_ch v ((M.r.FLim2_indic y).dil d) (fun i => ?_) x)
      (M.tendsto_overlap v d y x) (.of_forall fun i => ?_)
    · exact (dil_zero d (X := F (Set.Iic (C i)))).ge.trans (dil_mono d (ind_nonneg _))

    · dsimp only
      rw [(A i).subCh_indic v (M.s_pos i) _ hd, mul_assoc]

end AmbientModel

end OAI.NumberTheory.BSD.C04
