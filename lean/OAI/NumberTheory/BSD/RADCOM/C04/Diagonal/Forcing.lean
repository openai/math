module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Panel
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Contacts
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import Mathlib.Tactic.LinearCombination

/-!
# Diagonal forcing

We fix anchors of sufficient total weight, and also a vertical motion
panel with rounded depths. For a single moving rectangle in this panel,
contacts with the anchors and the light estimate show that its miss
dimension tends to zero. This then holds for the whole moving block.
The local cloud law suffices to conclude that the anchors force the
fixed target rectangles.

We do not need specialization to distribute over arbitrary products of
meets, nor even exact specialization for the staircases: contacts with
anchors are applied to individual moving rectangles.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo

open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Zonal] {E : Curve}

omit [W.Zonal] in
private theorem reg_inf' {ι : Type} {s : Finset ι} (hs : s.Nonempty)
    {A : W.C.Ob} {f : ι → W.G.Cut} (hf : ∀ i ∈ s, W.Reg A (f i)) :
    W.Reg A (s.inf' hs f) :=
  Finset.inf'_induction hs _ (fun _ h _ k => h.inf k) hf

omit [W.Zonal] in
private theorem gap_small {ι : Type} {s : Finset ι} (hs : s.Nonempty)
    (X : W.G.Cut) (f : ι → ℕ → W.G.Cut)
    (hf : ∀ i ∈ s, Tendsto (fun n => gap X (f i n)) highFilter (𝓝 0)) :
    Tendsto (fun n => gap X (s.inf' hs fun i => f i n)) highFilter (𝓝 0) := by
  let p (g : ℕ → W.G.Cut) := Tendsto (fun n => gap X (g n)) highFilter (𝓝 0)
  suffices p (s.inf' hs f) by simpa only [p, Finset.inf'_apply]
  refine Finset.inf'_induction hs f ?_ hf
  unfold p
  intro a ha b hb
  have h := ha.add hb
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => gap_nonneg ..) (fun n => by simpa using gap_inf_le X X (a n) (b n))

private theorem exists_panel (D : Duo W E) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ I : D.Panel, I.t = t ∧ I.margin = ε := by
  have h := div_pos hε D.B.nuLo_pos
  obtain ⟨s,hs,hr⟩ := Stair.exists_rounded.{1} D.B.h_nonneg (t / D.B.nuLo) h
    (fun y => ∃ q : ℚ, y = D.a * q) (by
      intro x
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
        (div_lt_div_of_pos_right (lt_add_of_pos_right x (half_pos h)) D.v.apos)
      exact ⟨_, ⟨(div_le_iff₀' D.v.apos).mp hq.le,
        (le_div_iff₀' D.v.apos).mp hq'.le⟩, q, rfl⟩)
  exact ⟨⟨t,ε,s,hs,hr⟩, rfl, rfl⟩

variable {D : Duo W E}

namespace Panel
variable (I : D.Panel)

private theorem bound (r) (hr : r ∈ I.stair.steps) :
    D.B.nuLo * (r.1+r.2) ≤ I.t + I.margin :=
  (le_div_iff₀' D.B.nuLo_pos).mp (by rw [add_div]; exact I.good.bounds _ hr)

public theorem reg_vert {P} (hp : P ∈ E.labels) : W.Reg D.V.amb (I.vert P) :=
  reg_inf' I.stair.nonempty
    (fun _ hr => (D.v.reg_age (I.good.times _ hr)).sup (D.v.reg hp _))

public theorem reg_block {P} (hp : P ∈ E.labels) (z : ℝ) :
    W.Reg D.amb (I.block P z) :=
  D.reg_cross (I.reg_vert hp) (D.h.reg ..)

private theorem block_eq {P} (hp : P ∈ E.labels) (z : ℝ) :
    I.block P z = I.stair.steps.inf' I.stair.nonempty
      (fun r => D.rect r.1 P r.2 z) :=
  Ob.cross_finset_inf'_left _
    (fun _ hr => ((D.v.reg_age (I.good.times _ hr)).sup (D.v.reg hp _)).le)
    (D.h.reg ..).le

private theorem barrier {P} (hp : P ∈ E.labels) (z : ℝ) :
    Barrier D.flag (fun y => D.dual P y z) D.B.h
      ((I.t+I.margin)/D.B.nuLo) (I.block P z) := by
  rw [I.block_eq hp]
  apply Barrier.inf'
  intro r hr
  rw [← D.rect_eq]
  exact Barrier.rect D.flag_anti
    (fun _ _ h => D.cross_mono (D.v.anti hp h) le_rfl)
    (I.good.times _ hr) ((le_div_iff₀' D.B.nuLo_pos).mpr (I.bound _ hr))

variable [Accounts] [Quota] [PanelTheory]

/-- Moving block miss estimate, given anchors with enough rates. -/
private theorem moving_gap
    {ι : Type} [Fintype ι] (R : ι → E.Point KB)
    (hr : Function.Injective R) (hmem : ∀ i, R i ∈ E.labels)
    (J : ι → D.Panel) (z δ : ι → ℝ)
    (hd : ∀ i, 0 < δ i) (hs : D.L < ∑ i, δ i)
    {e : ℝ} (he : 0 < e) (he' : e < D.c) (hz : ∀ i, e + δ i ≤ z i)
    (ht : ∀ i, I.t + I.margin + δ i ≤ (J i).t)
    {X} (hx : W.Reg D.amb X) (ha : ∀ i, X ≤ (J i).block (R i) (z i))
    (m : Move E) :
    Tendsto (fun n => gap X (I.block (m.point n) e)) highFilter (𝓝 0) := by
  simp_rw [I.block_eq (m.mem _)]
  apply gap_small I.stair.nonempty X (fun r n => D.rect r.1 (m.point n) r.2 e)
  intro r hrow
  have hv := I.good.times r hrow
  refine anchor_gap (m := m) hx D.Ps R hr δ hd hs
    (fun n => D.reg_rect hv (m.mem n) ..) ?_ ?_
  · obtain ⟨q,hq⟩ := I.rounded r hrow
    rw [hq]
    exact (D.light r.1 hv q m).tensor (D.h.light m he he')
      (fun n => (D.v.reg_age hv).sup (D.v.reg (m.mem n) _))
      (fun _ => D.h.reg ..) (fun n => D.reg_rect hv (m.mem n) ..)
  intro i n F hm hr p hp s l hl heq
  exact PanelTheory.anchor (J i) (m.mem n) (hmem i) hv he (hd i) (hz i)
    ((add_le_add (I.bound _ hrow) le_rfl).trans (ht i))
    hx (ha i) hp s hm hr hl heq

omit [Quota] in
private theorem force {X} (hx : W.Reg D.amb X)
    {e : ℝ} (he : 0 < e)
    (hg : ∀ m : Move E,
      Tendsto (fun n => gap X (I.block (m.point n) e)) highFilter (𝓝 0))
    {R} (hr : R ∈ E.labels) {h y z} (hh : h ∈ D.region) (hy : 0 ≤ y)
    (ht : D.B.nuLo * (h+y) + z < I.t) :
    X ≤ D.rect h R y z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [rect, D.small_horizontal _ hz, D.cross_full' ((D.v.reg_age hh).sup (D.v.reg hr y)).le]
    exact hx.le
  let d := I.t - D.B.nuLo * (h+y)
  have hd : z < d := lt_sub_iff_add_lt'.mpr ht
  obtain ⟨k,hk⟩ := exists_nat_gt (d/e)
  refine cloud_forces hx (D.reg_rect hh hr y z) D.Ps k hr
    (sub_pos.mpr hd) (sub_le_self _ hz.le)
    (fun P => I.block P e) (fun _ h => I.reg_block h e) hg ?_
  intro P hP p hp F s l hr' hP' hl hc
  have hh' := PanelTheory.cloud I hr hP hh hy hz hd ((div_lt_iff₀ he).mp hk) he
    (by dsimp only [d]; linarith only)
    hp s hr' hP' hl hc
  exact hh'

end Panel

private theorem slack {ι : Type} [Fintype ι] (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) {L c : ℝ} (hs : L < ∑ i, d i) (hc : 0 < c) :
    ∃ e : ℝ, 0 < e ∧ e < c ∧ (∀ i, 0 < d i - 3*e) ∧ L < ∑ i, (d i - 3*e) := by
  have him i : Tendsto (fun e : ℝ => d i - 3*e) (𝓝[>] 0) (𝓝 (d i)) := by
    simpa using (tendsto_const_nhds (x := d i)).sub
      ((show Tendsto id (𝓝[>] 0) (𝓝 (0:ℝ)) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul 3)
  have hp : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, 0 < d i - 3*e :=
    eventually_all.mpr fun i => (him i).eventually (lt_mem_nhds (hd i))
  have h := (tendsto_finsetSum Finset.univ fun i _ => him i).eventually (lt_mem_nhds hs)
  exact ((show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and
    (Eventually.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)) (hp.and h))).exists

public theorem provideForcing [Accounts] [Quota] [PanelTheory] : ForceTheory where
  forces {W} _ {E} D := by
    intro T s d hd hs
    have Lpos : 0 < D.L := add_pos (mul_pos D.B.nuHi_pos D.v.apos) D.h.pos
    have hne : s.Nonempty := by
      by_contra h
      exact not_le_of_gt (show 0 < ∑ i ∈ s, d i from Lpos.trans hs)
        (by rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty])
    let R (i : s) := i.val.val
    have hr : Function.Injective R :=
      Subtype.val_injective.comp Subtype.val_injective
    have hmem (i : E.dyadic) := E.dyadic_labels i.property
    have hs' : D.L < ∑ i : s, d i := by simpa [Finset.sum_attach] using hs
    obtain ⟨e,he,he',hd',hs''⟩ := slack _ (fun i : s => hd i i.property) hs' D.h.pos
    obtain ⟨I,hi,hie⟩ := exists_panel D (T+e) he
    choose J hj hje using fun i => exists_panel D (T+d i-e) he
    let K i := (J i).block i.val (d i)
    have hk i : W.Reg D.amb (K i) := (J i).reg_block (hmem i) _
    refine ⟨K,fun i _ => ⟨by rw [D.flag_zero]; exact (hk i).le, ?_⟩, ?_⟩
    · simpa only [hj i, hje i, sub_add_cancel] using (J i).barrier (hmem i) (d i)
    let X := s.inf' hne K
    have hx : W.Reg D.amb X := reg_inf' _ (fun i _ => hk i)
    have hgap := I.moving_gap R hr (fun i => hmem i) (fun i => J i)
      (fun i => d i) (fun i => d i - 3*e) hd' hs'' he he'
      (fun i => by linear_combination 2*he)
      (fun i => by rw [hi,hie,hj]; exact le_of_eq (by ring))
      hx (fun i => Finset.inf'_le _ i.property)
    intro Y hY i y z h hy hz hh ht
    rw [D.rect_eq]
    exact (Finset.le_inf' _ _ hY).trans (I.force hx he hgap (hmem i) hh hy
      (ht.trans_lt (by rw [hi]; exact lt_add_of_pos_right _ he)))

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo
