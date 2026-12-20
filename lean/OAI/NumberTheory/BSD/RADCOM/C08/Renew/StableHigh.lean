module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.StableUpper
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Local
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Arrows
import OAI.NumberTheory.BSD.RADCOM.Cat.ArrSub
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-!
# Testing rank via high crossings: local masking

* The image `N(x)` across a crossing splits under all masks in the high box.
  Check at each evaluation via the transport law.
* On a small mask in a thin high box, specialized `U` lies nearly in
  a coefficient cylinder. We deduce the high gap bound (`highGap`)
  for this mask, then add up.
-/
namespace OAI.NumberTheory.BSD.RADCOM.Renew.StableProof
noncomputable section
open Sheet OAI.NumberTheory.HeckeWeil.AR Coh

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  {p : Nat.Primes} {d h : ℝ} {B A : Box}
  {C : W.C.Ob} {F : PhaseRF W S G} {Y : Z G → W.G.Cut} {U : Box → ℝ → W.G.Cut}


open Arr Ob PhaseRF Place
local notation "v" => W.place p
local notation "q" => W.charge
variable {w ε δ : ℝ} {x : ℝ → W.G.Cut}

section Transport
variable [EvalTheory] {R : Rotation (W.evalBase S) G}

private theorem eval_le (hd : 0 ≤ d) {X Z : W.C.Cut} {D : W.C.Ob}
    {f : W.C.Arr} (hf : f.tgt = (v).red d D)
    (hz : Z ≤ ((v).red d D).full)
    (H : ∀ ω : (v).Ev, ∃ g, f.Par g ∧ ω.len.arr (f - g) = 0 ∧ g.map X ≤ Z) :
    f.map X ≤ Z := by
  have hsup := sup_le (show f.map X ≤ ((v).red d D).full by wt) hz
  rw [← sup_eq_right]
  refine (((v).tor_red hd D).strict.eq_of_eq hsup le_sup_right ?_).symm
  suffices hc : (fun ω : (v).Ev => ω.len Z) = fun ω : (v).Ev => ω.len (f.map X ⊔ Z) by
    have i := congrArg (fun F => MeasureTheory.integral (v).law F) hc
    rwa [(v).integral_len ((v).local_red hd D) hz,
      (v).integral_len ((v).local_red hd D) hsup, W.place_weight, div_one, div_one] at i
  funext ω
  have r := ω.local_full ((v).local_red hd D)
  obtain ⟨g, eq, zero, le⟩ := H ω
  refine le_antisymm (ω.len.mono (r.of_le hsup) le_sup_right) ?_
  have i : ω.len.Local (f-g).im := r.of_le (by wt)
  refine le_trans (ω.len.mono (i.sup (r.of_le hz)) ?_) ?_
  · apply sup_le _ le_sup_right
    nth_rw 1 [← add_to_sub eq]
    exact (map_add_le ..).trans (sup_le_sup (map_le_im ..) le)
  · exact (ω.len.sup_le_sum i (r.of_le hz)).trans (by unfold LocLen.arr at zero; rw [zero, zero_add])

private theorem stableN (hr : F.Ready R) (hx : F.Stable B x)
    (hp : p ∈ S) (hd : 0 ≤ d) (ha : Box.Cross p d B A)
    {m} (hm : MeasurableSet m) :
    (F.loc p d A w m).map (N F.fam p d B A w (x w)) ≤ N F.fam p d B A w (x w) := by
  obtain ⟨n, hn, -⟩ := id ha
  rw [N, ← map_comp]
  refine eval_le hd (p := p) (D := F.fam.S A w) (by wt) (by wt) ?_
  intro ω
  refine ⟨_, ?_, hr.transport.loc_cross hp hd ω ha hn w hm, ?_⟩
  · exact ⟨by wt, by wt⟩
  · rw [map_comp]
    apply map_mono
    have mt := hm.preimage (measurable_id'.mul_const
      ((R.α ⟨⟨p,hp⟩, ω⟩ ^ n)⁻¹))
    exact (hr.specializes hp hd B w mt).map_spec (W.extended _)
      (hx.reg w).le (hx.reg w).le (hx.mask w mt)

end Transport

/-- Specialize leakage through a cylinder, then charge the part of the
coefficient cylinder above a larger local cut. -/
private theorem local_leak {D : W.C.Ob} {V K y : W.G.Cut} {T : W.C.Cut}
    (hv : (v).Dom (D * C) V) (hk : (v).Dom D K) (hy : (v).Dom C y)
    (hd : 0 ≤ d) (ht : T ≤ ((v).red d D).full) (hkt : (v).spec d D K ≤ T) :
    (q).gap ((v).spec d (D * C) V) (T * C.full) ≤
      d * gap V (W.cyl D C K y) + (q ((v).red d D).full - q T) * len y := by
  have str := ((v).tor_red hd (D*C)).strict
  refine (str.gap_triangle (hv.spec_le hd) (hy.dress_le hd ht) _).trans (add_le_add ?_ ?_)
  · refine (str.gap_anti_right (hv.spec_le hd) ((v).dress_mono _ _ _ _ hkt)).trans ?_
    rw [hk.dress_spec hd hy]
    simpa only [W.place_weight, one_mul] using hv.gap_spec_le hd (hk.cyl hy)
  · have eq : T * ((v).red d C).full = T * C.full := by
      rw [red, full_mul, ← mul_assoc, ← ((v).central_tape d).full_comm,
        ((v).killed_red hd D).tape_mul ht]
    rw [(q).gap_of_ge (eq ▸ (le_sup_left : T * ((v).red d C).full ≤ (v).dress d D C y T)),
      hy.charge_dress hd hk.bundle ht, W.charge_mul_full ht hy.bundle,
      ((v).tor_red hd D).cut ht, Cut.len_bot]
    exact le_of_eq (by ring)

section MaskAdd
open Set

/-- On one mask, charge the part above the cut with coefficient h.
Allow extra leakage proportional to mask length. -/
private def Bound (C D : W.C.Ob) (V Z : W.C.Cut) (h ε : ℝ) (g : W.C.Arr) : Prop :=
  (q).gap V (g.comap Z * C.full) ≤
    (q D.full - q (g.comap Z)) * h + ε * (q D.full - q g.ker)

omit [W.Here] in
private theorem union_bound {D : W.C.Ob} {f : Set (Z G) → W.C.Arr} {V Z : W.C.Cut}
    (mask : Masks D f) (hc : W.Bundle C) (hv : (q).Strict V)
    (hz : Z ≤ D.full) (stable : ∀ m, MeasurableSet m → (f m).map Z ≤ Z)
    {m n} (hm : MeasurableSet m) (hn : MeasurableSet n) (hd : Disjoint m n)
    (bm : Bound C D V Z h ε (f m)) (bn : Bound C D V Z h ε (f n)) :
    Bound C D V Z h ε (f (m ∪ n)) := by
  have on := mask.on
  have ks : (f m).ker ⊔ (f n).ker = D.full := by
    rw [← mask.ker_inter hm hn, disjoint_iff_inter_eq_empty.mp hd, mask.empty, ker_zero]
  have ts : (f m).comap Z ⊔ (f n).comap Z = D.full :=
    le_antisymm (sup_le (by wt) (by wt)) (ks.ge.trans
      (sup_le_sup (comap_mono _ bot_le) (comap_mono _ bot_le)))
  have sub : ∀ s, MeasurableSet s → s ⊆ m ∪ n → (f (m ∪ n)).comap Z ≤ (f s).comap Z := by
    intro s hs hle
    have k : Z ≤ (f s).comap Z := (map_le_iff_le_comap (by wt)).mp (stable _ hs)
    have l := comap_mono (f (m ∪ n)) k
    rwa [← comap_comp (by wt), ← mask.inter hs (hm.union hn),
      inter_eq_self_of_subset_left hle] at l
  have ti : (f (m ∪ n)).comap Z = (f m).comap Z ⊓ (f n).comap Z := by
    apply le_antisymm (le_inf (sub _ hm subset_union_left) (sub _ hn subset_union_right))
    rw [mask.union_disjoint hm hn hd]
    exact le_comap_add ..
  rw [Bound, ti, mask.ker_union hm hn, hc.flat.inf_mul_full (X := D) (by wt) (by wt)]
  have e := hv.gap_inf_le le_rfl le_rfl ((f m).comap Z * C.full) ((f n).comap Z * C.full)
  rw [inf_idem] at e
  refine (e.trans (add_le_add bm bn)).trans ?_
  rw [eq_sub_of_add_eq ((q).val ..), ts, eq_sub_of_add_eq ((q).val ..), ks]
  exact le_of_eq (by ring)

end MaskAdd

open Set in
private theorem mask_induction (A : Box) (good : Set (Z G) → Prop) (hδ : 0 < δ)
    (union : ∀ m n, MeasurableSet m → MeasurableSet n → Disjoint m n →
      good m → good n → good (m ∪ n))
    (small : ∀ z m, MeasurableSet m → m ⊆ Metric.ball z δ → good m) :
    good A.strip := by
  let P (s : Set (Z G)) :=
    ∃ t, MeasurableSet t ∧ s ⊆ t ∧ ∀ m, MeasurableSet m → m ⊆ t → good m
  suffices hp : P (closure A.strip) from
    hp.choose_spec.2.2 _ A.measurableSet_strip (subset_closure.trans hp.choose_spec.2.1)
  have ball : ∀ z, P (Metric.ball z δ) :=
    fun z => ⟨_, measurableSet_ball, .rfl, small z⟩
  have mono : ∀ ⦃s t⦄, s ⊆ t → P t → P s :=
    fun _ _ e ⟨_, ht, sub, ok⟩ => ⟨_, ht, e.trans sub, ok⟩
  refine A.isBounded_strip.isCompact_closure.induction_on
    (mono (empty_subset _) (ball 1)) mono ?_
    (fun z _ => ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ), ball z⟩)
  rintro _ _ ⟨x, hx, sx, gx⟩ ⟨y, hy, sy, gy⟩
  refine ⟨_, hx.union hy, union_subset_union sx sy, fun m hm sub => ?_⟩
  rw [show m = (m ∩ x) ∪ (m \ x) by simp]
  exact union _ _ (hm.inter hx) (hm.diff hx) (disjoint_left.mpr fun _ a b => b.2 a.2)
    (gx _ (hm.inter hx) inter_subset_right)
    (gy _ (hm.diff hx) (fun _ hz => (sub hz.1).resolve_left hz.2))

variable [EvalTheory] [KernelTheory] [LocalTheory] {R : Rotation (W.evalBase S) G}
    (hr : F.Ready R) (hc : CutSystem F C h Y U)
include hr hc

private theorem small_bound
    (hp : p ∈ S) (hd : 0 ≤ d)
    {T : W.C.Cut} {m} (hm : MeasurableSet m) (z)
    (leak : gap (U A w) (W.cyl (F.fam.S A w) C (F.slotKer A w (A.profile.piece m)) (Y z))
      ≤ ε * (F.fam.ρ * (A.profile.piece m).mass)) :
    Bound C ((v).red d (F.fam.S A w)) ((v).spec d (F.fam.S A w * C) (U A w)) T h ε
      (F.loc p d A w m) := by
  rw [hr.k.slotKer_proj _ _ hm] at leak
  have hk : (v).Dom (F.fam.S A w) (F.proj A w m).ker :=
    ⟨⟨hr.rf.bundle_S _ _, by wt⟩, .inl (W.extended _)⟩
  have ker := (hr.local hp hd).ker_spec A w hm
  have r : W.Reg (F.fam.S A w * C) (U A w) := (hc.stable A).reg w
  unfold Bound
  refine (local_leak (r.dom v) hk ((hc.reg z).dom v) hd (by wt)
    (ker.ge.trans (comap_mono _ bot_le))).trans ?_
  rw [hc.len_Y, add_comm, add_le_add_iff_left, ker, hk.charge_spec hd,
    hr.len_ker_proj A w hm, hr.haar, Intensity.m_haar,
    ← Coh.d, (v).d_red hd (hr.rf.bundle_S ..), W.place_weight, hr.rf.rank_S]
  linear_combination d * leak

public theorem highGap (hx : F.Stable B x) (w) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {p : Nat.Primes} {d : ℝ} {A : Box},
      p ∈ S → 0 ≤ d → Box.Cross p d B A → A.h ≤ δ →
      (q).gap ((W.place p).spec d (F.fam.S A w * C) (U A w))
        (N F.fam p d B A w (x w) * C.full) ≤
        (d * W.r (F.fam.S A w) - q (N F.fam p d B A w (x w))) * h +
        ε * (d * W.r (F.fam.S A w)) := by
  obtain ⟨δ, pos, leak⟩ := hc.leak ε hε
  refine ⟨δ, pos, fun {p d A} hp hd ha ht => ?_⟩
  have htgt := N_le (L := F.fam) (p := p) (d := d) (B := B) (A := A) (w := w) (x w)
  suffices Bound C ((W.place p).red d (F.fam.S A w))
      ((W.place p).spec d (F.fam.S A w * C) (U A w))
      (N F.fam p d B A w (x w)) h ε (F.loc p d A w A.strip) by
    rwa [(hr.local hp hd).strip, Bound, comap_id, inf_eq_left.mpr htgt,
      ker_id, (q).zero, sub_zero, ← Coh.d, (W.place p).d_red hd (hr.rf.bundle_S ..),
      W.place_weight, one_mul] at this
  refine mask_induction A (fun m => Bound C _ _ _ h ε (F.loc p d A w m)) pos ?_ ?_
  · intro m n hm hn disj
    refine union_bound ((hr.local hp hd).masks A w) hc.coeff.bundle ?_ htgt
      (fun _ => stableN hr hx hp hd ha) hm hn disj
    have r : W.Reg (F.fam.S A w * C) (U A w) := (hc.stable A).reg w
    exact ((W.place p).tor_red hd _).strict.of_le ((r.dom _).spec_le hd)
  · intro z m hm sub
    have le : A.profile.piece m ≤ A.profile := A.profile.piece_le
    refine small_bound hr hc hp hd hm z (leak le ⟨?_, ?_⟩ w)
    · exact fun z => (le z).trans ((A.profile_le z).trans ht)
    · intro y hy
      refine (Metric.mem_ball.mp (sub ?_)).le
      by_contra hh
      exact hy.ne' (A.profile.piece_apply_of_notMem hh)

end
end OAI.NumberTheory.BSD.RADCOM.Renew.StableProof
