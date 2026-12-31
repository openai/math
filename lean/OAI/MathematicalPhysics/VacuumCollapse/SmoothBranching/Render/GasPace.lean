module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GasPace.GasResidual

/-!
# Projecting paced fields

The Weave gives a projection. Near the compact set, this and the fake
correction are uniformly Lipschitz; this converts the residual estimate
to a quantitative shadowing estimate. For qualitative tracking away
from that set (but close on windows), we use Weave smallness directly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GasPace

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Cyl Damping Set Filter Ultra
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut

variable {α δ : ℝ} {m n : ℕ} {K : Set Seed} {f : ℤ → Seed}

open Finalize

section CompactLip

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {p : Gauge E} {q : Gauge F} {S : Set E} {u : E → F}

def tube (p : Gauge E) (S : Set E) (ε : ℝ) (x : E) : Prop :=
  ∃ y ∈ S, p (x - y) ε

lemma tube_lip (hc : p.Compact S) (h : ∀ a ∈ S, p.SmoothNear q 1 u a) :
    ∃ ε > 0, ∃ C > 0, ∀ ⦃x y d⦄, tube p S ε x → tube p S ε y → p (x - y) d →
      q (u x - u y) (C * d) := by
  refine extract_constants _ ?_
  intro ε C he hC
  have aux (x : Hy E) (hx : Ev (tube p S ε x)) :
      ∃ a, p.SmoothNear q 1 u a ∧ p.Tendsto @x uf a ∧
        ∃ B : ℝ, Ev (q (u x) B) := by
    obtain ⟨b, hb⟩ := ev_exists.mp hx
    obtain ⟨hb, hx⟩ := ev_and.mp hb
    obtain ⟨a, ha, ht⟩ := hc.lim (u := ultra) hb
    have h := h a ha
    have hx' : p.Tendsto @x uf a := by
      intro η hη
      filter_upwards [hx, ht (η/2) (half_pos hη),
        he.tendsto.eventually (ge_mem_nhds (half_pos hη))]
        with _ hx hb he
      simpa only [sub_add_sub_cancel, add_halves] using h.src.add (h.src.mono hx he) hb
    obtain ⟨B, hb⟩ := h.apply_mem
    refine ⟨a, h, hx', 1+B, ?_⟩
    filter_upwards [h.tendsto le_rfl hx' 1 one_pos] with _ hx
    simpa only [sub_add_cancel] using h.tgt.add hx hb
  refine ev_forall.mpr fun x => ev_forall.mpr fun y => ev_forall.mpr fun d =>
    ev_imp.mpr fun hx => ev_imp.mpr fun hy => ev_imp.mpr fun hd => ?_
  obtain ⟨_, _, _, A, hA⟩ := aux x hx
  obtain ⟨b, hb, hy, B, hB⟩ := aux y hy
  obtain ⟨r, hr, D, hD, hl⟩ := hb.lip le_rfl
  filter_upwards [hd, hA, hB, hy (r/2) (half_pos hr), hC D, hC ((A+B) / (r/2))]
    with _ hd hA hB hy hc hc'
  rcases le_total d (r/2) with he|he
  · have hx := hb.src.add (hb.src.mono hd he) hy
    rw [sub_add_sub_cancel, add_halves] at hx
    exact hb.tgt.mono (hl _ _ (hb.src.mono hy (half_le_self hr.le)) hx _ hd)
      (mul_le_mul_of_nonneg_right hc (hb.src.nonneg hd))
  · exact hb.tgt.mono (hb.tgt.sub hA hB) (((div_le_iff₀ (half_pos hr)).mp hc').trans
      (mul_le_mul_of_nonneg_left he (hD.le.trans hc)))

lemma compact_pair_zero (hc : p.Compact S) (hp : p.Valid) (hq : q.Valid) :
    (p.prod q).Compact ((fun a => (a, 0)) '' S) := by
  refine hc.image (fun _ ha => ?_) (fun _ _ ε he => ⟨ε, he, ?_⟩)
  · obtain ⟨B, hb⟩ := hc.mem ha
    exact ⟨B, hb, hq.zero_of_nonneg (hp.nonneg hb)⟩
  · exact fun _ _ h => ⟨h, show q (0 - 0) _ by rw [sub_self]; exact hq.zero_of_nonneg he.le⟩

end CompactLip

variable {k : ℕ} {ε : ℝ} {P : Seed → Seed} {F : Seed × Tensor → Seed}

lemma high_le (h : Kit α m n K) : n ≤ m := by have := h.room; omega

lemma lower (h : k ≤ m) {y : Seed} (hy : scale α m y δ) : scale α k y δ :=
  ⟨CdBall.lower hy.1 h, hy.2.1, Gas.PhaseBall.of_le hy.2.2 h⟩

lemma Tube.mono (ht : Tube α m δ f) (hle : δ ≤ ε) : Tube α m ε f :=
  fun i j => seedC_solid.valid.mono (ht i j) hle

lemma Kit.raw_tube (h : Kit α m n K) (hk : k ≤ m) (he : 0 < ε) :
    ∃ r > 0, ∀ ⦃f δ⦄, Slow α m K δ f → Tube α m r f → tube (scale α k) K ε (raw f) := by
  obtain ⟨C, hC, hc⟩ := raw_delta α m
  refine ⟨ε / C, div_pos he hC, fun f δ hf ht => ⟨_, hf.mem 0, ?_⟩⟩
  have hh := lower hk (hc (g := fun _ => f 0) (fun i => ht i 0))
  rwa [h.raw_const (hf.mem 0), mul_div_cancel₀ _ hC.ne'] at hh

lemma Kit.cloud (h : Kit α m n K) (hk : k = n + loss 1) :
    Cloud (gasMode α) 1 1 k k K := by
  have hle : k ≤ m := by have := h.room; omega
  have hl : coreLevel + loss 1 ≤ k := hk.symm ▸ Nat.add_le_add_right h.high _
  exact ⟨⟨h.cut, one_pos, by omega, le_rfl, (seedC_drop hle).compact h.compact,
    h.plot, fun _ hy => (h.garden.damped hy).of_le hle,
    fun _ hy _ => (h.gentle hy).of_le (gasBudget_mono hle)⟩, le_rfl, hl, fun _ => rfl⟩

structure Loom (α : ℝ) (m n k : ℕ) (K : Set Seed) (P : Seed → Seed)
    (F : Seed × Tensor → Seed) : Prop extends Kit α m n K where
  cost : k = n + loss 1
  weave : Weave (gasMode α) 1 1 k k K P F false

namespace Loom
variable (h : Loom α m n k K P F)
include h

lemma paid : k - loss 1 = n := by rw [h.cost, Nat.add_sub_cancel]

lemma spare : k + 100 ≤ m := by rw [h.cost]; exact h.room

lemma le : k ≤ m := by have := h.spare; omega

lemma works {y : Seed} (hy : y ∈ K) : Works (gasMode α) 1 1 k k P F y false :=
  let ht := (h.toKit.cloud h.cost).tracks_mem hy
  ev_const.mp (h.weave.works ⟨le_rfl, le_rfl⟩ ht ht.bound.mem)

lemma usable [TransferAPI] (η : ℝ) (he : 0 < η) :
    ∃ δ > 0, ∀ ⦃f⦄, Slow α m K δ f →
      Works (gasMode α) 1 1 k k P F (raw f) false ∧
      scale α n (P (raw f) - raw f) η ∧ Gentle (gasBudget m) (P (raw f)).1 := by
  let δ : Hy ℝ := 1 / ((UIdx.index : ℝ) + 1)
  have hd : Near (𝓝 0) δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop.2 ev_index)
  have hu : Ev (∀ f, Slow α m K δ f →
      Works (gasMode α) 1 1 k k P F (raw f) false ∧
      scale α n (P (raw f) - raw f) η ∧ Gentle (gasBudget m) (P (raw f)).1) := by
    refine ev_forall.mpr fun f => ev_imp.mpr fun hf => ?_
    have ht := h.toKit.tracks hd hf
    have hk := ht.drop (seedC_drop h.le)
    have hw := h.weave.works ⟨le_rfl, le_rfl⟩ hk hk.bound.mem
    have hs := h.weave.small hk
    rw [h.paid] at hs
    have hmn := high_le h.toKit
    have ht' := (ht.drop (seedC_drop hmn)).perturb seedC_solid hs
    have hg := (h.toKit.garden.thin h.high hmn).ev_gentle ht'
    exact ev_and.mpr ⟨hw, ev_and.mpr ⟨seedC_solid.valid.evValid.little_one.mp hs η he,
      hg.mono fun h => h rfl⟩⟩
  obtain ⟨i, hi⟩ := hu.exists
  exact ⟨@δ i, by unfold δ; positivity, fun _ h => hi _ h⟩

lemma lipschitz :
    ∃ r > 0, ∃ B > 0, ∀ ⦃f g⦄, Slow α m K r f → Slow α m K r g →
      Tube α m r f → Tube α m r g →
      ∀ ⦃d⦄, (∀ i, scale α m (f i - g i) d) →
        scale α n (P (raw f) - P (raw g)) (B * d) := by
  obtain ⟨a, ha, L, hL, hl⟩ := tube_lip (h.toKit.cloud h.cost).compact
    (fun _ hy => (h.works hy).smooth)
  rw [h.paid] at hl
  obtain ⟨r, hr, ht⟩ := h.toKit.raw_tube h.le ha
  obtain ⟨C, hC, hc⟩ := raw_delta α m
  refine ⟨r, hr, _, mul_pos hL hC, ?_⟩
  intro f g hf hg hf' hg' d hd
  rw [mul_assoc]
  exact hl (ht hf hf') (ht hg hg') (lower h.le (hc hd))

variable [GasAPI] [TransferAPI] [Gas.StabilityAPI]

lemma sharp :
    ∃ r > 0, ∃ B > 0, ∀ ⦃δ f⦄, δ ≤ r → Slow α m K δ f → Tube α m r f →
      Works (gasMode α) 1 1 k k P F (raw f) false →
      scale α n (P (raw f) - raw f) (B * δ) := by
  have v := cdGauge_valid (n := 4) (E := EAlg.Ten ℝ) (k-2)
  obtain ⟨a, ha, L, hL, hl⟩ := tube_lip (u := F)
    (compact_pair_zero (h.toKit.cloud h.cost).compact seedC_solid.valid v)
    (by rintro _ ⟨_, hy, rfl⟩; exact (h.works hy).fake_smooth)
  rw [h.paid] at hl
  obtain ⟨b, hb, ht⟩ := h.toKit.raw_tube h.le ha
  obtain ⟨c, hc, B, hB, hres⟩ :=
    h.toKit.residual (k := k-2) (by have := h.spare; omega)
  refine ⟨_, lt_min hb (lt_min hc (div_pos ha hB)), _, mul_pos hL hB, ?_⟩
  intro δ f hd hf ht' hw
  obtain ⟨_, h1, h2⟩ := le_min_iff.mp hd |>.imp_right le_min_iff.mp
  obtain ⟨y, hy, hnear⟩ := ht hf (ht'.mono (min_le_left ..))
  obtain ⟨R, hR, he⟩ := hres h1 hf
  have hdiff : (scale α k).prod (cdGauge (k-2))
      ((raw f, R) - (raw f, 0)) (B * δ) :=
    ⟨show scale α k (raw f - raw f) _ by
      rw [sub_self]; exact seedC_solid.valid.zero_of_nonneg hR.2,
      show cdGauge _ (R - 0) _ by rwa [sub_zero]⟩
  have hr := @hl (raw f, R) (raw f, 0) _
    ⟨_, ⟨_, hy, rfl⟩, hnear, show cdGauge _ (_ - 0) _ by
      rw [sub_zero]; exact v.mono hR ((le_div_iff₀' hB).mp h2)⟩
    ⟨_, ⟨_, hy, rfl⟩, hnear, show cdGauge _ (_ - 0) _ by
      rw [sub_zero]; exact v.zero_of_nonneg ha.le⟩ hdiff
  rw [hw.fake_zero, sub_zero] at hr
  rw [hw.fake_eq (hR.1.of_le (by simp)) he, add_sub_cancel_left, mul_assoc]
  exact hr

omit [GasAPI] [TransferAPI] [Gas.StabilityAPI] in
lemma window :
    ∃ B > 0, ∀ ⦃δ f⦄, Slow α m K δ f →
      ∀ ⦃s⦄, scale α n (P (raw f) - raw f) s →
      ∀ i : ℤ, ∀ x ≠ 0, cnorm n (recenter i (P (raw f)).1 - (f i).1) x ≤
        s + B * (1 + |ell x|) * δ := by
  obtain ⟨B, hB, hb⟩ := h.toKit.raw_metric
  obtain ⟨_, hr⟩ := h.toKit.raw_bound
  refine ⟨B, hB, ?_⟩
  intro δ f hf s hs i x hx
  have hl := high_le h.toKit
  have hg := (lower hl (hr hf)).1.1
  have hd := ((h.toKit.metric_cd (hf.mem i)).of_le (Nat.cast_le.mpr hl))
  have hz := CdBall.recenter hs.1 i
  rw [Prod.fst_sub, map_sub] at hz
  have hn := (cnorm_add hz.isCd ((hg.recenter i).sub hd) hx).trans
    (add_le_add (hz.bound hx) ((cnorm_mono hl).trans (hb hf i x)))
  rwa [sub_add_sub_cancel] at hn

lemma good : ∃ ε B, Good α m n K (fun f => P (raw f)) ε B := by
  obtain ⟨a, ha, hu⟩ := h.usable 1 one_pos
  obtain ⟨b, hb, L, hL, hl⟩ := h.lipschitz
  obtain ⟨c, hc, S, hS, hs⟩ := h.sharp
  obtain ⟨A, hr⟩ := h.toKit.raw_bound
  obtain ⟨B, hB, hwin⟩ := h.window
  let ε := min a (min b c)
  have he : 0 < ε := lt_min ha (lt_min hb hc)
  have hea : ε ≤ a := min_le_left ..
  have heb : ε ≤ b := (min_le_right ..).trans (min_le_left ..)
  have hec : ε ≤ c := (min_le_right ..).trans (min_le_right ..)
  have hw {f} (hf : Slow α m K ε f) := (hu (hf.mono hea)).1
  have solved {f} (hf : Slow α m K ε f) := (hw hf).solved (fun h => Bool.noConfusion h)
  have shift {f} (hf : Slow α m K ε f) (i : ℤ) :
      P (raw (fun j => f (j+i))) = scroll i (P (raw f)) := by
    rw [h.toKit.raw_shift hf]
    simpa only [Nat.cast_one, mul_one] using (hw hf).shift i
  let M := max L (max (1 + A) (S + B))
  refine ⟨ε, M, {
    εpos := he
    Bpos := hL.trans_le (le_max_left ..)
    bound := ?_
    exactSeed := fun _ hf => (solved hf).exactSeed
    gentle := fun _ hf => (hu (hf.mono hea)).2.2
    period := ?_
    shift := @shift
    const := ?_
    locallyLip := ?_
    shadow := ?_
    lip_tube := ?_
    shadow_tube := ?_
  }⟩
  · intro f hf
    have hh := seedC_solid.valid.add (hu (hf.mono hea)).2.1
      (lower (high_le h.toKit) (hr hf))
    rw [sub_add_cancel] at hh
    exact seedC_solid.valid.mono hh ((le_max_left ..).trans (le_max_right ..))
  · intro f hf p hp hper
    have hh := shift hf p
    rw [show (fun j => f (j+p)) = f from funext hper] at hh
    exact (solved hf).reg hp (one_dvd _) hh.symm
  · intro y hy
    have hw := h.works hy
    rw [h.toKit.raw_const hy, hw.fake_eq (R := 0) .zero
      (by rw [sub_zero]; exact (h.plot hy).exactSeed), hw.fake_zero, add_zero]
  · intro f hf
    obtain ⟨r, hr, D, hD, hd⟩ := (hw hf).smooth.lip le_rfl
    rw [h.paid] at hd
    obtain ⟨C, hC, hc⟩ := raw_delta α m
    refine ⟨_, div_pos hr hC, _, mul_pos hD hC, ?_⟩
    intro g g' d hg hg' hd'
    have h1 := lower h.le (hc hg)
    have h2 := lower h.le (hc hg')
    rw [mul_div_cancel₀ _ hC.ne'] at h1 h2
    rw [mul_assoc]
    exact hd _ _ h2 h1 _ (lower h.le (hc hd'))
  · intro R η hη
    obtain ⟨r, hr, hh⟩ := h.usable (η / 2) (half_pos hη)
    have hp := mul_pos hB (show 0 < 1 + |R| by positivity)
    let δ := min ε (min r (η/2 / (B * (1 + |R|))))
    refine ⟨δ, ⟨lt_min he (lt_min hr (div_pos (half_pos hη) hp)), min_le_left ..⟩, ?_⟩
    intro f hf i x hx
    have hdr : δ ≤ r := (min_le_right ..).trans (min_le_left ..)
    refine (hwin hf (hh (hf.mono hdr)).2.1 i x hx.1).trans ?_
    refine (add_le_add le_rfl ?_).trans_eq (add_halves η)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((abs_le.mpr hx.2).trans (le_abs_self _))) hB.le) hf.nonneg).trans ?_
    exact (le_div_iff₀' hp).mp ((min_le_right ..).trans (min_le_right ..))
  · intro f g hf hg ht ht' d hd
    exact seedC_solid.valid.mono
      (hl (hf.mono heb) (hg.mono heb) (ht.mono heb) (ht'.mono heb) hd)
      (mul_le_mul_of_nonneg_right (le_max_left ..) (seedC_solid.valid.nonneg (hd 0)))
  · intro δ hd f hf ht i x hx
    have hh := hs (hd.trans hec) hf (ht.mono hec) (hw (hf.mono hd))
    refine (hwin hf hh i x hx).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hf.nonneg
    have hi : S + B ≤ M := (le_max_right ..).trans (le_max_right ..)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (by positivity))
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hS.le (le_add_of_nonneg_right (abs_nonneg _))) le_rfl

end Loom

public theorem provide [WeaveAPI] [GasAPI] [TransferAPI] [Gas.StabilityAPI] :
    GasPaceAPI where
  make {α m n K} kit := by
    obtain ⟨P, F, hw⟩ := WeaveAPI.make (kit.cloud rfl) false
    have h : Loom α m n (n + loss 1) K P F := ⟨kit, rfl, hw⟩
    exact ⟨_, h.good⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.GasPace.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GasPace
