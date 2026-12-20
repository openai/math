module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.RawTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PhaseTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Task
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.RawNegative
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.RawPeriod
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTopology
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Strong

/-!
# Completion of the test-family criterion inputs for renewal

Here we apply the single-index estimates with endpoints meeting
the asymptotic hypotheses of `LineInput`. This finishes the raw data
portion of renewal.
-/


set_option linter.unusedSectionVars false

noncomputable section
open OAI.NumberTheory.BSD.RADCOM Sheet OAI.NumberTheory.HeckeWeil.AR Coh Renew PhaseRF

namespace OAI.NumberTheory.BSD.RADCOM

variable {W : Coh}

namespace Renew.RawProof
open Filter Topology

variable {D : Coh} [EvalTheory] [UPTheory]
    [W.Here] [D.Here] [W.Scaled] [W.TorComplete]
    [InputThm] [KernelTheory] [PrSlotTheory] [C08.SectionTheory] [HatTheory]
    {S : GoodSet} {G : QGroup} {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
    [R.rotor.Law] [R.rotor.HasTapes] (h : F.Ready R)
    {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
    {c : ι → ℝ} (hc : Tendsto c U atTop)
    {L : Ultra U (fun _ => W) D} [L.BundleLaws]
    {s n : ι → W.C.Slice} {j : L.BLink} {t : ℝ}
    (l : LineInput R.rotor.action c s n j t)
include l

local notation "b" k:arg => (c k - t)

theorem put_tendsto {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun k => (hiLaw (s k)).put (-(w+b k))) U (𝓝 0) := by
  obtain ⟨a,e,semi,_⟩ := l.semi
  have lm : Tendsto (fun k => (W.slope (a.src k)).put t) U (𝓝 0) := by
    rw [← semi.lower.put]
    exact ((SLaw.continuous_put t).tendsto _).comp a.slope
  have lo : Tendsto (fun k => (loLaw (s k)).put (t-c k)) U (𝓝 0) := l.boost t
  have top := lo.add lm
  rw [add_zero] at top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
    (Eventually.of_forall (fun _ => SLaw.put_nonneg ..)) ?_
  filter_upwards [l.code,e] with k code eq
  rw [eq,putShift code.sat.obj]
  exact ((hiLaw _).put_monotone (show -(w+b k) ≤ t-c k by linarith)).trans
    (code.sat.put_hiLaw_le _)

include h hc
local notation "X" k:arg => F.raw R (s k) (c k-t)

theorem tapeRank {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun k => W.r ((X k).T w)) U (𝓝 (F.fam.ρ * w)) := by
  have err := (put_tendsto l hw).sub (l.boost (t-w))
  have rank := ((l.tendsto_d.add (l.tendsto_r.const_mul w)).add err).const_mul F.fam.ρ
  rw [sub_self,add_zero,mul_one,zero_add] at rank
  refine rank.congr' ?_
  filter_upwards [l.code,hc.eventually (eventually_ge_atTop t)] with k code high
  rw [h.raw_rank code (show 0 ≤ w+b k by linarith), show t-w-c k = -(w+b k) by ring, loLaw]
  ring

theorem rank : ∀ i : SlotV,
    Tendsto (fun k => W.r ((X k).obj i)) U (𝓝 (F.fam.ρ * i.scale))
  | .tape w => by
      rcases le_total 0 w with hw | hw
      · rw [SlotV.scale_tape,max_eq_left hw]
        exact tapeRank h hc l hw
      · have hi := tapeRank h hc l (w := 0) le_rfl
        rw [SlotV.scale_tape,max_eq_right hw]
        rw [mul_zero] at hi ⊢
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
          (Eventually.of_forall fun _ => W.r_nonneg _)
          (l.code.mono fun _ code => h.raw_rank_mono code _ hw)
  | .slot B w => by
      have lim := l.tendsto_r.mul_const (F.fam.ρ * B.mass)
      rw [one_mul] at lim
      refine lim.congr' (l.code.mono (fun k code => ?_))
      change _ = W.r (F.boxSlice R (s k) B (w+b k)).obj
      rw [(h.indu_box ..).r code (h.box_hatted code ..), h.rf.rank_S]

theorem ui (B w) (ε : ℝ) (hε : 0 < ε) :
    ∃ x, ∀ᶠ k in U, (W.slope ((X k).S B w)).put (-x) ≤ ε := by
  obtain ⟨a,e,_⟩ := l.semi
  let t' k := F.hatSlice R (s k) B B.profile (w-t+c k)
  obtain ⟨x,hx⟩ := h.rawNegative (t := t') (h.mark_box B) (w-t)
    hc l.boost l.code (a.adm.congr e)
    (l.code.mono fun _ code => h.hatted code (h.mark_box B) _) ε hε
  refine ⟨-x,hx.mono fun k hi => ?_⟩
  unfold t' at hi
  rw [h.hatSlice_box, show w-t+c k = w+b k by ring] at hi
  rw [neg_neg]
  exact hi

omit h hc in
theorem squeeze_defect {f : ι → ℝ} {r : ℝ}
    (h : ∀ᶠ k in U, 0 ≤ f k ∧ f k ≤ r * (hiLaw (s k)).put (-(b k))) :
    Tendsto f U (𝓝 0) := by
  have hi := (put_tendsto l (w := 0) le_rfl).const_mul r
  simp only [mul_zero,zero_add] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    (h.mono fun _ => And.left) (h.mono fun _ => And.right)

theorem test (i : W.Strong D) [i.Here] :
    TestRF U S (fun k => X k) (i.c.table F.fam) 1 where
  nonneg := zero_le_one
  refRF := h.isRF.map i
  rank v := by rw [one_mul,i.rho_table]; exact rank h hc l v
  laws := l.code.mono fun _ code => h.rawLaws code _
  neutral w := l.code.mono fun k code => (h.gammaPlain code (w+b k)).neutral
  bundle_S B w := l.code.mono fun k code => (h.box_hatted code B (w+b k)).sat.obj
  degree B w := by
    have x := l.tendsto_d_hat h (h.mark_box B) w
    simp only [h.hatSlice_box,h.ps.PS_box] at x
    rw [one_mul,Table.S_table,i.d]
    exact x
  ui := ui h hc l
  two hp hq hne u v hu hv := by
    apply squeeze_defect l (r := F.fam.ρ)
    filter_upwards [l.code,hc.eventually (eventually_ge_atTop t)] with k code hi
    exact ⟨sub_nonneg.mpr (len_mono (Arr.im_le_full _)),
      h.raw_two code hp hq hne (sub_nonneg.mpr hi) hu hv⟩
  period hp _ κ _ _ part := by
    let : Fintype κ := Fintype.ofFinite κ
    apply squeeze_defect l (r := F.fam.ρ)
    filter_upwards [l.code,hc.eventually (eventually_gt_atTop t)] with k code hi
    exact h.raw_period code hp part (sub_pos.mpr hi)
  sharp B _ hp _ _ hu := l.code.mono fun _ code => h.rawSharp code _ _ hp hu
  crossing hp _ hd _ _ align w := by
    filter_upwards [l.code] with k code
    rw [← ((h.rawLaw code).isCross (b k) hp hd align.cross).eval w]
    exact Arr.ker_le_ker_comp ..

end Renew.RawProof

universe u

public theorem Renew.rawTheory [EvalTheory] [C08.PhasePriceTheory]
    [InputThm] [KernelTheory] [PrSlotTheory] [C08.SectionTheory] [HatTheory] :
    RawTheory.{u} where
  law h := by
    have := Rotation.rotor_law h.rotation_haar
    have := h.hasTapes
    exact fun _ c => h.rawLaw c
  negative h _ _ m w _ _ _ hc _ _ boost code adm hat := by
    have := Rotation.rotor_law h.rotation_haar
    have := h.hasTapes
    exact h.rawNegative m w hc boost code adm hat
  test i _ _ _ _ _ h _ _ _ _ _ hc _ _ _ _ _ l := by
    have := Rotation.rotor_law h.rotation_haar
    have := h.hasTapes
    exact RawProof.test h hc l i

end OAI.NumberTheory.BSD.RADCOM
