module
public import OAI.NumberTheory.BSD.C04.Packet.Grade
public import OAI.NumberTheory.BSD.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C04.Packet.Step
import OAI.NumberTheory.BSD.C04.Packet.Slot
import OAI.NumberTheory.BSD.C09.Chart.SubquotTensor

/-!
# Grading packets with bounds

Combine the step systems by direct sum. The grids and individual
diagonal generators grade exactly; sum of their bounds then follows
from supermodularity for prices, respectively monotonicity of grading.
This is for the **sum** system: no requirement that estimates persist
on each individual step.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD OAI.NumberTheory.BSD.AC OAI.NumberTheory.RankCircuits.EC Function
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot.Exhaust
variable {ι : Type} [Fintype ι] [LinearOrder ι]
    {D : Stage} {X Y : D.Obj} {X' Y' : ι → D.Obj}
    {q : ∀ i, X.Subquot (X' i)} {p : ∀ i, Y.Subquot (Y' i)}

private theorem len_ker {f : X ⟶ₒ Y} (hf : Surjective f) :
    len f.ker = X.vol - Y.vol := by
  have h := f.rank ⊤
  rw [Hom.map_top, Hom.range_eq_top.mpr hf, top_inf_eq, Obj.len_top, Obj.len_top] at h
  exact eq_sub_of_add_eq' h

private theorem part_ker [D.Strict] (hq : Exhaust q) (hp : Exhaust p)
    {f : X ⟶ₒ Y} {g : ∀ i, X' i ⟶ₒ Y' i} (h : ∀ i, (q i).Sq (p i) f (g i))
    (hf : Surjective f) (hg : ∀ i, Surjective (g i)) (i) :
    (q i).part f.ker = (g i).ker := by
  have hle (j) : (q j).part f.ker ≤ (g j).ker := by
    apply ((g j).gc _ ⊥).mp
    rw [← (p j).part_bot]
    exact (h j).map_part_le_part ((f.gc _ ⊥).mpr le_rfl)
  apply eq_of_len_eq (hle i)
  refine (Finset.sum_eq_sum_iff_of_le (fun j _ => len_mono (hle j))).mp ?_ i (Finset.mem_univ i)
  simp_rw [hq.sum_len_part, len_ker hf, fun j => len_ker (hg j),
    Finset.sum_sub_distrib, hq.sum_vol, hp.sum_vol]

variable [D.Tensor] [D.TensorFlat]

private theorem spectator (hq : Exhaust q) (Y : D.Obj) :
    Exhaust (fun i => (q i).tens (.refl Y)) := by
  refine hq.map (· ⊗ₛ ⊤) (fun _ _ h => Cut.tens_mono h le_rfl) ?_ ?_ ?_ ?_ <;>
    simp [tens_pull_bot, tens_pull_top]

private theorem dpart_tens (q : X.Subquot Y) {F : D.Obj} (U : X.DCut) (V : F.DCut) :
    (q.tens (.refl F)).dpart (U ⊗ᵈ V) = q.dpart U ⊗ᵈ V := by
  have e : (refl F).part (ofDual V) = ofDual V :=
    by simpa using (refl F).part_pull (ofDual V)
  apply ofDual.injective
  exact (q.part_cross (.refl F) _ _).trans (congrArg _ e)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot.Exhaust

namespace OAI.NumberTheory.BSD.Diagonal
open Subquot.Exhaust

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    {D : Stage} [D.Tensor] [D.TensorFlat] {X Y : D.Obj} {X' : ι → D.Obj}
    {q : ∀ i, X.Subquot (X' i)}
    {B : Box} {a C : ℝ} {age : ℝ → X.DCut} {age' : ∀ i, ℝ → (X' i).DCut}
    {v : Dyad → ℝ → X.DCut} {v' : ∀ i, Dyad → ℝ → (X' i).DCut}
    {z : Dyad → ℝ → Y.DCut}

private theorem Bound.grade (h : Bound B a C age v z) (hq : Subquot.Exhaust q)
    (hage : ∀ i u, (q i).dpart (age u) = age' i u)
    (hv : ∀ i u g d, (q i).dpart (age u ⊓ v g d) = age' i u ⊓ v' i g d) :
    Bound B a C (fun u => DCut.pi fun i => age' i u)
      (fun g d => DCut.pi fun i => v' i g d) z := by
  intro t u hu κ s r hr
  rw [gap_pi age' v' z, vol_pi, hq.sum_vol]
  refine le_trans ?_ ((hq.spectator Y).sum_gap_dpart_le _ _ |>.trans (h t hu s r hr))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [dpart_tens, hage]
  apply gap_mono_left
  refine Finset.sup_le fun k hk =>
    le_trans ?_ (((q i).tens (.refl Y)).dpart_mono (Finset.le_sup hk))
  rw [Tile.cut, Tile.cut, dpart_tens, hv]

end OAI.NumberTheory.BSD.Diagonal

namespace OAI.NumberTheory.BSD.PacketSys

variable [RFClosed] {S : ArithSys} {E : Geo} {ι α : Type} [Finite ι]
    {X : PacketSys S E ι} {c K : ℝ}
    [Fintype α] [LinearOrder α] {s : Flag X α}
    {A : Herm ι ℚ}

namespace Flag.Ok
variable {hx : X.Base .full c} (h : s.Ok hx)
include h

private theorem sum_factor : ∑ i, s.factor i = c := by
  have hv := (h.exhaust 1).sum_vol
  change ∑ i, ((s.step i).W 1).vol = _ at hv
  simpa [s.step_vol, hx.vol, Herm.delta_one] using hv

private theorem rho (A) : ((pi s.step).R A).rho = (X.R A).rho :=
  (BDiag.pi_rho _).trans ((h.exhaust A).rfFiber (.tape 1)).sum_vol

private theorem degree (ha : (X.R A).DegreeBound K) : ((pi s.step).R A).DegreeBound K := by
  intro B w
  rw [h.rho]
  exact ((Bundle.mass_pi _).trans ((h.exhaust A).sum_mass _)).le.trans (ha B w)

private theorem ex (A B w) : Subquot.Exhaust (fun i => s.slot i A B w) :=
  (h.exhaust A).rfFiber (.slot B w)

private theorem fee {B : Box} {w} {U : (X.slot A B w).DCut}
    (hu : (X.slot A B w).DGood U) {L : ℝ}
    (hle : (X.slot A B w).fee U ≤ len U * L) :
    let V := DCut.pi fun i => (s.slot i A B w).dpart U
    ((pi s.step).slot A B w).fee V ≤ len V * L := by
  let W := fun i => (s.slot i A B w).dpart U
  let Z := fun i => (s.step i).slot A B w
  change (Bundle.pi Z).fee (DCut.pi W) ≤ len (DCut.pi W) * L
  rw [DCut.len_pi, (h.ex A B w).sum_len_dpart]
  have hw (i) : (Z i).DGood (W i) :=
    (s.q i A).good_part (.slot B w) hu
  rw [Bundle.fee_dpi Z hw]
  refine le_trans ?_ hle
  simp only [Bundle.fee, Finset.sum_sub_distrib]
  exact sub_le_sub ((h.exhaust A).sum_mass (.slot B w)).le
    ((h.exhaust A).le_sum_price (.slot B w) hu)

private theorem cell {κ : Type} [Fintype κ] {v : κ → Col ι} (hv : PktMode.full.Frame A v)
    (B w a n g) :
    pktCell a (fun j => (pi s.step).Y A B w (v j)) n g =
      DCut.pi fun i => (s.slot i A B w).dpart
        (pktCell a (fun j => X.Y A B w (v j)) n g) := by
  refine (pktCell_pi a (fun i j => (s.step i).Y A B w (v j)) n g).trans ?_
  refine congrArg DCut.pi (funext fun i => Eq.symm ?_)
  exact Panel.StableOn.dpart_rect
    (P := (hx.packets hv).panel B w)
    (fun j => h.stableOn i hv.pd (hv.column j) B w)
    ((hx.packets hv).pairwise B w)
    g (fun j => a j / 4^n)

variable [SlotAPI]

private theorem slotCut (A B w C i) :
    (s.slot i A B w).dpart ((X.R A).slotCut B w C) =
      ((s.step i).R A).slotCut B w C := by
  by_cases hc : C ≤ B
  · simp only [BDiag.slotCut, dite_eq_left hc]
    exact congrArg toDual ((h.ex A B w).part_ker (h.ex A C w)
      (fun i => (s.q i A).sq_rfEdge (.res hc w))
      ((X.pre A).res_fiber_surjective hc w)
      (fun i => ((s.step i).pre A).res_fiber_surjective hc w) i)
  · simp only [BDiag.slotCut, dite_eq_right hc, Subquot.dpart_bot]

private theorem age (A B w i u) :
    (s.slot i A B w).dpart (ageCut B ((X.R A).slotCut B w) u) =
      ageCut B (((s.step i).R A).slotCut B w) u := by
  by_cases hu : 0 < u
  · simp only [ageCut, dite_eq_left hu]
    exact h.slotCut ..
  · simp only [ageCut, dite_eq_right hu, Subquot.dpart_bot]

private theorem age_pkt (hA : PktMode.full.PD A) {v} (hv : PktMode.full.Column v)
    (B w i u g d) :
    (s.slot i A B w).dpart (ageCut B ((X.R A).slotCut B w) u ⊓ X.Y A B w v g d) =
      ageCut B (((s.step i).R A).slotCut B w) u ⊓ (s.step i).Y A B w v g d := by
  rw [← h.age]
  refine (h.stableOn i hA hv B w).inf_pkt ?_ g d
  by_cases hu : 0 < u
  · rw [ageCut, dite_eq_left hu]
    exact (hx.packets (.single hA hv)).stable_slotCut B w () _
  · rw [ageCut, dite_eq_right hu]
    exact Panel.stable_bot _

end Flag.Ok

end OAI.NumberTheory.BSD.PacketSys

namespace OAI.NumberTheory.BSD.PacketSys

public theorem grading [Shortening] [SlotAPI] [BarePlace.EvalGap] : Grading where
  grade hx s h := by
    refine {
      toBase := h.sum_factor ▸ Base.pi h.base
      nonneg := hx.nonneg
      degree := fun A => h.degree (hx.degree A)
      grid := ?_
      diagonal := ?_
    }
    · intro κ _ _ A v hv B n hn g hg
      rw [h.cell hv]
      exact h.fee (pktCell_good _ _ _ (fun _ _ _ => hx.good ..) n g) (hx.grid hv B hn g hg)
    · intro A hA v hv B w C hC
      rw [show ageCut B (((pi s.step).R A).slotCut B w) = _
        from funext (BDiag.pi_ageCut (fun i => (s.step i).R A) B w)]
      exact (hx.diagonal hA hv B w C hC).grade (h.ex A B w) (h.age A B w)
        (h.age_pkt hA hv B w)

end OAI.NumberTheory.BSD.PacketSys
