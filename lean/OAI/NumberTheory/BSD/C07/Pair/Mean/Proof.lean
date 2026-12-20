module
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Spec
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.C07.Horiz.Translation
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C04.Packet.Shortening
import OAI.NumberTheory.BSD.C07.Pair.Mean.Connect
import OAI.NumberTheory.BSD.C14.Dual.Strict

/-!
# Mean cost bound: assembly
-/

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Set
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C07
namespace Mean

variable [RFClosed] {S : ArithSys} {E : Geo}
  {κ η : Type} [Finite κ] [Finite η]
  {T : Board S E κ η} {m : PktMode} {K : ℝ}

section

variable {ι : Type} [Fintype ι] {l X D : ℝ} {u : ι → Col κ} {j : ι → η}
  (h : T.ForMean m K) (hu : m.Frame T.a u) (hj : Function.Injective j)
  (hl : T.B.band.upper ≤ l) (hD : 0 < D) (hle : D ≤ X)
  (hX : ∀ i, X ≤ T.crit (u i) (j i) / 4)

include h hu

omit [Fintype ι] in
private lemma regime (hD : 0 < D) (hle : D ≤ X) (hX : ∀ i, X ≤ T.crit (u i) (j i) / 4) :
    Regime T.B (fun i => T.span (u i)) (fun i => T.c (j i)) D :=
  ⟨fun i => h.valid.span_pos (hu.column i), fun _ => h.valid.c_pos _,
    hD, fun i => hle.trans (hX i)⟩

variable [Nonempty ι]

private lemma hasSupply [SlotAPI] [PacketSys.Shortening] [DecidableEq ι]
    (hr : Regime T.B (fun i => T.span (u i)) (fun i => T.c (j i)) D) :
    Nonempty (Supply T.B (fun i => T.span (u i)) (fun i => T.c (j i)) K
      T.vert (vertRect T.X T.a u T.B T.w)) := by
  obtain ⟨d,hp⟩ := h.packets
  unfold Board.vert
  rw [h.width]
  exact supply hp hu rfl hr

variable [BoardAPI] [Horiz.PktAPI]
include hj hl hX

private lemma fits (tag : ι → Dyad) :
    Fits T.B (fun i => T.span (u i)) (fun i => T.c (j i)) l X
      (vertRect T.X T.a u T.B T.w) (stair T j tag) (T.cone u j tag l) := by
  apply fit_cone T u j tag h.pos
  · exact (h.valid.box (S.A.genPoint_good _)).self
  · exact fun _ he => h.valid.cone_rules (S.A.genPoint_good _) hu hj tag hl (fun i => he.trans (hX i))

variable [SlotAPI] [PacketSys.Shortening] [Horiz.Translation]
include hD hle

private lemma cone (tag : ι → Dyad) :
    MeanBound T.obj (T.cone u j tag l)
      X D (meanMul E K)
      (coneFee T.B (fun i => T.span (u i)) (fun i => T.c (j i))
        D (∑ i, (T.c (j i) : ℝ))) := by
  classical
  have hr := regime h hu hD hle hX
  obtain ⟨s⟩ := hasSupply h hu hr
  exact connect E (fits h hu hj hl hX tag) s hr
    (T.B.band.upper_pos.le.trans hl) T.neutral_horiz
    ((stair_shifts T j hj).shift tag)
    (Finset.sum_nonneg fun _ _ => (h.valid.c_pos _).le)
    (fun _ _ => cost_stair T h.pos hj tag _ _)

private lemma tested {τ : Type} {L : S.A.Bundle} (hL : L.Neutral)
    (tag : τ → ι → Dyad) (k : τ → L.DCut) {F : ℝ} (hF : 0 ≤ F)
    (hstat : ∀ v ∈ Ioc 0 X,
      (T.horiz ⊗ᵦ L).cost
        (statistic (fun i (g : Dyad) => horizPkt S.coord E T.c (j i) g) tag k v)
        ≤ ((T.horiz ⊗ᵦ L).rank * F : ℝ)) :
    MeanBound (T.obj ⊗ᵦ L)
      (fun e => testedJoin (fun t => T.cone u j (tag t) l e) k)
      X D (meanMul E K)
      (coneFee T.B (fun i => T.span (u i)) (fun i => T.c (j i)) D F) := by
  classical
  have hr := regime h hu hD hle hX
  obtain ⟨s⟩ := hasSupply h hu hr
  have hf := Fits.test (fun t => fits h hu hj hl hX (tag t)) k
  let e := (T.vert.assoc T.horiz L).symm
  refine (connect E hf s hr (T.B.band.upper_pos.le.trans hl)
    (T.neutral_horiz.tens hL) ((stair_shifts T j hj).test tag k) hF ?_).congr
    e.rank_eq (.of_forall fun _ => e.cost_dmap _)
  intro v hv
  simp only [stair, zero_add]
  exact (hstat v hv).trans (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hF (le_add_of_nonneg_right (le_max_right ..)))
    (T.horiz ⊗ᵦ L).rank_nonneg))

end

private lemma diag [BoardAPI] [Horiz.PktAPI] [SlotAPI] [PacketSys.Shortening] [Horiz.Translation]
    (h : T.ForMean m K) {l X D : ℝ} {u : Col κ}
    (hu : m.Column u) (j : η) (tag : Dyad)
    (hl : T.B.band.upper ≤ l) (hD : 0 < D) (hle : D ≤ X)
    (hX : X ≤ T.crit u j / 4) :
    MeanBound T.obj (T.diag u j tag l)
      X D (meanMul E K) (singleFee T.B (T.span u) (T.c j) D) := by
  have hc := cone (j := fun _ : Unit => j) h (.single h.pd hu)
    (fun _ _ _ => Subsingleton.elim ..) hl hD hle (fun _ => hX) (fun _ => tag)
  have he : T.cone (fun _ : Unit => u) (fun _ => j) (fun _ => tag) l =
      T.diag u j tag l := funext fun _ => coneCut_eq_diagCut ()
  rw [he, coneFee_const] at hc
  simpa [powerFee_one] using hc

end Mean

public theorem meanAPI [RFClosed] [BoardAPI] [SlotAPI] [PacketSys.Shortening]
    [Horiz.PktAPI] [Horiz.Translation] : MeanAPI where
  cone h := fun hu hj tag hl hD hle hX => Mean.cone h hu hj hl hD hle hX tag
  diag h := Mean.diag h
  tested h := fun hu hj hL tag k hl hD hle hX => Mean.tested h hu hj hl hD hle hX hL tag k
  pkt_fee h := Mean.individual h

end OAI.NumberTheory.BSD.C07
