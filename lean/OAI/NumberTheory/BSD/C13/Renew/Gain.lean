module

public import OAI.NumberTheory.BSD.C07.Persistence.Packet.Transfer
public import OAI.NumberTheory.BSD.C07.Profile.TransferDefs
import OAI.NumberTheory.BSD.Prob.Label.Basic

public noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits.EC
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

variable {G : PhaseGroup}

private theorem stable_iSup
    {A : AC} {pr : Set Nat.Primes} {x : RDiag A pr}
    {M : Masks x G} {B : Box} {α : Type} [Fintype α]
    {Y : α → ∀ w, (x.slot B w).Cut} (h : ∀ i, M.Stable B (Y i)) :
    M.Stable B (fun w => ⨆ i, Y i w) := by
  classical
  simp only [← Finset.sup_univ_eq_iSup]
  generalize (Finset.univ : Finset α) = s
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sup_empty]
      exact ⟨fun _ => AC.Bundle.good_bot _, fun _ => (M.label B _).preserves_bot,
        fun _ _ _ _ => Hom.map_bot _⟩
  | @insert i s _ ih =>
      simp only [Finset.sup_insert]
      refine ⟨fun w => ((h i).good w).sup (ih.good w),
        fun w => ((h i).preserves w).sup (ih.preserves w), fun p a b hab => ?_⟩
      rw [Hom.map_sup, (h i).rad p hab, ih.rad p hab]

variable [RFClosed] {S T : ArithSys} {E : Geo}
    {κ : Type} [Finite κ] {X : PacketSys S E κ}
    {m : PktMode} {c : ℝ}

theorem PacketSys.Base.stable_pkt (h : X.Base m c)
    {A : Herm κ ℚ} (hA : m.PD A) {v} (hv : m.Column v)
    {M : Masks (X.R A) G} {B g d}
    (hm : ∀ w, (M.label B w).Preserves (ofDual (X.Y A B w v g d))) :
    M.Stable B (fun w => ofDual (X.Y A B w v g d)) where
  good w := (h.good ..).good
  preserves := hm
  rad p {a b} hab := by
    apply eq_of_len_eq ((h.packet hA hv).rad B p hab g d)
    rw [Hom.len_map_of_injective ((X.pre A).sharp B p hab).bijective.injective]
    have e : (X.slot A B a).rank = (X.slot A B b).rank := by rw [h.rank, h.rank]
    have hd : len (X.Y A B a v g d) = len (X.Y A B b v g d) := by
      rw [h.len_Y hv, h.len_Y hv, e]
    rw [DCut.len_def, DCut.len_def] at hd
    change (X.slot A B a).rank - _ = (X.slot A B b).rank - _ at hd
    rw [e] at hd
    exact sub_right_inj.mp hd

theorem PlaceEnv.Map.PLink.gain_of_stable
    {M : (S.goodEnv E).Map (T.goodEnv E)} {x : PacketSys T E κ} {b : ℝ}
    (l : M.PLink X x) (h : X.Base m c)
    (mask : ∀ A, Masks (X.R A) G)
    (hm : ∀ A B w v g d, ((mask A).label B w).Preserves (ofDual (X.Y A B w v g d)))
    (gain : ∀ A, (mask A).Gain (l.r A) b) : l.Gain b m where
  mass A := (gain A).mass
  gain {A} hA B w _ _ v hv g d := by
    obtain ⟨good, price⟩ := (gain A).stable
      (stable_iSup (fun i => h.stable_pkt hA (hv i) (fun w => hm A B w _ (g i) (d i)))) w
    refine ⟨good, ?_⟩
    rw [AC.Bundle.fee, AC.Bundle.fee, (gain A).mass, mul_sub]
    exact sub_le_sub_left price _

end OAI.NumberTheory.BSD
