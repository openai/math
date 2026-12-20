module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.MachineMarker
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Rounds
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Thin
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
import OAI.NumberTheory.BSD.RADCOM.C03.NeutralScale
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Continuity
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals

/-!
# Exit via second diagonal transfer

On the two-block hybrid solution, freeze the left block with diagonal
widths tending to zero, while scaling up by compensating neutral
tensor factors. Apply the second diagonal service; use its preservation
property with through-packet systems at rational depths. After machine
return, this suffices for all depths by density. At last remove any
padding on the right block requested merely to make it sufficiently
large.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer
open Sheet Filter

theorem Blocks.pairable (b : Blocks) : Diagonal.Pairable b.l b.r :=
  ⟨b.disj, b.card, fun _ _ hi hj =>
    (b.color_eq _ (b.left hi)).trans (b.color_eq _ (b.right hj)).symm⟩

namespace Exit

open Diagonal

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
  {E : Curve} {T : Tower}

local notation "D" => WallDom.rat

section Thin

variable (b : Blocks)

def frozen (q : ℕ → PacketRF W P E) (i : ℕ) : PacketRF W P E :=
  (q i).shift (thin b.l i)

theorem thin_add {A} (h : (D b.r).Valid A) (i) :
    (D b.s).Valid (thin b.l i + A) :=
  ((thin_valid _ _).mono b.left).add (h.mono b.right)

theorem frozen_full [PacketRF.Transport]
    {q : ℕ → PacketRF W P E} {K : ℝ} {i}
    (hf : (q i).Full b.s (scale b.l i) K) :
    (frozen b q i).Full b.r 1 K := by
  have e : b.s \ b.r = b.l := by
    ext i
    simp only [Blocks.s, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,
      fun h => ⟨.inl h, Finset.disjoint_left.mp b.disj h⟩⟩
  have h := hf.pad b.right (B := thin b.l i)
  rw [e, scale_mul_detP_thin] at h
  exact h (thin_valid ..) (thin_posDef ..) (thin_diagonal ..)

end Thin

section Preserve

variable [UPTheory] {U : Ultrafilter ℕ}

theorem lift (W : Coh) [W.Coords] (P : GoodSet) [W.RRegular P]
    (U : Ultrafilter ℕ) (j : SlotV) :
    Lift U (W.gv P j) (ugv W P U j) where
  fits h := h.ob (fun _ => W.gv P j)
  ob h := UP.map_ob _ h
  arr h := UP.map_arr _ h

variable [PacketRF.Shortening] {b : Blocks}
  {q : ℕ → PacketRF W P E} {m : ℕ → MarkMap T (W.R P)}
  {n : MarkMap T (ultrapower U (W.R P))}

theorem preserves
    (hf : ∀ i, (q i).Basic b.s (scale b.l i))
    (hh : ∀ i, b.Hybrid (q i) (m i))
    (tr : Diagonal.Transfer U b.l b.r (fun i => (q i).toWallRep) m n)
    {A H u v} (hA : (D b.r).Valid A) (hH : (D b.r).Valid H)
    (hu : u ∈ T.H H) (hv : PacketRow b.r v) (hvs : PacketRow b.s v)
    (hr : (D b.r).Ray v) (B w g d) (hd : RatReal d ∧ 0 ≤ d) :
    ((ugv W P U (.slot B w)).arr (n H A u)).map
      (ultraCut U (frozen b q) A B w v g d) ≤
      ultraCut U (frozen b q) (A + H) B w v g d := by
  have hb : (D b.r).Valid (-(d • v.sq)) := (hr.sq.smul hd.1).neg
  choose N f laws cover rk hom im using fun i => (hf i).through hvs hd.2 B w g
  have std (i) : Shifted (N i) b.s (scale b.l i * B.mass) (-(d • v.sq)) :=
    ⟨laws i, cover i, fun h => rk i h⟩
  have cut_eq {A} (h : (D b.r).Valid A) :
      ultraCut U (frozen b q) A B w v g d =
        UP.cut U (fun i => (f i (thin b.l i + A)).im) :=
    congrArg (UP.cut U) (funext fun i => (im i (thin_add b h i)).symm)
  rw [cut_eq hA, cut_eq (hA.add hH)]
  refine tr.preserves _ _ (lift W P U (.slot B w)) hb B.mass_nonneg std hom ?_ hA hH hu
  intro i A' H' u' hA' hH' hu'
  have ht := thin_add b hA' i
  rw [im i ht, im i (ht.add (hH'.mono b.left))]
  exact (hh i).map_cut ht hH' hu' hvs
    ⟨hv, _, _, thin_valid b.l i, hA', rfl⟩ B w g d

end Preserve

section Padding

variable [PacketRF.Transport]
  {q : PacketRF W P E} {K : ℝ} {m : MarkMap T (W.R P)}

theorem remove {s t : Finset ℕ} (st : s ⊆ t)
    (hf : q.Full t 1 K) (hm : q.Marked t m) :
    ∃ (q' : PacketRF W P E) (m' : MarkMap T (W.R P)),
      q'.Full s 1 K ∧ q'.Marked s m' := by
  have v := WallDom.valid_diagId (t \ s) false
  have h := hf.pad st v (HMat.posDefOn_diagId _) (HMat.Diagonal.diagId _)
  rw [HMat.restr_diagId, HMat.detP_one, mul_one] at h
  exact ⟨_, _, h, hm.pad st v⟩

theorem inflate [W.Scaled] [T.Laws]
    {b : Blocks} (hf : q.Full b.s 1 K) (hh : b.Hybrid q m) (i : ℕ) :
    ∃ (q' : PacketRF W P E) (m' : MarkMap T (W.R P)),
      q'.Full b.s (scale b.l i) K ∧ b.Hybrid q' m' := by
  obtain ⟨Y,hy⟩ := W.N.exists_rk_eq (scale_pos b.l i).le
  have h := hf.right Y
  rw [hy, one_mul] at h
  exact ⟨_, _, h, hh.right b.closed hf.typed Y⟩

end Padding

end Exit

open Diagonal

theorem detects_rat {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
    {E : Curve} {q : PacketRF W P E} {s c} (h : q.Basic s c) :
    SeesMarks q s (fun b => RatReal b ∧ 0 ≤ b) :=
  fun _ _ _ hA hA' hv _ _ _ _ _ e =>
    h.map_cut_le hA hv h.toCore hA' hv fun d hr hd => e d ⟨hr,hd⟩

theorem exit [UPTheory] [MachineTheory] [Second]
    [PacketRF.Transport] [PacketRF.Shortening] : Exit where
  exit := by
    intro T _ W _ _ _ _ _ _ P _ E K b s q₀ m₀ good hf₀ hh₀ sub
    obtain ⟨C,H⟩ := MachineTheory.facility W P E good
    let U := hyperfilter ℕ
    obtain ⟨M,hM⟩ := H.simple U
    choose q m hf hh using Exit.inflate hf₀ hh₀
    have acts (i) : Acts b.s b.l (q i).toWallRep (m i) :=
      ⟨(hh i).laws, (hh i).linear, (hh i).cover⟩
    obtain ⟨n,tr⟩ := Second.transfer U b.pairable (fun i => (hf i).wall) acts
    have hn : UltraMarkedOn U b.r (Exit.frozen b q) (WallDom.rat b.r).Valid
        (fun _ _ => True) (fun d => RatReal d ∧ 0 ≤ d) n :=
      { laws := tr.acts.laws
        linear := tr.acts.linear
        cover := tr.acts.cover
        map_cut ha hk hu hv _ := Exit.preserves (fun i => (hf i).toBasic) hh tr
          ha hk hu hv (hv.mono b.right) hv.ray }
    have hq : ∀ᶠ i in U, (Exit.frozen b q i).Full b.r 1 K :=
      .of_forall fun i => Exit.frozen_full b (hf i)
    have h := hM.full hq
    exact Exit.remove sub h (hM.send_marker (full_controlled C hq)
      (rat_mark_closed b.r) (detects_rat h.toBasic) hn)

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
