module

public import OAI.NumberTheory.BSD.C06.Marked.Tests
public import OAI.NumberTheory.BSD.C06.Diagonal.TestLink
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Defs
public import OAI.NumberTheory.BSD.C04.Packet.Pi
public import OAI.NumberTheory.BSD.Cat.Ultra.Sum
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Ops
import OAI.NumberTheory.BSD.Cat.Ultra.Corr

/-!
# Transport of candidate costs

Works for ultralimits, direct sums, amplification.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C06.Marked
open RankCircuits.EC ShaFiniteness Stage Obj

variable [RFClosed] {α β : Type} [Finite α] [Finite β]
  {S T : ArithSys} {E : Geo} {M : MarkAlg} {z : Zone α β}

variable {I : Type} {P : Transport (fun _ : I => S.R E) (T.R E)}
  {Q : Transport (fun _ : I => S.A.G) T.A.G} [P.Exact] [Q.Exact]
  {X : I → PacketSys S E β} {Y : PacketSys T E β}

abbrev SlotLink
    (Q : Transport (fun _ : I => S.A.G) T.A.G)
    (X : I → PacketSys S E β) (Y : PacketSys T E β) :=
  ∀ (b : Box) (w : ℝ) A, Q.Link (fun i => (slotFun S E b w).obj ((X i).W A))
    ((slotFun T E b w).obj (Y.W A))

variable
  (links : ∀ A, P.Link (fun i => (X i).W A) (Y.W A))
  (slots : SlotLink Q X Y)

/-- Costs scale along any scalar relation scaling all volumes. -/
theorem move_cost
    (R : (I → ℝ) → ℝ → Prop)
    (hr : ∀ {U V}, P.Link U V → R (fun i => (U i).vol) V.vol)
    (hs : ∀ {U V}, Q.Link U V → R (fun i => (U i).vol) V.vol)
    (square : ∀ b w, Transport.Square id (fun _ => slotFun S E b w) (slotFun T E b w) P Q)
    (compat : ∀ b w A, (square b w).Compat
      (fun _ => (slotFun S E b w).root _) ((slotFun T E b w).root _) (links A) (slots b w A))
    (pkt : ∀ b w A v g d, (slots b w A).relCut (fun i => primal (X i) A b w v g d)
      (primal Y A b w v g d))
    (wall : ∀ p A B, (links A).relHom (links B)
      (fun i => ((X i).D p).run A B) ((Y.D p).run A B))
    (lin : ∀ A c, (links A).relHom (links A)
      (fun _ => (S.kRF E).map _ c) ((T.kRF E).map _ c))
    (r : ∀ i, Raw (X i) M z) :
    ∃ s : Raw Y M z, ∀ t, R (fun i => cost (X i) (r i) t) (cost Y s t) := by
  let s : Raw Y M z := RawActs.through links r
  have h : RawActs.Linked links r s := RawActs.linked_through links r
  refine ⟨s, ?_⟩
  rintro (t|p)
  · exact h.err_rel wall lin R hr t
  have hg : (slots p.b p.w p.A).relCorr (slots p.b p.w p.B)
      (fun i => p.rel (X i) (r i)) (p.rel Y s) := by
    change ((slots p.b p.w p.A).prod (slots p.b p.w p.B)).relCut _ _
    exact ((((compat p.b p.w p.A).prod (compat p.b p.w p.B)).relCut (h p.a p.h)
      (fun _ => rfl)).mp rfl)
  have hp A : (slots p.b p.w A).relCut (fun i => p.cut (X i) A) (p.cut Y A) := pkt ..
  have left := (hp p.A).inf hg.dom
  have right := hg.comap (hp p.B)
  simpa only [Cut.vol_interval, cost, Probe.loss] using hs ((slots p.b p.w p.A).interval right left)

section

variable [Fintype I]

lemma slot_piMap {X Y : I → (S.R E).Obj}
    (f : ∀ i, X i ⟶ₒ Y i) (b : Box) (w : ℝ) :
    (slotFun S E b w).map (Hom.piMap f) = Hom.piMap fun i => (slotFun S E b w).map (f i) := by
  change ((Hom.piMap f).rf.slot b w).fiber = _
  rw [Hom.rf_piMap]
  rfl

lemma slot_eval (X : I → (S.R E).Obj)
    (i : I) (b : Box) (w : ℝ) :
    (slotFun S E b w).map (eval X i) = eval (fun j => (slotFun S E b w).obj (X j)) i := by
  change ((eval X i).rf.slot b w).fiber = _
  rw [rf_eval]
  rfl

def sumSquare (S : ArithSys) (E : Geo)
    (I : Type) [Fintype I] (b : Box) (w : ℝ) :
    Transport.Square id (fun _ => slotFun S E b w) (slotFun S E b w)
      ((S.R E).sumTransport I) (S.A.G.sumTransport I) where
  adm _ := trivial
  app _ := .refl _
  naturality _ _ f := by
    exact slot_piMap f b w

lemma sum_compat (b : Box) (w : ℝ) (X : I → (S.R E).Obj) :
    (sumSquare S E I b w).Compat (fun i => (slotFun S E b w).root (X i))
      ((slotFun S E b w).root _) ((S.R E).sumLink X) (S.A.G.sumLink _) := by
  constructor
  exact ((slotFun S E b w).map_id ((S.R E).pi X)).symm

omit [RFClosed] in
lemma sum_scalars {C : Stage} (k : C.Scalars Kalg) (X : I → C.Obj) (c : Kalg) :
    (C.sumLink X).relHom (C.sumLink X)
      (fun i => k.map (X i) c) (k.map (C.pi X) c) := by
  have eq : k.map (C.pi X) c = Hom.piMap fun i => k.map (X i) c := by
    apply Hom.ext
    intro x
    exact funext fun i => DFunLike.congr_fun (k.comm (eval X i) c) x
  rw [eq]
  exact sumLink_relHom _

theorem sum_cost (X : I → PacketSys S E β)
    (r : ∀ i, Raw (X i) M z) :
    ∃ s : Raw (PacketSys.pi X) M z,
      ∀ t, cost (PacketSys.pi X) s t = ∑ i, cost (X i) (r i) t := by
  refine move_cost (X := X) (Y := .pi X) (fun _ => (S.R E).sumLink _)
    (fun _ _ _ => S.A.G.sumLink _)
    (fun f x => x = ∑ i, f i)
    (fun l => l.sum_vol.symm) (fun l => l.sum_vol.symm)
    (sumSquare S E I) (fun b w _ => sum_compat b w _) ?_ ?_
    (fun _ c => sum_scalars _ _ c) r
  · exact fun _ _ _ _ _ _ => sumLink_relCut _
  · intro p A B
    rw [PacketSys.pi_D, WallAct.pi_run]
    exact sumLink_relHom _

end

end OAI.NumberTheory.BSD.C06.Marked
