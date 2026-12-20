module

public import OAI.NumberTheory.EllipticRank.IPC.Observe

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {l : SlotList P.C.Slot}

def importTag (z : D.Fresh l) : D.Draw (l.map P.supply.slot) where
  atSlot i := D.buy (l.slot i) (z.seat i)
  inj := fun _ _ e => z.inj (congrArg Ticket.loc e)

lemma import_sites (z : D.Fresh l) : sites (importTag z).box = z.roots := by
  ext r
  rw [sites,Draw.box,Finset.image_image,z.mem_iff,Finset.mem_image]
  exact ⟨fun ⟨i,_,e⟩ => ⟨i,e⟩,fun ⟨i,e⟩ => ⟨i,Finset.mem_univ _,e⟩⟩

lemma import_supply (z : D.Fresh l) {r} (d : Disjoint r z.roots) :
    Supply r (importTag z).box where
  dis := by rwa [import_sites]
  fresh _ m := by obtain ⟨_,rfl⟩ := (importTag z).mem_iff.mp m; exact ⟨_,_,rfl⟩
  inj := by
    intro p mp q mq e
    obtain ⟨i,rfl⟩ := (importTag z).mem_iff.mp mp
    obtain ⟨j,rfl⟩ := (importTag z).mem_iff.mp mq
    exact congrArg _ (z.inj (show z.root i = z.root j from e))

lemma import_label (c : Ctx P.C.Sym) (z : D.Fresh c.toSlotList) :
    (importTag z).read (P.supply.ctx c) = D.label c z := by
  apply Draw.read_eq
  intro i
  funext w
  have e : c.sym i (D.label c z w) = D.issue _ (z.seat i) w := by simp [label,Ctx.sym]
  exact congrArg (P.supply.alphabet (c.slot i)) e

namespace Stage

lemma Safe.import_H (R : D.Ready) {S : D.Stage} (g : S.Safe) (z : D.Fresh l)
    (d : Disjoint S.τ.roots z.roots) {F : Type} {f : E.Ω → F}
    (live : (S.plus (importTag z).box).τ.Live (S.plus (importTag z).box).foot f) :
    (S.plus (importTag z).box).τ.H (S.plus (importTag z).box).foot f =
      (S.τ.enlarge z.roots).H (S.foot + tap z.sym) f := by
  have h := import_supply z d
  have G := (g.plus R h).good
  rw [τ_plus, import_sites, foot_shift _ (g.dis h)] at live G ⊢
  have U := g.good.enlarge (z.good 0) d
  have j : tap z.sym ≤ tray (importTag z).box :=
    (z.from_roots 0).trans (by simpa only [import_sites] using h.raw R 0)
  have k : (S.τ.enlarge z.roots).Knows (S.foot + tray (importTag z).box) (S.foot + tap z.sym) :=
    .add (.le Test.fst_le)
      ((h.knows R _).up (add_le_add S.y_foot (by rw [import_sites]; exact z.to_roots 0)))

  exact (U.H_frame G live k).antisymm (G.H_frame U (live.trans k) (.le (add_le_add le_rfl j)))

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
