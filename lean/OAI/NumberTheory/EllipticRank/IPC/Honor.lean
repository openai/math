module

public import OAI.NumberTheory.EllipticRank.IPC.Mask
public import OAI.NumberTheory.EllipticRank.IPC.Core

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

namespace Stage

variable {S T : D.Stage} {m : P.Menu} {u : P.Mask} {ws : Warm P} {p : P.Table}

structure AGREEMENT (S : D.Stage) (m : P.Menu) (u : P.Mask) (ws : Warm P) (p : P.Table)
    : Prop extends S.Model S where
  ink : S.ink ≤ P.s.H
  has : ∀ v l, m.fits l → S.wallet.Has ((back ws v).slots.prod (l.map u.play.slot))
  agrees : ∀ v (A : Block _ _), m.fits A.slots → p.cost v A = S.wallet.quotes ws u v A

lemma AGREEMENT.reads (h : AGREEMENT S m u ws p)
    (g : S.Model T) (v) (a : D.Draw (back ws v).slots) (ma : a.box ⊆ T.box)
    (c : Ctx P.C.tokens.Sym) (fits : m.fits c.toSlotList)
    (x : D.Play u c) (mx : x.box ⊆ T.box)
    (d : Disjoint a.box x.box)
    (r : D.Box) (er : T.box \ (a.box ∪ x.box) = r)
    (f) (act : Acts u c x f) :
    D.Reads T.τ p v
      (widen (tray r) + a.showAt v (back ws v))
      (S.wallet.q.cost v (back ws v)) c f := by
  intro s t
  let A : Block _ (P.K.ports v) := ⟨c,s,t⟩
  let B := (back ws v).prod (A.map u.play)
  have sub : (a.pair x d).box ⊆ T.box := by rw [Draw.pair_box]; exact Finset.union_subset ma mx

  have one : x.showAt v (A.map u.play) = (D.test v (c.reveals s + t)).pull f := by
    rw [← test_pull]
    exact congrArg _ (act.film s t)
  have eq : T.watch v B (a.pair x d) =
      widen (tap D.y.sym) + (widen (tray r) + a.showAt v (back ws v)) +
      (D.test v (c.reveals s + t)).pull f := by
    unfold B
    rw [watch,base,Draw.pair_box,er,map_add, Draw.show_pair, one]
    abel
  dsimp only
  rw [← eq]
  exact ⟨g.sound.toSafe.watch_valid v B sub,
    (h.agrees v A fits).trans
      (congrArg (· - S.wallet.q.cost v _) (g.cost v B (a.pair x d) sub))⟩

lemma AGREEMENT.start (h : AGREEMENT S m u ws p) (v) :
    ∃ (T : D.Stage) (a : D.Draw (back ws v).slots),
      S.Model T ∧ a.box ⊆ T.box ∧ (v = none → T = S) := by
  cases v with
  | none => exact ⟨S,Draw.nil _,h.toModel,by
      rw [Draw.box_empty _ (inferInstanceAs (IsEmpty Empty))]; exact Finset.empty_subset _,fun _ => rfl⟩
  | some v =>
    have fits : m.fits (.nil _) :=
      ⟨by rw [SlotList.size_nil]; exact Nat.zero_le _,SlotList.all_nil⟩
    obtain ⟨T,a,g,ma⟩ := h.state.draw h.ready (h.has (some v) _ fits).left
    exact ⟨T,a,g,ma,nofun⟩

private lemma rest_put {a b c : D.Box} (d : Disjoint c b) :
    (c ∪ b) \ (a ∪ b) = c \ a := by
  ext; simp; grind [Finset.disjoint_left.mp d]

lemma AGREEMENT.quote (h : AGREEMENT S m u ws p) : D.Quote m p where
  fresh v := by
    obtain ⟨T,a,g,ma,e⟩ := h.start v
    let side := widen (tray (T.box \ a.box)) + a.showAt v (back ws v)
    have watch : T.watch v (back ws v) a = widen (tap D.y.sym) + side := by
      rw [Stage.watch,base,map_add,add_assoc]
    refine ⟨T.τ,side,g.sound.y,watch ▸ g.sound.toSafe.watch_valid v _ ma,?_,?_⟩
    · rintro rfl
      have empty : a.box = ∅ := Draw.box_empty _ (inferInstanceAs (IsEmpty Empty))
      refine ⟨tray T.box,?_,tray_stamp ..,g.sound.good,g.sound.leak.trans ?_⟩
      · have showZero : a.showAt none (back ws none) = 0 := by
          erw [Draw.show_noop]
          simp [empty]
        simp [side, empty, showZero]
      · apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_right (e rfl ▸ h.ink) h.ready.leak_nn
    · intro c fits z d
      obtain ⟨x,boxEq,act⟩ := acts_import u c z
      have s : Supply T.τ.roots x.box := boxEq ▸ import_supply z d
      have Dsj := g.sound.toSafe.dis s

      have o := T.opens s
      have tr : (T.plus x.box).τ = T.τ.enlarge z.roots := by rw [τ_plus,boxEq,import_sites]
      rw [← watch, ← g.cost _ _ _ ma, ← tr]
      exact h.reads (g.more o) v a (ma.trans o.sub) _ fits x Finset.subset_union_right
        (Dsj.mono_left ma) _ (rest_put Dsj) _ act
  realization v c fits := by
    let A := back ws v
    obtain ⟨T,draw,g,m⟩ := h.state.draw h.ready (h.has v _ fits)
    obtain ⟨a,x,d,rfl⟩ := Draw.unpair (l := A.slots) (m := (u.play.ctx c).toSlotList) draw
    rw [Draw.pair_box, Finset.union_subset_iff] at m
    let f := x.read (u.play.ctx c)
    have act : Acts u c x f := rfl
    let r := T.box \ (a.box ∪ x.box)
    refine ⟨T.τ, widen (tray r) + a.showAt v A, _, f,
      g.sound.y, act.typed g.sound.toSafe m.2, h.reads g v a m.1 _ fits x m.2 d r rfl f act, ?_⟩
    intro b fits z mz
    obtain ⟨y,boxEq,j⟩ := acts_import u b z
    have s : Supply T.τ.roots y.box := boxEq ▸ import_supply z mz
    have Dsj := g.sound.toSafe.dis s
    obtain ⟨w,wb,wa⟩ := j.prod act (Dsj.symm.mono_right m.2)

    have o := T.opens s
    have tr : (T.plus y.box).τ = T.τ.enlarge z.roots := by rw [τ_plus,boxEq,import_sites]
    rw [← tr]
    refine h.reads (g.more o) v a (m.1.trans o.sub) _ fits w ?_ ?_ r ?_ _ wa
    · rw [wb]
      exact Finset.union_subset Finset.subset_union_right (m.2.trans o.sub)
    · rw [wb]
      exact Finset.disjoint_union_right.mpr ⟨Dsj.mono_left m.1,d⟩
    · rw [wb, Finset.union_comm y.box, ← Finset.union_assoc]
      exact rest_put Dsj

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
