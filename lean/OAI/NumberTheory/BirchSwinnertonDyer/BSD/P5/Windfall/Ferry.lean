module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Sail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Peel

/-!
# Executing the wide test

Both changes of aisle carry fans and are compatible with
adjunction along them.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {α β I J K : Type} [Finite I] [LinearOrder I]
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {C : Context} {P : Primary} {a b : Budget α} {a' b' : Budget β}
variable {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
variable {x : I} {c : α → ℝ} {e : I ↪ K} {f : J ↪ K}
variable {r k : Register}

namespace Stretch
variable (s : Stretch C A D e a b) (u : Bill C P a A x c) (z : Bill C P b D (e x) c)

abbrev pull (q : β → α) := s.reindex q (s.rate.comp q)

private def sail (p : Fringe a.loose) : (s.outing u z).Sail p where
  top := (s.pull p.drop).outing (u.pull p.drop) (z.pull p.drop)
  sq := s.loose.junction u.valid p.drop .rfl .rfl (s.pull p.drop).loose.rate
  fan F := (F.relax (c := b.loose) s.rate.loose.lin).inflate e (Ctrl.const _ C.R.ref)
  space := rfl
  time := rfl
  adj := ⟨VP.pullAdj (fringe_batch p) id s.rate.le (fun i => (patch C.R).mono (s.sub i).subset), rfl⟩

theorem coat (hr : r.Accurate) (hk : k.Accurate) :
    (r.dress u).Coat s.lane.path (k.dress z) (s.outing u z).txn :=
  (s.outing u z).coat hr hk (sail s u z)

end Stretch

namespace Guest
variable (g : Guest C a B)
private lemma read_two {γ : Type} {a'' : Budget γ}
    (p : β → α) (m : (a.comp p).LinLe a') (q : γ → β) (n : (a'.comp q).LinLe a'') :
    ((g.reindex p m).reindex q n).read = (g.reindex (p ∘ q) (m.then n)).read := by
  refine (Txn.viaTxn_chain (C.model.reindex g.valid p m) g.read
    (C.model.reindex (g.valid.reindex p m) q n)).symm.trans ?_
  exact congrArg (fun i => (g.read.change (House.pull _ (p ∘ q) (m.then n).le)).pre i.symm)
    (two_passes g.valid p m q n g.d g.conc)

private lemma read_comm (q : β → α) :
    (g.ease.pull q).read = (g.pull q).ease.read :=
  (g.read_two id a.linLe_loose q .rfl).trans
    (g.read_two q .rfl id (a.comp q).linLe_loose).symm

end Guest

namespace Hitch
variable (s : Hitch C A B D e f) (g : Guest C a B)
variable (u : Bill C P a A x c) (z : Bill C P a D (e x) c)

private lemma sq (q : β → α) : Junction (s.outing g u z).txn
    ((s.pull q).outing (g.pull q) (u.pull q) (z.pull q)).txn (u.pullTxn q) (z.pullTxn q) := by
  let rev (i : RepAt _ (g.ease.pull q).d (g.ease.pull q).Y) :
      Txn (Obj.change ((s.pull q).F (g.ease.pull q))) ((s.pull q).τ (g.ease.pull q))
        (u.pull q).X (z.pull q).X :=
    (s.pull q).txn { (g.ease.pull q) with read := i } (u.pull q).valid
  have h : (s.pull q).txn (g.ease.pull q) (u.pull q).valid =
      ((s.pull q).outing (g.pull q) (u.pull q) (z.pull q)).txn :=
    congrArg rev (g.read_comm q)
  rewrite [← h]
  exact s.junction g.ease u.valid q .rfl

private def sail (p : Fringe a.loose) : (s.outing g u z).Sail p where
  top := (s.pull p.drop).outing (g.pull p.drop) (u.pull p.drop) (z.pull p.drop)
  sq := s.sq g u z p.drop
  fan F := by
    let r := Ctrl.const a.loose.u C.R.ref
    have h := (F.inflate e r).boxplus (g.ease.d.inflate r f) r
    have j : p.up (g.ease.d.inflate r f) = (p.up g.ease.d).inflate (Ctrl.const _ C.R.ref) f :=
      g.ease.d.reindex_inflate p.drop p.lin r f
    rw [j] at h
    exact h
  space := rfl
  time := rfl
  adj := ⟨VP.freezeAdj (fun i => (patch C.R).cross (s.fork i))
    ((step C.R a B).obj g.Y) (fringe_batch p),rfl⟩
theorem coat (hr : r.Accurate) (hk : k.Accurate) :
    (r.dress u).Coat (s.lane g).path (k.dress z) (s.outing g u z).txn :=
  (s.outing g u z).coat hr hk (sail s g u z)

end Hitch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
