module

public import OAI.NumberTheory.EllipticRank.IPC.Deal
public import OAI.NumberTheory.EllipticRank.IPC.Play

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

namespace Draw

lemma read_pull {c : Ctx P.W.Sym} {π : E.Perm} {x y : D.Draw c.toSlotList}
    (h : ∀ i, x.sig i ∘ π.act = y.sig i) :
    x.read c ∘ π.act = y.read c :=
  (y.read_eq c _ (fun i => by rw [← Function.comp_assoc,sym_read,h])).symm

lemma film_pull {Q : Flow.Ports} (A : Block P.W.Sym Q) {π : E.Perm} {x y : D.Draw A.slots}
    (h : ∀ i, x.sig i ∘ π.act = y.sig i) :
    (x.film A).pull π.act = y.film A := by rw [film,Test.pull_pull,read_pull h,film]

variable (A : Cold P) (x : D.Draw A.slots)

lemma knows_film (τ : E.Trace) : τ.Knows (x.film A) (tray x.box) :=
  Live.pull (Live.map (Live.pi (f := fun w i => x.sig i w)
    (fun i => .le (in_tray (x.mem i) _))) A.c.symbols.symm) _

lemma of_film (τ : E.Trace) : τ.Knows (tray x.box) (x.film A) :=
  .blind (by rw [film_cold,Test.add_stamp,starts_stamp,tray_stamp]; exact Test.fst_le)

def peel : D.Cut := ⟨x.box,∅,∅,x.film A⟩

lemma peel_sound {T : D.Stage} (m : x.box ⊆ T.box) : (x.peel A).Sound T where
  take := m
  out := by simpa [peel] using x.knows_film A ((x.peel A).foyer T)
  recover := by simpa [peel] using x.of_film A ((x.peel A).foyer T)

  stable π f _ := ⟨x.film_pull A (fun i => f _ (x.mem i)), by simp [peel]⟩
  sep := by simp [peel]
  owned := by simp [peel]
  typed := by simp [peel]
  sites := by simp [peel]
  dis := by simp [peel]
  ht := by simp [peel]
  linear := by simp [peel]
  absorb := by simp [peel]
  swaps := by simp [peel]

end Draw

namespace Cut
open Stage
variable {C : D.Cut} {S V U : D.Stage}

/-- Secant estimate of output cold price. -/
lemma secant {t k} {Y}
    (b : (C.foyer U).Bid none (C.freeze.dil t + Y) k) (g : (C.post U).τ.Good Y) :
    (C.post U).τ.p Y ≤ k - t * C.charge U := by
  rw [← C.charge_eq]
  exact b.peel_cold g

lemma Pair.secant (r : C.Pair S V U) (B : Cold P) (y : D.Draw B.slots)
    (m : y.box ⊆ (C.post U).box) {t k}
    (b : (C.foyer U).Bid none (C.freeze.dil t + (C.post U).block B y) k) :
    V.wallet.cold B ≤ k - t * C.charge U := by
  rw [r.post.cold B y m]
  exact Cut.secant b (r.post.sound.block_good B m)

variable (A B : Cold P) (x : D.Draw A.slots) (y : D.Draw B.slots)

lemma Pair.peel (r : (x.peel A).Pair S V U) (m : y.box ⊆ (x.peel A).keep U) :
    S.wallet.cold A + V.wallet.cold B ≤ S.wallet.cold (A.prod B) := by
  have h : x.box ⊆ U.box := r.take
  have d : Disjoint x.box y.box := ((x.peel A).take_dis U).symm.mono_right m

  have f : (x.peel A).foyer U = U.τ := by simp [foyer,Draw.peel]
  have e : S.wallet.cold A = 1 * (x.peel A).charge U := by
    rw [r.pre.cold A x h,one_mul,charge,f]
    simp [tape,hold,Draw.peel,block,add_comm]
  have p : (x.pair y d).box ⊆ U.box := by rw [Draw.pair_box]; exact Finset.union_subset h (r.left m)
  rw [e, ← le_sub_iff_add_le', r.pre.cold (A.prod B) (x.pair y d) p]
  apply r.secant B y (r.right m)
  suffices z : (x.peel A).freeze.dil 1 + ((x.peel A).post U).block B y =
      U.block (A.prod B) (x.pair y d) by
    rw [f,z]
    exact (r.pre.sound.block_good (A.prod B) p).bid
  rw [block,block,Draw.film_pair,Draw.pair_box]
  have u : ((x.peel A).post U).base y.box = U.base (x.box ∪ y.box) := by
    have k : (U.box \ x.box) \ y.box = U.box \ (x.box ∪ y.box) := by ext; simp [and_assoc]
    simp [base,Cut.post,keep,Draw.peel,k]
  rw [u,add_left_comm]
  simp [Draw.peel]

end Cut

lemma Stage.State.peel (R : D.Ready) {S : D.Stage} (g : S.State) (A B : Cold P)
    (h : S.wallet.Has (A.prod B).slots) :
    ∃ V : D.Stage, V.State ∧ Receipt S.wallet A.slots V.wallet ∧
      S.wallet.cold A + V.wallet.cold B ≤ S.wallet.cold (A.prod B) := by
  rw [Block.slots_prod] at h
  obtain ⟨T,x,a⟩ := g.draft R h.left

  have d : (x.peel A).Deal S T x := ⟨a,rfl,x.peel_sound A a.sub⟩
  obtain ⟨_,y,o,m⟩ := d.side h
  exact ⟨_,d.state,d.receipt,(d.pair o).peel A B x y m⟩

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
