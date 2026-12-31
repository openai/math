module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cotangent
public import OAI.NumberTheory.Langlands.AG.TangentFrob
public import OAI.NumberTheory.Langlands.AG.GD.Coin.CoinDet
public import OAI.NumberTheory.Langlands.AG.PaneSES

/-!
# The panel cotangent relation

Leg panels connect successive vertices by a path in the sense
of `AG.Tangent`. Going around gives Frobenius, with a permutation of
the factors. Hence each vertex is cyclic, giving cotangent blocks. We
do the argument first at full span, obtaining zero total determinant,
to economize on which classes must actually be measured.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Tangent

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace GD.Coin

def bundle (c : G.Coin ι) : Bundle G :=
  ⟨c.eqc, _, c.hasRank⟩

def vec (c : G.Coin ι) := c.bundle.vec

lemma Lift.vec_eq {c d : G.Coin ι} (m : c.Lift d) [IsIso m.hom] :
    c.vec = d.vec :=
  let i := asIso m.hom
  Tangent.vec_eq.mpr ⟨rfl, ⟨i⟩⟩

lemma det_vec (c : G.Coin ι) : c.vec.det = wt c.line :=
  congrArg RealCoeff.of c.det_cls

lemma fr_vec (p : ℕ) [Fact p.Prime] [ZeroCast k p] (c d : G.Coin ι)
    (h : ∀ {A} (a : G.arr A), d.mat a = (c.mat a).map (pfrob A p)) :
    c.vec.fr p = d.vec :=
  Tangent.vec_eq.mpr ⟨rfl, ⟨eqToIso (c.frobPull_eq p d h)⟩⟩

end GD.Coin

namespace GD.Pane

variable {p : ι → Prop} [DecidablePred p] (P : G.Pane p)

lemma seq_src : Vec.Seq true P.high.vec P.low.vec P.src.vec :=
  let e : P.low.bundle.rank + P.high.bundle.rank = P.src.bundle.rank :=
    (Nat.add_comm ..).trans ((Fintype.card_sum ..).symm.trans (Fintype.card_congr (Equiv.sumCompl p)))
  Vec.SES.vec (i := P.lowSrc) (p := P.srcHigh) e P.src_bshort

lemma seq_dst : Vec.Seq false P.high.vec P.low.vec P.dst.vec :=
  let e : P.high.bundle.rank + P.low.bundle.rank = P.dst.bundle.rank :=
    (Fintype.card_sum ..).symm.trans (Fintype.card_congr (Equiv.sumCompl p))
  Vec.SES.vec (i := P.highDst) (p := P.dstLow) e P.dst_bshort

omit [DecidablePred p] in
lemma src_eq_dst (h : (∀ i, p i) ∨ (∀ i, ¬ p i)) : P.src = P.dst := by
  apply Coin.ext
  intros
  ext i j
  apply P.match_diag
  rcases h with h | h <;> simp [h]

end GD.Pane

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Step

variable {n : ℕ} {E : Type} (s : Step n E)

lemma all_or_empty {e} (he : e ≠ s.factor) :
    (∀ i, s.High e i) ∨ (∀ i, ¬s.High e i) := by
  cases h : s.down <;> simp [High, h, he]

lemma line_block (h : s.rank = 1) :
    Fintype.card {i // s.High s.factor i} = 1 ∨ Fintype.card {i // ¬s.High s.factor i} = 1 := by
  have card (p : Fin n → Prop) [DecidablePred p] (hp : ∀ i, p i ↔ i.val < s.rank) :
      Fintype.card {i // p i} = 1 :=
    let e : {i // p i} ≃ Fin s.rank :=
      ⟨fun i => ⟨i.val, (hp _).mp i.prop⟩, fun i => ⟨i.castLE s.rank_le, (hp _).mpr i.prop⟩,
        fun _ => rfl, fun _ => rfl⟩
    (Fintype.card_congr e).trans ((Fintype.card_fin _).trans h)
  cases d : s.down with
  | true => exact .inl (card _ (fun i => by simp [High,d]))
  | false => exact .inr (card _ (fun i => by simp [High,d]))

end Step

namespace Wall.Shape

open AG Tangent

variable {R : Roster} (S : Shape R) (M : Span (S.gd 1))

local notation "dyn" => frobeniusDynamics R.k R.p

structure Reads : Prop where
  rankOne : S.RankOne
  high (j : S.Panel) : wt (S.panelLine j) ∈ M
  low (j : S.Panel) : wt (S.activePane j).low.line ∈ M

lemma pane_line (h : S.RankOne) (j : S.Panel) :
    (S.activePane j).high.bundle.rank = 1 ∨ (S.activePane j).low.bundle.rank = 1 := by
  refine ((S.profile j.1).step j.2).line_block ?_
  rcases j with ⟨i, t | t⟩
  · exact h i _ (List.get_mem ..)
  · rfl

lemma src_vec (i j e) :
    (S.pane i j e).src.vec = ((S.prevLead i j).coin e).vec :=
  (S.srcLift i j e).vec_eq

namespace Reads

variable {S M} (h : S.Reads M)
include h

lemma edge (j : S.Panel) :
    Vec.Path M (S.activePane j).src.vec (S.activePane j).dst.vec := by
  let P := S.activePane j
  have rk : P.high.vec.rank = 1 ∨ P.low.vec.rank = 1 := S.pane_line h.rankOne j
  apply Vec.Path.panel dyn P.seq_src P.seq_dst (rk.imp le_of_eq le_of_eq)
  · change P.high.vec.det ∈ M
    rw [GD.Coin.det_vec]; exact h.high j
  · change P.low.vec.det ∈ M
    rw [GD.Coin.det_vec]; exact h.low j

lemma all_edge (i) (j) (e) :
    Vec.Path M (S.pane i j e).src.vec (S.pane i j e).dst.vec := by
  by_cases he : e = ((S.profile i).step j).factor
  · subst e; exact h.edge ⟨i,j⟩
  rw [(S.pane i j e).src_eq_dst (Step.all_or_empty _ he)]

lemma path (i v e) :
    Vec.Path M (S.vertexCoin i 0 e).vec (S.vertexCoin i v e).vec := by
  induction v using Fin.induction with
  | zero => exact .refl
  | succ t ih =>
    apply ih.trans
    have eqn : (S.pane i (.inl t) e).src.vec = (S.vertexCoin i t.castSucc e).vec :=
      S.src_vec i (.inl t) e
    rw [← eqn]
    exact h.all_edge i (.inl t) e

lemma cyclic (i v e) : (dyn).Cyclic M (S.vertexCoin i v e).vec := by
  suffices (dyn).Cyclic M (S.vertexCoin i 0 e).vec from this.path (h.path i v e)
  refine Dynamics.cyclic_of_perm R.σ dyn (fun e => (S.vertexCoin i 0 e).vec) M (fun e => ?_) e
  rw [← GD.Coin.fr_vec R.p _ _ (S.vertexCoin_zero_mat i e), (S.endLift i e).vec_eq]
  exact Vec.Path.fr dyn (Vec.Path.symm (h.path i _ e))

lemma src (i j e) : (dyn).Cyclic M (S.pane i j e).src.vec := by
  rw [(S.srcLift i j e).vec_eq]
  cases j with
  | inl t => exact h.cyclic i t.castSucc e
  | inr t =>
    erw [S.coin_one]
    refine ⟨1, by decide, ?_⟩
    rw [Function.iterate_one]
    simp only [frobeniusDynamics]
    rw [GD.Coin.fr_vec R.p _ 1]
    intro A a; exact (Matrix.map_one (pfrob A R.p) (map_zero _) (map_one _)).symm

end Reads

lemma reads (rk : S.RankOne) (h : ∀ j, wt (S.panelLine j) ∈ M) : S.Reads M := by
  have full : S.Reads ⊤ := ⟨rk, fun _ => trivial, fun _ => trivial⟩
  refine ⟨rk, h, fun j => ?_⟩
  let P := S.activePane j
  have z : wt P.high.line + wt P.low.line = 0 := by
    rw [← GD.Coin.det_vec, ← GD.Coin.det_vec, P.seq_src.det]
    exact (full.src ..).det
  rw [← neg_eq_iff_add_eq_zero.mpr z]
  exact M.neg_mem (h j)

lemma tangential (rk : S.RankOne) (h : ∀ j, wt (S.panelLine j) ∈ M) (j : S.Panel) :
    Tangential dyn (((S.profile j.1).step j.2).dim) (⟨_, h j⟩ : M) (S.cotangent j).eqc := by
  let P := S.activePane j
  refine Dynamics.Cyclic.tangential ((S.reads M rk h).src ..)
    (x := ⟨_, h j⟩) P.high.bundle P.low.bundle P.seq_src (S.pane_line rk j) P.high.det_vec ?_ (S.cotangentIso j)
  rw [← Step.card_upperIdx]
  exact Fintype.card_prod ..

end Wall.Shape

namespace Wall

open AG Tangent

theorem cotangentLaw : CotangentLaw := by
  intro R S rk X G f g M h j
  let p := RealCoeff.map (EPic.pull g)
  let N := M.comap p
  let i : Test N M := ⟨f,g,fun _ => id⟩
  have e (L : ELine _) : p (wt L) = wt (L.pull g) := RealCoeff.map_of ..
  have h' (j) : wt (S.panelLine j) ∈ N := by
    change p _ ∈ M
    rw [e]
    exact h j
  have eq : i.lin ⟨_, h' j⟩ = ⟨_, h j⟩ := Subtype.ext (e _)
  rw [← eq]
  exact ((S.tangential N rk h' j).pull i).block

end Wall

end OAI.NumberTheory.Langlands.LatticeModifications
