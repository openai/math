module

import OAI.NumberTheory.Langlands.RawPP.Hom.ArrayHom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.Placed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.MobileMetric
import OAI.NumberTheory.Langlands.ArrayMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.Sequences

/-! # Nominal space structure from dense placement -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.Placed

open Filter Topology
open scoped Pointwise

variable {K : WordKit} {a b : Mat} {X Y : Word}

section Action

variable {S : RankPP Mat} (P : K.Placed S)

def move (g : Sym) : K.Placed S where
  put e := P.put (g • e)
  put_cyl f e _ p := P.put_cyl f (g • e) p

namespace IsDense
variable {P} [S.Complete] (h : P.IsDense)

def act (g : Sym) : S.Emb S :=
  (h.exists_extend (P.move g)).choose

theorem act_put (g : Sym) (e : X.Placement) (p : (K.sys X).pred a) :
    h.act g (P.put e p) = P.put (g • e) p :=
  (h.exists_extend (P.move g)).choose_spec e p

def mobile : MobilePP ℝ where
  toRankPP := S
  len_one := by
    let e := Wire.place default
    rw [← (P.put e).app_top, (P.put e).len_app, UnitPP.len_one]
  rename g := (h.act g).toHom
  len_rename g _ p := (h.act g).len_app p
  rename_one p := by
    have : h.act 1 = .id S := h.ext _ _ (by simp [act_put])
    rw [this]; rfl
  rename_mul g f _ p := by
    have : h.act (g*f) = (h.act g).comp (h.act f) := h.ext _ _ (by simp [act_put,mul_smul])
    rw [this]; rfl

end IsDense
end Action

variable {S : MobilePP ℝ}

structure Good (P : K.Placed S) : Prop where
  dense : P.IsDense
  smul (g : Sym) {X : Word} (e : X.Placement) {a} (p : (K.sys X).pred a) :
    g • P.put e p = P.put (g • e) p

theorem IsDense.good {T : RankPP Mat} [T.Complete] {P : K.Placed T} (h : P.IsDense) :
    Good (S := h.mobile) P :=
  ⟨h,by intros; exact h.act_put ..⟩

namespace Good
variable {P : K.Placed S} (H : P.Good)
include H

theorem approx (p : S.pred a) :
    ∃ (X : ℕ → Word) (e : ∀ n, (X n).Placement) (x : ∀ n, (K.sys (X n)).pred a),
      Tendsto (fun n => P.put (e n) (x n)) atTop (𝓝 p) := by
  obtain ⟨q,hq,t⟩ := mem_closure_iff_seq_limit.mp (H.dense _ p)
  change ∀ n, P.IsWord (q n) at hq
  choose X e x hx using hq
  exact ⟨X,e,x,by simp only [hx]; exact t⟩

theorem hasLocal : S.HasLocal := by
  intro a p
  obtain ⟨X,e,x,hx⟩ := H.approx p
  refine ⟨_, Local.iUnion_countable (fun n => (e n).local_range),
    (S.isClosed_supports _).mem_of_tendsto hx (Eventually.of_forall fun n => ?_)⟩
  intro g hg
  rw [H.smul, (e n).supports g (fun w hw => hg w (Set.mem_iUnion_of_mem n hw))]

theorem relocate {p : S.pred a} {q : S.pred b} (h : Apart p q)
    {X Y : ℕ → Word} {e : ∀ n, (X n).Placement} {d : ∀ n, (Y n).Placement}
    {x : ∀ n, (K.sys (X n)).pred a} {y : ∀ n, (K.sys (Y n)).pred b}
    (hx : Tendsto (fun n => P.put (e n) (x n)) atTop (𝓝 p))
    (hy : Tendsto (fun n => P.put (d n) (y n)) atTop (𝓝 q)) :
    ∃ (e' : ∀ n, (X n).Placement) (d' : ∀ n, (Y n).Placement),
      Tendsto (fun n => P.put (e' n) (x n)) atTop (𝓝 p) ∧
      Tendsto (fun n => P.put (d' n) (y n)) atTop (𝓝 q) ∧
      ∀ n, Disjoint (e' n).range (d' n).range := by
  obtain ⟨g,f,hg,hf,hD⟩ := h.relocate
    (Local.iUnion_countable fun n => (e n).local_range)
    (Local.iUnion_countable fun n => (d n).local_range)
  refine ⟨fun n => g • e n, fun n => f • d n, ?_, ?_, ?_⟩
  · rw [← hg]; simp only [← H.smul]
    exact ((S.isometry g).continuous.tendsto _).comp hx
  · rw [← hf]; simp only [← H.smul]
    exact ((S.isometry f).continuous.tendsto _).comp hy
  · intro n
    simp only [Word.Placement.range_smul]
    exact hD.mono (Set.image_mono (Set.subset_iUnion (fun i => (e i).range) n))
      (Set.image_mono (Set.subset_iUnion (fun i => (d i).range) n))

theorem induction₂ (s : Set (S.pred a × S.pred b)) (hs : IsClosed s)
    (hn : ∀ {X Y : Word} (c : (X.pair Y).Placement)
      (x : (K.sys X).pred a) (y : (K.sys Y).pred b),
      (P.put c (K.cyl (X.inl Y) x), P.put c (K.cyl (X.inr Y) y)) ∈ s)
    {p : S.pred a} {q : S.pred b} (h : Apart p q) : (p,q) ∈ s := by
  obtain ⟨X,_,x,hx⟩ := H.approx p
  obtain ⟨Y,_,y,hy⟩ := H.approx q
  obtain ⟨e,d,hx',hy',hd⟩ := H.relocate h hx hy
  refine hs.mem_of_tendsto (hx'.prodMk_nhds hy') (Eventually.of_forall fun n => ?_)
  simpa only [P.put_cyl, Word.Placement.pull_pair_inl, Word.Placement.pull_pair_inr]
    using hn ((e n).pair (d n) (hd n)) (x n) (y n)

theorem hasRectLen : S.HasRectLen := by
  intro a b p q h
  refine H.induction₂ {r : S.pred a × S.pred b | S.len (S.rect r.1 r.2) =
    S.len r.1 * S.len r.2} ?_ ?_ h
  · exact isClosed_eq (continuous_rk.comp (S.lipschitz_rect a b).continuous)
      ((continuous_rk.comp continuous_fst).mul (continuous_rk.comp continuous_snd))
  · intro X Y c x y
    simp only [Set.mem_ofPred]
    rw [← (P.put c).app_rect, (P.put c).len_app]; simp

def space [S.Complete] : Space where
  toMobilePP := S
  exists_local := H.hasLocal
  len_rect := H.hasRectLen
  complete := ‹_›

end Good

noncomputable abbrev IsDense.space {T : RankPP Mat} [ht : T.Complete]
    {P : K.Placed T} (h : P.IsDense) : Space :=
  letI : h.mobile.Complete := ht
  h.good.space

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.Placed
