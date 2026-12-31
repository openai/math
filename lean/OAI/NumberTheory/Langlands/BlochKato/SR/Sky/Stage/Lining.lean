module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Stitch
public import OAI.NumberTheory.Langlands.BlochKato.HS.TraceAPI

import OAI.NumberTheory.Langlands.BlochKato.Ripe
import OAI.NumberTheory.Langlands.BlochKato.SR.EditTap

/-!
# Recovery on baseline layers
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage

open EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S} {o : Bool} {Y : Sky T}
    {D : Deck} (s : Y.Stage o D) (N : ℕ → ℕ+)

lemma read_rel {a : T.R} {r : Render a} (g : r.Sound) [IsEmpty r.q.Id] (i : T.I) (z) :
    (r.plan i).rel.rel z =
      r.q.age (T.blur i z) • r.spread i (r.q.rel i) (T.record i z) := by
  refine (g.rel i z).trans ?_
  rw [Fintype.sum_option,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

private lemma script_zero {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : Surface G} {A : Lab finiteKit} {σ : Script B.D A}
    (h : σ.relOnly = σ) (z : ∀ x, σ.rel x = 0) : σ = 0 := by
  rw [← h]
  funext a b
  have e : B.age (σ a b) = 0 := by
    ext x
    exact congrFun (congrFun (z x) a) b
  change B.rel _ = 0
  rw [e,map_zero]

@[instance_reducible] def lining : Layer T.music D where
  I := ℕ × T.I
  U := Y.V
  s i := (T.view o i.2).device T.music (B.C.tr _) ((Y.spool o s.a N i.1).plan i.2)
    1 one_pos
  rep i x := Y.spoolPt o s.a N (s.asPoint x) i

private lemma ripe [HS.TraceAPI] (ready : Y.Ready) (wet : T.Wet) (p) (i) :
    ((s.lining N).s (p,i)).Ripe := by
  let r := Y.spool o s.a N p
  have g : r.Sound := (ready.capital p).gates 0 Edit.valid_zero _ _ _
  have v := g.valid i
  apply Engine.Hydrated.ripe (R := T.music) (wet o i) (B.C.compatible S (T.k i)) v
  apply script_zero v.relOnly
  intro z
  let : IsEmpty r.q.Id := inferInstanceAs (IsEmpty Empty)
  exact (read_rel g i z).trans (zero_smul ℝ _)

lemma lining_uses [HS.TraceAPI] (ready : Y.Ready) (wet : T.Wet) (h : Y.Thread) :
    ∃ N, (s.lining N).Uses Device.Ripe := by
  obtain ⟨a,v,rfl⟩ := s
  let s : Y.Stage o _ := ⟨a,v,rfl⟩
  obtain ⟨N,t,d⟩ := h.recover o a
  have iso : (s.lining N).Iso := (realize t).tendsto_dist
  let := ready.rich
  refine ⟨N, iso,d,?_,fun i => s.ripe N ready wet i.1 i.2,
    inferInstanceAs (Y.U.prod T.U).CI⟩
  intro _ ht
  refine Eventually.of_forall ?_
  rintro ⟨p,i⟩
  have z : 0 ≤ (Y.spool o a N p).price i := h.pricing o p a _ _ _
  exact ht.le.trans (mul_nonneg (sq_nonneg _) z)

end OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage
