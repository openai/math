module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Post.PostMover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Rel
public import OAI.NumberTheory.Langlands.RelChange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover.MoverRotate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AF
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Nearness of relation sequences

In particular, additive functors scaling rank and moving spectators.
Use to compare relation expressions at two different passages by reflecting
equality at one passage back to nearness, then preserving at the other passage.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter Topology

namespace RelSeq

variable {I : Type} {R : I → Arith}
variable {A B : ∀ i, (R i).Bundle}

/-- Distance goes to zero. -/
def Near (U : UFrame I) (r s : RelSeq A B) : Prop :=
  Tendsto (fun i => dist (r i).sb (s i).sb) U.f (𝓝 0)

end RelSeq

namespace Bridge

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
variable {p : Passage U R S}
variable {A C : ∀ i, (R i).Bundle} {B D : S.Bundle}
variable {b : Bridge p A B} {d : Bridge p C D}
variable {r r' : RelSeq A C}

theorem Rel.near_iff {s s'} (hr : b.Rel d r s) (hr' : b.Rel d r' s') :
    r.Near U r' ↔ s = s' := by
  rw [RelSeq.Near, ← hr.cut.dist_iff]
  exact ⟨fun h => RelA.sb_inj.mp (h.unique hr'.cut), fun h => h.symm ▸ hr'.cut⟩

theorem Lifts.near_iff {f f'} (h : b.Lifts d r f) (h' : b.Lifts d r' f') :
    r.Near U r' ↔ f = f' := by
  rw [h.rel.near_iff h'.rel, ← RelA.sb_inj, RelA.sb_asRel, RelA.sb_asRel]
  exact Mor.graph_injective.eq_iff.trans (B.map_injective D).eq_iff

end Bridge

namespace AddMap

variable {R S : Arith} (m : AddMap R S) (k : ℝ)
variable (hk : ∀ X, S.rank (m.g X) = k * R.rank X)
include hk
variable {X Y : R.G}

theorem rk_sub (x : Sb X) : Ranked.rk (m.g.sub x) = k * Ranked.rk x :=
  (S.rank_iso (m.exactG.leftExact.objComp_isIso x).iso.symm).trans (hk _)

theorem dist_sub (x y : Sb X) : dist (m.g.sub x) (m.g.sub y) = k * dist x y := by
  change rdist _ _ = k * rdist _ _
  rw [rdist_eq, ← m.exactG.sub_sup, ← m.exactG.sub_inf, m.rk_sub k hk, m.rk_sub k hk, rdist_eq,
    mul_sub]

theorem dist_relMap (r s : RelA X Y) :
    dist (m.g.relMap r).sb (m.g.relMap s).sb = k * dist r.sb s.sb := by
  rw [AF.sb_relMap, AF.sb_relMap, (m.g.bipIso X Y).hom_isIso.monic.dist_push_eq, m.dist_sub k hk]

end AddMap

namespace Post

section

variable {I : Type} {U : UFrame I} {R S : I → Arith}
variable (j : ∀ i, AddMap (R i) (S i)) (k : ℝ)
variable (hk : ∀ i X, (S i).rank ((j i).g X) = k * (R i).rank X)
include hk
variable {A B : ∀ i, (R i).Bundle} {r s : RelSeq A B}

theorem dist_rel (i) :
    dist (rel j r i).sb (rel j s i).sb = k * dist (r i).sb (s i).sb :=
  (j i).dist_relMap k (hk i) (r i) (s i)

theorem near_rel (h : r.Near U s) : RelSeq.Near U (rel j r) (rel j s) := by
  simp only [RelSeq.Near, dist_rel j k hk]
  unfold RelSeq.Near at h
  simpa only [mul_zero] using h.const_mul k

theorem near_rel_iff (hk0 : k ≠ 0) : RelSeq.Near U (rel j r) (rel j s) ↔ r.Near U s := by
  refine ⟨fun h => ?_, near_rel _ k hk⟩
  simp only [RelSeq.Near, dist_rel j k hk] at h
  unfold RelSeq.Near
  simpa only [mul_zero, inv_mul_cancel_left₀ hk0] using h.const_mul k⁻¹

end

variable {I : Type} {U : UFrame I} {R S : Arith} {W : Ac} [Tensor W]
variable {F : TFun W R.B} {G : TFun W S.B}
variable {j : I → AddMap R S} {M : ∀ i, (j i).Mover F G}
variable (hm : ∀ i, (M i).Valid)
include hm
variable {X Y : I → R.Bundle} {P Q : I → W}

theorem near_rotate_iff_rel {r s : WithRel F X Y P Q} :
    RelSeq.Near U (rotate M r) (rotate M s) ↔ RelSeq.Near U (rel j r) (rel j s) := by
  have e (i) : dist (rotate M r i).sb (rotate M s i).sb =
      dist (rel j r i).sb (rel j s i).sb :=
    RelA.dist_sb_byEnds ((hm i).iso_gen (X i) (P i)) ((hm i).iso_gen (Y i) (Q i))
      (rel j r i) (rel j s i)
  simp only [RelSeq.Near, e]

theorem rotateLiftable_iff {r : WithRel F X Y P Q} :
    RotateLiftable M U r ↔ Liftable j U r :=
  liftable_byEnds_iff
    (bundles j (withWire F X P)) (bundles j (withWire F Y Q))
    (withWire G (bundles j X) P) (withWire G (bundles j Y) Q)
    (rel j r)
    (fun i => (hm i).iso (X i).obj (P i))
    (fun i => (hm i).iso (Y i).obj (Q i))

end Post
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
