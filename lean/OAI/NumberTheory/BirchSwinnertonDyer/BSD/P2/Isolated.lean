module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sliced
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CutCalc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardSelf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
# Changing a seam between isolated pins
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped List

variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {C : Type*} [Category* C] [Abelian C]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

/-- Majorize two pins such that every seam splits into a piece sending
one majorant apart from the other, and vice versa. -/
@[expose]
def Isolated (G : Rules (Twist I P S)) (i j : I) (p q : Cut P) : Prop :=
  ∃ a b : Cut P, p ≤ a ∧ q ≤ b ∧ ∀ s : Cut S,
    ∃ (l r : Cut S) (g h : Cut P), s.val = l.val + rev r.val ∧
      G (seamCut i j l) (unaryCut i a) (unaryCut j g) ∧ apart g.val b.val ∧
      G (seamCut j i r) (unaryCut j b) (unaryCut i h) ∧ apart h.val a.val

variable {G : Rules (Twist I P S)} {i j : I} {p q : Cut P}

namespace Isolated
omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [Apart S] [Nulls S]

lemma of_le {p' q' : Cut P} (h : Isolated G i j p q) (hp : p' ≤ p) (hq : q' ≤ q) :
    Isolated G i j p' q' :=
  let ⟨_,_,l,r,t⟩ := h
  ⟨_,_,hp.trans l,hq.trans r,t⟩

lemma symm (h : Isolated G i j p q) : Isolated G j i q p := by
  obtain ⟨a,b,ha,hb,H⟩ := h
  refine ⟨_,_,hb,ha,fun s => ?_⟩
  obtain ⟨l,r,g,h,e,t,x,t',x'⟩ := H (revCut s)
  refine ⟨_,_,_,_,?_,t',x',t,x⟩
  simpa [add_comm] using congrArg rev e

lemma mono {G' : Rules (Twist I P S)} (h : Isolated G i j p q)
    (hg : ∀ ⦃a b g⦄, G a b g → G' a b g) : Isolated G' i j p q := by
  obtain ⟨a,b,ha,hb,H⟩ := h
  refine ⟨_,_,ha,hb,fun s => ?_⟩
  obtain ⟨l,r,g,h,e,t,x,t',x'⟩ := H s
  exact ⟨_,_,_,_,e,hg t,x,hg t',x'⟩

end Isolated

variable [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W] [SeamSite S] [PoleSite P]

namespace Sliced

variable {k : Twist I P S →+o T} {R : ChDiagram T C} {ps : List (Cut T)}
variable (h : Sliced k G R)
include h

lemma paid {a b : Cut (Twist I P S)} {g : Cut P}
    (t : G a b (unaryCut i g)) (ha : apart g.val p.val) :
    SlotAcyclic R [cutMap k a,cutMap k b,cutMap k (unaryCut i p)] :=
  ((h.sound (Classical.choice PoleSite.atlas_exists)).acyclic_of_guard
    (h.clean_guard t) (h.guarded t).guard (h.cr i ha)).subset (by simp)

lemma isolated_le (x : Isolated G i j p q)
    (hp : ∃ a ∈ ps, a ≤ cutMap k (unaryCut i p))
    (hq : ∃ a ∈ ps, a ≤ cutMap k (unaryCut j q)) (s : Cut S) :
    SlotAcyclic R (cutMap k (seamCut i j s) :: ps) := by
  obtain ⟨a,b,ha,hb,H⟩ := x
  obtain ⟨l,r,_,_,e,t,x,t',x'⟩ := H s
  obtain ⟨a',ma,la⟩ := hp
  obtain ⟨b',mb,lb⟩ := hq
  have ea : a' ≤ cutMap k (unaryCut i a) :=
    la.trans ((cutMap k).monotone' ((Twist.unaryHom i).monotone' ha))
  have eb : b' ≤ cutMap k (unaryCut j b) :=
    lb.trans ((cutMap k).monotone' ((Twist.unaryHom j).monotone' hb))
  have e' : seamCut (P := P) i j s = seamCut i j l + seamCut j i r := by
    rw [← seamCut_rev i j r]
    exact Subtype.ext (by simp [e])
  rw [e',map_add]
  apply SlotAcyclic.add
  · apply (h.paid t x).of_refine
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl)
    · exact ⟨_,.inl rfl,le_rfl⟩
    · exact ⟨_,.inr ma,ea⟩
    · exact ⟨_,.inr mb,eb⟩
  · apply (h.paid t' x').of_refine
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl)
    · exact ⟨_,.inl rfl,le_rfl⟩
    · exact ⟨_,.inr mb,eb⟩
    · exact ⟨_,.inr ma,ea⟩

lemma isolated (x : Isolated G i j p q)
    (hp : cutMap k (unaryCut i p) ∈ ps) (hq : cutMap k (unaryCut j q) ∈ ps)
    (s : Cut S) :
    SlotAcyclic R (cutMap k (seamCut i j s) :: ps) :=
  h.isolated_le x ⟨_,hp,le_rfl⟩ ⟨_,hq,le_rfl⟩ s

lemma invariant (d : Cut (Twist I P S))
    (hp : ∀ i, d.val.pole i ≠ 0 →
      ∃ p : Cut P, cutMap k (unaryCut i p) ∈ ps ∧ apart (d.val.pole i) p.val)
    (hs : ∀ i j, i ≠ j → d.val.seam i j ≠ 0 →
      ∃ p q : Cut P, cutMap k (unaryCut i p) ∈ ps ∧
        cutMap k (unaryCut j q) ∈ ps ∧ Isolated G i j p q) :
    SlotAcyclic R (cutMap k d :: ps) := by
  refine Twist.cut_of_components (fun d => SlotAcyclic R (cutMap k d :: ps))
    (by rw [map_zero]; exact .zero)
    (fun _ _ h k => by rw [map_add]; exact h.add k)
    d (fun i => ?_) (fun i j n => ?_)
  · by_cases hi : d.val.pole i = 0
    · have e : unaryCut (S := S) i ⟨d.val.pole i,d.2.1 i⟩ = 0 := Subtype.ext (by simp [hi])
      rw [e,map_zero]
      exact .zero
    obtain ⟨_,m,x⟩ := hp i hi
    exact (h.cr i x).of_mem m
  · by_cases hij : d.val.seam i j = 0
    · have e : seamCut (P := P) i j ⟨d.val.seam i j,d.2.2 i j⟩ = 0 :=
        Subtype.ext (by simp [hij])
      rw [e,map_zero]
      exact .zero
    obtain ⟨_,_,m,m',x⟩ := hs i j n hij
    exact h.isolated x m m' _

end Sliced

namespace IsFrame

variable {lo hi : I → W} {R : ChDiagram (Twist I P S) C} {ps : List (Cut (Twist I P S))}
variable (h : IsFrame lo hi G R)
include h

lemma paid {a b : Cut (Twist I P S)} {g : Cut P}
    (t : G a b (unaryCut i g)) (ha : apart g.val p.val) :
    SlotAcyclic R [a,b,unaryCut i p] := h.sliced.paid t ha

lemma isolated (x : Isolated G i j p q)
    (hp : unaryCut i p ∈ ps) (hq : unaryCut j q ∈ ps) (s : Cut S) :
    SlotAcyclic R (seamCut i j s :: ps) :=
  h.sliced.isolated x hp hq s

lemma invariant (d : Cut (Twist I P S))
    (hp : ∀ i, d.val.pole i ≠ 0 →
      ∃ p : Cut P, unaryCut i p ∈ ps ∧ apart (d.val.pole i) p.val)
    (hs : ∀ i j, i ≠ j → d.val.seam i j ≠ 0 →
      ∃ p q : Cut P, unaryCut i p ∈ ps ∧
        unaryCut j q ∈ ps ∧ Isolated G i j p q) :
    SlotAcyclic R (d :: ps) :=
  h.sliced.invariant d hp hs

lemma invariant_grid (d : Cut (Twist I P S)) (p : I → Cut P)
    (hm : ∀ i, unaryCut i (p i) ∈ ps)
    (hx : ∀ i j, i ≠ j → Isolated G i j (p i) (p j))
    (hp : ∀ i, apart (d.val.pole i) (p i).val) :
    SlotAcyclic R (d :: ps) :=
  h.invariant d (fun i _ => ⟨_,hm i,hp i⟩)
    (fun i j n _ => ⟨_,_,hm i,hm j,hx i j n⟩)

end IsFrame
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
