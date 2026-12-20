module

public import OAI.NumberTheory.BSD.C13.Change.Rel
public import OAI.NumberTheory.BSD.C07.Pair.Base

@[expose] public section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

open C07

variable {L : Type*} {L' : Type*} [RankLat L] [RankLat L'] (R : RankRel L L')
variable {ι : Type*} [Fintype ι] {G : Type*}
variable {B : Box} {s : Box → L} {s' : Box → L'} {l e : ℝ}

theorem RankRel.triCut {r : G → ℝ → ℝ → L} {r' : G → ℝ → ℝ → L'}
    (hs : ∀ b ≤ B, R (s b) (s' b)) {g : G}
    (hr : ∀ d k, R (r g d k) (r' g d k)) :
    R (triCut B s r l e g) (triCut B s' r' l e g) :=
  R.iSup fun j => R.inf (hs _ j.sub) (hr ..)

theorem RankRel.diagCut {r : G → ℝ → ℝ → L} {r' : G → ℝ → ℝ → L'}
    (hs : ∀ b ≤ B, R (s b) (s' b))
    (hr : ∀ g d k, R (r g d k) (r' g d k)) :
    R (diagCut B s r l e) (diagCut B s' r' l e) :=
  R.iSup fun g => R.triCut hs (hr g)

theorem RankRel.coneCut {r : ι → G → ℝ → ℝ → L} {r' : ι → G → ℝ → ℝ → L'}
    (hs : ∀ b ≤ B, R (s b) (s' b))
    (hr : ∀ i g d k, R (r i g d k) (r' i g d k)) :
    R (coneCut B s r l e) (coneCut B s' r' l e) :=
  R.iSup fun j => R.inf (hs _ j.sub) (R.iInf fun i => hr i ..)

theorem RankRel.coneRules {v h : ι → G → ℝ → L} {v' h' : ι → G → ℝ → L'}
    {a c : ι → ℝ} {X : L} {X' : L'}
    (hs : ∀ b ≤ B, R (s b) (s' b))
    (hv : ∀ i g d, R (v i g d) (v' i g d))
    (hh : ∀ i g d, R (h i g d) (h' i g d))
    (hX : R X X') (rules : ConeRules B s v h a c l e X) :
    ConeRules B s' v' h' a c l e X' where
  grid B' S d hb p f n := by
    refine R.le ?_ ?_ (rules.grid B' S d hb p f n)
    · exact R.inf hX (hs _ hb)
    · exact R.iSup fun j => R.inf (hs _ (j.sub.trans hb)) (R.iInf fun i => R.inf (hv i ..) (hh i ..))
  drop b g d k D hb hd hk hs' hp bd := by
    refine R.le ?_ ?_ (rules.drop b g d k D hb hd hk hs' hp bd)
    · exact R.inf (hs b hb) (R.iInf fun i => R.inf (hv i ..) (hh i ..))
    · exact R.sup hX (R.iSup fun _ => R.inf (hs b hb) (R.iInf fun i => hv i ..))

theorem RankRel.diagRules {v h : G → ℝ → L} {v' h' : G → ℝ → L'}
    {a c : ℝ} {X : L} {X' : L'}
    (hs : ∀ b ≤ B, R (s b) (s' b))
    (hv : ∀ g d, R (v g d) (v' g d))
    (hh : ∀ g d, R (h g d) (h' g d))
    (hX : R X X') (rules : DiagRules B s v h a c l e X) :
    DiagRules B s' v' h' a c l e X' where
  grid B' S d hb p f n := by
    refine R.le ?_ ?_ (rules.grid B' S d hb p f n)
    · exact R.inf hX (hs _ hb)
    · exact R.iSup fun j => R.inf (hs _ (j.sub.trans hb)) (R.inf (hv ..) (hh ..))
  contains := by
    refine R.le ?_ hX rules.contains
    exact R.diagCut hs fun g d k => R.inf (hv g d) (hh g k)
  len_bound := by
    rw [R.len hX, R.total, mul_assoc]
    exact mul_le_mul_of_nonneg_left rules.len_bound R.scale_nonneg
  gate g k p hk := R.le (R.inf hX (hh g k)) (hv ..) (rules.gate g k p hk)
  touch g r x y z := by
    rw [R.len (R.inf hX (R.inf (hv ..) (hh ..))), R.total, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rules.touch g r x y z) R.scale_nonneg


/-- Transport a panel to a new packet configuration. -/
def RankRel.panel (P : Panel L G) (p : G → ℝ → L')
    (hp : ∀ g d, R (P.pkt g d) (p g d)) : Panel L' G where
  width := P.width
  pos := P.pos
  pkt := p
  mono g _ _ h := R.le (hp g _) (hp g _) (P.mono g h)
  law t d := by
    rw [R.len (R.finsetSup t fun g _ => hp g (d g)), P.law, R.len R.top, mul_assoc]

variable {P : Panel L G} {P' : Panel L' G}

theorem RankRel.stable {x : L} {x' : L'}
    (hw : P.width = P'.width) (hp : ∀ g d, R (P.pkt g d) (P'.pkt g d))
    (hx : R x x') (h : P.Stable x) : P'.Stable x' :=
  fun t d e => R.eq (R.finsetSup t fun g _ => R.inf hx (hp g _)) hx (h t d (e.trans hw.symm))

theorem RankRel.comm {H : Type*} {Q : Panel L H} {Q' : Panel L' H}
    (hw : P.width = P'.width) (hp : ∀ g d, R (P.pkt g d) (P'.pkt g d))
    (hq : ∀ g d, R (Q.pkt g d) (Q'.pkt g d))
    (h : P.Comm Q) : P'.Comm Q' :=
  fun g d => R.stable hw hp (hq g d) (h g d)

end OAI.NumberTheory.BSD
