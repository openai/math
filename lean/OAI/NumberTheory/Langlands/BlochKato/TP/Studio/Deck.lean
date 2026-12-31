module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Eligible
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Triad

/-!
# Uniform base requirements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

section
variable {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

inductive Secure : Paint K → Paint K → Prop
| marks {i j} {a b} : i ≠ j → 0 ≤ a → 0 ≤ b →
    Secure (mark i a) (mark j b)
| seam_mark {i j k} {p : Seam K} {a} : i ≠ j → 0 ≤ p → 0 ≤ a → HasCompactSupport p →
    Secure (seam i j p) (mark k a)
| mark_seam {i j k} {p : Seam K} {a} : i ≠ j → 0 ≤ a → 0 ≤ p → HasCompactSupport p →
    Secure (mark k a) (seam i j p)
| apart {i j} {p q : Seam K} :
    i ≠ j → 0 ≤ p → 0 ≤ q → HasCompactSupport p → HasCompactSupport q → p.Apart 1 q →
    Secure (seam i j p) (seam i j q)
| fork {x y z} {p q : Seam K} :
    x ≠ y → x ≠ z → y ≠ z → 0 ≤ p → 0 ≤ q → HasCompactSupport p → HasCompactSupport q →
    Secure (seam x y p) (seam x z q)

namespace Secure

variable {a b : Paint K}

lemma left (h : Secure a b) : 0 ≤ a := by
  cases h
  · exact mark_nonneg.mpr ‹_›
  · exact seam_nonneg ‹_›
  · exact mark_nonneg.mpr ‹_›
  · exact seam_nonneg ‹_›
  · exact seam_nonneg ‹_›

lemma symm (h : Secure a b) : Secure b a := by
  cases h with
  | marks ne ha hb => exact .marks (Ne.symm ne) hb ha
  | mark_seam ne ha hb k => exact .seam_mark ne hb ha k
  | seam_mark ne ha hb k => exact .mark_seam ne hb ha k
  | apart ne hp hq kp kq d =>
      exact .apart ne hq hp kq kp (fun _ _ h k => (d k h).trans_eq (abs_sub_comm ..))
  | fork m n e hp hq kp kq => exact .fork n m (Ne.symm e) hq hp kq kp

lemma right (h : Secure a b) : 0 ≤ b := h.symm.left

end Secure
end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Type} [Ring R]

structure Fabric.BasicWeft (F : Fabric R (Paint K)) : Prop where
  monic {a b} : Secure a b → F.Monic {b} a
  guard {a b c} : Secure a b → Eligible a b c → F.Guard {a, b} c

structure Fabric.Weft (F : Fabric R (Paint K)) : Prop extends F.BasicWeft where
  triangle {x y z} {E E' G : Seam K} : x ≠ y → x ≠ z → y ≠ z →
    0 ≤ E → 0 ≤ E' → 0 ≤ G →
    HasCompactSupport E → HasCompactSupport E' → HasCompactSupport G →
    Triad E E' G → F.Guard {seam x y E, seam x z E'} (seam y z G)
  grip {x y} {E : Seam K} {a b : Pole K} : x ≠ y →
    0 ≤ E → HasCompactSupport E → 0 ≤ a → 0 ≤ b →
    E.Grip a b → F.Guard {mark x a, mark y b} (seam x y E)

structure Packets.Deck (P : Packets K) (b : ℕ → ℝ) (F : Fabric R (Paint K)) : Prop
    extends F.Weft where
  loom : F.Loom (P.bed b) (shortRoad K)
  boost : F.Boost (P.bed b) (shortRoad K)


structure Fabric.Elite (F : Fabric R (Paint K)) : Prop where
  guard {a b c} : 0 ≤ a → 0 ≤ b → F.Monic {b} a →
    Eligible a b c → F.Guard {a,b} c
  disjoint {x y} {p q : Seam K} : x ≠ y → 0 ≤ p → 0 ≤ q →
    HasCompactSupport p → HasCompactSupport q → (∀ z, p z = 0 ∨ q z = 0) →
    F.Monic {seam x y q} (seam x y p)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
