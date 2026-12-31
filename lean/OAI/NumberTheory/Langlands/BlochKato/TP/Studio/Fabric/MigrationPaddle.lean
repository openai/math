module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Paddle.Paddle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Voyage

/-!
# Weft gives paddles
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Type} [Ring R]
variable {I : ℕ → Type}

namespace Studio.Fabric

section
variable {F : Fabric R (Paint K)}

lemma BasicWeft.paddle (h : F.BasicWeft) (v : Pixel.EraAPI K)
    (P : Packets K) (b) : F.Paddle (P.bed b) (shortRoad K) := by
  intro i j x ne hx sx a _
  obtain ⟨p,q,g,l,r,s,u,w,m,t⟩ := v.pass ne hx (Seam.exists_box sx) a
  have hp : 0 ≤ p := r.ge.trans inf_le_left
  have hq : 0 ≤ q := r.ge.trans inf_le_right
  refine ⟨p,q,g,l,hp,hq,u,w,s,?_,?_⟩
  · rw [Set.pair_comm]
    exact h.guard (.seam_mark ne hx hp sx) m
  · rw [Set.pair_comm]
    exact h.guard (.seam_mark ne hx hq sx) t

lemma BasicWeft.passes (h : F.BasicWeft) (v : Pixel.EraAPI K)
    {P : Packets K} {b} (ok : (P.bed b).OK) (cov : F.Covered) :
    F.Passes (P.bed b) (shortRoad K) :=
  (h.paddle v P b).passes ok cov fun _ _ _ ne hx sx _ hp =>
    h.monic (.mark_seam ne hp hx sx)

end

variable {F : Fabric R (HD I K)}

lemma HBasicWeft.paddle (h : F.HBasicWeft) (v : Pixel.VoyageAPI K)
    (P : Packets K) (b) : F.Paddle (P.hbed I b) (hRoad I K) := by
  intro i j x ne hx sx a _
  obtain ⟨p,q,g,l,r,s,u,w,m,t⟩ := v.pass ne hx sx a
  have hp : 0 ≤ p := r.ge.trans inf_le_left
  have hq : 0 ≤ q := r.ge.trans inf_le_right
  refine ⟨p,q,g,l,hp,hq,u,w,s,?_,?_⟩
  · rw [Set.pair_comm]
    exact h.guard (.seam_mark ne hx hp sx) m
  · rw [Set.pair_comm]
    exact h.guard (.seam_mark ne hx hq sx) t

lemma HBasicWeft.passes (h : F.HBasicWeft) (v : Pixel.VoyageAPI K)
    {P : Packets K} {b} (ok : (P.hbed I b).OK) (cov : F.Covered) :
    F.Passes (P.hbed I b) (hRoad I K) :=
  (h.paddle v P b).passes ok cov fun _ _ _ ne hx sx _ hp =>
    h.monic (.mark_seam ne hp hx sx)

end Studio.Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP
