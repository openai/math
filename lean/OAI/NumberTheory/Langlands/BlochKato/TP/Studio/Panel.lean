module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HBar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Triad
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HEligible

/-!
# Panel: shared frame-use assumptions in TP

A panel fixes a packets system and coordinate baseline widths. A fabric uses
it if it satisfies the hyper loom, boosts and specified guard rules. This is
a consumer interface; construction of fabrics and verification of hypotheses
are separate. In particular, nothing here says such a fabric exists, or
that its interesting cohomology is nonzero.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

/-- Common packets and baseline widths. -/
structure Panel (K : Type) [Group K] [TopologicalSpace K] where
  P : Packets K
  b : ℕ → ℝ

variable {K : Type} [Group K] [TopologicalSpace K] {I : ℕ → Type}

/-- Baseline widths positive. -/
def Panel.OK (p : Panel K) : Prop := ∀ i, 0 < p.b i

/-- Turn two seams around a common endpoint into a guard between the other
endpoints. This is just the geometric coverage condition. -/
def HTriad (E F G : HS I K) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, Triad (reps E n i) (reps F n i) (reps G n i)

namespace Slices

@[scoped ultra_rule] lemma reel_triad {E F G : HS I K} {e f g}
    (he : Draw E e) (hf : Draw F f) (hg : Draw G g) :
    HTriad (reel he) (reel hf) (reel hg) ↔
      ∀ᶠ n in uf.f, ∀ i, Triad (e n i) (f n i) (g n i) := by
  change HTriad E F G ↔ _
  unfold HTriad
  apply eventually_congr
  filter_upwards [he.eventually, hf.eventually, hg.eventually] with _ he hf hg
  exact forall_congr' fun i => by rw [he i, hf i, hg i]

end Slices

lemma HTriad.swap {E F G : HS I K} (h : HTriad E F G) : HTriad F E (turn G) := by
  ultra [h] with n hn i
  exact (hn i).swap

section

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Grip of two unary anchors by a seam. -/
def HGrip (E : HS I K) (a b : HP I K) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, (reps E n i).Grip (reps a n i) (reps b n i)

namespace Slices

@[scoped ultra_rule] lemma reel_grip {E : HS I K} {a b : HP I K} {e x y}
    (he : Draw E e) (ha : Draw a x) (hb : Draw b y) :
    HGrip (reel he) (reel ha) (reel hb) ↔
      ∀ᶠ n in uf.f, ∀ i, (e n i).Grip (x n i) (y n i) := by
  change HGrip E a b ↔ _
  unfold HGrip
  apply eventually_congr
  filter_upwards [he.eventually, ha.eventually, hb.eventually] with _ he ha hb
  exact forall_congr' fun i => by rw [he i, ha i, hb i]

end Slices

/-- Simple sufficient condition on two cuts for panel regularity/guard rules. -/
inductive SafeCuts : HD I K → HD I K → Prop
  | marks {x y} {a b : HP I K} : x ≠ y → 0 ≤ a → 0 ≤ b →
      SafeCuts (mark x a) (mark y b)
  | seam_mark {x y z} {E : HS I K} {a : HP I K} : x ≠ y → 0 ≤ E → 0 ≤ a → E.Short →
      SafeCuts (seam x y E) (mark z a)
  | mark_seam {z x y} {a : HP I K} {E : HS I K} : x ≠ y → 0 ≤ a → 0 ≤ E → E.Short →
      SafeCuts (mark z a) (seam x y E)
  | fork {x y z} {E F : HS I K} : x ≠ y → x ≠ z → y ≠ z →
      0 ≤ E → 0 ≤ F → E.Short → F.Short → SafeCuts (seam x y E) (seam x z F)
  | apart {x y} {E F : HS I K} : x ≠ y → 0 ≤ E → 0 ≤ F → E.Short → F.Short →
      E.Apart F → SafeCuts (seam x y E) (seam x y F)

namespace SafeCuts

variable {a b : HD I K}

lemma symm (h : SafeCuts a b) : SafeCuts b a := by
  cases h with
  | marks h a b => exact .marks h.symm b a
  | seam_mark h he ha hs => exact .mark_seam h ha he hs
  | mark_seam h ha he hs => exact .seam_mark h he ha hs
  | fork h g e a b s t => exact .fork g h e.symm b a t s
  | apart h a b s t g =>
    refine .apart h b a t s ?_
    ultra [g] with n hn i
    intro _ _ ha hb
    rw [abs_sub_comm]
    exact hn i hb ha

lemma left (h : SafeCuts a b) : 0 ≤ a := by
  cases h with
  | marks _ ha _ => simpa using ha
  | mark_seam _ ha _ _ => simpa using ha
  | seam_mark _ ha _ _ => exact seam_nonneg ha
  | fork _ _ _ ha _ _ _ => exact seam_nonneg ha
  | apart _ ha _ _ _ _ => exact seam_nonneg ha

lemma right (h : SafeCuts a b) : 0 ≤ b := h.symm.left

end SafeCuts

namespace Panel

/-- Hyper bed with zero rug. -/
abbrev bed (p : Panel K) (I : ℕ → Type) := p.P.hbed I p.b

end Panel
end

variable [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {R : Type} [Ring R]

/-- Guard and monicity rules used for transport. -/
structure Fabric.HBasicWeft (F : Fabric R (HD I K)) : Prop where
  monic {a b : HD I K} : SafeCuts a b → F.Monic {b} a
  guard {a b c : HD I K} : SafeCuts a b → HEligible a b c → F.Guard {a,b} c

/-- Weft including triangle and grip guards. -/
structure Fabric.HWeft (F : Fabric R (HD I K)) : Prop extends F.HBasicWeft where
  triangle {x y z : ℕ} {E E' G : HS I K} :
    x ≠ y → x ≠ z → y ≠ z →
      0 ≤ E → 0 ≤ E' → 0 ≤ G → E.Short → E'.Short → G.Short →
      HTriad E E' G → F.Guard {seam x y E, seam x z E'} (seam y z G)
  grip {x y : ℕ} {E : HS I K} {a b : HP I K} :
    x ≠ y → 0 ≤ E → E.Short → 0 ≤ a → 0 ≤ b →
      HGrip E a b → F.Guard {mark x a, mark y b} (seam x y E)

namespace Panel

/-- Hypotheses for guarded transport. -/
structure Use (p : Panel K) (F : Fabric R (HD I K)) : Prop extends F.HWeft where
  loom : F.Loom (p.bed I) (hRoad I K)
  boost : F.Boost (p.bed I) (hRoad I K)

variable {p : Panel K} {F : Fabric R (HD I K)}

lemma Use.apart (h : p.Use F) {x y : ℕ} {E E' : HS I K}
    (hxy : x ≠ y) (he : 0 ≤ E) (he' : 0 ≤ E') (hs : E.Short) (hs' : E'.Short)
    (ha : E.Apart E') :
    F.Monic {seam x y E'} (seam x y E) :=
  h.monic (.apart hxy he he' hs hs' ha)

end Panel

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
