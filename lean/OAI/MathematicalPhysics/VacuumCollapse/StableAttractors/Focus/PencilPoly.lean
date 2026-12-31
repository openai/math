module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.FocusPencil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw

/-!
# Polynomiality rules for the wave pencil

For `polyrel`. All inputs at weight 0.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open scoped ER.PolyRel.Tactic
open ER

variable {X R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
variable (B : PolyRel X R S)

namespace Pencil

variable (P : X → Pencil R) (Q : Pencil S)
variable (h : ∀ i, B.rel 0 (fun x => P x i) (Q i))
include h

lemma p.polyrel : B.rel 0 (fun x => (P x).p) Q.p := h _

lemma G.polyrel :
    ∀ i, B.rel 0 (fun x => (P x).G i) (Q.G i) :=
  fun _ => h _

lemma G1.polyrel :
    ∀ i j, B.rel 0 (fun x => (P x).G1 i j) (Q.G1 i j) :=
  fun _ _ => h _

lemma G2.polyrel :
    ∀ i j k, B.rel 0 (fun x => (P x).G2 i j k) (Q.G2 i j k) :=
  fun _ _ _ => h _

lemma q.polyrel :
    ∀ i, B.rel 0 (fun x => (P x).q i) (Q.q i) :=
  fun _ => h _

lemma q1.polyrel :
    ∀ i j, B.rel 0 (fun x => (P x).q1 i j) (Q.q1 i j) :=
  fun _ _ => h _

lemma A.polyrel :
    ∀ i, B.rel 0 (fun x => (P x).A i) (Q.A i) :=
  fun _ => h _

lemma A1.polyrel :
    ∀ i j, B.rel 0 (fun x => (P x).A1 i j) (Q.A1 i j) :=
  fun _ _ => h _

lemma A2.polyrel :
    ∀ i j k, B.rel 0 (fun x => (P x).A2 i j k) (Q.A2 i j k) :=
  fun _ _ _ => h _

lemma dot.polyrel :
    ∀ i, B.rel 0 (fun x => (P x).dot i) (Q.dot i) :=
  fun _ => h _

lemma ddot.polyrel :
    ∀ i, B.rel 0 (fun x => (P x).ddot i) (Q.ddot i) :=
  fun _ => h _

lemma dot1.polyrel :
    ∀ i j, B.rel 0 (fun x => (P x).dot1 i j) (Q.dot1 i j) :=
  fun _ _ => h _

lemma settings.polyrel :
    ∀ i, B.rel 0 (fun x => (P x).settings i) (Q.settings i) :=
  fun _ => h _

lemma drive.polyrel :
    ∀ i, B.rel 0 (fun x => (P x).drive i) (Q.drive i) :=
  fun _ => h _

lemma slow.polyrel :
    ∀ i, B.rel 0 (fun x => (P x).slow i) (Q.slow i) := by
  delta Pencil.slow
  polyrel

lemma g.polyrel :
    ∀ i, B.rel 0 (fun x => (P x).g i) (Q.g i) := by
  delta Pencil.g
  polyrel

lemma g1.polyrel :
    ∀ i j, B.rel 0 (fun x => (P x).g1 i j) (Q.g1 i j) := by
  delta Pencil.g1
  polyrel

lemma g2.polyrel :
    ∀ i j k, B.rel 0 (fun x => (P x).g2 i j k) (Q.g2 i j k) := by
  delta Pencil.g2
  polyrel

lemma regular.polyrel :
    ∀ i, B.rel 0 (fun x => (P x).regular i) (Q.regular i) := by
  delta Pencil.regular
  polyrel

lemma wave.polyrel :
    ∀ i, B.rel 0 (fun x => (P x).wave i) (Q.wave i) := by
  delta Pencil.wave
  polyrel

lemma eik.polyrel : B.rel 0 (fun x => (P x).eik) Q.eik := by
  delta Pencil.eik
  polyrel

variable (a : X → R) (b : S) (hab : B.rel 0 a b)
include hab

lemma total.polyrel :
    ∀ i, B.rel 0 (fun x => (P x).total (a x) i) (Q.total b i) := by
  delta Pencil.total
  polyrel

lemma full.polyrel :
    ∀ i, B.rel 0 (fun x => (P x).full (a x) i) (Q.full b i) := by
  delta Pencil.full
  polyrel

lemma scale.polyrel (u : X → R) (v : S) (huv : B.rel 0 u v) :
    ∀ i, B.rel 0 (fun x => (P x).scale (a x) (u x) i) (Q.scale b v i) := by
  delta Pencil.scale
  polyrel

end Pencil

lemma Ports.mk.polyrel
    (d : X → Data R) (e : Data S) (hd : ∀ i, B.rel 0 (fun x => d x i) (e i))
    (a : X → Ten R) (b : Ten S) (ha : ∀ i, B.rel 0 (fun x => a x i) (b i)) :
    ∀ i, B.rel 0 (fun x => Ports.mk (d x) (a x) i) (Ports.mk e b i)
  | .setting _ => hd _
  | .drive _ => ha _

lemma Ports.scale.polyrel
    (a : X → R) (b : S) (hab : B.rel 0 a b)
    (p : X → Ports R) (q : Ports S) (hp : ∀ i, B.rel 0 (fun x => p x i) (q i)) :
    ∀ i, B.rel 0 (fun x => (p x).scale (a x) i) (q.scale b i) := by
  delta Ports.scale
  polyrel

variable (D : X → Four (R → R)) (D' : Four (S → S))
variable (hD : ∀ s {f a}, B.rel 0 f a → B.rel 0 (fun x => D x s (f x)) (D' s a))
variable (ds : X → Four R) (ds' : Four S) (hds : ∀ i, B.rel 0 (fun x => ds x i) (ds' i))
include hD hds

lemma axisQ.polyrel (a : X → R) (b : S) (hab : B.rel 0 a b) :
    ∀ i, B.rel 0 (fun x => axisQ (D x) (ds x) (a x) i) (axisQ D' ds' b i) := by
  delta axisQ
  polyrel

lemma pencil.polyrel (δ : X → R → R) (δ' : S → S)
    (hδ : ∀ {f a}, B.rel 0 f a → B.rel 0 (fun x => δ x (f x)) (δ' a))
    (p : X → R) (p' : S) (hp : B.rel 0 p p')
    (b : X → Ports R) (b' : Ports S) (hb : ∀ i, B.rel 0 (fun x => b x i) (b' i))
    (G : X → Ten R) (G' : Ten S) (hG : ∀ i, B.rel 0 (fun x => G x i) (G' i))
    (q : X → Four R) (q' : Four S) (hq : ∀ i, B.rel 0 (fun x => q x i) (q' i))
    (A : X → Ten R) (A' : Ten S) (hA : ∀ i, B.rel 0 (fun x => A x i) (A' i)) :
    ∀ i, B.rel 0
      (fun x => pencil (D x) (ds x) (δ x) (p x) (b x) (G x) (q x) (A x) i)
      (pencil D' ds' δ' p' b' G' q' A' i) := by
  intro i
  cases i <;> simp only [pencil] <;> polyrel

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
