module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomCocycle
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.Frames

/-! # Class of a line in H¹ -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space QC Function

variable {S T : Site} {X Y U V : Spc}
variable {A B : CommAlgCat.{0} ℤ} {L M : Line X} {P : Family X} {Q : Family Y}

namespace Gm

/-- Condition on the space: lines admit local frames.
Two lines simultaneously, for convenience. -/
def Framed (S : Site) (X : Spc) : Prop :=
  ∀ L M : Line X, ∃ P : Family X, P.Cover S ∧ Nonempty (Frames L P) ∧ Nonempty (Frames M P)

namespace Framed

structure Index (S : Site) (L : Line X) where
  dom : Spc
  f : dom ⟶ X
  chart : S.Chart f
  win : Window L f

def family (S : Site) (L : Line X) : Family X :=
  ⟨Index S L, Index.dom, Index.f⟩

def frames (S : Site) (L : Line X) : Frames L (family S L) := ⟨Index.win⟩

lemma cover (H : Framed S X) (L : Line X) : (family S L).Cover S := by
  obtain ⟨P, h, ⟨E⟩, _⟩ := H L L
  refine ⟨Index.chart, fun p x => ?_⟩
  obtain ⟨i, y, rfl⟩ := h.lift p x
  exact ⟨⟨_, _, h.chart i, E.win i⟩, y, rfl⟩

def line (H : Framed S X) (L : Line X) : (Gm X).H S 1 :=
  (frames S L).cocycle.cls (H.cover L)

lemma calc_line (H : Framed S X) (h : P.Cover S) (E : Frames L P) :
    H.line L = E.cocycle.cls h := by
  let g : P.Hom (family S L) (𝟙 X) :=
    ⟨fun i => ⟨_, _, h.chart i, E.win i⟩, fun _ => 𝟙 _, fun _ => rfl⟩
  exact (frames S L).cocycle.cls_refine (H.cover L) h g

def cls (H : Framed S X) : Pic X → (Gm X).H S 1 :=
  Pic.lift H.line (fun L M f => by
    rw [H.calc_line (H.cover L) ((frames S L).transport f), Frames.transport_cocycle]; rfl)

def hom (H : Framed S X) : Pic X →+ (Gm X).H S 1 :=
  AddMonoidHom.mk' H.cls (by
    intro x y
    induction x with | cls L =>
    induction y with | cls M =>
    obtain ⟨P, h, ⟨E⟩, ⟨D⟩⟩ := H L M
    change H.line (L.mul M) = H.line L + H.line M
    rw [H.calc_line h (E.mul D), H.calc_line h E, H.calc_line h D,
      Frames.mul_cocycle, Psh.Cocycle.cls_add])

lemma resite (H : Framed S X) (i : S.Inclusion T) : Framed T X := by
  intro L M
  obtain ⟨P, h, hx⟩ := H L M
  exact ⟨P, i.cover h, hx⟩

end Framed

/-- Class of a line. Defined as zero if `Framed S X` fails. -/
def c (S : Site) : Pic X →+ (Gm X).H S 1 := by
  classical
  exact if H : Framed S X then H.hom else 0

lemma Framed.calc_c (H : Framed S X) (h : P.Cover S) (E : Frames L P) :
    c S L.cls = E.cocycle.cls h := by
  unfold c
  rw [dite_eq_left H]
  exact H.calc_line h E

lemma Framed.pull_c (H : Framed S X) (H' : Framed S Y) (f : Y ⟶ X) (x : Pic X) :
    (Gm X).pullH S f 1 (c S x) = (c S (Pic.pull f x) : (Gm Y).H S 1) := by
  induction x with | cls L =>
  obtain ⟨P, h, ⟨E⟩, _⟩ := H L L
  rw [H.calc_c h E, Pic.pull_cls, H'.calc_c (h.pull f) (E.along (P.pullHom f))]
  exact E.cocycle.cls_pull h (h.pull f) (P.pullHom f)

lemma Framed.resite_c (H : Framed S X) (i : S.Inclusion T) (x : Pic X) :
    (Gm X).resite i 1 (c S x) = c T x := by
  induction x with | cls L =>
  obtain ⟨P, h, ⟨E⟩, _⟩ := H L L
  rw [H.calc_c h E, (H.resite i).calc_c (i.cover h) E, Psh.Cocycle.cls_resite]

end Gm
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
