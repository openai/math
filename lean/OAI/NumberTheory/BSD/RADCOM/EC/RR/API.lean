module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Complex

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.Curve
open AG Module

/-- Cases of concentration in degree q used here. -/
inductive RRCase {ι : Type} [Finite ι] (W : HMat ι) : ℕ → Prop
  | pos (hp : W.PosDef) : RRCase W 0
  | neg (hn : (-W).PosDef) : RRCase W (Nat.card ι)
  | surface (h2 : Nat.card ι = 2) (hn : W.complexDet < 0) : RRCase W 1

/-- Riemann–Roch for widths. -/
class RR : Prop where
  projective (E : Curve) (A : Type) [CommRing A] [E.Smooth A]
    {ι : Type} [Finite ι] (c : ι → Color) :
    (E.powX A c).Projective

  rings {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
    {ι : Type} [Finite ι] {c : ι → Color} {I : OptI A}
    {L : Line (E.powX A c)} {W : HMat ι} (h : E.HasWidth I c L W)
    {q : ℕ} (hc : RRCase W q) :
    L.Concentrated q ∧ L.GoodBaseChange

  fields {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {ι : Type} [Finite ι] {c : ι → Color} {I : OptI F}
    {L : Line (E.powX F c)} {W : HMat ι} (h : E.HasWidth I c L W)
    {q : ℕ} (hc : RRCase W q) :
    (finrank F (L.H q) : ℝ) = W.det ∧ finrank F L.sects = finrank F (L.H 0)

namespace HasWidth

variable [RR] {E : Curve} {ι : Type} [Finite ι] {c : ι → Color} {W : HMat ι}

section

variable {A : Type} [CommRing A] [E.Smooth A] {I : OptI A} {L : Line (E.powX A c)}
variable (h : E.HasWidth I c L W)
include h

lemma concentrated_case {q} (hc : RRCase W q) : L.Concentrated q := (RR.rings h hc).1

lemma good_case {q} (hc : RRCase W q) : L.GoodBaseChange := (RR.rings h hc).2

lemma acyclic (hp : W.PosDef) : L.Acyclic := h.concentrated_case (.pos hp)

lemma goodBaseChange (hp : W.PosDef) : L.GoodBaseChange := h.good_case (.pos hp)

end

variable {F : Type} [Field F] [E.Smooth F] {I : OptI F} {L : Line (E.powX F c)}
variable (h : E.HasWidth I c L W)
include h

lemma finrank_case {q} (hc : RRCase W q) :
    (finrank F (L.H q) : ℝ) = W.det := (RR.fields h hc).1

lemma finrank_sects (hp : W.PosDef) :
    (finrank F L.sects : ℝ) = W.det := by
  obtain ⟨a,b⟩ := RR.fields h (.pos hp)
  rwa [b]

lemma finite_sects_field (hp : W.PosDef) : Module.Finite F L.sects := by
  have hp' : 0 < (finrank F L.sects : ℝ) :=
    (h.finrank_sects hp).symm ▸ hp.det_pos
  exact Module.finite_of_finrank_pos (Nat.cast_pos.mp hp')

end HasWidth
end OAI.NumberTheory.BSD.RADCOM.Curve
