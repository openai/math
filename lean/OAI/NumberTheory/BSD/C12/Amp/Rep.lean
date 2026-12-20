module
public import OAI.NumberTheory.BSD.C12.Amp.Chart
public import OAI.NumberTheory.BSD.C11.C.Lift.Rep

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod.Rep

open ShaFiniteness Stage AG

variable {S : LexChart} {G : Stage} [G.Full] {P : Palette G}
  {R : P.Domain} {F : LexMod S G}

def delta (A : F.Rep R) (D : Chart R.palette) (L : Line S.X) : ℝ :=
  (D.d (A.sec L).expr).d ⊤ - (D.d A.base.expr).d ⊤

namespace Valid

variable {A : F.Rep R} {D : Chart R.palette} (h : A.Valid D)
include h

lemma family : D.Family (fun V => (A.on V).expr) (fun f => F.hom f) where
  satMono := h.satMono_hom
  strictEpi := h.strictEpi_hom
  ses he := (F.hom_ses he).2
  section_comp he := by rw [← F.hom_comp, he, F.hom_id]

lemma isDegree (hX : S.X.HasLines) : Line.IsDegree (A.delta D) :=
  h.family.isDegree.line hX

lemma d_twist (hX : S.X.HasLines) (V : VB S.X) (L : Line S.X) :
    (D.d (A.on (V.twist L)).expr).d ⊤ =
      (D.d (A.on V).expr).d ⊤ + V.rank * A.delta D L :=
  h.family.isDegree.twist hX V L

end BSD.LexMod.Rep.Valid
