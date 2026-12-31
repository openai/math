module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Hue

/-!
# Sliding hue paths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open DG.Brand

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R} {Y : Type}
variable {A C D E : DGCat.{0}} {x : Y → K → A.Obj}
variable {j : Enh A C} {t : Hue V x j} {m : Enh A D} {u : Hue V x m}
  {F : Enh C D} {w : Brand (Enh A D)} {G : Enh D E}

namespace Hue

lemma To.slide (a : t.To u F w) {H z} (b : Fits z H F) :
    t.To u H (pre j z * w) where
  fits := (b.pre j).trans a.fits
  across y _ _ f := by
    rw [map_mul,map_mul,vertex_pre,vertex_pre]
    exact (vertex_natural b (t.act y f)).trans (a.across y f)

/-- Restrict cell set. -/
@[instance_reducible]
def reduce {Z : Type} (t : Hue V x j) (ι : Z → Y) : Hue V (x ∘ ι) j :=
  ⟨fun z => t.act (ι z)⟩

lemma To.reduce (a : t.To u F w) {Z : Type} (ι : Z → Y) :
    (t.reduce ι).To (u.reduce ι) F w :=
  ⟨a.fits,fun z => a.across (ι z)⟩

end Hue

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
