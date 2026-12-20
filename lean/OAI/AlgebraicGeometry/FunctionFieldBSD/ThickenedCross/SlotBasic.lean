module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SlotDefs
import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Frame

/-! Exactness of cornerization wrt section and obstruction relations. -/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open OAI.AlgebraicGeometry.FunctionFieldBSD.Corner _root_.AlgebraicGeometry BFlag Surf

variable {k : Type} [Field k] [IsAlgClosed k] {d n : ℕ} (P : Panel k d)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {m : ι → ℤ} {w : ℕ}

omit [IsAlgClosed k] [Fintype ι] [DecidableEq ι] in
private lemma frame {S : Type} (h : Fits m n w) :
    Corner.Frame (inside m : Submodule k (ι → Jet k S n)) vertical (tip m w) where
  sub := vertical_le_inside h.lo
  ker _ hx hp := vertical_of_tip_eq_zero h.hi hx hp
  surj := exists_tip m

variable (E : (P.D n).TB ι)

lemma inf_vertSide (h : Fits m n w) :
    P.horSide m w E ⊓ vertSide m w = (P.mer E ⊓ vertical).map (tip m w) :=
  (frame h).intersection _

lemma tip_mem_sup (h : Fits m n w) {z} (hz : z ∈ inside m) :
    tip m w z ∈ P.horSide m w E ⊔ vertSide m w ↔ z ∈ P.mer E ⊔ vertical :=
  (frame h).obstruction_zero _ hz

variable {M : Type*} [AddCommGroup M] [Module k M]

lemma range_tip_comp (h : Fits m n w)
    {s : M →ₗ[k] (ι → Jet k (Mark d) n)}
    (hs : s.range = P.mer E ⊓ vertical) :
    (tip m w ∘ₗ s).range = P.horSide m w E ⊓ vertSide m w :=
  (frame h).range_both _ hs

lemma finrank_defect (h : Fits m n w)
    (interp : ∀ z, ∃ y ∈ P.mer E, z - y ∈ inside m)
    (B : (ι → Jet k (Mark d) n) →ₗ[k] M)
    (surj : Function.Surjective B)
    (ker : ∀ z, B z = 0 ↔ z ∈ P.mer E ⊔ vertical) :
    Module.finrank k ((ι → Band k (Mark d) n w) ⧸ (P.horSide m w E ⊔ vertSide m w)) =
      Module.finrank k M :=
  (frame h).finrank_coker _ interp B surj ker

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
