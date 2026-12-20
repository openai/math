module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Slots
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Root

/-!
# Evaluating root templates on slots

Initial template realizations respect external coefficients and slot
embedding cylinders, in addition to the lattice and rank laws supplied by
the associated Run.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

structure SlotEval {s : Kit} {G : Sheet} (r : Root s) (Φ : s.N.Map G) where
  eval (C : Type) [Fintype C] (y : Φ.Link) : r.Tpl C y.src → G.Cut

namespace SlotEval
variable {s : Kit} {G : Sheet} {r : Root s} {Φ : s.N.Map G} (E : SlotEval r Φ)
variable {C : Type} [Fintype C]

theorem eval_cast {y z : Φ.Link} (h : y = z) (T : r.Tpl C y.src) :
    E.eval C z (T.cast (congrArg _ (congrArg Map.Link.src h))) = E.eval C y T := by
  subst h; rfl

variable [G.Tensor] [G.Rectangle] [Φ.Sym] [Φ.PP]

structure Natural (S : Slots Φ) : Prop where
  eval_ext (C : Type) [Fintype C] [Nonempty C] (y : Φ.Link)
      {U : s.N.Cut} (h : U ≤ y.src.full) :
    E.eval C y (r.ext C y.src U) = (Finset.univ.ten fun _ : C => S.M).full * y.cut U
  eval_cyl {C J : Type} [Fintype C] [Fintype J] [Nonempty C] [Nonempty J]
      (i : C ↪ J) (y : Φ.Link) (T : r.Tpl C y.src) :
    E.eval J y (r.cyl i T) =
      (S.M.extract i y.tgt).comap (E.eval C y T * (S.M.letter (Rest i) 1).full)
  eval_image {C : Type} [Fintype C] [Nonempty C] (y z : Φ.Link) {f : s.N.Arr}
      (hf : f :ₒ y.src ⟶ z.src) (T : r.Tpl C y.src) :
    E.eval C z (r.image z.src f T) =
      (S.M.withCoeff C (y.arr z f)).map (E.eval C y T)
  eval_amp {C : Type} [Fintype C] [Nonempty C] (y z : Φ.Link) (T : r.Tpl C y.src) :
    E.eval C (y * z) (r.amp z.src T) = E.eval C y T * z.tgt.full

variable [Nonempty C] {E} {S : Slots Φ}

theorem Natural.eval_coeff (h : E.Natural S) (z : Φ.Link) (T : r.Tpl C 1) :
    E.eval C z (r.coeff z.src T) = E.eval C 1 T * z.tgt.full :=
  (E.eval_cast (one_mul z) (r.amp z.src T)).trans (h.eval_amp 1 z T)

end SlotEval
end OAI.NumberTheory.BSD.RADCOM.C10
