module
public import Mathlib.Data.Matrix.Diagonal
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Tuple
import OAI.NumberTheory.BSD.RADCOM.Selector.Finite
import OAI.NumberTheory.BSD.RADCOM.Selector.Sheet
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mtrx

/-!
# Aggregate codes on endomorphism tuples

For each label prescribe a tuple space after projection.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.XY
open Sheet
open scoped Classical

variable {I J Λ : Type} {D : Sheet} {W : D.Ob}


def Agg (sel : Selector W.End Λ) (K : Λ → Finset I → D.Cut) (x : I → W.End) : Prop :=
  ∀ t, OpTuple sel (K t) t (fun i => sel {t} * x i)

namespace Agg
variable {sel : Selector W.End Λ} {K K' : Λ → Finset I → D.Cut}
variable {S : Finset I} {x y : I → W.End}

lemma ext [Finite Λ] (hs : ∀ t, Separates sel (K t) t S)
    (hx : Agg sel K x) (hy : Agg sel K y) (he : ∀ i ∈ S, x i = y i) :
    x = y :=
  funext fun i => sel.eq_of_left fun t =>
    (hs t).op_ext (hx t) (hy t) (fun j hj => by rw [he j hj]) i

lemma fill [Finite Λ] (x : I → W.End)
    (hs : ∀ t (y : I → W.End), (∀ i, sel {t} * y i = y i) →
      ∃ z, OpTuple sel (K t) t z ∧ ∀ i ∈ S, z i = y i) :
    ∃ y, Agg sel K y ∧ ∀ i ∈ S, y i = x i := by
  choose z hz he using fun t => hs t (fun i => sel {t} * x i)
    (fun i => by rw [← mul_assoc, sel.mul_self])
  let y (i) := sel.mix (fun t => z t i)
  have e (t i) : sel {t} * y i = z t i := (sel.left_mix ..).trans ((hz t).fixed i)
  refine ⟨y,fun t => ?_,fun i hi => sel.eq_of_left fun t => (e t i).trans (he t i hi)⟩
  simp only [e]
  exact hz t

lemma right (hx : Agg sel K x) (z : W.End) :
    Agg sel K (fun i => x i * z) := by
  intro t
  simp_rw [← mul_assoc]
  exact fun v => hx t (z.arr v)

lemma zero : Agg sel K 0 := by
  intro t
  simp only [Pi.zero_apply, mul_zero]
  intro v
  exact Tuple.zero

lemma add (hx : Agg sel K x) (hy : Agg sel K y) : Agg sel K (x+y) := by
  intro t v
  have add (p q : W.End) : (p + q).arr v = p.arr v + q.arr v := by
    rw [Ob.Hom.arr_add]
    exact Arr.add_apply (p.on.par q.on) _
  simp only [Pi.add_apply, mul_add, add]
  exact (hx t v).add (hy t v)

lemma left (hx : Agg sel K x) (p : I → W.End)
    (hc : ∀ i, sel.Commutes (p i))
    (hm : ∀ t (S : Finset I),
      ((W.colsStack S).diag (W.colsStack S) (fun i => (p i).arr)).map (K t S) ≤ K' t S) :
    Agg sel K' (fun i => p i * x i) := by
  intro t v S
  constructor
  · intro i
    rw [sel.mem_cut]
    change (sel {t} * (sel {t} * _)).arr v = _
    rw [← mul_assoc, sel.mul_self]
  · refine hm t S (Arr.mem_map.mpr ⟨_,(hx t v S).mem,?_⟩)
    have e (i) : sel {t} * (p i * x i) = p i * (sel {t} * x i) :=
      (hc i {t}).left_comm _
    simp_rw [e]
    exact (W.colsStack S).diag_pack _ (fun i => (p i).on) _

lemma const (hx : Agg sel K x) (p : W.End) (hc : sel.Commutes p)
    (hm : ∀ t (S : Finset I), (p.cols S).arr.map (K t S) ≤ K t S) :
    Agg sel K (fun i => p * x i) :=
  hx.left (fun _ => p) (fun _ => hc) hm

lemma scale {k : Type*} [Field k] [D.Linear k]
    (hx : Agg sel K x) (u : I → k)
    (hm : ∀ t (S : Finset I) [DecidableEq (↥S)],
      (W.mtrx (Matrix.diagonal (fun i : S => u i))).map (K t S) ≤ K' t S) :
    Agg sel K' (fun i => u i • x i) := by
  simp_rw [Algebra.smul_def]
  refine hx.left _ (fun i s => (Algebra.commutes _ _).symm) ?_
  intro t S
  simpa only [Ob.mtrx_diagonal, Ob.Hom.arr_algebraMap] using hm t S

end Agg
end OAI.NumberTheory.BSD.RADCOM.C11.XY
