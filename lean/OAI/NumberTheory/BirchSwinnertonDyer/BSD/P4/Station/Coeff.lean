module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Bundle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Collapse

/-!
# Global coefficient operations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}


namespace Station

variable {S : Station R B D} {k : Gate b I} {ps qs : List (Cut T)} {d d' e : T}
variable {x y z u v : α → Wrd I}
variable {f f' : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (y i) (z i)} {j : ∀ i, WOp (u i) (v i)}


variable {F F' : ∀ i, Matrix (y i).ι (x i).ι ℤ}
variable {G : ∀ i, Matrix (z i).ι (y i).ι ℤ}
variable {J : ∀ i, Matrix (v i).ι (u i).ι ℤ}

lemma Works.coeff (hf : S.Works .glob 0 f)
    (he : ∀ i p, (f i).mat p 1 = (F i).castInt _) :
    S.WorksCoeff x y F :=
  hf.replace (by simp)
    (fun i => (hf.avail i).coeff (hf.single i) (by simpa using hf.cost i) (he i))
    (by simp) (fun i p l _ => ((hf.single i).mat_eq p (g := l) (h := 1) rfl).trans (he i p))

variable (S)

/-- Evaluation of a global coefficient operation. -/
abbrev ofMatrix (x y : α → Wrd I) (F : ∀ i, Matrix (y i).ι (x i).ι ℤ) :
    S.X x ⟶ S.X y :=
  S.evalX0 (fun i => (WAtom.coeff _ _ (F i)).op)

variable {S}

lemma Works.ofMatrix (hf : S.Works .glob 0 f)
    (he : ∀ i p, (f i).mat p 1 = (F i).castInt _) :
    S.evalX0 f = S.ofMatrix x y F :=
  hf.eval0_eq (hf.coeff he) (fun i p l _ => ((hf.single i).mat_eq p (g := l) (h := 1) rfl).trans (he i p))


namespace WorksCoeff

lemma mul (hh : S.WorksCoeff y z G) (hf : S.WorksCoeff x y F) :
    S.WorksCoeff x z (fun i => G i * F i) :=
  (hf.comp0 hh).coeff (by simp)

lemma ofMatrix_mul (hh : S.WorksCoeff y z G) (hf : S.WorksCoeff x y F) :
    S.ofMatrix x z (fun i => G i * F i) = S.ofMatrix x y F ≫ S.ofMatrix y z G :=
  ((hf.comp0 hh).ofMatrix (by simp)).symm.trans (hf.has.eval0_comp hh.has)

variable [S.Standard]

open scoped Kronecker in
lemma kron (hf : S.WorksCoeff x y F) (hj : S.WorksCoeff u v J) :
    S.WorksCoeff (fun i => x i * u i) (fun i => y i * v i) (fun i => F i ⊗ₖ J i) :=
  ((hf.tensor hj).relax (by simp)).coeff (by simp -index [Matrix.castInt_kronecker])

lemma one (hx : S.Valid x) : S.WorksCoeff x x 1 :=
  (S.id Gate.wf_glob hx).coeff (by simp)

lemma ofMatrix_one (hx : S.Valid x) : S.ofMatrix x x 1 = 𝟙 _ :=
  ((S.id Gate.wf_glob hx).ofMatrix (by simp)).symm.trans (S.slotNil hx).eval0_id


variable (hx : S.Valid x) (hy : S.Valid y)
    {ι : Type*} (t : Finset ι) (n : ι → ℤ) (m : ι → ∀ i, Matrix (y i).ι (x i).ι ℤ)
    (h : ∀ j ∈ t, S.WorksCoeff x y (m j))

omit [Finite I] [LinearOrder I] in
private lemma mat_linear (i : α) (p : Nat.Primes) (l : I → GQ) :
    ∑ j ∈ t, n j • (WAtom.coeff (x i) (y i) (m j i)).op.mat p l =
      (WAtom.coeff _ _ ((∑ j ∈ t, n j • m j) i)).op.mat p l := by
  ext
  simp [Matrix.castInt, Finset.sum_apply, Matrix.sum_apply]

include hx hy h

lemma linear : S.WorksCoeff x y (∑ j ∈ t, n j • m j) := by
  refine works_linear Gate.wf_glob hx hy t n _ h (by simp) ?_ (by simp)
    fun i p l _ => mat_linear t n m i p l
  intro i p
  exact WAtom.availAt_glob_sum n (WAtom.wf_coeff ..) rfl
    (fun j => (WAtom.coeff _ _ (m j i)).op) (fun _ => le_rfl)
    (fun j hj => ⟨(h j hj).single i, (h j hj).avail i p⟩)
    (mat_linear t n m i p 1).symm


lemma ofMatrix_linear :
    S.ofMatrix x y (∑ j ∈ t, n j • m j) = ∑ j ∈ t, n j • S.ofMatrix x y (m j) := by
  have g := linear hx hy t n m h
  have eq := eval_linear g.wf g.has.src g.has.tgt t n _
    (fun j hj => (h j hj).single) (fun j hj => (h j hj).has)
    g.single g.avail g.cost (fun i p l _ => mat_linear t n m i p l)
  let k := Gate.glob.cuts D
  let nat : Sat (S.slot x k) (S.slot y k) 0 →+ (S.slot x k ⟶ S.slot y k) :=
    ⟨⟨Sat.nat,rfl⟩,fun _ _ => rfl⟩
  have eq' := congrArg nat eq
  simp only [map_sum, map_zsmul] at eq'
  exact eq'

omit h

lemma zero : S.WorksCoeff x y 0 := by
  simpa using linear hx hy (∅ : Finset Unit) 0 0 (by simp)

lemma ofMatrix_zero : S.ofMatrix x y 0 = 0 := by
  simpa using ofMatrix_linear hx hy (∅ : Finset Unit) 0 0 (by simp)

omit hx hy
variable (hf : S.WorksCoeff x y F) (hf' : S.WorksCoeff x y F')
include hf

lemma neg : S.WorksCoeff x y (-F) := by
  simpa using linear hf.src hf.tgt {()} (fun _ => -1) (fun _ => F) (fun _ _ => hf)

lemma ofMatrix_neg : S.ofMatrix x y (-F) = -S.ofMatrix x y F := by
  simpa using ofMatrix_linear hf.src hf.tgt {()} (fun _ => -1) (fun _ => F) (fun _ _ => hf)


include hf'

lemma add : S.WorksCoeff x y (F + F') := by
  simpa using linear hf.src hf.tgt {false,true} (fun _ => 1) (fun b => if b then F' else F)
    (fun b _ => by cases b <;> assumption)

lemma ofMatrix_add : S.ofMatrix x y (F + F') = S.ofMatrix x y F + S.ofMatrix x y F' := by
  simpa using ofMatrix_linear hf.src hf.tgt {false,true} (fun _ => 1)
    (fun b => if b then F' else F) (fun b _ => by cases b <;> assumption)

end WorksCoeff

end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
