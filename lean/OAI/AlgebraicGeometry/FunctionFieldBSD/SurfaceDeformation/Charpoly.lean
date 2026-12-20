module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Book
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Rep
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Determinant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

open Filter Topology Module

variable {S : Scheme.{0}} {M : S.Mod} {L : S.Line} {x : S} {ι : Type} [Fintype ι]

/-- A stalkwise choice of frames. -/
abbrev BasisAt (ι : Type) (M : S.Mod) := ∀ y : S, Basis ι (S.𝒪 y) (M y)

lemma regAt_repr_twist (b : BasisAt ι M)
    (hb : ∀ i, M.RegAt x fun y => b y i)
    {t} (ht : (M.twist L).RegAt x t) (i : ι) :
    L.RegAt x fun y => (b y).repr (t y) i := by
  have extd (i : ι) : ∃ a, L.RegAt x a ∧ a x = (b x).repr (t x) i :=
    L.toMod.sheets.exists_regAt _
  choose a ha e using extd
  let t' : M.Raw := ∑ i, a i • fun y => b y i
  have ht' : (M.twist L).RegAt x t' :=
    (M.twist L).regAt_sum fun i _ => (ha i).smul_twist (hb i)
  have eq (y) : t' y = (b y).equivFun.symm (fun i => a i y) := by
    rw [Basis.equivFun_symm_apply]
    exact Finset.sum_apply ..
  have tt : t' x = t x := by rw [eq, LinearEquiv.symm_apply_eq]; exact funext e
  apply (ha i).congr
  filter_upwards [ht'.eventuallyEq ht tt] with y hy
  exact congrFun ((b y).equivFun.symm_apply_eq.mp ((eq y).symm.trans hy)) i

variable [DecidableEq ι]

lemma regAt_det_pow (A : Matrix ι ι S.Raw) (h : ∀ i j, L.RegAt x (A i j)) :
    (L^Fintype.card ι).RegAt x A.det := by
  simpa using (LineBundle.regAt_det (L := fun _ => L) (K := fun _ => 1) (x := x) (A := A)
    fun i j => by rw [mul_one]; exact h i j)

lemma regAt_charpoly_coeff (A : Matrix ι ι S.Raw) (h : ∀ i j, L.RegAt x (A i j))
    {d k} (hd : Fintype.card ι = d) (hk : k ≤ d) :
    (L^(d-k)).RegAt x (A.charpoly.coeff k) := by
  have e := A.charpoly_coeff_eq_sum_minors (d-k) (hd.symm ▸ Nat.sub_le ..)
  rw [hd, Nat.sub_sub_self hk] at e
  rw [e, ← one_mul (L ^ _)]
  refine LineBundle.RegAt.mul ?_ (LineBundle.regAt_sum ?_)
  · simpa only [one_pow] using (LineBundle.regAt_one S.𝒪 x).neg.pow (d-k)
  · intro s hs
    rw [← (Finset.mem_powersetCard.mp hs).2, ← Fintype.card_coe]
    exact regAt_det_pow _ fun i j => h _ _

variable (f : M.Hom (M.twist L))

abbrev endo (x : S) : Module.End (S.𝒪 x) (M x) := f x

def cardMatrix (b : BasisAt ι M) : Matrix ι ι S.Raw :=
  Matrix.of fun i j y => LinearMap.toMatrix (b y) (b y) (endo f y) i j

abbrev stalkRaw (x : S) : S.Raw →+* S.𝒪 x := Pi.evalRingHom _ _

lemma map_charpoly (b : BasisAt ι M) (x : S) [Free (S.𝒪 x) (M x)] [Module.Finite (S.𝒪 x) (M x)] :
    (cardMatrix f b).charpoly.map (stalkRaw x) = (endo f x).charpoly := by
  rw [← Matrix.charpoly_map]
  exact (endo f x).charpoly_toMatrix (b x)

lemma charpoly_eq (h : M.VB) (b b' : BasisAt ι M) :
    (cardMatrix f b).charpoly = (cardMatrix f b').charpoly := by
  refine Polynomial.ext fun i => funext fun x => ?_
  have := (h x).free
  have := (h x).finite
  have e := congrArg (Polynomial.coeff · i)
    ((map_charpoly f b x).trans (map_charpoly f b' x).symm)
  simp only [Polynomial.coeff_map] at e
  exact e

lemma exists_reg_cardMatrix (h : ∀ y, M.FreeAt y ι) (x : S) :
    ∃ b : BasisAt ι M, ∀ i j, L.RegAt x (cardMatrix f b i j) := by
  obtain ⟨s,hs,hb⟩ := ModSh.exists_frame_raw h x
  choose b hb using hb
  have hb' (i) : M.RegAt x (fun y => b y i) := by simp_rw [hb]; exact hs i
  refine ⟨b,fun i j => ?_⟩
  simp_rw [cardMatrix, Matrix.of_apply, LinearMap.toMatrix_apply]
  exact regAt_repr_twist b hb' (f.regAt (hb' j)) i

theorem charpoly_book {d : ℕ} (h : M.VBOfRank d) :
    ∃ P, Book d L P ∧ ∀ x, Polynomial.aeval (endo f x) (P.map (stalkRaw x)) = 0 := by
  let b : BasisAt (Fin d) M := fun x => (h.exists_basis x).some
  let A := cardMatrix f b
  have deg : A.charpoly.natDegree ≤ d := by
    rcases subsingleton_or_nontrivial S.Raw with _ | _
    · rw [Subsingleton.elim A.charpoly 0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · exact (A.charpoly_natDegree_eq_dim.trans (Fintype.card_fin d)).le
  refine ⟨A.charpoly, ⟨deg, ?_, fun k => ?_⟩, fun x => ?_⟩
  · nontriviality S.Raw
    simpa only [Polynomial.leadingCoeff, A.charpoly_natDegree_eq_dim, Fintype.card_fin] using
      A.charpoly_monic.leadingCoeff
  · rcases lt_or_ge d k with hk|hk
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (deg.trans_lt hk)]
      exact LineBundle.reg_zero _
    · intro x
      obtain ⟨b', hb'⟩ := exists_reg_cardMatrix f h x
      unfold A
      rw [charpoly_eq f h.vb b b']
      exact regAt_charpoly_coeff _ hb' (Fintype.card_fin _) hk
  · have := (h.vb x).free
    have := (h.vb x).finite
    unfold A
    rw [map_charpoly, LinearMap.aeval_self_charpoly]

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
