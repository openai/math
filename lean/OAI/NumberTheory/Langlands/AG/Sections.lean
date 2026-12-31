module

public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
public import OAI.NumberTheory.Langlands.AG.QC.Line.Polynomial
import OAI.NumberTheory.Langlands.AG.ConeFunction.Cone
import OAI.NumberTheory.Langlands.AG.ProjSpace.Frame
import Mathlib.Data.Sym.NatCard

/-!
# Twisting sections on projective space over an affine

The homogeneous-evaluation map is bijective in nonnegative degrees
(when the variable index type is nonempty). In negative degrees the sections
vanish if there are at least two variables. We turn sections into homogeneous
functions on the punctured cone via frames.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace ProjSpace

open QC

variable {k : Type} [CommRing k] {X : Space k} {ι : Type}
  {R A : CommAlgCat.{0} k} {n : ℤ}

section
variable (s : ((O1 X ι).pow n).sheaf.Sec)

private lemma exists_good (b : X A) (v : ι → A) (hv : ∃ i, IsUnit (v i)) :
    ∃ (x : ProjSpace X ι A) (e : (O1 X ι).Frame x), x.base = b ∧ coords e = v := by
  obtain ⟨i, hi⟩ := hv
  exact exists_coords b v (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) hi)

private lemma exists_value (b : X A) (v : ι → A) (hv : ∃ i, IsUnit (v i)) :
    ∃ r, ∀ (x : ProjSpace X ι A) (e : (O1 X ι).Frame x),
      x.base = b → coords e = v → r = (e.pow n).coeff (s.eval x) := by
  obtain ⟨x, e, rfl, rfl⟩ := exists_good b v hv
  refine ⟨(e.pow n).coeff (s.eval x), fun y d hb hd => ?_⟩
  obtain rfl := point_ext_coords hb hd
  rw [coords_injective hd]

private def value (b : X A) (v : ι → A) (hv : ∃ i, IsUnit (v i)) : A :=
  (exists_value s b v hv).choose

private lemma value_eq {b : X A} {v : ι → A} {hv : ∃ i, IsUnit (v i)}
    {x : ProjSpace X ι A} (e : (O1 X ι).Frame x) (hb : x.base = b) (he : coords e = v) :
    value s b v hv = (e.pow n).coeff (s.eval x) :=
  (exists_value s b v hv).choose_spec x e hb he

private def cone (b : Spec R ⟶ X) : ConeFunction R ι n where
  eval φ := value s (b.app φ)
  nat φ ψ v hv _ := by
    obtain ⟨x, e, hb, rfl⟩ := exists_good (b.app φ) v hv
    have h : ((ProjSpace X ι).map ψ x).base = b.app (φ ≫ ψ) := by
      change X.map ψ x.base = _
      rw [hb]
      exact (b.naturality ψ φ).symm
    rw [value_eq s e hb rfl, value_eq s (e.map ψ rfl) h (funext (coords_map e ψ rfl)),
      ← e.pow_map, Line.Frame.coeff_eval_map]
  scale {A} φ v hv a _ := by
    obtain ⟨x, e, hb, rfl⟩ := exists_good (b.app φ) v hv
    have h : coords (e.scale a⁻¹) = fun i => (a : A) * coords e i :=
      funext fun i => by rw [coords_scale, inv_inv]
    rw [value_eq s (e.scale _) hb h, value_eq s e hb rfl, e.pow_scale,
      Line.Frame.coeff_scale, inv_zpow, inv_inv]

private lemma cone_eval (b : Spec R ⟶ X) {x : ProjSpace X ι A}
    (e : (O1 X ι).Frame x) (φ : R ⟶ A) (hb : x.base = b.app φ) (h) :
    (cone s b).eval φ (coords e) h = (e.pow n).coeff (s.eval x) :=
  value_eq (hv := h) s e hb rfl

public lemma sec_eq_zero_of_neg [Nontrivial ι] (hn : n < 0) : s = 0 := by
  refine Sec.ext_local fun B _ x => ?_
  obtain ⟨e⟩ := Line.Frame.nonempty (O1 X ι) x
  apply (e.pow n).coeff_injective
  rw [← cone_eval s (Space.ofPoint x.base) e (𝟙 B) (X.map_id _).symm (isUnit_coords e),
    ConeFunction.eval_eq_zero_of_neg _ hn, Sec.eval_zero, Line.Frame.coeff_zero]

public lemma sec_subsingleton_of_neg [Nontrivial ι] (hn : n < 0) :
    Subsingleton ((O1 X ι).pow n).sheaf.Sec :=
  ⟨fun a b => (sec_eq_zero_of_neg a hn).trans (sec_eq_zero_of_neg b hn).symm⟩

end

variable (ι) [Nonempty ι]

set_option backward.isDefEq.respectTransparency.types false in
public lemma evalPolyOverLinear_bijective (f : X ⟶ Spec R) [IsIso f] (d : ℕ) :
    Function.Bijective
      ((O1 X ι).evalPolyOverLinear (π X ι ≫ f) (coord X) d) := by
  constructor
  · intro p q he
    apply Subtype.ext
    refine ConeFunction.poly_ext ?_
    intro B φ v hv
    obtain ⟨x, e, hb, rfl⟩ := exists_good ((inv f).app φ) v hv
    have hx : φ = (π X ι ≫ f).app x := by
      change _ = f.app x.base
      rw [hb]
      exact (Space.hom_inv_app (asIso f) _).symm
    have h := congrArg (fun s => (e.pow d).coeff (Sec.eval s x)) he
    simp only [Line.evalPolyOverLinear_apply, Line.Frame.coeff_evalPolyOver] at h
    rw [hx]
    exact h
  · intro s
    obtain ⟨p, hp⟩ := (cone s (inv f)).exists_poly
    refine ⟨p, Sec.ext_local fun B _ x => ?_⟩
    obtain ⟨e⟩ := Line.Frame.nonempty (O1 X ι) x
    apply (e.pow d).coeff_injective
    rw [Line.evalPolyOverLinear_apply, Line.Frame.coeff_evalPolyOver]
    exact (hp _ (coords e) (isUnit_coords e)).trans
      (cone_eval _ _ e _ (Space.inv_hom_app (asIso f) _).symm _)

open Space MvPolynomial

variable (k)

public lemma evalPolyLinear_bijective (d : ℕ) :
    Function.Bijective ((O1 (pt k) ι).evalPolyLinear (coord (pt k)) d) :=
  evalPolyOverLinear_bijective ι (ptIso k).hom d

/-- Identification of degree `d` homogeneous polynomials with sections. -/
@[expose] public def homogeneousEquiv (d : ℕ) :
    homogeneousSubmodule ι k d ≃ₗ[k] ((O1 (pt k) ι).pow d).sheaf.Sec :=
  LinearEquiv.ofBijective _ (evalPolyLinear_bijective k ι d)

variable {k ι} in
@[simp] public lemma homogeneousEquiv_apply {d} (p : homogeneousSubmodule ι k d) :
    homogeneousEquiv k ι d p =
      (O1 (pt k) ι).evalPoly (coord (pt k)) _ p.property := rfl

end ProjSpace

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

open MvPolynomial

public lemma finrank_homogeneousSubmodule (ι k : Type*) [CommRing k] [Nontrivial k]
    (d : ℕ) :
    Module.finrank k (homogeneousSubmodule ι k d) = (Nat.card ι).multichoose d := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  calc
    _ = Nat.card {m : ι →₀ ℕ // m.degree = d} :=
      Module.finrank_eq_nat_card_basis
        (.ofRepr (AddMonoidAlgebra.supportedEquivFinsupp _))
    _ = Nat.card (Sym ι d) := Nat.card_congr (Sym.equivNatSum ι d).symm
    _ = _ := Sym.natCard_sym_eq_multichoose ι d

namespace ProjSpace
open Space

variable (k ι : Type) [CommRing k]

public lemma finite_sec_nat [Finite ι] [Nonempty ι] (d : ℕ) :
    Module.Finite k ((O1 (pt k) ι).pow d).sheaf.Sec := by
  have : Module.Finite k (homogeneousSubmodule ι k d) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  exact Module.Finite.equiv (homogeneousEquiv ..)

public lemma finite_sec [Finite ι] [Nontrivial ι] (n : ℤ) :
    Module.Finite k ((O1 (pt k) ι).pow n).sheaf.Sec := by
  rcases lt_or_ge n 0 with hn | hn
  · have : Subsingleton ((O1 (pt k) ι).pow n).sheaf.Sec := sec_subsingleton_of_neg hn
    infer_instance
  · lift n to ℕ using hn
    exact finite_sec_nat ..

variable [Nontrivial k]

public lemma finrank_sec_nat [Nonempty ι] (d : ℕ) :
    Module.finrank k ((O1 (pt k) ι).pow d).sheaf.Sec = (Nat.card ι).multichoose d :=
  (homogeneousEquiv k ι d).symm.finrank_eq.trans (finrank_homogeneousSubmodule ..)

public lemma finrank_sec_two [Nontrivial ι] (h : Nat.card ι = 2) (n : ℤ) :
    Module.finrank k ((O1 (pt k) ι).pow n).sheaf.Sec = (n + 1).toNat := by
  rcases lt_or_ge n 0 with hn | hn
  · have : Subsingleton ((O1 (pt k) ι).pow n).sheaf.Sec := sec_subsingleton_of_neg hn
    rw [Module.finrank_zero_of_subsingleton]
    omega
  · lift n to ℕ using hn
    rw [finrank_sec_nat, h, Nat.multichoose_eq, show _ + _ - _ = n + 1 by omega,
      Nat.choose_succ_self_right]
    omega

end ProjSpace
end OAI.NumberTheory.Langlands.AG
