module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Window
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.FinitePt

/-! # Basic facts on base curves -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base

variable (B : Base)

lemma dim : topologicalKrullDim B.X = 1 := by
  rw [← B.π.rdim_eq_dim (genericPoint B.X), B.rdim]; rfl

lemma _root_.OAI.AlgebraicGeometry.FunctionFieldBSD.finite_abs_pt {k : Type} [CommRing k] [Finite k]
    {X : Scheme} (π : X ⟶ Sp k) [LocallyOfFiniteType π] [QuasiCompact π]
    (R : Type) [CommRing R] [IsLocalRing R] [Finite R] :
    Finite (X.pt R) := by
  have : Finite (k →+* R) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite ((Sp k).pt R) := Finite.of_equiv _ Sp.ptEquiv.symm
  have := π.finite_pt_fiber (R := R)
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv π.pt)

lemma finite_pt (R : Type) [CommRing R] [IsLocalRing R] [Finite R] :
    Finite (B.X.pt R) := finite_abs_pt B.π R

lemma q_eq : B.q = B.p ^ B.deg := by
  let := Fintype.ofFinite B.k
  obtain ⟨n,-,h⟩ := FiniteField.card B.k B.p
  rw [deg,q,Nat.card_eq_fintype_card,h, Nat.log_pow B.prime.one_lt]

lemma q_gt : 1 < B.q := Finite.one_lt_card

lemma deg_pos : 0 < B.deg := Nat.pos_of_ne_zero fun e => B.q_gt.ne' (by rw [q_eq,e,pow_zero])

namespace V
variable {B} (v : B.V)

lemma res_localPt : v.localPt.map v.res = v.pt := rfl

lemma support_pt : v.pt.support = v.x := by
  exact Scheme.pt.support_ptRes _

lemma support_localPt : v.localPt.support = v.x := by
  exact Scheme.pt.support_ptOs _

lemma q_eq : v.q = B.p ^ v.deg := by
  let := Fintype.ofFinite v.k
  obtain ⟨n,-,h⟩ := FiniteField.card v.k B.p
  rw [deg,q,Nat.card_eq_fintype_card,h, Nat.log_pow B.prime.one_lt]

lemma q_gt : 1 < v.q := Finite.one_lt_card

lemma deg_pos : 0 < v.deg := Nat.pos_of_ne_zero fun e => v.q_gt.ne' (by rw [q_eq,e,pow_zero])

lemma deg_finrank :
    letI := v.const.toAlgebra
    v.deg = B.deg * Module.finrank B.k v.k := by
  let := v.const.toAlgebra
  have : Module.Finite B.k v.k := Module.Finite.of_finite
  have h : v.q = B.q ^ Module.finrank B.k v.k := Module.natCard_eq_pow_finrank
  rw [v.q_eq,B.q_eq, ← pow_mul] at h
  exact (pow_right_strictMono₀ B.prime.one_lt).injective h

lemma deg_dvd : B.deg ∣ v.deg := ⟨_, v.deg_finrank⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base.V

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {B C : Base}

namespace Window
variable (w : Window B)

instance : Nonempty w.U := ⟨w.η default⟩
instance : IsIntegral w.U := isIntegral_of_isOpenImmersion w.j
instance : IsLocallyNoetherian w.U :=
  LocallyOfFiniteType.isLocallyNoetherian w.j

instance : CompactSpace w.U :=
  QuasiCompact.compactSpace_of_compactSpace w.j

lemma finite_pt (R : Type) [CommRing R] [IsLocalRing R] [Finite R] :
    Finite (w.U.pt R) := finite_abs_pt (w.j ≫ B.π) R

end Window

namespace OverCover

variable {f : BaseCover B C} {s : Window B} {t : Window C} (g : OverCover f s t)

instance : IsFinite g.hom :=
  MorphismProperty.of_isPullback (P := @IsFinite) g.cart inferInstance

instance : Flat g.hom :=
  MorphismProperty.of_isPullback (P := @Flat) g.cart inferInstance

lemma generic : IsPullback s.η (Sp.map f.map) g.hom t.η := by
  refine IsPullback.of_right ?_ ?_ g.cart
  · rw [s.triangle,t.triangle]
    exact f.cart
  · rw [← cancel_mono t.j, Category.assoc, ← g.cart.w, ← Category.assoc, s.triangle,
      Category.assoc,t.triangle, f.cart.w]

end OAI.AlgebraicGeometry.FunctionFieldBSD.OverCover
