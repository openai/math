module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Closed and rational points on an open in the base curve
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Window
variable {B : Base} (w : Window B)

abbrev Inner := {v : B.V // v ∉ w.ends}

def innerPt (v : w.Inner) : w.U.pt v.1.k :=
  v.1.pt.lift w.j (by rw [v.1.support_pt, ← not_not (a := _ ∈ _), ← w.mem_ends]; exact v.2)

theorem inner_lift (v : w.Inner) : w.j.pt (w.innerPt v) = v.1.pt :=
  Scheme.pt.pt_lift ..

variable (k : Type) [Field k] [Finite k]

lemma support_closed (x : B.X.pt k) : IsClosed {x.support} := by
  let i := (B.π.pt x).toRingHom
  have e : Sp.map i = x.hom ≫ B.π :=
    congrArg Scheme.pt.hom (Sp.pt_toRingHom (B.π.pt x))
  have : IsFinite (x.hom ≫ B.π) := by
    rw [← e]
    apply (IsFinite.SpecMap_iff _).mpr
    let := i.toAlgebra
    exact Module.Finite.of_finite
  have := IsFinite.of_comp x.hom B.π
  let x₀ : Sp k := IsLocalRing.closedPoint k
  change IsClosed {x.hom x₀}
  simpa only [Set.image_singleton] using x.hom.isClosedMap {x₀} isClosed_singleton

def closedEquiv : (Σ v : w.Inner, v.1.k →+* k) ≃ w.U.pt k :=
  Equiv.ofBijective (fun x => (w.innerPt x.1).map x.2) (by
    constructor
    · rintro ⟨v, i⟩ ⟨u, j⟩ e
      change (w.innerPt v).map i = (w.innerPt u).map j at e
      have e := congrArg w.j.pt e
      simp only [Scheme.pt.pt_map, inner_lift] at e
      have h := congrArg Scheme.pt.support e
      simp only [Scheme.pt.support_map, Base.V.support_pt] at h
      have : v = u := Subtype.ext (Base.V.ext h)
      subst u
      have : i = j := Scheme.ptRes_map_injective v.1.x e
      subst j; rfl
    · intro x
      let y := w.j.pt x
      let v : w.Inner :=
        ⟨⟨y.support, support_closed k y⟩, fun h => (w.mem_ends _).mp h ⟨x.support, rfl⟩⟩
      refine ⟨⟨v, y.evalRes⟩, w.j.pt_injective ?_⟩
      rw [Scheme.pt.pt_map, inner_lift]
      exact y.ptRes_map_evalRes)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Window

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base.V
variable {B : Base} (v : B.V)

theorem card_emb {n : ℕ} (hn : n ≠ 0) :
    Nat.card (v.k →+* GaloisField B.p n) = if v.deg ∣ n then v.deg else 0 := by
  let : Algebra (ZMod B.p) v.k := ZMod.algebra ..
  have hd : Module.finrank (ZMod B.p) v.k = v.deg :=
    (pow_right_strictMono₀ B.prime.one_lt).injective
      ((FiniteField.pow_finrank_eq_natCard B.p v.k).trans v.q_eq)
  let e : (v.k →+* GaloisField B.p n) ≃ (v.k →ₐ[ZMod B.p] GaloisField B.p n) :=
    { toFun := fun f =>
        { f with
          commutes' := DFunLike.congr_fun (show f.comp (algebraMap (ZMod B.p) v.k) =
            algebraMap _ _ from Subsingleton.elim ..) }
      invFun := AlgHom.toRingHom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  split_ifs with h
  · rw [FiniteField.natCard_algHom_of_finrank_dvd (by rwa [hd, GaloisField.finrank _ hn]), hd]
  · have : IsEmpty (v.k →ₐ[ZMod B.p] GaloisField B.p n) := by
      rwa [← not_nonempty_iff, FiniteField.nonempty_algHom_iff_finrank_dvd,
        hd, GaloisField.finrank _ hn]
    exact Nat.card_of_isEmpty

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base.V
