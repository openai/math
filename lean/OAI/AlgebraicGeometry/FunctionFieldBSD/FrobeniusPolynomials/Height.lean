module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Isogeny
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Tan
import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.KernelAlgebra
import OAI.RingTheory.Frobenius.Finite
import OAI.RingTheory.AbsoluteDerivation.Localization

/-!
# Degree bound for height-one kernels

Let f be an isogeny with kernel killed by Frobenius.
In its kernel algebra R, all p-th powers are scalars.
Use the p-span criterion of OAI.RingTheory.Frobenius to see that
R has dimension at most p^(tangent dimension).
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.RingTheory OAI.RingTheory.Frobenius DualNumber

noncomputable section

variable {k R : Type} [Field k] [Finite k] [CommRing R] [Algebra k R]
  {p : ℕ} [Fact p.Prime] [CharP k p]

omit [CharP k p] in
private lemma rank_bound [Module.Finite k R] [CharP R p] (i : R →+* k)
    (pow : ∀ x, x^p = algebraMap k R (i x ^ p)) {d : ℕ}
    (le : Nat.card (AbsoluteDerivation i) ≤ Nat.card k ^ d) :
    Module.finrank k R ≤ p^d := by
  have : IsLocalHom i := ⟨fun x h => (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp (by
    rw [pow]; exact (h.pow p).map _)⟩
  have : Finite R := Module.finite_of_finite k
  obtain ⟨t,bj⟩ := AbsoluteDerivation.exists_evals_subtype i id (fun _ _ h => AbsoluteDerivation.ext (congrFun h))
  rw [Nat.card_congr (Equiv.ofBijective _ bj),Nat.card_fun] at le
  replace le := (Nat.pow_le_pow_iff_right Finite.one_lt_card).mp le
  let z : t → R := Subtype.val
  have sp := isPSpanning_of_injective_evals (p := p)
    (by
      exact @Module.Finite.of_finite _ _ _ _ (_) _) i z bj.injective
  let := Fintype.ofFinite (t → Fin p)
  have sur : Function.Surjective (fun c : (t → Fin p) → k =>
      ∑ e, algebraMap k R (c e) * pMonomial z e) := by
    intro x; obtain ⟨c,rfl⟩ := sp x
    exact ⟨fun e => i (c e) ^ p, by simp only [pSum_eq, ← pow]⟩
  have := Nat.card_le_card_of_surjective _ sur
  rw [Module.natCard_eq_pow_finrank (K := k), Nat.card_fun,Nat.card_fun,Nat.card_fin] at this
  exact ((Nat.pow_le_pow_iff_right Finite.one_lt_card).mp this).trans
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos le)


variable {A B : AGp (Sp k)}

omit [Finite k] in
private lemma kernelTest {f : A ⟶ B} (hf : Isogeny f) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R), Module.Finite k R ∧
      Module.finrank k R = f.degree ∧
      ∃ (x : A.pt (Sp.pt (algebraMap k R))) (i : R →ₐ[k] k),
      f.pt _ x = 0 ∧ A.map (i : R →+* k)
        (show _ = Sp.pt (.id k) by rw [Sp.pt_map,i.comp_algebraMap]; rfl) x = 0 ∧
      ∀ {T : Type} [CommRing T] {s : (Sp k).pt T} (φ ψ : R →+* T)
        (h : (Sp.pt (algebraMap k R)).map φ = s) (g : (Sp.pt (algebraMap k R)).map ψ = s),
        A.map φ h x = A.map ψ g x → φ = ψ := by
  obtain ⟨R,_,_,fin,eq,x,hx,u⟩ := hf.exists_kernel_algebra
  obtain ⟨i,hi,_⟩ := u 0 (map_zero (f.pt (Sp.pt (algebraMap k k))))
  refine ⟨R,_,_,fin,eq,x,i,hx,hi,?_⟩
  intro T _ s φ ψ h g hg
  obtain ⟨t,rfl⟩ := Sp.ptEquiv.symm.surjective s
  let := t.toAlgebra
  have j := u (A.map ψ g x) ((f.naturality ψ g x).trans (by rw [hx,map_zero]; rfl))
  rw [Sp.pt_map] at h g
  let a : R →ₐ[k] T := ⟨φ, DFunLike.congr_fun (Sp.ptEquiv.symm.injective h)⟩
  let b : R →ₐ[k] T := ⟨ψ, DFunLike.congr_fun (Sp.ptEquiv.symm.injective g)⟩
  have : a = b := j.unique hg rfl
  exact congrArg AlgHom.toRingHom this

public lemma degree_height {f : A ⟶ B} (hf : Isogeny f)
    [Module.Finite k (A.Tan (Sp.pt (.id k)))]
    (height : ∀ {T : Type} [CommRing T] [CharP T p]
      (s : (Sp k).pt T) (x : A.pt s),
      f.pt s x = 0 → A.map (frobenius T p) rfl x = 0) :
    f.degree ≤ p ^ Module.finrank k (LinearMap.ker (f.tanPt (Sp.pt (.id k)))) := by
  obtain ⟨R,_,_,fin,eq,x,i,hx,hi,uniq⟩ := kernelTest hf
  let j : R →+* k := i
  have := j.domain_nontrivial
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  let s := Sp.pt (RingHom.id k)
  let t := Sp.pt (algebraMap k R)
  have hj : t.map j = s := by
    dsimp [t,j]; rw [Sp.pt_map,i.comp_algebraMap]; rfl
  rw [← eq]
  apply rank_bound j
  · let σ := (algebraMap k R).comp (frobenius k p)
    have w : s.map σ = t.map (frobenius R p) := by
      simp [s,t,Sp.pt_map,σ]
      exact congrArg _ (RingHom.ext fun y => map_pow (algebraMap k R) y p)
    have a := A.map_map j hj σ w x
    rw [hi,map_zero] at a
    exact DFunLike.congr_fun (uniq _ _ rfl _ ((height t x hx).trans a))

  · have hd (d : AbsoluteDerivation j) : t.map d.dual = thick s := by
      simp only [s,t,Sp.pt_map,thick,RingHom.comp_id]
      apply congrArg; apply RingHom.ext; intro y; ext
      · exact i.commutes y
      · exact d.algebraMap_eq_zero_of_perfect p y
    let c (d : AbsoluteDerivation j) : A.Tan s := .mk (A.map _ (hd d) x) (by
      rw [redDual,map_map]; exact hi)
    have hc (d) : f.tanPt s (c d) = 0 := Tan.ext <| by simp [c,t,hx]
    rw [← Module.natCard_eq_pow_finrank]
    have : Finite (LinearMap.ker (f.tanPt s)) := Module.finite_of_finite k
    refine Nat.card_le_card_of_injective (fun d => ⟨c d,hc d⟩) ?_
    intro d e h
    exact AbsoluteDerivation.dual_injective (uniq _ _ _ _ (congrArg (fun y => y.val.pt) h))

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
