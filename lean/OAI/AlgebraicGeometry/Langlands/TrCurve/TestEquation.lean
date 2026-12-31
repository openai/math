module
public import OAI.AlgebraicGeometry.Langlands.TrCurve.Model
public import OAI.AlgebraicGeometry.Langlands.TrCurve.Linked
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Journey

/-!
The core identity as a trace formula for two tests.
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open EtaleTheory CategoryTheory

variable {ℓ : ℕ} [Fact ℓ.Prime]

section
variable {T U : Tower ℓ} {t : T.Hom T} {u : U.Hom U} {a : T.Hom U}

public lemma link_Q (h : a.comp t = u.comp a) : Link t.Q u.Q a.Q :=
  DFunLike.congr_fun (by rw [← Tower.Hom.comp_Q, ← Tower.Hom.comp_Q, h] :
    a.Q.comp t.Q = u.Q.comp a.Q)

public lemma ratTrace_eq (h : a.comp t = u.comp a) (b : Function.Bijective a.Q) :
    ratTrace t = ratTrace u := (link_Q h).trace_eq b

public def ratTraceHom (T : Tower ℓ) : T.Hom T →+ ℚ_[ℓ] :=
  .mk' ratTrace fun f g => by rw [ratTrace, Tower.Hom.add_Q, map_add]; rfl

end

namespace Clock
variable {S : Site} {X Y : Spc} {A : Adic ℓ S X}

def loopAlong (d : Clock S X) {p : S.Pt X} (e : Journey p d.p) : Loop p :=
  (e.trans d.turn.journey).trans e.symm

lemma traceAlong (d : Clock S X) {p : S.Pt X} (e : Journey p d.p)
    (l : A.Lisse) (a : A.Hom A) :
    ratTrace ((a.pt p).comp (l.via (d.loopAlong e))) = d.trace A a := by
  show _ = ratTrace (d.action A a)
  apply ratTrace_eq _ (l.via_bijective e).Q
  rw [← tow_assoc, l.natural l e a, action, tow_assoc, tow_assoc]
  congr 1
  ext n x
  exact (e.map (l n)).apply_symm_apply _

variable (c : Clock S Y) (f : X ⟶ Y) (M E : Test ℓ S X)

@[expose] public section

def localTrace (A : Adic ℓ S X) (a : A.Hom A) : ℚ_[ℓ] :=
  ∑ᶠ x : c.Fixed f, (c.atFixed x).trace A a

def TestEquation (M E : Test ℓ S X) (l : Liss A) (a : A.Hom A) : Prop :=
  ratTrace (M.twist l a) - ratTrace (E.twist l a) = c.localTrace f A a

end

section
variable [Fintype (c.Fixed f)] {p : S.Pt X} (paths : ∀ x : c.Fixed f, Journey p (c.atFixed x).p)

def core (paths : ∀ x : c.Fixed f, Journey p (c.atFixed x).p) (M E : Test ℓ S X) :
    Core ℓ p where
  M := M
  E := E
  op Y := ∑ x, (shelf ℓ p).act Y ((c.atFixed x).loopAlong (paths x))
  natural g y := by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun x _ => (g.property _ _).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma identity (l : A.Lisse) (a : A.Hom A) :
    (c.core f paths M E).Identity l a ↔ c.TestEquation f M E l a := by
  let D := c.core f paths M E
  let γ x := (c.atFixed x).loopAlong (paths x)
  have e : (a.pt p).comp (D.action l) = ∑ x, (a.pt p).comp (l.via (γ x)) := by
    ext n y
    let ev : (A.pt p).Hom (A.pt p) →+ (A.pt p).obj n :=
      .mk' (fun t => t.app n y) (fun _ _ => rfl)
    change (a.pt p).app n ((∑ x, (shelf ℓ p).act ((show Liss A from l).level n) (γ x)) y) =
      ev (∑ x, (a.pt p).comp (l.via (γ x)))
    erw [LinearMap.sum_apply, map_sum, map_sum]
    rfl
  have t : ratTrace ((a.pt p).comp (D.action l)) = c.localTrace f A a := by
    change ratTraceHom _ _ = _
    rw [e, map_sum, localTrace, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun x _ => traceAlong _ _ _ _
  rw [Core.Identity, t]; rfl
end

public theorem test_permutations [Finite (c.Fixed f)] (h : S.PathBase X) {p : S.Pt X}
    (ok : ∀ {I : Type 1} [Finite I] (C : Carousel p I)
      (g : Equiv.Perm I) (hg : ∀ γ, Commute (C.act γ) g),
      c.TestEquation f M E (permutation_lisse h C ℓ) (deck h C ℓ g hg))
    (l : Liss A) (s : (A.pt p).Sound) (a : A.Hom A) :
    c.TestEquation f M E l a := by
  let := Fintype.ofFinite (c.Fixed f)
  let paths (x : c.Fixed f) := (h.journey p (c.atFixed x).p).some
  exact (c.identity f M E paths _ _).mp (Core.test_permutations _ h
    (fun C g hg => (c.identity f M E paths _ _).mpr (ok C g hg)) l s a)

end Clock
end OAI.AlgebraicGeometry.Langlands.TrCurve
