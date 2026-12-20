module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PAction

/-!
# Restricted power on the Lie algebra

As an operation on tangents via logarithmic derivatives.
-/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S T : Scheme.{0}} {G H : AGp S} {R R' : Type} [CommRing R] [CommRing R']
  {s : S.pt R} {s' : S.pt R'} {t : T.pt R}
  {p : ℕ} [Fact p.Prime]

def rpower (G : AGp S) (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0)
    (s : S.pt R) : G.Tan s →+ G.Tan s :=
  G.pAction p hp s 0 (Derivation.fixed_zero s)

lemma rpower_map (hp : (p : R) = 0) (hp' : (p : R') = 0)
    (i : R →+* R') (e : s.map i = s') (v : G.Tan s) :
    G.rpower p hp' s' (G.tanMap i e v) = G.tanMap i e (G.rpower p hp s v) :=
  pAction_map hp _ hp' _ i e (fun _ => (map_zero _).symm) v

lemma rpower_smul (hp : (p : R) = 0) (a : R) (v : G.Tan s) :
    G.rpower p hp s (a • v) = a ^ p • G.rpower p hp s v := by
  unfold rpower
  rw [← pAction_scale _ _ _ (by rfl)]
  exact DFunLike.congr_fun (pAction_congr hp (smul_zero a).symm) _

lemma Hom.rpower_tan (f : G ⟶ H) (hp : (p : R) = 0) (v : G.Tan s) :
    H.rpower p hp s (f.tanPt s v) = f.tanPt s (G.rpower p hp s v) :=
  f.pAction_tan ..

lemma Cart.rpower_tan {g : S ⟶ T} {L : AGp T}
    (a : Cart g G L) (e : g.pt s = t) (hp : (p : R) = 0) (v : G.Tan s) :
    L.rpower p hp t (a.tanPt e v) = a.tanPt e (G.rpower p hp s v) :=
  a.pAction_tan ..

end OAI.NumberTheory.Transcendence.AGp
