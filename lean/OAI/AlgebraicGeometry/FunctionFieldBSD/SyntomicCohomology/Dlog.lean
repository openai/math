module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Tan
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Edge

/-!
# Logarithmic derivative in a commutative group

For a point of an `AGp` with `D`-constant base, `dlogD` yields the Lie
algebra element obtained by differentiating along the derivation `D`.
This file gives the definition and basic functoriality.
-/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry DualNumber
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp

variable {S T : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
  {s : S.pt R} {s' : S.pt R'} {D : Derivation ℤ R R} {D' : Derivation ℤ R' R'}

namespace Derivation

lemma edge_map (φ : R →+* R') (e : ∀ x, D' (φ x) = φ (D x)) :
    D'.edge.comp φ = (mapCoeff φ).comp D.edge := by ext <;> simp [e]

lemma edge_smul (D : Derivation ℤ R R) (r : R) :
    (r • D).edge = (dualScale r).comp D.edge := rfl

lemma red_edge (D : Derivation ℤ R R) :
    (red R).comp D.edge = .id R := rfl

/-- A point is constant along `D` (invariant under the
infinitesimal `D`-shift). -/
abbrev Fixed (D : Derivation ℤ R R) (s : S.pt R) : Prop :=
  s.map D.edge = thick s

lemma fixed_zero (s : S.pt R) : (0 : Derivation ℤ R R).Fixed s := rfl

lemma Fixed.pt (h : D.Fixed s) (f : S ⟶ T) : D.Fixed (f.pt s) := by
  unfold Fixed thick at *
  rw [← Scheme.pt.pt_map, h, Scheme.pt.pt_map]

lemma Fixed.map (h : D.Fixed s) (φ : R →+* R') (e : ∀ x, D' (φ x) = φ (D x)) :
    D'.Fixed (s.map φ) := by
  unfold Fixed at *
  rw [s.map_map, edge_map φ e, ← s.map_map, h, thick_map _ rfl]

lemma Fixed.smul (h : D.Fixed s) (r : R) : (r • D).Fixed s := by
  unfold Fixed at *
  rw [edge_smul, ← s.map_map, h, thick_dualScale]

lemma fixed_sp {k : Type} [CommRing k] (u : k →+* R) :
    D.Fixed (Sp.pt u) ↔ ∀ x, D (u x) = 0 := by
  unfold Fixed thick
  rw [Sp.pt_map, Sp.pt_map]
  constructor
  · intro h x
    apply_fun Scheme.pt.toRingHom at h
    rw [Sp.toRingHom_pt, Sp.toRingHom_pt] at h
    exact congrArg (fun f : k →+* R[ε] => (f x).snd) h
  · intro h
    exact congrArg Sp.pt (RingHom.ext fun x => TrivSqZeroExt.ext rfl (h x))

end Derivation

namespace OAI.NumberTheory.Transcendence.AGp

variable {G H : AGp S}

/-- Logarithmic derivative as tangent vector. -/
def dlogD (G : AGp S) (s : S.pt R) (D : Derivation ℤ R R) (h : D.Fixed s) :
    G.pt s →+ G.Tan s :=
  (G.tanLog s).comp (G.map D.edge h)

lemma pt_dlogD (h : D.Fixed s) (x : G.pt s) :
    (G.dlogD s D h x).pt = G.map D.edge h x - G.liftDual s x := by
  unfold dlogD
  rw [AddMonoidHom.comp_apply, pt_tanLog, redDual, map_map]
  rw [show G.map ((red R).comp D.edge) _ x = x from G.map_id x]

lemma dlogD_eq_zero_iff (h : D.Fixed s) (x : G.pt s) :
    G.dlogD s D h x = 0 ↔ D.Fixed x.val := by
  constructor
  · intro e
    have := pt_dlogD h x
    rw [e, Tan.pt_zero] at this
    exact congrArg pt.val (sub_eq_zero.mp this.symm)
  · intro e
    exact Tan.ext ((pt_dlogD ..).trans (sub_eq_zero.mpr (pt.ext e)))

lemma dlogD_map (φ : R →+* R') (e : s.map φ = s') (h : D.Fixed s) (h' : D'.Fixed s')
    (comm : ∀ x, D' (φ x) = φ (D x)) (x : G.pt s) :
    G.dlogD s' D' h' (G.map φ e x) = G.tanMap φ e (G.dlogD s D h x) := by
  unfold dlogD
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← tanLog_mapCoeff, map_map, map_map]
  exact congrArg _ (DFunLike.congr_fun (G.map_congr (Derivation.edge_map φ comm)) x)

lemma Hom.dlogD_pt (f : G ⟶ H) (h : D.Fixed s) (x : G.pt s) :
    H.dlogD s D h (f.pt s x) = f.tanPt s (G.dlogD s D h x) := by
  unfold dlogD
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← f.naturality, Hom.tanLog_pt]

lemma Cart.dlogD_pt {g : S ⟶ T} {L : AGp T} {t : T.pt R}
    (a : Cart g G L) (e : g.pt s = t) (h : D.Fixed s) (h' : D.Fixed t) (x : G.pt s) :
    L.dlogD t D h' (a.pt e x) = a.tanPt e (G.dlogD s D h x) := by
  unfold dlogD
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← a.tanLog_pt]
  exact congrArg _ (a.pt_map ..).symm

@[simp] lemma dlogD_zero (x : G.pt s) : G.dlogD s 0 (Derivation.fixed_zero s) x = 0 :=
  (dlogD_eq_zero_iff ..).mpr (Derivation.fixed_zero x.val)

lemma dlogD_smul (r : R) (h : D.Fixed s) (x : G.pt s) :
    G.dlogD s (r • D) (h.smul r) x = r • G.dlogD s D h x := by
  unfold dlogD
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← tanLog_dualScale, map_map]
  rfl

end OAI.NumberTheory.Transcendence.AGp
