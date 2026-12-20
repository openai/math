module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Cartier

/-!
# Pulse construction from Lie note and adjunctions
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp DualNumber

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {X Y X' Y' : AGp (Sp k)}
  {s t : k →+* R} {s' t' : k →+* S}

open OAI.AlgebraicGeometry.FunctionFieldBSD (ADer)

variable {D : ADer R} {D' : ADer S}
  (ds : D.Fixed (Sp.pt s)) (ds' : D'.Fixed (Sp.pt s'))

variable {p : ℕ} [Fact p.Prime] {q : (p : Γ(Sp k, ⊤)) = 0}
  {h : (p : R) = 0} (f : (fro p h).comp s = t)
  {h' : (p : S) = 0} (f' : (fro p h').comp s' = t')
  (c : Cart ((Sp k).iterateFrobenius p q 1) X' X)
  (d : Cart ((Sp k).iterateFrobenius p q 1) Y' Y)

namespace LieNote

open PulseAux

open OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal (AS)

variable {B : Biext X Y} {U : X.UVE} (n : LieNote B U)
  (A : PulseAux.Adjunction p B)

private lemma zero_fro (a : R) : D (fro p h a) = 0 := by
  rw [fro_apply, D.leibniz_pow]; simp [h]

private lemma dlog_fro (a : Ink R) : Ink.dlog D (Ink.map (fro p h) a) = 0 := by
  simp [Ink.dlog, zero_fro]

private lemma fixed_fro (x : X.atPt s) :
    D.Fixed (X.mapPt _ f x).val :=
  fixed_cp x.val _ zero_fro

private lemma move_fro (φ : R →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') (x : X.atPt s) :
    X.mapPt _ f' (X.mapPt φ hs x) = X.mapPt φ ht (X.mapPt _ f x) := by
  rw [mapPt_mapPt, mapPt_mapPt]
  exact DFunLike.congr_fun (mapPt_congr _ (fro_comp p h φ)) _

private lemma tau_prime [IsLocalRing R] (dp : ∀ x, D^[p] x = D x)
    (e : U.E.atPt s) (y : Y.atPt s) (a : Ink R) :
    n.tau (ds.frobIter p h) e y a = n.tau ds e y a := by
  congr
  exact DFunLike.ext _ _ dp

variable [IsLocallyNoetherian (Sp k)] [RigidTheory] [AS] [DualTheory]

include n A in
lemma pulse : Nonempty (Pulse p B U) :=
  ⟨{ basis := n.basis
     pulse _ _ _ f D e := n.tau (pulse_fixed f D) (U.E.mapPt _ f e)
     move _ _ _ f _ _ _ f' _ _ φ hs ht eqn e y a := by
       rw [move_fro f f' φ hs ht, ← Hom.pt_mapPt]
       exact n.tau_move _ _ φ ht eqn _ (fixed_hom U.p (fixed_fro f e)) y a
     left _ _ _ f _ e e' y a a' := by
       rw [map_add, ← Hom.pt_mapPt, ← Hom.pt_mapPt]
       exact n.tau_left _ _ _ (fixed_hom U.p (fixed_fro f e))
         (fixed_hom U.p (fixed_fro f e')) y a a'
     right _ _ _ f _ e y y' a a' := by
       rw [← Hom.pt_mapPt]
       exact n.tau_right _ _ (fixed_hom U.p (fixed_fro f e)) y y' a a'
     ink _ _ _ _ _ _ _ _ _ := n.tau_ink ..
     zero_fro _ _ _ f _ _ y _ := by
       rw [n.tau_fixed _ _ _ (fixed_fro f y), dlog_fro]
     vec _ _ _ _ _ _ _ _ := by
       rw [U.mapPt_i, n.tau_vec]; rfl
     zero_vtil c d σ _ _ _ _ _ _ f _ _ x y a := by
       rw [← vc_eq f, move_vc, n.tau_vc _ c d σ _ (fixed_fro f x),
           add_sub_cancel_left, dlog_fro]
     cartier h _ _ f D dp e y a := by
       have M := n.cartier (pulse_fixed f D) (h := h) rfl A _ (fixed_fro f e) y a
       rw [n.tau_prime _ dp, U.pc_natural, ← n.move_pair, fro_apply] at M
       exact M
     pc_vec _ _ _ f w v := n.pc_vec f A.c A.d A.fv w v
     rpower _ _ _ f v := n.power f A v }⟩

end LieNote

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
