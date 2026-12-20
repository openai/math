module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.NotePower
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Horizontal
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PFormula
import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Versch

/-!
# Cartier formula on tau via horizontal division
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

namespace PulseAux

lemma fixed_hom (l : X ⟶ Y) {x : X.atPt s} (dx : D.Fixed x.val) :
    D.Fixed (l.pt _ x).val := by
  rw [← alg_val]
  exact dx.pt l.alg.hom

include ds in
lemma fixed_vec (U : X.UVE) (x : X'.atPt s) (w : Fin U.n → R)
    (dx : D.Fixed x.val) (de : D.Fixed (vc c U x + U.i _ w).val) :
    ∀ i, D (w i) = 0 := by
  have m : D.edge.comp s = thickOver s := by
    ext a
    · rfl
    · exact (Derivation.fixed_sp _).mp ds a
  have nx : X'.mapPt _ m x = X'.mapPt (algebraMap R R[ε]) rfl x := pt.ext dx
  have ne : U.E.mapPt _ m (vc c U x + U.i _ w) =
      U.E.mapPt (algebraMap R R[ε]) rfl (vc c U x + U.i _ w) := pt.ext de
  rw [map_add, map_add, move_vc, move_vc, nx, U.mapPt_i, U.mapPt_i] at ne
  exact fun i => congrArg TrivSqZeroExt.snd (congrFun (U.inj _ (add_left_cancel ne)) i)

lemma lift_division [IsLocalRing R] [IsLocallyNoetherian (Sp k)] [DualTheory]
    (U : X.UVE) (e : U.E.atPt s) (de : D.Fixed e.val) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (φ : R →+* S) (E : ADer S),
      Function.Injective φ ∧ (∀ a, E (φ a) = φ (D a)) ∧
      ∃ (x : X'.atPt (φ.comp s)) (w : Fin U.n → S),
        E.Fixed x.val ∧ U.E.mapPt φ rfl e = vc c U x + U.i _ w := by
  have := U.abVar.smooth
  let m := c.fr ≫ c.versch
  have im : Isogeny m := by
    rw [show m = p • 𝟙 X by unfold m; rw [c.fr_comp_versch, pow_one]]
    exact DualTheory.mul U.abVar p (Fact.out (p := p.Prime)).ne_zero
  have := im.flat
  have := im.surj
  obtain ⟨S,_,_,φ,E,inj,lift,y,dy,Y⟩ :=
    horizontal D m.alg.hom _ (fixed_hom U.p de)
  let z : X.atPt (φ.comp s) := ⟨y, by
    rw [← m.alg.over, Scheme.pt.pt_comp, Y]
    simp [Scheme.pt.pt_map]⟩
  have e₁ : U.p.pt _ (vc c U (c.fr.pt _ z)) = U.p.pt _ (U.E.mapPt φ rfl e) := by
    rw [p_vc, Hom.pt_mapPt]
    change m.pt _ z = _
    exact pt.ext ((alg_val m z).symm.trans Y)
  obtain ⟨w,hw⟩ := U.exists_add_i e₁
  exact ⟨S,_,‹_›,φ,E,inj,lift,_,w,fixed_hom c.fr (x := z) dy,hw⟩

lemma iter_dot {ι : Type} [Fintype ι] (w : ι → R) (dw : ∀ i, D (w i) = 0)
    (n : ℕ) (v : ι → R) :
    w ⬝ᵥ (D^[n] ∘ v) = D^[n] (w ⬝ᵥ v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ← ih]
    simp [dotProduct, D.leibniz, dw]

end PulseAux

namespace LieNote

open PulseAux

open OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal (AS)

variable {B : Biext X Y} {U : X.UVE} (n : LieNote B U)
  (A : PulseAux.Adjunction p B)

variable [IsLocallyNoetherian (Sp k)] [RigidTheory] [AS]

include f A in
private lemma pair_dlog (y : Y.atPt s) (w : Fin U.n → R) (dw : ∀ i, D (w i) = 0) :
    n.pair w (Y.dlogD _ _ (ds.frobIter p h) y) =
      n.pair w (Y.dlogD _ D ds y) ^ p -
        n.pair (U.pc p h s (U.i _ w)) (Y.tanMapPt _ f (Y.dlogD _ D ds y)) +
        D^[p-1] (n.pair w (Y.dlogD _ D ds y)) := by
  rw [pair, n.basis.dlogD_formula, dotProduct_add, iter_dot _ dw, n.power f A,
      n.pc_vec f A.c A.d A.fv, ← n.move_pair _ f, fro_apply, sub_sub_cancel]
  rfl

variable [IsLocalRing R]

private lemma cartier_aux
    (e : U.E.atPt s) (de : D.Fixed e.val)
    (y : Y.atPt s) (a : Ink R)
    (x : A.X'.atPt s) (w : Fin U.n → R) (dx : D.Fixed x.val)
    (eqe : e = vc A.c U x + U.i _ w) :
    n.tau (ds.frobIter p h) e y a - D^[p-1] (n.tau ds e y a) - n.tau ds e y a ^ p =
      n.pair (U.pc p h s e) (Y.tanMapPt _ f (Y.dlogD _ D ds y)) := by
  subst e
  rw [tau_add_vec, tau_add_vec, n.tau_vc ds A.c A.d A.vf x dx,
      n.tau_vc _ A.c A.d A.vf x (dx.frobIter p h), dlog_prime,
      n.pair_dlog ds f A y w (fixed_vec ds A.c U x w dx de),
      iterate_map_sub, map_add, pc_vc, zero_add]
  have sub (a b : R) : (a-b)^p = a^p - b^p := by
    rw [← fro_apply p h, map_sub, fro_apply, fro_apply]
  rw [sub]
  abel

include A in
lemma cartier [DualTheory] (e : U.E.atPt s) (de : D.Fixed e.val)
    (y : Y.atPt s) (a : Ink R) :
    n.tau (ds.frobIter p h) e y a - D^[p-1] (n.tau ds e y a) - n.tau ds e y a ^ p =
      n.pair (U.pc p h s e) (Y.tanMapPt _ f (Y.dlogD _ D ds y)) := by
  obtain ⟨S,_,_,φ,E,inj,lift,x,w,dx,eqe⟩ := lift_division A.c U e de
  have hs : E.Fixed (Sp.pt (φ.comp s)) := by
    rw [← Sp.pt_map]
    exact ds.map φ lift
  have de' : E.Fixed (U.E.mapPt φ rfl e).val := de.map φ lift
  have dp := fixed_hom U.p de
  have h' := fro_char φ h
  have lift' := D.frobIter_map h E h' φ lift
  have iter (r : R) : φ (D^[p-1] r) = E^[p-1] (φ r) :=
    Function.Semiconj.iterate_right (fun a => (lift a).symm) _ _
  have f' := fro_over p φ f
  apply inj
  rw [map_sub, map_sub, iter, map_pow, ← n.tau_move ds hs φ rfl lift e dp,
      ← n.tau_move _ (hs.frobIter p h') φ rfl lift' e (dp.frobIter p h),
      n.move_pair φ rfl, ← U.pc_natural p h φ rfl,
      ← fro_tan_move f f' φ rfl rfl, ← dlogD_move ds hs φ lift rfl]
  exact n.cartier_aux hs f' A _ de' _ _ x w dx eqe

end LieNote

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
