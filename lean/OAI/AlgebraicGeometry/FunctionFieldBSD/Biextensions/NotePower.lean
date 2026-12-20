module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Tau
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.ASSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.DerScale
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.LocalIntegrator

/-!
# Recovering restricted power by testing against pc-zero vectors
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

/-- Package both adjunctions using a pullback model. -/
structure Adjunction (p : ℕ) [Fact p.Prime] (B : Biext X Y) where
  q : (p : Γ(Sp k, ⊤)) = 0
  X' : AGp (Sp k)
  Y' : AGp (Sp k)
  c : Cart ((Sp k).iterateFrobenius p q 1) X' X
  d : Cart ((Sp k).iterateFrobenius p q 1) Y' Y
  fv : SBend B (B.base c d) c.fr d.versch
  vf : SBend (B.base c d) B c.versch d.fr

lemma dlog_prime (a : Ink R) :
    Ink.dlog (D.frobIter p h) a = Ink.dlog D a ^ p + D^[p-1] (Ink.dlog D a) :=
  D.iterate_prime_unit h (Ink.un a)

lemma fixed_cp {Z : Scheme.{0}} (x : Z.pt R)
    (φ : R →+* S) (zero : ∀ a, D' (φ a) = 0) :
    D'.Fixed (x.map φ) :=
  (Derivation.fixed_zero x).map φ (by simp [zero])

end PulseAux

namespace LieNote

open PulseAux

open OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal (AS)

variable {B : Biext X Y} {U : X.UVE} (n : LieNote B U)
  (A : PulseAux.Adjunction p B)

variable [IsLocallyNoetherian (Sp k)] [RigidTheory]

private lemma test_dlog [IsLocalRing R] (w : Fin U.n → R) (x : A.X'.atPt s)
    (e : vc A.c U x = U.i _ w) (dx : D.Fixed x.val) (y : Y.atPt s) :
    Ink.dlog D (A.vf.val x y) = n.pair w (Y.dlogD _ D ds y) := by
  apply sub_eq_zero.mp
  rw [← n.tau_vec, ← e, n.tau_vc ds A.c A.d A.vf x dx, sub_self, dlog_zero]

variable [AS]

include A in
private lemma test_power [IsLocalRing R] (w : Fin U.n → R)
    (hw : U.pc p h s (U.i _ w) = 0) (v : Y.TanAt s) :
    n.pair w (Y.rpower p h _ v) = n.pair w v ^ p := by
  have F : (fro p h).comp s = _ := rfl
  obtain ⟨x,e⟩ := (AS.exact_pc U p h F _).mp hw
  obtain ⟨x,rfl⟩ := (A.c.pt (gix A.q F)).surjective x
  have e' : vc A.c U x = U.i _ w := (vc_eq F A.c U x).trans e
  obtain ⟨S,_,_,φ,D,inj,zero,lift⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.local_integrate p h v
  obtain ⟨ds,y,_,v₁,v₂⟩ := lift _ (spu rfl)
  change Y.dlogD _ _ _ y = Y.tanMapPt φ rfl _ at v₁ v₂
  let x' := A.X'.mapPt φ rfl x
  have m : vc A.c U x' = U.i _ (φ ∘ w) := by
    rw [← move_vc, e', U.mapPt_i]
    rfl
  have dx : D.Fixed x'.val := fixed_cp x.val φ zero
  apply inj
  rw [map_pow, n.move_pair φ rfl, ← v₂,
      ← n.test_dlog _ A _ x' m (dx.frobIter _ _) y, dlog_prime,
      n.test_dlog ds A _ x' m dx y, v₁, ← n.move_pair]
  have hp : p - 1 = (p - 2) + 1 := by
    have := (Fact.out (p := p.Prime)).two_le
    omega
  rw [hp, Function.iterate_succ_apply, zero, iterate_map_zero, add_zero]

omit [IsLocallyNoetherian (Sp k)] [RigidTheory] [AS] in
lemma fro_tan_move (φ : R →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') (v : Y.TanAt s) :
    Y.tanMapPt _ f' (Y.tanMapPt φ hs v) = Y.tanMapPt φ ht (Y.tanMapPt _ f v) := by
  rw [tanMapPt_tanMapPt, tanMapPt_tanMapPt]
  exact tanMapPt_congr (fro_comp p h φ) _

include n A in
lemma power (v : Y.TanAt s) :
    Y.rpower p h _ v = (HomOver.versch Y p h f).tanPt (Y.tanMapPt _ f v) := by
  apply sub_eq_zero.mp
  apply (n.basis.coord s).injective
  rw [map_zero]
  apply AS.totality U p h s
  intro S _ _ φ w hw
  have e := fro_over p φ f
  let u := Y.tanMapPt φ rfl v
  have H : Y.rpower p (fro_char φ h) _ u = Y.tanMapPt φ rfl (Y.rpower p h _ v) :=
    rpower_map h _ _ _ v
  rw [← n.basis.naturality φ rfl]
  change w ⬝ᵥ n.basis.coord _ (Y.tanMapPt φ rfl _) = _
  rw [map_sub, ← H, ← Vmove f e φ rfl rfl, ← fro_tan_move f e φ rfl rfl, map_sub,
      dotProduct_sub, ← pair, ← pair]
  rw [n.test_power A w hw, ← fro_apply _ (fro_char φ h), n.move_pair _ e,
      ← n.pc_vec e A.c A.d A.fv, hw, pair, zero_dotProduct]

end LieNote

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
