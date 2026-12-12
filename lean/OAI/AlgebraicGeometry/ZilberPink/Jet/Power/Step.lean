module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Indices
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.OrbitSpan
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Transversality

/-!
# One power step
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace PowerFrame
open Availability

section
variable {T I J : Type} (e : T ≃ (I ⊕ Unit) × J)

def pack {R : Type} [CommRing R] (x : I → R) (y : J → R) : T → R :=
  vecTensor (Sum.elim x 1) y ∘ e

lemma pack_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x y) :
    f ∘ pack e x y = pack e (f ∘ x) (f ∘ y) := by
  ext i
  simp only [pack,Function.comp_apply,vecTensor_apply,map_mul]
  cases (e i).1 <;> simp

variable [Fintype T] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

lemma pack_action [DecidableEq T] {R : Type} [CommRing R]
    (g : GL I R) (h : GL J R) (x y) :
    (glReindex e.symm (glTens (glSum (g,1),h))).val *ᵥ pack e x y =
      pack e (g.val *ᵥ x) (h.val *ᵥ y) := by
  rw [pack,glReindex_val,reindex_apply,Equiv.symm_symm,
    submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,
    glTens_val,kronecker_mulVec_vecTensor,glSum_val,fromBlocks_mulVec_sumElim_diag,
    Units.val_one,one_mulVec]
  rfl

lemma pack_flat {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (A : Matrix I I K) (B : Matrix J J K)
    {x y} (a : cov D A x = 0) (b : cov D B y = 0) :
    cov D ((Period.cross (fromBlocks A 0 0 0) B).submatrix e e) (pack e x y) = 0 := by
  have l : Sum.elim (0 : I → K) (cov D 0 (1 : Unit → K)) = 0 := by
    ext (i|i) <;> simp [cov_apply]
  rw [pack,cov_through,FlagGeneration.cov_vecTensor,cov_sum,a,b,l]
  simp

end

def Shot {n : Type} [Fintype n] [DecidableEq n] (e : TensorExpr) (v : e.idx n → ℤ)
    (r : ℕ) (s : TensorExpr) (w : s.idx n → ℤ) : Prop :=
  s = power e r ∧ HEq w (beam e v r)

abbrev ShotAt [M : World] [Arith M] {X : InternalSystem}
    (e) (v : Z X e) (r : ★ ℕ) (s) (w : Z X s) :=
  ☆(Shot e v r s w)

abbrev Stack [M : World] (X : InternalSystem) (e s : ★ TensorExpr) :=
  (IxOf X e ⊕ Unit) × IxOf X s

lemma step : ∀ᵂ M, ∀ [IndexWorld M] {X : InternalSystem} {e v r s} {w : Z X s},
    ShotAt e v r s w →
    ∃ (t : ★ TensorExpr) (p : Z X t) (m : Mirror (IxOf X t) (Stack X e s)),
      ShotAt e v (r+1) t p ∧
      ☆(Tag X.X.n ((e.plus .one).tens s) t ⬡(m.inside)) ∧
      asVec ℤ _ p = pack m.eqv (asVec ℤ (IxOf X e) v) (asVec ℤ (IxOf X s) w) := by
  eventually M =>
  intro _ X e v r s w h
  obtain ⟨t,p,b,shot,tag,vec⟩ :
      ∃ (t : ★ TensorExpr) (p : Z X t) (b : iEquiv (IxOf X t) (Stack X e s)),
        ShotAt e v (r+1) t p ∧
        ☆(Tag X.X.n ((e.plus .one).tens s) t b) ∧ ☆(p = pack b v w) := by
    transfer [h]
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨power e (r+1),beam e v (r+1),_,⟨rfl,HEq.rfl⟩,.hit,beam_succ ..⟩
  obtain ⟨m,rfl⟩ := ‡mirrored _ _ b
  refine ⟨t,p,m,shot,tag,?_⟩
  unfold pack
  lin_transfer [vec]
  exact id

lemma shot_stock : ∀ᵂ M, ∀ {X : InternalSystem} {e v r s} {w : Z X s},
    ShotAt e v r s w → FinStock e → Standard r → FinStock s := by
  eventually M =>
  intro X e v r s w h a b
  refine (((((a.add standard_one).add standard_one).add standard_one).mul b).add
    standard_one).of_le ?_
  transfer [h]
  rw [h.1,power,MumfordTate.stock_tensorPowerExpr,Period.stock,Period.stock]

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
