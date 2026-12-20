module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.QSquare
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBLog

/-!
# The pointwise syntomic square modulo p

Formulas and structure in Verschiebung-adapted coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Syn Function
open scoped Matrix

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}
  {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}
  (c : Package m) (X : Probe p π)

namespace Probe
variable {I : Type}

def ν : (I → X.T) →+ (I → X.S) := X.ρ.toAddMonoidHom.compLeft I

lemma ν_apply (x : I → X.T) : X.ν x = X.ρ ∘ x := rfl

lemma ν_surj : Surjective (X.ν (I := I)) :=
  X.reduction.surjective.comp_left

lemma exact_ν : Exact (fun x : I → X.T => p • x) X.ν := by
  intro x
  simp only [ν_apply, funext_iff, comp_apply, Pi.zero_apply, X.reduction.eq_zero,
    Set.mem_range, nsmul_eq_mul]
  exact (forall_congr' fun _ => exists_congr fun _ => eq_comm).trans Classical.skolem

lemma injective_p : Injective (fun x : I → X.T => p • x) := by
  intro x y eq
  ext i
  apply X.good.regular.left
  simpa only [Pi.smul_apply, nsmul_eq_mul] using congrFun eq i

lemma ν_mulVec [Fintype I] (M : Matrix I I X.T) (x) :
    X.ν (M *ᵥ x) = M.map X.ρ *ᵥ X.ν x :=
  funext (X.ρ.map_mulVec M x)

variable [Fact p.Prime]

abbrev f := fro p X.kill
abbrev r' := X.f.comp X.r

lemma ν_σ (x : I → X.T) : X.ν (X.σ ∘ x) = X.f ∘ X.ν x :=
  funext fun _ => (X.frob.π X.ρ X.kill _).trans (fro_apply ..).symm

end Probe

namespace Package

abbrev red₁ := c.red _ _ X.comm
def d₁ := X.ν.comp (c.d X.s X.σ)
def θ₁ := X.ν.comp (c.θ X.s X.δ)
def B := ((c.P X.s X.σ).map X.ρ).mulVecLin

lemma B_bijective : Bijective (c.B X) := by
  have u := ((c.locLaw X).P_unit X.frob).map X.ρ.mapMatrix
  exact ⟨Matrix.mulVec_injective_of_isUnit u, Matrix.mulVec_surjective_iff_isUnit.mpr u⟩

def H : (Fin U.n → X.S) →ₗ[X.S] (m.Idx → X.S) :=
  (c.B X).comp ({
    toFun y := Sum.elim y 0
    map_add' _ _ := funext fun | .inl _ => rfl | .inr _ => (zero_add _).symm
    map_smul' _ _ := funext fun | .inl _ => rfl | .inr _ => (mul_zero _).symm
  } : (Fin U.n → X.S) →ₗ[X.S] (m.Idx → X.S))

lemma H_apply (y) : c.H X y = c.B X (Sum.elim y 0) := rfl

lemma H_injective : Injective (c.H X) := by
  intro x y eq
  rw [H_apply, H_apply] at eq
  exact funext fun i => congrFun ((c.B_bijective X).injective eq) (.inl i)

def F : Module.End X.S (m.Idx → X.S) :=
  (c.H X).comp ({
    toFun y := y ∘ Sum.inl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  } : (m.Idx → X.S) →ₗ[X.S] (Fin U.n → X.S))

lemma F_apply (y) : c.F X y = c.H X (y ∘ Sum.inl) := rfl

variable [Fact p.Prime]

def ψ : (m.Idx → X.S) →+ (m.Idx → X.S) :=
  .id _ - (c.F X).toAddMonoidHom.comp (X.f.toAddMonoidHom.compLeft _)

lemma ψ_apply (y) : c.ψ X y = y - c.F X (X.f ∘ y) := rfl

lemma ν_botHom (x) : X.ν (c.botHom X x) = c.ψ X (X.ν x) := by
  have e (y : m.Idx → X.S) : E p *ᵥ y = Sum.elim (y ∘ Sum.inl) 0 := by
    ext i; cases i <;> simp [X.kill]
  rw [botHom_apply, map_sub, QCData.V, ← Matrix.mulVec_mulVec, X.ν_mulVec, X.ν_mulVec,
    X.ν_σ, map_E, e]
  rfl

omit [Fact p.Prime] in
private lemma ν_D {n : ℕ} (v : Fin n ⊕ Fin n → X.T) (hv : X.ν v ∘ Sum.inr = 0) :
    X.ν (D p *ᵥ v) = 0 := by
  rw [X.ν_mulVec, map_D]
  ext i
  cases i with
  | inl => simp [X.kill]
  | inr i => rw [D_mulVec_inr]; exact congrFun hv i

lemma d₁_ins (v : m.Idx → X.T) (hv : X.ν v ∘ Sum.inr = 0) :
    c.d₁ X (c.ins X.s v) = -c.B X (X.f ∘ X.ν v) := by
  rw [d₁, AddMonoidHom.comp_apply, (c.locLaw X).d_ins X.frob, map_sub, ν_D X v hv,
    zero_sub, X.ν_mulVec, X.ν_σ]
  rfl

abbrev til := U.vtil p X.kill (show X.f.comp X.r = X.r' from rfl)
abbrev J := (AGp.HomOver.versch A p X.kill (show X.f.comp X.r = X.r' from rfl)).tanPt

lemma fst_H (w : A.TanAt X.r') :
    c.H X (c.aBasis.coord _ w) ∘ Sum.inl = c.aBasis.coord _ (J X w) :=
  (c.modLaw X.good X.reduction X.comm rfl X.frob).fst_P w

lemma d₁_right (q y) (eq : c.d₁ X q = c.B X y) :
    y ∘ Sum.inr = - U.pc p X.kill X.r (c.red₁ X q) :=
  (c.modLaw X.good X.reduction X.comm rfl X.frob).d_pc q y eq

variable {t : X.S} (h : PB p t)
  (comm : ∀ a, X.ρ (X.δ a) = h.δ (X.ρ a))

include comm in
lemma θ₁_til (q) (a : A.atPt X.r') (eq : c.red₁ X q = til X a) :
    c.θ₁ X q = c.H X (h.dlog c.aBasis (s := X.r) rfl a) :=
  (c.modLaw X.good X.reduction X.comm rfl X.frob).θ_vtil _ _ X.rel comm (h.fixed rfl) q a eq

def nab : (m.Idx → X.S) →+ (m.Idx → X.S) :=
  h.δ.toLinearMap.toAddMonoidHom.compLeft _ +
    ((c.G X.s X.δ).map X.ρ).mulVecLin.toAddMonoidHom

lemma nab_apply (y) :
    c.nab X h y = h.δ ∘ y + (c.G X.s X.δ).map X.ρ *ᵥ y := rfl

lemma nab_smul (a) (y) : c.nab X h (a • y) = h.δ a • y + a • c.nab X h y := by
  rw [nab_apply, Matrix.mulVec_smul, nab_apply, smul_add, ← add_assoc]
  congr 1
  ext i
  simp [mul_comm, add_comm]

include comm

lemma ν_nabla (x) :
    X.ν (c.nabla X.s X.δ x) = c.nab X h (X.ν x) := by
  rw [nab_apply, QCData.nabla, map_add, X.ν_mulVec]
  congr 1
  exact funext fun _ => comm _

lemma nab_d₁ (q) : c.nab X h (c.d₁ X q) = c.ψ X (c.θ₁ X q) := by
  rw [d₁, θ₁, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← ν_nabla c X h comm,
    ← ν_botHom, botHom_apply, (c.locLaw X).nabla_d _ X.frob X.rel]

lemma H_image (y : Fin U.n → X.S) (hy : ∀ i, h.δ (y i) = 0) :
    ∃ q, c.d₁ X q = c.H X y ∧ c.θ₁ X q = 0 := by
  obtain ⟨v,hv⟩ := X.ν_surj (Sum.elim (h.π ∘ y) (0 : Fin U.n → X.S))
  have hr : X.ν v ∘ Sum.inr = 0 := by rw [hv]; rfl
  have hf : X.f ∘ X.ν v = Sum.elim y 0 := by
    rw [hv]
    ext i
    cases i with
    | inl i => exact (fro_apply ..).trans (h.π_of_δ_eq_zero (hy i))
    | inr => exact map_zero _
  refine ⟨-c.ins X.s v, ?_, ?_⟩
  · rw [map_neg, d₁_ins c X v hr, neg_neg, hf, H_apply]
  · rw [map_neg, θ₁, AddMonoidHom.comp_apply, (c.locLaw X).θ_ins,
      ν_nabla c X h comm, ν_D X v hr, map_zero, neg_zero]

lemma nab_H (y) : c.nab X h (c.H X y) = c.H X (h.δ ∘ y) := by
  let e := Pi.basisFun X.S (Fin U.n)
  have fixed (i) : c.nab X h (c.H X (e i)) = 0 := by
    obtain ⟨q,hd,hθ⟩ := c.H_image X h comm (e i) (by
      intro j; simp [e, Pi.single_apply]; split <;> simp)
    rw [← hd, nab_d₁ c X h comm, hθ, map_zero]
  have expn (y) : c.H X y = ∑ i, y i • c.H X (e i) := by
    simpa [e] using congrArg (c.H X) (e.sum_repr y).symm
  rw [expn y, expn (h.δ ∘ y), map_sum]
  simp [nab_smul, fixed]

end Package
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
