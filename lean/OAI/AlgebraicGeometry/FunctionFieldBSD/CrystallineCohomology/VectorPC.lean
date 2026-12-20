module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.PC
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Box
/-!
# Vector kernel of pc
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.VectorKernel

namespace OAI.NumberTheory.Transcendence.AGp.UVE

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {A : AGp (Sp k)} (U : A.UVE)
  (p : ℕ) [Fact p.Prime] (h : (p : R) = 0) (s : k →+* R)

/-- Matrix of the vector part of mapOver(Frobenius). -/
def vecFr (i j : Fin U.n) : R :=
  U.onVecOver U (HomOver.fr A p h (s := s) rfl) (.id R) (Pi.single j 1) i

lemma pc_i_bc (φ : R →+* S) (v : Fin U.n → S) (i : Fin U.n) :
    U.pc p (fro_char φ h) (φ.comp s) (U.i _ v) i =
      v i ^ p - ∑ j, φ (U.vecFr p h s i j) * v j := by
  rw [pc_i _ _ _ (fro_over p φ (h := h) rfl)]
  rw [← HomOver.fr_bc (s := s) (h := h) rfl φ rfl rfl, onVecOver_bc, RingHom.id_comp,
      Pi.sub_apply, Function.comp_apply, fro_apply]
  let f := HomOver.fr A p h (s := s) rfl
  have e (j) : φ (U.vecFr p h s i j) =
      U.onVecOver U f φ (Pi.single j 1) i := by
    have h := congrFun (U.onVecOver_nat U f φ (RingHom.comp_id _) (Pi.single j 1)) i
    rw [show (fun b => φ ((Pi.single j 1 : Fin U.n → R) b)) = Pi.single j 1 by
      funext b; simp only [Pi.single_apply]; split <;> simp] at h
    exact h.symm
  have eq : (∑ j, v j • (Pi.single j 1 : Fin U.n → S)) = v := by
    ext
    simp [Pi.single_apply]
  have eq' := congrFun (congrArg (U.onVecOver U f φ) eq) i
  simp only [map_sum,map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at eq'
  congr 1
  rw [← eq']
  exact Finset.sum_congr rfl fun _ _ => by rw [e,mul_comm]

lemma pc_i_eq_zero_iff [Algebra R S] (v : Fin U.n → S) :
    U.pc p (fro_char (algebraMap R S) h) ((algebraMap R S).comp s) (U.i _ v) = 0 ↔
      Solves p (U.vecFr p h s) v := by
  rw [funext_iff]
  simp [U.pc_i_bc p h s, Solves, Algebra.smul_def, sub_eq_zero]

private lemma detect {g : S}
    (h : ∀ {T : Type} [CommRing T] [IsLocalRing T] (φ : S →+* T), φ g = 0) :
    g = 0 :=
  Module.eq_of_localization_maximal _ (fun P _ => Algebra.linearMap S (Localization.AtPrime P))
    g 0 (fun P _ => by
      rw [map_zero]
      exact h (T := Localization.AtPrime P) (algebraMap _ _))

lemma totality (v : Fin U.n → R)
    (hv : ∀ {S : Type} [CommRing S] [IsLocalRing S]
      (φ : R →+* S) (w : Fin U.n → S),
      U.pc p (fro_char φ h) (φ.comp s) (U.i _ w) = 0 →
      dotProduct w (φ ∘ v) = 0) :
    v = 0 := by
  let a := U.vecFr p h s
  let w := x p a
  let ρ := algebraMap R (AlgebraK p a)
  have hw : U.pc p (fro_char ρ h) (ρ.comp s) (U.i _ w) = 0 :=
    (U.pc_i_eq_zero_iff p h s w).mpr (solves_x _)
  have e : dotProduct w (ρ ∘ v) = 0 := by
    apply detect
    intro T _ _ i
    rw [RingHom.map_dotProduct]
    refine hv (S := T) (i.comp ρ) (i ∘ w) ?_
    have he := U.pc_natural p (fro_char ρ h) (s := ρ.comp s) i
      (RingHom.comp_assoc ..).symm (U.i _ w)
    rw [hw, UVBase.mapPt_i] at he
    exact he.trans (funext fun _ => map_zero i)
  have hp := (Fact.out (p := p.Prime)).one_lt
  apply funext
  apply (Fintype.linearIndependent_iff.mp (independent_x hp a)) v
  rw [dotProduct_comm] at e
  exact (Finset.sum_congr rfl fun i _ => Algebra.smul_def (v i) (w i)).trans e

end OAI.NumberTheory.Transcendence.AGp.UVE
