module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Plucker

/-!
# Conjugation of models
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Matrix Function
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
  {ι κ : Type} [Fintype ι] [Fintype κ] {P : Matrix κ ι R} {Q : Matrix ι κ R}
  {L : Type} [Fintype L]

/-- Plücker identity verified on the readings extends to observations in their span.
Augment each reading with the corresponding row of solution values. -/
private theorem spreadCredit [DecidableEq L] {U : Type} {D : Screen R U}
    {z : L → U → R} {h} (hz : D.Credit z h)
    (A : Matrix L (D.Col ⊕ L) R)
    (hA : ∀ i, A i ∈ Submodule.span R
      (Set.range (fun u => Sum.elim (D.read u) (fun j => z j u)))) :
    (A.submatrix id Sum.inr).det = h * D.mark (A.submatrix id Sum.inl) := by
  classical
  have proj {ι β : Type} (B : Matrix L ι R) (i : L) (x : ι → R) (f : β → ι) :
      (B.updateRow i x).submatrix id f =
        (B.submatrix id f).updateRow i (x ∘ f) := by
    ext j
    by_cases e : j = i <;> simp [e]
  apply sub_eq_zero.mp
  apply (Submodule.mem_bot R).mp
  refine spreadRows A _ (fun B =>
    (B.submatrix id Sum.inr).det - h * D.mark (B.submatrix id Sum.inl))
    ⊥ ?_ ?_ ?_ hA

  · intro B i x y
    simp only [proj,Screen.mark,stacked_updateRow,Pi.add_comp,turn_updateRow_add,
      det_updateRow_add]
    ring
  · intro B i r x
    simp only [proj,Screen.mark,stacked_updateRow,Pi.smul_comp,turn_updateRow_smul,
      det_updateRow_smul]
    ring
  · intro B hB
    choose u hu using hB
    have : B = of (fun i => Sum.elim (D.read (u i)) (fun j => z j (u i))) :=
      ext fun i a => congrFun (hu i).symm a
    rw [this, Submodule.mem_bot, sub_eq_zero]
    exact (wedge_def z u).symm.trans (hz u)

/-- New readings in a different basis. -/
private def obs (P : Matrix κ ι R) (D : Screen R (Γ × ι)) :
    Matrix (Γ × κ) D.Col R :=
  of fun u => (P * D.read.submatrix (Prod.mk u.1) id) u.2

omit [Fintype κ] in
private theorem say (D : Screen R (Γ × ι)) (x : D.Col → M) (g : Γ) :
    curry (act (obs P D) x) g = act P (curry (act D.read x) g) :=
  mul_act P (D.read.submatrix (Prod.mk g) id) x

variable [DecidableEq ι]

@[instance_reducible]
private def shift (qp : Q * P = 1) (D : Screen R (Γ × ι)) : Screen R (Γ × κ) where
  Row := D.Row
  Col := D.Col
  D := D.D
  read := obs P D
  detect := by
    intro M _ _ x hx hy
    refine D.detect x hx ?_
    have key (g) : curry (act D.read x) g = 0 := by
      rw [← one_act (R := R) (curry (act D.read x) g), ← qp, mul_act, ← say, hy]
      exact act_zero _
    exact funext fun u => congrFun (key u.1) u.2

private theorem pull (qp : Q * P = 1) {D : Screen R (Γ × ι)}
    {z : L → Γ × ι → R} {h}
    (hz : (shift qp D).Credit (fun i u => (P *ᵥ curry (z i) u.1) u.2) h) :
    D.Credit z h := by
  classical
  intro u
  let A : Matrix L (D.Col ⊕ L) R :=
    of fun i => Sum.elim (D.read (u i)) (fun j => z j (u i))
  rw [wedge_def]
  refine spreadCredit hz A (fun i => ?_)
  let aug (v : Γ × κ) : D.Col ⊕ L → R :=
    Sum.elim (obs P D v) (fun j => (P *ᵥ curry (z j) v.1) v.2)
  have : ∑ k, Q (u i).2 k • aug ((u i).1,k) = A i := by
    ext c
    rw [Finset.sum_apply]
    cases c with
    | inl a =>
      change (Q * (P * D.read.submatrix (Prod.mk (u i).1) id)) (u i).2 a = _
      rw [← Matrix.mul_assoc,qp,Matrix.one_mul]
      rfl

    | inr j =>
      change (Q *ᵥ P *ᵥ curry (z j) (u i).1) (u i).2 = _
      rw [mulVec_mulVec,qp,one_mulVec]
      rfl
  rw [← this]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨((u i).1,k),rfl⟩)

variable [DecidableEq κ] {S : Finset Nat.Primes} {ρ : RepMat Γ ι R} {σ : RepMat Γ κ R}

public theorem Relative.wrap [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul R M] {z : Γ → ι → M} (hz : Relative S ρ z)
    (conj : ∀ g, P * ρ g = σ g * P) :
    Relative S σ (fun g => act P (z g)) where
  law g h := by dsimp only; rw [hz.law,act_add,← mul_act,conj,mul_act]
  continuous := continuous_pi fun _ => continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hz.continuous).const_smul _
  quiet q hq g hg := by dsimp only; rw [hz.quiet q hq g hg,act_zero]
  arch := by rw [hz.arch,act_zero]

private theorem Model.shifted {D : Screen R (Γ × ι)}
    (d : Model S ρ D)
    (card : Fintype.card ι = Fintype.card κ)
    (conj : ∀ g, P * ρ g = σ g * P)
    (qp : Q * P = 1) (pq : P * Q = 1) :
    Model S σ (shift qp D) where
  size := by rw [← card]; exact d.size
  finite {M} _ _ _ z := by
    let : TopologicalSpace M := ⊥
    have : DiscreteTopology M := ⟨rfl⟩
    have : ContinuousConstSMul R M := ⟨fun _ => continuous_of_discreteTopology⟩
    rw [smallRel_iff]
    constructor
    · rintro ⟨x,hx,he⟩
      have : Relative S ρ (curry (act D.read x)) :=
        (d.finite _).mp (D.accepts_read hx)
      have eq : z = fun g => act P (curry (act D.read x) g) := by
        funext g
        exact (congrArg (fun w => curry w g) he.symm).trans (say D x g)
      rw [eq]
      exact this.wrap conj
    · intro hz
      have inv (g) : Q * σ g = ρ g * Q := by
        calc
          _ = Q * (σ g * P) * Q := by rw [Matrix.mul_assoc, Matrix.mul_assoc,pq,Matrix.mul_one]
          _ = _ := by rw [← conj,← Matrix.mul_assoc Q,qp,Matrix.one_mul]
      obtain ⟨x,hx,he⟩ := (d.finite _).mpr (hz.wrap inv)
      refine ⟨x,hx,funext fun u => congrFun (show curry (act (obs P D) x) u.1 = z u.1 from ?_) u.2⟩
      rw [say,he,curry_uncurry]
      rw [← mul_act,pq,one_act]

/-- Change of coordinates, with descent of Plücker identity. -/
public theorem Model.rewire {D : Screen R (Γ × ι)}
    (d : Model S ρ D) (f : R ≃+* R)
    (card : Fintype.card ι = Fintype.card κ)
    (conj : ∀ g, P * (ρ g).map f = σ g * P)
    (qp : Q * P = 1) (pq : P * Q = 1) (L : Type) [Fintype L] :
    ∃ Δ, Model S σ Δ ∧
      ∀ (z : L → Γ × ι → R) (z' : L → Γ × κ → R) (h : R),
        (∀ l g, P *ᵥ (f ∘ curry (z l) g) = curry (z' l) g) →
        Δ.Credit z' h → D.Credit z (f.symm h) := by
  refine ⟨_,(d.map f.toRingHom).shifted card conj qp pq,fun z z' h he hz => ?_⟩
  have : (D.map f.toRingHom).Credit (fun i => f.toRingHom ∘ z i) h := by
    apply pull qp
    convert hz using 1
    funext i u
    exact congrFun (he i u.1) u.2
  intro u
  apply show Injective f.toRingHom from f.injective
  rw [map_mul, ← wedge_map, ← Screen.psi_map]
  exact (this u).trans (congrArg (· * _) (f.apply_symm_apply _).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
