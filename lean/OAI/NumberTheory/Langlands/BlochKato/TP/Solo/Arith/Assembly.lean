module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Supply
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith.Common
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith.Loci
import OAI.NumberTheory.Langlands.BlochKato.TP.PortPlate
import OAI.NumberTheory.Langlands.BlochKato.TP.Wind.TracePrinciple
import OAI.NumberTheory.Langlands.BlochKato.TP.Wind.HitLemmas

/-!
# Solo construction at the enlarged coefficient field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

namespace Arith

open FRep _root_.Matrix Module _root_.NumberField Ports Wind Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {p : ℕ} [Fact p.Prime] {H : HilbRep (TimeGroup K)}

section Model

variable {J D : Type} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]

private lemma via_blocks {F : Type} [Field F] [Algebra ℚ_[p] F]
    (ρ : AbsGal ℚ →* Matrix (D × J) (D × J) ℤ_[p])
    (B : AbsGal ℚ →* Matrix D D F) (b : Basis J ℚ_[p] F)
    [FiniteDimensional ℚ_[p] F]
    (hb : ∀ g, (ρ g).map (algebraMap ℤ_[p] ℚ_[p]) = blocks b (B g)) :
    ((ofMatrix B).restrictScalars ℚ_[p]).Iso (pRep ρ) := by
  let e : (D → F) ≃ₗ[ℚ_[p]] (D × J → ℚ_[p]) :=
    { toFun v i := b.equivFun (v i.1) i.2
      map_add' v w := by funext i; simp
      map_smul' c v := by funext i; simp
      invFun w d := b.equivFun.symm (fun j => w (d, j))
      left_inv v := funext fun d => b.equivFun.symm_apply_apply (v d)
      right_inv w := funext fun i =>
        congrFun (b.equivFun.apply_symm_apply (fun j => w (i.1, j))) i.2 }
  refine ⟨.mk ((ResScalar.equiv ℚ_[p] F (D → F)).trans e)
    (fun g => LinearMap.ext fun v => ?_)⟩
  change D → F at v
  change e (B g *ᵥ v) = (ρ g).map (algebraMap ℤ_[p] ℚ_[p]) *ᵥ e v
  rw [hb]
  funext i
  simp only [Matrix.mulVec, dotProduct, blocks, of_apply]
  rw [Fintype.sum_prod_type]
  change b.equivFun (∑ d, B g i.1 d * v d) i.2 = _
  rw [map_sum, Finset.sum_apply]
  symm
  exact Finset.sum_congr rfl fun d _ => congrFun
    (Algebra.leftMulMatrix_mulVec_repr b (B g i.1 d) (v d)) i.2

private lemma via_ext {F : IntermediateField ℚ_[p] (QpBar p)}
    (A : AbsGal ℚ →* Matrix D D (QpBar p))
    (B : AbsGal ℚ →* Matrix D D F)
    (hb : ∀ g i j, (B g i j).val = A g i j) :
    ((ofMatrix B).baseChange (QpBar p)).Iso (ofMatrix A) := by
  refine (baseChange_ofMatrix_iso _ _).trans ?_
  have aux B' (h : B' = A) : (ofMatrix B').Iso (ofMatrix A) := h ▸ Iso.refl _
  refine aux _ ?_
  ext
  exact hb _ _ _

end Model

open scoped ComplexConjugate
variable [LocalWDData]

variable {E S D : Type} [Field E] [NumberField E]
  [Fintype D] [DecidableEq D]
  {σ : S ≃ (E →ₐ[ℚ] QpBar p)}
  {A : S → AbsGal ℚ →* Matrix D D (QpBar p)}
  {U : S → K → Matrix D D ℂ} {m : S → ℕ}
  {bad : Finset Nat.Primes} {r : ℕ}
  {ι : QpBar p ≃+* ℂ}

variable [Fintype S] [Nonempty D] {τ : S ≃ (E →ₐ[ℚ] ℂ)}
  {V : FRep (QpBar p) (AbsGal ℚ)}

/-- Assemble both rotors at a pointed family with enough repeated arch modes. -/
lemma assemble
    (pp : PPGoal) (xp : XPGoal) (mk : MKGoal)
    (h : Family σ τ A U H m bad r) (s : S)
    (hd : Fintype.card D = V.dim)
    (hV : V.Iso (ofMatrix (A s)))
    (hm : (V.ordL ι ∅).toNat = m s)
    (ht : ∀ᶠ q in cofinite, Squadron.ActiveTrace ι V (U s) q)
    (F : IntermediateField ℚ_[p] (QpBar p)) [FiniteDimensional ℚ_[p] F]
    {n : ℕ} [NeZero n] (c : Fin n → S)
    (hF : F.toSubmodule = Submodule.span ℚ_[p] (Set.range (fun z : 𝓞 E => σ s z)))
    (hdeg : finrank ℚ_[p] F = 2 * n)
    (hc : Function.Injective c)
    (hne : ∀ i j, ∃ z, τ (c i) z ≠ conj (τ (c j) z))
    (hU : ∀ j, U (c j) = U s) :
    TwoRotors H ι V := by
  classical
  -- Broad rotor
  obtain ⟨a, ha, hba⟩ := arch_basis τ
  obtain ⟨b, hb⟩ := padic σ
  obtain ⟨R', eU, eP, plate⟩ := h.plate_given ha hb
    (fun _ hn => cyclo_facts (fun e => hn (e.symm ▸ h.pBad)))
    (tracePrinciple (ι.toRingHom.comp (algebraMap _ _)))
  -- Solo arch and local coordinates
  let α : Basis (Fin (2 * n)) ℝ (Fin n → ℂ) :=
    finBasisOfFinrankEq _ _ (by simp [finrank_pi_fintype, Nat.mul_comm])
  obtain ⟨x, hx, ex⟩ := xp τ c a α hc hne hba (project ha)
  obtain ⟨π, β, hπ, f⟩ := pp (J := Fin (2 * n)) (σ s) F hF (by simpa)
  have here g i j :
      (A s g i j, pr ℤ_[p] E * (R'.P g).submatrix (Prod.mk i) (Prod.mk j)) ∈
        closure (loci (σ s)) := by
    refine meets_locus hb s (h.integral g i j) _ ?_
    rw [← Matrix.submatrix_map, eP]
    rfl
  obtain ⟨B, Q, vB, eQ, eπ⟩ := f.as_action (A s) R'.P here
  -- Graft
  let R : Rotor K p (D × Fin (2 * n)) :=
    { X z := Real.exp (1/2 * z.1.toAdd) • Pack.mat α (fun _ => U s z.2)
      P := Q
      rate := 1/2 }
  have g : Graft R R' x (π * pr ℤ_[p] E) := by
    refine ⟨hx.split, hπ.split, ?_, eπ, mk x π hx hπ⟩
    intro z i j
    rw [plate.sound.X_time, eU, plate.rate]
    dsimp only [R]
    simp only [submatrix_smul, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    change Algebra.leftMulMatrix a (fun s => U s z.2 i j) * x =
      x * Algebra.leftMulMatrix α (fun _ => U s z.2 i j)
    rw [ex]
    simp only [Function.comp_def, hU]
  have sound := g.sound plate.rate.symm plate.sound
  have u k : R.U k = Pack.mat α (fun _ => U s k) := by simp [Rotor.U, R]
  have bright : Bright H (U s) (V.ordL ι ∅).toNat := hm.symm ▸ h.bright s
  refine ⟨D, Twin E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, n, inferInstance, U s, α, R, sound, R', bad, r,
    hd, bright, ht, u, ?_, rfl, ?_, h.pBad, ?_,
    plate.sound, plate.rate, plate.awake, plate.unram, plate.winds, x, _, g⟩
  · exact ⟨F, inferInstance, ofMatrix B, hdeg, via_blocks sound.gal B β eQ,
      (via_ext _ B vB).trans hV.symm⟩
  · obtain ⟨m, k, b, c, hb, hc⟩ := Pack.awake α (fun _ => U s) (fun _ => bright.span)
    unfold Rotor.Awake
    rw [funext u]
    exact ⟨⟨m, k, b, hb⟩, ⟨m, k, c, hc⟩⟩
  · intro q hq t ht
    exact g.P_one_of _ (plate.unram q hq t ht)

end Arith

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
