module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Filtration

/-! Twisting triangular data by line bundles. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {X : Scheme.{0}}

variable {U : Fin 3 → X.Opens} {n : Type} [Fintype n] [DecidableEq n]

structure Tri (U : Fin 3 → X.Opens) (t : Fin 3 → X.Raw) : Prop where
  reg (i) : (1 : X.Line).RegOn (edge U i) (t i)
  mul : t 0 * t 1 * t 2 = 1

variable {t : Fin 3 → X.Raw} {g : Fin 3 → Matrix n n X.Raw}

lemma Cocycle.tri (cg : Cocycle U g) : Tri U (fun i ↦ (g i).det) where
  reg i := (cg.reg i).det
  mul := by rw [← det_mul, ← det_mul, cg.mul, det_one]

lemma Cocycle.factor (cg : Cocycle U g) (ht : Tri U t) :
    Cocycle U (fun i ↦ t i • g i) where
  reg i := by simpa using (cg.reg i).smul (ht.reg i)
  mul := by rw [smul_mul_smul_comm, smul_mul_smul_comm, ht.mul, cg.mul, one_smul]

lemma TrVanish.factor (tv : TrVanish U g) (ht : Tri U t) :
    TrVanish U (fun i ↦ t i • g i) := by
  intro a r tr
  obtain ⟨b, rb, tb, e⟩ := tv a r tr
  refine ⟨b, rb, tb, ?_⟩
  rw [smul_mul_assoc, smul_mul_smul_comm, smul_mul_smul_comm, ht.mul, one_smul,
    smul_mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm, ht.mul, one_smul, e]

def Root (U : Fin 3 → X.Opens) (r : ℕ) (g : Fin 3 → Matrix n n X.Raw) : Prop :=
  ∃ d, Tri U d ∧ ∀ i, (g i).det = d i ^ r

lemma Root.factor {r : ℕ} (root : Root U r g) (ht : Tri U t)
    (dvd : r ∣ Fintype.card n) :
    Root U r (fun i ↦ t i • g i) := by
  obtain ⟨d, h, e⟩ := root
  obtain ⟨k, hk⟩ := dvd
  refine ⟨fun i ↦ t i ^ k * d i, ⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · simpa using ((ht.reg i).pow k).mul (h.reg i)
  · rw [mul_mul_mul_comm (t 0 ^ k), mul_mul_mul_comm (_ * _) (_ * _), ← mul_pow, ← mul_pow, ht.mul, one_pow,
      h.mul, mul_one]
  · rw [det_smul, e, mul_pow, ← pow_mul, hk, mul_comm r]

def trans (u : Fin 3 → X.Rawˣ) (i : Fin 3) : X.Raw :=
  ↑((u i)⁻¹) * ↑(u (i + 1))

lemma tri_trans {L : X.Line} {u : Fin 3 → X.Rawˣ}
    (ru : ∀ i, L.RegOn (U i) (u i).val) : Tri U (trans u) where
  reg i := by
    intro p hp
    simpa [trans] using ((ru i).inv hp.1).mul (ru _ hp.2)
  mul := by
    unfold trans
    simp [show (2:Fin 3) + 1=0 from rfl, mul_assoc]

lemma coeff_smul_mul (A : Matrix n n X.Raw) (a b : X.𝒪.Raw) (s : (Fn X n).Raw) :
    coeff (HSMul.hSMul (α := X.Raw) (β := Matrix n n X.Raw)
      (γ := Matrix n n X.Raw) a A) (b • s) = coeff A ((a * b) • s) := by
  funext p i
  rw [coeff, linAt_apply, coeff, linAt_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change a p * _ * (b p * _) = _ * (a p * b p * _)
  ring

lemma Cocycle.factor_twist {L : X.Line} {u : Fin 3 → X.Rawˣ}
    (cg : Cocycle U g) (hc : ∀ p, ∃ i, p ∈ U i)
    (ru : ∀ i, L.RegOn (U i) (u i).val) :
    Nonempty (((cg.bundle hc).twist L).Equiv ((cg.factor (tri_trans ru)).bundle hc)) := by
  have wf (i) : w (fun i ↦ trans u i • g i) i =
      ((↑((u i)⁻¹) : X.Raw) * ↑(u 0)) • w g i := by
    rcases (show ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 from by decide) i with rfl|rfl|rfl
    · rw [Units.inv_mul, one_smul]; rfl
    · change (_ • _) * (_ • _) = _
      rw [smul_mul_smul_comm]
      unfold trans
      rw [mul_assoc, show (1:Fin 3) + 1=2 from rfl, Units.mul_inv_cancel_left]
      rfl
    · rfl
  refine ⟨⟨fun p ↦ LinearEquiv.smulOfUnit ((Units.map (Pi.evalRingHom X.𝒪.stalk p).toMonoidHom)
    ((u 0)⁻¹)), Sheets.map_of_regAt ?_⟩⟩
  intro p s rs
  obtain ⟨i, hp⟩ := hc p
  let b : X.𝒪.Raw := ((u 0)⁻¹).val
  change ((cg.factor (tri_trans ru)).bundle hc).RegAt p (b • (s : (Fn X n).Raw))
  rw [bundle_regAt _ _ hp, wf, coeff_smul_mul, mul_assoc, Units.mul_inv, mul_one]
  exact (cg.bundle_regAt hc hp).mp ((ru i hp).twist_iff.mp rs)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
