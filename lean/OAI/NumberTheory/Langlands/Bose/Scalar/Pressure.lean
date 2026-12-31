module

public import OAI.NumberTheory.Langlands.Bose.ScalarAPI
public import OAI.NumberTheory.Langlands.Tensor.Caps

/-! # Bridge capped prices and uncapped sheet prices for scalar pressure -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Scalar

open Tensor

variable [SheetAPI]
  {X K E ι : Type} [Field K] [Fintype ι]
  {p : Price X K} {τ} (hp : p.Law τ)
  (φ : E → X) (b : ℝ) (r : AffineEnd E)
  (a : ι → AffineEnd E) (d : AffineEnd E)

include hp

private theorem model_eq {α} (s : SFormat X α) (v : α → K)
    {pen : ℕ → ℝ} {n k} (f : Index ι n k → α)
    (hsur : Function.Surjective f)
    (hfmt : ∀ x i j, s.fmt.eqAt x (f i) (f j) ↔ (fmt φ r a d n k).eqAt x i j)
    (hentry : ∀ i, v (f i) = entry i)
    (hscore : ∀ i, s.score (f i) = score b r a d pen i) :
    p.total s v = model p φ b r a d pen n k := by
  let t : SFormat X (Index ι n k) := ⟨_, _, local_score φ b r a d pen n k⟩
  have h : p.total t entry = p.total s v :=
    hp.sheet.pad f ⟨hfmt, hentry, fun j hj => (hj (hsur j)).elim⟩ fun i _ => (hscore i).symm
  rw [← h, hp.sheet.finite]
  rfl


set_option backward.isDefEq.respectTransparency.types false in
theorem cost_pressure :
    p.cost (Pressure.sheet (φ r.1) (fun i => φ (a i).1)
      (fun k => -(r.2 / b * k)) (fun i k => (a i).2 / b * k)) =
      ⨆ n, model p φ b r a d 0 n 0 := by
  rw [Pressure.cost_caps _ _ _ _ hp]
  refine iSup_congr fun n => model_eq hp φ b r a d _ _ Prod.fst
    (fun j => ⟨(j, 0), rfl⟩) ?_ ?_ ?_
  · intro x i j
    exact (and_iff_left (by rw [show i.2 = j.2 by omega])).symm
  · intro i
    simp [entry, Pressure.entry, Pressure.incl]
  · intro i
    simp [Pressure.cap_score, score]

set_option backward.isDefEq.respectTransparency.types false in
theorem cost_pressure_option (pen) :
    p.cost (Pressure.sheet (φ r.1)
      (fun i : Option ι => i.elim (φ d.1) (fun j => φ (a j).1))
      (fun k => -(r.2 / b * k))
      (fun i k => i.elim (d.2 / b * k - pen k) (fun j => (a j).2 / b * k))) =
      ⨆ n, model p φ b r a d pen n n := by
  rw [Pressure.cost_caps _ _ _ _ hp]
  refine iSup_congr fun n => model_eq hp φ b r a d _ _
    (fun j => (j.1.1, fun i => i.elim j.2 j.1.2)) ?_ ?_ ?_ ?_
  · rintro ⟨k, v⟩
    exact ⟨((k, fun i => v (some i)), v none),
      Prod.ext rfl (funext fun i => by cases i <;> rfl)⟩
  · exact fun x i j =>
      ⟨fun h => ⟨⟨h.1, fun l => h.2 (some l)⟩, h.2 none⟩,
       fun h => ⟨h.1.1, fun l => by cases l with
         | none => exact h.2
         | some k => exact h.1.2 k⟩⟩
  · intro i
    simp [Pressure.entry, Pressure.incl, entry, Fintype.sum_option, add_comm]
  · intro i
    rw [Pressure.cap_score, Fintype.sum_option]
    rw [← add_assoc]
    exact add_right_comm _ _ _

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open _root_.MeasureTheory

theorem pressure [ScalarAPI] (hna : τ.side = 0)
    (hg : ∀ x y, p.gap τ (φ x) (φ y) = dist x y)
    (hb : 0 < b) (ha : ∀ i, (a i).2 < r.2) :
    p.cost (Pressure.sheet (φ r.1) (fun i => φ (a i).1)
      (fun k => -(r.2 / b * k)) (fun i k => (a i).2 / b * k)) =
      ↑(∫ z, peak r a z - aff r z ∂(nu E b)) :=
  (cost_pressure hp φ b r a r).trans (ScalarAPI.law hp hna φ hg hb r a ha r).without_last

end OAI.NumberTheory.Langlands.Bose.Scalar
