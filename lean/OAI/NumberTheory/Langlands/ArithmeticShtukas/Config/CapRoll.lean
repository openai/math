module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Seal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Sunset

/-! # Ceiling for actual aperture-price claims -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications FieldSetup BoxOffice Wall Lab AG AG.Space

variable {F : Type} [Field F] [NumberField F]
    (g : Config F)
    {p : Nat.Primes} (l : g.setup.Scope p) [HaveLocale]

lemma weight_norm (w : l.Weight) : ‖l.weightsUnit w‖ = ‖w‖ := by
  let := l.action
  let := (l.setting Unit).action
  change ‖(l.weightsUnit w).val‖ = ‖w.val‖
  apply le_antisymm
  · exact lp.norm_le_of_forall_le (norm_nonneg _) fun d =>
      lp.norm_apply_le_norm (by simp) w.val (d ())
  · exact lp.norm_le_of_forall_le (norm_nonneg _) fun d =>
      lp.norm_apply_le_norm (by simp) (l.weightsUnit w).val (fun _ => d)

variable {D : Diadem (g.arcRise l)}
    {σ : Type} [Finite σ] {d : Wall.Dial (g.arcForm l) σ}
    {V : Lab.Venue (orthant σ)}
    {B : (D.A.alcove d).Bounty V}
    [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
    [MarkActionLaws p l.ground.k g.n g.setup.Emb] [WTProgram (l.roster Unit)]

lemma rolled_caps
    (f : Creator (g.arcForm l)) (h : f.Underwritten D.A) {M : ℝ}
    (v : d.Valid) (basis : d.Basis M)
    (staff : V.Staffed) (pays : B.Pays (tariff g.setup.clock.totalDim)) :
    V.Caps f.j (g.postage M) (fun w => f.salary B (l.weightsUnit w)) :=
  (g.salary_caps l rfl f h v basis staff pays).comp _ (g.weight_norm l)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
