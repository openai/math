module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.MatchProof
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.SpotCover
public import OAI.NumberTheory.Langlands.BlochKato.TP.Bump
public import OAI.NumberTheory.Langlands.BlochKato.TP.GentleOps

/-!
# Pixel: spot law

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Light Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


open TimeGroup

lemma spot_cover {F : Profile K} {a b : Anchor K}
    (g : Gentle F) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ¬ Spots a b F) :
    ∃ c, 0 ≤ c ∧ Covered F (Pole.anchor a) (Pole.anchor c) ∧
      Pole.anchor c ⊓ Pole.anchor b = 0 := by
  let q (p : TimeGroup K × TimeGroup K) := p.1⁻¹ * p.2
  have c := (F.hasCompactSupport.prod a.hasCompactSupport).image
    (show Continuous q by fun_prop)
  obtain ⟨G,gG,_,one,zero⟩ := gentle_urysohn c (isClosed_tsupport b).isOpen_compl (by
    rintro _ ⟨⟨z,x⟩,⟨hz,hx⟩,rfl⟩ hy
    apply h
    refine ⟨x,hx,_,hy,?_⟩
    rwa [show x / q (z,x) = z by simp [q, div_eq_mul_inv]])
  let d := Anchor.ofProfile G (.of_forall fun _ => gG.continuous.continuousAt)
    gG.choose_spec.onLevel.cylindrical
  obtain ⟨B,m⟩ := a.bdd
  obtain ⟨H,n⟩ := F.hasCompactSupport.exists_bound_of_continuousOn
    (continuous_const (y := (2:ℝ)) |>.mul (continuous_scale.mul
      (g.continuous.max (continuous_const (y := B))))).continuousOn
  have t : 0 ≤ |H| • d := smul_nonneg (abs_nonneg _) (fun _ => G.nonneg _)
  refine ⟨_, t, covered_anchor g ha t ?_, ?_⟩

  · intro z x hz hx
    have fz := subset_tsupport _ hz.ne'
    change _ ≤ |H| * G (z⁻¹ * x)
    rw [one _ ⟨(z,x), ⟨fz, subset_tsupport _ hx.ne'⟩,rfl⟩,mul_one]
    have le := max_le_max_left (F z) ((le_abs_self _).trans (m x))
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left le (scale_pos z).le) (by norm_num)).trans
      ((le_abs_self _).trans ((n z fz).trans (le_abs_self _)))
  · refine Prod.ext (inf_idem (a := (0 : Pin))) ?_
    change |H| • d ⊓ b = 0
    refine le_antisymm ?_ (le_inf t hb)
    intro x
    change min (|H| * G x) (b x) ≤ 0
    rcases (G.nonneg x).eq_or_lt with e|e
    · simp [← e]
    have : b x = 0 := of_not_not fun w => zero x e (subset_tsupport _ w)
    simp [this]

variable (K) in
theorem spotLaw : SpotLaw K := by
  intro _ _ _ g a b h
  obtain ⟨_,_,c,s⟩ := spot_cover g a b h
  exact ⟨_,c,s⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
