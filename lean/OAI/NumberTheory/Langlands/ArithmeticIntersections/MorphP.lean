module

public import OAI.NumberTheory.Langlands.Profile.Step
public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.RankedBasic
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Evaluation cuts abstractly, at one width
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- Wide or narrow evaluation. Full rank law for arbitrary profiles (at fixed width). -/
structure MorphP (P : Profile G → L) (w : ℝ) : Prop where
  w_pos : 0 < w
  rk_pos : 0 < rk (⊤ : L)
  sup {f g : Profile G} : f.Step → g.Step → P (f ⊔ g) = P f ⊔ P g
  rank {f : Profile G} : f.Step → rk (P f) = min w f.mass * rk (⊤ : L) / w


namespace MorphP

variable {P : Profile G → L} {w : ℝ} (h : MorphP P w) {f g : Profile G}
include h

theorem mono (hf : f.Step) (hg : g.Step) (hfg : f ≤ g) : P f ≤ P g :=
  sup_eq_right.mp <| by rw [← h.sup hf hg, sup_of_le_right hfg]

theorem rk_fit (hf : f.Step) (hw : f.mass ≤ w) :
    rk (P f) = f.mass * rk (⊤ : L) / w := by rw [h.rank hf, min_eq_right hw]

theorem full (hf : f.Step) (hw : w ≤ f.mass) : P f = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [h.rank hf, min_eq_left hw, mul_div_cancel_left₀ _ h.w_pos.ne']

theorem zero [CutOK L] : P 0 = ⊥ := by
  apply Eq.symm
  apply eq_of_le_of_rk_ge bot_le
  rw [h.rank .zero, Profile.mass_zero, min_eq_right h.w_pos.le, zero_mul, zero_div, rk_bot]

theorem inf (hf : f.Step) (hg : g.Step) (hw : (f ⊔ g).mass ≤ w) :
    P (f ⊓ g) = P f ⊓ P g := by
  apply eq_of_le_of_rk_ge <| le_inf (h.mono (hf.inf hg) hf inf_le_left)
    (h.mono (hf.inf hg) hg inf_le_right)
  rw [← add_le_add_iff_left (rk (P f ⊔ P g)),
    rk_sup_add_rk_inf, ← h.sup hf hg, h.rk_fit hf, h.rk_fit hg, h.rk_fit (hf.sup hg) hw,
    h.rk_fit (hf.inf hg), ← add_div, ← add_mul, ← add_div, ← add_mul,
    Profile.mass_sup_add_mass_inf]
  · exact (Profile.mass_le_mass (inf_le_left.trans le_sup_left)).trans hw
  · exact (Profile.mass_le_mass le_sup_right).trans hw
  · exact (Profile.mass_le_mass le_sup_left).trans hw

theorem gap_le (hf : f.Step) (hg : g.Step) :
    gap (P f) (P g) ≤ (f - g).mass * rk (⊤ : L) / w := by
  rw [gap_eq, ← h.sup hf hg, h.rank (hf.sup hg), h.rank hg,
    ← sub_div, ← sub_mul, Profile.mass_sup]
  have := h.rk_pos
  have := h.w_pos
  gcongr
  rw [sub_le_iff_le_add, add_min]
  exact le_min (min_le_left .. |>.trans <| le_add_of_nonneg_left (Profile.mass_nonneg _))
    (min_le_right ..)

theorem rdist_le (hf : f.Step) (hg : g.Step) :
    rdist (P f) (P g) ≤ dist f g * rk (⊤ : L) / w := by
  rw [rdist, Profile.dist_eq_mass_sub_add, add_mul, add_div]
  exact add_le_add (h.gap_le hf hg) (h.gap_le hg hf)

variable {G' : Type*} [Group G'] [TopologicalSpace G'] [MeasurableSpace G']
    [BorelSpace G'] [IsTopologicalGroup G'] [CompactSpace G']

theorem pull {φ : G →ₜ* G'} (hφ : Function.Surjective φ) :
    MorphP (fun f : Profile G' => P (f.pull φ)) w := by
  have hs (f : Profile G') (hf : f.Step) : (f.pull φ).Step :=
    hf.step.map (· ∘ φ)
  refine ⟨h.w_pos, h.rk_pos, fun hf hg => h.sup (hs _ hf) (hs _ hg), fun hf => ?_⟩
  rw [h.rank (hs _ hf), Profile.mass_pull _ φ hφ]

end MorphP
end OAI.NumberTheory.Langlands.ArithmeticIntersections
