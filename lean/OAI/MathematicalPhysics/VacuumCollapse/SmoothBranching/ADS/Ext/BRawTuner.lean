module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory

/-!
# Divergence of profiles

Some additional API (`RawTune`) on WKB layers. Compare ADS bchirp,
especially taking means to make effective Bianchi equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Raw Clocks

local macro "∀shifts " Θ:ident " / " R:ident ", " e:term : term =>
  `(∀ {$Θ $R : Type} [AddCommGroup $Θ] [Module K $Θ] [Prices $Θ] [Arcs $Θ] [Cart $Θ]
      [Reps $Θ $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $Θ $R], $e)

class RawTune : Prop where
  div_E : ∀ [Zoom] {w} {g : MF} {x}, Patch w g x → ∀ Λ, Raw.div g (E Λ g) x = 0

  lifts_divergence_at : ∀ [Zoom], ∀shifts Θ / R, ∀ {w} {F : Profile Θ},
    UniformZ w F → ∀ g x, Lifts (fun t => divergence g F (t, x))
  lifts_divergence : ∀ [Zoom], ∀shifts Θ / R, ∀ {w v} {F : Profile Θ} {g : MF},
    UniformZ w F → UniformZ v g → (∀ x, (g x).det ≠ 0) → Lifts (divergence g F)

  before_divergence : ∀ [Zoom] {α : Type} {ι : α → Type}
    [LinearOrder α] [Finite α] [∀ a, Finite (ι a)] {w} {F : GM ι},
    UniformZ w F → ∀ g s, before s (divergence g F) = divergence g (before s F)

namespace Raw.Patch
export RawTune (div_E)
end Raw.Patch

namespace UniformZ
export RawTune (lifts_divergence_at lifts_divergence before_divergence)
end UniformZ

namespace Raw

variable [RawTune] [Zoom]

theorem bare_exact {Λ : KC} {U : Set K4} {Ω : Set (K4 × K4)} {Q : MF → OH} {e : ℝ} {g : MF}
    (hg : ∀ x ∈ U, ∃ w, Patch w g x) :
    bare Λ U Ω Q e g (E Λ g) (Q g) := by
  refine ⟨by rw [sub_self]; exact .zero, ?_, by rw [sub_self]; exact .zero⟩
  intro x hx
  obtain ⟨_, h⟩ := hg x hx
  rw [h.div_E]
  exact .zero

variable {α : Type} {ι : α → Type} [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]

theorem before_div {F : GM ι} (hF : ∃ w, UniformZ w F) (g : MF) (i : Fin 4) :
    before Set.univ (fun z => div g (freeze F z.1) z.2 i) =
      fun z => div g (freeze (before Set.univ F) 0) z.2 i := by
  obtain ⟨w, hw⟩ := hF
  funext ⟨θ, x⟩
  refine (before_map_congr (f := divergence g F) (x := x)
    (LinearMap.proj i) (fun _ _ => rfl)).trans ?_
  rw [hw.before_divergence, (free_before Set.univ F).freeze_eq 0 θ]
  rfl

/-- If the divergence at a given metric has high price, so does the
divergence after any clock mean. This can be checked point by point
and does not require any metric regularity. -/
theorem div_before_price [RawTheory] {w p : ℝ} {F : GM ι} {g : MF} {x : K4}
    (hF : UniformZ w F) (hp : ∀ θ, Price p (div g (freeze F θ) x)) (s : Set α) (θ : Clocks ι) :
    Price p (div g (freeze (before s F) θ) x) := by
  change Price p (divergence g (before s F) (θ, x))
  rw [← hF.before_divergence]
  exact before_price_at (hF.lifts_divergence_at g x) hp s θ

end Raw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
