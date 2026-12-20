module
public import OAI.NumberTheory.BSD.C11.G.Bridge.Weigh
public import OAI.NumberTheory.BSD.C11.G.Scene

set_option autoImplicit false
public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.G.Bridge
open ShaFiniteness Stage Palette MeasureTheory Cross

attribute [local instance] tapeMeasurable

variable {J ℓ : Type} [Fintype J] [DecidableEq J]
  {C : Stage} [C.Full] {W : C.Obj} {C₀ : ℕ → Stage} [∀ n, (C₀ n).Full] {W₀ : ∀ n, (C₀ n).Obj}

/-- Transfer to the matched object forces balance of degrees and the
conditional energy inequality with the given Euler source. -/
@[expose] def Energy (E : QColumn (J × Fin 2) W)
    (D₀ : ∀ n, QColumn (J × Fin 2) (W₀ n))
    (g : GrLim W₀ W) (β e : ℝ) : Prop :=
  ∀ b r flip (p : ∀ n, Seed b r (D₀ n)) (q : Scene b r E flip)
      (z : Label q.Y.Cut (Tape J)) (s : Tape J → Plane),
    (∀ i j, g.cut (fun n => (p n).f.mark i j) = q.f.mark i j) →
    q.Scored z s → Sized flip z.mass s → Balanced flip β (r * e) z.mass s

namespace Plate
variable {E : QColumn (J × Fin 2) W} {D₀ : ∀ n, QColumn (J × Fin 2) (W₀ n)}
  {g : GrLim W₀ W} {x : Label W.Cut (J → Tag)} {T : ℓ → MatZ}
  {P : Plate E D₀ g x T} {ε : J → ℤ} {flip : Bool} {N : ℕ} {low : ℤ} {β e : ℝ}
  {B : Batch flip ε ℓ}

private lemma seeds (hB : P.Fits B low N) (n : ℕ) :
    ∃ p : Seed B.R.wiring (N^2) (D₀ n),
      ∀ i j, p.f.mark i j = (B.R.path i j).edge (P.gauge₀ n) (B.H i j) := by
  obtain ⟨c⟩ := hB.cert₀
  obtain ⟨f,hv,hm,hz⟩ := c.initial (P.badge n) (P.zero n) _ hB.rank₀
  refine ⟨⟨(D₀ n).domain,le_rfl,f,fun x => hv _,?_⟩, hm⟩
  intro i j x
  rw [← QColumn.copies_probe]
  exact hz _ i j

private lemma balance [Fintype ℓ] (hB : P.Fits B low N)
    (he : Energy E D₀ g β e) :
    let ν := Shift.weight flip N P.y.mass Tape.tag
    let s a := Shift.score flip N (Tape.tag a) (Tape.signed ε a)
    ν Set.univ = N^2 → Sized flip ν s → Balanced flip β (N^2 * e) ν s := by
  intro ν s hm
  choose p hp using seeds hB
  obtain ⟨f,hv,hf⟩ := matched_frames P.word.toMatched hB.agree hB.cert
    P.track.framed P.track.unc P.word.diag (fun _ => rfl)
  let q : Scene B.R.wiring (N^2) E flip :=
    ⟨P.D.domain, P.track.unc.domain.ge,
     (P.mid B).obj, hB.mid_vol hm, (P.mid B).win, f, fun x => hv _,
     fun i j => (hf i j) ▸ hB.vanishing i j⟩
  have mark i j : g.cut (fun n => (p n).f.mark i j) = q.f.mark i j :=
    (congrArg g.cut (funext fun n => hp n i j)).trans (hf i j)
  unfold ν
  rw [← hB.mass, ← Nat.cast_pow]
  refine he _ _ _ p q (P.label B) s mark (fun x => ?_)
  rw [QChart.d_probe, QChart.windows_d]
  exact hB.resolved x

theorem moment [Finite ℓ] [API] [AG.Curve.CubeAPI] [MomentStep]
    (P : Plate E D₀ g x T) [IsProbabilityMeasure x.mass] {a : ℝ}
    (hl : TagLaw (a * Fintype.card J) x.mass (fun t => ∑ i, t i))
    (he : Energy E D₀ g β (∫ t, Plane.penalty β (∑ i, t i).g ∂x.mass)) :
    Tape.Moment β a P.y.mass := by
  let := Fintype.ofFinite ℓ
  have := P.probability
  intro ε h
  refine MomentStep.reduce (P.tagLaw hl) (Tape.continuous_signed ε).measurable
    (P.integrable ε) (P.nonneg ε) (fun flip => ?_)
  filter_upwards [P.eventually_fits h flip] with N ⟨B,low,hB⟩
  intro _ _ _ _ _
  rw [P.penalty]
  exact balance hB he

end Plate
end OAI.NumberTheory.BSD.C11.G.Bridge
