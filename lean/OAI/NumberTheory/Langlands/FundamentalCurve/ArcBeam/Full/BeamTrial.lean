module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ArcBeam.Beam

/-!
# Trial formula with only generators, on a tight tape

Useful before constructing all window predicates: if we know how
to realize certain inputs and marks, we get an integral formula
on tests using those.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ArcBeam

open MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable {T X : C} {μ : Measure Ω} {ν : Measure Ψ}
  {addr : Ψ → Ω} {r : ℝ} {w : NNReal} {d : Ω → ℝ} {q : Ψ → WinRead S}
  (B : ArcBeam S T μ ν addr r w d q)

structure Full : Prop where
  tight : ∫ z, d z ∂μ = w
  bottom (Y) : B.Realizes (⊥ : S.pred (Y ⊗ₒ T)) d ⊥
  top (Y) : B.Realizes (⊤ : S.pred (Y ⊗ₒ T)) d ⊤

namespace Full

variable {B} (h : B.Full)
include h

theorem base (X) : B.tide.base X = 0 := by
  rw [B.base, h.tight, sub_self, mul_zero, zero_mul]

theorem hi (X) : B.tide.Sharp (⊤ : S.pred (X ⊗ₒ T)) (fun _ => ⊤) := by
  simpa only [fun e => (B.good e).sp_top (X := X)] using (h.top X).cut

theorem lo (X) : B.tide.Sharp (⊥ : S.pred (X ⊗ₒ T)) (fun _ => ⊥) := by
  simpa only [B.mark_bot] using (h.bottom X).mark

variable {V : C → Type*} {I : Type*}

theorem term (t : PPTerm V X)
    (a : ∀ {Y}, V Y → S.pred (Y ⊗ₒ T))
    (u : ∀ e, ∀ {Y}, V Y → (q e).pred Y)
    (g : ∀ ⦃Y⦄ (i : V Y), B.tide.Sharp (a i) (fun e => u e i)) :
    B.tide.Sharp (t.eval (S := S.toRawPP.pull (tRight T)) a) (fun e => t.eval (u e)) := by
  induction t with
  | var => exact g _
  | bot => exact h.lo _
  | top => exact h.hi _
  | sup _ _ hx hy => exact hx.sup hy
  | inf _ _ hx hy => exact hx.inf hy
  | pre f _ hx => exact hx.pre f (h.hi _)
  | map f _ hx =>
    have k := hx.map f (h.lo _)
    rw [sup_bot_eq] at k
    exact k

theorem trial (t : PPTrial V I X)
    (x : ∀ {Y}, V Y → S.pred Y)
    (c : I → Ω → ℝ)
    (a : ∀ {Y}, V Y → S.pred (Y ⊗ₒ T))
    (m : ∀ {Y}, I → S.pred (Y ⊗ₒ T))
    (g : ∀ ⦃Y⦄ (i : V Y), B.Realizes (a i) d (x i))
    (k : ∀ Y j, B.Realizes (m (Y := Y) j) (c j) ⊥) :
    let f e := (q e).val t x (fun j => c j (addr e))
    Integrable f ν ∧
      @rk (S.pred (X ⊗ₒ T)) _ _
        (t.read (S := S.toRawPP.pull (tRight T)) a m) = r * ∫ e, f e ∂ν := by
  have s : B.tide.Sharp (t.read (S := S.toRawPP.pull (tRight T)) a m)
      (fun e => (q e).trial t x (fun j => c j (addr e))) := by
    unfold WinRead.trial PPTerm.read
    apply h.term
    rintro Y (i|j)
    · exact (g i).cut
    · exact (k Y j).mark
  have e := s.rank
  rw [h.base, sub_zero, B.factor] at e
  exact ⟨s.int, e⟩

end Full
end OAI.NumberTheory.Langlands.FundamentalCurve.ArcBeam
