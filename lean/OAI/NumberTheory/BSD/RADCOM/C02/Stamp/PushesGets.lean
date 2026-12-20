module

public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Card
public import OAI.NumberTheory.HeckeWeil.T.GetsAPI
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm

/-!
# Centered push implies `Gets`

For generators at the center alone and a nonarchimedean tariff
a push matrix is a literal conversion. To see that this implies the
contextualized comparison `Gets`, one may even deal with one matrix
entry at a time, since summation has no cost.
-/

namespace OAI.NumberTheory.HeckeWeil.T.Gen

open scoped Classical

variable {K R : Type} [Field K] [Finite R] {C : Tariff K}
variable {g h : Gen K R} {b r : ℝ}

/-- A push implies contextualized comparison. -/
public theorem Pushes.gets [GetsRules] [WidthRules] (p : Pushes C h g b) (hc : ¬ C.arch) :
    Gets C r ∅ b g h := by
  have : C.Full := C.full_of_nonarch hc
  obtain ⟨hh, hg, M, cost, acts⟩ := p
  let := Fintype.ofFinite g.X
  let := Fintype.ofFinite h.X
  have hunit : C.unit r ∅ = 0 := by
    simp [Tariff.unit, tariffUnit, width_singleton, C.c_nonarch hc]
  let T (i : g.X × h.X) : Matrix R g.X K :=
    Matrix.of fun a x => if x = i.1 then M i.1 i.2 * h.T a i.2 else 0
  have he : g.T = ∑ i, T i := by
    ext a x
    simp [← acts, T, Matrix.sum_apply, Fintype.sum_prod_type,
      finsum_eq_sum_of_fintype]
  suffices ∀ i, Gets C r ∅ b (g.set (T i)) h by
    simpa [hunit] using Gets.of_sum hg hh T he this
  rintro ⟨x,y⟩
  refine Gets.piece (g := g.set (T (x,y))) hg hh (fun _ : Unit => x) (fun _ => y)
    (M x y) ?_ ?_ ?_ ?_ ?_
  · exact fun t _ _ => iff_of_true (g.view.refl t x) (h.view.refl t y)
  · intro _
    have c : C.scalar (M x y) + ↑(g.s x) ≤ (↑(b - g.s x + h.s y) : WithBot ℝ) + ↑(g.s x) :=
      add_le_add_left (cost x y) _
    rwa [← WithBot.coe_add, show b - g.s x + h.s y + g.s x = h.s y + b by ring] at c
  · intro a _
    simp [set, T]
  · rintro a z hz
    simp [set, T] at hz
    exact ⟨(), hz.1.symm⟩
  · intro a z _ hz
    exact ⟨(), (h.sep fun t => (hz t).choose_spec).symm⟩

end OAI.NumberTheory.HeckeWeil.T.Gen
