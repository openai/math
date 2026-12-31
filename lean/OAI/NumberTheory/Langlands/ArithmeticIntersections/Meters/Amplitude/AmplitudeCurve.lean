module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Amplitude
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Beam.BeamSoft

/-!
# F:act curve at two different profiles
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Amplitude

open Set Real Filter MeasureTheory Measurements Beam Cuts Epoch Lineup
open scoped Topology


variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {X D : Type} [Finite X] [Finite D]
variable {N : Type} [Nontrivial N] [VerticalSystem] [TestAPI] [Pricing] [Nonempty X]
variable (b : Beam p X D) (e : Epoch p N)
local notation "basic" => log (Nat.card X)
local notation "side" => log (Nat.card D)

lemma curve (σ τ) {x y : Mode} (hx : x.Ok) (hy : y.Ok) :
    e.Curve (fun _ => 1) ((b.soften σ).clip e x) ((b.soften τ).clip e y)
      (energy b.t.a b.t.b basic side b.weight σ τ x y) where
  link s H _ := by
    have l := (b.soften σ).clear e hx s
    refine ⟨l,(b.soften τ).clear e hy s,l.center.trans le_sup_left,?_⟩
    erw [(b.soften σ).price_soft e τ hx hy,EReal.toReal_coe]
  tends J hJ := by
    have t := height_top hJ
    let f := (b.soften σ).t.profile x.m x.h
    let g := (b.soften τ).t.profile y.m y.h
    have hf : (b.soften σ).t.Bar f := (b.soften σ).t.bar hx.1 hx.2.1
    have hg : (b.soften σ).t.Bar g := (b.soften τ).t.bar hy.1 hy.2.1
    have i := (b.soften σ).t.score_const hx.1 hy.1 t
    have j := hf.score hg (tendsto_const_nhds (x :=
      Line.energy b.t.lo b.t.hi (f 0) (g 0))) t
    have k := (b.soften σ).t.score_const (hx.1.trans hx.2.2) (hy.1.trans hy.2.2) t
    have h : energy b.t.a b.t.b basic side b.weight σ τ x y =
        (b.soften σ).balance
          (log b.t.M * (x.m - y.m)^2)
          (Line.energy b.t.lo b.t.hi (f 0) (g 0))
          (log b.t.M * (x.n - y.n)^2) := by
      refine (compact b _ _ (fun u => (f 0 u - g 0 u)^2) ?_ ?_).symm
      · exact ((hf.choose_spec 0).continuous.sub (hg.choose_spec 0).continuous).pow _
      · intro u hu
        simp [f,g,soften,Timber.soften, Timber.profile, Timber.L,
          latch_eq_zero _ b.t.pos (b.t.pos.trans b.t.lt) hu]
    rw [h]
    have eq : b.soften τ = (b.soften σ).soften τ := rfl
    rw [eq]
    simp only [div_one,(b.soften σ).bill_soft e τ hx hy]
    apply Tendsto.mono_left _ haze_free
    exact ((i.const_mul _).add (j.const_mul _)).add (k.const_mul _)

end Amplitude
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
