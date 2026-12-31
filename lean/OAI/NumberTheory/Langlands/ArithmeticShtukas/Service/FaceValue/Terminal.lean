module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.FaceValue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paints
public import OAI.NumberTheory.Langlands.Staging
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauge
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport.Carry
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.QuietBook

/-!
# Nominal transfer along a promo finale
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]
variable {g : Config F}
variable [Serre.Available.{0}]

open Rush StarPower
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable [Theme.GrowLaw] [CableKit] [Lab.BookLaw]
variable {D : Depot L}

variable {P : Nat.Primes} {Q : Service g.setup L P}
variable {S : Theme I} {Y : Years L S} {e : Y.Buttons} {s : ℕ → ℕ} {A : S.Patch}
variable {x : Ramp g.clock I} {i : ℕ} {r : I → g.d.Leg → ℝ} {col : Col → g.clock.Color}
variable {T : J → Terrain Q.scope (fun _ => g.slot Q.scope)} {b : U.Branch V} {W : J → ℝ}
variable {k : Shift Y (staged b) (Q.film.finalYears W)} {a : Face → ℝ} {m : S.Pad U}

/-- Pull nominality back along a promo ending at a known pose. -/
lemma Service.FaceValue.returns (h : Q.FaceValue g D) (l : D.Law)
    (hp : Paints U r x col) (hs : x.Stars U i) (hu : x.shape.slots = {i}) (ne : x.shape.Nonempty)
    (hm : A.Apt x.shape x.shape m)
    (f : Q.film.Finale ⊤ ⊤ e Q.dials s A x.shape T W k a)
    (fits : Terrain.Fitting V x.shape T)
    (wide : Tendsto W V.f atTop)
    (pose : ∀ᶠ j in V.f, ∃ t z, 0 ≤ t ∧
      T j = g.plainLag Q.scope t (g.clock.shift z ∘ x.colors (b.base j))) :
    (D.hub Y x.shape m).P.Nominal (polar col x.shape) := by

  have gnd : Y.Ground ⊤ e s A x.shape x.shape := ⟨f.sunrise, ne, fun _ => id⟩
  have pass := (f.shot ne hm).direct_passport l
  have print := (f.active.stock l ne (fun _ => id)).inPrint
  apply pass.carry_nominal (l.base.bench (gnd.grown hm)) print.bench
  apply print.nominal (hp.surjective hs) (f := gauge r x ∘ b.base)
    (fun v => (hp.gauge v).comp b.tendsto)
  filter_upwards [pose, fits.fits, wide.eventually (eventually_ge_atTop 1),
    b.tendsto.eventually (has_shift hs)] with j posej fj wj sj
  obtain ⟨t,z,ht,eq⟩ := posej
  intro _ v hv
  change (Q.film.terminal D x.shape x.shape (T j) (W j)).P.Silent v
  rw [eq] at fj ⊢
  exact h _ _ _ _ _ hu ht (sj z) fj wj (gauge_ker hv _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
