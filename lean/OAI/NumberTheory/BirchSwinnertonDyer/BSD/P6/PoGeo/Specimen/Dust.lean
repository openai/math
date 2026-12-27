module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Lotus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Gust.Gust

/-!
# Cone spanning

API for Pollen.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen

open Common Plate Sing
open scoped Common.Analytic

variable {d : ℕ} (p : Specimen d ℂ)
local notation "here" => RingHom.id ℂ

local instance : p.T.space.Aff := ⟨inferInstance⟩

abbrev ray : Fin (d+1) → p.T.space.Func := p.T.space.gpt.val

theorem eval_ray {S : Type} [CommRing S] {a : ℂ →+* S} (x : p.T.space.pt a)
    (i : Fin (d+1)) : p.T.space.eval x (p.ray i) = x.val i :=
  congr($(Sch.map_eval_gpt x).val i)

theorem holds_snow (f : p.T.space.Func) :
    p.Tstage.Holds (fun y => p.T.space.eval y f • p.mist y) :=
  have a : (p.T.scene here).Hol (Salon ℂ) (fun y => p.T.space.eval y f) :=
    p.T.space.hol_eval here f
  ⟨fun x => (p.mist_good x).smul_fn (a x).smooth,
    funext fun x => p.smul_mist_closed (a x)⟩

def snowForm : p.T.space.Func →ₗ[ℂ] p.Tstage.Form where
  toFun f y := p.T.space.eval y f • p.mist y
  map_add' _ _ := by funext y; rw [map_add, add_smul]; rfl
  map_smul' c f := by
    funext y
    rw [Algebra.smul_def c f, map_mul, Sch.eval_algebraMap, mul_smul]
    rfl

/-- Period functional (valued in Betti cohomology) associated to the
cone volume form. -/
def snow : p.T.space.Func →ₗ[ℂ] Betti (p.T.pt here) ℂ :=
  p.Tstage.period ∘ₗ p.snowForm

theorem snow_eq (f : p.T.space.Func) :
    p.snow f = p.Tstage.period (fun y => p.T.space.eval y f • p.mist y) := rfl

variable {p} (h : p.Good)

/-- After pullback along the cone covering (over the unramified locus),
monomials of degree a multiple of the branch degree suffice to span
all anti-invariant periods. -/
theorem Good.span_snow {x : Betti (h.Y.pt here) ℂ}
    (anti : bPull (h.deck.pt here).hom.continuous ℂ x = -x) :
    bPull (h.cover.pt here).hom.continuous ℂ x ∈
      Submodule.span ℂ (Set.range fun e : {e : Fin (d+1) →₀ ℕ // branchDegree d ∣ e.degree} =>
        p.snow (∏ i, p.ray i ^ e.val i)) := by
  exact Gust.hail h p.snow p.snow_eq p.holds_snow anti

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen
