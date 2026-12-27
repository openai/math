module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CapPrice

/-!
# Matrix observation against a test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Table.Device
open scoped NNReal
variable {F : Type} [Field F] [NumberField F] [Places F] {Λ A : Type}
variable (d : Device F A)

/-- Run against absolute row scores m, column scores multiplied by s,
row at x, column displaced by s times side. Ignores d.m. Includes baseline. -/
def atTest (side : Base) (f : Λ → A) (x : Point) (s : ℝ≥0) (m : d.Row → ℝ) : Factor Point F Λ :=
  Factor.of ((Layout.leg ((⟨x, s⟩ : Pose).atBase side) (fun i => (s:ℝ) * d.p i)).prod
    (Layout.leg x m)) (fun l ij => d.value (f l) ij.1 ij.2) *
    Factor.cash (-((s : ℝ) * d.base side))

lemma factor_eq_atTest (side : Base) (f : Λ → A) (p : Pose) :
    d.factor side f p = d.atTest side f p.center p.size (fun j => (p.size:ℝ) * d.m j) := rfl

end BSD.H.Table.Device

namespace BSD.H
open Flat
variable {F : Type} [Field F] [NumberField F] [Places F]

/-- Common assumptions on either the geometric or local tensor functional,
with a coarse bound on scalars in terms of temperature. -/
structure Reader {K : Type} [Field K] (t : Temp) (p : TF Point K) (ι : F →+* K) : Prop where
  realizes : p.Realizes
  large : p.Large
  scalar (x : F) (c : ℝ) (hc : 0 ≤ c) (hx : ∀ v : FPlace F, v.abs x ≤ Real.exp (c*t)) :
    p.logVal (ι x) ≤ ↑c

namespace Reader

lemma integral {K : Type} [Field K] {t : Temp} {p : TF Point K} {ι : F →+* K}
    (h : Reader t p ι) {x : F} (hx : ∀ v : FPlace F, v.abs x ≤ 1) : p.logVal (ι x) ≤ 0 :=
  h.scalar _ 0 le_rfl fun v => by simpa using hx v

lemma geo (t : Temp) : Reader t (supply F).geo (RingHom.id F) :=
  ⟨(supply F).geo_realizes, (supply F).geo_large, by
    intro x c hc _
    rw [(supply F).geo_triv]
    simp only [LogVal.trivial, RingHom.id_apply]
    split <;> simp [hc]⟩

lemma loc (v : FPlace F) (t : Temp) (i) :
    Reader t ((supply F).loc v t i) (CPlus.embed v) :=
  ⟨(supply F).loc_realizes _ _ _, (supply F).loc_large _ _ _, by
    intro x c _ hx
    rw [((supply F).loc_temp v t i).le_iff (by positivity), CPlus.norm_embed]
    exact hx v⟩

end Reader
end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
