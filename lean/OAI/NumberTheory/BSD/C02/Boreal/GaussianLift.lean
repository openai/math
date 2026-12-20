module
public import OAI.NumberTheory.BSD.C02.Boreal.Climate
public import OAI.NumberTheory.HeckeWeil.EN.Host
public import OAI.NumberTheory.HeckeWeil.G.Gaussian

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil AR G Ent

variable {P : Type} {ν : P → ℝ} {s : Ent.Scale}

/-- Simultaneous lift of an entropy system in a stage.
Includes quantitative control with lifted temperatures. -/
structure GaussianLift (M : Sys s ν) (S : Stage ν) extends Hosting M S where
  height_eq {A} (x : M.G A) : S.h (gen x) = M.h x
  dil_eq {A} (t : ℝ) (x : M.G A) : gen (dil t x) = dil t (gen x)
  center {A} (x : M.G A) : Center (gen x)
  loc_center (v : P) {A} (x : M.L v A) : Center (loc v x)
  optim {A} (V : Finset P) (z : ∀ v, M.L v A) (f : M.G A) :
    gen (M.hn V z f) = hn (aug ν S.R S.h V (fun v => loc v (z v)) (gen f))
  normal {A} (x : M.G A) : Normal (gen x)
  roots (A : Reg s) (n : ℕ) (hn : 0 < n) :
    ∃ (B : S.F) (g : powReg B n ⟶ᵍ r A),
      ∀ x : M.G A, ∃ y, Center y ∧ Normal y ∧ g ▷ᵍ powPt y n = gen x
  temps : IsTemps (fun _ t => gen (anchor t) : Temps r S.X) Set.univ
  loc_temps (v) :
    IsTemps (fun _ t => S.R v (gen (anchor t)) : Temps r (S.Y v)) Set.univ

namespace GaussianLift
variable {M : Sys s ν} {S : Stage ν}
variable (L : GaussianLift M S)

/-- The lifted climate, by definition given by lifting the temperatures. -/
abbrev climate : Climate s S Set.univ where
  r := L.r
  line _ t := L.gen (anchor t)
  isTemps := L.temps
  loc_isTemps := L.loc_temps
  free A _ _ := (L.height_eq _).trans ((M.good A).anchor _)

lemma gen_anchor (A : Reg s) (t : ℝ) :
    L.gen (anchor t) = L.climate.line A t := rfl

lemma loc_anchor (v : P) (A : Reg s) (t : ℝ) :
    L.loc v (anchor t) = L.climate.localLine v A t := by
  rw [← (M.solar v).anchor (A := A)]
  exact L.solar v _

end GaussianLift
end OAI.NumberTheory.BSD.C02
