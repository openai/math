module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Phase


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp

open SharedCat

/-- Restriction family calculus data. -/
structure Stage (O : H.Arith) where
  F : Level
  /-- The neutral tapes. -/
  T : ℝ → Glass O
  /-- Slot (dual orientation; represented by the *kernel* in primal). -/
  slot (w : ℝ) : Profile → Cut (T w)
  /-- Triangle (= dual-annihilator of diagonal). -/
  tri (a b : ℝ) : Profile → Cut (T a ⧓ T b)
  /-- Radix drop (one fixed prime). -/
  rad {a b} (h : b ≤ a) : Drop (T a) (T b)
  /-- Relation “y is the right translate of x by z” on core cuts x. -/
  Shift {U : Glass O} (z : TimeAxis) (x y : Cut U) : Prop

namespace Stage

variable {O : H.Arith}

/-- The basic inputs from absolute kernels, translation and section theory. -/
class Laws (S : Stage O) : Prop where
  dim_T (a : ℝ) : dim (S.T a) = a⁺

  cod_slot (a : ℝ) {p : Profile} (hp : 0 ≤ p) :
    cod (S.slot a p) = (a - p.mu)⁺
  slot_sup (a : ℝ) {p q : Profile} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    S.slot a (p ⊔ q) = S.slot a p ⊔ S.slot a q

  free_tri (a b : ℝ) {p : Profile} (hp : 0 ≤ p) :
    Free (S.tri a b p)
  tri_sup (a b : ℝ) {p q : Profile} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    S.tri a b (p ⊔ q) = S.tri a b p ⊔ S.tri a b q
  cod_tri (a b : ℝ) {p : Profile} (hp : 0 ≤ p) :
    cod (S.tri a b p) = put (S.slot b p) ⊤ a
  swap_tri_lsc (a b : ℝ) {p : Profile} (hp : p.Lsc) :
    swap (S.tri a b p) = S.tri b a p.transpose
  delete_lsc (a b : ℝ) {p f g : Profile} (hp : p.Lsc) (hf : f.Basic) (hg : g.Basic) :
    cod (S.tri a b p ⊔ S.slot a f ⊞ₑ S.slot b g)
      = cod (S.tri (a - f.mu) (b - g.mu) p)
  rect_le_tri (a b : ℝ) {p f g : Profile} (hp : p.Lsc) (hf : f.Basic) (hg : g.Basic)
      (h : p.TestPair f g) :
    S.slot a f ⊠ S.slot b g ≤ S.tri a b p
  tri_gen {a b : ℝ} {p : Profile} (hp : p.Lsc) (hpF : p.AtLevel S.F)
      {z : Cut (S.T a ⧓ S.T b)}
      (h : ∀ f g : Profile, f.AtLevel S.F → g.AtLevel S.F →
        f.IsPacket → g.IsPacket → p.StrictPair f g → S.slot a f ⊠ S.slot b g ≤ z) :
    S.tri a b p ≤ z

  rad_refl (a : ℝ) : S.rad (le_refl a) = reflDrop _
  rad_chain {a b c : ℝ} (h : b ≤ a) (g : c ≤ b) :
    S.rad h ≫ₑ S.rad g = S.rad (g.trans h)
  pre_slot {a b : ℝ} (h : b ≤ a) {p : Profile} (hp : 0 ≤ p) :
    pre (S.rad h) (S.slot b p) = S.slot a p ⊔ pre (S.rad h) ⊥

  shift_slot (z : TimeAxis) (a : ℝ) {p : Profile} (hp : p.Phase S.F) :
    S.Shift z (S.slot a p) (S.slot a (p.right z))
  shift_free (z : TimeAxis) {U : Glass O} {x : Cut U} (hx : Free x) : S.Shift z x x
  shift_sup {z : TimeAxis} {U : Glass O} {x x' y y' : Cut U}
      (hx : S.Shift z x x') (hy : S.Shift z y y') :
    S.Shift z (x ⊔ y) (x' ⊔ y')
  shift_inf {z : TimeAxis} {U : Glass O} {x x' y y' : Cut U}
      (hx : S.Shift z x x') (hy : S.Shift z y y') :
    S.Shift z (x ⊓ y) (x' ⊓ y')
  shift_plus {z : TimeAxis} {U V : Glass O} {x x' : Cut U} {y y' : Cut V}
      (hx : S.Shift z x x') (hy : S.Shift z y y') :
    S.Shift z (x ⊞ₑ y) (x' ⊞ₑ y')
  shift_size {z : TimeAxis} {U : Glass O} {x x' : Cut U} (hx : S.Shift z x x') :
    size x' = size x
  shift_cost {z : TimeAxis} {U : Glass O} {x x' : Cut U} (hx : S.Shift z x x') (hr : Ratl x) :
    Ratl x' ∧ cost x' = z.R * cost x
  shift_put {z : TimeAxis} {U : Glass O} {x x' y y' : Cut U}
      (hx : S.Shift z x x') (hy : S.Shift z y y') (r : Ratl y) (i : x ≤ y) (d : ℝ) :
    put x' y' (z.R * d) = z.R * put x y d
  shift_high {z : TimeAxis} {U : Glass O} {x x' : Cut U} (hx : S.Shift z x x') (d : ℝ) :
    S.Shift z (high x d) (high x' (z.R * d))

export Laws (dim_T cod_slot slot_sup free_tri tri_sup cod_tri
  swap_tri_lsc delete_lsc rect_le_tri tri_gen rad_refl rad_chain pre_slot
  shift_slot shift_free)

variable (S : Stage O) [S.Laws]

attribute [simp] Laws.dim_T Laws.rad_refl Laws.rad_chain

/-! ### Translating cuts -/

variable {U V : Glass O}

theorem shift_bot (z : TimeAxis) : S.Shift z (⊥ : Cut U) ⊥ := S.shift_free _ free_bot

theorem shift_top (z : TimeAxis) : S.Shift z (⊤ : Cut U) ⊤ := S.shift_free _ free_top

namespace Shift
variable {S} {z : TimeAxis} {x x' y y' : Cut U}
variable (hx : S.Shift z x x') (hy : S.Shift z y y')
include hx

theorem size : size x' = size x := Laws.shift_size hx

include hy in
theorem sup : S.Shift z (x ⊔ y) (x' ⊔ y') := Laws.shift_sup hx hy

include hy in
theorem inf : S.Shift z (x ⊓ y) (x' ⊓ y') := Laws.shift_inf hx hy

include hy in
theorem dirDist_eq : dirDist x' y' = dirDist x y := by rw [dirDist, hx.size, (hx.inf hy).size]; rfl

include hy in
theorem le_iff : x' ≤ y' ↔ x ≤ y := by rw [← dirDist_eq_zero, hx.dirDist_eq hy, dirDist_eq_zero]

theorem plus {y y' : Cut V} (hy : S.Shift z y y') :
    S.Shift z (x ⊞ₑ y) (x' ⊞ₑ y') := Laws.shift_plus hx hy

theorem rect {y y' : Cut V} (hy : S.Shift z y y') :
    S.Shift z (x ⊠ y) (x' ⊠ y') :=
  (hx.plus (S.shift_bot z)).inf ((S.shift_bot z).plus hy)

theorem rat (hr : Ratl x) : Ratl x' := (Laws.shift_cost hx hr).1

theorem cost_eq (hr : Ratl x) : cost x' = z.R * cost x := (Laws.shift_cost hx hr).2

theorem put_eq (d : ℝ) : put x' ⊤ (z.R * d) = z.R * put x ⊤ d :=
  Laws.shift_put hx (S.shift_top z) rat_top le_top d

include hy in
lemma sigma_scale (h : Band x y) : H.sigma (layer x' y') =
    (H.sigma (layer x y)).map (z.R * ·) :=
  h.sigma_scale ⟨hx.rat h.lo, hy.rat h.hi, (hx.le_iff hy).mpr h.le⟩ z.R_pos
    (Laws.shift_put hx hy h.hi h.le)

lemma high (d : ℝ) : S.Shift z (high x d) (high x' (z.R * d)) :=
  Laws.shift_high hx d

end Shift

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp
