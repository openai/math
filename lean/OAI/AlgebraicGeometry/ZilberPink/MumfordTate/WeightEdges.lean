module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ProbeBand
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Extremes
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Width

/-!
# ReturnEstimates-edge obstruction and high-edge launching point
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid ValuedLattice Band

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ℝ} [Giant k] {b : ValuedLattice (sLog k)}
  {r : ★ℕ} {B c T v : ℕ} {N : ℕ → ℕ}
local notation "O" => ★ℤ_[2]
local notation "U" => Unit

lemma kickoff (W : ProbeInterval k r c T (N B)) (d : BandSelector k β v N b) :
    push (fall (ixOf U) W.J W.H)
      (d.run W.J ((mound k B).shift W.shift)) = ⊤ := by
  have hv : Valid k W.H := W.valid.mono d.huge.log.nonneg W.high
  have g : ((mound k B).shift W.shift).Good k :=
    mound_costs.good.shift ((level_lg ..).symm ▸ W.lim)
  rw [← restrict_hi W.high W.hi, d.window W.valid W.high g, d.shift hv mound_costs.good W.lim,
    d.hot (hv.slide W.lim) mound_costs W.send_bound, pull_top]

omit [Giant k] in
lemma unit_block {K : Band} (width : K.left (sLog k) < K.right (sLog k))
    {A : Wire} {f : Grid.Hom A (K.line Unit)} (s : f.Surj) :
    ¬ Arr (b:=b) f ⊤ ⊥ := by
  intro ar
  have a : size _ ≤ size _ := size_mono ar.push_le
  rw [push_top s, size_bot,size_top,mass_line] at a
  exact not_lt.mpr a (mul_pos (by simp) (sub_pos.mpr width))

lemma wall (W : ProbeInterval k r c T (N B)) (d : BandSelector k β v N b)
    (z : Matrix U U O) (u : IsUnit z) :
    ¬ Arr ((W.J.pMap z).comp (rise (ixOf U) W.H W.J)) ⊤ (d.run W.J (canopy k B)) := by
  have le : W.H.len = W.K.len := W.lenH.trans W.lenK.symm
  rw [← rise_comp _ le.le (len_mono W.low), ← Grid.Hom.comp_assoc,
    ← (twines_pMap z).1, Grid.Hom.comp_assoc, ← arr_pull, ← restrict_lo W.lo,
    d.window W.valid W.low canopy_costs.good, d.cold
      (W.valid.mono d.huge.log.nonneg W.low) canopy_costs W.catch_bound]
  obtain ⟨g,rfl⟩ := u
  exact unit_block W.width ((W.K.pMap_GL g).2.comp (rise_bij _ le).2)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
