module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Pairing.Spare
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.EnergyDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Sound
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.Pencil.BoxDom

/-!
# Pure unrestricted directions at large diagonals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open HMat Filter
open scoped RealInnerProductSpace

variable {T : Tower} {W : Coh}

/-- The unrestricted coordinates `u` have pure degree law at large diagonals. -/
structure Gleam (F : Pen T W.C) (m u : Finset ℕ) : Prop extends Spare F m u where
  shift : ∃ Q, ∀ᶠ q : ℚ in atTop, ∀ ⦃x : HMat ℕ⦄, x.Width u →
    let d := q • diagId F.supp
    W.slope (F.obj (d+x)) = (W.slope (F.obj d)).shift ⟪x, Q⟫

namespace Gleam
variable {F G H : Pen T W.C} {m u : Finset ℕ}

theorem pure (s : Gleam F m u) (t) :
    ∃ Q, Pure (F.over (mixedDom m u t)) u Q := by
  obtain ⟨Q,h⟩ := s.shift
  rw [s.supp] at h
  refine ⟨Q, fun b hb => ?_⟩
  obtain ⟨q,hq,hmem,le⟩ := (h.and ((mixedDom.eventually_diagId m u t).and
    (mixedDom.eventually_le_diagId hb.1.on))).exists
  refine ⟨_,hmem,le,fun x hx v => ?_⟩
  simp only [Pen.over, hq hx, SLaw.call_shift]

variable [W.Linear KB]


theorem of_reference [W.Metric] {Q} (r : Reference H u Q) : Gleam H ∅ u where
  toSpare := .full (by rw [r.supp,Finset.empty_union]) r.dom
  shift := by
    rw [r.supp,Finset.empty_union]
    refine ⟨Q,Eventually.of_forall fun q x hx => ?_⟩
    have slope {y} (hy : Width y u) : W.slope (H.obj y) = SLaw.dirac ⟪y, Q⟫ := by
      have h := r.mem (mixedDom.mem_empty_left.mpr hy)
      rw [(r.semi h).slope_eq, r.rank h]
      simp [SLaw.scale]
    have hd := (Width.diagId u).rat_smul q
    dsimp only
    rw [slope (hd.add hx), slope hd, inner_add_left, SLaw.shift, SLaw.dirac_mul]

variable (p : H.Product F G) (a : F.Sound W.Bundle) (b : G.Sound W.Bundle)
include p a b

variable [W.TensorCompat]
theorem left (s : Gleam F m u) : Gleam H (m ∪ G.supp) u where
  toSpare := by simpa using s.product (.empty b.domain) p
  shift := by
    obtain ⟨Q,h⟩ := s.shift
    refine ⟨Q, ?_⟩
    filter_upwards [h, a.domain.eventually_diag a.nonempty, b.domain.eventually_diag b.nonempty]
      with q h haf hbg x hx
    have hm := s.twist haf hx
    dsimp only
    rw [p.supp, diagId_union p.disjoint, smul_add, add_right_comm,
      p.obj hm hbg, p.obj haf hbg, W.slope_mul (a.all hm) (b.all hbg),
      W.slope_mul (a.all haf) (b.all hbg), h hx, SLaw.shift, SLaw.shift]
    ac_rfl


theorem right (s : Gleam G m u) : Gleam H (F.supp ∪ m) u where
  toSpare := by simpa using (Spare.empty a.domain).product s.toSpare p
  shift := by
    obtain ⟨Q,h⟩ := s.shift
    refine ⟨Q, ?_⟩
    filter_upwards [h, a.domain.eventually_diag a.nonempty, b.domain.eventually_diag b.nonempty]
      with q h haf hbg x hx
    have hm := s.twist hbg hx
    dsimp only
    rw [p.supp, diagId_union p.disjoint, smul_add, add_assoc,
      p.obj haf hm, p.obj haf hbg, W.slope_mul (a.all haf) (b.all hm),
      W.slope_mul (a.all haf) (b.all hbg), h hx, SLaw.shift, SLaw.shift]
    ac_rfl

end Gleam
end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
