module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Dilation
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Basis
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Vanishing
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FinitePush
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Projection
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SurjSections

/-!
# Sections vanishing at corners on the dilation

The conormal line for a corner along D is trivial on that corner;
the conormal line for D there is the pullback of Δ. This isolates
a loss linear in depth and independent of the corner length.
-/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Dilation

variable {k : Type} [Field k] {d : ℕ} (L : Dilation k d)

attribute [local instance] integral projective IsProjective.isProper

open BFlag ModSh

noncomputable section

private abbrev corner (b : Side) (m n : ℕ) :=
  L.F.κι b m n ≫ L.F.ι m ≫ L.π

public lemma _root_.OAI.NumberTheory.Transcendence.ModSh.subsingleton_sections_fwd_twist
    {X Y : Scheme.{0}} (M : X.Mod) (f : X ⟶ Y) (A : Y.Line) :
    Subsingleton ((M.fwd f).twist A).Sections ↔
      Subsingleton (M.twist (f.lineMap A)).Sections := by
  rw [(fwdTwist M f A).sections.toEquiv.subsingleton_congr]
  exact (_root_.Equiv.ofBijective _ ((isPush_counit _ f).bijective_sections)).subsingleton_congr

variable {E : (L.F.D 1).Mod}

private lemma thin_neg (hE : E.VB) (b : Side) :
    ∃ c : ℤ, ∀ A : L.B.Line, A.degree L.β < c →
      ∀ n, Subsingleton
        ((E.pb (L.F.κι b 1 n)).twist ((L.corner b 1 n).lineMap A)).Sections := by
  obtain ⟨_, _⟩ := L.over.finite_flat_corner b 1 1
  have := LocallyOfFiniteType.isLocallyNoetherian L.β
  obtain ⟨c, hc⟩ := ((hE.pb (L.F.κι b 1 1)).fwd (L.corner b 1 1)).exists_vanish_of_degree
    L.β L.dim.le
  refine ⟨c, ?_⟩
  intro A hA n
  by_cases hn : n = 0
  · subst n
    refine ⟨fun s t => ?_⟩
    ext x
    exact (((L.F.reg_axisD b 1).thick 0).nonunit x (by simp)).elim
  have hn' : 1 ≤ n := Nat.pos_of_ne_zero hn
  let i : L.F.K b 1 1 ⟶ L.F.K b 1 n := (L.F.D 1).thickIncl _ hn'
  have w : i ≫ L.F.κι b 1 n = L.F.κι b 1 1 := Scheme.thickIncl_ι ..
  have ha := (L.F.reg_axisD b 1).pull (L.F.κι b 1 n)
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, show L.F.κι b 1 n ≫ L.F.ι 1 =
    L.F.inc b 1 n from rfl, inc_H] at ha
  apply ((hE.pb _).powFlat_scalar L.over.powFlat_axisK).sections_twist ha
    ((L.F.reg_axisD b 1).thickIncl_one hn')
    ((E.pbComp ..).symm.trans (E.pbCongr w))
  intro _ _
  rw [one_zpow, one_mul, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
    corner, ← Category.assoc, w]
  exact (subsingleton_sections_fwd_twist ..).mp (hc A hA)

private lemma corner_reg (b : Side) (m n : ℕ) :
    ((L.corner b m n).lineMap (L.Δ⁻¹)).Reg (L.F.xK b m n) := by
  have e := congrArg (L.F.inc b m n).lineMap L.ratio
  rw [map_div, inc_H, one_div, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
    inc, Category.assoc] at e
  rw [corner, map_inv, ← e, inv_inv]
  exact L.F.reg_x.pull _

public lemma corner_neg (hE : E.VB) (b : Side) :
    ∃ c : ℤ, ∀ (m : ℕ) (hm : 0 < m) (M : (L.F.D m).Mod), M.VB →
      (M.pb (L.X.thickIncl L.F.x hm)).Equiv E →
      ∀ A : L.B.Line, m * L.Δ.degree L.β + A.degree L.β < c →
        ∀ n, Subsingleton
          ((M.pb (L.F.κι b m n)).twist
            ((L.F.κι b m n ≫ L.F.ι m ≫ L.π).lineMap A)).Sections := by
  obtain ⟨c, hc⟩ := L.thin_neg hE b
  refine ⟨c, ?_⟩
  intro m hm M hM e A hA n
  let j := L.X.thickIncl L.F.x hm
  have hh : (L.F.κι b 1 n).IsHypersurface (j.rawMap (L.F.axisD b m ^ n)) := by
    rw [map_pow, axisD, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, Scheme.thickIncl_ι]
    exact (L.F.reg_axisD b 1).thick n
  obtain ⟨i, sq⟩ := ((L.F.reg_axisD b m).thick n).exists_pullback hh
  have hi : i.IsHypersurface (L.F.xK b m n) := by
    rw [xK, inc, Scheme.Hom.comp_rawMap, RingHom.comp_apply]
    exact (L.F.reg_x.thickIncl_one hm).pull sq.flip
  have w : i ≫ L.corner b m n = L.corner b 1 n := by
    rw [corner, sq.w_assoc, ← Category.assoc j, Scheme.thickIncl_ι]
  let t : ((M.pb (L.F.κι b m n)).pb i).Equiv (E.pb (L.F.κι b 1 n)) :=
    (M.pbComp ..).symm.trans ((M.pbCongr sq.w).trans ((M.pbComp ..).trans (e.pb _)))
  apply ((hM.pb _).powFlat_scalar L.over.powFlat_xK).sections_twist
    (L.corner_reg b m n) hi t ((L.corner b m n).lineMap A)
  intro a ha
  rw [← map_zpow, ← map_mul, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, w,
    zpow_neg, inv_zpow, inv_inv]
  apply hc
  rw [LineBundle.degree_mul _ L.dim.le, LineBundle.degree_zpow _ L.dim.le]
  have := mul_le_mul_of_nonneg_right (show (a:ℤ) ≤ m by omega) L.nonneg
  omega

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.Dilation
