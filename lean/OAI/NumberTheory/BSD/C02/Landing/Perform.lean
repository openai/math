module

public import OAI.NumberTheory.BSD.C02.Landing.Columns
public import OAI.NumberTheory.BSD.C02.Compare.Column
public import OAI.NumberTheory.BSD.C02.Pair.API
import OAI.NumberTheory.BSD.C02.Landing.Chorus

/-!
# Column duos are realized
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.C02
open Landing HeckeWeil.AR MeasureTheory

variable {B : Bench} {R : Run B} {v : B.V} {l : Gear} {I : Type 1} {D : Catalog Arena2}
variable {A : Row Time}

namespace Trial
variable (T : Trial R v l I) (c : Coda T.cv D)

theorem path_columns (b : Gamut B A) (h : b.Tame) {s : ℝ} (hs : 0 ≤ s) :
    T.path c (.columns B b) s =
      c.W.showcase 1 (T.columns b) (s • T.notes b h) := by
  rcases hs.eq_or_lt with rfl|hs
  · rw [path_zero, show (0:ℝ) • T.notes b h = 0 by ext; simp,
      c.W.showcase_zero _ (T.integral_columns _)]
  · rw [path_pos _ _ _ hs, T.right_columns b h, c.point_flute]

private theorem path_ray (b : Gamut B A) (h : b.Tame) :
    IsRay (T.path c (.columns B b)) := by
  intro s t hs ht
  rw [path_columns T c b h hs, path_columns T c b h ht,
    path_columns T c b h le_rfl, path_columns T c b h zero_le_one]
  exact c.W.showcase_speed ..

private theorem path_displ (b : Gamut B A) (h : b.Tame) {μ : Measure ℝ}
    (hμ : Empirical timeF (-(b.pitch h)) μ) :
    displ (T.path c (.columns B b) 1) 0 = μ := by
  rw [T.path_columns c b h zero_le_one, ← c.W.showcase_zero _ (T.integral_columns b)]
  apply c.W.showcase_displ
  rw [show (0 : Pitch _) - (1:ℝ) • T.notes b h = - T.notes b h by ext; simp]
  exact hμ.retime T.tendsto_time

private theorem mist_ext {K : Type} {U : Ultrafilter I} {E : Slot} {A : Row I}
    {x : Stream K E A} (hx : x.Near U) {y : Mist U K E A} (h : x = y.val) :
    Mist.mk x hx = y := by
  cases h
  rfl

private theorem left_mist (b : Gamut B A) (h : b.Tame) (s : ℝ)
    (hne : (T.left (.columns B b) s).Near T.uf) :
    Mist.mk _ hne = flute (T.columns b).symm.transpose (s • (-T.notes b h)) := by
  exact mist_ext _ (T.left_columns b h s)

private theorem right_mist (b : Gamut B A) (h : b.Tame) (s : ℝ)
    (hne : (T.right (.columns B b) s).Near T.uf) :
    Mist.mk _ hne = flute (T.columns b) (s • T.notes b h) := by
  exact mist_ext _ (T.right_columns b h s)

end Trial

private theorem performs_columns [PairAPI] (R : Run B) (b : Gamut B A) (h : b.Tame)
    {μ : Measure ℝ} (hμ : Empirical timeF (-(b.pitch h)) μ) :
    Duo.Performs R (.columns B b) μ where
  left T _ _ := by rw [T.left_columns b h]; exact Mist.near _
  right T _ _ := by rw [T.right_columns b h]; exact Mist.near _
  align T _ c L _ := by
    rw [T.left_mist b h, T.right_mist b h,
      show L • (- T.notes b h) = -(L • T.notes b h) by ext; simp]
    exact flute_aligned c.kit ..
  ray T _ c := T.path_ray c b h
  one T _ c := T.path_displ c b h hμ
  q T _ c _ hL _ hJ := by
    rw [T.left_mist b h]
    exact flute_voice c.kit (T.integral_columns b) (hμ.retime T.tendsto_time) hJ hL
  exp_pos _ _ _ _ _ := hμ.exp_pos _

theorem columnAPI [PairAPI] : ColumnAPI where
  realized {B} R {A} b h := by
    obtain ⟨μ, hμ⟩ := exists_empirical timeUF (-(Gamut.pitch b h))
    exact ⟨μ, performs_columns R b h hμ⟩

end OAI.NumberTheory.BSD.C02
