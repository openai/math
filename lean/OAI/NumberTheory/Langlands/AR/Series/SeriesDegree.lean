module

public import OAI.NumberTheory.Langlands.AR.Series.SeriesLimit
public import OAI.NumberTheory.Langlands.RankRelax
import OAI.NumberTheory.Langlands.AR.Determinant
import Mathlib.Data.EReal.Inv

/-!
# Relaxed degree on limit rows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Series

open Filter hiding map_top map_bot map_inf
open scoped Topology

variable {I J : Type} {n : I → ℝ} (s : Series n J) [Serre.Available.{0}]
  {X Y : s.rows.cat}

omit [Serre.Available] in
def rawD (X : s.rows.cat) (i : J) (u : Sb ((s.R i).gen (s.eval i X))) : EReal :=
  s.k i * (s.R i).d (s.eval i X) u

def d (X : s.rows.cat) : Sb (s.gen X) → EReal :=
  (s.g X).envelope (s.rawD X)

omit [Serre.Available] in
private theorem exists_lim {J : Type} (u : UFrame J) (f : J → EReal) :
    ∃ z, Tendsto f u.f (𝓝 z) :=
  ⟨_, (u.ultra.map f).le_nhds_lim⟩

theorem le_d {f : J → EReal} {z : EReal} (hz : Tendsto f s.U.f (𝓝 z))
    (x) (hx : ∀ i, f i ≤ s.rawD X i (x i)) :
    z ≤ s.d X (s.g X x) := by
  obtain ⟨_, h⟩ := exists_lim s.U (fun i => s.rawD X i (x i))
  exact (le_of_tendsto_of_tendsto' hz h hx).trans ((s.g X).le_envelope _ x h)

variable [s.U.CI]

theorem attains (U : Sb (s.gen X)) :
    ∃ x, s.g X x = U ∧ Tendsto (fun i => s.rawD X i (x i)) s.U.f (𝓝 (s.d X U)) :=
  (s.g X).attains_envelope _ (s.g_surj X) U

theorem usc (U : Sb (s.gen X)) (r : ℝ) (h : s.d X U < r) :
    ∃ ε > 0, ∀ V, (len _).sbDist U V < ε → s.d X V < r := by
  obtain ⟨ε, hε, hu⟩ := (s.g X).usc_envelope _ (s.g_surj X) U h
  exact ⟨ε, hε, fun V hv => hu V (by change dist U V < _; rwa [Sb.dist_eq])⟩

namespace Nonpos

variable {s} (h : s.Nonpos)
include h

theorem d_nonpos (U : Sb (s.gen X)) : s.d X U ≤ 0 := by
  obtain ⟨x, _, hx⟩ := s.attains U
  exact le_of_tendsto' hx fun i =>
    mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (s.pos i).le) (h i _ _)

theorem d_top (X : s.rows.cat) : s.d X ⊤ = 0 := by
  refine (h.d_nonpos _).antisymm ?_
  rw [← map_top (s.g X)]
  exact s.le_d (s.admit X).top _ (fun _ => le_rfl)

theorem d_bot (X : s.rows.cat) : s.d X ⊥ = 0 := by
  refine (h.d_nonpos _).antisymm ?_
  rw [← map_bot (s.g X)]
  refine s.le_d tendsto_const_nhds _ (fun i => ?_)
  change 0 ≤ _ * (s.R i).d _ ⊥
  rw [AR.d_bot, mul_zero]

theorem d_lt_top (U : Sb (s.gen X)) : s.d X U < ⊤ :=
  (h.d_nonpos U).trans_lt (by simp)

end Nonpos

omit [Serre.Available] in
theorem add_limit {J : Type} {f g : J → EReal} {x y : EReal} {l : Filter J}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) (hx : x < ⊤) (hy : y < ⊤) :
    Tendsto (fun i => f i + g i) l (𝓝 (x+y)) :=
  (EReal.continuousAt_add (p := (x,y)) (.inl hx.ne) (.inr hy.ne)).tendsto.comp
    (hf.prodMk_nhds hg)

namespace Nonpos

variable {s} (h : s.Nonpos)
include h

theorem le_d_add {f : J → EReal} {z : EReal} (hz : Tendsto f s.U.f (𝓝 z))
    (x y) (hxy : ∀ i, f i ≤ s.rawD X i (x i) + s.rawD Y i (y i)) :
    z ≤ s.d X (s.g X x) + s.d Y (s.g Y y) := by
  obtain ⟨a, ha⟩ := exists_lim s.U (fun i => s.rawD X i (x i))
  obtain ⟨b, hb⟩ := exists_lim s.U (fun i => s.rawD Y i (y i))
  have a' := s.le_d ha x (fun _ => le_rfl)
  have b' := s.le_d hb y (fun _ => le_rfl)
  refine le_trans ?_ (add_le_add a' b')
  exact le_of_tendsto_of_tendsto' hz (add_limit ha hb
    (a'.trans_lt (h.d_lt_top _)) (b'.trans_lt (h.d_lt_top _))) hxy

theorem d_push (f : Mor X Y) (U : Sb (s.gen X)) :
    s.d X U ≤ s.d Y ((s.gen.map f).push U) + s.d X (U ⊓ (s.gen.map f).ker) := by
  obtain ⟨x, rfl, hx⟩ := s.attains U
  rw [← s.g_push, ← Mor.pull_bot, ← map_bot (s.g Y), ← s.g_pull, ← map_inf]
  refine h.le_d_add hx _ _ (fun i => ?_)
  simp only [rawD, Pi.inf_apply, Pi.bot_apply, Mor.pull_bot]
  have hk := EReal.coe_nonneg.mpr (s.pos i).le
  rw [← EReal.left_distrib_of_nonneg_of_ne_top hk (EReal.coe_ne_top _)]
  exact mul_le_mul_of_nonneg_left ((s.R i).d_push ((s.eval i).map f) (x i)) hk

theorem le_push (f : Mor X Y) (U : Sb (s.gen X)) :
    s.d X U ≤ s.d Y ((s.gen.map f).push U) :=
  (h.d_push f U).trans (add_le_of_nonpos_right (h.d_nonpos _))

theorem d_iso (e : IsoA X Y) (U : Sb (s.gen X)) :
    s.d Y ((s.gen.map e.hom).push U) = s.d X U := by
  refine le_antisymm ?_ (h.le_push _ _)
  apply (h.le_push e.inv _).trans
  rw [← Mor.seq_push, ← s.gen.map_seq, e.hom_inv, s.gen.map_aid, Mor.aid_push]

end Nonpos

end OAI.NumberTheory.Langlands.AR.Series
