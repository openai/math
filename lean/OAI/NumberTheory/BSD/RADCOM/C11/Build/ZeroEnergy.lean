module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Agree
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Split
import OAI.NumberTheory.BSD.RADCOM.C11.Guarding.HBounds
import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Core
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Boundary
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Flow
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Shadow
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Neutrality from vanishing energy

At a column pair, if nonnegative comparison correction and zero
vertical limiting energy, the horizontal object is neutral.
For centered limits apply to single letters; to see vertical limiting
energy vanishes we compute it via *fixed* tests.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Build.Route
open Sheet Diag Filter Topology

private theorem neutral_lat {D : Coh} [D.Metric]
    {A : D.C.Ob} {X : D.G.Ob} (ha : D.Form A X) :
    let d := (D.D A).comap (Subtype.val : X.Lat → _)
    d.EFin → d.s ≤ 0 → D.Neutral A := by
  obtain ⟨ha,rfl⟩ := ha
  intro d hd h
  have hz : d.sigma = 0 := by
    simp [Deg.sigma, h.antisymm hd.s_nonneg]
  refine Coh.neutral_iff.mpr ⟨ha, ?_, fun x hx => ?_⟩
  · rw [← D.deg_full]
    have hh : |d.deg ⊤| ≤ 0 := by simpa [hz] using hd.abs_deg_top_le
    exact abs_nonpos_iff.mp hh
  · have hh := hd.deg_le (U := ⟨x, hx.le⟩) hx
    rw [hz, zero_mul] at hh
    exact hh

variable [UPTheory]
  {W T D D' : Coh} [W.Here] [T.Here] [D.Here] [D'.Here]
  [D.G.Linear KB] [D'.G.Linear KB] [D'.G.Linear ℂ]
  {ι : Type 1} {U : Ultrafilter ι} {u : Ultrafilter ℕ}
variable {β : Beta} {G : QGroup} {F : W.Strong T}
  {L : Joint U T D} {M : Joint u D D'}
  {b : Route β G F L M}
variable {N : Joint (jointU u U) T D'}
  {ν : Coh.Limit.Flatten Prod.mk (fun _ => T) (fun _ => L) M N}

namespace Pair
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (c : b.Pair I) (s : b.Landing ν)
variable (m : I → WaveMode G (ℕ × ι) PProbe)

theorem flow : Deg.Flow u (c.d m) (c.dlim m) := by
  rw [← funext (c.matrix_test m), ← c.mat_test]
  exact (c.limit m).test_flow (c.tendsto_test m) (c.test_nonneg m)

theorem tendsto_s : Tendsto (fun i => (c.d m i).s) u (𝓝 (c.dlim m).s) := by
  apply (c.flow m).tendsto_s
  rw [← funext (c.matrix_test m)]
  exact (c.tight m).test (c.limit m).toEINet (c.tendsto_test m) (c.test_nonneg m)

theorem neutral [Deg.CompareLimit] [FreeUl u]
    (hh : (c.dlim m).s = 0) (hc : 0 ≤ c.corrLim m) :
    D'.Neutral (s.r.ampObj c.A m) := by
  have hd := (c.flow m).fin
  have ha := s.valid.form_amp m c.A
  have hb : (c.horLim s m).EBase := ha.eBaseLat
  have h₀ : ⊥ ∈ c.S := c.vis_reg m hd.bot
  have h₁ : ⊤ ∈ c.S := c.vis_reg m hd.top
  obtain ⟨q, _⟩ := c.comparison s m
  refine neutral_lat ha (q.eFin β.pos h₀ h₁ hd hb) ?_
  apply nonpos_of_mul_nonpos_right _ (mul_pos (by norm_num : (0:ℝ) < 2) β.pos)
  have h := q.s_le β.pos h₀ h₁ hd hb
  rw [hh, mul_zero] at h
  exact (le_add_of_nonneg_left hc).trans h

theorem corrLim_zero (h : b.E = 0) : c.corrLim m = 0 := by
  simp [corrLim, h, Energy.Euler.correction_on, Energy.Euler.amp, Energy.Euler.word]

end Pair

theorem vanish_s (b : Route β G F L M)
    (hv : Plane.Vanish u b.w) (m : Unit → WaveMode G (ℕ × ι) PProbe) :
    (b.unitPair.dlim m).s = 0 := by
  let p := WaveCfg.probes (jointU u U) PProbe.translate m
  change (b.unitPair.dlim (fun i => .H (p i))).s = 0
  apply tendsto_nhds_unique (b.unitPair.tendsto_s _)
  rw [← EReal.toReal_zero]
  exact (EReal.tendsto_toReal (by simp) (by simp)).comp (hv p)

theorem Landing.neutral [Deg.CompareLimit] [FreeUl u] (s : b.Landing ν)
    (he : b.E = 0) (hv : Plane.Vanish u b.w)
    (m : WaveMode G (ℕ × ι) PProbe) :
    D'.Neutral (s.r.obj m) := by
  have eq : s.r.ampObj b.unitPair.A (fun _ => m) = s.r.obj m :=
    (s.valid.ampObj_oneCol _).trans (s.r.wordObj_unary _ ())
  rw [← eq]
  exact b.unitPair.neutral s _ (b.vanish_s hv _) (b.unitPair.corrLim_zero _ he).ge

end OAI.NumberTheory.BSD.RADCOM.C11.Build.Route
