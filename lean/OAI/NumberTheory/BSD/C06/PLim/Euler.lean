module

public import OAI.NumberTheory.BSD.C06.PLim.Change
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
import OAI.NumberTheory.BSD.C06.Poly.Topology

/-!
# Limits and Euler polynomials

Given transport, convergence of Euler polynomials needs just
one *uniform* good line on the source. No target strictness required.

For ultraproducts, conversely, convergence of (scaled) volume Euler polynomials
implies admission given a uniform good line.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BSD OAI.NumberTheory.RankCircuits.EC Filter Topology
open scoped ComplexOrder

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {E : Geo} {J : Scope} {W : Width}
variable {F : ∀ i, LexMod (widthChart E J) (C i)} {f : LexMod (widthChart E J) D}


variable {l : Filter ι}

theorem exists_eventually_good (h : ∀ᶠ i in l, (F i).GoodPD) :
    ∃ W, ∀ᶠ i in l, (F i).Good W := by
  obtain ⟨W, g, p⟩ := ((EP.eventually_goodWidthIn J).and (EP.eventually_pd J)).exists
  exact ⟨W, h.mono fun i e => e W g p⟩

variable [AG.stage.GradeAPI] [AG.stage.PDDAPI] [LexSiteAPI]

theorem eventually_eventually_good [l.NeBot] (h : ∀ᶠ i in l, (F i).Good W) :
    ∀ᶠ V in EP.tail J, ∀ᶠ i in l, (F i).Good V := by
  obtain ⟨_, g⟩ := h.exists
  filter_upwards [EP.eventually_goodWidthIn J, EP.eventually_sub_pd g.valid.2 g.valid.1.herm]
    with V v p
  exact h.mono fun _ e => e.of_pd v p

variable [EP.EulerAPI] {u : Ultrafilter ι} {s : ι → ℝ}

namespace LLink

variable (r : P.LLink F f)
include r

theorem tendsto_euler [l.NeBot] {v : ∀ i, (C i).Obj → ℝ} {w : D.Obj → ℝ}
    (hv : ∀ᶠ i in l, AdditiveInvariant (v i))
    (p : ∀ ⦃X x⦄, P.Link X x → Tendsto (fun i => s i * v i (X i)) l (𝓝 (w x)))
    (h : ∀ᶠ i in l, (F i).Good W) :
    Tendsto (fun i => s i • (F i).euler (v i)) l (𝓝 (f.euler w)) := by
  refine EP.tendsto_interpolate (Eventually.of_forall fun i =>
    ((F i).euler_on (v i)).smul _) ?_
  filter_upwards [eventually_eventually_good h] with V g
  refine (p (r.eval V)).congr' ?_
  filter_upwards [g, hv] with i t a
  rw [EP.Poly.smul_apply, (F i).euler_eval a t]

theorem tendsto_volEuler (p : P.Limit u s)
    (h : ∀ᶠ i in (u : Filter ι), (F i).Good W) :
    Tendsto (fun i => s i • (F i).volEuler) u (𝓝 f.volEuler) :=
  r.tendsto_euler (Eventually.of_forall fun _ => .vol) (fun _ _ => p.tendsto_vol) h

theorem tendsto_volEuler_one (p : P.Limit u)
    (h : ∀ᶠ i in (u : Filter ι), (F i).Good W) :
    Tendsto (fun i => (F i).volEuler) u (𝓝 f.volEuler) := by
  simpa only [Pi.one_apply, one_smul] using r.tendsto_volEuler p h

end LLink

namespace Ultra
variable [AG.stage.SetupAPI] [P.Exact] {Q : EP.Poly}

theorem lAdm_of_volEuler (p : P.Ultra u s)
    (h : ∀ᶠ i in (u : Filter ι), (F i).Good W)
    (t : Tendsto (fun i => s i • (F i).volEuler) u (𝓝 Q)) :
    P.LAdm F := by
  apply LAdm.of_cofinal
  intro U hu
  obtain ⟨V, v, e, g⟩ :=
    ((EP.eventually_goodWidthIn J).and ((EP.eventually_ge hu).and
      (eventually_eventually_good h))).exists
  obtain ⟨x, hx⟩ := exists_gt (Q V)
  refine ⟨V, v, e, p.adm ⟨x, ?_⟩⟩
  filter_upwards [g, (EP.Poly.tendsto_iff.mp t V).eventually (ge_mem_nhds hx)] with i hi ti
  rw [← (F i).volEuler_eval hi]
  simpa only [EP.Poly.smul_apply] using ti

theorem lAdm_of_volEuler_one (p : P.Ultra u)
    (h : ∀ᶠ i in (u : Filter ι), (F i).Good W)
    (t : Tendsto (fun i => (F i).volEuler) u (𝓝 Q)) :
    P.LAdm F :=
  p.lAdm_of_volEuler (Q := Q) h (by simp only [Pi.one_apply, one_smul]; exact t)

end Ultra
end OAI.NumberTheory.ShaFiniteness.Stage.Transport
