module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsPanelBody -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

-- internal

/-!
# Settings variation with a uniform cost for all output derivatives

Since channel actuators meet fixed derivative bounds, the cost in a
symbol estimate for the readings themselves also bounds all output
derivatives, up to constants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

noncomputable section

open Set Filter Topology

section
variable {s : Settings} {t P d : ℝ} {W : Set (X 4)} {x : X 4}

public theorem PanelAt.varFreeze_off (h : PanelAt s t P d W)
    (hx : x ∉ W ∨ ∃ m : ℤ, x 0 = t + m * P) (g v : TenF) :
    ((s.repeated t P).varFreeze g v).data =ᶠ[𝓝 x] 0 := /-impl-/ by
  have quiet := h.channels.mist_repeated (t := t) h.scale (h.seamed.off_window h.repeats hx)
  rw [← Frozen.data_zero]
  exact quiet.ev.mono fun _ e => e.var g v

public theorem PanelAt.varFreeze_cd (h : PanelAt s t P d W) (g v : TenF) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) ((s.repeated t P).varFreeze g v).data := /-impl-/ by
  have z := h.seamed
  refine contDiff_iff_contDiffAt.mpr fun _ =>
    Frozen.data_cAt (CAt.lower (z.aux.cd v).contDiffAt le_top) ?_
      (((z.cap.cd v).sub (z.constraint.cd _)).contDiffAt)
  rw [var_lam]
  exact contDiffAt_const
end

-- begin internal

section

open Gauge Cyl

variable {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Gauge} {s : ℋ Settings} {t P d : ℋ ℝ} {W : ℋ (Set (X 4))}
  {x : ℋ (X 4)}
local notation:max "T(" t ")" => (X.cons t (0 : X 3))

/-! ## Keeping a common price across an entire slab -/

def blockCost (P : ℝ) (m : ℤ) (cs : List (Channel ι E)) (u) :=
  sSup (insert 0 ((fun c : Channel ι E => ‖c.read (shift (m * P) u)‖) '' {c | c ∈ cs}))

def panelSlab (t P : ℝ) (W : Set (X 4)) (m : ℤ) :=
  {y ∈ W | y 0 - m * P ∈ Ioo t (t + P)}

variable {m : ℋ ℤ} {w : ℋ ℝ}

theorem Panel.slab_closed (h : Panel s t P d W) (m : ℋ ℤ) :
    Panel.ClosedRegion t P d W (panelSlab t P W m) := by
  refine ⟨.all (fun hx => hx.1), ?_⟩
  intro x y hx hy
  evt [h.setup, hx, hy] with h hx hy
  exact ⟨hy.1, scan_slab h.pos h.delay m ⟨hx.2.1.le, hx.2.2⟩ hy⟩

section
variable {V : ℋ (Set (X 4))} {cs : ℋ (List (Channel ι E))}
    {u : ℋ (X 4 → ι → ℝ)}
    (h : Soft G cs) (hr : Ev (RepeatOn ⊤ V d t P cs))
include h hr

theorem Soft.on_slab (hx : Ev (x 0 - m * P ∈ Icc t (t + P)))
    (hb : Ev (blockCost P m cs u ≤ w)) :
    G.Sym ⊤ (ER.responseRep t P cs u) x 1 w := by
  have g : G.Sym ⊤ (ER.response cs (shift (m * P) u)) (x + -T(m * P)) 1 w := by
    apply h.response (hr.mono fun h => h.toChannelsOn)
    intro c hc _
    apply Dom.of_le
    evt [hb, hc]
    refine le_trans ?_ (hb.trans (le_abs_self _))
    exact le_csSup (((cs.finite_toSet.image _).insert 0).bddAbove)
      (mem_insert_of_mem _ ⟨c, hc, rfl⟩)
  apply g.translate.congr
  evt [hr, hx]
  filter_upwards [hr.trans_uniform m hx] with y hy
  simpa only [sub_eq_add_neg] using hy u

theorem Soft.cost_dom (hw : Ev (repeatSet P V ⊆ W))
    (hu : ∀ y : ℋ (X 4), Ev (y ∈ panelSlab t P W m) → G.Dom (u y) w) :
    G.Dom (blockCost P m cs u) w := by
  have hh (c : ℋ (Channel ι E)) (hc : Ev (c ∈ cs)) :
      G.Dom (c.read (shift (m * P) u)) w := by
    refine h.read hc ?_ ?_
    · evt [hr, hc]
      exact ⟨(hr.sensorCD _ hc).continuous, hr.sensorCompact _ hc⟩
    intro y hy
    apply hu (y + T(m * P))
    evt [hr, hw, hc, hy]
    have hv := hr.sensorSupp _ hc hy
    exact ⟨hw ⟨m, y, hv, rfl⟩, by rw [tick_time, add_sub_cancel_right]; exact hr.window _ hv⟩
  have att : Ev (blockCost P m cs u = 0 ∨
      ∃ c ∈ cs, ‖c.read (shift (m * P) u)‖ = blockCost P m cs u) := by
    evt []
    exact (insert_nonempty _ _).csSup_mem
      ((cs.finite_toSet.image (fun c => ‖c.read (shift (m * P) u)‖)).insert 0)
  rcases Ev.or_iff.mp att with e | e
  · exact Dom.zero.congr (e.mono fun h => h.symm)
  · obtain ⟨c, hc⟩ := Ev.exists_iff.mp e
    obtain ⟨mem, eq⟩ := Ev.and_iff.mp hc
    exact (hh c mem).norm.congr eq

end
end

-- end internal

/-- Uniform cost on the m'th slab. -/
public def Settings.amp (s : Settings) (t P : ℝ) (g v : TenF) (m : ℤ) : ℝ := /-impl-/
  max (blockCost P m s.auxCh v)
    (max (blockCost P m s.cap v) (blockCost P m s.constraint ((s.repeated t P).linC g v)))

namespace Panel

variable {s : ℋ Settings} {t P d : ℋ ℝ} {W : ℋ (Set (X 4))} {m : ℋ ℤ}

public theorem amp_sym (h : Panel s t P d W) {x : ℋ (X 4)}
    (hx : Ev (x 0 - m * P ∈ Icc t (t + P))) (g v : ℋ TenF) :
    ordinary.Sym ⊤ ((s.repeated t P).varFreeze g v).data x 1 (s.amp t P g v m) := /-impl-/ by
  refine var_sym_data
    (h.soft.aux.on_slab (h.seamed.mono fun s => s.aux) hx ?_)
    (h.soft.cap.on_slab (h.seamed.mono fun s => s.cap) hx ?_)
    (h.soft.con.on_slab (h.seamed.mono fun s => s.constraint) hx ?_)
  · exact .all (le_max_left ..)
  · exact .all (le_max_of_le_right (le_max_left ..))
  · exact .all (le_max_of_le_right (le_max_right ..))

public theorem amp_dom (h : Panel s t P d W) {G : Gauge} {g v : ℋ TenF} {w : ℋ ℝ}
    (hg : ∀ y : ℋ (X 4), Ev (y ∈ W ∧ y 0 - m * P ∈ Ioo t (t + P)) →
      G.Sym 1 g y 1 1 ∧ Ev (Temporal (tensor g y)) ∧
      G.Dom (temporalSize (tensor g y)) 1)
    (hv : ∀ y : ℋ (X 4), Ev (y ∈ W ∧ y 0 - m * P ∈ Ioo t (t + P)) →
      G.Sym 1 v y 1 w) :
    G.Dom (s.amp t P g v m) w := /-impl-/ by
  exact (h.soft.aux.cost_dom (h.seamed.mono fun s => s.aux) h.repeats
    (fun y hy => (hv y hy).val)).max
    ((h.soft.cap.cost_dom (h.seamed.mono fun s => s.cap) h.repeats
        (fun y hy => (hv y hy).val)).max
      (h.soft.con.cost_dom (h.seamed.mono fun s => s.constraint) h.repeats
        (fun _ hy => h.lin_bound (h.slab_closed m) hg hv hy)))

end Panel

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
