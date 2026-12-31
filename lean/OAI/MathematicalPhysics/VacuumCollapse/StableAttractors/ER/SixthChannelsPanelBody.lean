module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsReadBody
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsReadAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits

/-!
# Settings estimates from scan pricing

* Window, seam and support bookkeeping for repeated laws.
* Base fields: control on the whole tube by periodicity and compactness.
* Response bounds, including for the constraint on regions closed
  under taking scans (for pricing the second layer of readings).

Internal tools, feeding e.g. Fixed and Station.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Filter Topology Gauge Cyl

variable {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation:max "T(" t ")" => (X.cons t (0 : X 3))

/-! ## Through seams; spatial support -/

section Exact

variable {t P d : ℝ} {V W : Set (X 4)} {s : Settings} {x : X 4}

variable {U : Set (X 4)} {d' : ℝ} {k : ℕ∞} {c : Channel ι E}

theorem Channel.Good.shorten (h : c.Good k V d) (hle : d' ≤ d) : c.Good k V d' :=
  { h with delay := fun x hx y hy => (add_le_add le_rfl hle).trans (h.delay x hx y hy) }

theorem Channel.Good.region (h : c.Good k V d) (h' : c.Good k W d')
    (hu : V ∩ W ⊆ U) : c.Good k U d :=
  { h with
    sensorSupp := fun _ hx => hu ⟨h.sensorSupp hx, h'.sensorSupp hx⟩
    actSupp := fun _ hx => hu ⟨h.actSupp hx, h'.actSupp hx⟩ }

theorem Settings.Seamed.freeze_congr_global (h : s.Seamed k V d t P)
    (hw : repeatSet P V ⊆ W)
    {u v : TenF} (he : ∀ x ∈ W, u =ᶠ[𝓝 x] v) :
    (s.repeated t P).freeze u = (s.repeated t P).freeze v := by
  have m := Match.at0_iff.mpr he
  have hC := (h.localize (fun _ _ _ hx => hw hx.1)).C m
  simp only [Law.freeze, Law.pre, Settings.repeated]
  refine (Frozen.mk.injEq ..).mpr ⟨congrArg (_ + ·) (h.aux.congr (m.eqOn.mono hw)), rfl, ?_⟩
  exact congrArg₂ _ (congrArg (_ + ·) (h.cap.congr (m.eqOn.mono hw)))
    (h.constraint.congr (hC.eqOn.mono hw))

theorem cap_empty (h : s.cap = []) (t P : ℝ) : (s.repeated t P).cap = 0 := by
  funext u x
  simp [Settings.repeated, h, responseRep, shift, response_nil]

theorem ends_nil (hs : s.scale = []) (a b : ℝ) : s.ScaleEnds a b := by
  intro _ hc
  rw [hs] at hc
  exact (List.not_mem_nil hc).elim

theorem window_repeats (hv : V ⊆ W) (hp : Periodic (fun x => x ∈ W) P) :
    repeatSet P V ⊆ W := by
  rintro _ ⟨m, x, hv', rfl⟩
  exact (hp.int_mul m x).mpr (hv hv')

theorem Settings.Seamed.off_window (h : s.Seamed k V d t P) (hw : repeatSet P V ⊆ W)
    (hx : x ∉ W ∨ ∃ m : ℤ, x 0 = t + m * P) : ∀ n : ℤ, x + T(n * P) ∉ V := by
  suffices ∀ n : ℤ, x - T(n * P) ∉ V from
    fun n => by simpa [tick_neg] using this (-n)
  intro n hv
  rcases hx with hx | ⟨m, hx⟩
  · exact hx (hw ⟨_, _, hv, (sub_add_cancel ..).symm⟩)
  · have wm : x 0 - m * P = t := by rw [hx, add_sub_cancel_right]
    have wn : x 0 - n * P ∈ Ioo t (t + P) := h.window _ hv
    have im : x 0 - m * P ∈ Ico t (t + P) := by
      rw [wm]; exact left_mem_Ico.mpr (lt_add_of_pos_right _ h.pos)
    rw [← shiftBlock_eq h.pos m im,
      shiftBlock_eq h.pos n (Ioo_subset_Ico_self wn)] at wm
    exact wn.1.ne' wm

theorem var_lam (s : Settings) (t P g v) :
    ((s.repeated t P).varFreeze g v).lam = 0 :=
  funext fun _ => mul_zero _

abbrev panel_window (t P : ℝ) (W : Set (X 4)) := W ∩ {x | x 0 ∈ Ioo t (t + P)}

theorem PanelAt.seamed (h : PanelAt s t P d W) :
    s.Seamed ⊤ (panel_window t P W) d t P :=
  ⟨h.pos, fun _ hx => hx.2, h.channels, ends_nil h.scale _ _⟩

theorem PanelAt.repeats (h : PanelAt s t P d W) :
    repeatSet P (panel_window t P W) ⊆ W :=
  window_repeats inter_subset_left h.patch

end Exact

/-! ## Regular fields and list bounds -/

variable {G : Gauge} {s : ℋ Settings} {t P d : ℋ ℝ} {W : ℋ (Set (X 4))}
  {x : ℋ (X 4)}

theorem base_fields_sym (hx : Ev (x ∈ tube 1)) (hf : ∃ s₀ : Settings, Ev (s = s₀))
    (h : Ev (0 < P ∧ s.Periodic P ∧ s.RegBase ⊤ (tube 1))) :
    G.Sym ⊤ s.base.a x 1 1 ∧ G.Sym ⊤ s.base.f x 1 1 := by
  obtain ⟨s₀, e⟩ := hf
  obtain ⟨P, hp, per, reg⟩ :
      ∃ P : ℝ, 0 < P ∧ s₀.Periodic P ∧ s₀.RegBase ⊤ (tube 1) := by
    apply Ev.const_iff.mp
    evt [h, e]
    rw [e] at h
    exact ⟨_, h⟩
  constructor
  · refine (Periodic.sym_tube (congrFun per.base_a) hp (fun _ => Ports.base_a reg) hx).congr ?_
    evt [e]; rw [e]
  · refine (Periodic.sym_tube (f := s₀.base.f) (congrFun per.f) hp reg.f hx).congr ?_
    evt [e]; rw [e]

/-- Softness of all contributing lists. -/
structure SoftPanel (G : Gauge) (s : ℋ Settings) : Prop where
  aux : Soft G s.auxCh
  cap : Soft G s.cap
  con : Soft G s.constraint

theorem SoftPanel.of_fixed (hf : ∃ s₀ : Settings, Ev (s = s₀))
    (h : Ev (s.Channels ⊤ W d)) (hs : Ev (s.scale = [])) : SoftPanel G s := by
  obtain ⟨s₀, e⟩ := hf
  have fixed {A : Type} (f : Settings → A) : ∃ l : A, Ev (f s = l) :=
    ⟨_, e.mono fun e => congrArg f e⟩
  exact
    { aux := .of_fixed (fixed Settings.auxCh) (h.mono fun h => h.auxCh_on)
        ((h.and hs).mono fun ⟨h, hs⟩ => h.compact_aux hs)
      cap := .of_fixed (fixed Settings.cap) (h.mono fun h => h.cap_on)
        (h.mono fun h _ m => (h.cap _ m).actCompact)
      con := .of_fixed (fixed Settings.constraint) (h.mono fun h => h.constraint_on)
        (h.mono fun h _ m => (h.constraint _ m).actCompact) }

/-- Packaging the variation responses. -/
theorem var_sym_data {v g : ℋ TenF} {w : ℋ ℝ}
    (ha : G.Sym ⊤ ((s.repeated t P).ia v) x 1 w)
    (hb : G.Sym ⊤ ((s.repeated t P).cap v) x 1 w)
    (hc : G.Sym ⊤ ((s.repeated t P).ic ((s.repeated t P).linC g v)) x 1 w) :
    G.Sym ⊤ ((s.repeated t P).varFreeze g v).data x 1 w := by
  refine Frozen.data_sym (ha.lower le_top) ?_ (hb.sub hc)
  exact .congr .zero (.all (.of_eq (var_lam ..)))

/-! ## Estimates in concert -/

namespace Panel

variable (h : Panel s t P d W)
include h

theorem base_fields (hx : Ev (x ∈ tube 1)) :
    G.Sym ⊤ s.base.a x 1 1 ∧ G.Sym ⊤ s.base.f x 1 1 :=
  base_fields_sym hx h.fixed (h.setup.mono fun h => ⟨h.pos, h.periodic, h.reg⟩)

theorem seamed : Ev (s.Seamed ⊤ (panel_window t P W) d t P) :=
  h.setup.mono fun h => h.seamed

theorem repeats : Ev (repeatSet P (panel_window t P W) ⊆ W) :=
  h.setup.mono fun h _ hz => h.repeats hz

theorem soft : SoftPanel G s :=
  .of_fixed h.fixed (h.setup.mono fun h => h.channels) (h.setup.mono fun h => h.scale)

variable {w : ℋ ℝ}

theorem ia_bound {g : ℋ TenF}
    (hg : ∀ y : ℋ (X 4), Ev (y ∈ scan t P d W x) → G.Dom (g y) w) :
    G.Sym ⊤ ((s.repeated t P).ia g) x 1 w :=
  h.soft.aux.scan_sym (h.seamed.mono fun s => s.aux) h.repeats hg

theorem cap_bound {g : ℋ TenF}
    (hg : ∀ y : ℋ (X 4), Ev (y ∈ scan t P d W x) → G.Dom (g y) w) :
    G.Sym ⊤ ((s.repeated t P).cap g) x 1 w :=
  h.soft.cap.scan_sym (h.seamed.mono fun s => s.cap) h.repeats hg

theorem ic_bound {g : ℋ VecF}
    (hg : ∀ y : ℋ (X 4), Ev (y ∈ scan t P d W x) → G.Dom (g y) w) :
    G.Sym ⊤ ((s.repeated t P).ic g) x 1 w :=
  h.soft.con.scan_sym (h.seamed.mono fun s => s.constraint) h.repeats hg

variable {g v : ℋ TenF}

/-- Transitive stencil pricing. R can be a scan, or a whole window. -/
structure ClosedRegion (t P d : ℋ ℝ) (W R : ℋ (Set (X 4))) : Prop where
  subset : Ev (R ⊆ W)
  closed {x y : ℋ (X 4)} : Ev (x ∈ R) → Ev (y ∈ scan t P d W x) → Ev (y ∈ R)

theorem scan_closed (x : ℋ (X 4)) :
    ClosedRegion t P d W (scan t P d W x) := by
  refine ⟨.all (fun hy => hy.1), ?_⟩
  intro y z hy hz
  evt [h.setup, hy, hz] with h hy hz
  exact scan_trans h.pos h.delay hy hz

variable {R : ℋ (Set (X 4))} (hr : ClosedRegion t P d W R)
    (hg : ∀ y : ℋ (X 4), Ev (y ∈ R) →
      G.Sym 1 g y 1 1 ∧ Ev (Temporal (tensor g y)) ∧
      G.Dom (temporalSize (tensor g y)) 1)
include hr hg

private theorem a_bound (hx : Ev (x ∈ R)) :
    G.Dom (((s.repeated t P).pre g).a x) 1 := by
  have xt : Ev (x ∈ tube 1) := by
    evt [hx, hr.subset, h.setup] with hx e h
    exact h.subset (e hx)
  refine (h.base_fields (G := G) xt).1.val.add (h.ia_bound ?_).val
  intro y hy
  exact (hg y (hr.closed hx hy)).1.val

theorem C_bound (hx : Ev (x ∈ R)) :
    G.Dom ((s.repeated t P).C g x) 1 :=
  let ⟨hs, ht, hz⟩ := hg x hx
  Frozen.C_dom hs ⟨ht, hz⟩ (h.a_bound hr hg hx)

theorem lin_bound (hv : ∀ y : ℋ (X 4), Ev (y ∈ R) → G.Sym 1 v y 1 w)
    (hx : Ev (x ∈ R)) :
    G.Dom ((s.repeated t P).linC g v x) w := by
  obtain ⟨hs, ht, hz⟩ := hg x hx
  refine Frozen.varC_dom hs ⟨ht, hz⟩ (h.a_bound hr hg hx) ?_ (hv x hx)
  refine (h.ia_bound ?_).val
  intro y hy
  exact (hv y (hr.closed hx hy)).val

end Panel

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
