module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationConsole
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPageGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Admissible recipes

Column conventions; tape footprint; measuring changes in recipes in the
finite collection of gauges used in tuning.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open SmoothBranching

open SmoothBranching.Ultra

/-- Sup gauge. -/
def dialGauge {ι : Type*} : Gauge (ι → ℝ) :=
  Gauge.pi fun _ => Gauge.ofNorm

lemma dialGauge_valid {ι : Type*} : (@dialGauge ι).Valid :=
  Gauge.pi_valid fun _ => Gauge.ofNorm_valid

/-- Uniform allocator input bounds. -/
def slotGauge : Gauge (Ha.Slots ℝ) :=
  Gauge.pi fun _ => dialGauge

lemma slotGauge_valid : slotGauge.Valid := Gauge.pi_valid fun _ => dialGauge_valid

def Entry.gauge (θ : Turf) : Gauge Entry :=
  (Page.gauge (Page.cost θ)).prod (slotGauge.prod dialGauge)

lemma Entry.gauge_valid (θ : Turf) : (gauge θ).Valid :=
  (Page.gauge_valid _).prod (slotGauge_valid.prod dialGauge_valid)

namespace Recipe

variable {θ : Turf}

/-- A routed recipe uses valid inputs and varies no presets. -/
structure Routed (c : Recipe) (s : Console θ) : Prop where
  seed : c.seed.Ready s.P s.east s.cmd.active
  rods (i : s.board) : (c.rods i).Ready s.P s.east s.cmd.active
  locked (i : s.board) : ∀ k ∈ s.cmd.job.presets, (c.rods i).2.2 k = 0

structure Tapes (c : Recipe) (B : Finset Meter) (n : ℕ) (p : Page → Prop) : Prop where
  seed : p c.seed.1
  wires (i : Fin n) : p (c.wires i)
  rods (i : B) : p (c.rods i).1

/-- Special tapes (used through genericity). -/
def Built (c : Recipe) (s : Console θ) (n : ℕ) : Prop :=
  c.Tapes s.board n (Page.Built θ)

/-- Recipes allowed even for actual tickets. -/
def Legal (c : Recipe) (s : Console θ) (n : ℕ) : Prop :=
  c.Routed s ∧ ∃ R > 0, c.Tapes s.board n (Page.In R)

/-- Perturbation of a legal recipe. -/
structure Faint (c : Recipe) (s : Console θ) (n r : ℕ) (c' : Hy Recipe) : Prop where
  routed : Ev (c'.Routed s)
  footprint : ∃ R > 0, Ev (c'.Tapes s.board n (Page.In R))
  seed : c'.seed - c.seed ≺₀g[Entry.gauge θ] 1
  wires (i : Fin n) : c'.wires i - c.wires i ≺₀g[Page.gauge (Page.cost θ)] 1
  rods (i : s.board) : c'.rods i - c.rods i ≺₀g[Entry.gauge θ] 1
  bias (i : s.board) (j : Fin r) : c'.bias i j - c.bias i j ≺ 1

variable {c : Recipe} {s : Console θ} {n : ℕ}

lemma Legal.faint (h : c.Legal s n) (r : ℕ) : c.Faint s n r c where
  routed := Ev.of_forall h.1
  footprint := h.2.imp fun _ ⟨hr, ht⟩ => ⟨hr, Ev.of_forall ht⟩
  seed := by
    simp only [sub_self]
    exact (Entry.gauge_valid _).evValid.zero
  wires _ := by
    simp only [sub_self]
    exact (Page.gauge_valid _).evValid.zero
  rods _ := by
    simp only [sub_self]
    exact (Entry.gauge_valid _).evValid.zero
  bias _ _ := by
    simp only [sub_self, strict_zero_iff]
    exact Ev.of_forall one_ne_zero

/-! ## Preserving tape requirements -/

section
variable {B : Finset Meter} {p : Page → Prop}

lemma Tapes.mono {q : Page → Prop} (ht : c.Tapes B n p) (h : ∀ a, p a → q a) :
    c.Tapes B n q where
  seed := h _ ht.seed
  wires i := h _ (ht.wires i)
  rods i := h _ (ht.rods i)

open Filter in
lemma Tapes.eventually {ι : Type*} {l : Filter ι} {q : ι → Page → Prop}
    (ht : c.Tapes B n p) (h : ∀ a, p a → ∀ᶠ j in l, q j a) :
    ∀ᶠ j in l, c.Tapes B n (q j) := by
  filter_upwards [h _ ht.seed, eventually_all.mpr (fun i => h _ (ht.wires i)),
      eventually_all.mpr (fun i => h _ (ht.rods i))]
    with j h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

open Filter in
lemma Built.footprint (ht : c.Built s n) : ∃ R > 0, c.Tapes s.board n (Page.In R) := by
  refine ((eventually_gt_atTop (0 : ℝ)).and ?_).exists
  apply Tapes.eventually ht
  intro a ha
  obtain ⟨R, hR, h⟩ := ha.exists_in
  exact (eventually_ge_atTop R).mono (fun _ hi => h.mono hR hi)

lemma Built.legal (ht : c.Built s n) (hr : c.Routed s) : c.Legal s n :=
  ⟨hr, ht.footprint⟩

lemma blade_tape (c : Recipe) (z : Volts B) :
    (c.blade B z).1 = ∑ i, z i • (c.rods i).1 := by
  simp only [blade, columns_apply, Prod.fst_sum, Prod.smul_fst]

variable (M : Submodule ℝ Page)

lemma Tapes.blade_mem (ht : c.Tapes B n (· ∈ M)) (z : Volts B) :
    (c.blade B z).1 ∈ M := by
  rw [blade_tape]
  exact M.sum_mem fun i _ => M.smul_mem _ (ht.rods i)

lemma Tapes.blend_mem (ht : c.Tapes B n (· ∈ M)) (z : Volts B) :
    (c.blend z).1 ∈ M :=
  M.add_mem ht.seed (ht.blade_mem M z)

lemma Tapes.play_mem (ht : c.Tapes B n (· ∈ M)) (z : Volts B) (a : V n) :
    (c.play z a).1 ∈ M :=
  M.add_mem (ht.blend_mem M z) (by
    rw [wind, columns_apply]
    exact M.sum_mem fun i _ => M.smul_mem _ (ht.wires i))

lemma Built.play (ht : c.Built s n) (z : Volts s.board) (a : V n) :
    Page.Built θ (c.play z a).1 :=
  Tapes.play_mem (Page.builtSubmodule θ) ht z a

lemma Tapes.in_play {R : ℝ} (ht : c.Tapes B n (Page.In R)) (z : Volts B) (a : V n) :
    Page.In R (c.play z a).1 :=
  Tapes.play_mem (Page.supported (Page.ann R)) ht z a

open Filter in
lemma Built.primitives (ht : c.Built s n) :
    ∃ R : ℝ, 0 < R ∧ ∀ (z : Volts s.board) (a : V n), ∃ q : Page,
      Function.support q ⊆ Page.box R ∧ Page.long θ q = (c.play z a).1 := by
  let M (R : ℝ) := (Page.supported (Page.box R)).map (Page.long θ).toLinearMap
  have hm : ∀ᶠ R in atTop, c.Tapes s.board n (· ∈ M R) := by
    apply Tapes.eventually ht
    rintro a ⟨r, hr, q, hq, rfl⟩
    exact (eventually_ge_atTop r).mono fun _ hi => ⟨q, hq.trans (Page.box_mono hr hi), rfl⟩
  obtain ⟨R, hr, hr'⟩ := ((eventually_gt_atTop 0).and hm).exists
  exact ⟨R, hr, fun z a => Tapes.play_mem (M R) hr' z a⟩

lemma Built.compact (ht : c.Built s n) :
    ∃ R : ℝ, 0 < R ∧ ∀ (z : Volts s.board) (a : V n),
      tsupport (c.play z a).1 ⊆ Page.box R := by
  obtain ⟨R, hr, h⟩ := ht.primitives
  refine ⟨R, hr, fun z a => ?_⟩
  obtain ⟨q, hq, he⟩ := h z a
  rw [← he]
  exact (Page.tsupport_long _ _).trans (closure_minimal hq (Page.isClosed_box _))

end

end Recipe

namespace Entry

variable {P : ℝ} {east : Ha.Setup} {keys : Finset Hb.Knob} {f g : Entry}

lemma Ready.zero : (0 : Entry).Ready P east keys :=
  ⟨⟨fun _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩

lemma Ready.add (hf : f.Ready P east keys) (hg : g.Ready P east keys) :
    (f + g).Ready P east keys where
  valid :=
    ⟨fun n => congrArg₂ (· + ·) (hf.valid.1 n) (hg.valid.1 n),
      fun n i hi => (congrArg₂ (· + ·) (hf.valid.2 n i hi) (hg.valid.2 n i hi)).trans (add_zero _)⟩
  off k hk := (congrArg₂ (· + ·) (hf.off k hk) (hg.off k hk)).trans (add_zero _)

lemma Ready.smul (hf : f.Ready P east keys) (r : ℝ) : (r • f).Ready P east keys where
  valid :=
    ⟨fun n => congrArg (r • ·) (hf.valid.1 n),
      fun n i hi => mul_eq_zero_of_right r (hf.valid.2 n i hi)⟩
  off k hk := mul_eq_zero_of_right r (hf.off k hk)

lemma Ready.sum {ι : Type*} [Fintype ι] {f : ι → Entry}
    (hf : ∀ i, (f i).Ready P east keys) : (∑ i, f i).Ready P east keys :=
  Finset.sum_induction _ (Ready P east keys) (fun _ _ => Ready.add) Ready.zero (fun i _ => hf i)

end Entry

namespace Recipe

variable {θ : Turf} {c : Recipe} {s : Console θ} {n : ℕ}

lemma Routed.blade (h : c.Routed s) (z : Volts s.board) :
    (c.blade s.board z).Ready s.P s.east s.cmd.active :=
  Entry.Ready.sum fun i => (h.rods i).smul _

lemma Routed.blend (h : c.Routed s) (z : Volts s.board) :
    (c.blend z).Ready s.P s.east s.cmd.active :=
  h.seed.add (h.blade z)

lemma Routed.play (h : c.Routed s) (z : Volts s.board) (a : V n) :
    (c.play z a).Ready s.P s.east s.cmd.active :=
  ⟨(h.blend z).valid, (h.blend z).off⟩

lemma blade_knob (c : Recipe) {B} (z : Volts B) (k : Hb.Knob) :
    (c.blade B z).2.2 k = ∑ i, z i * (c.rods i).2.2 k := by
  simp [blade, columns_apply, Prod.snd_sum, Finset.sum_apply]

lemma Routed.preset (h : c.Routed s) (z : Volts s.board) {k} (hk : k ∈ s.cmd.job.presets) :
    (c.blend z).2.2 k = c.seed.2.2 k := by
  change c.seed.2.2 k + _ = _
  rw [blade_knob]
  simp [fun i => h.locked i k hk]

end Recipe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
