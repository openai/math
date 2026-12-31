module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Contract
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene.Solve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene.Packet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Printing

-- internal

/-!
# Transmission through an optical window

Construction of an axial medium and a linear solution operator; see
`Window.Scene.solved` for the main result. The construction is uniform
in window data; hypotheses are only needed in the theorems here.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window

set_option autoImplicit false

open StableAttractors StableAttractors.Torus

open Axial

variable {k : Shape}

/-- The global medium on the optical coordinate torus. -/
def medium (W : Window) : Medium := /-impl-/
  W.printed.M

/-- Coupling coefficients extended to the same torus. -/
def pull (W : Window) (C : Coupler k) : Wave.LinearEq k.Idx := /-impl-/
  W.pullback C

/-- Universal toll for changing blocks. -/
def toll : ℝ := /-impl-/
  Scene.fund

theorem toll_pos : 0 < toll := /-impl-/
  lt_of_lt_of_le zero_lt_one Scene.fund_one

-- begin internal

private def kit (W : Window) (C : Coupler k) : Scene.Kit W k :=
  ⟨W.printed, W.pull C, Scene.Packet.splitter W W.printed.H⟩

-- end internal

/-- Solution operator. -/
def pass (W : Window) (C : Coupler k) : Data k →ₗ[ℂ] Signals k := /-impl-/
  (W.kit C).limit

/-- Leading part. -/
def lead (W : Window) (C : Coupler k) : Data k →ₗ[ℂ] Signals k := /-impl-/ by
  classical
  exact if W.Born then (W.kit C).term 0 else W.pass C

/-- Leading part is everything outside of the Born regime, even before
passing to power asymptotics. -/
theorem thick (W : Window) (h : ¬ W.Born) (C : Coupler k) :
    W.pass C = W.lead C := /-impl-/ by
  rw [lead, ite_eq_right h]

namespace Scene

variable {W : ℋ Window} (s : Scene W) {C : ℋ (Coupler k)}
include s

theorem agrees : Ev (W.medium.Agrees W.deck.act W.patch) := /-impl-/
  s.synced.agrees

theorem agrees_host :
    Ev (W.medium.Agrees W.deck.host (W.patch ∩ {x | W.deck.w < |x 0|})) := /-impl-/
  s.printing_off

theorem ok : Medium.Ok s.strip s.c W.medium := /-impl-/
  s.synced.ok

theorem pull_eq :
    Ev (Set.EqOn (W.pull C) (C.actual ∘ W.deck.act.y) W.patch) := /-impl-/
  s.pullback_eq

theorem link (hC : s.Admits C) : Link s.strip s.c (W.pull C) := /-impl-/
  (s.linked hC).link

/-- Homogeneous transverse propagation with norm and microlocal controls. -/
theorem solved (hC : s.Admits C) {d : ℋ (Data k)} (hd : s.Ready d) :
    s.Solved toll W.medium (W.pull C) d (W.pass C d) (W.lead C d) := /-impl-/ by
  have fit : s.Fit (W.kit C) :=
    ⟨s.synced, s.linked hC, Packet.splits s.synced⟩
  refine fit.solved hd ?_ ?_
  · apply Ev.all; intro _ h; rw [← thick _ h]; rfl
  · apply Ev.all; intro _ h; rw [lead, ite_eq_left h]

theorem born_le (h : Ev W.Born) : s.m ≤ 1.003 * s.h := /-impl-/
  s.born_max h

/-! ### Encoder/decoder

Their actions also respect the localizations used at the interfaces.
-/

theorem inlet_of_band {f : ℋ Signal}
    (hf : s.strip.Band f) (h : s.Buff (s.K.Bd s.m) f)
    (u : ℋ ℝ) (hu : Ev (u ∈ W.buffers)) :
    s.Inlet (atU u f) := /-impl-/
  inlet_slice hf u fun k hk _ => h u hu k hk

theorem wide_bd : s.Wide (s.K.Bd s.m) := /-impl-/
  fun _ _ hx h => ((h.mono (by wp s)).add hx).congr (Ev.all (sub_add_cancel ..))

theorem wide_ratio (G : Gauge) (L : ℋ ℝ) (hL : s.K.Mag 0 L) :
    s.Wide (s.Ratio G L) := /-impl-/
  s.ratio_wide G L hL

theorem wide_near (p : ℋ (X 3)) : s.Wide (s.Near p) := /-impl-/
  fun _ _ hx h => hx.trans (h.mono (by wp s))

theorem enc2_loc {pos : (ℋ (X 3)) → Prop}
    (hp : PosStable s.K s.δ pos)
    {f : ℋ (Physical2 k Signal)} (hf : ∀ i, s.strip.Band (f i))
    (h : ∀ i, s.Loc4 pos (f i)) (b i) :
    s.Loc4 pos ((design k).enc2 W.medium.ops f b i) := /-impl-/
  (s.synced.panel_enc hp s.wide_free hf h
    (fun _ _ _ _ _ => trivial) b i).loc

theorem dec2_loc (hC : s.Admits C) {pos : (ℋ (X 3)) → Prop}
    (hp : PosStable s.K s.δ pos)
    {u : ℋ (Signals k)} (hu : ∀ b i, s.strip.Band (u b i))
    (h : ∀ b i, s.Loc4 pos (u b i)) (i) :
    s.Loc4 pos
      ((design k).dec2 W.medium.ops (W.medium.ops.couple (W.pull C)) 0 u i) := /-impl-/
  (s.synced.panel_dec hp s.wide_free (s.linked hC) hu h
    (fun _ _ _ _ _ _ => trivial) i).loc

theorem enc2_buff {cone : (ℋ (X 3)) → Prop}
    (hp : s.Wide cone)
    {f : ℋ (Physical2 k Signal)} (hf : ∀ i, s.strip.Band (f i))
    (h : ∀ i, s.Buff cone (f i)) (b i) :
    s.Buff cone ((design k).enc2 W.medium.ops f b i) := /-impl-/
  (s.synced.panel_enc s.pos_free hp hf
    (fun _ _ _ => trivial) h b i).buff

theorem dec2_buff (hC : s.Admits C) {cone : (ℋ (X 3)) → Prop}
    (hp : s.Wide cone)
    {u : ℋ (Signals k)} (hu : ∀ b i, s.strip.Band (u b i))
    (h : ∀ b i, s.Buff cone (u b i)) (i) :
    s.Buff cone
      ((design k).dec2 W.medium.ops (W.medium.ops.couple (W.pull C)) 0 u i) := /-impl-/
  (s.synced.panel_dec s.pos_free hp (s.linked hC) hu
    (fun _ _ _ _ => trivial) h i).buff

end Scene

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window
