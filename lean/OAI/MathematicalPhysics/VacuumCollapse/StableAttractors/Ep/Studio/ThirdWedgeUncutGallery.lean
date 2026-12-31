module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutMachine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLowAuxDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeUncutLocalLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTimeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool

/-!
# Constraint propagation and stepping up rough solvers

After constructing the uncut periodic solution, we now prepare:

* the argument that its constraint is negligible, hence the vacuum conclusion;
* its two rough right solvers (reduced and constraint).

These work in lab coordinates on the level-95 wedge. We focus on low-resolution
arguments sufficient to close estimates, and transitions from/to high-resolution
ones (`Era`, `Machine` give the rough jet algebra, `Tour` and `Refresh` will do
the precise iterations).

Highlights:
* `Show`: final epoch context, supplied by `Festival`.
  `Show.final_book`: if constraint has negligible values on test points, we get full `UncutBook`.
* `Medium.ascend`: one descent-with-remainder argument, for all final iterations.
* `Show.switch`: periodic switching by uniqueness, for the vacuum argument.
* `Show.host_solve`: constraint solver on just the slow host.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance EvRW Sat.Tactic

open ER Wedge Ribbon Function Filter Topology Tone
open scoped Accelerate FastAdditive

/-! ## The reduced equation error -/

section

variable {s : Law} {t : ℝ} {W : Set (X 4)} {x : X 4} {p q : TenF}

theorem germ_const {E : Type} {f g : X 4 → E} (e : f =ᶠ[𝓝 x] g) :
    uncurry (fun _ => f) =ᶠ[𝓝 ((), x)] uncurry (fun _ => g) :=
  e.comp_tendsto continuousAt_snd

theorem law_germ (h : s.Patched W t)
    (e : ∀ y ∈ W, p =ᶠ[𝓝 y] q) (a : p =ᶠ[𝓝 x] q) :
    s.F p x = s.F q x ∧ s.C p x = s.C q x ∧
      ∀ u, s.cF p u x = s.cF q u x := by
  let b : Unit → AuxF := fun _ => s.base.a
  refine ⟨(h.F_congr b (fun y m => germ_const (e y m)) (germ_const a)).eq_of_nhds, ?_, ?_⟩
  · exact (h.C_congr b (fun y m => germ_const (e y m)) (germ_const a)).eq_of_nhds
  · intro v
    exact (h.cF_congr b (fun y m => germ_const (e y m)) (germ_const a)
      (c := fun _ => v) (fun _ _ => .rfl) .rfl).eq_of_nhds

end

variable [Epoch]

/-- Combines the uncut solution and remaining ingredients, in a climate with ladder. -/
structure Show (k : ℋ Knob) : Prop extends Seal k where
  channel : StationFIR
  read : PatchSafe
  low : LowAux

namespace Show
variable [Climate] [Ladder] {k : ℋ Knob} (h : Show k) {x : ℋ (X 4)}
include h

theorem lab (a : Bool) : Lab (Leaf k a) :=
  h.toSeal.lab h.channel h.read a

/-- On a `Bay` test (preimage in 100 interior), we can compute the equations
using the draft, ignoring the extension (even on the FIR read patch). -/
theorem law_bay (m : Bay k x) :
    Ev (rule.F (gUOn k) x = rule.F ((uDraftOn k).lab + uWavesOn k) x ∧
      rule.C (gHostOn k) x = rule.C (uDraftOn k).lab x ∧
      ∀ v, rule.cF (gHostOn k) v x = rule.cF (uDraftOn k).lab v x) := by
  have p : Ev (∀ y ∈ readPatch, gHostOn k =ᶠ[𝓝 y] (uDraftOn k).lab) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun r => h.germ (h.patch_bay h.read r)
  evt [p, h.germ m, h.channel.patched] with b e s
  rw [total_eq]
  exact ⟨(law_germ s (fun y r => (b y r).add .rfl) (e.add .rfl)).1,
    (law_germ s b e).2⟩

/-- Reduced error has negligible values: by ledger equation it's within
negligible of draft acceleration plus ribbon noise, i.e., the coupled residual. -/
theorem acc_value (m : EuInside k x) (d : Bay k x) :
    Ghost 1 (rule.F (gUOn k) x) := by
  have e : Ghost 1 (rule.F (gUOn k) x - rule.F (uDraftOn k).lab x - uNoiseOn k x) := by
    intro b
    have g := h.ledger.equation (Seal.paid x) m
      (fun _ _ _ => by evt []; exact Eventually.of_forall fun _ => ⟨rfl, rfl⟩) b
    evrw [(h.law_bay d).mono fun p => p.1]
    exact g.val.trans (by dominance only)
  have f : Ghost 1 (rule.F (uDraftOn k).lab x + uNoiseOn k x) := by
    evrw [← h.round x]
    exact Ghost.unit.mpr ((h.residual_low (d.mono fun a => interior_subset a)).bound [] (by simp))
  exact (e.add f).congr (by evt []; abel)

theorem screen {U : ℋ TenF} (f : Film U (gUOn k)) (a : Bool) :
    Court (Leaf k a) (limit a) U :=
  ⟨fun _ _ => (h.ink_temp f).glass _, fun _ m =>
    (h.ink_total f (leaf_size m)).cost (fun _ => by unfold pace; dominance only)⟩

theorem host :
    Court (Leaf k false) kPage (gHostOn k) :=
  ⟨fun _ _ => h.host_mellow.temp.glass _, fun x _ =>
    (h.host_mellow.low x).of_ordinary.cost (fun _ => by unfold pace; dominance only)⟩

theorem screens {U : ℋ TenF} (f : Film U (gUOn k)) (a : Bool) :
    Courts (Leaf k a) (limit a) U (gUOn k) :=
  ⟨h.screen f a, h.screen h.roll_u a, white_of_dry fun _ m => f.dry (leaf_size m)⟩

variable {n : ℕ∞} {a : Bool}

/-- Thus white on full leaf by interpolation. -/
theorem acc (l : n + 1 + 2 ≤ limit a) :
    Ink white (Leaf k a) n 1 (rule.F (gUOn k)) :=
  h.interp one_step.toLocalEnv
    (((h.screen h.roll_u a).twin.lower l).acc (h.lab _)).lhs
    (fun _ m => h.acc_value m.inside)

end Show

/-! ## Orders -/

abbrev kOut := kHost - 100

section
open scoped Price
variable [Ladder] {n : ℕ∞}

theorem on_out (l : n ≤ 500 := by decide) : n ≤ kOut :=
  l.trans (WithTop.coe_le_coe.mpr (show 500 ≤ kOut by
    unfold kOut; have := host_large; omega))

theorem on_host (l : n ≤ 500 := by decide) : n ≤ kHost :=
  (on_out l).trans (WithTop.coe_le_coe.mpr (Nat.sub_le _ _))

theorem on_page (l : n ≤ 500 := by decide) : n ≤ kPage :=
  (on_host l).trans host_page'

theorem out_room (l : n ≤ 100 := by decide) : (kOut : ℕ∞)+n ≤ kHost :=
  (add_le_add_right l _).trans (WithTop.coe_le_coe.mpr (show kOut + 100 ≤ kHost by
    unfold kOut; have := host_large; omega))

theorem host_room (l : n ≤ 1000 := by decide) : (kHost : ℕ∞)+n ≤ kPage :=
  (add_le_add_right l _).trans (WithTop.coe_le_coe.mpr host_page)

theorem aux_level : kHost ≤ kAux-2 := by
  have := root_large
  unfold kHost kAux
  omega

theorem aux_depth : (kHost : ℝ) + 1 ≤ nAux := by
  have l : (kHost : ℝ) * 100 ≤ 30 * root := by
    exact_mod_cast Nat.div_mul_le_self (30 * root) 100
  unfold nAux
  price only [l]

end

/-! ## Blank criterion and vacuum -/

variable {E : Type} [NormedAddCommGroup E] {k : ℋ Knob}
  {w t : ℋ (ℝ → ℝ)} {u v : ℋ (X 4 → E)}

/-- Negligible test values: in `EuInside`, testing where `Bay` too,
negligible relative to weight `w`. -/
def Blank (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) (v : ℋ (X 4 → E)) :=
  ∀ ⦃x : ℋ (X 4)⦄, EuInside k x → Bay k x → Ghost (w (x 0)) (v x)

theorem Blank.zero : Blank k w (0 : ℋ (X 4 → E)) := fun _ _ _ => .zero

theorem Blank.add (h : Blank k w u) (g : Blank k w v) : Blank k w (u+v) :=
  fun _ m b => (h m b).add (g m b)

theorem Blank.sub (h : Blank k w u) (g : Blank k w v) : Blank k w (u-v) :=
  fun _ m b => (h m b).sub (g m b)

theorem Blank.congr (h : Blank k w u)
    (e : ∀ ⦃x : ℋ (X 4)⦄, EuInside k x → Bay k x → Ev (v x = u x)) : Blank k w v :=
  fun _ m b => (h m b).congr (e m b)

variable [NormedSpace ℝ E] {n : ℕ∞} {a : Bool}

/-- `EuInside`, where we work on solvers and the low-resolution constraint. -/
abbrev Floor (k : ℋ Knob) := Leaf k false

theorem Ink.blank (h : Ink white (Floor k) n w u) : Blank k w u :=
  fun _ m _ => h.ghost m

theorem DuoInk.left_white {c : Tone} {D : Paper} (h : DuoInk c D n w u v)
    (g : Ink white D n w v) : Ink white D n w u := by
  simpa using h.diff.add g

namespace Show
variable [Climate] [Ladder] (h : Show k)
include h

/-- Interpolation (both domains): negligible test values suffice for white. -/
theorem pale (r : K.g.StepEnv w) (b : Ink gray (Leaf k a) (n+1) w u)
    (p : Blank k w u) : Ink white (Leaf k a) n w u :=
  h.interp r.toLocalEnv b (fun _ m => p m.inside)

theorem constraint (l : n + 2 ≤ limit a) :
    Ink gray (Leaf k a) n 1 (rule.C (gUOn k)) :=
  (((h.screen h.roll_u a).twin.lower l).constraint (h.lab _)).lhs

/-- If constraint has negligible test values:
both reduced error and constraint are white; transfer also to the copy `U`
(e.g., smoothed); use vacuum identity. -/
theorem vacuum (b : Blank k 1 (rule.C (gUOn k))) {U : ℋ TenF}
    (f : Film U (gUOn k)) {x : ℋ (X 4)} (m : Leaf k a x)
    (l : n+1+1+2 ≤ limit a) :
    UVacuum U x n := by
  have l₁ : n+1+2 ≤ limit a := le_trans (by gcongr; simp) l
  have l₀ : n+2 ≤ limit a := le_trans (by gcongr; simp) l₁
  have s := h.screens f a
  refine (s.lhs.lower l₀).vacuum (h.lab _) ?_ ?_ m
  · exact ((s.lower l₀).acc (h.lab _)).left_white (h.acc l₁)
  · exact ((s.lower l₁).constraint (h.lab _)).left_white
      (h.pale one_step (h.constraint l) b)

theorem shines (b : Blank k 1 (rule.C (gUOn k))) {U : ℋ TenF}
    (f : Film U (gUOn k)) : Radiance k U where
  low m := h.vacuum (a := false) b f m (le_trans
    (show (↑(kHost - 5 : ℕ) : ℕ∞)+4 ≤ (kHost : ℕ∞)+4 from
      add_le_add_left (WithTop.coe_le_coe.mpr (Nat.sub_le _ _)) _) host_room)
  high m := h.vacuum b f (h.leaf_macro m true) le_top

/-- Thus get vacuum low on whole wedge and high in macro region; all goals. -/
theorem final_book (b : Blank k 1 (rule.C (gUOn k))) : UncutBook k :=
  h.book (h.shines b h.roll_u) (h.shines b h.nice_u)

end Show

/-! ## Weights, rough fields -/

/-- Weight scaled to level `r` (relative size `H^(-r)`). -/
abbrev tab (w : ℋ (ℝ → ℝ)) (r : ℝ) : ℋ (ℝ → ℝ) := fun s => ε r * w s

theorem tab_step (h : K.g.StepEnv w) (r : ℝ) : K.g.StepEnv (tab w r) :=
  h.const_mul (ε_pos r)

theorem tab_poly (w : ℋ (ℝ → ℝ)) (r : ℝ) :
    ∃ b : ℝ, ∀ s : ℋ ℝ, K.g.Dom (tab w r s) (K.val ^ b * w s) := by
  obtain ⟨b, d⟩ : K.Modt (ε r) := by unfold ε; dominance only
  exact ⟨b, fun s => by unfold tab; dominance only [d]⟩

omit [NormedSpace ℝ E] in
theorem Ghost.paid {r : ℝ} {s : ℋ ℝ} {y : ℋ E}
    (h : Ghost (tab w r s) y) : Ghost (w s) y := by
  obtain ⟨b, d⟩ := tab_poly w r
  exact h.mono b (d s)

omit [NormedSpace ℝ E] in
theorem Blank.paid {r : ℝ} (h : Blank k (tab w r) u) : Blank k w u :=
  fun _ m b => (h m b).paid

theorem tab_lower (w : ℋ (ℝ → ℝ)) {a b : ℝ} (l : a ≤ b) (t : ℋ ℝ) :
    K.g.Dom (tab w b t) (tab w a t) := by
  unfold tab; dominance only [ε_mono l]

theorem tab_two (w : ℋ (ℝ → ℝ)) {a b c : ℝ} (l : c ≤ a+b) (t : ℋ ℝ) :
    K.g.Dom (tab (tab w a) b t) (tab w c t) := by
  unfold tab ε; dominance only [l]

theorem tab_zero (w : ℋ (ℝ → ℝ)) (t : ℋ ℝ) : K.g.Dom (w t) (tab w 0 t) := by
  unfold tab ε; dominance only

theorem tab_end (w : ℋ (ℝ → ℝ)) (b : ℝ) :
    ∃ r, ∀ t : ℋ ℝ, K.g.Dom (tab w r t) (K.val ^ b * w t) :=
  ⟨_, fun _ => (ε_asK b).mul_right _⟩

/-- Rough class used for saturating the solver. -/
def Sketch (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) (v : ℋ (X 4 → E)) :=
  ∀ ⦃x : ℋ (X 4)⦄, EuInside k x → K.g.Sym kHost v x pace (w (x 0))

theorem Sketch.mono (h : Sketch k w v) (l : ∀ s : ℋ ℝ, K.g.Dom (w s) (t s)) :
    Sketch k t v :=
  fun _ m => (h m).mono (l _)

theorem Sketch.lower {r s : ℝ} (h : Sketch k (tab w r) v) (l : s ≤ r) :
    Sketch k (tab w s) v :=
  h.mono (tab_lower w l)

theorem Sketch.zero : Sketch k w (0 : ℋ (X 4 → E)) := fun _ _ => .zero

theorem Sketch.add (h : Sketch k w u) (g : Sketch k w v) :
    Sketch k w (u+v) :=
  fun _ m => (h m).add (g m)

theorem Sketch.grayish (h : Sketch k w u) :
    Ink gray (Floor k) kHost w u :=
  gray_of 0 (fun _ m => by simpa using h m)

theorem Sketch.paid {r : ℝ} (h : Sketch k (tab w r) u) :
    Ink gray (Floor k) kHost w u := by
  obtain ⟨b, d⟩ := tab_poly w r
  exact gray_of b (fun _ m => (h m).mono (d _))

theorem white_sketch (h : ∀ b, Sketch k (tab w b) v) :
    Ink white (Floor k) kHost w v := by
  apply white_of
  intro x m b
  obtain ⟨i, d⟩ := tab_end w b
  exact (h i m).mono (d _)

/-! ## Stepping up -/

abbrev Op (E : Type) := ℋ ((X 4 → E) → X 4 → E)

/-- Rough operator for the solution class. Additive there;
preserves gray/white (can lose some derivatives). -/
structure Artist (k : ℋ Knob) (P : Op E) : Prop where
  add {t : ℋ (ℝ → ℝ)} {u v : ℋ (X 4 → E)} :
    K.g.StepEnv t → Ink gray (Floor k) kHost t u → Ink gray (Floor k) kHost t v →
    ∀ ⦃x : ℋ (X 4)⦄, Floor k x → Ev (P (u+v) x = P u x + P v x)
  write {t : ℋ (ℝ → ℝ)} {f : ℋ (X 4 → E)} {c : Tone} :
    K.g.StepEnv t → Ink c (Floor k) kHost t f → Ink c (Floor k) (kOut+1) t (P f)

/-- Rough answer as requested in `RetAPI`: equation with negligible jet error. -/
def Response (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) (P : Op E) (f : ℋ (X 4 → E)) :=
  ∃ h : ℋ (X 4 → E), ∀ {x : ℋ (X 4)}, EuInside k x →
    K.g.Sym kHost h x pace (H.val ^ 20 * w (x 0)) ∧
    ∀ b : ℝ, K.g.Sym kOut (P h - f) x 1 (K.val ^ b * w (x 0))

variable {P : Op E} {f : ℋ (X 4 → E)}

theorem Artist.sub (a : Artist k P) (i : Ink gray (Floor k) kHost 1 u)
    (j : Ink gray (Floor k) kHost 1 v) {x : ℋ (X 4)} (m : Floor k x) :
    Ev (P (u-v) x = P u x - P v x) := by
  evt [a.add one_step (i.sub j) j m] with e
  rw [sub_add_cancel] at e
  exact eq_sub_iff_add_eq.mpr e.symm

omit [NormedSpace ℝ E] in
theorem sat_blank (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) :
    Sat (Blank (E := E) k w) := by
  refine Sat.iff (P := fun u : ℋ (X 4 → E) =>
    ∀ x : ℋ (X 4), EuInside k x → Bay k x → ∀ i : ℕ,
      K.g.Dom (u x) (K.val ^ (-(i : ℝ)) * w (x 0))) (by sati) fun y => ⟨?_, ?_⟩
  · intro h x m p b
    obtain ⟨i, l⟩ := exists_nat_gt (-b)
    exact (h x m p i).trans (by dominance! only [l])
  · exact fun h _ m p i => h m p _

/-- The medium is the set `Can` of targets we can already realize.
Additive; includes blank; closed under saturation in the sense of `Sat`. -/
structure Medium (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) (Can : ℋ (X 4 → E) → Prop) : Prop where
  free {u : ℋ (X 4 → E)} : Blank k w u → Can u
  add {u v : ℋ (X 4 → E)} : Can u → Can v → Can (u+v)
  sat : Sat Can

omit [NormedSpace ℝ E] in
theorem blank_medium : Medium k w (Blank (E := E) k w) :=
  ⟨fun h => h, Blank.add, sat_blank _ _⟩

/-- Typical medium: attainable outputs under operator `P` modulo blank,
using fields in class `C` (a fixed budget). -/
def Answers (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) (P : Op E) (C : ℋ (X 4 → E) → Prop)
    (f : ℋ (X 4 → E)) :=
  ∃ u : ℋ (X 4 → E), C u ∧ Blank k w (P u - f)

omit [NormedSpace ℝ E] in
theorem answers_medium {C : ℋ (X 4 → E) → Prop} (sat : Sat C) (zero : C 0)
    (add : ∀ {u v : ℋ (X 4 → E)}, C u → C v → C (u+v))
    (map : ∀ {u v : ℋ (X 4 → E)}, C u → C v →
      ∀ ⦃x : ℋ (X 4)⦄, Floor k x → Ev (P (u+v) x = P u x + P v x)) :
    Medium k w (Answers k w P C) where
  free h := by
    refine ⟨0, zero, Blank.sub ?_ h⟩
    apply Blank.zero.congr
    intro x m _
    simpa using map zero zero m
  add := by
    rintro f g ⟨u, a, s⟩ ⟨v, b, t⟩
    refine ⟨_, add a b, (s.add t).congr ?_⟩
    intro x m _
    evt [map a b m] with e
    simp only [Pi.add_apply, Pi.sub_apply, e, add_sub_add_comm]
  sat := Sat.ex_seq (R := fun (f u : ℋ (X 4 → E)) => C u ∧ Blank k w (P u - f))
    ((sat.comp Prod.snd).and ((sat_blank k w).comp (fun x : (X 4 → E) × (X 4 → E) => P x.2 - x.1)))

/-- E.g., rough budget, allowing a loss of `H^20` relative to weight. -/
abbrev RoughAnswers (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) (P : Op E) :=
  Answers k w P (Sketch k (tab w (-20)))

theorem Artist.medium (a : Artist k P) (hw : K.g.StepEnv w) :
    Medium k w (RoughAnswers k w P) :=
  answers_medium (by sati) Sketch.zero Sketch.add (fun s t => a.add hw s.paid t.paid)

namespace Medium
variable {Can : ℋ (X 4 → E) → Prop} (m : Medium k w Can)
include m

/-- Reach target `f` via a series of remainders `Q (play v)`, with `R b v`:
pieces/good witnesses of level `b`, playing fields of that rough size.

Reach `f` minus first remainder; then given remainder with `f` minus it reached,
reach it minus a new, smaller (higher level) one. No cumulative derivative loss;
`Can` always uses the same budget.

Then `f` minus some remainder of arbitrarily high level is reached. Saturate this,
keeping only the played field and its size estimate. Get a terminal remainder
`Q` of a white field — blank by hypothesis — so reach `f` itself. -/
theorem ascend {σ : Type} (Q : Op E)
    (wipe : ∀ {v : ℋ (X 4 → E)}, Ink white (Floor k) kHost w v → Blank k w (Q v))
    (play : σ → ℋ (X 4 → E)) (R : ℝ → σ → Prop) (s : ℝ)
    (size : ∀ {b v}, R b v → Sketch k (tab w b) (play v))
    (base : ∃ v, R s v ∧ Can (f - Q (play v)))
    (advance : ∀ {b v}, s ≤ b → R b v → Can (f - Q (play v)) →
      ∃ u, R (b+0.4) u ∧ Can (Q (play v) - Q (play u))) :
    Can f := by
  have walk b : ∃ v : ℋ (X 4 → E), Sketch k (tab w b) v ∧ Can (f - Q v) := by
    obtain ⟨_, h, v, r, c⟩ := climb (δ := 0.4) (P := fun a => ∃ v, R a v ∧ Can (f - Q (play v)))
      (by norm_num) base (fun _ h ⟨_, r, c⟩ => by
        obtain ⟨u, t, d⟩ := advance h r c
        exact ⟨u, t, by simpa using m.add c d⟩) b
    exact ⟨_, (size r).lower h, c⟩

  obtain ⟨v, h⟩ := Sat.compact_nat
    (P := fun n (v : ℋ (X 4 → E)) => Sketch k (tab w n) v ∧ Can (f - Q v))
    (fun n => Sat.and (by sati) (m.sat.comp (fun v => f - Q v)))
    (fun n => by
      obtain ⟨u, a, c⟩ := walk n
      exact ⟨u, fun i hi => ⟨a.lower (by exact_mod_cast hi), c⟩⟩)
  have b := white_sketch (fun a => by
    obtain ⟨n, l⟩ := exists_nat_gt a
    exact (h n).1.lower l.le)
  simpa using m.add (h 0).2 (m.free (wipe b))

end Medium

/-- Slow forcing in lab (as in `RetAPI`). -/
def Challenge (w : ℋ (ℝ → ℝ)) (f : ℋ (X 4 → E)) :=
  ∀ x : ℋ (X 4), K.g.Sym ⊤ f x (fun _ => RSolver) (w (x 0))

theorem Challenge.sketch [Ladder] (h : Challenge w f) : Sketch k w f :=
  fun x _ => ((h x).lower le_top).cost (fun _ => by unfold pace RSolver; dominance only)

/-- For such challenges, rough reachability suffices for response: interpolate. -/
theorem Show.respond [Climate] [Ladder] (h : Show k) (a : Artist k P)
    (g : K.g.StepEnv w) (r : Challenge w f) (ans : RoughAnswers k w P f) :
    Response k w P f := by
  obtain ⟨u, s, e⟩ := ans
  have p : Ink white (Floor k) kOut w (P u - f) :=
    h.pale g ((a.write g s.paid).sub (r.sketch.grayish.lower out_room)) e
  exact ⟨u, fun m =>
    ⟨(s m).mono (by unfold tab ε; dominance only), p.pale m⟩⟩

/-! ## Constraint equation

Here `total` is the constraint-wave operator for the uncut solution, `over`
is for its slow host alone (both are artists), `shock` the difference.
-/

abbrev total (k : ℋ Knob) : ℋ (VecF → VecF) := rule.cF (gUOn k)
abbrev over (k : ℋ Knob) : ℋ (VecF → VecF) := rule.cF (gHostOn k)
abbrev shock (k : ℋ Knob) : ℋ (VecF → VecF) := fun v => over k v - total k v

namespace Show
variable [Climate] [Ladder] (h : Show k)
include h

theorem c_artist {p : ℋ TenF} (r : Court (Floor k) kPage p) : Artist k (rule.cF p) where
  add g i j _ :=
    (r.lower on_page).cadd (h.lab _) g (i.lower on_host) (j.lower on_host)
  write g i :=
    (r.lower ((out_room (n := 4)).trans host_page')).cF (h.lab _) g
      (i.lower (out_room (n := 3)))

theorem total_artist : Artist k (total k) :=
  h.c_artist (h.screen h.roll_u false)

theorem over_artist : Artist k (over k) :=
  h.c_artist h.host

theorem bianchi : Blank k 1 (total k (rule.C (gUOn k))) :=
  fun _ m _ => ((h.screen h.roll_u false).lower on_page).bianchi (h.lab _)
    (h.acc on_page) m

/-- The constraint (or any rough representative) solves the homogeneous
`total` equation in the blank sense. -/
theorem equiv_vec {v : ℋ VecF} (r : Ink gray (Floor k) kHost 1 v)
    (b : Blank k 1 (rule.C (gUOn k) - v)) : Blank k 1 (total k v) := by
  have a : Ink gray (Floor k) kHost 1 (rule.C (gUOn k)) := h.constraint host_room
  have d := h.pale one_step (n := 2) ((a.sub r).lower on_host) b
  have e := (((h.screen h.roll_u false).lower on_page).cF (n := 0)
    (h.lab _) one_step d).blank
  refine (h.bianchi.sub e).congr ?_
  intro x m _
  have q := h.total_artist.sub a r m
  evt [q] with q
  exact (sub_sub_self _ _).symm.trans (congrArg _ q.symm)

theorem aux_at : wheel.AuxAt (uDraftOn k) :=
  ⟨h.wheeled.ok, h.solution.aligned, h.solution.periodic, _, (h.inner fastest).close⟩

theorem inside_bay {x : ℋ (X 4)} :
    EuInside k x ↔ Ev (x ∈ (uDraftOn k).bay 95) := by
  change Ev _ ↔ Ev (x ∈ chartOn k '' (drum 95).wedge)
  evrw [h.image_chart]
  rfl

theorem host_bay : Ev (Set.EqOn (gHostOn k) (uDraftOn k).lab ((uDraftOn k).bay 95)) := by
  change Ev (Set.EqOn _ _ (chartOn k '' (drum 95).wedge))
  evrw [h.image_chart]
  simp only [host_eq]
  evt [wedge95_subset, full_agree] with p e
  exact fun _ hx => e _ (p hx)

/-- For the `over` equation we have periodic uniqueness (in this same sense). -/
theorem unique {v : ℋ VecF} (r : Ink gray (Floor k) kHost 1 v)
    (p : Ev (Cyl.Periodic v Δ)) (b : Blank k 1 (over k v)) :
    Blank k 1 v := by
  have c : Ev (COn 300 v ((uDraftOn k).bay 95)) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun m =>
      r.uc (h.inside_bay.mpr m) 300 on_host
  have d := h.pale one_step (h.over_artist.write one_step r) b
  have q := h.low.unique h.aux_at (h.roll_host.period.and h.host_bay)
    (fun y m => ((h.hostBook h.roll_host).close_tube y m).lower on_host)
    (p.and c) (fun y m t => by
      simpa using (d.lower (on_out (n := 300))).pale
        (h.inside_bay.mpr m) t)
  exact fun y m _ => Ghost.unit.mpr (q y (h.inside_bay.mp m))

/-- If `v` represents the constraint field and we can switch its source
to a new representative `u`, periodic uniqueness for the equation over
the host shows that `u` still represents the constraint field. -/
theorem switch {v u : ℋ VecF} (r : Ink gray (Floor k) kHost 1 v)
    (s : Ink gray (Floor k) kHost 1 u)
    (p : Ev (Cyl.Periodic v Δ)) (q : Ev (Cyl.Periodic u Δ))
    (b : Blank k 1 (rule.C (gUOn k) - v))
    (e : Blank k 1 (over k u - shock k v)) :
    Blank k 1 (v-u) := by
  refine h.unique (r.sub s) ?_ ((h.equiv_vec r b).sub e |>.congr ?_)
  · evt [p, q] with a b
    exact Function.Periodic.sub a b
  · intro x m _
    evt [h.over_artist.sub r s m] with a
    rw [a]
    simp only [Pi.sub_apply, shock]
    abel

end Show

/-! ## Displaying fields from aligned coordinates; solving over the host -/

abbrev display (k : ℋ Knob) (u : ℋ (X 4 → E)) : ℋ (X 4 → E) := u ∘ chartInvOn k
abbrev align (k : ℋ Knob) (u : ℋ (X 4 → E)) : ℋ (X 4 → E) := u ∘ chartOn k

/-- Echo requirement, under a flag. -/
abbrev Often (p : Prop) (f : ℋ (X 4 → E)) := p → Ev (Cyl.Periodic f Δ)
abbrev FixedOften (p : Prop) (w : ℋ (ℝ → ℝ)) := p → Ev (∀ s t, w s = w t)

variable {p : Prop}

theorem FixedOften.tab (b : FixedOften p w) (r : ℝ) : FixedOften p (tab w r) :=
  fun h => (b h).mono fun e s t => congrArg (ε r * ·) (e s t)

omit [NormedSpace ℝ E] in
theorem Often.add (a : Often p u) (b : Often p v) : Often p (u+v) :=
  fun h => ((a h).and (b h)).mono fun q => Function.Periodic.add q.1 q.2

omit [NormedSpace ℝ E] in
theorem Often.neg (a : Often p u) : Often p (-u) :=
  fun h => (a h).mono fun q x => congrArg Neg.neg (q x)

omit [NormedSpace ℝ E] in
theorem Often.zero : Often p (0 : ℋ (X 4 → E)) := fun _ => .all (fun _ => rfl)

namespace Show
variable [Climate] [Ladder] (h : Show k)
include h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem display_align : Ev (display k (align k u) = u) := by
  evt [h.picture.book.right] with r
  exact funext fun y => congrArg u (r y)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem display_often (r : Often p u) : Often p (display k u) := by
  intro m
  evt [r m, h.solution.periodic] with a q
  exact fun x => (congrArg u (shift_echo .back (pose_periodic q) x)).trans (a _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem align_often (r : Often p u) : Often p (align k u) := by
  intro m
  evt [r m, h.solution.periodic] with a q
  exact fun x => (congrArg u (shift_echo .fwd (pose_periodic q) x)).trans (a _)

theorem fit_solver (x : ℋ (X 4)) :
    K.g.Fits ⊤ (chartOn k) x (fun _ => RSolver) (fun _ => RSolver) :=
  (h.picture.clear.at_ _).larger_fits .fwd loosen

/-- A challenge becomes a slow force in aligned coordinates. -/
theorem align_split (r : Challenge w u) {c : ℋ ℝ} :
    Split K.g wheel.slow n c w (align k u) :=
  ⟨_, fun x => SplitAt.of_sym fun _ => (r _).comp (h.fit_solver x)⟩

/-- Returning to lab gives rough bounds from slow estimates. -/
theorem display_split {c : ℝ}
    (r : Split K.g wheel.slow n c w u) (l : kHost ≤ n) (b : kHost ≤ c) :
    Sketch k w (display k u) := by
  intro x m
  have z : Ev (chartInvOn k x ∈ wheel.slow.wedge) := by
    unfold EuInside at m
    evt [m, wedge95_subset] with a p
    exact p a
  have s := r.sym_low (h.wheeled.ok.good Climate.rim) z l b
  have d := h.back_fit x (s := RSolver) loosen
  exact (s.comp (d.lower le_top)).cost (fun _ => by unfold pace RSolver; dominance only)

theorem display_force {u : ℋ TenF} (r : wheel.Force w u) :
    Sketch k w (display k u) := by
  have l : kHost ≤ kAcc := by unfold kHost kAcc; omega
  exact h.display_split r (by exact_mod_cast l) ((Nat.cast_le.mpr l).trans tail_acc)

theorem display_aux {u : ℋ VecF} (r : wheel.Aux w u) :
    Sketch k w (display k u) :=
  h.display_split r (WithTop.coe_le_coe.mpr (aux_level.trans (Nat.sub_le _ _)))
    ((le_add_of_nonneg_right zero_le_one).trans aux_depth)

theorem display_source {u : ℋ VecF} (r : wheel.AuxForce w u) :
    Sketch k w (display k u) :=
  h.display_split r (WithTop.coe_le_coe.mpr aux_level) (le_sub_iff_add_le.mpr aux_depth)

theorem display_test {u : ℋ VecF} {x : ℋ (X 4)} (b : Bay k x) :
    Ev (over k (display k u) x = display k ((uDraftOn k).testC u) x) := by
  evt [h.law_bay b, h.round x] with p e
  exact (p.2.2 _).trans (congrArg _ e.symm)

end Show

variable {g : ℋ VecF}

/-- Reachable using slow fields (and periodic if `p`). -/
abbrev SlowAnswers (k : ℋ Knob) (w : ℋ (ℝ → ℝ)) (p : Prop) :=
  Answers k w (fun u => over k (display k u)) (fun v => wheel.Aux (tab w (-0.01)) v ∧ Often p v)

namespace Show
variable [Climate] [Ladder] (h : Show k)
include h

/-- Slow force (with weight) arises via `over` from a slow field
(with weight times `H^0.01`) up to blank discrepancy. Can preserve periodicity.

Ascend using slow force remainders. To reach one minus a new one, use station solver;
the station-to-host transfer gives the new remainder with a gain. -/
theorem host_solve (hw : K.g.StepEnv w) (hg : wheel.AuxForce w g) (gp : Often p g) :
    SlowAnswers k w p (display k g) := by
  have m : Medium k w (SlowAnswers k w p) :=
    answers_medium (by sati) ⟨Split.zero, Often.zero⟩
      (fun s t => ⟨Split.add s.1 t.1, s.2.add t.2⟩)
      (fun s t => h.over_artist.add hw (h.display_aux s.1).paid (h.display_aux t.1).paid)
  apply m.ascend id (fun i => i.blank) (display k)
    (fun b v => wheel.AuxForce (tab w b) v ∧ Often p v) 0 (fun s => h.display_source s.1)
  · exact ⟨g, ⟨Split.mono hg (tab_zero _), gp⟩, m.free (by simpa using Blank.zero)⟩

  rintro b v l ⟨s, echo⟩ _
  obtain ⟨d, bound, eqn, per⟩ := h.low.station_solve h.wheeled.ok (tab_step hw _) s
  have dper : Often p d := fun m => (echo m).mp per
  have da : wheel.Aux (tab w (b - 0.01)) d :=
    Split.mono bound fun _ => by unfold tab ε; dominance only
  obtain ⟨src, ech⟩ := h.low.transfer h.aux_at (tab_step hw _) da
  refine ⟨_, ⟨Split.neg (Split.mono src ?_), Often.neg (fun m => (dper m).mp ech)⟩,
    d, ⟨Split.mono da (tab_lower _ (by linarith only [l])), dper⟩, Blank.zero.congr ?_⟩
  · intro t
    unfold tab ε; dominance only
  · intro x _ bay
    evt [h.display_test (u := d) bay, eqn, bay] with a e r
    change over k (display k d) x - (v _ - -(display k ((uDraftOn k).testC d) x -
      still.testC d (chartInvOn k x))) = 0
    rw [a, e (interior_subset r)]
    abel

end Show

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
