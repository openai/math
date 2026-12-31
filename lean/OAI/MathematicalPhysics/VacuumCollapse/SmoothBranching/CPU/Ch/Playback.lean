module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Film
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Wave propagation by chains

We now relate the *exact* propagator to the kernel chains. This is
done by testing against packets. We also have an exclusion principle
for remote sources, and type preservation. See Ch2–5, Ch7.

In `Act3` all the packet comparisons with chains are for output
packets with high spatial frequency. The remaining exclusion arguments
can use ellipticity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch

set_option backward.split false

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Ultra.Grow

open Bichar EAlg Param Ultra

open Set

/-! ## Wave interface -/

section
variable [Clock] [Green] [Latency] [Gait] [Graphite]

class Act3 : Prop where
  cost_w [Scale] {n : Hy Fld} {l r p d : Hy ℝ} {f : Hy CFld} :
    Showing n l r → Src l r f → Cost l r p d f →
    Std YY p → Ev (1 ≤ p ∧ p ≤ 1.1) → Std YY d →
      ∃ a : Hy ℝ, Std YY a ∧ Cost l r p a (w n l f)

  wait_std : Std YY wait
  wait_ge : Ev (1 ≤ wait)

  remote_w [Scale] {n : Hy Fld} {l r d : Hy ℝ} {f : Hy CFld} :
    Showing n l r → Src l r f → Cost l r 1.1 d f → Std YY d →
    ∀ {σ u : Hy ℝ} {A : Hy Beam} {X : Hy CFld},
      FocusedHigh σ u A X → Ev (b/4 ≤ u) → InCh A.x → Ev (A.time ∈ Icc (l+1) (r-1)) →
      (∀ y : Hy (V 4), InHall l r y → Ev (f y ≠ 0) → Ev (y 0 + wait*L ≤ A.time)) →
        ‖pair X (w n l f)‖ ≺[powb] 1

  pair_w [Scale] {n : Hy Fld} {l r r1 r2 : Hy ℝ} {F : Hy Sym} :
    Sketch n l r r1 r2 F →
    ∀ {σ u : Hy ℝ} {A : Hy Beam} {X : Hy CFld},
      FocusedHigh σ u A X → Ev (b/4 ≤ u) → InCh A.x → Ev (A.time ∈ Icc (l+1) (r-1)) →
      (∃ d : Hy ℝ, Std YY d ∧ Ev (rad (sp A.x) ≤ d ∧ d < r1)) →
    ∀ {τ v : Hy ℝ} {B : Hy Beam} {Y : Hy CFld},
      Focused τ v B Y → Ev (v ≤ 1.1) → InCh B.x → Ev (B.time ∈ Icc (l+1) (r-1)) →
    ∀ {G : Hy Grid}, Grid.Welcomes G (stage l r) X Y →
      ‖pair X (w n l Y) -
        (pair X (F.act 1 G Y) + star (pair (star X) (F.act 1 G (star Y))))‖ ≺[powb] 1

  retarded_w [Scale] {n : Hy Fld} {l r r1 r2 : Hy ℝ} {F : Hy Sym} :
    Sketch n l r r1 r2 F →
    ∀ {σ u : Hy ℝ} {A : Hy Beam} {X : Hy CFld},
      FocusedHigh σ u A X → Ev (b/4 ≤ u) → InCh A.x → Ev (A.time ∈ Icc (l+1) (r-1)) →
      (∃ d : Hy ℝ, Std YY d ∧ Ev (rad (sp A.x) ≤ d ∧ d < r1)) →
    ∀ {τ v : Hy ℝ} {B : Hy Beam} {Y : Hy CFld},
      Focused τ v B Y → Ev (v ≤ 1.1) → InCh B.x → Ev (B.time ∈ Icc (l+1) (r-1)) →
      Ev ((stage l r).Retards X Y) →
        ‖pair X (w n l Y) -
          (F.retarded 1 true X Y + star (F.retarded 1 true (star X) (star Y)))‖ ≺[powb] 1

export Act3 (cost_w wait_std wait_ge remote_w)

namespace Sketch
export Act3 (pair_w retarded_w)
end Sketch

end

/-! ## Finding sparse grids -/

namespace Grid
open scoped FilterAll

lemma fits_of_adj {G : Grid} {C : Studio} (hp : G.lo < G.hi)
    (hl : C.lo ≤ G.start) (hr : G.stop ≤ C.hi)
    (h : ∀ i ∈ G.steps, 0 ≤ G.time (i+1) - G.time i ∧ G.time (i+1) - G.time i ≤ C.step) :
    G.Fits C := by
  have mono (i j : ℕ) (hi : G.lo ≤ i) (hj : j ≤ G.hi) (hle : i ≤ j) : G.time i ≤ G.time j := by
    induction j, hle using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj' ih =>
      exact (ih (by omega)).trans (sub_nonneg.mp (h _ (G.mem_steps.mpr ⟨hi.trans hj', hj⟩)).1)
  refine ⟨hp, fun i hi => ?_⟩
  obtain ⟨a,b⟩ := G.mem_steps.mp hi
  exact ⟨hl.trans (mono _ _ le_rfl b.le a), sub_nonneg.mp (h i hi).1,
    (mono _ _ (by omega) le_rfl b).trans hr, (h i hi).2⟩

/-- Sparse grid with times spaced by `step/4`. Replace endpoints via
`ends`; it has a provisional final timestamp. -/
def bridge (step s t : ℝ) : Grid :=
  ⟨fun i => s + (i:ℝ) * (step/4), 0, max 1 ⌊(t-s)/(step/4)⌋₊⟩

lemma bridge_lt (step s t : ℝ) : (bridge step s t).lo < (bridge step s t).hi :=
  Nat.lt_of_succ_le (le_max_left 1 _)

private lemma bridge_last {s t a : ℝ} (ha : 0 < a)
    {i : ℕ} (hi : i+1 = (bridge a s t).hi) :
    (i ≠ 0 → ((i:ℝ)+1) * (a/4) ≤ t-s) ∧ t-s ≤ ((i:ℝ)+2) * (a/4) := by
  change i+1 = max 1 ⌊(t-s)/(a/4)⌋₊ at hi
  constructor
  · intro hp
    have he : i+1 ≤ ⌊(t-s)/(a/4)⌋₊ := by omega
    have hh := Nat.floor_pos.mp ((Nat.succ_pos _).trans_le he)
    have le := (Nat.le_floor_iff (zero_le_one.trans hh)).mp he
    rw [Nat.cast_add, Nat.cast_one] at le
    exact (le_div_iff₀ (by positivity)).mp le
  · have he : ⌊(t-s)/(a/4)⌋₊+1 ≤ i+2 := by omega
    exact (div_le_iff₀ (by positivity)).mp
      ((Nat.lt_floor_add_one _).le.trans (by exact_mod_cast he))

lemma bridge_fits {C : Studio} {s t s' t' : ℝ} (hp : 0 < C.step)
    (hw : C.lo ≤ s' ∧ s' ≤ t' ∧ t' ≤ C.hi)
    (hs : |s'-s| ≤ C.step/8) (ht : |t'-t| ≤ C.step/8) :
    ((bridge C.step s t).ends s' t').Fits C := by
  have he := bridge_lt C.step s t
  apply fits_of_adj
  · exact he
  · rw [ends_start]; exact hw.1
  · rw [ends_stop _ _ _ he]; exact hw.2.2
  intro i hi
  rw [ends_steps, mem_steps] at hi
  simp only [ends_time, ite_eq_right hi.2.ne]
  have hss := abs_le.mp hs
  have htt := abs_le.mp ht
  rw [ite_eq_right (show i+1 ≠ (bridge C.step s t).lo from Nat.succ_ne_zero _)]
  by_cases h : i+1 = (bridge C.step s t).hi
  · rw [ite_eq_left h]
    obtain ⟨a,b⟩ := bridge_last hp h
    simp only [bridge]
    split
    · subst i
      rw [Nat.cast_zero] at b
      exact ⟨sub_nonneg.mpr hw.2.1, by linarith only [hss.1,htt.2,b,hp]⟩
    · specialize a ‹_›
      constructor
      · linarith only [a,htt.1,hp]
      · linarith only [b,htt.2,hp]
  · rw [ite_eq_right h]
    simp only [bridge, Nat.cast_add, Nat.cast_one]
    split
    · subst i
      rw [Nat.cast_zero]
      constructor <;> linarith only [hss,hp]
    · constructor <;> linarith only [hp]

lemma bridge_sparse {a : Hy ℝ} (s t : Hy ℝ)
    (hp : Ev (0 < a)) (h : 1 ≲[Budget.level YY] a) :
    Sparse (bridge a s t) := by
  intro i j hi
  have d : Ev ((bridge a s t).time j - (bridge a s t).time i = ↑(j-i) * (a/4)) := by
    filter_upwards [hi] with _ hi
    rw [Nat.cast_sub hi.2.1]
    simp only [bridge]
    ring
  have hn : Ev (0 ≤ ((j-i:ℕ):ℝ)) := .of_forall (Nat.cast_nonneg _)
  ugrow [d,h,hp,hn]

lemma bridge_good {C : Hy Studio} {s t s' t' : Hy ℝ}
    (hp : Ev (0 < C.step)) (h : 1 ≲[Budget.level YY] C.step)
    (hw : Ev (C.lo ≤ s' ∧ s' ≤ t' ∧ t' ≤ C.hi))
    (hs : s'-s ≺[Budget.level YY] 1) (ht : t'-t ≺[Budget.level YY] 1) :
    Good ((bridge C.step s t).ends s' t') C := by
  have hs' : Ev (|s'-s| ≤ C.step/8) := by ugrow [hp,h,hs]
  have ht' : Ev (|t'-t| ≤ C.step/8) := by ugrow [hp,h,ht]
  exact (bridge_sparse s t hp h).good_ends (filter_all _ => bridge_fits ¡hp ¡hw ¡hs' ¡ht')

end Grid

section
variable [Gait] [Tempo]

lemma one_step : 1 ≲[Budget.level YY] step := by
  ugrow [step_pos, (step_std.map (·⁻¹)).level_bound]

lemma Grid.bridge_stage {s t s' t' l r : Hy ℝ}
    (hw : Ev (l ≤ s' ∧ s' ≤ t' ∧ t' ≤ r))
    (hs : s'-s ≺[Budget.level YY] 1) (ht : t'-t ≺[Budget.level YY] 1) :
    Grid.Good ((Grid.bridge step s t).ends s' t') (stage l r) :=
  Grid.bridge_good (C := stage l r) step_pos one_step hw hs ht

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch
