module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.EffDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveFreeze
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveAllowed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Dial

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false
open scoped Accelerate FastAdditive FastGear

/-!
# Norming the stationary admissible frames

We will coordinatize a retraction and prescribe marks on the output.
This is particularly convenient with a normed space.
-/

section
namespace Gear

variable {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F]
    {n : ℕ} {s : ℝ} {f : ℋ F} {f₀ : F}

/-- Freeze convergence gives actual norm convergence at each fixed period. -/
public theorem Freeze.norm_cv (h : Freeze n f f₀) (hs : s ≤ n) (k : ℕ) :
    Cv (norm k s (f-f₀)) 0 := by
  have b : Cv (DSS.periodNorm k (fun i => strip i s (f-f₀))) 0 := by
    have c : Continuous (DSS.periodNorm k) := by unfold DSS.periodNorm; fun_prop
    have l : Cv (fun i => strip i s (f-f₀)) (fun _ => 0) :=
      tendsto_pi_nhds.mpr (h.stripLim hs).cv
    simpa [DSS.periodNorm_const] using! (c.tendsto _).comp l
  exact squeeze_zero (fun _ => norm_nonneg ..)
    (fun _ => norm_le.mpr fun j =>
      DSS.periodNorm_mono k (fun _ => Torus.hnorm_nonneg ..) (fun _ => strip_tap ..)) b

/-- Conversely, norm convergence gives Freeze convergence at a lower order. -/
public theorem Freeze.of_norm_cv [Thin F] {k : ℕ} (hk : 0 < k)
    (h : Ev (Has k s f)) (h₀ : Has k s f₀) (c : Cv (norm k s (f-f₀)) 0)
    (hs : 4 + (n:ℝ) < s) : Freeze n f f₀ := by
  have t := tiny_of_norm (h.mono fun a => a.sub h₀) c
  exact (t.uloc (Ev.all hk)).stripLim.freeze h h₀ hs

/-- Freeze convergence under a converging change of scale. -/
public theorem Freeze.rescale {m : ℕ∞} {r : ℋ ℝ} {r₀ : ℝ}
    (h : Freeze m f f₀) (c : Cv r r₀) (p : 0 < r₀) :
    Freeze m (scale r f) (scale r₀ f₀) := by
  have e := c.eventually (lt_mem_nhds p)
  refine ⟨?_, h.reg₀.scale p, fun i x hx y cy => ?_⟩
  · evt [h.reg, e] with h e; exact h.scale e
  rw [scale_ch i p]
  have j := (CvJet.const c).smul (CvJet.id (k := m) cy)
  refine ((h.tap i _ (smul_ne_zero p.ne' hx) _ j.val).comp j).congr ?_ .rfl
  evt [e]
  rw [scale_ch i e]
  rfl

end Gear
end

namespace Cycle

open Solve Topology

@[expose] public section

def admissible (p : ℕ) : Submodule ℝ Frame where
  carrier := Set.ofPred (Admissible p)
  zero_mem' := ⟨Gear.has_zero, Gear.css_zero, .zero⟩
  add_mem' hx hy := ⟨hx.1.add hy.1, hx.2.1.add hy.2.1, hx.2.2.add hy.2.2⟩
  smul_mem' a _ hx := ⟨hx.1.smul a, hx.2.1.smul a, hx.2.2.smul a⟩

/-- Stationary admissible frames of Sobolev regularity `p`, with the corresponding
 Gear norm. -/
def Canvas (p : ℕ) : Type := admissible p
  deriving AddCommGroup, Module ℝ

namespace Canvas
variable {p q : ℕ}

abbrev frame (u : Canvas p) : Frame := u.1

abbrev g (u : Canvas p) : Met := u.frame.g

theorem adm (u : Canvas p) : Admissible p u.frame := u.2

theorem has (u : Canvas p) : Gear.Has 1 p u.frame := u.adm.1

theorem css (u : Canvas p) : Gear.CSS u.frame := u.adm.2.1

@[ext]
theorem ext {u v : Canvas p} (h : u.frame = v.frame) : u = v :=
  Subtype.ext h

def frameNorm : AddGroupNorm (Canvas p) where
  toFun u := Gear.norm 1 p u.frame
  map_zero' := Gear.norm_zero _ _
  add_le' u v := u.has.norm_add v.has
  neg' u := u.has.norm_neg
  eq_zero_of_map_eq_zero' u h := ext ((u.has.norm_eq_zero Nat.one_pos).mp h)

instance : NormedAddCommGroup (Canvas p) :=
  fast_instance% frameNorm.toNormedAddCommGroup

instance : NormedSpace ℝ (Canvas p) where
  norm_smul_le a u := (u.has.norm_smul a).le

theorem norm_eq (u : Canvas p) : ‖u‖ = Gear.norm 1 p u.frame := rfl

def lower (le : q ≤ p) : Canvas p →L[ℝ] Canvas q :=
  have le' : (q:ℝ) ≤ p := by exact_mod_cast le
  let f : Canvas p →ₗ[ℝ] Canvas q :=
    { toFun u := ⟨u.frame, u.has.lower le', u.adm.2⟩
      map_add' _ _ := ext rfl
      map_smul' _ _ := ext rfl }
  f.mkContinuous 1 (fun u => by rw [one_mul]; exact u.has.norm_lower le')

theorem lower_frame (le : q ≤ p) (u : Canvas p) :
    (lower le u).frame = u.frame := rfl

theorem freeze {a : ℋ (Canvas p)} {x : Canvas p} (c : Cv a x)
    (m : 4 + (q : ℝ) < p) :
    Gear.Freeze q a.frame x.frame :=
  .of_norm_cv Nat.one_pos (Ev.all a.has) x.has (tendsto_iff_norm_sub_tendsto_zero.mp c) m

end Canvas

/-- Input regularity for a retraction producing usable frames at level n. -/
def high (n : ℕ) := 8 * fee n

abbrev Input (n : ℕ) := ℝ × Canvas (high n)

/-- Retraction is Lipschitz into usable stationary solutions near this point. -/
structure Warm {n : ℕ} (r : Input n → Canvas (fee n)) (p : Input n) : Prop where
  usable : ∀ᶠ b in 𝓝 p, Usable n (r b).frame
  lip : ∃ K S, S ∈ 𝓝 p ∧ LipschitzOnWith K r S

namespace Warm

variable {n : ℕ} {r : Input n → Canvas (fee n)} {p : Input n}

theorem cont (h : Warm r p) : ContinuousAt r p := by
  obtain ⟨_, _, hp, hl⟩ := h.lip
  exact hl.continuousOn.continuousAt hp

theorem near (h : Warm r p) : ∀ᶠ b in 𝓝 p, Warm r b := by
  obtain ⟨K, S, hS, hL⟩ := h.lip
  filter_upwards [h.usable.eventually_nhds, eventually_eventually_nhds.mpr hS] with b hb hbS
  exact ⟨hb, K, S, hbS, hL⟩

theorem slow (h : Warm r p) {a b : ℋ (Input n)} {c : ℋ ℝ}
    (ha : Cv a p) (hb : Cv b p) (hd : Cv (c • (a-b)) 0) :
    Cv (c • (r a - r b)) 0 := by
  obtain ⟨K, S, hp, hl⟩ := h.lip
  apply small_smul (C := K) hd
  evt [ha.eventually hp, hb.eventually hp] with a' b'
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact hl.dist_le_mul a a' b b'

end Warm
end
end Cycle

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
