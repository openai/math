module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Closeness for late compact slabs

`Near` is the topology used to estimate the continuation from compact
slabs to the initial Kerr slab. It includes control on the tail of the
prescribed radiation. All derivatives on AP states in this norm are
**conormal** at the scri radial face.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false
noncomputable section

open Set AP
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Recenter for conormal jets. -/
def AP.Pt.lens (p q : Pt) : Pt := ((q.v, p.w * (1 + q.w - p.w)), q.u)

lemma AP.Pt.lens_self (p : Pt) : p.lens p = p := by
  rw [Pt.lens, add_sub_cancel_right, mul_one]

lemma AP.Pt.contDiff_lens {n : ℕ∞ω} : ContDiff ℝ n (Function.uncurry Pt.lens) :=
  (contDiff_snd.fst.fst.prodMk (contDiff_fst.fst.snd.mul
    ((contDiff_const.add contDiff_snd.fst.snd).sub contDiff_fst.fst.snd))).prodMk contDiff_snd.snd

namespace Chest

section Jets
open SmoothBranching

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def JetNear (k : ℕ) (f g : E → F) (x : E) (a : ℝ) : Prop :=
  ContDiffAt ℝ k (f - g) x ∧ jnorm k (f - g) x ≤ a

variable {j k : ℕ} {f g h : E → F} {x : E} {a b : ℝ}

lemma JetNear.mono (h : JetNear k f g x a) (hjk : j ≤ k) (hab : a ≤ b) :
    JetNear j f g x b :=
  ⟨h.1.of_le (by exact_mod_cast hjk), (jnorm_mono hjk).trans (h.2.trans hab)⟩

lemma JetNear.self : JetNear k f f x 0 := by
  rw [JetNear, sub_self, jnorm_zero_fun]
  exact ⟨contDiffAt_const, le_rfl⟩

lemma JetNear.symm (h : JetNear k f g x a) : JetNear k g f x a := by
  rw [JetNear, ← neg_sub, jnorm_neg]
  exact ⟨h.1.neg, h.2⟩

lemma JetNear.trans (h₁ : JetNear k f g x a) (h₂ : JetNear k g h x b) :
    JetNear k f h x (a + b) := by
  rw [JetNear, ← sub_add_sub_cancel f g h]
  exact ⟨h₁.1.add h₂.1, (jnorm_add h₁.1 h₂.1).trans (add_le_add h₁.2 h₂.2)⟩

end Jets

/-- Conormal closeness. -/
structure Near (k : ℕ) (Z : ℝ) (c d : Chest) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  slab (p) : p ∈ (late Z).set → ‖p.u‖ ∈ Icc (1 / 2 : ℝ) 2 →
    JetNear k (c.u ∘ p.lens) (d.u ∘ p.lens) p a
  tail (p : Scri.Sky) : p.1 ∈ Icc 0 1 → ‖p.2‖ ∈ Icc (1 / 2 : ℝ) 2 →
    JetNear k (Scri.tail c.S) (Scri.tail d.S) p a

/-- Approximability by smooth AP slabs, with a common scri germ. -/
structure Approx (k : ℕ) (Z : ℝ) (c : Chest) : Prop where
  late : c.Late k Z
  approx : ∃ b > 0, ∀ a > 0, ∃ d : Chest,
    d.Late ∞ Z ∧ Near k Z d c a ∧ d.S = c.S ∧
    ∀ p ∈ (Chest.late Z).set, p.w ≤ b → d.u p = c.u p

variable {j k : ℕ} {Z : ℝ} {c d e : Chest} {a b : ℝ}

lemma Near.mono (h : Near k Z c d a) (hjk : j ≤ k) (hab : a ≤ b) :
    Near j Z c d b :=
  ⟨h.nonneg.trans hab, fun p hp hu => (h.slab p hp hu).mono hjk hab,
    fun p hp hu => (h.tail p hp hu).mono hjk hab⟩

lemma Near.weaken (h : Near k Z c d a) (hab : a ≤ b) : Near k Z c d b :=
  h.mono le_rfl hab

lemma Near.self : Near k Z c c 0 :=
  ⟨le_rfl, fun _ _ _ => JetNear.self, fun _ _ _ => JetNear.self⟩

lemma Near.symm (h : Near k Z c d a) : Near k Z d c a :=
  ⟨h.nonneg, fun p hp hu => (h.slab p hp hu).symm, fun p hp hu => (h.tail p hp hu).symm⟩

lemma Near.trans (h : Near k Z c d a) (h' : Near k Z d e b) :
    Near k Z c e (a + b) :=
  ⟨add_nonneg h.nonneg h'.nonneg,
    fun p hp hu => (h.slab p hp hu).trans (h'.slab p hp hu),
    fun p hp hu => (h.tail p hp hu).trans (h'.tail p hp hu)⟩

end Chest

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
