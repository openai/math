module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.FamilyNear
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.TankBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Basic properties of joint closeness

In particular a joint comparison with a *constant family* gives a Lipschitz
constant in parameters (with one less order), by the mean value theorem.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {n k : ℕ} {Z a b : ℝ}

section Slice
open SmoothBranching

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E × F → G} {x x' : E} {y : F}
  {P : Set E}

lemma JetNear.slice (h : JetNear k f g (x,y) a) :
    JetNear k (fun z => f (x,z)) (fun z => g (x,z)) y a := by
  refine ⟨h.1.comp y (contDiffAt_const.prodMk contDiffAt_id), le_trans ?_ h.2⟩
  -- as in SB TaylorAPI
  let L := ContinuousLinearMap.inr ℝ E F
  have he (z) : (x,0) + L z = (x,z) := Prod.ext (add_zero _) (zero_add _)
  rw [← he y] at h
  have hn : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one fun z => by
      change ‖((0,z) : E × F)‖ ≤ _
      simp [Prod.norm_def]
  have hc := jnorm_comp_clm L
    (h.1.comp (f := fun z => (x,0) + z) (L y) (contDiffAt_const.add contDiffAt_id))
  simp only [Function.comp_def, he, jnorm_comp_add_left, max_eq_left hn,
    one_pow, one_mul] at hc
  exact hc

private lemma move {S : Set E} {u : E → F} {d : E}
    (hs : Convex ℝ S) (hc : ∀ z ∈ S, ContDiffAt ℝ ((k+1:ℕ):ℕ∞ω) u z)
    (h : ∀ z ∈ S, jnorm (k+1) u z ≤ a) (hx : x ∈ S) (hy : d + x ∈ S) :
    JetNear k (fun z => u (d + z)) u x (a * ‖d‖) := by
  have hk : (k : ℕ∞ω) ≤ ((k+1:ℕ):ℕ∞ω) := by exact_mod_cast k.le_succ
  have h₁ : ContDiffAt ℝ k (fun z => u (d + z)) x :=
    ((hc _ hy).of_le hk).comp _ (contDiffAt_const.add contDiffAt_id)
  have h₂ := (hc _ hx).of_le hk
  refine ⟨h₁.sub h₂, jnorm_le_iff.mpr (fun j hj => ?_)⟩
  have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  rw [iteratedFDeriv_sub_apply (h₁.of_le hj') (h₂.of_le hj'), iteratedFDeriv_comp_add_left]
  have hd (z) (hz : z ∈ S) : DifferentiableAt ℝ (iteratedFDeriv ℝ j u) z :=
    (hc z hz).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_of_le hj)
  convert hs.norm_image_sub_le_of_norm_fderiv_le hd _ hx hy using 1
  · rw [add_sub_cancel_right]
  · intro z hz
    have hb := jnorm_le_iff.mp (h z hz) (j+1) (Nat.add_le_add_right hj 1)
    rwa [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      LinearIsometryEquiv.norm_map] at hb

lemma JetNear.slow {g : F → G}
    (hs : Convex ℝ P)
    (h : ∀ z ∈ P, JetNear (k+1) f (fun p => g p.2) (z,y) a)
    (hx : x ∈ P) (hx' : x' ∈ P) :
    JetNear k (fun z => f (x,z)) (fun z => f (x',z)) y (a * dist x x') := by
  let d : E × F := (x - x', 0)
  have he (z) : d + (x', z) = (x, z) := Prod.ext (sub_add_cancel ..) (zero_add _)
  have hn : dist x x' = ‖d‖ := by simp [d,Prod.norm_def,dist_eq_norm_sub]
  rw [hn]
  let u := f - (fun z => g z.2)
  have hu (z) (hz : z ∈ P ×ˢ {y}) :
      ContDiffAt ℝ ((k+1:ℕ):ℕ∞ω) u z ∧ jnorm (k+1) u z ≤ a := by
    rcases z with ⟨z,w⟩
    rcases hz with ⟨hz, rfl⟩
    exact h _ hz
  have hm := (move (hs.prod (convex_singleton y))
    (fun z hz => (hu z hz).1) (fun z hz => (hu z hz).2) (d := d) (x := (x',y))
    ⟨hx',rfl⟩ (by rw [he]; exact ⟨hx,rfl⟩)).slice
  have heq : (fun z => u (d + (x', z))) - (fun z => u (x', z)) =
      (fun z => f (x,z)) - (fun z => f (x',z)) := by
    funext z
    simp only [Pi.sub_apply, he, u]
    abel
  rw [JetNear, ←heq]
  exact hm

end Slice

variable {c d e : Param → Chest}

lemma FamilyNear.mono (h : FamilyNear k Z c d a) (hle : n ≤ k) (hab : a ≤ b) :
    FamilyNear n Z c d b :=
  ⟨h.nonneg.trans hab, fun hz hp hu => (h.slab hz hp hu).mono hle hab,
    fun hz hp hu => (h.tail hz hp hu).mono hle hab⟩

lemma FamilyNear.symm (h : FamilyNear k Z c d a) : FamilyNear k Z d c a :=
  ⟨h.nonneg, fun hz hp hu => (h.slab hz hp hu).symm,
    fun hz hp hu => (h.tail hz hp hu).symm⟩

lemma FamilyNear.trans (h : FamilyNear k Z c d a) (h' : FamilyNear k Z d e b) :
    FamilyNear k Z c e (a+b) :=
  ⟨add_nonneg h.nonneg h'.nonneg,
    fun hz hp hu => (h.slab hz hp hu).trans (h'.slab hz hp hu),
    fun hz hp hu => (h.tail hz hp hu).trans (h'.tail hz hp hu)⟩

variable {z z' : Param}

lemma FamilyNear.at (h : FamilyNear k Z c d a) (hz : z ∈ params) :
    Near k Z (c z) (d z) a :=
  ⟨h.nonneg, fun _ hp hu => (h.slab hz hp hu).slice,
    fun _ hp hu => (h.tail hz hp hu).slice⟩

lemma FamilyNear.slow {s : Chest}
    (h : FamilyNear (k+1) Z c (fun _ => s) a)
    (hz : z ∈ params) (hz' : z' ∈ params) :
    Near k Z (c z) (c z') (a * dist z z') :=
  ⟨mul_nonneg h.nonneg dist_nonneg,
    fun p hp hu => JetNear.slow (f := lensed c p) (g := s.u ∘ p.lens)
      convex_params (fun _ hw => h.slab hw hp hu) hz hz',
    fun _ hp hu => JetNear.slow (f := ending c) (g := Scri.tail s.S)
      convex_params (fun _ hw => h.tail hw hp hu) hz hz'⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest
