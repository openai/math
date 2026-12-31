module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyFarStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sky.FarAnalysis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus

/-!
# Attaching a round Bondi frame from far estimates

We extend the conformal metric right through null infinity. This lets
us provide ordinary chart (not half-chart) estimates, prescribed causal
structure and push-up locally even at corners with artificial stops.

The frame is produced in any ambient manifold matching the model through
a suitable patch. It uses `u` (optical here) as label. The defining function
may be `y` divided by a positive constant `c` to account for length units.

See CLK W3a, V Q7 and the "outer end" (`parts/causal`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix Matrix.Norms.Elementwise

/-- The far-model region through null infinity. -/
def through (G T : ℝ) : Set (V 4) :=
  {x | sp x ≠ 0 ∧ x 0 < G ∧ t x < T}

/-- Future null infinity in the model. -/
def face (T : ℝ) : Set (V 4) :=
  {x | sp x ≠ 0 ∧ x 0 = 0 ∧ t x < T}

lemma isOpen_through (G T : ℝ) : IsOpen (through G T) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  exact inter_mem (isOpen_domain.mem_nhds hx.1) (inter_mem
    ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds hx.2.1))
    ((contDiffAt_t (k := 0) hx.1).continuousAt.eventually (gt_mem_nhds hx.2.2)))

lemma face_subset_through {G T : ℝ} (hG : 0 < G) :
    face T ⊆ through G T := fun _ hx => ⟨hx.1, hx.2.1.trans_lt hG, hx.2.2⟩

def faceMetric (h : V 4 → Mat 4 4) (ζ : V 3) : Mat 4 4 :=
  limUnder (𝓝[>] 0) fun Y => h (tx Y ζ)

def faceLapse (h : V 4 → Mat 4 4) (ζ : V 3) : ℝ :=
  limUnder (𝓝[>] 0) fun Y => lapse (h (tx Y ζ)) (tx Y ζ)

/-- Extend by freezing coefficients in double null form. -/
def hExt (h : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  if 0 < x 0 then h x
  else faceMetric h (sp x) +
    (2 * x 0 * faceLapse h (sp x)) • Matrix.vecMulVec (dt x) (dt x)

def farLor (h : V 4 → Mat 4 4) : Lor (flat 4) where
  cone x := cone (hExt h x) x

lemma hExt_pos {h : V 4 → Mat 4 4} {x : V 4} (hx : 0 < x 0) :
    hExt h x = h x := ite_eq_left hx

variable {M : Mfd 4}

/-- A conformal completion to equip with a frame. `j` identifies it near the
boundary with the far model. The hypothesis `local_mem` concerns the choice of
region of interest, not a requirement to cover the whole ambient patch. -/
structure FramePatch (h : V 4 → Mat 4 4) (T c : ℝ)
    (j : OpenPartialHomeomorph (V 4) M)
    (g hM : Lor M) (Ω : M → ℝ) (P D : Set M) : Prop where
  c_pos : 0 < c
  reg : Reg M 3
  good : hM.GoodOn univ
  sub : P ⊆ D
  local_mem : ∀ x ∈ D, ∀ᶠ z in 𝓝 x, (z ∈ D ↔ 0 ≤ Ω z) ∧ (z ∈ P ↔ 0 < Ω z)
  cd : ∀ x ∈ D, CdAt M line 2 Ω x
  conformal : ∀ x ∈ P, hM.mat x = Ω x ^ 2 • g.mat x
  same : g.SameCones hM
  image : j '' face T = D \ P
  source : face T ⊆ j.source
  iso : ∀ x ∈ face T, ∀ᶠ z in 𝓝 x,
    CdAt (flat 4) M 3 j z ∧ (jac (flat 4) M j z).det ≠ 0 ∧
    ((hM.cone (j z)).pull (jac (flat 4) M j z) = (farLor h).cone z) ∧
    Ω (j z) = y z / c

namespace SkyChart

/-- Polar parametrization of far Cartesian coordinates. -/
def cart (Y s : ℝ) (θ : sph 2) : V 4 := tx Y (Real.exp (-s) • sph.incl θ)

def direction (x : V 4) : sph 2 := sph.toSph (sp x)

section
variable (h : V 4 → Mat 4 4)

/-- The angular velocity of `N` at Scri, computed with the trace metric. -/
def field (q : ℝ × sph 2) : V 2 :=
  let x := cart 0 q.1 q.2
  jac (flat 4) (sph 2) direction x *ᵥ N (hExt h x) x

/--
Transport past the compactified end, running packed time.
We use the union of all intervals on which the hypotheses are available.
This makes the angles independent of the final time used in the construction.
-/
def transport : Evolution (sph 2) :=
  mode (sph 2) {q | ∃ G T C, SkyEst 3 h G T C ∧ q.1 < Sky.packTime T}
    (Sky.compactify 0 (field h) + Sky.compactify 2 (field h))

/-- The angular map, from the round sphere to the cut. -/
def angle (q : ℝ × sph 2) : sph 2 := (transport h).flow 0 q.2 (Sky.packTime q.1)

/-- The inverse angular map. -/
def backAngle (q : ℝ × sph 2) : sph 2 := (transport h).flow (Sky.packTime q.1) q.2 0

end

/-- Optical label -> logarithmic time. -/
def logTime (u : ℝ) := -Real.log (1 - u)

end SkyChart
open SkyChart

/-- Placement of the frame in far coordinates. -/
def skyCart (h : V 4 → Mat 4 4) (p : ℝ × sph 2) : V 4 :=
  cart 0 (logTime p.1) (SkyChart.angle h (logTime p.1, p.2))

/-- Frame data on a larger manifold. -/
def sky (h : V 4 → Mat 4 4) (T c : ℝ) (Ω : M → ℝ)
    (j : OpenPartialHomeomorph (V 4) M) : Sky M where
  Ω := Ω
  top := 1 - Real.exp (-T)
  e := j ∘ skyCart h
  lapse p := c * lapse (hExt h (skyCart h p)) (skyCart h p)

namespace SkyChart

theorem optical_lt_one (T : ℝ) : 1 - Real.exp (-T) < 1 :=
  sub_lt_self _ (Real.exp_pos _)

theorem strictMono_optical : StrictMono (fun s : ℝ => 1 - Real.exp (-s)) :=
  fun _ _ h => sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) _

theorem logTime_optical (T : ℝ) : logTime (1 - Real.exp (-T)) = T := by
  rw [logTime, sub_sub_cancel, Real.log_exp, neg_neg]

theorem optical_logTime {u : ℝ} (hu : u < 1) : 1 - Real.exp (-logTime u) = u := by
  rw [logTime, neg_neg, Real.exp_log (sub_pos.mpr hu), sub_sub_cancel]

variable (Y s : ℝ) (θ : sph 2)

theorem cart_zero : cart Y s θ 0 = Y := rfl

theorem sp_cart : sp (cart Y s θ) = Real.exp (-s) • sph.incl θ := sp_tx ..

theorem rad_cart : rad (sp (cart Y s θ)) = Real.exp (-s) := by
  rw [sp_cart, rad_smul, sph.rad_incl, mul_one, abs_of_pos (Real.exp_pos _)]

theorem sp_cart_ne : sp (cart Y s θ) ≠ 0 :=
  rad_pos_iff.mp ((rad_cart ..).symm ▸ Real.exp_pos _)

theorem t_cart : t (cart Y s θ) = s := by rw [t, rad_cart, Real.log_exp, neg_neg]

theorem u_cart : u (cart Y s θ) = 1 - Real.exp (-s) := by rw [u, rad_cart]

end SkyChart

theorem u_skyCart {p : ℝ × sph 2} {h : V 4 → Mat 4 4} (hp : p.1 < 1) :
    u (skyCart h p) = p.1 := (u_cart ..).trans (optical_logTime hp)

theorem skyCart_mem {p : ℝ × sph 2} {h : V 4 → Mat 4 4} {T : ℝ}
    (hp : p.1 < 1 - Real.exp (-T)) : skyCart h p ∈ face T := by
  refine ⟨sp_cart_ne _ _ _, rfl, ?_⟩
  rw [skyCart, t_cart]
  exact strictMono_optical.lt_iff_lt.mp
    ((optical_logTime (hp.trans (optical_lt_one T))).trans_lt hp)

theorem sky_label {h : V 4 → Mat 4 4} {T c : ℝ} {Ω : M → ℝ}
    {j : OpenPartialHomeomorph (V 4) M} {p : ℝ × sph 2}
    (hp : p ∈ (sky h T c Ω j).dom) :
    ∃ x ∈ face T, u x = p.1 ∧ (sky h T c Ω j).e p = j x := by
  change p.1 < 1 - Real.exp (-T) at hp
  exact ⟨_, skyCart_mem hp, u_skyCart (hp.trans (optical_lt_one _)), rfl⟩

class FrameAPI : Prop where
  dn_ext {G T C : ℝ} {h} : SkyEst 3 h G T C → ∀ x ∈ through G T, DN (hExt h x) x
  good {G T C : ℝ} {h} : SkyEst 3 h G T C → (farLor h).GoodOn (through G T)
  push {G T C : ℝ} {h} : SkyEst 3 h G T C → (farLor h).PushOn (through G T)
  frame {G T C c : ℝ} {h} {M : Mfd 4} {j} {g hM : Lor M} {Ω P D} :
    SkyEst 3 h G T C → FramePatch h T c j g hM Ω P D →
    (sky h T c Ω j).Ok g hM P D
  strong {G T C c : ℝ} {h} {M : Mfd 4} {j} {g hM : Lor M} {Ω P D} :
    SkyEst 3 h G T C → FramePatch h T c j g hM Ω P D →
    StrongEst h T → Sky.Strong hM P D

namespace SkyEst
export FrameAPI (dn_ext good push frame strong)
end SkyEst

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
