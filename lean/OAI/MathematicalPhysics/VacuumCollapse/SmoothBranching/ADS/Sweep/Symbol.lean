module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Symbol of the reduced PEC system

This file supplies pointwise algebra shared by several parts of the reflecting proof.

* The reduced spin operator has symmetric symbol `spin`, positive at future temporal
  covectors. A companion symbol `co` makes it a Dirac pair:
  multiplying the two at one covector gives its Lorentzian square (`spin_co`).
* The current `flow` for the full system combines transport and spin. This implements
  the energy device of SB ADf1.3 in the Dirac reduction: manifest symmetric flux on
  freely varied spin arrays, not using tracelessness, constraints etc. It works also
  for the linearized setting of ADp2. See `flow_causal`, `flow_pos`, `div_flow`.
* Wall spin reflection anticommutes with the conormal symbol; wall flux vanishes.
  `align` conjugates nearby reflection boundary conditions isometrically, without
  changing unknown spaces.
* `Mode` identities for the normalized full symbol `N` give geometric optics in a
  simple first-order form. The only modes needed are still transport (`still`) and
  the two null branches (`traveling`, `split`). Their polarization projectors and
  partial inverses work also for higher-order correctors (variants of ADp3);
  `lift` solves the reflection correction. `wedge` helps identify curvature of
  constraint-satisfying polarizations.
* `cd_` lemmas: smooth dependence of these tools near valid inputs.
* `round_zero`: related skew identity on the static cylinder.

Usage: generally qualify names with `Symbol`. `m` is coframe matrix, `ξ` and `ν`
coordinate covectors unless internal. If using slowed partial derivatives, slots
and cones are referred to those, not the bare chart: e.g. currents divergence uses
the corresponding linear combination of `pd_flow` identities.

Some definitions (nested CLMs) can be expensive to unify; use lemmas for
evaluation rather than unfolding, and type intermediates. Downstream consider
`attribute [local irreducible] Symbol.spin ...` after gathering rewrite rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Symbol

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix VRing

open CEFE
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Pairings

We use the standard Euclidean pairing on Spin and an arbitrary positive
definite pairing on Tr. We also give isometries (for the pairing, not the
norm) to vectors.
-/

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def asCL₂ (f : E →ₗ[ℝ] F →ₗ[ℝ] G) : E →L[ℝ] F →L[ℝ] G :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp f)

def euclideanPair {n : ℕ} (e : E ≃L[ℝ] V n) : E →L[ℝ] E →L[ℝ] ℝ :=
  asCL₂ (LinearMap.mk₂ ℝ (fun u v => e u ⬝ᵥ e v)
    (by simp [add_dotProduct]) (by simp [smul_dotProduct])
    (by simp [dotProduct_add]) (by simp [dotProduct_smul]))

end

def trDim := Module.finrank ℝ Tr

def trChart : Tr ≃L[ℝ] V trDim :=
  (Module.finBasis ℝ Tr).equivFun.toContinuousLinearEquiv

def spinIndex : Fin 4 × (Fin 3 ⊕ Fin 3) ≃ Fin 24 :=
  Fintype.equivOfCardEq (by simp)

set_option backward.isDefEq.respectTransparency.types false in
def spinChart : Spin ≃L[ℝ] V 24 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun u i =>
      let a := spinIndex.symm i
      Sum.elim (u a.1).1 (u a.1).2 a.2
    invFun := fun w i =>
      (fun j => w (spinIndex (i, .inl j)), fun j => w (spinIndex (i, .inr j)))
    map_add' := by
      intro u v; funext i; simp only [Pi.add_apply]
      rcases spinIndex.symm i with ⟨_, _|_⟩ <;> rfl
    map_smul' := by
      intro c u; funext i; simp only [Pi.smul_apply]
      rcases spinIndex.symm i with ⟨_, _|_⟩ <;> rfl
    left_inv := by intro u; simp
    right_inv := by
      intro w; funext i
      obtain ⟨⟨_, _|_⟩, rfl⟩ := spinIndex.surjective i <;> simp
  }

lemma spinChart_apply (u : Spin) (i : Fin 4) (j : Fin 3 ⊕ Fin 3) :
    spinChart u (spinIndex (i,j)) = Sum.elim (u i).1 (u i).2 j := by
  change Sum.elim (u _).1 (u _).2 (spinIndex.symm _).2 = _
  rw [Equiv.symm_apply_apply]

def pairSpin := euclideanPair spinChart
def pairTr := euclideanPair trChart

lemma pairSpin_formula (u v : Spin) :
    pairSpin u v = sum4 (fun i => dot (u i).1 (v i).1 + dot (u i).2 (v i).2) := by
  change spinChart u ⬝ᵥ spinChart v = _
  rw [dotProduct, ← spinIndex.sum_comp, Fintype.sum_prod_type]
  simp [spinChart_apply, sum4_eq, dot, sum3_eq]

def projTr : State →L[ℝ] Tr := ContinuousLinearMap.fst ℝ Tr Spin
def projSpin : State →L[ℝ] Spin := ContinuousLinearMap.snd ℝ Tr Spin

def pair : State →L[ℝ] State →L[ℝ] ℝ :=
  pairTr.bilinearComp projTr projTr + pairSpin.bilinearComp projSpin projSpin

lemma pair_apply (u v : State) :
    pair u v = pairTr u.tr v.tr + pairSpin u.spin v.spin := rfl

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure PD (p : E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  symm (x y) : p x y = p y x
  pos {x} : x ≠ 0 → 0 < p x x

lemma PD.nonneg {p : E →L[ℝ] E →L[ℝ] ℝ} (h : PD p) (x) : 0 ≤ p x x := by
  by_cases hx : x = 0
  · simp [hx]
  exact (h.pos hx).le

lemma euclideanPD [FiniteDimensional ℝ E] {n : ℕ} (e : E ≃L[ℝ] V n) :
    PD (euclideanPair e) where
  symm x y := dotProduct_comm (e x) (e y)
  pos {x} hx := by
    have : 0 ≤ e x ⬝ᵥ e x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact this.lt_of_ne (Ne.symm <| mt dotProduct_self_eq_zero.mp (by simpa))

end

lemma pdSpin : PD pairSpin := euclideanPD _
lemma pdTr : PD pairTr := euclideanPD _

protected lemma pd : PD pair where
  symm u v := by rw [pair_apply, pair_apply, pdTr.symm, pdSpin.symm]
  pos {u} hu := by
    rw [pair_apply]
    by_cases h : u.tr = 0
    · have h' : u.spin ≠ 0 := fun hn => hu (Prod.ext h hn)
      exact add_pos_of_nonneg_of_pos (pdTr.nonneg _) (pdSpin.pos h')
    · exact add_pos_of_pos_of_nonneg (pdTr.pos h) (pdSpin.nonneg _)

/-! ## Internal symbol -/

def diracL : Frm Spin →L[ℝ] Spin := LinearMap.toContinuousLinearMap {
  toFun := dirac
  map_add' := by intros; vring
  map_smul' := by intros; vring
}

def cliff : V 4 →L[ℝ] Spin →L[ℝ] Spin :=
  let f := fun (ξ : V 4) (s : Spin) => diracL (fun i => ξ i • s)
  asCL₂ (LinearMap.mk₂ ℝ f
    (by intros; unfold f; rw [← map_add]; congr 1; funext i; exact add_smul ..)
    (by intros; unfold f; rw [← map_smul]; congr 1; funext i; exact mul_smul ..)
    (by intros; unfold f; rw [← map_add]; congr 1; funext i; exact smul_add ..)
    (by intros; unfold f; rw [← map_smul]; congr 1; funext i; exact smul_comm ..))

lemma cliff_apply (ξ : V 4) (s : Spin) :
    cliff ξ s = dirac (fun i => ξ i • s) := rfl

def coCliff : V 4 →L[ℝ] Spin →L[ℝ] Spin :=
  cliff - (ContinuousLinearMap.proj 0).smulRight ((2:ℝ) • (1 : Spin →L[ℝ] Spin))

lemma coCliff_apply (ξ : V 4) (s : Spin) :
    coCliff ξ s = cliff ξ s - (2 * ξ 0) • s := by
  rw [mul_comm, mul_smul]
  rfl

/-! ## Symbol -/

def metric (m : Mat 4 4) := pull (eta 4) m

/-- Covectors in the coframe. -/
def frame (m : Mat 4 4) : V 4 →L[ℝ] V 4 :=
  (Matrix.toLin' m⁻¹ᵀ).toContinuousLinearMap

lemma frame_apply (m : Mat 4 4) (ξ : V 4) :
    frame m ξ = m⁻¹ᵀ *ᵥ ξ := rfl

def spin (m : Mat 4 4) : V 4 →L[ℝ] Spin →L[ℝ] Spin :=
  cliff.comp (frame m)

def co (m : Mat 4 4) : V 4 →L[ℝ] Spin →L[ℝ] Spin :=
  coCliff.comp (frame m)

lemma spin_eq (m : Mat 4 4) (ξ : V 4) :
    spin m ξ = cliff (frame m ξ) := rfl

lemma co_eq (m : Mat 4 4) (ξ : V 4) :
    co m ξ = coCliff (frame m ξ) := rfl

/-- A scalar on the transport block, and operator on the spin block. -/
def blocks : ℝ × (Spin →L[ℝ] Spin) →L[ℝ] State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (x.1 • (1 : Tr →L[ℝ] Tr)).prodMap x.2
    map_add' := by
      intro x y; ext1 s
      exact Prod.ext (add_smul x.1 y.1 s.1) rfl
    map_smul' := by
      intro c x; ext1 s
      exact Prod.ext (mul_smul c x.1 s.1) rfl
  }

lemma blocks_apply (c : ℝ) (f : Spin →L[ℝ] Spin) (s : State) :
    blocks (c, f) s = (c • s.tr, f s.spin) := rfl

/-- Coordinate principal symbol for ordinary coordinate differentials.
If some derivatives are slowed, scale their slots in ξ. -/
def symbol (m : Mat 4 4) : V 4 →L[ℝ] State →L[ℝ] State :=
  blocks.comp ((ContinuousLinearMap.proj 0).prod (spin m))

lemma symbol_apply (m : Mat 4 4) (ξ : V 4) (s : State) :
    symbol m ξ s = (ξ 0 • s.tr, spin m ξ s.spin) := rfl

def mirrorL (n : V 3) : Spin →L[ℝ] Spin := LinearMap.toContinuousLinearMap {
  toFun := mirrorSpin n
  map_add' := by intros; vring
  map_smul' := by intros; vring
}

def oddL (n : V 3) : Spin →L[ℝ] Spin :=
  (2:ℝ)⁻¹ • (1 - mirrorL n)

lemma oddL_apply (n : V 3) (s : Spin) : oddL n s = oddSpin n s := rfl

/-- The coframe unit inward (or outward) normal n underlying a conormal ν.
The sign of ν is not relevant to reflection. -/
structure Aligned (m : Mat 4 4) (ν : V 4) (n : V 3) : Prop where
  unit : dot n n = 1
  collinear : ∃ c : ℝ, frame m ν = c • tx 0 n

def flow (m : Mat 4 4) (s : State) : V 4 :=
  fun i => pair s (symbol m (Pi.single i 1) s)

def dt : V 4 := Pi.single 0 1

/-- Cone metric on covectors. -/
def g (m : Mat 4 4) := bil (metric m)⁻¹

/-- The Dirac block is invertible at non-null covectors. -/
def spinInv (m : Mat 4 4) (ξ : V 4) : Spin →L[ℝ] Spin :=
  (g m ξ ξ)⁻¹ • co m ξ

/-- Inverse of dt symbol. -/
def normalize (m : Mat 4 4) : State →L[ℝ] State :=
  blocks (1, spinInv m dt)

/-- Normalized symbol on the Dirac block. -/
def spinN (m : Mat 4 4) (ξ : V 4) : Spin →L[ℝ] Spin :=
  spinInv m dt * spin m ξ

/-- Normalized symbol. -/
def N (m : Mat 4 4) : V 4 →L[ℝ] State →L[ℝ] State :=
  (ContinuousLinearMap.compL ℝ State State State (normalize m)).comp (symbol m)

lemma N_apply (m : Mat 4 4) (ξ : V 4) :
    N m ξ = normalize m * symbol m ξ := rfl

/-! ## Modes -/

/-- Identities for the resonance projector (both still and null). For
a characteristic covector ξ, the normalized symbol has a kernel, and is
invertible on the complementary subspace. On the kernel, even a transverse
symbol projects as scalar times identity; i.e., a single group velocity. -/
structure Mode (m : Mat 4 4) (ξ : V 4) (P R : State →L[ℝ] State) (v : V 4) : Prop where
  idem : P * P = P
  kernel : N m ξ * P = 0
  cokernel : P * N m ξ = 0
  group (q : V 4) : P * N m q * P = (q ⬝ᵥ v) • P
  time : v 0 = 1
  solve : N m ξ * R = 1 - P
  left : R * N m ξ = 1 - P

/-- Project onto the transport block, resonant for purely spatial covectors. -/
def stillP : State →L[ℝ] State := blocks (1, 0)

def stillR (m : Mat 4 4) (ξ : V 4) : State →L[ℝ] State :=
  blocks (0, spinInv m ξ * spin m dt)

/-- Spin-block projector at a null covector. -/
def nullSpin (m : Mat 4 4) (ξ : V 4) : Spin →L[ℝ] Spin :=
  (2 * g m ξ dt)⁻¹ • (co m ξ * spin m dt)

def nullP (m : Mat 4 4) (ξ : V 4) : State →L[ℝ] State :=
  blocks (0, nullSpin m ξ)

def nullR (m : Mat 4 4) (ξ : V 4) : State →L[ℝ] State :=
  blocks ((ξ 0)⁻¹, (g m dt dt / (2 * g m ξ dt)) • (1 - nullSpin m ξ))

/-- Future ray velocity at time speed 1. -/
def nullV (m : Mat 4 4) (ξ : V 4) : V 4 :=
  (g m ξ dt)⁻¹ • ((metric m)⁻¹ *ᵥ ξ)

/-- Given an odd-part datum at the boundary and a transverse null
covector ξ, lift to a kernel element. Here ν is conormal, neither
orientation nor normalization required. -/
def liftSpin (m : Mat 4 4) (ξ ν : V 4) : Spin →L[ℝ] Spin :=
  (g m ξ ν)⁻¹ • (co m ξ * spin m ν)

/-- Local orthogonal conjugacy of mirrors, defined for x+n ≠ 0. -/
def align (x n : V 3) : Spin →L[ℝ] Spin :=
  mirrorL ((Real.sqrt (dot (x+n) (x+n)))⁻¹ • (x+n))

/-! ## Internal Clifford identities -/

lemma cliff_symm (ξ : V 4) (u v : Spin) :
    pairSpin (cliff ξ u) v = pairSpin u (cliff ξ v) := by
  rw [pairSpin_formula, pairSpin_formula, cliff_apply, cliff_apply]; vring_mod [ξ,u]

lemma cliff_cliff (ξ : V 4) (u : Spin) :
    cliff ξ (cliff ξ u) = (2 * ξ 0) • cliff ξ u + mdot ξ ξ • u := by
  rw [cliff_apply, cliff_apply]; vring_mod [ξ]

lemma cliff_time (ξ : V 4) (hξ : timelike ξ) {u : Spin} (hu : u ≠ 0) :
    0 < pairSpin u (cliff ξ u) := by
  have h := pdSpin.nonneg (cliff ξ u)
  rw [cliff_symm, cliff_cliff, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul] at h
  exact pos_of_mul_pos_right
    ((neg_pos.mpr (mul_neg_of_neg_of_pos hξ.2 (pdSpin.pos hu))).trans_le
      (neg_le_iff_add_nonneg.mpr h))
    (mul_nonneg (by norm_num) hξ.1.le)

/-! ## Principal symbol -/

lemma spin_symm (m : Mat 4 4) (ξ : V 4) (u v : Spin) :
    pairSpin (spin m ξ u) v = pairSpin u (spin m ξ v) :=
  cliff_symm _ _ _

lemma symbol_symm (m : Mat 4 4) (ξ : V 4) (u v : State) :
    pair (symbol m ξ u) v = pair u (symbol m ξ v) := by
  change pairTr (ξ 0 • u.tr) _ + pairSpin (spin m ξ _) _ =
    pairTr _ (ξ 0 • v.tr) + _
  rw [map_smul, spin_symm, map_smul]; rfl

lemma principal_eq (m : Mat 4 4) (a : Frm State) :
    principal m a = ∑ i : Fin 4, symbol m (Pi.single i 1) (a i) := by
  have ext : ∀ {x y : State}, projTr x = projTr y → projSpin x = projSpin y → x = y :=
    Prod.ext
  apply ext
  · change (a 0).tr = projTr _
    rw [map_sum]
    change _ = ∑ i, (Pi.single i 1 : V 4) 0 • (a i).tr
    simp [Pi.single_apply]
  · change diracL (pull₁ m⁻¹ (fun i => (a i).spin)) = projSpin _
    rw [map_sum]
    change _ = ∑ i, diracL (fun j => frame m (Pi.single i 1) j • (a i).spin)
    rw [← map_sum]
    congr 1
    funext j
    simp [Finset.sum_apply, frame_apply, pull₁, push, sum4_eq]

lemma symbol_sum (m : Mat 4 4) (ξ : V 4) :
    symbol m ξ = ∑ i, ξ i • symbol m (Pi.single i 1) := by
  simp_rw [← map_smul, ← map_sum]
  congr 1; funext j; simp [Finset.sum_apply, Pi.single_apply]

lemma principal_rank (m : Mat 4 4) (ξ : V 4) (u : State) :
    principal m (fun i => ξ i • u) = symbol m ξ u := by
  rw [principal_eq, symbol_sum m ξ, sum_apply]
  simp

lemma dot_flow (m : Mat 4 4) (ξ : V 4) (s : State) :
    ξ ⬝ᵥ flow m s = pair s (symbol m ξ s) := by
  rw [symbol_sum, sum_apply, map_sum]
  simp [dotProduct, flow]

/-! ## Mirrors -/

lemma mirrorL_apply (n : V 3) (s : Spin) : mirrorL n s = mirrorSpin n s := rfl

lemma mirror_symm (n : V 3) (u v : Spin) :
    pairSpin (mirrorL n u) v = pairSpin u (mirrorL n v) := by
  rw [pairSpin_formula, pairSpin_formula, mirrorL_apply, mirrorL_apply]
  vring_mod [n,u]

def reflec (n : V 3) (ξ : V 4) : V 4 :=
  ξ - (2 * mdot ξ (join 0 n)) • join 0 n

lemma covariance {n : V 3} (hn : dot n n = 1) (ξ : V 4) (v : Spin) :
    mirrorL n (cliff ξ v) = cliff (reflec n ξ) (mirrorL n v) := by
  rw [cliff_apply, cliff_apply, mirrorL_apply, mirrorL_apply]
  vring_mod [n,hn,ξ]

/- To compose reflections, probe the outer (Dirac) index, leaving
the inner Lorentz action separate. -/

def probe (ξ : V 4) (s : Spin) : LorAlg :=
  sum4 fun i => ξ i • s i

lemma probe_ext {s v : Spin} (h : ∀ ξ, probe ξ s = probe ξ v) : s = v := by
  funext i
  simpa [probe, sum4_eq, Pi.single_apply] using h (Pi.single i 1)

lemma probe_mirror (n : V 3) (ξ : V 4) (v : Spin) :
    probe ξ (mirrorL n v) = -mirrorLor n (probe (reflec n ξ) v) := by
  rw [mirrorL_apply]; vring_mod [n,ξ]

lemma mirror_sq {n : V 3} (hn : dot n n = 1) :
    mirrorL n * mirrorL n = 1 := by
  ext1 v
  change mirrorL n (mirrorL n v) = v
  apply probe_ext; intro ξ
  have h : reflec n (reflec n ξ) = ξ := by vring_mod [hn]
  rw [probe_mirror, probe_mirror, h]
  exact (show ∀ b, -mirrorLor n (-mirrorLor n b) = b from by intro b; vring_mod [hn]) _

lemma mirror_conj {n : V 3} (hn : dot n n = 1) (x : V 3) :
    mirrorL n * mirrorL x = mirrorL (-mirror n x) * mirrorL n := by
  ext1 v
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  apply probe_ext; intro ξ
  have h : reflec x (reflec n ξ) =
      reflec n (reflec (-mirror n x) ξ) := by vring_mod [hn,x]
  simp only [probe_mirror, ← h]
  suffices ∀ b, -mirrorLor n (-mirrorLor x b) = -mirrorLor (-mirror n x) (-mirrorLor n b)
    from this _
  intro b; vring_mod [hn,x]

lemma odd_zero {n : V 3} {u : Spin} :
    oddSpin n u = 0 ↔ mirrorL n u = u := by
  simp [oddSpin, mirrorL_apply, smul_eq_zero, sub_eq_zero, eq_comm]

lemma odd_self {n : V 3} {u : Spin} :
    oddSpin n u = u ↔ mirrorL n u = -u := by
  rw [mirrorL_apply]
  change (2:ℝ)⁻¹ • (u - mirrorSpin n u) = u ↔ _
  rw [inv_smul_eq_iff₀ (by norm_num : (2:ℝ) ≠ 0), two_smul, sub_eq_add_neg, add_right_inj,
    neg_eq_iff_eq_neg]

lemma odd_idem {n : V 3} (hn : dot n n = 1) :
    oddL n * oddL n = oddL n := by
  ext1 v
  apply odd_self.mpr
  have h : mirrorL n (mirrorL n v) = v :=
    DFunLike.congr_fun (mirror_sq hn) v
  change mirrorL n ((2:ℝ)⁻¹ • (v - mirrorL n v)) = -((2:ℝ)⁻¹ • (v - mirrorL n v))
  rw [map_smul, map_sub, h, ← smul_neg, neg_sub]

lemma dot_pos {x : V 3} (hx : x ≠ 0) : 0 < dot x x := by
  rw [dot, sum3_eq]
  exact (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

def unit (x : V 3) : V 3 := (Real.sqrt (dot x x))⁻¹ • x

lemma unit_one {x : V 3} (hx : x ≠ 0) : dot (unit x) (unit x) = 1 := by
  have h : ∀ c : ℝ, dot (c • x) (c • x) = c*c* dot x x := by intro; vring
  rw [unit, h, ← pow_two, inv_pow, Real.sq_sqrt (dot_pos hx).le, inv_mul_cancel₀ (dot_pos hx).ne']

lemma align_sq {x y : V 3} (h : x+y ≠ 0) :
    align x y * align x y = 1 := mirror_sq (unit_one h)

lemma align_symm (x y : V 3) (u v : Spin) :
    pairSpin (align x y u) v = pairSpin u (align x y v) := mirror_symm _ _ _

lemma align_mirror {x y : V 3} (hx : dot x x = 1) (hy : dot y y = 1) (h : x+y ≠ 0) :
    align x y * mirrorL x = mirrorL y * align x y := by
  have h₁ : -mirror (unit (x+y)) x = y := by
    have h₂ : ∀ c : ℝ, -mirror (c • (x+y)) x =
        dot (c • (x+y)) (c • (x+y)) • (x+y) - x := by intro c; vring_mod [hx,hy]
    calc
      _ = dot (unit (x+y)) (unit (x+y)) • (x+y) - x := h₂ _
      _ = y := by rw [unit_one h, one_smul]; abel
  have e := mirror_conj (unit_one h) x
  rw [h₁] at e
  exact e

variable {m : Mat 4 4} {ξ ν : V 4} {n : V 3}

lemma Aligned.exists (ha : Aligned m ν n) :
    ∃ c : ℝ, frame m ν = c • join 0 n := by
  rw [show join 0 n = tx 0 n by funext i; fin_cases i <;> rfl]
  exact ha.collinear

lemma mirror_spin (ha : Aligned m ν n) :
    mirrorL n * spin m ν = -(spin m ν * mirrorL n) := by
  ext1 u
  change mirrorL n (cliff (frame m ν) u) = -cliff (frame m ν) (mirrorL n u)
  have e : reflec n (frame m ν) = -frame m ν := by
    obtain ⟨c, h⟩ := ha.exists; rw [h]
    vring_mod [ha.unit]
  rw [covariance ha.unit, e, map_neg]
  rfl

lemma wall_flow (ha : Aligned m ν n) (ht : ν 0 = 0)
    {s : State} (hs : oddSpin n s.spin = 0) :
    ν ⬝ᵥ flow m s = 0 := by
  rw [dot_flow, pair_apply]
  change pairTr s.tr (ν 0 • s.tr) + pairSpin s.spin (spin m ν s.spin) = 0
  have ha' : mirrorL n (spin m ν s.spin) = -spin m ν (mirrorL n s.spin) :=
    DFunLike.congr_fun (mirror_spin ha) s.spin
  have h := mirror_symm n s.spin (spin m ν s.spin)
  rw [ha', odd_zero.mp hs, map_neg] at h
  rw [ht, zero_smul, map_zero, zero_add]
  linarith only [h]

/-! ## Return to closed forms -/

lemma wedge_pull (m : Mat 4 4) (x : V 4) (r : Two LorAlg) :
    d₂ (fun i => pull₁ m x i • pull₂ m r) = pull₃ m (d₂ (fun i => x i • r)) := by
  rw [pull₃, adj_eq]
  vring_mod [x,(fun i j => m i j)]

/-- Constraint-style consequence at the symbol level. When the auxiliary
is zero, a kernel polarization satisfies the curvature wedge equation. -/
lemma wedge (hd : m.det ≠ 0) {v : Spin} (hv : spin m ξ v = 0) (hψ : v 0 = 0) :
    d₂ (fun i => ξ i • curvature m v) = 0 := by
  have h : pull₁ m (frame m ξ) = ξ := by
    have H : ∀ x : V 4, pull₁ m x = mᵀ *ᵥ x := by
      intro x; funext i
      simp [pull₁, push, sum4_eq, Matrix.mulVec, dotProduct]
    rw [H, frame_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]
    simp
  suffices he : ∀ x : V 4, cliff x v = 0 → d₂ (fun i => x i • diagonal (tail v)) = 0 by
    unfold curvature
    rw [← h, wedge_pull, he (frame m ξ) hv]
    funext i; simp [pull₃, push, sum4_eq]
  intro x hv'
  have H : d₂ (fun i => x i • diagonal (tail v)) = flip3 (cliff x v) := by
    rw [cliff_apply]; vring_mod [hψ]
  rw [H, hv']
  exact (show flip3 0 = 0 from by vring)

/-! ## Clifford identities in coordinates -/

lemma mdot_eq (x y : V 4) : mdot x y = bil (eta 4) x y := by
  have e : ∀ v : V 4, tail v = sp v := by intro; funext i; fin_cases i <;> rfl
  rw [mdot, e, e, bil_eta, dot, sum3_eq, dotProduct]

lemma g_eq (m : Mat 4 4) (ξ ν : V 4) :
    g m ξ ν = mdot (frame m ξ) (frame m ν) := by
  rw [g, metric, inv_pull, inv_eta, mdot_eq, frame_apply, frame_apply, ← bil_pull, pull,
    Matrix.transpose_transpose]

lemma g_symm (m : Mat 4 4) (ξ ν : V 4) : g m ξ ν = g m ν ξ := by
  rw [g_eq, g_eq, mdot_eq, mdot_eq]
  exact bil_comm (isSymm_eta _) _ _

lemma spin_co (m : Mat 4 4) (ξ : V 4) :
    spin m ξ * co m ξ = g m ξ ξ • 1 := by
  ext1 u
  change cliff (frame m ξ) (coCliff (frame m ξ) u) = g m ξ ξ • u
  rw [coCliff_apply, map_sub, cliff_cliff, map_smul, g_eq]
  abel

lemma co_spin (m : Mat 4 4) (ξ : V 4) :
    co m ξ * spin m ξ = g m ξ ξ • 1 := by
  ext1 u
  change coCliff (frame m ξ) (cliff (frame m ξ) u) = g m ξ ξ • u
  rw [coCliff_apply, cliff_cliff, g_eq]; abel

lemma co_spin_add (m : Mat 4 4) (ξ ν : V 4) :
    co m ξ * spin m ν + co m ν * spin m ξ = (2 * g m ξ ν) • 1 := by
  have eq : g m (ξ+ν) (ξ+ν) = g m ξ ξ + 2 * g m ξ ν + g m ν ν := by
    have h := g_symm m ν ξ
    unfold g at *
    rw [bil_add_left, bil_add_right, bil_add_right, h, two_mul]; abel
  have h := co_spin m (ξ+ν)
  rw [map_add, map_add, add_mul, mul_add, mul_add, co_spin, co_spin,
    eq, add_smul, add_smul, ← add_assoc, add_left_inj, add_assoc] at h
  exact add_left_cancel h

lemma spin_spinInv (_hd : m.det ≠ 0) (h : g m ξ ξ ≠ 0) :
    spin m ξ * spinInv m ξ = 1 := by
  rw [spinInv, mul_smul_comm, spin_co, inv_smul_smul₀ h]

lemma spinInv_spin (_hd : m.det ≠ 0) (h : g m ξ ξ ≠ 0) :
    spinInv m ξ * spin m ξ = 1 := by
  rw [spinInv, smul_mul_assoc, co_spin, inv_smul_smul₀ h]

/- Reflection correction: acting by normal symbol on an odd boundary
datum gives an even vector. The following formula for the odd component
of co applied to it yields the lifting lemma. -/

lemma odd_co (m : Mat 4 4) (ξ : V 4) (hn : dot n n = 1) {b : Spin}
    (hb : mirrorL n b = b) :
    oddL n (co m ξ b) = mdot (frame m ξ) (join 0 n) • cliff (join 0 n) b := by
  change (2:ℝ)⁻¹ • (coCliff (frame m ξ) b - mirrorL n (coCliff (frame m ξ) b)) = _
  rw [inv_smul_eq_iff₀ (by norm_num : (2:ℝ) ≠ 0), coCliff_apply, map_sub, map_smul,
    covariance hn, hb, sub_sub_sub_cancel_right, reflec, map_sub,
    sub_apply, sub_sub_cancel, map_smul,
    smul_apply, mul_smul]

lemma lift (_hd : m.det ≠ 0) (ha : Aligned m ν n)
    (hn : g m ξ ξ = 0) (h : g m ξ ν ≠ 0)
    {b : Spin} (hb : oddSpin n b = b) :
    spin m ξ (liftSpin m ξ ν b) = 0 ∧ oddSpin n (liftSpin m ξ ν b) = b := by
  constructor
  · have : spin m ξ * liftSpin m ξ ν = 0 := by
      rw [liftSpin, mul_smul_comm, ← mul_assoc, spin_co, hn, zero_smul, zero_mul, smul_zero]
    exact DFunLike.congr_fun this b
  · have hb' : mirrorL n (spin m ν b) = spin m ν b := by
      have h : mirrorL n (spin m ν b) = -spin m ν (mirrorL n b) :=
        DFunLike.congr_fun (mirror_spin ha) b
      rw [h, odd_self.mp hb, map_neg, neg_neg]
    rw [← oddL_apply, liftSpin, smul_apply, mul_apply_eq_comp, map_smul,
      odd_co _ _ ha.unit hb', inv_smul_eq_iff₀ h]
    obtain ⟨c, hc⟩ := ha.exists
    have h₁ : mdot (join 0 n) (join 0 n) = 1 := by vring_mod [ha.unit]
    have h₂ : cliff (join 0 n) (spin m ν b) = c • b := by
      change cliff _ (cliff (frame m ν) b) = _
      rw [hc, map_smul, smul_apply, map_smul, cliff_cliff, h₁,
        show (join (0:ℝ) n) 0 = 0 from rfl, mul_zero, zero_smul, zero_add, one_smul]
    rw [h₂, g_eq, hc, mdot_eq, mdot_eq, bil_smul_right, mul_comm c, mul_smul]

/-! ## Time positivity -/

lemma dt_zero : dt 0 = 1 := Pi.single_eq_same _ _

lemma frame_dt (ht : TimeFrame m) : timelike (frame m dt) := by
  rw [frame_apply, dt, Matrix.mulVec_single_one]
  exact ht.dt

lemma g_dt (ht : TimeFrame m) : g m dt dt < 0 := by
  rw [g_eq]; exact (frame_dt ht).2

lemma lorentz (hd : m.det ≠ 0) : Lorentz (metric m) :=
  (lorentz_eta 4).pull hd

lemma sliced (ht : TimeFrame m) : Sliced (metric m) :=
  ⟨lorentz ht.det, (bil_single ..).symm.trans_lt (g_dt ht)⟩

lemma time_dt (ht : Thread m 0) : (Cone.ofSlice (metric m)).time dt := by
  refine ⟨?_, dt_zero.symm ▸ one_pos⟩
  rw [metric, bil_pull, ← mdot_eq,
    show dt = join 1 0 from by funext i; fin_cases i <;> simp [dt] <;> rfl]
  exact ht.time.2

lemma spatial_pos (ht : Thread m 0) (h0 : ξ 0 = 0) (hne : ξ ≠ 0) :
    0 < g m ξ ξ := by
  have hl := lorentz ht.det
  have hs : Sliced (metric m)⁻¹ :=
    ⟨hl.inv, by rw [hl.inv_inv, ← bil_single (metric m)]; exact (time_dt ht).1⟩
  exact (sliced_iff_pos.mp hs).2 ξ h0 hne

lemma frame_temporal (ht : TimeFrame m) (hp : (Cone.ofSlice (metric m)).temporal ξ) :
    timelike (frame m ξ) := by
  have hg := (sliced ht).good
  refine ⟨?_, by rw [← g_eq]; exact hg.temporal_bil_neg hp⟩
  have hv : (Cone.ofSlice (metric m)).time (m⁻¹ *ᵥ dt) := by
    constructor
    · rw [metric, bil_pull, mulVec_inv_mulVec₀ ht.det, dt, bil_single, eta_zero]; norm_num
    · rw [dt, Matrix.mulVec_single_one]; exact ht.dt.1
  have h := hg.temporal_dot_pos hp hv
  rw [← transpose_mulVec_dot, dt, dotProduct_single_one] at h
  exact h

lemma symbol_pos (h0 : 0 < ξ 0) (hp : timelike (frame m ξ))
    {s : State} (hs : s ≠ 0) : 0 < pair s (symbol m ξ s) := by
  change 0 < pairTr s.tr (ξ 0 • s.tr) + pairSpin s.spin (spin m ξ s.spin)
  rw [map_smul, smul_eq_mul]
  by_cases h : s.spin = 0
  · have h' : s.tr ≠ 0 := fun hn => hs (Prod.ext hn h)
    rw [h, map_zero, zero_apply, add_zero]
    exact mul_pos h0 (pdTr.pos h')
  exact add_pos_of_nonneg_of_pos (mul_nonneg h0.le (pdTr.nonneg _)) (cliff_time _ hp h)

lemma spin_dt_pos (ht : TimeFrame m) {u : Spin} (hu : u ≠ 0) :
    0 < pairSpin u (spin m dt u) := cliff_time _ (frame_dt ht) hu

lemma symbol_dt_pos (ht : TimeFrame m) {s : State} (hs : s ≠ 0) :
    0 < pair s (symbol m dt s) := symbol_pos (by rw [dt_zero]; exact one_pos) (frame_dt ht) hs

lemma flow_pos (ht : TimeFrame m) {s : State} (hs : s ≠ 0) :
    0 < flow m s 0 := symbol_dt_pos ht hs

lemma flow_causal (ht : Thread m 0) (s : State) :
    (Cone.ofSlice (metric m)).causal (flow m s) := by
  have hg := (sliced ht.toTimeFrame).good
  rw [hg.causal_iff_forall_temporal]
  intro p hp
  rw [dot_flow]
  by_cases hs : s = 0
  · simp [hs]
  have h := hg.temporal_dot_pos hp (time_dt ht)
  rw [dt, dotProduct_single_one] at h
  exact (symbol_pos h (frame_temporal ht.toTimeFrame hp) hs).le

/-! ## Normalized symbol -/

lemma blocks_one : blocks (1, 1) = 1 := by
  ext1 s
  exact Prod.ext (one_smul ℝ s.tr) rfl

lemma blocks_zero : blocks (0, 0) = 0 := blocks.map_zero

lemma blocks_mul (a b : ℝ) (x y : Spin →L[ℝ] Spin) :
    blocks (a, x) * blocks (b, y) = blocks (a*b, x*y) := by
  ext1 s
  exact Prod.ext (mul_smul a b s.tr).symm rfl

lemma blocks_add (a b : ℝ) (x y : Spin →L[ℝ] Spin) :
    blocks (a, x) + blocks (b, y) = blocks (a+b, x+y) := (blocks.map_add _ _).symm

lemma one_sub_blocks (a : ℝ) (x : Spin →L[ℝ] Spin) :
    1 - blocks (a, x) = blocks (1-a, 1-x) := by
  rw [← blocks_one, ← map_sub]; rfl

lemma smul_blocks (a b : ℝ) (x : Spin →L[ℝ] Spin) :
    a • blocks (b, x) = blocks (a*b, a • x) := (blocks.map_smul a (b,x)).symm

lemma symbol_eq (m : Mat 4 4) (ξ : V 4) :
    symbol m ξ = blocks (ξ 0, spin m ξ) := rfl

lemma N_eq (m : Mat 4 4) (ξ : V 4) :
    N m ξ = blocks (ξ 0, spinN m ξ) := by
  rw [N_apply, symbol_eq, normalize, blocks_mul, one_mul]; rfl

lemma normalize_dt (ht : TimeFrame m) :
    normalize m * symbol m dt = 1 := by
  rw [normalize, symbol_eq, blocks_mul, dt_zero, mul_one, spinInv_spin ht.det (g_dt ht).ne,
    blocks_one]

lemma dt_normalize (ht : TimeFrame m) :
    symbol m dt * normalize m = 1 := by
  rw [normalize, symbol_eq, blocks_mul, dt_zero, mul_one, spin_spinInv ht.det (g_dt ht).ne,
    blocks_one]

lemma N_dt (ht : TimeFrame m) : N m dt = 1 := normalize_dt ht

lemma still (ht : Thread m 0) (h0 : ξ 0 = 0) (hne : ξ ≠ 0) :
    Mode m ξ stillP (stillR m ξ) dt := by
  have hg := (spatial_pos ht h0 hne).ne'
  have ht' := (g_dt ht.toTimeFrame).ne
  unfold stillP stillR
  constructor
  · rw [blocks_mul, mul_one, mul_zero]
  · rw [N_eq, blocks_mul, mul_one, mul_zero, h0, blocks_zero]
  · rw [N_eq, blocks_mul, one_mul, zero_mul, h0, blocks_zero]
  · intro q
    rw [N_eq, blocks_mul, blocks_mul, mul_one, mul_zero, one_mul,
      dt, dotProduct_single_one, smul_blocks, mul_one, smul_zero]
  · exact dt_zero
  · rw [N_eq, blocks_mul, spinN, mul_assoc, ← mul_assoc (spin m ξ),
      spin_spinInv ht.det hg, one_mul, spinInv_spin ht.det ht',
      one_sub_blocks, sub_self, sub_zero, mul_zero]
  · rw [N_eq, blocks_mul, spinN, mul_assoc, ← mul_assoc (spin m dt),
      spin_spinInv ht.det ht', one_mul, spinInv_spin ht.det hg,
      one_sub_blocks, sub_self, sub_zero, zero_mul]

/-! ## Null modes

Write C(q) for `co`, S(q) for `spin`. The kernel of S(ξ) is exactly the
image of C(ξ), with projector P ∝ C(ξ) S(dt). The complementary projector
is proportional to C(dt) S(ξ) (hence to the normalized symbol).
-/

lemma null_time (ht : Thread m 0) (hn : g m ξ ξ = 0) (hne : ξ ≠ 0) : ξ 0 ≠ 0 :=
  fun h => (spatial_pos ht h hne).ne' hn

lemma null_dt (ht : TimeFrame m) (hn : g m ξ ξ = 0) (hne : ξ ≠ 0) : g m ξ dt ≠ 0 := by
  rw [g_symm]
  exact fun h => ((lorentz ht.det).inv.perp_pos (g_dt ht) h hne).ne' hn

lemma spin_nullSpin (hn : g m ξ ξ = 0) : spin m ξ * nullSpin m ξ = 0 := by
  rw [nullSpin, mul_smul_comm, ← mul_assoc, spin_co, hn, zero_smul, zero_mul, smul_zero]

lemma nullSpin_spinN (ht : TimeFrame m) (ξ q : V 4) :
    nullSpin m ξ * spinN m q = (2 * g m ξ dt)⁻¹ • (co m ξ * spin m q) := by
  rw [nullSpin, spinN, smul_mul_assoc, mul_assoc, ← mul_assoc (spin m dt),
    spin_spinInv ht.det (g_dt ht).ne, one_mul]

lemma one_sub_null (ht : TimeFrame m) (h : g m ξ dt ≠ 0) :
    1 - nullSpin m ξ = (g m dt dt / (2 * g m ξ dt)) • spinN m ξ := by
  rw [spinN, spinInv, smul_mul_assoc, div_eq_inv_mul, mul_smul, smul_inv_smul₀ (g_dt ht).ne,
    sub_eq_iff_eq_add', nullSpin, ← smul_add, co_spin_add,
    inv_smul_smul₀ (mul_ne_zero (by norm_num) h)]

lemma null_group (ht : TimeFrame m) (hn : g m ξ ξ = 0) (q : V 4) :
    nullSpin m ξ * spinN m q * nullSpin m ξ = (q ⬝ᵥ nullV m ξ) • nullSpin m ξ := by
  have dot : q ⬝ᵥ nullV m ξ = (g m ξ dt)⁻¹ * g m ξ q := by
    rw [nullV, dotProduct_smul, g_symm m ξ q]; rfl
  have eq := (eq_sub_of_add_eq (co_spin_add m ξ q))
  rw [dot, nullSpin_spinN ht, smul_mul_assoc, eq, sub_mul,
    mul_assoc, spin_nullSpin hn, mul_zero, sub_zero, smul_mul_assoc, one_mul, smul_smul]
  rw [mul_inv_rev, mul_assoc, ← mul_assoc (2:ℝ)⁻¹, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    one_mul]

lemma traveling (ht : Thread m 0) (hn : g m ξ ξ = 0) (hne : ξ ≠ 0) :
    Mode m ξ (nullP m ξ) (nullR m ξ) (nullV m ξ) := by
  have ht' := ht.toTimeFrame
  have h := null_dt ht' hn hne
  have h0 := null_time ht hn hne
  have kr : spinN m ξ * nullSpin m ξ = 0 := by
    rw [spinN, mul_assoc, spin_nullSpin hn, mul_zero]
  have kl : nullSpin m ξ * spinN m ξ = 0 := by
    rw [nullSpin_spinN ht', co_spin, hn, zero_smul, smul_zero]
  have he : nullSpin m ξ * nullSpin m ξ = nullSpin m ξ := by
    rw [eq_comm, ← sub_eq_zero, ← one_sub_mul, one_sub_null ht' h,
      smul_mul_assoc, kr, smul_zero]
  unfold nullP nullR
  constructor
  · rw [blocks_mul, mul_zero, he]
  · rw [N_eq, blocks_mul, mul_zero, kr, blocks_zero]
  · rw [N_eq, blocks_mul, zero_mul, kl, blocks_zero]
  · intro q
    rw [N_eq, blocks_mul, blocks_mul, smul_blocks, mul_zero, mul_zero, null_group ht' hn]
  · have h' : ((metric m)⁻¹ *ᵥ ξ) 0 = g m ξ dt := by
      rw [g_symm, g, bil, dt, single_one_dotProduct]
    rw [nullV, Pi.smul_apply, h', smul_eq_mul, inv_mul_cancel₀ h]
  · rw [N_eq, blocks_mul, one_sub_blocks, sub_zero, mul_inv_cancel₀ h0, mul_smul_comm,
      mul_sub, mul_one, kr, sub_zero, one_sub_null ht' h]
  · rw [N_eq, blocks_mul, one_sub_blocks, sub_zero, inv_mul_cancel₀ h0, smul_mul_assoc,
      sub_mul, one_mul, kl, sub_zero, one_sub_null ht' h]

lemma split (ht : TimeFrame m) (hn : g m ξ ξ = 0)
    {q : V 4} (hq : g m q q = 0) (h : sp ξ = sp q) (hne : ξ ≠ q) :
    nullP m ξ + nullP m q + stillP = 1 := by
  let c := ξ 0 - q 0
  have e : ξ - q = c • dt := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp [dt, c]
    · have hj : ξ j.succ = q j.succ := congrFun h j
      simp [dt, hj]
  have hc : c ≠ 0 := by
    intro hh; rw [hh, zero_smul] at e; exact hne (sub_eq_zero.mp e)
  have h₁ : g m q dt = -g m ξ dt := by
    rw [eq_neg_iff_add_eq_zero]
    have hg := g_symm m ξ q
    unfold g at *
    apply (mul_eq_zero.mp (show c * _ = 0 from ?_)).resolve_left hc
    rw [mul_add, ← bil_smul_right, ← bil_smul_right, ← e, bil_sub_right, bil_sub_right,
      hn, hq, hg]
    abel
  have h₂ : 2 * g m ξ dt = c * g m dt dt := by
    rw [two_mul, ← sub_neg_eq_add, ← h₁]
    rw [g, ← bil_sub_left, e, bil_smul_left]
  have eq : nullSpin m ξ + nullSpin m q = 1 := by
    rw [nullSpin, nullSpin, h₁, mul_neg, inv_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      ← sub_mul, ← map_sub, e, map_smul, smul_mul_assoc, co_spin, smul_smul c, h₂,
      inv_smul_smul₀ (mul_ne_zero hc (g_dt ht).ne)]
  rw [nullP, nullP, stillP, blocks_add, eq, blocks_add, zero_add, zero_add, add_zero,
    blocks_one]

/-- Skew symmetry of the spin lower terms on a round cylinder background:
assume a metric representative in static left-invariant spatial frame,
so the connection 1-form in frame components has only spatial rotations,
with constant totally antisymmetric coefficients. -/
lemma round_zero (B : Frm TAlg) (c : ℝ)
    (he : ∀ i, (B i).e = Pi.single i 1) (hl : ∀ i, (B i).lam = 0)
    (hg : ∀ i, (B i).γ = (0, c • tail (Pi.single i (1:ℝ))))
    (u : Spin) : pairSpin u (lowerSpin B u) = 0 := by
  let L : Frm TAlg := fun i =>
    (0, Pi.single i 1, (B i).p, (0, c • tail (Pi.single i (1:ℝ))))
  have h : B = L := by
    funext i
    exact Prod.ext (hl i) (Prod.ext (he i) (Prod.ext rfl (hg i)))
  rw [h, pairSpin_formula]
  show _ = _
  vring_mod [c]

/-! ## Smoothness -/

lemma cd_frame (hd : m.det ≠ 0) : ContDiffAt ℝ ∞ frame m := by
  let L : Mat 4 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  exact contDiffAt_const (c := L) |>.clm_apply (contDiffAt_id.matrix_inv hd).matrix_transpose

lemma cd_spin (hd : m.det ≠ 0) : ContDiffAt ℝ ∞ spin m :=
  contDiffAt_const (c := cliff) |>.clm_comp (cd_frame hd)

lemma cd_co (hd : m.det ≠ 0) : ContDiffAt ℝ ∞ co m :=
  contDiffAt_const (c := coCliff) |>.clm_comp (cd_frame hd)

private lemma cdProd {E F G X : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {a : X → E →L[ℝ] F} {b : X → E →L[ℝ] G}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => (a y).prod (b y)) x :=
  (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := E) (F := F) (G := G) ℝ).contDiff.contDiffAt.comp x
    (ha.prodMk hb)

lemma cd_symbol (hd : m.det ≠ 0) : ContDiffAt ℝ ∞ symbol m :=
  contDiffAt_const (c := blocks) |>.clm_comp (cdProd contDiffAt_const (cd_spin hd))

lemma cd_flow (hd : m.det ≠ 0) (s : State) :
    ContDiffAt ℝ ∞ (Function.uncurry flow) (m,s) := by
  rw [contDiffAt_pi]; intro i
  have hK := (cd_symbol hd).comp (m,s) contDiffAt_fst
  have hx : ContDiffAt ℝ ∞ Prod.snd (m,s) := contDiffAt_snd
  have hV := (hK.clm_apply (contDiffAt_const (c := Pi.single i 1))).clm_apply hx
  have hL := pair.contDiff.contDiffAt.comp (m,s) hx
  have h := hL.clm_apply hV
  exact h

lemma cd_inverseMetric (hd : m.det ≠ 0) : ContDiffAt ℝ ∞ (fun n => (metric n)⁻¹) m :=
  ((contDiffAt_const (c := eta 4)).pull contDiffAt_id).matrix_inv (lorentz hd).det_ne

lemma cd_spinInv (hd : m.det ≠ 0) (h : g m ξ ξ ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry spinInv) (m,ξ) := by
  have hg := ((cd_inverseMetric hd).comp (m,ξ) contDiffAt_fst).bil contDiffAt_snd contDiffAt_snd
  have hc := ((cd_co hd).comp (m,ξ) contDiffAt_fst).clm_apply contDiffAt_snd
  exact (hg.inv h).smul hc

lemma cd_normalize (ht : TimeFrame m) : ContDiffAt ℝ ∞ normalize m := by
  have h := (cd_spinInv ht.det (g_dt ht).ne).comp m
    (contDiffAt_id.prodMk (contDiffAt_const (c := dt)))
  exact blocks.contDiff.contDiffAt.comp m ((contDiffAt_const (c := 1)).prodMk h)

lemma cd_N (ht : TimeFrame m) : ContDiffAt ℝ ∞ N m := by
  have h := (ContinuousLinearMap.compL ℝ State State State).contDiff.contDiffAt.comp m
    (cd_normalize ht)
  exact h.clm_comp (cd_symbol ht.det)

lemma cd_lift (hd : m.det ≠ 0) (h : g m ξ ν ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : Mat 4 4 × V 4 × V 4 => liftSpin p.1 p.2.1 p.2.2) (m,ξ,ν) := by
  have hg := ((cd_inverseMetric hd).comp (m,ξ,ν) contDiffAt_fst).bil contDiffAt_snd.fst
    contDiffAt_snd.snd
  have hc := ((cd_co hd).comp (m,ξ,ν) contDiffAt_fst).clm_apply contDiffAt_snd.fst
  have hs := ((cd_spin hd).comp (m,ξ,ν) contDiffAt_fst).clm_apply contDiffAt_snd.snd
  exact (hg.inv h).smul (hc.clm_comp hs)

lemma cd_still (ht : Thread m 0) (h0 : ξ 0 = 0) (hne : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry stillR) (m,ξ) := by
  have hi := cd_spinInv ht.det (spatial_pos ht h0 hne).ne'
  have hs := ((cd_spin ht.det).comp (m,ξ) contDiffAt_fst).clm_apply (contDiffAt_const (c := dt))
  exact blocks.contDiff.contDiffAt.comp (m,ξ)
    ((contDiffAt_const (c := 0)).prodMk (hi.clm_comp hs))

lemma cd_traveling (ht : Thread m 0) (hn : g m ξ ξ = 0) (hne : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry nullP) (m,ξ) ∧
    ContDiffAt ℝ ∞ (Function.uncurry nullR) (m,ξ) ∧
    ContDiffAt ℝ ∞ (Function.uncurry nullV) (m,ξ) := by
  have h := null_dt ht.toTimeFrame hn hne
  have h2 := mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) h
  have ht' : ContDiffAt ℝ ∞ (fun _ => dt) (m,ξ) := contDiffAt_const
  have hi := (cd_inverseMetric ht.det).comp (m,ξ) contDiffAt_fst
  have hg := hi.bil contDiffAt_snd ht'
  have hg2 := (contDiffAt_const (c := (2:ℝ))).mul hg
  have hc := ((cd_co ht.det).comp (m,ξ) contDiffAt_fst).clm_apply contDiffAt_snd
  have hs := ((cd_spin ht.det).comp (m,ξ) contDiffAt_fst).clm_apply ht'
  have hp : ContDiffAt ℝ ∞ (Function.uncurry nullSpin) (m,ξ) :=
    (hg2.inv h2).smul (hc.clm_comp hs)
  refine ⟨?_, ?_, (hg.inv h).smul (hi.matrix_mulVec contDiffAt_snd)⟩
  · exact blocks.contDiff.contDiffAt.comp (m,ξ) ((contDiffAt_const (c := 0)).prodMk hp)
  · have hx : ContDiffAt ℝ ∞ (fun p : Mat 4 4 × V 4 => p.2 0) (m,ξ) :=
      contDiffAt_pi.mp contDiffAt_snd 0
    exact blocks.contDiff.contDiffAt.comp (m,ξ) ((hx.inv (null_time ht hn hne)).prodMk
      (((hi.bil ht' ht').div hg2 h2).smul ((contDiffAt_const (c := 1)).sub hp)))

lemma cd_dot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → V 3} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => dot (f x) (g x)) := by
  simp_rw [dot, sum3_eq]; exact hf.dotProduct hg

lemma cd_mirror : ContDiff ℝ ∞ mirrorL := by
  rw [contDiff_clm_apply_iff]; intro u
  have ha {f : V 3 → V 3} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun n => mirror n (f n)) :=
    hf.sub ((contDiff_const.mul (cd_dot contDiff_id hf)).smul contDiff_id)
  have hb {f : V 3 → LorAlg} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun n => -mirrorLor n (f n)) :=
    ((ha hf.fst).prodMk (ha hf.snd).neg).neg
  have hi (i) : ContDiff ℝ ∞ (fun n : V 3 => n i) := contDiff_pi.mp contDiff_id i
  have hv (i) : ContDiff ℝ ∞ (fun n : V 3 => n i • tail u i) :=
    (hi i).smul contDiff_const
  have hw : ContDiff ℝ ∞ (fun n : V 3 => sum3 fun i => n i • tail u i) :=
    ((hv 0).add (hv 1)).add (hv 2)
  have hy (i) := hb ((contDiff_const (c := tail u i)).sub
    (((contDiff_const (c := (2:ℝ))).mul (hi i)).smul hw))
  rw [contDiff_pi]; intro i; fin_cases i
  · exact hb (contDiff_const (c := u 0))
  · exact hy 0
  · exact hy 1
  · exact hy 2

lemma cd_odd : ContDiff ℝ ∞ oddL :=
  (contDiff_const (c := (2:ℝ)⁻¹)).smul ((contDiff_const (c := 1)).sub cd_mirror)

lemma cd_align {x y : V 3} (h : x+y ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : V 3 × V 3 => align p.1 p.2) (x,y) := by
  have ha : ContDiff ℝ ∞ (fun p : V 3 × V 3 => p.1 + p.2) := contDiff_fst.add contDiff_snd
  have hd := (cd_dot ha ha).contDiffAt (x := (x,y))
  have hi := (hd.sqrt (dot_pos h).ne').inv (Real.sqrt_pos_of_pos (dot_pos h)).ne'
  exact cd_mirror.contDiffAt.comp (x,y) (hi.smul ha.contDiffAt)

/-! ## Energy identity -/

lemma pd_flow {m : V 4 → Mat 4 4} {s : V 4 → State} {x : V 4}
    (hd : (m x).det ≠ 0) (hm : DifferentiableAt ℝ m x) (hs : DifferentiableAt ℝ s x)
    (i j : Fin 4) :
    SmoothBranching.pd i (fun y => flow (m y) (s y) j) x =
    2 * pair (s x) (symbol (m x) (Pi.single j 1) (SmoothBranching.pd i s x)) +
      pair (s x) (SmoothBranching.pd i (fun y => symbol (m y) (Pi.single j 1)) x (s x)) := by
  have hj : DifferentiableAt ℝ (fun y => symbol (m y) (Pi.single j 1)) x :=
    (((cd_symbol hd).differentiableAt (by simp)).comp x hm).clm_apply (differentiableAt_const _)
  unfold flow
  rw [pd_bilinear _ hs (hj.clm_apply hs), pd_clm_apply hj hs, Symbol.pd.symm, symbol_symm,
    map_add, two_mul]
  abel

lemma div_flow {m : V 4 → Mat 4 4} {s : V 4 → State} {x : V 4}
    (hd : (m x).det ≠ 0) (hm : DifferentiableAt ℝ m x) (hs : DifferentiableAt ℝ s x) :
    (∑ i : Fin 4, SmoothBranching.pd i (fun y => flow (m y) (s y) i) x) =
    2 * pair (s x) (principal (m x) (parts s x)) +
      pair (s x) ((∑ i : Fin 4, SmoothBranching.pd i (fun y => symbol (m y) (Pi.single i 1)) x) (s x)) := by
  simp_rw [pd_flow hd hm hs]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, principal_eq, map_sum,
    sum_apply, map_sum]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Symbol
