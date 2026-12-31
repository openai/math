module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API

/-!
# Conformal changes of coordinates

Between two metrics with spacelike slices.

The contract `ChangeAPI` includes naturality of rays and transfer
of weak comparison. In particular one can use this between
Cartesian and chamber coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

open Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

structure Change where
  f : V 4 → V 4
  /-- Conformal weight. Source metric = w² × pulled target metric. -/
  w : V 4 → ℝ
  /-- Time orientation, ±1. -/
  σ : ℝ

namespace Change
open Extensions

variable (C : Change)

def jac (z : V 4) : Mat 4 4 := jacmat C.f z

def frame (z : V 4) : Mat 4 4 := C.w z • C.jac z

def metric (h : Met) (z : V 4) : Mat 4 4 := pull (h (C.f z)) (C.frame z)

def inverse (φ : V 4 → V 4) : Change :=
  ⟨φ, fun y => (C.w (φ y))⁻¹, C.σ⟩

def Positive (g : Met) (z : V 4) : Prop :=
  ∃ v : V 4, (Cone.ofSlice (g z)).time v ∧ 0 < C.σ * (C.jac z *ᵥ v) 0

/-- Germ of conformal map. -/
structure At (g h : Met) (z : V 4) : Prop where
  source : Regular g z
  target : Regular h (C.f z)
  cd : ContDiffAt ℝ 2 C.f z
  cd_w : ContDiffAt ℝ 1 C.w z
  pos : 0 < C.w z
  sign : C.σ ^ 2 = 1
  eqn : g =ᶠ[𝓝 z] C.metric h
  positive : C.Positive g z

/-- Conditions for a pullback. Open/stable under metric convergence. -/
structure Ready (h : Met) (z : V 4) : Prop where
  target : Regular h (C.f z)
  cd : ContDiffAt ℝ 3 C.f z
  cd_w : ContDiffAt ℝ 2 C.w z
  pos : 0 < C.w z
  sign : C.σ ^ 2 = 1
  sliced : Sliced (C.metric h z)
  positive : C.Positive (C.metric h) z

def time (z : V 4) : ℝ := C.f z 0

def push (g : Met) (z : V 4) (p : V 3) : V 3 :=
  sp (C.σ • ((C.jac z)⁻¹ᵀ *ᵥ wav (g z) p))

def back (h : Met) (z : V 4) (q : V 3) : V 3 :=
  sp (C.σ • ((C.jac z)ᵀ *ᵥ wav (h (C.f z)) q))

def phase (g : Met) (s : ℝ) (e : Phase) : Phase :=
  (sp (C.f (tx s e.1)), C.push g (tx s e.1) e.2)

def toFrame (h : Met) (z : V 4) (p : V 3) : V 3 :=
  sp (C.σ • ((C.frame z)⁻¹ᵀ *ᵥ wav (C.metric h z) p))

def ofFrame (h : Met) (z : V 4) (q : V 3) : V 3 :=
  sp (C.σ • ((C.frame z)ᵀ *ᵥ wav (h (C.f z)) q))

/-- Pull a correction with macro metric `b`.
The use of the frame ensures manifest periodicity under echo covariance;
see `backCorr_eq` for the formula via actual momentum push. -/
def backCorr (b h : Met) (c : Corr) : Corr where
  fwd z p := C.ofFrame b z (c.fwd (C.f z) (C.toFrame h z p))
  bwd z p := C.ofFrame h z (c.bwd (C.f z) (C.toFrame b z p))

/-- A special case where momentum transformation is just a rescaling. -/
structure Dilation (z : V 4) (r : ℝ) : Prop where
  pos : 0 < r
  sign : C.σ = 1
  jac : ∀ v, C.jac z *ᵥ tx 0 v = tx 0 (r • v)

structure TendsAt (k : ℕ∞ω) {ι : Type*} (l : Filter ι) (Ci : ι → Change)
    (C : Change) (z : V 4) : Prop where
  map : TendsCAt (k + 1) l (fun i => (Ci i).f) C.f z
  weight : TendsCAt k l (fun i => (Ci i).w) C.w z
  sign : ∀ᶠ i in l, (Ci i).σ = C.σ

lemma Ready.fixed {C : Change} {h : Met} {z : V 4} (hr : C.Ready h z)
    {ι : Type*} {l : Filter ι} :
    TendsAt 2 l (fun _ => C) C z :=
  ⟨hr.cd.tendsCAt, hr.cd_w.tendsCAt, Eventually.of_forall fun _ => rfl⟩

end Change

class ChangeAPI : Prop where
  eventually {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z) :
      ∀ᶠ x in 𝓝 z, C.At g h x

  inverse {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z)
      {φ : V 4 → V 4} (hφ : ContDiffAt ℝ 2 φ (C.f z))
      (hl : ∀ᶠ x in 𝓝 z, φ (C.f x) = x) :
      (C.inverse φ).At h g (C.f z)

  jac_unit {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z) :
      IsUnit (C.jac z).det

  pull_jac {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z) :
      g z = C.w z ^ 2 • pull (h (C.f z)) (C.jac z)

  oriented {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z)
      {v : V 4} (hv : bil (g z) v v ≤ 0) (ht : 0 < v 0) :
      0 < C.σ * (C.jac z *ᵥ v) 0

  wav_push {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z) (p : V 3) :
      wav (h (C.f z)) (C.push g z p) = C.σ • ((C.jac z)⁻¹ᵀ *ᵥ wav (g z) p)

  wav_back {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z) (q : V 3) :
      wav (g z) (C.back h z q) = C.σ • ((C.jac z)ᵀ *ᵥ wav (h (C.f z)) q)

  back_push {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z) (p : V 3) :
      C.back h z (C.push g z p) = p

  push_back {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z) (q : V 3) :
      C.push g z (C.back h z q) = q

  push_smul {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z)
      {r : ℝ} (hr : 0 ≤ r) (p : V 3) :
      C.push g z (r • p) = r • C.push g z p

  back_smul {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z)
      {r : ℝ} (hr : 0 ≤ r) (q : V 3) :
      C.back h z (r • q) = r • C.back h z q

  push_ne {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z)
      {p : V 3} (hp : p ≠ 0) :
      C.push g z p ≠ 0

  back_ne {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z)
      {q : V 3} (hq : q ≠ 0) :
      C.back h z q ≠ 0

  tang_push {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z)
      {p : V 3} (hp : p ≠ 0) :
      C.jac z *ᵥ tang (g z) p =
        (C.jac z *ᵥ tang (g z) p) 0 • tang (h (C.f z)) (C.push g z p)

  push_inverse {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z)
      {φ : V 4 → V 4} (hφ : ContDiffAt ℝ 2 φ (C.f z))
      (hl : ∀ᶠ x in 𝓝 z, φ (C.f x) = x) :
      (C.inverse φ).push h (C.f z) = C.back h z

  cd_push {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z)
      {k : ℕ∞ω} (hf : ContDiffAt ℝ (k + 1) C.f z) (hg : ContDiffAt ℝ k g z)
      {p : V 3} (hp : p ≠ 0) :
      ContDiffAt ℝ k (fun y => C.push g y.1 y.2) (z, p)

  cd_back {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z)
      {k : ℕ∞ω} (hf : ContDiffAt ℝ (k + 1) C.f z)
      (hh : ContDiffAt ℝ k h (C.f z)) {q : V 3} (hq : q ≠ 0) :
      ContDiffAt ℝ k (fun y => C.back h y.1 y.2) (z, q)

  push_dilation {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z)
      {r : ℝ} (hd : C.Dilation z r) (p : V 3) :
      C.push g z p = r⁻¹ • p

  back_dilation {C : Change} {g h : Met} {z : V 4} (ha : C.At g h z)
      {r : ℝ} (hd : C.Dilation z r) (q : V 3) :
      C.back h z q = r • q

  map {C : Change} {g h : Met} {U : Set (V 4)} {s t : ℝ} {e : Phase}
      (ht : Through g U s e t) (ha : ∀ z ∈ U, C.At g h z) :
      Through h (C.f '' U) (C.time (tx s e.1)) (C.phase g s e)
        (C.time (tx t (ray g s e t).1))

  ray_map {C : Change} {g h : Met} {U : Set (V 4)} {s t : ℝ} {e : Phase}
      (ht : Through g U s e t) (ha : ∀ z ∈ U, C.At g h z) :
      ray h (C.time (tx s e.1)) (C.phase g s e) (C.time (tx t (ray g s e t).1)) =
        C.phase g t (ray g s e t)

  strictMono_time {C : Change} {g h : Met} {U : Set (V 4)} {s t : ℝ} {e : Phase}
      (ht : Through g U s e t) (ha : ∀ z ∈ U, C.At g h z) :
      StrictMonoOn (fun u => C.σ * C.time (tx u (ray g s e u).1)) (uIcc s t)

  toAt {C : Change} {h : Met} {z : V 4} (ha : C.Ready h z) :
      C.At (C.metric h) h z

  eventually_ready {C : Change} {h : Met} {z : V 4} (ha : C.Ready h z) :
      ∀ᶠ x in 𝓝 z, C.Ready h x

  backCorr_eq {C : Change} {h : Met} {z : V 4} (ha : C.Ready h z)
      {b : Met} (hb : C.Ready b z) {c : Corr} (hc : c.Fiber (C.f z)) :
      (C.backCorr b h c).fwd z =
        C.back b z ∘ c.fwd (C.f z) ∘ C.push (C.metric h) z ∧
      (C.backCorr b h c).bwd z =
        C.back h z ∘ c.bwd (C.f z) ∘ C.push (C.metric b) z

  backCorr_dilation {C : Change} {h : Met} {z : V 4} (ha : C.Ready h z)
      {b : Met} (hb : C.Ready b z) {c : Corr} (hc : c.Fiber (C.f z))
      {r : ℝ} (hd : C.Dilation z r) :
      (C.backCorr b h c).fwd z = c.fwd (C.f z) ∧
      (C.backCorr b h c).bwd z = c.bwd (C.f z)

  backCorr_regular {C : Change} {h : Met} {z : V 4} (ha : C.Ready h z)
      {b : Met} (hb : C.Ready b z) {k : ℕ∞ω}
      (hcd : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ (k + 1) C.f x ∧ ContDiffAt ℝ k C.w x ∧
        ContDiffAt ℝ k h (C.f x) ∧ ContDiffAt ℝ k b (C.f x))
      {c : Corr} (hc : c.Regular k (C.f z)) :
      (C.backCorr b h c).Regular k z

  cd_metric (C : Change) {h : Met} {z : V 4} {k : ℕ∞ω}
      (hf : ContDiffAt ℝ (k + 1) C.f z) (hw : ContDiffAt ℝ k C.w z)
      (hh : ContDiffAt ℝ k h (C.f z)) :
      ContDiffAt ℝ k (C.metric h) z

  tends_metric (C : Change) {h : Met} {z : V 4} {k : ℕ∞ω}
      {ι : Type} {l : Filter ι} {Ci : ι → Change} {hi : ι → Met}
      (hc : Change.TendsAt k l Ci C z) (ht : TendsCAt k l hi h (C.f z)) :
      TendsCAt k l (fun i => (Ci i).metric (hi i)) (C.metric h) z

  stable {C : Change} {h : Met} {z : V 4} (ha : C.Ready h z)
      {ι : Type} {l : Filter ι} {hi : ι → Met} {W : Set (V 4)}
      {Ci : ι → Change} (hc : Change.TendsAt 2 l Ci C z)
      (ht : BaseLimit l hi h W) (hm : C.f z ∈ W) :
      ∀ᶠ y in l ×ˢ 𝓝 z, (Ci y.1).Ready (hi y.1) y.2

  changeLite {ι : Type} {l : Filter ι} {h : Met} {hi : ι → Met}
      {W : Set (V 4)} (ht : Lite l hi h W)
      {C : Change} {U : Set (V 4)} (ho : IsOpen U) (hm : MapsTo C.f U W)
      (hr : ∀ z ∈ U, C.Ready h z)
      {Ci : ι → Change} (hc : ∀ z ∈ U, Change.TendsAt 2 l Ci C z) :
      Lite l (fun i => (Ci i).metric (hi i)) (C.metric h) U

  changeWeak {ι : Type} {l : Filter ι} {h : Met} {hi : ι → Met}
      {ci : ι → Corr} {W : Set (V 4)} (ht : Weak l hi ci h W)
      {C : Change} {U : Set (V 4)} (ho : IsOpen U) (hm : MapsTo C.f U W)
      (hr : ∀ z ∈ U, C.Ready h z)
      {Ci : ι → Change} (hc : ∀ z ∈ U, Change.TendsAt 2 l Ci C z)
      {bi : ι → Met} (hb : BaseLimit l bi h W) (hb' : TendsCOn 1 l bi h W) :
      Weak l (fun i => (Ci i).metric (hi i))
        (fun i => (Ci i).backCorr (bi i) (hi i) (ci i)) (C.metric h) U

  changePlus {ι : Type} {l : Filter ι} {h : Met} {hi : ι → Met}
      {ci : ι → Corr} {W : Set (V 4)} (ht : Plus l hi ci h W)
      {C : Change} {U : Set (V 4)} (ho : IsOpen U) (hm : MapsTo C.f U W)
      (hr : ∀ z ∈ U, C.Ready h z)
      {Ci : ι → Change} (hc : ∀ z ∈ U, Change.TendsAt 2 l Ci C z)
      {bi : ι → Met} (hb : BaseLimit l bi h W) (hb' : TendsCOn 1 l bi h W) :
      Plus l (fun i => (Ci i).metric (hi i))
        (fun i => (Ci i).backCorr (bi i) (hi i) (ci i)) (C.metric h) U

namespace Change.At
export ChangeAPI (eventually inverse jac_unit pull_jac oriented wav_push wav_back back_push
  push_back push_smul back_smul push_ne back_ne tang_push push_inverse cd_push cd_back
  push_dilation back_dilation)
end Change.At

namespace Through
export ChangeAPI (map ray_map strictMono_time)
end Through

namespace Change.Ready
export ChangeAPI (toAt eventually_ready backCorr_eq backCorr_dilation backCorr_regular stable)
end Change.Ready

namespace Change
export ChangeAPI (cd_metric tends_metric)
end Change

namespace Lite
export ChangeAPI (changeLite)
end Lite

namespace Weak
export ChangeAPI (changeWeak)
end Weak

namespace Plus
export ChangeAPI (changePlus)
end Plus

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
