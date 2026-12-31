module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.MaxwellAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# CEFE manufacturing, recovery and covariance

* `make c m s` : canonical lift of a cap with coframe m and matter stress s.
  `makeVac` uses the slice coframe and zero stress.
* `peel` : recover divided field from lower slots when the normal is non-null;
  see also Maxwell extraction.
* `BridgeAPI` : geometry bridge, conservation identity.
* `gaugeRaw`, `pullRaw` : gauge and coordinate transformations. May be combined.
  Work also without coframe invertibility assumptions. `transform` is the
  corresponding operation for the invertible case via `pack`.
* `TransformAPI` : residual and geometric covariance.

Signature `-+++`, cosmological constant `-3κ`.
Geometric equations include the Einstein equation against matter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix VRing

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open _root_.Matrix
open Cartan

/-! ## Algebraic curvature test -/

/-- Riemann-type symmetries. -/
structure AlgebraicCurv (d : T4 4) : Prop extends PairSkew d where
  cyclic (l k i j : Fin 4) : d l k i j + d l i j k + d l j k i = 0
  exch (l k i j : Fin 4) : d l k i j = d i j l k

/-- Ricci contraction. -/
def ricContract (g : Mat 4 4) (d : T4 4) : Mat 4 4 :=
  Matrix.of fun k j => ∑ i, ∑ l, g⁻¹ i l * d l k i j

/-! ## Non-null peeling -/

/-- Reconstruct Lorentz-algebra element from projections onto n
of it and its dual. -/
def peelOne (n v w : V 4) : LorAlg :=
  (mdot n n)⁻¹ • (skew v n - (skew w n).dual)

lemma peelOne_act {n : V 4} (hn : mdot n n ≠ 0) (a : LorAlg) :
    peelOne n (a.act n) (a.dual.act n) = a := by
  have e : skew (a.act n) n - (skew (a.dual.act n) n).dual = mdot n n • a := by vring
  rw [peelOne, e, inv_smul_smul₀ hn]

def peelFrame (n : V 4) (v : Two (V 4)) (a : MaxA) : Two LorAlg :=
  let z i := peelOne n (v.2 i) (v.1 i - (a i).act n)
  (fun i => a i + (z i).dual, z)

/-- Reconstruct Lorentz-algebra-valued 2-form r. `v` is r applied to n.
`h` is the pair of wedge products with coframe m. -/
def peel (m : Mat 4 4) (n : V 4) (v : Two (V 4)) (h : Tri HP) : Two LorAlg :=
  pull₂ m (peelFrame n (pull₂ m⁻¹ v) (readAt m h))

lemma peelFrame_anti {n : V 4} (hn : mdot n n ≠ 0) (r : Two LorAlg) :
    peelFrame n (map₂ (fun a => a.act n) r) (anti r) = r := by
  have hx (i) : (r.1 i).act n - (anti r i).act n = (r.2 i).dual.act n := by vring
  simp only [peelFrame, map₂, hx, peelOne_act hn]
  simp [anti]

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (r : Two E)

lemma get_map₂_linear (i j : Fin 4) : (map₂ f r).get i j = f (r.get i j) := by
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (map_zero f).symm | exact (map_neg f _).symm

lemma pull₂_map₂_linear (P : Mat 4 4) :
    pull₂ P (map₂ f r) = map₂ f (pull₂ P r) := by
  refine Two.ext fun i j => ?_
  simp only [pull₂_get, get_map₂_linear, sum4_eq, map_sum, map_smul]

end

lemma peel_hWedge {m : Mat 4 4} {n : V 4}
    (hm : m.det ≠ 0) (hn : mdot n n ≠ 0) (r : Two LorAlg) :
    peel m n (map₂ (fun a => a.act n) r) (hWedge (colegs m) r) = r := by
  let f : LorAlg →ₗ[ℝ] V 4 :=
    { toFun := fun a => a.act n
      map_add' := by intros; vring
      map_smul' := fun r a => by change (r • a).act n = r • a.act n; vring }
  rw [peel, readAt_hWedge hm, antiAt]
  change pull₂ m (peelFrame n (pull₂ m⁻¹ (map₂ f r)) _) = r
  rw [pull₂_map₂_linear, show (f : LorAlg → V 4) = (fun a => a.act n) from rfl,
    peelFrame_anti hn, ← pull₂_mul, mat_inv_mul hm, pull₂_one]

/-- Curvature of A determines the projection r n via F.p. -/
def curvN (A : Frm TAlg) (dA : Two TAlg) : Two (V 4) :=
  map₂ (fun a => -a.p) (curv A dA)

lemma Exact.curvN_eq {u : V 4 → Raw} {κ : ℝ} {x : V 4} {Y : Current}
    (h : Exact u κ x Y) :
    curvN (u x).A (d₁ (parts (fun z => (u z).A) x)) =
      map₂ (fun a => a.act (u x).I.n) (u x).r := by
  have hf : (unsplitAt u x Y).F = 0 := by rw [h.eqn]; rfl
  have he : curv (u x).A (d₁ (parts (fun z => (u z).A) x)) = _ :=
    sub_eq_zero.mp (show _ - map₂ (insertJ (u x).I) (u x).r = 0 from hf)
  rw [curvN, he]
  exact Prod.ext (funext fun _ => neg_neg _) (funext fun _ => neg_neg _)

/-- Recover divided curvature via F.p and H. -/
lemma Exact.r_peel {u : V 4 → Raw} {κ : ℝ} {x : V 4} {Y : Current}
    (h : Exact u κ x Y) (hn : mdot (u x).I.n (u x).I.n ≠ 0) :
    (u x).r = peel (u x).cof (u x).I.n
      (curvN (u x).A (d₁ (parts (fun z => (u z).A) x))) (hTarget (u x).I.Ω Y) := by
  have hh : hWedge (colegs (u x).cof) (u x).r = hTarget (u x).I.Ω Y :=
    sub_eq_zero.mp (show (unsplitAt u x Y).H = 0 by rw [h.eqn]; rfl)
  rw [h.curvN_eq, ← hh, peel_hWedge h.det hn]

/-! ## Manufacturing -/

/-- Pointwise Schouten adjustment from matter. Makes Cartan Ricci contraction equal
to `Ω² • reverseTr g s`. -/
def adjustP (g p : Mat 4 4) (Ω : ℝ) (s : Mat 4 4) : Mat 4 4 :=
  p - (Ω^2 / 2) • (s - (metricTrace g s / 3) • g)

lemma cd_adjustP {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {k : ℕ∞ω}
    {x : S} {g p s : S → Mat 4 4} {Ω : S → ℝ}
    (hg : ContDiffAt ℝ k g x) (hd : (g x).det ≠ 0)
    (hp : ContDiffAt ℝ k p x) (ho : ContDiffAt ℝ k Ω x)
    (hs : ContDiffAt ℝ k s x) :
    ContDiffAt ℝ k (fun z => adjustP (g z) (p z) (Ω z) (s z)) x :=
  hp.sub (((ho.pow 2).div_const _).smul
    (hs.sub (((cd_metricTrace hg hd hs).div_const _).smul hg)))

def matterP (c : Cap) (s : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  adjustP (c.g x) (Coord.schouten c.g x) (c.Ω x) (s x)

/-- Canonical CEFE fields for the cap. -/
def make (c : Cap) (m s : V 4 → Mat 4 4) (x : V 4) : Raw :=
  let p := matterP c s
  pack (build c.g m p x) (buildI c.g m p c.Ω x) (c.d x)

def makeVac (c : Cap) : V 4 → Raw :=
  make c (fun x => sliceCoframe (c.g x)) 0

structure Made (u : V 4 → Raw) (c : Cap) (x : V 4) : Prop where
  metric : (u x).metric = c.g x
  omega : (u x).I.Ω = c.Ω x
  divided : (u x).d = c.d x

/-- Physical field equations with the given stress at x. -/
structure PhysEq (c : Cap) (κ : ℝ) (x : V 4) (s : Mat 4 4) : Prop where
  nonzero : c.Ω x ≠ 0
  divided : c.d x = c.Ω x • defect κ c.physical x
  einstein : Coord.einstein c.physical x =
    (3 * κ) • c.physical x + c.Ω x ^ 2 • s

def physEqClosure (c : Cap) (κ : ℝ) (s : V 4 → Mat 4 4) : Set (V 4) :=
  closure (interior {x | PhysEq c κ x (s x)})

lemma matterP_zero (c : Cap) : matterP c 0 = Coord.schouten c.g := by
  funext x
  simp [matterP, adjustP, metricTrace]

section
variable {c : Cap} {m : V 4 → Mat 4 4} {x : V 4} {k : ℕ∞ω}

lemma make_zero (c : Cap) (m : V 4 → Mat 4 4) (x : V 4) :
    make c m 0 x =
      pack (canon c.g m x) (canonI c.g m c.Ω x) (c.d x) := by
  rw [make, matterP_zero]
  rfl

lemma make_I (c : Cap) (m s : V 4 → Mat 4 4) (x : V 4) :
    (make c m s x).I.vec = buildI c.g m (matterP c s) c.Ω x := pack_I_vec ..

lemma make_Ω (c : Cap) (m s : V 4 → Mat 4 4) (x : V 4) :
    (make c m s x).I.Ω = c.Ω x :=
  buildISlot_top ..

lemma make_cof (hm : (m x).det ≠ 0) (s : V 4 → Mat 4 4) :
    (make c m s x).cof = m x := by
  simp only [make, pack_cof, build, coframe, buildSlot_e _ _ _ _ _ hm]
  ext i j
  simp [frameMid]

lemma made_make (hg : Framed c.g m k x) (hd : PairSkew (c.d x)) (s : V 4 → Mat 4 4) :
    Made (make c m s) c x := by
  refine ⟨?_, make_Ω .., pack_d ?_ _ hd⟩
  · rw [Raw.metric, make_cof hg.det]
    exact hg.pull.self_of_nhds
  · rw [hg.build_coframe]
    exact hg.det

lemma makeVac_timeFrame (hs : Sliced (c.g x)) :
    TimeFrame (makeVac c x).cof := by
  rw [makeVac, make_cof (m := fun z => sliceCoframe (c.g z)) (x := x)
    hs.det_sliceCoframe_pos.ne']
  exact timeFrame_sliceCoframe hs

end

/-! ## Geometry contract -/

class BridgeAPI : Prop where
  /-- H test for Riemann symmetries and Einstein contraction. -/
  resH_iff {m : Mat 4 4} (hm : m.det ≠ 0) (Ω : ℝ) (r : Two LorAlg) (s : Mat 4 4) :
    resH Ω m.col r (current m s) = 0 ↔
      AlgebraicCurv (lowerR m r) ∧
      ricContract (pull (eta 4) m) (lowerR m r) =
        Ω • reverseTr (pull (eta 4) m) s
  cd_peel {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {k : ℕ∞ω} {x : S}
      {m : S → Mat 4 4} {n : S → V 4} {v : S → Two (V 4)} {h : S → Tri HP}
      (hm : ContDiffAt ℝ k m x) (hd : (m x).det ≠ 0)
      (hn : ContDiffAt ℝ k n x) (hne : mdot (n x) (n x) ≠ 0)
      (hv : ContDiffAt ℝ k v x) (hh : ContDiffAt ℝ k h x) :
    ContDiffAt ℝ k (fun z => peel (m z) (n z) (v z) (h z)) x
  make_congr {c c' : Cap} {m m' s s' : V 4 → Mat 4 4} {x : V 4}
      (hg : c.g =ᶠ[𝓝 x] c'.g) (ho : c.Ω =ᶠ[𝓝 x] c'.Ω) (hd : c.d x = c'.d x)
      (hm : m =ᶠ[𝓝 x] m') (hs : s x = s' x) :
    make c m s x = make c' m' s' x
  make_conn {c : Cap} {m : V 4 → Mat 4 4} {x : V 4}
      (hg : Framed c.g m 1 x) (s : V 4 → Mat 4 4) :
    (make c m s x).conn = build c.g m (matterP c s) x
  cd_make {c : Cap} {m s : V 4 → Mat 4 4} {x : V 4} {k : ℕ∞ω}
      (hg : Framed c.g m (k+2) x) (ho : ContDiffAt ℝ (k+2) c.Ω x)
      (hd : ContDiffAt ℝ k c.d x) (hs : ContDiffAt ℝ k s x) :
    ContDiffAt ℝ k (make c m s) x
  make_exact {c : Cap} {m s : V 4 → Mat 4 4} {x : V 4} {κ : ℝ}
      (hg : Framed c.g m 4 x) (ho : ContDiffAt ℝ 4 c.Ω x)
      (hd : ContDiffAt ℝ 2 c.d x) (hs : ContDiffAt ℝ 2 s x)
      (hx : x ∈ physEqClosure c κ s) :
    Made (make c m s) c x ∧ Exact (make c m s) κ x (current (m x) (s x))
  /-- Physical field equations on physical interior. Stress is decoded even if not
  assumed symmetric at the outset. -/
  recover {u : V 4 → Raw} {Y : V 4 → Current} {x : V 4} {κ : ℝ}
      (hu : ContDiffAt ℝ 3 u x) (he : ∀ᶠ z in 𝓝 x, Exact u κ z (Y z)) (ho : (u x).I.Ω ≠ 0) :
    PhysEq (cap u) κ x (stress (u x).cof (Y x))

  /-- Vacuum matter-free (κ still allowed) shorthand. -/
  physEq_zero_iff {c : Cap} {x : V 4} {κ : ℝ} (hs : (c.g x).IsSymm)
      (hd : (c.g x).det ≠ 0) :
    PhysEq c κ x 0 ↔ c.Ω x ≠ 0 ∧
      c.d x = c.Ω x • defect κ c.physical x ∧
      Coord.ricci c.physical x = (-3*κ) • c.physical x

  vac_of_exact {u : V 4 → Raw} {x : V 4} {κ : ℝ} (hu : DifferentiableAt ℝ u x)
      (he : Exact u κ x 0) : Vac (rawConn u) (rawTr u) κ x

  /-- Current conservation and covariant divergence. Requires the top equation in E
  and torsion equation in F. -/
  consError_current {u : V 4 → Raw} {s : V 4 → Mat 4 4} {x : V 4} {c : ℝ}
      (hu : DifferentiableAt ℝ u x) (hd : (u x).cof.det ≠ 0)
      (hs : DifferentiableAt ℝ s x) (hy : ∀ᶠ z in 𝓝 x, (s z).IsSymm)
      (ht : (u x).cof.det * metricTrace (u x).metric (s x) = (u x).I.Ω * c)
      (he : ∀ i, ((unsplitAt u x 0).E i).Ω = 0)
      (hf : ∀ i j, ((unsplitAt u x 0).F.get i j).e = 0) :
    let Y := fun z => current (u z).cof (s z)
    consError (u x).I (u x).A (Y x) c (d₃ (parts Y x)) =
      (u x).cof *ᵥ (u x).metric⁻¹ *ᵥ
        ((u x).cof.det • Coord.div (cap u).g s x + c • parts (cap u).Ω x)

  /-- Spin-coefficient identity from torsion. -/
  spin_torsion {u : V 4 → Raw} {x : V 4}
      (hu : DifferentiableAt ℝ u x) (hd : (u x).cof.det ≠ 0)
      (hf : ∀ i j, ((unsplitAt u x 0).F.get i j).e = 0)
      (i j : Fin 4) :
    let γ := ((u x).A i).γ
    let L := fun a => ((u x).A a).lam
    let e := fun z a => ((u z).A a).e
    let m := (u x).cof
    let g := (cap u).g
    pd i (fun z => e z j) x + γ.act (e x j) =
      m *ᵥ (fun k => Coord.christ g x k i j) + L j • e x i -
        g x i j • (m *ᵥ (g x)⁻¹ *ᵥ L)

  dense_iff {u : V 4 → Raw} {x : V 4}
      (hu : ContDiffAt ℝ 1 u x) (hd : (u x).cof.det ≠ 0)
      (he : ∀ᶠ z in 𝓝 x, (unsplitAt u z 0).E = 0) :
    x ∈ closure {z | (u z).I.Ω ≠ 0} ↔ (u x).I ≠ 0

  cd_unsplitAt {u : V 4 → Raw} {Y : V 4 → Current} {x : V 4} {k : ℕ∞ω}
      (hu : ContDiffAt ℝ (k+1) u x) (hy : ContDiffAt ℝ k Y x) :
    ContDiffAt ℝ k (fun z => unsplitAt u z (Y z)) x

export BridgeAPI (resH_iff cd_peel make_congr make_conn cd_make make_exact recover physEq_zero_iff
  vac_of_exact consError_current spin_torsion dense_iff cd_unsplitAt)

section
variable [BridgeAPI] {c : Cap} {x : V 4} {κ : ℝ} {k : ℕ∞ω}

lemma cd_makeVac (hg : ContDiffAt ℝ (k+2) c.g x) (ho : ContDiffAt ℝ (k+2) c.Ω x)
    (hd : ContDiffAt ℝ k c.d x) (hs : ∀ᶠ z in 𝓝 x, Sliced (c.g z)) :
    ContDiffAt ℝ k (makeVac c) x :=
  cd_make (Framed.slice hg hs) ho hd contDiffAt_const

lemma makeVac_exact (hg : ContDiffAt ℝ 4 c.g x) (ho : ContDiffAt ℝ 4 c.Ω x)
    (hd : ContDiffAt ℝ 2 c.d x) (hs : ∀ᶠ z in 𝓝 x, Sliced (c.g z))
    (hx : x ∈ physEqClosure c κ 0) :
    Made (makeVac c) c x ∧ Exact (makeVac c) κ x 0 := by
  have h := make_exact (Framed.slice hg hs) ho hd (by exact contDiffAt_const) hx
  rw [Pi.zero_apply, current_zero] at h
  exact h

lemma vacuum_physEqClosure (hc : c.Vacuum 4 x) : x ∈ physEqClosure c 0 0 := by
  rw [physEqClosure, mem_closure_iff_frequently]
  have d := mem_closure_iff_frequently.mp hc.dense.self_of_nhds
  refine (d.and_eventually ((hc.cd_Ω.eventually (by decide)).and
    (eventually_eventually_nhds.mpr ((hc.sliced.and hc.divided).and hc.ricci)))).mono ?_
  rintro y ⟨hy,ho,he⟩
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [ho.continuousAt.eventually_ne hy, he] with z hz hr
  rcases hr with ⟨⟨hs,hd⟩,hr⟩
  exact (physEq_zero_iff hs.isSymm hs.det_ne).mpr
    ⟨hz, hd hz, by rw [hr hz, mul_zero, zero_smul]⟩

lemma makeVac_of_vacuum (hc : c.Vacuum 4 x) :
    Made (makeVac c) c x ∧ Exact (makeVac c) 0 x 0 :=
  makeVac_exact hc.cd_g hc.cd_Ω (hc.cd_d.of_le (by decide)) hc.sliced (vacuum_physEqClosure hc)

variable {u : V 4 → Raw}

lemma recover_current {s : V 4 → Mat 4 4} (hu : ContDiffAt ℝ 3 u x)
    (he : ∀ᶠ z in 𝓝 x, Exact u κ z (current (u z).cof (s z))) (ho : (u x).I.Ω ≠ 0) :
    PhysEq (cap u) κ x (s x) :=
  (stress_current (s x) he.self_of_nhds.det) ▸
    recover (Y := fun z => current (u z).cof (s z)) hu he ho

lemma recover_vac (hu : ContDiffAt ℝ 3 u x)
    (he : ∀ᶠ z in 𝓝 x, Exact u κ z 0) (ho : (u x).I.Ω ≠ 0) :
    (cap u).d x = (cap u).Ω x • defect κ (cap u).physical x ∧
      Coord.ricci (cap u).physical x = (-3*κ) • (cap u).physical x := by
  have hex : ∀ᶠ z in 𝓝 x, Exact u κ z (current (u z).cof 0) := by
    simpa only [current_zero] using he
  have hs : ((cap u).g x).IsSymm := (isSymm_eta 4).pull (u x).cof
  exact ((physEq_zero_iff hs (Raw.det_metric he.self_of_nhds.det)).mp
    (recover_current (s := 0) hu hex ho)).2

lemma vacuum_of_exact (hu : ContDiffAt ℝ k u x) (hk : 3 ≤ k)
    (he : ∀ᶠ z in 𝓝 x, Exact u 0 z 0) (ht : TimeFrame (u x).cof)
    (hd : ∀ᶠ z in 𝓝 x, z ∈ closure {p | (u p).I.Ω ≠ 0}) :
    (cap u).Vacuum k x := by
  have hr := ((hu.of_le hk).eventually (by decide)).and (eventually_eventually_nhds.mpr he)
  refine ⟨⟨cd_rawmetric hu, cd_rawIΩ hu, cd_rawd hu, ?_, hd,
    hr.mono fun _ h hne => (recover_vac h.1 h.2 hne).1⟩, hr.mono fun z h hne => ?_⟩
  · exact ((cd_rawcof hu).continuousAt.eventually ht.eventually).mono fun _ => TimeFrame.sliced
  · rw [(recover_vac h.1 h.2 hne).2, mul_zero, zero_smul]

end

/-! ## Coordinate pullback -/

def pullRawAt (P : Mat 4 4) (a : Raw) : Raw :=
  (a.I, pull₁ P a.A, pull₂ P a.r)

def pullRaw (u : V 4 → Raw) (y : V 4 → V 4) (x : V 4) : Raw :=
  pullRawAt (jacmat y x) (u (y x))

def pullRes (P : Mat 4 4) (e : Res) : Res :=
  (pull₁ P e.E, pull₂ P e.F, pull₃ P e.G, pull₃ P e.H)

lemma pullRawAt_one (a : Raw) : pullRawAt 1 a = a := by
  rw [pullRawAt, pull₁_one, pull₂_one]
  rfl

lemma pullRawAt_mul (P Q : Mat 4 4) (a : Raw) :
    pullRawAt (P * Q) a = pullRawAt Q (pullRawAt P a) := by
  rw [pullRawAt, pull₁_mul, pull₂_mul]
  rfl

lemma pullRawAt_cof (P : Mat 4 4) (a : Raw) :
    (pullRawAt P a).cof = a.cof * P :=
  legsMat_pull _ (legs a.A)

lemma pullRawAt_metric (P : Mat 4 4) (a : Raw) :
    (pullRawAt P a).metric = pull a.metric P := by
  rw [Raw.metric, pullRawAt_cof, pull_mul]
  rfl

section
variable (u : V 4 → Raw) (y : V 4 → V 4) (x : V 4)

lemma pullRaw_I : (pullRaw u y x).I = (u (y x)).I := rfl
lemma pullRaw_A : (pullRaw u y x).A = pull₁ (jacmat y x) (u (y x)).A := rfl
lemma pullRaw_r : (pullRaw u y x).r = pull₂ (jacmat y x) (u (y x)).r := rfl

lemma pullRaw_cof : (pullRaw u y x).cof = (u (y x)).cof * jacmat y x :=
  pullRawAt_cof ..

lemma pullRaw_metric :
    (pullRaw u y x).metric = pull (u (y x)).metric (jacmat y x) :=
  pullRawAt_metric ..

lemma pullRaw_id : pullRaw u id = u := by
  funext z
  rw [pullRaw, jacmat_id, pullRawAt_one, id_eq]

lemma pullRaw_conn : rawConn (pullRaw u y) = pullback (rawConn u) y := by
  funext z i
  change TAlg.matCL (pull₁ _ _ i) = ∑ j, (jacmat y z j i) • ((u (y z)).A j).mat
  simp only [pull₁, push, sum4_eq, map_sum, map_smul, transpose_apply]
  rfl

variable {y x}

lemma pullRaw_comp {z : V 4 → V 4} (hz : DifferentiableAt ℝ z (y x))
    (hy : DifferentiableAt ℝ y x) :
    pullRaw u (z ∘ y) x = pullRaw (pullRaw u z) y x := by
  rw [pullRaw, jacmat_comp hz hy, pullRawAt_mul]
  rfl

lemma pullRaw_congr {u' : V 4 → Raw} {y' : V 4 → V 4}
    (hy : y =ᶠ[𝓝 x] y') (hu : u (y x) = u' (y x)) :
    pullRaw u y x = pullRaw u' y' x := by
  rw [pullRaw, pullRaw, hu, hy.jacmat_eq, hy.eq_of_nhds]

end

/-! ## Gauge action

For a tractor gauge h, factor f, Lorentz quotient Q, shift b:
* coframe changes by f Q
* curvature variable by f⁻¹ Ad(Q)
* stress by f⁻²
* source current by f⁻¹ det(Q) Q
* H pair by (Q, det(Q) Q)
* G picks up a term linear in H
-/

def lorAd (Q : Mat 4 4) (a : LorAlg) : LorAlg :=
  LorAlg.ofMat (Q * a.mat * Q⁻¹)

def gaugeI (h : Mat 6 6) (i : Tcr) : Tcr :=
  Tcr.ofVec (h *ᵥ i.vec)

def gaugeA (h dh : Mat 6 6) (a : TAlg) : TAlg :=
  TAlg.ofMat ((h * a.mat - dh) * h⁻¹)

def gaugeR (h : Mat 6 6) (a : LorAlg) : LorAlg :=
  (factor h)⁻¹ • lorAd (quotientMap h) a

def gaugeY (h : Mat 6 6) (v : V 4) : V 4 :=
  ((factor h)⁻¹ * (quotientMap h).det) • (quotientMap h *ᵥ v)

def gaugeCurrent (h : Mat 6 6) (Y : Current) : Current :=
  fun i => gaugeY h (Y i)

def gaugeH (h : Mat 6 6) (p : HP) : HP :=
  (quotientMap h *ᵥ p.1, (quotientMap h).det • (quotientMap h *ᵥ p.2))

def gaugeG (h : Mat 6 6) (g : LorAlg) (p : HP) : LorAlg :=
  gaugeR h (g + skew (shift h) p.1 - (skew (shift h) p.2).dual)

def gaugeRes (h : Mat 6 6) (e : Res) : Res :=
  (fun i => gaugeI h (e.E i), map₂ (gaugeA h 0) e.F,
    fun i => gaugeG h (e.G i) (e.H i),
    fun i => gaugeH h (e.H i))

def gaugeRawAt (h : Mat 6 6) (dh : Frm (Mat 6 6)) (a : Raw) : Raw :=
  (gaugeI h a.I, fun i => gaugeA h (dh i) (a.A i), map₂ (gaugeR h) a.r)

def gaugeRaw (u : V 4 → Raw) (H : V 4 → Mat 6 6) (x : V 4) : Raw :=
  gaugeRawAt (H x) (parts H x) (u x)

section
variable (h : Mat 6 6) (i : Tcr)

lemma gaugeI_vec : (gaugeI h i).vec = h *ᵥ i.vec := Tcr.vec_ofVec _

variable {h}

lemma gaugeI_Ω (hg : IsGauge h) : (gaugeI h i).Ω = factor h * i.Ω := hg.top _

lemma gaugeI_n (hg : IsGauge h) :
    (gaugeI h i).n = quotientMap h *ᵥ (i.n + i.Ω • shift h) := by
  have hm : middle i.vec = i.n := middle_tx ..
  change middle (h *ᵥ i.vec) = _
  rw [hg.middle_image, hm]
  rfl

lemma gaugeI_dot (hg : IsGauge h) (j : Tcr) :
    (gaugeI h i).dot (gaugeI h j) = i.dot j := by
  rw [← Tcr.pair_vec, gaugeI_vec, gaugeI_vec, hg.ortho.pair_map, Tcr.pair_vec]

end

section
variable (u : V 4 → Raw) (H : V 4 → Mat 6 6) (x : V 4)

lemma gaugeRaw_I : (gaugeRaw u H x).I = gaugeI (H x) (u x).I := rfl
lemma gaugeRaw_A (i : Fin 4) :
    (gaugeRaw u H x).A i = gaugeA (H x) (pd i H x) ((u x).A i) := rfl
lemma gaugeRaw_r : (gaugeRaw u H x).r = map₂ (gaugeR (H x)) (u x).r := rfl

variable {H x} (hh : DifferentiableAt ℝ H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z))

lemma gaugeRaw_congr {v : V 4 → Raw} {G : V 4 → Mat 6 6} (hu : u x = v x)
    (he : H =ᶠ[𝓝 x] G) :
    gaugeRaw u H x = gaugeRaw v G x := by
  have hp : parts H x = parts G x := funext fun _ => he.pd_eq
  rw [gaugeRaw, gaugeRaw, hu, hp, he.eq_of_nhds]

include hh hg

lemma gaugeRaw_conn :
    (gaugeRaw u H x).conn = changeGauge (rawConn u) H x :=
  funext fun i => TAlg.mat_ofMat
    (skew_changeGauge (A := rawConn u) hh (hg.mono fun _ h => h.ortho) i
      ((u x).skew_conn i))

lemma gaugeRaw_cof : (gaugeRaw u H x).cof = gaugeM (H x) * (u x).cof := by
  rw [← Raw.coframe_conn, gaugeRaw_conn u hh hg,
    coframe_changeGauge (A := rawConn u) ((u x).skew_conn) hh hg, gaugeM, Matrix.smul_mul,
    ← (u x).coframe_conn]
  rfl

lemma gaugeRaw_metric :
    (gaugeRaw u H x).metric = factor (H x)^2 • (u x).metric := by
  rw [Raw.metric, gaugeRaw_cof u hh hg, pull_mul, gaugeM_pull hg.self_of_nhds, smul_pull]
  rfl

end

section
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {k : ℕ∞ω} {x : S}
    {h : S → Mat 6 6}

lemma cd_gaugeI {i : S → Tcr} (hh : ContDiffAt ℝ k h x) (hi : ContDiffAt ℝ k i x) :
    ContDiffAt ℝ k (fun z => gaugeI (h z) (i z)) x :=
  Tcr.cd_ofVec (hh.matrix_mulVec (Tcr.cd_vec hi))

lemma cd_gaugeA {a : S → TAlg} {d : S → Mat 6 6}
    (hh : ContDiffAt ℝ k h x) (hd : (h x).det ≠ 0)
    (hd' : ContDiffAt ℝ k d x) (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => gaugeA (h z) (d z) (a z)) x :=
  TAlg.cd_ofMat (((hh.matrix_mul (TAlg.cd_mat ha)).sub hd').matrix_mul (hh.matrix_inv hd))

lemma cd_lorAd {Q : S → Mat 4 4} {a : S → LorAlg}
    (hQ : ContDiffAt ℝ k Q x) (hd : (Q x).det ≠ 0)
    (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => lorAd (Q z) (a z)) x :=
  LorAlg.cd_ofMat ((hQ.matrix_mul (LorAlg.cd_mat ha)).matrix_mul (hQ.matrix_inv hd))

lemma cd_gaugeR {a : S → LorAlg} (hh : ContDiffAt ℝ k h x)
    (hg : IsGauge (h x)) (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => gaugeR (h z) (a z)) x :=
  ((cd_factor hh hg.factor_ne).inv hg.factor_ne).smul
    (cd_lorAd (cd_quotientMap hh) hg.det_quotientMap ha)

lemma cd_gaugeY {v : S → V 4} (hh : ContDiffAt ℝ k h x)
    (hg : IsGauge (h x)) (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun z => gaugeY (h z) (v z)) x := by
  have hq := cd_quotientMap hh
  exact (((cd_factor hh hg.factor_ne).inv hg.factor_ne).mul hq.matrix_det).smul
    (hq.matrix_mulVec hv)

lemma cd_gaugeRawAt {a : S → Raw} {d : S → Frm (Mat 6 6)}
    (hh : ContDiffAt ℝ k h x) (hg : IsGauge (h x))
    (hd : ContDiffAt ℝ k d x) (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => gaugeRawAt (h z) (d z) (a z)) x := by
  have hr := cd_rawr ha
  exact (cd_gaugeI hh (cd_rawI ha)).prodMk ((contDiffAt_pi.mpr fun i =>
    cd_gaugeA hh hg.det_ne (contDiffAt_pi.mp hd i) (cd_rawA ha i)).prodMk
      ((contDiffAt_pi.mpr fun i => cd_gaugeR hh hg (contDiffAt_pi.mp hr.fst i)).prodMk
        (contDiffAt_pi.mpr fun i => cd_gaugeR hh hg (contDiffAt_pi.mp hr.snd i))))

variable {P : S → Mat 4 4} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma slotCd_push {a : S → Frm E} (hp : ContDiffAt ℝ k P x) (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => push (P z) (a z)) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  simp only [push, sum4_eq]
  exact ContDiffAt.sum fun j _ => (hp.matrix_elem i j).smul (contDiffAt_pi.mp ha j)

lemma slotCd_pull₂ {a : S → Two E} (hp : ContDiffAt ℝ k P x) (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => pull₂ (P z) (a z)) x := by
  unfold pull₂
  simp only [sum4_eq]
  exact slotCd_two fun i j => ContDiffAt.sum fun l _ => ContDiffAt.sum fun m _ =>
    (hp.matrix_elem l i).smul ((hp.matrix_elem m j).smul (slotCd_get ha l m))

lemma cd_pullRawAt {a : S → Raw} (hp : ContDiffAt ℝ k P x) (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => pullRawAt (P z) (a z)) x :=
  (cd_rawI ha).prodMk
    ((slotCd_push hp.matrix_transpose (cd_rawAvec ha)).prodMk (slotCd_pull₂ hp (cd_rawr ha)))

end

section
variable {u : V 4 → Raw} {x : V 4} {k : ℕ∞ω}

lemma cd_gaugeRaw {H : V 4 → Mat 6 6}
    (hu : ContDiffAt ℝ k u x) (hh : ContDiffAt ℝ (k+1) H x) (hg : IsGauge (H x)) :
    ContDiffAt ℝ k (gaugeRaw u H) x :=
  cd_gaugeRawAt (hh.of_le le_self_add) hg (contDiffAt_pi.mpr fun i => hh.pd i le_rfl) hu

lemma cd_pullRaw {y : V 4 → V 4} (hu : ContDiffAt ℝ k u (y x))
    (hy : ContDiffAt ℝ (k+1) y x) :
    ContDiffAt ℝ k (pullRaw u y) x :=
  cd_pullRawAt (hy.jacmat le_rfl) (hu.comp x (hy.of_le le_self_add))

end

/-! ## Covariance contract -/

class TransformAPI : Prop where
  /-- Dual orientation sign under improper Lorentz transformations. -/
  dual_lorAd {Q : Mat 4 4} (hQ : pull (eta 4) Q = eta 4) (a : LorAlg) :
    (lorAd Q a).dual = Q.det • lorAd Q a.dual
  mat_lorAd {Q : Mat 4 4} (hQ : pull (eta 4) Q = eta 4) (a : LorAlg) :
    (lorAd Q a).mat = Q * a.mat * Q⁻¹
  gauge_insertJ {h : Mat 6 6} (hg : IsGauge h) (i : Tcr) (a : LorAlg) :
    insertJ (gaugeI h i) (gaugeR h a) = gaugeA h 0 (insertJ i a)

  gaugeA_slots {n : ℕ} {H : V n → Mat 6 6} {x : V n}
      (hh : DifferentiableAt ℝ H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z))
      (a : TAlg) (i : Fin n) :
    let h := H x
    let Q := quotientMap h
    let b := shift h
    let v := gaugeA h (pd i H x) a
    v.mat * h = h * a.mat - pd i H x ∧
    v.e = gaugeM h *ᵥ a.e ∧
    v.lam = a.lam + mdot b a.e - pd i (factor ∘ H) x / factor h ∧
    v.γ.mat * Q = Q * (a.γ + skew a.e b).mat - pd i (quotientMap ∘ H) x

  current_gauge {m : Mat 4 4} {h : Mat 6 6} (hm : m.det ≠ 0)
      (hg : IsGauge h) (s : Mat 4 4) :
    current (gaugeM h * m) ((factor h)⁻¹ ^ 2 • s) =
      gaugeCurrent h (current m s)

  pullRawAt_d (P : Mat 4 4) (a : Raw) :
    (pullRawAt P a).d = pull4 a.d P
  gaugeRaw_d {u : V 4 → Raw} {H : V 4 → Mat 6 6} {x : V 4}
      (hh : DifferentiableAt ℝ H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) :
    (gaugeRaw u H x).d = factor (H x) • (u x).d

  gaugeRaw_one (u : V 4 → Raw) : gaugeRaw u (fun _ => 1) = u
  gaugeRaw_comp (u : V 4 → Raw) {H G : V 4 → Mat 6 6} {x : V 4}
      (hh : DifferentiableAt ℝ H x) (hg : DifferentiableAt ℝ G x)
      (hh' : ∀ᶠ z in 𝓝 x, IsGauge (H z)) (hg' : ∀ᶠ z in 𝓝 x, IsGauge (G z)) :
    gaugeRaw (gaugeRaw u H) G x = gaugeRaw u (fun z => G z * H z) x
  pullRaw_gaugeRaw (u : V 4 → Raw) {H : V 4 → Mat 6 6} {y : V 4 → V 4} {x : V 4}
      (hy : DifferentiableAt ℝ y x) (hh : DifferentiableAt ℝ H (y x))
      (hg : ∀ᶠ z in 𝓝 (y x), IsGauge (H z)) :
    pullRaw (gaugeRaw u H) y x = gaugeRaw (pullRaw u y) (H ∘ y) x

  linear_gaugeRes (h : Mat 6 6) : IsLinearMap ℝ (gaugeRes h)
  linear_pullRes (P : Mat 4 4) : IsLinearMap ℝ (pullRes P)
  cd_gaugeRes {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {k : ℕ∞ω} {x : S}
      {h : S → Mat 6 6} {r : S → Res} (hh : ContDiffAt ℝ k h x) (hg : IsGauge (h x))
      (hr : ContDiffAt ℝ k r x) :
    ContDiffAt ℝ k (fun z => gaugeRes (h z) (r z)) x
  cd_pullRes {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {k : ℕ∞ω} {x : S}
      {P : S → Mat 4 4} {r : S → Res} (hp : ContDiffAt ℝ k P x) (hr : ContDiffAt ℝ k r x) :
    ContDiffAt ℝ k (fun z => pullRes (P z) (r z)) x

  /-- Gauge covariance (off shell). -/
  unsplit_gaugeRaw {u : V 4 → Raw} {H : V 4 → Mat 6 6} {x : V 4}
      (hu : DifferentiableAt ℝ u x) (hh : ContDiffAt ℝ 2 H x)
      (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) (Y : Current) :
    unsplitAt (gaugeRaw u H) x (gaugeCurrent (H x) Y) =
      gaugeRes (H x) (unsplitAt u x Y)

  /-- Coordinate covariance (off shell). -/
  unsplit_pullRaw {u : V 4 → Raw} {y : V 4 → V 4} {x : V 4}
      (hu : DifferentiableAt ℝ u (y x)) (hy : ContDiffAt ℝ 2 y x)
      (Y : Current) :
    unsplitAt (pullRaw u y) x (pull₃ (jacmat y x) Y) =
      pullRes (jacmat y x) (unsplitAt u (y x) Y)

  d₁_pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a : V 4 → Frm E} {y : V 4 → V 4} {x : V 4}
      (ha : DifferentiableAt ℝ a (y x)) (hy : ContDiffAt ℝ 2 y x) :
    d₁ (parts (fun z => pull₁ (jacmat y z) (a (y z))) x) =
      pull₂ (jacmat y x) (d₁ (parts a (y x)))
  d₂_pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a : V 4 → Two E} {y : V 4 → V 4} {x : V 4}
      (ha : DifferentiableAt ℝ a (y x)) (hy : ContDiffAt ℝ 2 y x) :
    d₂ (parts (fun z => pull₂ (jacmat y z) (a (y z))) x) =
      pull₃ (jacmat y x) (d₂ (parts a (y x)))

export TransformAPI (dual_lorAd mat_lorAd gauge_insertJ gaugeA_slots current_gauge
  pullRawAt_d gaugeRaw_d gaugeRaw_one gaugeRaw_comp pullRaw_gaugeRaw
  linear_gaugeRes linear_pullRes cd_gaugeRes cd_pullRes
  unsplit_gaugeRaw unsplit_pullRaw d₁_pull d₂_pull)

/-! ## Covariance corollaries -/

lemma gaugeCurrent_zero (h : Mat 6 6) : gaugeCurrent h 0 = 0 := by
  funext i
  simp [gaugeCurrent, gaugeY]

lemma pull₃_zero_current (P : Mat 4 4) : pull₃ P (0 : Current) = 0 := by
  funext i
  simp [pull₃, push, sum4_eq]

section
variable [TransformAPI] {u : V 4 → Raw} {κ : ℝ} {x : V 4} {Y : Current}
    {H : V 4 → Mat 6 6} {y : V 4 → V 4}

lemma Exact.gauge (h : Exact u κ x Y) (hu : DifferentiableAt ℝ u x)
    (hh : ContDiffAt ℝ 2 H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) :
    Exact (gaugeRaw u H) κ x (gaugeCurrent (H x) Y) := by
  constructor
  · rw [gaugeRaw_cof u (hh.differentiableAt (by decide)) hg, det_mul]
    exact mul_ne_zero (gaugeM_det hg.self_of_nhds) h.det
  · exact (gaugeI_dot _ hg.self_of_nhds _).trans h.normEq
  · rw [unsplit_gaugeRaw hu hh hg, h.eqn, (linear_gaugeRes _).map_zero]

lemma Exact.coordinate (h : Exact u κ (y x) Y) (hu : DifferentiableAt ℝ u (y x))
    (hy : ContDiffAt ℝ 2 y x) (hd : (jacmat y x).det ≠ 0) :
    Exact (pullRaw u y) κ x (pull₃ (jacmat y x) Y) := by
  constructor
  · rw [pullRaw_cof, det_mul]
    exact mul_ne_zero h.det hd
  · exact h.normEq
  · rw [unsplit_pullRaw hu hy, h.eqn, (linear_pullRes _).map_zero]

lemma Exact.gauge_vac (h : Exact u κ x 0) (hu : DifferentiableAt ℝ u x)
    (hh : ContDiffAt ℝ 2 H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) :
    Exact (gaugeRaw u H) κ x 0 := by
  simpa only [gaugeCurrent_zero] using h.gauge hu hh hg

lemma Exact.coordinate_vac (h : Exact u κ (y x) 0) (hu : DifferentiableAt ℝ u (y x))
    (hy : ContDiffAt ℝ 2 y x) (hd : (jacmat y x).det ≠ 0) :
    Exact (pullRaw u y) κ x 0 := by
  simpa only [pull₃_zero_current] using h.coordinate hu hy hd

lemma gaugeRaw_inv (hh : DifferentiableAt ℝ H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) :
    gaugeRaw (gaugeRaw u H) (fun z => (H z)⁻¹) x = u x := by
  have e : (fun z => (H z)⁻¹ * H z) =ᶠ[𝓝 x] (fun _ => 1) :=
    hg.mono fun _ hz => mat_inv_mul hz.det_ne
  rw [gaugeRaw_comp u hh (hh.matrix_inv hg.self_of_nhds.det_ne) hg
    (hg.mono fun _ hz => hz.inv), gaugeRaw_congr _ rfl e, gaugeRaw_one]

lemma transform_eq (hd : (u (y x)).cof.det ≠ 0) (hy : (jacmat y x).det ≠ 0)
    (hh : DifferentiableAt ℝ H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) :
    transform u y H x = gaugeRaw (pullRaw u y) H x := by
  have hs : (gaugeRaw (pullRaw u y) H x).cof.det ≠ 0 := by
    rw [gaugeRaw_cof _ hh hg, pullRaw_cof, det_mul, det_mul]
    exact mul_ne_zero (gaugeM_det hg.self_of_nhds) (mul_ne_zero hd hy)
  have hr : (pullRaw u y x).d = pull4 (u (y x)).d (jacmat y x) := pullRawAt_d ..
  rw [← pack_raw hs, gaugeRaw_conn _ hh hg, gaugeRaw_I, gaugeI_vec, pullRaw_I, pullRaw_conn,
    gaugeRaw_d hh hg, hr]
  rfl

end

/-! ## Scale derivative -/

section
variable {u : V 4 → Raw} {κ : ℝ} {x : V 4} {Y : Current}

lemma pd_cap_Ω (hu : DifferentiableAt ℝ u x)
    (he : ∀ i, ((unsplitAt u x Y).E i).Ω = 0) (i : Fin 4) :
    pd i (cap u).Ω x =
      mdot ((u x).A i).e (u x).I.n - ((u x).A i).lam * (u x).I.Ω := by
  let L : Tcr →L[ℝ] ℝ := ContinuousLinearMap.fst ..
  have hp : pd i (cap u).Ω x = (pd i (fun z => (u z).I) x).Ω :=
    pd_clm_comp L hu.fst
  have hz : (pd i (fun z => (u z).I) x).Ω + (((u x).A i).lam * (u x).I.Ω -
      mdot ((u x).A i).e (u x).I.n) = 0 := he i
  rw [hp, eq_neg_of_add_eq_zero_left hz, neg_sub]

lemma parts_cap_Ω (hu : DifferentiableAt ℝ u x)
    (he : ∀ i, ((unsplitAt u x Y).E i).Ω = 0) :
    parts (cap u).Ω x =
      (u x).cofᵀ *ᵥ eta 4 *ᵥ (u x).I.n -
        (u x).I.Ω • (fun i => ((u x).A i).lam) := by
  funext i
  rw [parts, pd_cap_Ω hu he, mdot_eq_bil, mul_comm]
  rfl

lemma normal_from_scale (hu : DifferentiableAt ℝ u x)
    (hd : (u x).cof.det ≠ 0)
    (he : ∀ i, ((unsplitAt u x Y).E i).Ω = 0) :
    (u x).cof *ᵥ (u x).metric⁻¹ *ᵥ
      (parts (cap u).Ω x + (u x).I.Ω • (fun i => ((u x).A i).lam)) =
    (u x).I.n := by
  rw [parts_cap_Ω hu he, sub_add_cancel,
    show (u x).I.n = (u x).cof *ᵥ (u x).cof⁻¹ *ᵥ (u x).I.n from
      (mulVec_inv_mulVec₀ hd _).symm,
    mulVec_mulVec _ _ (eta 4), mulVec_mulVec _ (_ * eta 4),
    ← pull, ← Raw.metric, inv_mulVec_mulVec₀ (Raw.det_metric hd)]

lemma Exact.normal_at_zero (h : Exact u κ x Y) (hu : DifferentiableAt ℝ u x)
    (ho : (u x).I.Ω = 0) :
    (u x).cof *ᵥ Coord.gradUp (cap u).g (cap u).Ω x = (u x).I.n := by
  have e := normal_from_scale (Y := Y) hu h.det (by rw [h.eqn]; exact fun _ => rfl)
  rw [ho, zero_smul, add_zero] at e
  exact e

lemma Exact.normal_sq_at_zero (h : Exact u κ x Y) (ho : (u x).I.Ω = 0) :
    mdot (u x).I.n (u x).I.n = κ := by
  rw [← h.normEq, Tcr.dot, ho]
  ring

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
