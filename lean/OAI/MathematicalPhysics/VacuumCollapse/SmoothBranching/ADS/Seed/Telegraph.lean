module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastSeedSignalRepair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Deck.PilotPitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIFluor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIHits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Reading the probe field

The baseline generators are known exactly in the packet. We express
the beat derivative there, in end time, as a simple scri contraction.
This lets us integrate out carrier oscillations and isolate the leading
odd packet contribution.

Roadmap:

* `read_head`: the algebraic contraction in the calibrated frame.
* `coil,cone`: linear and quadratic readings, repackaging the connection
  and curvature after generator reparametrization.
* `Now`: at retarded time u in the quiet sleeve window. Exact
  generator geometry, including angular derivatives.
* `tally`: the combined primitive (including the beat).
  `Now.tally'` computes the derivative of this primitive along
  the generator in terms of the raw field difference up in the slab.
* `two_channels`: generic estimate for the doubled carrier
  in differencing a quadratic energy of two such primitives.
* `Station`: for fresh probe fields, we get primitive sizes
  and `packet_light` (extract the odd energy of the beat).
  This does not yet invoke `SignalAPI` to estimate the total fluence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Telegraph

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealLinear
section
open SmoothBranching.Extensions
open scoped PolyFamily

open _root_.Set _root_.Filter _root_.Matrix Ultra CEFE Wave.WStable Years Probe Exit Exit.Signal Deck Deck.SetUp
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {D : Deck} {b : Pattern} {o : V 4} {θ : V 3}

/-! ## Curvature contraction -/

section
open Cartan

/-- Algebraic curvature. -/
def head (w : Raw) : Curvy :=
  fun i j => (insertJ w.I (w.r.get i j)).mat

lemma head_eq {f : Rig} {p} (h : f.Exact ∞ p) :
    F f.A p = head (f.raw p) :=
  funext fun i => funext fun j =>
    (F_eq_zero_iff (h.cd_raw.differentiableAt (by simp)) 0).mp
      (congrArg Res.F h.exact_.eqn) i j

lemma read_sub (a : Lace) (f : Rig) (c : V 4) (F G : Curvy) :
    read a f c (F - G) = read a f c F - read a f c G := by
  ext i j
  simp only [Signal.read, Matrix.sub_apply, of_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib,
    sub_mulVec, mul_sub]

lemma middle_dξ (a : Lace) (f : Rig) (c : V 4) (h : DifferentiableAt ℝ a.lam c) (i : Fin 4) :
    middle (Cartan.D (a.A f) a.ξ c i) =
      a.lam c • ((f.raw (a.pos c)).cof *ᵥ pd i a.pos c) := by
  unfold Cartan.D Lace.ξ
  rw [pd_smul_const h]
  simp only [mulVec_smul, middle_add,
    middle_smul, middle_X, smul_zero, zero_add]
  congr 1
  simp only [Lace.A, pullback, jacmat_apply, Rig.A, Raw.conn, sum_mulVec, smul_mulVec,
    middle_sum, middle_smul, TAlg.middle_mulVec_X]
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-- Contract the two-form indices. -/
def strike (U V : V 4) (r : Two LorAlg) :=
  ∑ k, ∑ m, (U k * V m) • r.get k m

lemma insert_row (I : Tcr) (r : LorAlg) (w : V 6) :
    ((insertJ I r).mat *ᵥ w) 1 = mdot (r.act I.n) (middle w) := by
  rw [TAlg.mulVec_bottom]
  change -mdot (-(r.act I.n)) _ - 0 * _ = _
  rw [(show IsLinearMap ℝ (fun x => mdot x (middle w)) by poly_fam).map_neg,
      neg_neg, zero_mul, sub_zero]

lemma head_sum (U V : V 4) (w : Raw) :
    (∑ k, ∑ m, (U k * V m) • head w k m) =
      (insertJ w.I (strike U V w.r)).mat := by
  let L := TAlg.matCL.toLinearMap.comp (IsLinearMap.mk' (insertJ w.I) (by poly_fam))
  change _ = L (strike U V w.r)
  simp only [strike, map_sum, map_smul]
  rfl

lemma read_head {a : Lace} {f : Rig} {c : V 4} (h : a.Laws f c 0)
    (hp : 0 < a.lam c) (hd : DifferentiableAt ℝ a.lam c)
    (w : Raw) (i j : Fin 3) :
    Signal.read a f c (head w) i j =
      mdot ((strike (pd 0 a.pos c) (pd i.succ a.pos c) w.r).act w.I.n)
        ((f.raw (a.pos c)).cof *ᵥ pd j.succ a.pos c) := by
  rw [Signal.read, of_apply, head_sum, insert_row]
  have step (v z : V 4) (t : ℝ) : t * mdot v z = mdot v (t • z) :=
    ((show IsLinearMap ℝ (mdot v) by poly_fam).map_smul ..).symm
  rw [step, div_eq_inv_mul, mul_smul, ← middle_smul, ← (match_zero ..).mp (h.dξ_ang j),
    middle_dξ _ _ _ hd, inv_smul_smul₀ hp.ne']

lemma strike_pull (J : Mat 4 4) (U V : V 4) (r : Two LorAlg) :
    strike U V (pull₂ J r) = strike (J *ᵥ U) (J *ᵥ V) r := by
  have s4 (x : Fin 4 → LorAlg) : sum4 x = ∑i, x i := by rw [Fin.sum_univ_four]; rfl
  simp only [strike, pull₂_get, s4, mulVec, dotProduct, Finset.sum_mul]
  simp only [Finset.mul_sum,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

end

abbrev Ear := Cartan.Fiber × Mat 3 3

/-- The algebraic reading (weights U, T specified in the slab frame). -/
def bell (W : Raw) (U : V 4) (T : Fin 3 → V 4) (x y : Raw) : Mat 3 3 :=
  of fun i j => mdot ((strike U (T i) x.r).act y.I.n) (W.cof *ᵥ T j)

lemma bell_smul (r : ℝ) (W : Raw) (U : V 4) (T : Fin 3 → V 4) (x y : Raw) :
    r • bell W U T x y = bell W (r • U) T x y :=
  ((show IsLinearMap ℝ (fun v => bell W v T x y) by poly_fam).map_smul r U).symm

/-- The two algebraic operators that go into listening; linear and quadratic. -/
def coil (σ : ℝ) (J : Mat 4 4) : Raw →L[ℝ] Ear :=
  (IsLinearMap.mk' (fun x : Raw => ((σ • (pullRawAt J x).conn, 0) : Ear)) (by poly_fam)).toContinuousLinearMap

def cone (W : Raw) (U : V 4) (T : Fin 3 → V 4) : Raw →L[ℝ] Raw →L[ℝ] Ear :=
  bi (fun x y => (0, bell W U T x y)) (fun _ => by poly_fam) (fun _ => by poly_fam)

lemma coil_apply (σ J x) :
    coil σ J x = (σ • (pullRawAt J x).conn, 0) := rfl

lemma cone_apply (W U T x y) :
    cone W U T x y = (0, bell W U T x y) := rfl

lemma coil_congr (σ J) {x y : Raw} (e : x.A = y.A) : coil σ J x = coil σ J y := by
  rw [coil_apply, coil_apply]
  have c : (pullRawAt J x).conn = (pullRawAt J y).conn :=
    congrArg (fun a => fun i => (pull₁ J a i).mat) e
  rw [c]

lemma cone_congr (W U T) {x y x' y' : Raw} (e : x.r = x'.r) (f : y.I = y'.I) :
    cone W U T x y = cone W U T x' y' := by
  rw [cone_apply, cone_apply, bell, bell, e, f]

lemma coil_radiation (σ J x) : coil σ J (radiation x) = 0 := by
  exact (coil_congr σ J (x := radiation x) (y := 0) rfl).trans (map_zero _)

lemma cone_left (W U T x y) :
    cone W U T (radiation x) y = cone W U T x y := cone_congr _ _ _ rfl rfl

lemma cone_right (W U T x y) :
    cone W U T x (radiation y) = 0 :=
  (cone_congr W U T (y := radiation y) (y' := 0) rfl rfl).trans (map_zero (cone W U T x))

lemma coil_cd : ContDiff ℝ ∞ (fun p : ℝ × Mat 4 4 => coil p.1 p.2) := by
  refine contDiff_clm_apply_iff.mpr fun x => ?_
  simp only [coil_apply]
  poly_fam

lemma cone_cd :
    ContDiff ℝ ∞ (fun p : Raw × V 4 × (Fin 3 → V 4) => cone p.1 p.2.1 p.2.2) := by
  refine contDiff_clm_apply_iff.mpr fun x => contDiff_clm_apply_iff.mpr fun y => ?_
  simp only [cone_apply]
  poly_fam

def gain (A : Raw →L[ℝ] Ear) (B : Raw →L[ℝ] Raw →L[ℝ] Ear) (w : Raw) :
    Raw →L[ℝ] Ear := A + B w + B.flip w

lemma gain_eq (A B w x) :
    A x + B x x - (A w + B w w) =
      gain A B w (x - w) + B (x - w) (x - w) := by
  simp only [gain, _root_.add_apply, ContinuousLinearMap.flip_apply,
    map_sub, _root_.sub_apply]
  abel

lemma gain_radiation (σ J W U T x) :
    gain (coil σ J) (cone W U T) W (radiation x) = (0, bell W U T x W) := by
  rw [gain, _root_.add_apply, _root_.add_apply, coil_radiation, cone_right,
    zero_add, zero_add, ContinuousLinearMap.flip_apply, cone_left, cone_apply]

lemma gain_cd :
    ContDiff ℝ ∞ (fun p : (Raw →L[ℝ] Ear) × (Raw →L[ℝ] Raw →L[ℝ] Ear) × Raw =>
      gain p.1 p.2.1 p.2.2) := by
  refine (contDiff_fst.add (contDiff_snd.fst.clm_apply contDiff_snd.snd)).add ?_
  exact (((ContinuousLinearMap.flipₗᵢ ℝ Raw Raw Ear).contDiff).comp
    contDiff_snd.fst).clm_apply contDiff_snd.snd

/-! ## Generator geometry -/

abbrev tick (D : Deck) := D.sleeve.tick
def σ (D : Deck) (u : ℝ) := -(tick D u) ^ 2

variable {u : ℝ}

lemma tick' (h : D.sleeve.early ≤ u) :
    HasDerivAt (tick D) (σ D u) u := by
  have v := (((hasDerivAt_id' u).sub_const D.sleeve.early).add_const 1).inv (denom_pos h).ne'
  simpa only [σ, tick, Sleeve.tick, inv_pow, div_eq_mul_inv, neg_one_mul] using! v

lemma slot_cd (h : D.sleeve.early ≤ u) :
    ContDiffAt ℝ ∞ (σ D) u :=
  (((((contDiffAt_id.sub contDiffAt_const).add contDiffAt_const).inv (denom_pos h).ne').pow 2).neg)

lemma nonzero (h : rad θ = 1) : θ ≠ 0 := by rintro rfl; simp at h

lemma unit_dir (h : rad θ = 1) : dir θ = θ := by simp [dir, h]

lemma tx_zed (h : rad θ = 1) (u : ℝ) : zed (tx u θ) = 0 := by
  rw [Exit.zed, sp_tx, h, sub_self]

/-- Ready model with calibration hits, silent window and exact frame. -/
structure Tuned (D : Deck) (b : Pattern) (o : V 4) : Prop extends D.Ready b o where
  uncut {u : ℝ} {θ : V 3} : θ ≠ 0 → D.sleeve.early ≤ u → u < 6 * b.U →
    D.uncut ((D.line b).pos (tx (tick D u) θ)) = D.dock (tx u (dir θ))
  laws {c} : c ∈ (D.fleetModel b o).Face → (D.line b).Laws (D.pilot b) c 0
  quietWindow {c} : c ∈ (D.fleetModel b o).Face → 0 < c 0 →
    D.sleeve.ret (c 0) ∈ Ioo (4.8 * b.U) (6 * b.U) →
    (D.line b).P (D.pilot b) c = 0

lemma tune [HitsAPI] [FrameAPI] [Align.EndAPI] (h : D.Ready b o) : Tuned D b o where
  toReady := h
  uncut {u θ} hn he hu := by
    have k : D.sleeve.Active (D.pilot b) ∞ (tx (tick D u) θ) :=
      h.active (by rwa [sp_tx]) (tick_pos he)
        (by rw [tx_zero, ret_tick]; rlinear [he, hu, sleeve_bound D])
    rw [Deck.line, HitsAPI.pos k (by decide), h.setup.uncut_map,
      Sleeve.atScri, plot, tx_zero, sp_tx, ret_tick, add_zero, one_smul]
  laws hc := (FrameAPI.frame h.valid (by decide) _ hc).self_of_nhds
  quietWindow := h.silent

def path (D : Deck) (θ : V 3) (u : ℝ) := D.dock (tx u θ)
abbrev call (D : Deck) (θ : V 3) (u : ℝ) := tx (tick D u) θ

/-- At retarded time in the quiet window, unit angular input. -/
structure Now (D : Deck) (b : Pattern) (o : V 4) (θ : V 3) (u : ℝ) :
    Prop extends Tuned D b o where
  unit : rad θ = 1
  time : u ∈ Ioo (4.8 * b.U) (6 * b.U)

lemma Tuned.now (h : Tuned D b o) (r : rad θ = 1) (hu : u ∈ window b.U) :
    Now D b o θ u := ⟨h, r, by unfold window at hu; rlinear [hu, h.U_bound]⟩

namespace Now
variable (h : Now D b o θ u)
include h

lemma ne : θ ≠ 0 := nonzero h.unit

lemma nhd : ∀ᶠ u' in 𝓝 u, Now D b o θ u' :=
  mem_of_superset (isOpen_Ioo.mem_nhds h.time) <| fun _ t => ⟨h.toTuned, h.unit, t⟩

lemma after : D.sleeve.early < u := by rlinear [h.time, h.U_bound, sleeve_bound D]

lemma pos : 0 < tick D u := tick_pos h.after.le

lemma nonzero_σ : σ D u ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ h.pos.ne')

lemma inlet : Inlet D b (tx u θ) :=
  h.inlet_scri (tx_zed h.unit u) ⟨lt_trans (by rlinear [sleeve_bound D]) h.after, h.time.2⟩

lemma slab_mem : path D θ u ∈ slab := sheltered_subset h.inlet.sheltered

lemma harbor : tx u θ ∈ harbor 2 := h.wide_harbor h.inlet

lemma ret : D.ret (path D θ u) = u := h.setup.ret_dock h.harbor

lemma phase : D.phase (path D θ u) = label u := h.setup.phase_dock h.harbor

lemma cd : ContDiffAt ℝ ∞ D.dock (tx u θ) := h.setup.cd_dock h.harbor

lemma call_face : call D θ u ∈ (D.fleetModel b o).Face :=
  h.face_tx h.ne ⟨h.pos.le, tick_le h.after.le⟩

lemma reach : D.uncut ((D.line b).pos (call D θ u)) = path D θ u :=
  (h.uncut h.ne h.after.le h.time.2).trans (by rw [unit_dir h.unit]; rfl)

lemma lace : DifferentiableAt ℝ (D.line b).pos (call D θ u) :=
  (h.face_cd h.call_face).differentiableAt (by simp)

lemma through : DifferentiableAt ℝ (D.uncut ∘ (D.line b).pos) (call D θ u) :=
  (h.setup.cd_uncut.differentiable (by simp) _).comp _ h.lace

lemma time_pd :
    σ D u • pd 0 (D.uncut ∘ (D.line b).pos) (call D θ u) = pd 0 D.dock (tx u θ) := by
  have l : HasDerivAt (call D θ) (σ D u • Pi.single 0 1) u := by
    rw [← tx_single_zero, ← tx_smul, mul_one, smul_zero]
    exact (tick' h.after.le).tx (hasDerivAt_const ..)
  have r : HasDerivAt (fun u => tx u θ) (Pi.single 0 1) u := by
    rw [← tx_single_zero]
    exact (hasDerivAt_id' _).tx (hasDerivAt_const ..)
  have L := h.through.hasFDerivAt.comp_hasDerivAt _ l
  rw [map_smul] at L
  have R := (h.cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ r
  exact L.unique (R.congr_of_eventuallyEq (h.nhd.mono fun _ t => t.reach))

lemma ang_pd (i : Fin 3) :
    pd i.succ (D.uncut ∘ (D.line b).pos) (call D θ u) =
      fderiv ℝ D.dock (tx u θ) (tx 0 (angular θ i)) := by
  have e : ((D.uncut ∘ (D.line b).pos) ∘ fun y => tx (tick D u) (id y)) =ᶠ[𝓝 θ]
      (D.dock ∘ fun y => tx u (dir y)) :=
    mem_of_superset (isOpen_ne.mem_nhds h.ne) fun _ hy => h.uncut hy h.after.le h.time.2
  have ct (t : ℝ) : DifferentiableAt ℝ (fun _ => t) θ := differentiableAt_const _
  have cd' : DifferentiableAt ℝ D.dock (tx u (dir θ)) :=
    by rw [unit_dir h.unit]; exact h.cd.differentiableAt (by simp)
  have da : pd i dir θ = angular θ i := by
    rw [pd, fderiv_dir h.ne, h.unit, unit_dir h.unit, dotProduct_single,
      inv_one, one_smul, mul_one]; rfl
  have q : pd i _ θ = _ := e.pd_eq
  rw [pd_comp (f := fun y => tx (tick D u) (id y)) h.through ((ct _).tx differentiableAt_id),
    pd_comp (f := fun y => tx u (dir y)) cd' ((ct _).tx (differentiableAt_dir h.ne)),
    pd_tx (ct _) differentiableAt_id, pd_tx (ct _) (differentiableAt_dir h.ne),
    da, pd_id, pd_const, pd_const, tx_single_succ, unit_dir h.unit] at q
  exact q

lemma term (i) :
    pd i (D.uncut ∘ (D.line b).pos) (call D θ u) =
      jacmat D.uncut ((D.line b).pos (call D θ u)) *ᵥ pd i (D.line b).pos (call D θ u) := by
  rw [pd_comp (h.setup.cd_uncut.differentiable (by simp) _) h.lace, jacmat_mulVec]

end Now

/-! ## Listening coefficients -/

variable (D b θ u)

def weight := b.W (path D θ u)
def row := pd 0 D.dock (tx u θ)
def col (i : Fin 3) := fderiv ℝ D.dock (tx u θ) (tx 0 (angular θ i))

def mono : Raw →L[ℝ] Ear :=
  coil (σ D u) (jacmat D.uncut (D.recut (path D θ u)))

def pair : Raw →L[ℝ] Raw →L[ℝ] Ear :=
  cone (weight D b θ u) (row D θ u) (col D θ u)

def pickup : Raw →L[ℝ] Ear :=
  gain (mono D θ u) (pair D b θ u) (weight D b θ u)

lemma pickup_radiation (y : V 4 → Raw) :
    pickup D b θ u (radiation (y (path D θ u))) = (0, band D b u θ y) :=
  gain_radiation ..

abbrev Glides {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 3 → ℝ → E) := ContDiffAt ℝ ∞ (fun p => f p.1 p.2) (θ, u)

variable {D b θ u}

lemma Glides.span {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 3 → ℝ → E} (h : Glides θ u f) : ContDiffAt ℝ ∞ (f θ) u :=
  h.comp u (contDiffAt_const.prodMk contDiffAt_id)

lemma tap : Glides θ u (fun θ u => tx u θ) :=
  contDiffAt_snd.tx contDiffAt_fst

section

variable {E F G H K : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  {x : E} {f : E → F} {g : E → G} {h : E → H}

lemma pipe {p : F → G} (a : ContDiffAt ℝ ∞ f x) (t : ContDiffAt ℝ ∞ p (f x)) :
    ContDiffAt ℝ ∞ (fun y => p (f y)) x :=
  t.comp _ a

lemma pipe₂ (p : F → G → H) (t : ContDiff ℝ ∞ (fun z : F × G => p z.1 z.2))
    (a : ContDiffAt ℝ ∞ f x) (b : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => p (f y) (g y)) x :=
  t.contDiffAt.comp _ (a.prodMk b)

lemma pipe₃ (p : F → G → H → K) (t : ContDiff ℝ ∞ (fun z : F × G × H => p z.1 z.2.1 z.2.2))
    (a : ContDiffAt ℝ ∞ f x) (b : ContDiffAt ℝ ∞ g x)
    (c : ContDiffAt ℝ ∞ h x) :
    ContDiffAt ℝ ∞ (fun y => p (f y) (g y) (h y)) x :=
  t.contDiffAt.comp _ (a.prodMk (b.prodMk c))

end

namespace Now
variable (h : Now D b o θ u)
include h

lemma path_cd : Glides θ u (path D) :=
  pipe (tap (θ := θ) (u := u)) h.cd

lemma row_cd : Glides θ u (row D) :=
  pipe (tap (θ := θ) (u := u)) (h.cd.pd 0 (by simp))

lemma col_cd : Glides θ u (col D) := by
  refine contDiffAt_pi.mpr fun i => ?_
  have da := pipe (tap (θ := θ) (u := u)) (h.cd.fderiv_right (by simp))
  have ang : ContDiffAt ℝ ∞ (fun p : V 3 × ℝ => angular p.1 i) (θ, u) :=
    contDiffAt_const.sub ((pipe contDiffAt_fst (contDiffAt_apply ℝ ℝ i _)).smul contDiffAt_fst)
  exact da.clm_apply (contDiffAt_const.tx ang)

lemma weight_cd : Glides θ u (weight D b) :=
  pipe h.path_cd (h.basic.solves.self_of_nhdsSet _ h.slab_mem).cd

lemma mono_cd : Glides θ u (mono D) := by
  have sd : Glides θ u (fun _ => σ D) := pipe contDiffAt_snd (slot_cd h.after.le)
  exact pipe₂ coil coil_cd sd
    (pipe (pipe h.path_cd h.setup.cd_recut.contDiffAt)
      (h.setup.cd_uncut.contDiffAt.jacmat (by simp)))

lemma pair_cd : Glides θ u (pair D b) :=
  pipe₃ cone cone_cd h.weight_cd h.row_cd h.col_cd

lemma pickup_cd : Glides θ u (pickup D b) :=
  pipe₃ gain gain_cd h.mono_cd h.pair_cd h.weight_cd

end Now

/-! ## Actual reading -/

abbrev box (D : Deck) (y : V 4 → Raw) := D.pitch y y

/-- Field smooth on slab; Sound exact rig in recut coordinates. -/
structure Fresh (D : Deck) (y : V 4 → Raw) : Prop where
  cd {x} : x ∈ slab → ContDiffAt ℝ ∞ y x
  solid {p} : D.uncut p ∈ slab → Solid (box D y) p

lemma Tuned.weight_fresh (h : Tuned D b o) : Fresh D b.W :=
  ⟨fun m => (h.basic.solves.self_of_nhdsSet _ m).cd, h.here⟩

def volume (D : Deck) (b : Pattern) (θ : V 3) (y : V 4 → Raw) (s : ℝ) : Ear :=
  let a := D.line b
  let c := tx s θ
  let p := a.pos c
  let g := box D y
  (g.A p, Signal.read a (D.pilot b) c (Cartan.F g.A p))

lemma bell_pull (J : Mat 4 4) (W : Raw) (U : V 4) (T : Fin 3 → V 4) (x y : Raw) :
    bell (pullRawAt J W) U T (pullRawAt J x) (pullRawAt J y) =
      bell W (J *ᵥ U) (fun i => J *ᵥ T i) x y := by
  ext i j
  rw [bell, bell, of_apply, of_apply, pullRawAt_cof, mulVec_mulVec]
  change mdot ((strike U (T i) (pull₂ J x.r)).act y.I.n) _ = _
  rw [strike_pull]

def watt (D : Deck) (b : Pattern) (θ : V 3) (u : ℝ) (x : Raw) : Ear :=
  mono D θ u x + pair D b θ u x x

variable {y : V 4 → Raw}

namespace Now
variable (h : Now D b o θ u) (g : Fresh D y)
include h

lemma raw_at (y) :
    (box D y).raw ((D.line b).pos (call D θ u)) =
      pullRawAt (jacmat D.uncut ((D.line b).pos (call D θ u))) (y (path D θ u)) := by
  rw [←h.reach]; rfl

lemma bell_at (w : Raw) :
    Signal.read (D.line b) (D.pilot b) (call D θ u) (head w) =
      bell ((box D b.W).raw ((D.line b).pos (call D θ u)))
        (pd 0 (D.line b).pos (call D θ u))
        (fun i => pd i.succ (D.line b).pos (call D θ u)) w w := by
  have margin := (h.coast.margin h.call_face).self_of_nhds
  ext i j
  exact read_head (h.laws h.call_face) margin.lam
    (margin.cd.snd.fst.differentiableAt (by simp)) w i j

include g

lemma hear_curvature :
    σ D u • (volume D b θ y (tick D u)).2 =
      bell (weight D b θ u) (row D θ u) (col D θ u) (y (path D θ u)) (y (path D θ u)) := by
  change σ D u • Signal.read _ _ (call D θ u)
    (Cartan.F (box D y).A ((D.line b).pos (call D θ u))) = _
  rw [head_eq (g.solid (by rw [h.reach]; exact h.slab_mem)).toExact,
    h.bell_at, h.raw_at, h.raw_at, bell_pull, bell_smul]
  simp only [← h.term, h.time_pd, h.ang_pd]
  rfl

lemma hear :
    σ D u • volume D b θ y (tick D u) = watt D b θ u (y (path D θ u)) := by
  rw [watt, Telegraph.mono, pair, coil_apply, cone_apply]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, add_zero]
    change σ D u • ((box D y).raw ((D.line b).pos (call D θ u))).conn = _
    have p : D.recut (path D θ u) = (D.line b).pos (call D θ u) := by
      rw [← h.reach, h.setup.recut_uncut]
    rw [h.raw_at, p]
  · rw [Prod.snd_add, zero_add]
    exact h.hear_curvature g

lemma value_cd : ContDiffAt ℝ ∞ (fun t => watt D b θ t (y (path D θ t))) u := by
  have ycd := pipe h.path_cd.span (g.cd h.slab_mem)
  exact (h.mono_cd.span.clm_apply ycd).add ((h.pair_cd.span.clm_apply ycd).clm_apply ycd)

lemma through_cd :
    ContDiffAt ℝ ∞ (volume D b θ y ∘ tick D) u :=
  (((slot_cd h.after.le).inv h.nonzero_σ).smul (h.value_cd g)).congr_of_eventuallyEq <|
    h.nhd.mono fun _ k => (eq_inv_smul_iff₀ k.nonzero_σ).mpr (k.hear g)

omit g in
lemma undo {E : Type} [TopologicalSpace E] {f : ℝ → E}
    (k : ContinuousAt (f ∘ tick D) u) : ContinuousAt f (tick D u) := by
  have c : ContinuousAt D.sleeve.ret (tick D u) :=
    continuousAt_const.add (continuousAt_id.inv₀ h.pos.ne')
  exact (k.comp_of_eq c (ret_tick D u)).congr <|
    .of_forall fun s => congrArg f (tick_ret D s)

lemma at_tick : ContinuousAt (volume D b θ y) (tick D u) := h.undo (h.through_cd g).continuousAt

end Now

/-! ## Window times -/

abbrev start (b : Pattern) := 4.85 * b.U
abbrev stop (b : Pattern) := 5.8 * b.U
abbrev high (D : Deck) (b : Pattern) := tick D (start b)
abbrev low (D : Deck) (b : Pattern) := tick D (stop b)

def hearings (D : Deck) (b : Pattern) :=
  Ioo (tick D (6 * b.U)) (tick D (4.8 * b.U))

namespace Tuned

variable (h : Tuned D b o) {s : ℝ}
include h

lemma order :
    D.sleeve.early < 4.8 * b.U ∧ 4.8 * b.U < start b ∧
      start b < stop b ∧ stop b < 6 * b.U := by
  unfold start stop; rlinear [h.U_bound, sleeve_bound D]

lemma begin : start b ∈ window b.U :=
  left_mem_Icc.mpr h.order.2.2.1.le

lemma last : stop b ∈ window b.U :=
  right_mem_Icc.mpr h.order.2.2.1.le

lemma ticks :
    0 < tick D (6 * b.U) ∧ tick D (6 * b.U) < low D b ∧ low D b < high D b ∧
      high D b < tick D (4.8 * b.U) ∧ tick D (4.8 * b.U) < 1 := by
  rw [← tick_early D]
  refine ⟨tick_pos ?_, tick_anti D ?_ ?_ ?_, tick_anti D ?_ ?_ ?_,
    tick_anti D ?_ ?_ ?_, tick_anti D ?_ ?_ ?_⟩ <;> rlinear [h.order]

lemma cuts : 0 < low D b ∧ low D b < high D b ∧ high D b < 1 := by rlinear [h.ticks]

lemma hear_high : high D b ∈ hearings D b := by unfold hearings; rlinear [h.ticks]

lemma window_after (hu : u ∈ window b.U) : D.sleeve.early < u := by
  change u ∈ Icc (start b) (stop b) at hu; rlinear [h.order, hu]

lemma ret_window (hs : s ∈ Icc (low D b) (high D b)) :
    D.sleeve.ret s ∈ window b.U := by
  change D.sleeve.ret s ∈ Icc (start b) (stop b)
  rw [← ret_tick D (start b), ← ret_tick D (stop b)]
  have m : 0 < s := h.cuts.1.trans_le hs.1
  exact ⟨(ret_anti D).antitoneOn m (m.trans_le hs.2) hs.2,
    (ret_anti D).antitoneOn h.cuts.1 m hs.1⟩

lemma ret_hear (hs : s ∈ hearings D b) (r : rad θ = 1) :
    Now D b o θ (D.sleeve.ret s) := by
  refine ⟨h, r, ?_⟩
  rw [← ret_tick D (4.8 * b.U), ← ret_tick D (6 * b.U)]
  have m : 0 < s := h.ticks.1.trans hs.1
  exact ⟨ret_anti D m (m.trans hs.2) hs.2, ret_anti D h.ticks.1 m hs.1⟩

end Tuned

lemma Now.hearings (h : Now D b o θ u) : tick D u ∈ hearings D b :=
  ⟨tick_anti D h.after.le (h.after.trans h.time.2).le h.time.2,
    tick_anti D h.order.1.le h.after.le h.time.1⟩

/-! ## The primitive and fluence -/

def drop (D : Deck) (b : Pattern) (θ : V 3) (y : V 4 → Raw) (s : ℝ) :=
  volume D b θ y s - volume D b θ b.W s

def tally (D : Deck) (b : Pattern) (θ : V 3) (y : V 4 → Raw) (s : ℝ) : Ear :=
  (∫ t in high D b..s, (drop D b θ y t).1,
   ∫ t in high D b..s, (drop D b θ y t).2)

def light (D : Deck) (b : Pattern) (θ : V 3) (y : V 4 → Raw) (u : ℝ) :=
  fluence (fun t => (tally D b θ y t).2) (tick D u) (high D b)

def changeAt (D : Deck) (b : Pattern) (θ : V 3) (y : V 4 → Raw) (u : ℝ) :=
  y (path D θ u) - b.W (path D θ u)

lemma tally_fst (o : V 4) (s : ℝ) :
    (tally D b θ y s).1 =
    ∫ t in high D b..s,
      (box D y).A ((D.fleetModel b o).line.pos (tx t θ)) -
      (D.fleetModel b o).f.A ((D.fleetModel b o).line.pos (tx t θ)) := rfl

lemma tally_snd (o : V 4) (s : ℝ) :
    (tally D b θ y s).2 = beat (D.fleetModel b o) (box D y) (high D b) θ s :=
  intervalIntegral.integral_congr fun _ _ => (read_sub _ _ _ _ _).symm

lemma tally_start : tally D b θ y (tick D (start b)) = 0 := by
  simp only [tally, high, intervalIntegral.integral_same]
  rfl

lemma light_stop (o : V 4) :
    light D b θ y (stop b) =
    fluence (beat (D.fleetModel b o) (box D y) (high D b) θ) (low D b) (high D b) := by
  unfold light
  simp_rw [tally_snd o]

lemma light_start : light D b θ y (start b) = 0 := intervalIntegral.integral_same

lemma flux_cd : ContDiff ℝ ∞ fluxSq := by poly_fam

lemma rightFTC {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (h : Now D b o θ u)
    (g : ∀ t, Now D b o θ t → ContinuousAt f (tick D t)) :
    HasDerivAt (fun z => ∫ s in high D b..z, f s) (f (tick D u)) (tick D u) := by
  have c : ContinuousOn f (hearings D b) := fun z m =>
    (tick_ret D z ▸ g _ (h.ret_hear m h.unit) : ContinuousAt f z).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    (c.mono (ordConnected_Ioo.uIcc_subset h.hear_high h.hearings)).intervalIntegrable
    (c.stronglyMeasurableAtFilter isOpen_Ioo _ h.hearings) (g _ h)

namespace Now

variable (h : Now D b o θ u) (g : Fresh D y)
include h g

lemma drop_cont : ContinuousAt (drop D b θ y) (tick D u) :=
  (h.at_tick g).sub (h.at_tick h.weight_fresh)

lemma tally_slope :
    HasDerivAt (tally D b θ y) (drop D b θ y (tick D u)) (tick D u) :=
  (rightFTC h (fun _ k => (k.drop_cont g).fst)).prodMk
    (rightFTC h (fun _ k => (k.drop_cont g).snd))

lemma tally' :
    HasDerivAt (fun t => tally D b θ y (tick D t))
      (pickup D b θ u (changeAt D b θ y u) +
       pair D b θ u (changeAt D b θ y u) (changeAt D b θ y u)) u := by
  have p := (h.tally_slope g).scomp _ (tick' h.after.le)
  rw [drop, smul_sub, h.hear g, h.hear h.weight_fresh, watt, watt, gain_eq] at p
  exact p

lemma light' :
    HasDerivAt (light D b θ y) (4 * fluxSq (tally D b θ y (tick D u)).2) u := by
  let f (s : ℝ) := 4 * fluxSq (tally D b θ y s).2 / s ^ 2
  have p := rightFTC (f := f) h fun t k =>
    (continuousAt_const.mul
      (flux_cd.continuous.continuousAt.comp (k.tally_slope g).continuousAt.snd)).div
        (continuousAt_id.pow ..) (pow_ne_zero _ k.pos.ne')
  have q := (p.comp _ (tick' h.after.le)).neg
  have step : -(f (tick D u) * σ D u) = 4 * fluxSq (tally D b θ y (tick D u)).2 := by
    dsimp [f, σ]
    rw [mul_neg, neg_neg, div_mul_cancel₀ _ (pow_ne_zero _ h.pos.ne')]
  rw [step] at q
  exact q.congr_of_eventuallyEq (.of_forall fun _ => intervalIntegral.integral_symm ..)

end Now

/-! ## Doubling the carrier -/

/-- Polarize squared flux. -/
def square : Ear →L[ℝ] Ear →L[ℝ] ℝ :=
  bi (fun x y => ∑ i, ∑ j, x.2 i j * y.2 i j)
    (fun _ => by poly_fam) (fun _ => by poly_fam)

lemma square_self (x : Ear) : fluxSq x.2 = square x x := by
  simp only [fluxSq, pow_two]; rfl

def mean (x y : Ear) := square x x + square y y

def blue (x y : Ear) := square y y - square x x

def red (x y : Ear) := -(square x y + square y x)

lemma double (r t : ℝ) (x y : Ear) :
    4 * square (r • quarter t x y) (r • quarter t x y) =
      (2 * r ^ 2) * (mean x y + crest (2 * t) (blue x y) (red x y)) := by
  simp only [quarter, crest, mean, blue, red, map_smul, map_sub, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul, Real.cos_two_mul', Real.sin_two_mul]
  linear_combination 2 * r ^ 2 * (square x x + square y y) * (Real.sin_sq_add_cos_sq t)

lemma crest_sub (t : ℝ) (x y x' y' : ℝ) :
    crest t (x - x') (y - y') = crest t x y - crest t x' y' := by
  rw [crest, crest, crest, smul_sub, smul_sub]; abel

def strength (l a : ℝ) := 2 * (a * l) ^ 2

end

open scoped Ultra.Grow

open Set Filter Matrix Ultra CEFE Wave.WStable Years Probe Exit Exit.Signal Deck Deck.SetUp
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section

variable {k : Budget} {s t : ℝ} {l a : Hy ℝ}

lemma Envelope.sub {f g : Hy (ℝ → ℝ)} (h : Envelope k s t f) (j : Envelope k s t g) :
    Envelope k s t (f - g) :=
  fun _ m => (h _ m).sub (j _ m)

lemma Envelope.sq {f g : Hy (ℝ → Ear)} (h : Envelope k s t f) (j : Envelope k s t g) :
    Envelope k s t (fun u => square (f u) (g u)) := by
  intro u m
  simpa only [one_mul] using ((h _ m).map square).clm_apply (j _ m)

variable {Y : Hy (Bool → ℝ → Ear)} {f : Hy (ℝ → Ear)} {u : Hy ℝ}

namespace Reception

variable (h : Reception s t l a Y f)
include h

lemma blue_envelope :
    Envelope (blur l) s t (fun z => blue (Y false z) (Y true z)) :=
  ((h.envelope true).sq (h.envelope true)).sub ((h.envelope false).sq (h.envelope false))

lemma red_envelope :
    Envelope (blur l) s t (fun z => red (Y false z) (Y true z)) :=
  fun _ m =>
    (((h.envelope false).sq (h.envelope true) _ m).add
      ((h.envelope true).sq (h.envelope false) _ m)).neg

omit h in def wave (l a : ℝ) (Y : Bool → ℝ → Ear) (u : ℝ) :=
  (a * l) • quarter (u / l) (Y false u) (Y true u)

lemma wave_size (m : Ev (u ∈ Icc s t)) :
    Size (blur l) (a * l) (wave l a Y u) := by
  simpa only [mul_one, wave] using (wave_cost (u / l)
    ((h.envelope false).size m) ((h.envelope true).size m)).2.scale (.refl (a * l))

lemma size (e : √l ≲[blur l] 1) (m : Ev (u ∈ Icc s t)) :
    Size (blur l) (a * l) (f u) := by
  have g : Size (blur l) (a * l) (f u - wave l a Y u) :=
    (h.expansion _ m).mono (by ugrow [e])
  exact (g.add (h.wave_size m)).eq (sub_add_cancel ..).symm

lemma square_gap (e : √l ≲[blur l] 1) (m : Ev (u ∈ Icc s t)) :
    Size (blur l) (strength l a * √l)
      (square (f u) (f u) - square (wave l a Y u) (wave l a Y u)) := by
  have g : Size (blur l) (a * l*√l) (f u - wave l a Y u) := h.expansion _ m
  have j := (g.map square).app (h.size e m)
  have k := ((h.wave_size m).map square).app g
  refine ((j.mono ?_).add (k.mono ?_)).eq ?_
  · unfold strength; ugrow []
  · unfold strength; ugrow []
  · intro
    rw [map_sub, _root_.sub_apply, map_sub, sub_add_sub_cancel]

omit h in def doubled (l u : ℝ) (Y : Bool → ℝ → Ear) :=
  mean (Y false u) (Y true u) +
    crest (u / (l / 2)) (blue (Y false u) (Y true u)) (red (Y false u) (Y true u))

lemma noise (e : √l ≲[blur l] 1) (m : Ev (u ∈ Icc s t)) :
    Size (blur l) (strength l a * √l)
      (4 * fluxSq (f u).2 - strength l a * doubled l u Y) := by
  have four : 4 ≲[blur l] 1 := by ugrow []
  refine ((h.square_gap e m).coeff four).eq ?_
  intro
  rw [square_self, smul_eq_mul, mul_sub, wave, double, strength, doubled,
    show u / (l / 2) = 2 * (u / l) by ring]

end Reception

open Reception

variable {Z : Hy (Bool → ℝ → Ear)} {g : Hy (ℝ → Ear)}

/-- The two inputs are opposite generators; desired mean given as
a compact profile times a test on angles. -/
lemma two_channels {A : Hy (ℝ → ℝ)} (hl : Ev (0 < l)) (hs : l ≲ 1)
    (h : Reception s t l a Y f) (j : Reception s t l a Z g)
    (means : ∀ u : Hy ℝ, Ev (u ∈ Icc s t) →
      mean (Y false u) (Y true u) - mean (Z false u) (Z true u) - A u ≲ √l)
    {lamp : Hy (ℝ → ℝ)}
    (dark : Ev (lamp s = 0))
    (glow : Ev (∀ z ∈ Icc s t, HasDerivAt lamp
      (4 * fluxSq (f z).2 - 4 * fluxSq (g z).2 - strength l a * A z) z))
    (order : s ≤ t) :
    lamp t ≲[blur l] strength l a * √l := by
  have e : √l ≲[blur l] 1 := by ugrow [hl, hs]
  have c : Carrier (blur l) s t (strength l a * √l) (l / 2) (strength l a)
      (fun z => blue (Y false z) (Y true z) - blue (Z false z) (Z true z))
      (fun z => red (Y false z) (Y true z) - red (Z false z) (Z true z)) lamp := by
    refine ⟨hl.mono fun h => (half_pos h).ne', h.blue_envelope.sub j.blue_envelope,
      h.red_envelope.sub j.red_envelope, ?_⟩
    intro z m
    constructor
    · filter_upwards [glow, m] with _ p r using (p z r).differentiableAt
    · have p := (h.noise e m).sub (j.noise e m)
      have q := (size_real.mpr ((Budget.bound_base.mpr (means _ m)).mono (Budget.base_le (blur l)))).scale
        (.refl (strength l a))
      refine (p.add q).congr ?_
      filter_upwards [glow, m] with _ p r
      rw [(p z r).deriv, crest_sub, doubled, doubled, smul_eq_mul, smul_eq_mul]
      ring
  have r := c.bound (by ugrow [hl, hs]) (u := t) (.of_forall ⟨order, le_rfl⟩)
  exact size_real.mp (r.congr <| dark.mono fun e => by rw [e, sub_zero])

end

/-! ## Reception of the probe -/

variable {D : Deck} {b : Pattern} {o : V 4}

lemma Tuned.envelope {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : Budget} (h : Tuned D b o)
    (f : V 3 → ℝ → E) (hf : ∀ {θ u}, Now D b o θ u → Glides θ u f)
    {θ : Hy (V 3)} (r : Ev (rad θ = 1)) :
    Envelope k (start b) (stop b) (f θ) := by
  intro u m
  have e : AllJetAt k 1 id θ := .of_compact (isCompact_rad_eq 1) (fun _ _ => contDiffAt_id) r
  have p : AllJetAt k 1 id u := .of_compact isCompact_Icc (fun _ _ => contDiffAt_id) m
  have t : AllJetAt k 1 (fun z => (θ, z)) u := (AllJetAt.const e.val).prodMk p
  have g : AllJetAt k 1 (fun q : V 3 × ℝ => f q.1 q.2) (θ, u) :=
    .of_compact ((isCompact_rad_eq 1).prod isCompact_Icc)
      (fun _ h' => hf (h.now h'.1 h'.2)) (by filter_upwards [r, m] using fun _ => And.intro)
  exact t.comp_left (g := fun q => f q.1 q.2) g

lemma Tuned.off_start (h : Tuned D b o) {θ} (r : rad θ = 1) :
    ¬ Probe.gate D b.U (path D θ (start b)) := by
  intro a
  have e := a.1.1
  rw [(h.now r h.begin).phase] at e
  apply not_lt_of_ge e
  unfold start
  apply SetUp.label_mono <;> rlinear [h.U_bound]

def mains (a : ℝ) := a ^ (0.8 : ℝ)
def buzz (l a : ℝ) := a * l ^ (0.9 : ℝ)
def tolerance (l a : ℝ) := a * l ^ (1.4 : ℝ)

def accum (b : Pattern) (g : ℝ → ℝ) (u : ℝ) :=
  ∫ z in start b..u, g z

/-- Strength of the odd *difference* in the fluence. -/
def marker (b : Pattern) (g : ℝ → ℝ) (l a : ℝ) :=
  strength l a * accum b g (stop b)

variable [Dial]

def tone (D : Deck) (b : Pattern) (w : Probe.Packet) (p : Param) (θ : V 3) (i : Bool) (u : ℝ) :
    Ear := (0, band D b u θ (Telegraph.cap w p i))

lemma tone_mean (w : Probe.Packet) (p : Param) (θ : V 3) (u : ℝ) :
    mean (tone D b w p θ false u) (tone D b w p θ true u) = w.signal D b p u θ := by
  rw [mean, ← square_self, ← square_self]
  rfl

variable [Request] [Design] [Scene] [Paint]

/-- A broadcast above a tuned model, with freshness (including sound slicing)
of each probe member after recut. -/
structure Station (D : Deck) (b : Pattern) (o : V 4)
    (l a : Hy ℝ) (g : ℝ → ℝ) (w : Hy Probe.Packet) (y : Hy Probe.Family) :
    Prop extends Broadcast D b l a g w y where
  tuning : Tuned D b o
  fresh : Ev (∀ p, Fresh D (y p))

namespace Station

variable {l a : Hy ℝ} {g : ℝ → ℝ} {w : Hy Probe.Packet} {y : Hy Probe.Family}
    (h : Station D b o l a g w y) {θ : Hy (V 3)} {u : Hy ℝ}
include h

lemma rate :
    rate₁ a * rate₁ a ≲[blur l] rate₂ a := by
  unfold rate₁ rate₂
  ugrow [h.good.pos, h.good.weak.strict]

lemma root : √l ≲[blur l] 1 := by ugrow [h.good.pos, h.good.short.strict]

variable (p : Hy Param) (r : Ev (rad θ = 1))
include r

lemma now (m : Ev (u ∈ window b.U)) : Ev (Now D b o θ u) := by
  filter_upwards [r, m] with _ a c using h.tuning.now a c

lemma quadratic (m : Ev (u ∈ window b.U)) :
    Size (blur l) (rate₂ a) (pair D b θ u (changeAt D b θ (y p) u)
      (changeAt D b θ (y p) u)) := by
  have e : Size (blur l) (rate₁ a) (changeAt D b θ (y p) u) :=
    (h.cost p (path D θ u) ((h.now r m).mono (fun n => n.slab_mem))).val.mono
      (Budget.base_le _)
  exact ((e.clm ((h.tuning.envelope _ Now.pair_cd r).size m)).app e).mono h.rate

lemma picksUp :
    PicksUp D b.U b.W (y p) (start b) (stop b) l a (path D θ)
      (tally D b θ (y p) ∘ tick D) (pickup D b θ) where
  path := h.tuning.envelope _ Now.path_cd r
  gain := h.tuning.envelope _ Now.pickup_cd r
  whereAt := r.mono fun s _ m =>
    ⟨(h.tuning.now s m).slab_mem, (h.tuning.now s m).ret⟩
  start := r.mono fun s => ⟨h.tuning.off_start s, tally_start⟩
  listens u m := by
    constructor
    · filter_upwards [h.now r m, h.fresh] with _ n f using (n.tally' (f p)).differentiableAt
    · refine (h.quadratic p r m).congr ?_
      filter_upwards [h.now r m, h.fresh] with _ n f
      exact sub_eq_of_eq_add' (n.tally' (f p)).deriv

lemma reception :
    Reception (start b) (stop b) l a (tone D b w p θ) (tally D b θ (y p) ∘ tick D) := by
  have k := h.receive (h.picksUp p r)
  simp only [pickup_radiation] at k
  exact k

variable {s : Hy ℝ}

lemma primitive (m : Ev (s ∈ Icc (low D b) (high D b))) :
    ‖(tally D b θ (y p) s).1‖ ≲ tolerance l a := by
  have e := (h.reception p r).expansion (D.sleeve.ret s)
    (m.mono (fun x => h.tuning.ret_window x))
  have g : Size (blur l) (a * l*√l) (tally D b θ (y p) s).1 := by
    refine (e.map (ContinuousLinearMap.fst ..)).eq ?_
    intro
    simp only [Function.comp_apply, tick, tick_ret, quarter, tone,
      ContinuousLinearMap.coe_fst', Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero]
  unfold tolerance
  ugrow [g.bound, h.good.pos, weak_subpow h.good.pos.left h.good.short.strict]

lemma beats (m : Ev (s ∈ Icc (low D b) (high D b))) :
    ‖beat (D.fleetModel b o) (box D (y p)) (high D b) θ s‖ ≲ buzz l a := by
  have e := (h.reception p r).size (u := D.sleeve.ret s) h.root
    (m.mono (fun x => h.tuning.ret_window x))
  have g := (e.map (ContinuousLinearMap.snd ..)).bound
  simp only [Function.comp_apply, tick, tick_ret, ContinuousLinearMap.coe_snd', tally_snd o] at g
  unfold buzz
  ugrow [g, h.good.pos, weak_subpow h.good.pos.left h.good.short.strict]

lemma means (m : Ev (u ∈ window b.U)) :
    mean (tone D b w p θ false u) (tone D b w p θ true u) -
      mean (tone D b w p (-θ) false u) (tone D b w p (-θ) true u) -
      g u * Palette.mix palette p.val (θ 2 / belt) ≲ √l := by
  simp only [tone_mean]
  exact h.good.signal p θ u (by filter_upwards [r, m] using fun _ => And.intro)

/-- Odd contribution to packet fluence. -/
lemma lit :
    light D b θ (y p) (stop b) - light D b (-θ) (y p) (stop b) -
      marker b g l a * Palette.mix palette p.val (θ 2 / belt)
      ≲[blur l] strength l a * √l := by
  let C : Hy ℝ := Palette.mix palette p.val (θ 2 / belt)
  let lamp : Hy (ℝ → ℝ) := fun u =>
    light D b θ (y p) u - light D b (-θ) (y p) u -
      (strength l a * accum b g u) * C
  change lamp (stop b) ≲[_] _
  have r' : Ev (rad (-θ) = 1) := r.mono (fun k => by rwa [rad_neg])
  refine two_channels (A := fun u => g u * C) h.good.pos.left h.good.short.strict.bound
    (h.reception p r) (h.reception p r') (fun _ => h.means p r) ?_ ?_ h.tuning.begin.2
  · exact .of_forall (by intro; simp only [lamp, light_start, accum, intervalIntegral.integral_same,
      mul_zero, zero_mul, sub_zero])
  filter_upwards [h.fresh, r, r'] with _ fr t t'
  intro z m
  rw [← mul_assoc (strength l a)]
  exact (((h.tuning.now t m).light' (fr p)).sub
    ((h.tuning.now t' m).light' (fr p))).sub
      (((h.good.cont.integral_hasStrictDerivAt (start b) z).hasDerivAt.const_mul (strength l a)).mul_const C)

/-! ## Signal strengths and losses -/

omit r

lemma order_d : Budget.poly 0 d⁻¹ ≤ blur l := by
  rw [(huge_inverse h.good.pos.left h.good.short.strict).le_subpow_iff
    (Budget.poly_powers ..)]
  ugrow [h.good.pos, h.good.short]

lemma short : l ≺[blur l] 1 :=
  weak_subpow h.good.pos.left h.good.short.strict

lemma weaker : a ≺[blur l] l ^ 100 := by
  ugrow [h.good.pos, h.good.weak, (huge_inverse h.good.pos.left h.good.short.strict).same_poly,
    Budget.subpow_le_poly 0 l⁻¹]

lemma mains_small : mains a ≺ 1 := by unfold mains; ugrow [h.good.pos, h.good.weak.strict]

lemma rates : rate₁ a ≲ mains a ∧ rate₃ a ≲ mains a ^ 3 := by
  unfold rate₁ rate₃ mains
  constructor <;> ugrow [h.good.pos, h.good.weak.strict]

lemma positive : Ev (0 < mains a ∧ 0 < tolerance l a ∧ 0 < buzz l a) := by
  unfold mains tolerance buzz
  exact h.good.pos.mono fun ⟨hl, ha⟩ => by
    exact ⟨by positivity, by positivity, by positivity⟩

lemma marker_pos : Ev (0 < marker b g l a) := by
  have t : 0 < accum b g (stop b) := h.good.integral_pos
  unfold marker strength
  exact h.good.pos.mono fun ⟨hl, ha⟩ => by positivity

lemma marker_weak : marker b g l a ≺[Budget.poly 0 d⁻¹] 1 := by
  unfold marker strength
  ugrow [h.good.pos, h.good.short, h.good.weak.strict]

lemma marker_strength : 1 ≲[Budget.subpow 0 ADS.h⁻¹] marker b g l a := by
  have al : a ≲ l := by ugrow [h.weaker.strict, h.good.short.strict, h.good.pos]
  have t : 0 < accum b g (stop b) := h.good.integral_pos
  unfold marker strength
  ugrow [al, h.good.strength, h.good.pos, t]

lemma noise :
    (mains a) ^ 3 ≺[Budget.poly 0 d⁻¹] marker b g l a ∧
    buzz l a * tolerance l a ≺[Budget.poly 0 d⁻¹] marker b g l a := by
  unfold mains buzz tolerance marker strength
  have t : 0 < accum b g (stop b) := h.good.integral_pos
  constructor <;> ugrow [h.good.pos, h.weaker, h.short, h.order_d, t]

variable {z : Depth}

lemma sizes (hz : @Depth.h z = (fun [UIdx] => ADS.h)) :
    z.R⁻¹ ≲ (mains a) ^ 3 ∧ (mains a) ^ 2 ≲ tolerance l a ∧
    tolerance l a ≲ buzz l a ∧ buzz l a ≲ mains a := by
  unfold mains buzz tolerance
  have gap := z.gap
  rw [hz] at gap
  refine ⟨?_, ?_, ?_, ?_⟩
  · ugrow [gap, h.good.strength, Budget.subpow_le_poly 0 ADS.h⁻¹, h.good.pos, z.positive]
  all_goals ugrow [h.good.pos, h.weaker.strict, h.short.strict]

include r

/-- On the scale of powers of d. -/
lemma packet_light :
    light D b θ (y p) (stop b) - light D b (-θ) (y p) (stop b) -
      marker b g l a * Palette.mix palette p.val (θ 2 / belt)
      ≺[Budget.poly 0 d⁻¹] marker b g l a := by
  have t : 0 < accum b g (stop b) := h.good.integral_pos
  have e : strength l a * √l ≺[blur l] marker b g l a := by
    unfold marker strength
    ugrow [h.short, h.good.pos, t]
  ugrow [h.lit p r, e, h.order_d]

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Telegraph
