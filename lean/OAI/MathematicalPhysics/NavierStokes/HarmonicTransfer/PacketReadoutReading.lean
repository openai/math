module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderReconstruction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RestoringAngularDependence
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ferries
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TransportUniquenessOnStrip
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
import OAI.Combinatorics.Fin.SmallCardinal
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.Matrix

/-!
# Local packet reading and stability

* Braking: common stability argument for paths with good back labels,
  even approximate. Also used for the short-stage module
  (`ThroughLayer.ShortStageStability`).
* In the standalone cylinder, read a single strip in local coordinates.
  Stability at each virtual parameter from a back-label frame.
  Consequently quantitative positivity propagates from launch.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-!
## Braking through emission

Suppose a motion in cylinder coordinates is very close to a reference
motion with a good back frame (the "brake"). Then the flow in rail
coordinates is stable in the region where those velocities are related
by the change of coordinates. Indeed, we get almost-passive labels with
controlled Jacobians — enough to control variations along trajectories.

We allow arbitrary changes of coordinates of this kind (intertwining
transport, diagonal unit-norm spatial factors). For constructing the
toroidal layer, it's the mid-cylinder boost; for the standalone
cylinder there is no rail — it's the direct reading at frozen
virtual parameter (no velocity error).
-/

namespace HarmonicTransfer.Motion
open Set Function Analysis.AsymptoticField
open scoped FastPack Matrix Matrix.Norms.Elementwise Topology
set_option autoImplicit false

variable [Scale]

namespace Brake

@[expose] public section

theorem axis (j : Fin 3) : advanceDir j =
    (((((0, asymptoticUnitVec j 0), asymptoticUnitVec j 1), 0), 0), asymptoticUnitVec j 2) := by
  fin_cases j <;> rfl

abbrev price := Real.exp 1e32

/-- Intertwining rail drift `v` with cylinder motion `l`. -/
structure Links (l : Motion) (S : Set (𝓡 × AsymptoticVector3))
    (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (up : 𝓡 × AsymptoticVector3 → QSite) (factor : (𝓡 × AsymptoticVector3) → Fin 3 → 𝓡) : Prop where
  maps : MapsTo up S physQ.dom
  reg : RegularOn up S
  drives q : q ∈ S → HasRegularDerivAlongAt q (1, uncurry v q) up (direction l (up q))
  column q : q ∈ S → ∀ j, HasRegularDerivAlongAt q
    (0, asymptoticUnitVec j) up (factor q j • advanceDir j)
  unit q : q ∈ S → ∀ j, ‖factor q j‖ = 1
  u : star l.u = l.u
  v_real : star l.v = l.v
  w : star l.w = l.w

structure Good (l k : Motion) (g : Back) : Prop where
  ok : g.Good k
  real : star g = g
  bound : ‖g‖ ≤ Real.exp 1e31
  small : ‖l - k‖ ≤ Real.exp (-1e37)

end

/-! ### Estimates in profile coordinates -/

abbrev noise := Real.exp (-1e35)
abbrev loss := Real.exp 1e27

theorem pde_loss (j) (f : PhysQ) : ‖pde j f‖ ≤ loss * ‖f‖ := by
  let c := cpowN 1e27
  have small (i) : ‖c⁻¹ * asymptoticUnitVec j i‖ ≤ Real.exp (-1e27) :=
    um_mul_right (by tfast) ((norm_le_pi_norm _ _).trans_eq (norm_asymptoticUnitVec j))
  have horizontal : Real.exp (-1e27) ≤ ‖physK‖⁻¹ := by tfast
  have z : ‖c⁻¹ * 0‖ ≤ Real.exp (-1e27) := by rw [mul_zero]; tfast
  have y : Real.exp (-1e27) ≤ yBand.radius := by
    change _ ≤ Real.exp (-1e26)
    tfast
  have step : c⁻¹ • advanceDir j ∈ physQ.cap := by
    rw [axis]
    exact ⟨⟨⟨⟨⟨z.trans horizontal, (small 0).trans horizontal⟩, (small 1).trans horizontal⟩,
      z.trans horizontal⟩, z.trans y⟩, (small 2).trans y⟩
  rw [pde, show loss = ‖c‖ from (norm_cpowN _).symm]
  exact TrigonometricField.pd_bound_of_cap _ (cpowN_pos _).ne' step f

variable {l k : Motion} {g : Back}

def residual (l : Motion) (g : Back) : Arrow :=
  fun i => l.vel i + l.D (g.B i)

namespace Good

variable (h : Good l k g)
include h

theorem pd (i j) : ‖pde j (g.B i)‖ ≤ price :=
  (pde_loss _ _).trans ((mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm _ _).trans ((norm_fst_le g).trans h.bound)) (Real.exp_nonneg _)).trans
    (by tfast))

theorem jac (i j) : ‖g.jac i j‖ ≤ price := by
  rw [Back.jac, Matrix.add_apply]
  refine um_add ?_ (h.pd i j)
  rw [Matrix.one_apply]
  split
  · rw [norm_one]
    tfast
  · rw [norm_zero]
    tfast

theorem vel : ∀ i, ‖l.vel i - k.vel i‖ ≤ Real.exp (-1e37) :=
  let ⟨a, b⟩ := max_le_iff.mp h.small
  cases_fin_three (max_le_iff.mp a).1 (max_le_iff.mp a).2 (max_le_iff.mp b).1

theorem error (i j) : ‖pde j (residual l g i)‖ ≤ noise := by
  have e : residual l g i = l.vel i - k.vel i + (l.D (g.B i) - k.D (g.B i)) := by
    rw [residual, h.ok.offset]
    abel
  have b : ‖residual l g i‖ ≤ Real.exp (-1e36) := by
    rw [e, D_delta, along_sum]
    exact um_add ((h.vel i).trans (by tfast))
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _) fun m _ =>
        (norm_mul_le_of_le (h.vel m) (h.pd i m)).trans (by tfast))
  exact (pde_loss _ _).trans
    ((mul_le_mul_of_nonneg_left b (Real.exp_nonneg _)).trans (by tfast))

theorem real_jac (i j) : star (g.jac i j) = g.jac i j := by
  have b : star (g.B i) = g.B i := congrFun (congrArg Prod.fst h.real) i
  rw [Back.jac, Matrix.add_apply, Matrix.of_apply, pde, star_add,
    ← TrigonometricField.pd_star, b, Matrix.one_apply]
  split <;> simp

end Good

/-! ### Changing coordinates -/

def position : QSite →L[𝓡] AsymptoticVector3 where
  toFun x := ![x.1.1.1.1.2, x.1.1.1.2, x.2]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  cont := by fun_prop

theorem pos_dir (l : Motion) (x) (i) : position (direction l x) i = cre (l.vel i x) := by
  fin_cases i <;> rfl

theorem pos_axis (c : 𝓡) (i j) : position (c • advanceDir j) i = c * asymptoticUnitVec j i := by
  rw [axis]
  fin_cases i <;> rfl

/-- Almost-passive labels: back labels pulled to rail coordinates. -/
def label (up : 𝓡 × AsymptoticVector3 → QSite) (g : Back)
    (q : 𝓡 × AsymptoticVector3) : AsymptoticVector3 :=
  fun i => position (up q) i + cre (g.B i (up q))

private theorem jac_of {q : 𝓡 × AsymptoticVector3} {j}
    {f : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {a : AsymptoticVector3}
    (d : HasRegularDerivAlongAt q (0, asymptoticUnitVec j) f a) (i) : Ferry.jac f q i j = a i :=
  congrFun ((d.comp (x := q.2)
    ((HasRegularDerivAlongAt.const q.1).prod HasRegularDerivAlongAt.id)).eqn) i

namespace Links

variable {S : Set (𝓡 × AsymptoticVector3)} {v up factor}
  (e : Links l S v up factor) {q : 𝓡 × AsymptoticVector3}
include e

theorem regular : RegularOn (label up g) S :=
  .pi fun i => ((e.reg.clm position).apply i).add (((g.B i).reg.comp e.reg e.maps).cre)

theorem D_label (hq : q ∈ S) :
    Ferry.D v (label up g) q = fun i => cre (residual l g i (up q)) := by
  have d := e.drives q hq
  refine (HasRegularDerivAlongAt.pi (f := fun i q => position (up q) i + cre (g.B i (up q)))
    (fun i => ?_)).eqn
  rw [residual, TrigonometricField.add_apply, map_add, ← pos_dir]
  exact ((d.clm position).apply i).add
    ((HasRegularDerivAlongAt.comp ⟨((g.B i).jet (e.maps hq)).reg,
      dirDerivWithin_direction e.u e.v_real e.w _ (e.maps hq)⟩ d).clm cre)

theorem diff (hq : q ∈ S) (j) (f : PhysQ) :
    HasRegularDerivAlongAt q (0, asymptoticUnitVec j)
      (fun x => cre (f (up x))) (factor q j * cre (pde j f (up q))) := by
  refine (((e.column q hq j).after f (f.jet (e.maps hq)).reg).clm cre).of_eq ?_
  rw [pde, TrigonometricField.pd_apply _ _ (e.maps hq)]
  rw [dirDerivWithin, map_smul, map_smul, smul_eq_mul]
  rfl

theorem spatial (hq : q ∈ S) (i j) :
    Ferry.jac (label up g) q i j = factor q j * cre (g.jac i j (up q)) := by
  refine jac_of (a := fun i => factor q j * cre (g.jac i j (up q)))
    (HasRegularDerivAlongAt.pi (f := fun i q => position (up q) i + cre (g.B i (up q)))
      (fun i => ?_)) i
  have d := ((e.column q hq j).clm position).apply i
  refine (d.add (e.diff hq j (g.B i))).of_eq ?_
  rw [pos_axis, Back.jac, Matrix.add_apply, Matrix.of_apply, TrigonometricField.add_apply,
    map_add, mul_add, Matrix.one_apply]
  by_cases h : i = j <;> simp [asymptoticUnitVec, h]

variable (h : Good l k g)
include h

theorem size (hq : q ∈ S) : ‖Ferry.jac (label up g) q‖ ≤ price := by
  refine (Matrix.norm_le_iff (Real.exp_nonneg _)).mpr (fun i j => ?_)
  rw [e.spatial hq, norm_mul, e.unit q hq, one_mul]
  exact (norm_cre_le _).trans (((g.jac i j).norm_apply_le _).trans (h.jac i j))

theorem det (hq : q ∈ S) : price⁻¹ ≤ ‖(Ferry.jac (label up g) q).det‖ := by
  have eq : (algebraMap 𝓡 𝓒).mapMatrix (Ferry.jac (label up g) q) =
      (TrigonometricField.ev (up q)).mapMatrix g.jac *
        Matrix.diagonal (fun j => (factor q j : 𝓒)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (Ferry.jac (label up g) q i j : 𝓒) = g.jac i j (up q) * _
    rw [e.spatial hq, map_mul, TrigonometricField.ofReal_cre_apply (h.real_jac i j), mul_comm]
  rw [← norm_algebraMap' 𝓒, RingHom.map_det, eq, Matrix.det_mul, Matrix.det_diagonal,
    ← RingHom.map_det, norm_mul, norm_prod]
  simp only [norm_algebraMap', e.unit q hq,
    Finset.prod_const_one, mul_one, TrigonometricField.ev_apply]
  apply le_of_mul_le_mul_left _ (Real.exp_pos _ : 0 < price)
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne']
  have unit : ‖g.d (up q)‖ * ‖g.jac.det (up q)‖ = 1 := by
    rw [← norm_mul, ← TrigonometricField.mul_apply, h.ok.det, TrigonometricField.one_apply, norm_one]
  exact unit.symm.trans_le (mul_le_mul_of_nonneg_right
    ((g.d.norm_apply_le _).trans ((norm_snd_le g).trans (h.bound.trans (by tfast))))
    (norm_nonneg _))

theorem defect (op : IsOpen S) (hq : q ∈ S) :
    ‖Ferry.jac (Ferry.D v (label up g)) q‖ ≤ noise := by
  let f (x) (i) := cre (residual l g i (up x))
  have eq : Ferry.jac (Ferry.D v (label up g)) q = Ferry.jac f q :=
    jacobianWithin_congr ((continuousAt_const (y := q.1)).prodMk continuousAt_id |>.eventually
      (Filter.eventually_of_mem (op.mem_nhds hq) (fun _ hx => e.D_label hx)))
  rw [eq]
  refine (Matrix.norm_le_iff (Real.exp_nonneg _)).mpr (fun i j => ?_)
  have d := HasRegularDerivAlongAt.pi (fun i => e.diff hq j (residual l g i))
  rw [jac_of (f := f) d i, norm_mul, e.unit q hq, one_mul]
  exact (norm_cre_le _).trans ((TrigonometricField.norm_apply_le ..).trans (h.error i j))

public theorem test (op : IsOpen S) (regV : RegularOn (uncurry v) S)
    {s t p} (hp : CTraj v p (uIcc s t)) (hm : MapsTo (fun r => (r, p r)) (uIcc s t) S)
    (span : ‖t - s‖ ≤ ‖emissionTimescale‖) :
    Ferry.Test v p s t (price ^ 4) :=
  Ferry.backward op regV hp hm e.regular (by tfast)
    (fun _ hr => e.size h (hm hr)) (fun _ hr => e.det h (hm hr))
    (fun _ hr => e.defect h op (hm hr))
    ((mul_le_mul_of_nonneg_left span (by tfast)).trans_lt (by tfast))

end Links
end Brake
end HarmonicTransfer.Motion

@[expose] public section

namespace HarmonicTransfer
open Analysis.AsymptoticField Set Topology
open scoped FastPack

namespace Lane

abbrev box {E : Type} [Norm E] : Set E := {d | ‖d‖ ≤ Real.exp (-1e27)}

variable [Scale]

/-! ## Reading and differentiating -/

/-- `((t, y), x)`, where `x = (z, a, q)`. -/
abbrev Site := (𝓡 × 𝓡) × AsymptoticVector3

abbrev space := qBand.space

def domain : Set Site := (timeTile.dom ×ˢ yBand.dom) ×ˢ space

/-- The non-angular packet coordinates. -/
def base (s : Site) : ((𝓡 × 𝓡) × 𝓡) × 𝓡 :=
  (((s.1.1, s.2 0), s.1.2), s.2 2)

/-- Real reading, in local coordinates. -/
def read (f : Qpkt) (s : Site) : 𝓡 :=
  cre (Packet.eval (base s) (s.2 1) f)

/-- Velocity read from a lane, still in local coordinates. -/
def velocity (l : Lane) (s : Site) : AsymptoticVector3 :=
  fun i => read (![l.u, l.v, l.w] i) s

lemma open_space : IsOpen space :=
  qBand.open_space

lemma open_domain : IsOpen domain :=
  (timeTile.isOpen.prod yBand.isOpen_dom).prod open_space

lemma base_mem {s : Site} (hs : s ∈ domain) : base s ∈ qSlab.dom :=
  ⟨⟨⟨hs.1.1, trivial⟩, hs.1.2⟩, hs.2⟩

/-- Change of format from verification coordinates to packet coordinates. -/
def packetSite : Site →L[𝓡] (((𝓡 × 𝓡) × 𝓡) × 𝓡) × 𝓡 where
  toFun s := (base s, s.2 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by unfold base; fun_prop

lemma packetSite_mem {s : Site} (hs : s ∈ domain) :
    packetSite s ∈ (qSlab.prod Tile.angular).dom :=
  ⟨base_mem hs, trivial⟩

lemma reg_read (f : Qpkt) : RegularOn (read f) domain :=
  ((Packet.reg_eval f).comp (RegularOn.id.clm packetSite) (fun _ => packetSite_mem)).cre

lemma packetSite_cap :
    MapsTo packetSite box (qSlab.prod Tile.angular).cap := by
  intro s hs
  have h := (norm_fst_le s).trans hs
  have g i := (norm_le_pi_norm s.2 i).trans ((norm_snd_le s).trans hs)
  have hK : Real.exp (-1e27) ≤ ‖K‖⁻¹ := by
    rw [K, norm_cpowN, ← Real.exp_neg, Real.exp_le_exp]
    norm_num [Ex.K]
  have hy : Real.exp (-1e27) ≤ yBand.radius :=
    Real.exp_le_exp.mpr (by norm_num)
  exact ⟨⟨⟨⟨(norm_fst_le s.1).trans (h.trans hK), (g 0).trans hK⟩,
    (norm_snd_le s.1).trans (h.trans hy)⟩, (g 2).trans hy⟩,
    (g 1).trans (hy.trans yBand.radius_lt.le)⟩

lemma jet_read (f : Qpkt) {s : Site} (hs : s ∈ domain) :
    JetBound box (read f) s ‖f‖ :=
  ((Packet.jet_eval f (x := packetSite s) (base_mem hs)).comp
    ((PositiveOrderJetBound.id_box s (Real.exp_nonneg _)).clm packetSite packetSite_cap)).cre

lemma dirDerivWithin_read (f : Qpkt) {s : Site} (hs : s ∈ domain) (d : Site) :
    dirDerivWithin univ d (read f) s =
      read (Packet.pd (base d) f + (d.2 1 : 𝓒) • Packet.da f) s :=
  (((Packet.diff_eval f (x := packetSite s) (base_mem hs) _).comp
    (HasRegularDerivAlongAt.id.clm packetSite)).clm cre).eqn

variable {s : Site}

private lemma dirDerivWithin_read_zero (f : Qpkt) (hs : s ∈ domain) (d : Site) (hd : d.2 1 = 0) :
    dirDerivWithin univ d (read f) s = read (Packet.pd (base d) f) s := by
  rw [dirDerivWithin_read _ hs, hd]
  simp

lemma dirDerivWithin_time_read (f : Qpkt) (hs : s ∈ domain) :
    dirDerivWithin univ ((1, 0), 0) (read f) s = read (Packet.dt f) s :=
  dirDerivWithin_read_zero f hs _ rfl

lemma dirDerivWithin_z_read (f : Qpkt) (hs : s ∈ domain) :
    dirDerivWithin univ (0, asymptoticUnitVec 0) (read f) s = read (Packet.dz f) s :=
  dirDerivWithin_read_zero f hs _ rfl

lemma dirDerivWithin_q_read (f : Qpkt) (hs : s ∈ domain) :
    dirDerivWithin univ (0, asymptoticUnitVec 2) (read f) s = read (dq f) s :=
  dirDerivWithin_read_zero f hs _ rfl

lemma dirDerivWithin_a_read (f : Qpkt) (hs : s ∈ domain) :
    dirDerivWithin univ (0, asymptoticUnitVec 1) (read f) s = read (Packet.da f) s := by
  rw [dirDerivWithin_read _ hs]
  change read (Packet.pd 0 f + ((1 : 𝓡) : 𝓒) • _) s = _
  rw [Packet.pd_zero_dir]
  simp

@[simp] lemma read_zero (s : Site) : read 0 s = 0 := by simp [read]

@[simp] lemma read_one (s : Site) : read 1 s = 1 := by simp [read]

lemma read_add (f g : Qpkt) (s : Site) :
    read (f + g) s = read f s + read g s := by simp [read]

lemma read_sub (f g : Qpkt) (s : Site) :
    read (f - g) s = read f s - read g s := by simp [read]

lemma read_mul {f : Qpkt} (h : star f = f) (g : Qpkt) (s : Site) :
    read (f * g) s = read f s * read g s := by
  unfold read
  rw [map_mul, cre_mul]
  have he : cim (Packet.eval (base s) (s.2 1) f) = 0 := by
    rw [← star_eq_iff, ← Packet.eval_star, h]
  rw [he, zero_mul, sub_zero]

lemma norm_read_le (f : Qpkt) (s : Site) : ‖read f s‖ ≤ ‖f‖ :=
  (norm_cre_le _).trans (Packet.norm_eval_le ..)

lemma read_wave (f : Qpkt) {s' : Site}
    (h : base s = base s') (e : wave (s.2 1) = wave (s'.2 1)) :
    read f s = read f s' := by
  unfold read
  rw [h, Packet.eval_wave e]

/-! ## Velocity -/

section
variable (l : Lane)

lemma reg_velocity : RegularOn l.velocity domain :=
  RegularOn.pi fun _ => reg_read _

lemma jet_velocity (hs : s ∈ domain)
    {C : ℝ} (hu : ‖l.u‖ ≤ C) (hv : ‖l.v‖ ≤ C) (hw : ‖l.w‖ ≤ C) :
    JetBound box l.velocity s C :=
  JetBound.pi ((norm_nonneg _).trans hu) fun i =>
    (jet_read _ hs).mono (cases_fin_three hu hv hw i)

end

variable {l : Lane}

lemma real_u (h : star l = l) : star l.u = l.u := congrArg u h
lemma real_v (h : star l = l) : star l.v = l.v := congrArg v h
lemma real_w (h : star l = l) : star l.w = l.w := congrArg w h
lemma real_m (h : star l = l) : star l.m = l.m := congrArg m h

/-- Reading of the packet material derivative gives actual material derivative. -/
lemma dirDerivWithin_material_read (hr : star l = l) (f : Qpkt) (hs : s ∈ domain) :
    dirDerivWithin univ ((1, 0), l.velocity s) (read f) s = read (l.D f) s := by
  rw [D, read_add, read_add, read_add, read_mul (real_u hr), read_mul (real_v hr),
    read_mul (real_w hr), ← dirDerivWithin_time_read _
      hs, ← dirDerivWithin_z_read _ hs, ← dirDerivWithin_a_read _ hs,
    ← dirDerivWithin_q_read _ hs]
  have e : (((1, 0), l.velocity s) : Site) = ((1, 0), 0) + (0, l.velocity s) := by simp
  rw [e, dirDerivWithin_add_dir, dirDerivWithin_eq_sum_asymptoticUnitVec_right,
    Fin.sum_univ_three, ← add_assoc, ← add_assoc]
  rfl

open Packet

lemma read_trace (l : Lane) (hs : s ∈ domain) :
    ∑ i, dirDerivWithin univ (0, asymptoticUnitVec i) l.velocity s i =
      read (dz l.u + da l.v + dq l.w) s := by
  have hd := (l.reg_velocity.regAt (open_domain.mem_nhds hs)).cdr
  rw [Fin.sum_univ_three, read_add,
    read_add, ← dirDerivWithin_z_read _ hs, ← dirDerivWithin_a_read _ hs,
    ← dirDerivWithin_q_read _
      hs, ← hd.dirDerivWithin_apply, ← hd.dirDerivWithin_apply, ← hd.dirDerivWithin_apply]
  rfl

end Lane

open Lane Packet Book
variable [Scale]

variable {s : Site}

lemma Packet.Agree.read {D : Set StripCoord} {f g : Qpkt} (e : Agree D f g)
    (hs : s ∈ domain) (hd : Lane.base s ∈ D) :
    Lane.read f s = Lane.read g s :=
  congrArg cre (eval_congr fun i => e i _ (base_mem hs) hd)

lemma Lane.read_two_mul (f : Qpkt) (s : Site) :
    Lane.read (2 * f) s = 2 * Lane.read f s := by rw [two_mul, read_add, two_mul]

lemma Lane.read_smul (x : 𝓡) (f : Qpkt) (s : Site) :
    Lane.read ((x : 𝓒) • f) s = x * Lane.read f s := by
  unfold Lane.read
  rw [map_smul, smul_eq_mul, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-! ## One strip's equations on readings -/

namespace Book.StripOK

variable {i : Strip} {l : Lane} {Y W p φ b : Qpkt} (h : StripOK i l Y W p φ b)
include h

lemma norm_Y : ‖Y‖ ≤ Real.exp limit := by
  have d : ‖2 * Y‖ = ‖Y‖ := by
    rw [two_mul, ← two_smul 𝓒, norm_smul, norm_ofNat_col, one_mul]
  rw [← d, ← sub_add_cancel (2 * Y) 1]
  exact (um_add h.small.le norm_one.le).trans (Real.one_le_exp (by norm_num [limit]))

lemma narrow (s : Site) : ‖2 * Lane.read Y s - 1‖ < 1 := by
  rw [← read_two_mul, ← read_one s, ← read_sub]
  exact lt_of_le_of_lt (norm_read_le ..) h.small

lemma flat (hs : s ∈ domain) (hc : s.2 2 ∈ qBand.rims) : l.velocity s 2 = 0 :=
  (h.w_zero.read hs hc).trans (read_zero _)

lemma cont : l.D l.m + l.m * (dz l.u + da l.v + dq l.w) = 0 :=
  (Motion.cont_expand _ _ _ _ _ dz da dq (pd_mul ..) (da_mul ..) (pd_mul ..)).symm.trans
    h.continuity

lemma read_continuity (hs : s ∈ domain) :
    dirDerivWithin univ ((1, 0), l.velocity s) (Lane.read l.m) s +
      (∑ i, dirDerivWithin univ (0, asymptoticUnitVec i) l.velocity s i) * Lane.read l.m s = 0 := by
  rw [dirDerivWithin_material_read h.real _ hs, read_trace _ hs, mul_comm,
    ← read_mul (real_m h.real), ← read_add, h.cont, read_zero]

/-! ### Stability and mass -/

section

open Function Ferry Motion

private abbrev strip := timeTile.dom ×ˢ space

-- Given y, extend a spacetime point on the local strip to a profile
-- site: simply inject the coordinates, setting dummy phase zero.
private lemma links {y : 𝓡} (hy : y ∈ yBand.dom) :
    ∃ move, Brake.Links l.play strip (fun t x => l.velocity ((t, y), x)) move
      (fun _ _ => 1) := by
  let move y (q : 𝓡 × AsymptoticVector3) : QSite := (((((q.1, q.2 0), q.2 1), 0), y), q.2 2)
  have maps : MapsTo (move y) strip physQ.dom :=
    fun _ hq => ⟨⟨⟨⟨⟨hq.1, trivial⟩, trivial⟩, trivial⟩, hy⟩, hq.2⟩
  have cd q d : HasRegularDerivAlongAt q d (move y) (move 0 d) :=
    let v := HasRegularDerivAlongAt.id (x := q) (v := d)
    ((((v.fst.prod (v.snd.apply 0)).prod (v.snd.apply 1)).prod (.const 0)).prod
      (.const y)).prod (v.snd.apply 2)
  exact ⟨_, {
    maps := maps
    reg := by unfold move; fun_prop
    u := deckQ.play_real (real_u h.real)
    v_real := deckQ.play_real (real_v h.real)
    w := deckQ.play_real (real_w h.real)
    column q _ j := by rw [one_smul, Brake.axis]; exact cd ..
    unit _ _ _ := norm_one
    drives q hq := by
      refine (cd q _).of_eq ?_
      have e (f : Qpkt) : cre (playQ f (move y q)) = Lane.read f ((q.1, y), q.2) :=
        congrArg cre (deckQ.play_eval _ (maps hq) rfl)
      simp only [direction, play, Motion.u, Motion.v, Motion.w, e]
      rfl
  }⟩

private lemma run {y : 𝓡} (hy : y ∈ yBand.dom) :
    qBand.Ferries timeTile.dom (fun t x => l.velocity ((t, y), x)) (Brake.price ^ 4) ∧
    ∀ q ∈ strip,
      let m := Lane.read l.m ((q.1, y), q.2)
      0 < m ∧ Real.exp (-limit) ≤ ‖m‖ := by
  let up (q : 𝓡 × AsymptoticVector3) := ((q.1, y), q.2)
  have hu : MapsTo up strip domain := fun _ hx => ⟨⟨hx.1, hy⟩, hx.2⟩
  have ru : RegularOn up strip := .prod (.prod RegularOn.id.fst (.const y)) RegularOn.id.snd
  let v (t x) := l.velocity (up (t, x))
  have du q : HasRegularDerivAlongAt q (1, v q.1 q.2) up ((1, 0), l.velocity (up q)) :=
    .prod (.prod HasRegularDerivAlongAt.id.fst (.const y)) HasRegularDerivAlongAt.id.snd
  have rv : RegularOn (uncurry v) strip := l.reg_velocity.comp ru hu
  have ferries : qBand.Ferries timeTile.dom v (Brake.price ^ 4) := by
    obtain ⟨_, good, real, bound⟩ := h.brake
    refine .mk Time.ordConnected timeTile.isOpen rv ?_
    intro s hs t ht p hp hm
    obtain ⟨_, step⟩ := h.links hy
    exact step.test ⟨good, real, bound, by rw [sub_self, norm_zero]; positivity⟩
      (timeTile.isOpen.prod open_space) rv hp
      (fun _ hr => ⟨Time.ordConnected.uIcc_subset hs ht hr, hm hr⟩)
      (um_sub (Time.norm_le ht) (Time.norm_le hs))
  refine ⟨ferries, ?_⟩

  -- Positivity persistence.
  have duct : qBand.Duct timeTile.dom (uncurry v) := ⟨Time.ordConnected, rv.ni,
    ⟨_, fun q hq => (l.jet_velocity (hu hq) h.norm_u h.norm_v h.norm_w).norm⟩,
    fun _ hq hc => h.flat (hu hq) hc⟩
  let m := Lane.read l.m ∘ up
  have hm : Mass strip v m := by
    refine ⟨(reg_read _).comp ru hu, fun q hq => ?_⟩
    have q' := open_domain.mem_nhds (hu hq)
    have hd : cdiv univ (v q.1) q.2 = ∑ j, dirDerivWithin univ
      (0, asymptoticUnitVec j) l.velocity (up q) j :=
      Finset.sum_congr rfl fun j _ => congrFun ((l.reg_velocity.regAt q').dirDerivWithin_right _) j
    rw [neg_mul, mul_comm, hd]
    exact (((reg_read _).regAt q').cdat _ |>.comp (du q)).eqn.trans
      (eq_neg_of_add_eq_zero_left (h.read_continuity (hu hq)))
  have start (x) (hx : x ∈ space) :
      0 < m (Time.start, x) ∧ ‖m (Time.start, x)‖⁻¹ ≤ ‖eta‖⁻¹ :=
    have z := h.pos _ (base_mem (hu (x := (Time.start, x)) ⟨Time.start_mem, hx⟩)) rfl (x 1)
    ⟨z.1, inv_anti₀ (by tfast) z.2⟩
  intro q hq
  obtain ⟨pos, lb⟩ := ferries.mass (by tfast) duct timeTile.isOpen hm Time.start_mem start hq
  refine ⟨pos, ?_⟩
  rw [Real.exp_neg]
  have le : ‖m q‖⁻¹ ≤ Real.exp limit := lb.trans (by unfold limit; tfast)
  exact inv_inv ‖m q‖ ▸ inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr pos.ne')) le

lemma ferries {y : 𝓡} (hy : y ∈ yBand.dom) :
    qBand.Ferries timeTile.dom (fun t x => l.velocity ((t, y), x)) (Brake.price ^ 4) :=
  (h.run hy).1

lemma mass (hs : s ∈ domain) :
    0 < Lane.read l.m s ∧ Real.exp (-limit) ≤ ‖Lane.read l.m s‖ :=
  (h.run hs.1.2).2 (s.1.1, s.2) ⟨hs.1.1, hs.2⟩

end

/-! ### Momentum and launch identities on readings -/

local notation "val" x:max => Lane.read x s

lemma read_q :
    val (dq Y) = eta * i.sgn * val l.m := by
  have e : (((eta * i.sgn) : 𝓡) : 𝓒) = (eta : 𝓒) * i.sgn := by
    unfold Strip.sgn
    split <;> simp
  rw [h.dq_Y, ← e, read_smul]

lemma read_twice (g : Qpkt) :
    val (2 * Y * g) = 2 * val Y * val g := by
  rw [mul_assoc, read_two_mul, read_mul h.real_Y, mul_assoc]

lemma read_flow :
    val (l.D Y) = 2 * val Y * val W := by
  rw [← h.flow, h.read_twice]

lemma read_acc :
    val (acc l W) = val (l.D W) + val W * val W - val l.v * val l.v := by
  rw [acc, sq, sq, read_sub, read_add, read_mul h.real_W, read_mul (real_v h.real)]

lemma real_acc : star (acc l W) = acc l W := by
  rw [acc, star_sub, star_add, star_pow, star_pow, ← D_star, h.real, h.real_W, real_v h.real]

lemma read_d_angular :
    val (l.D (2 * Y * l.v)) =
      (val (l.D l.v) + val W * val l.v + val l.v * val W) * (2 * val Y) := by
  rw [mul_assoc, two_mul, D_add, ← two_mul, read_two_mul, D_mul, read_add,
    read_mul h.real_Y, mul_comm (l.D Y), read_mul (real_v h.real), h.read_flow]
  ring

lemma read_axial (hs : s ∈ domain) (ht : Lane.base s ∈ trusted) :
    val (l.D l.u) + val (acc l W) * val (dz Y) + val (dz p) = 0 := by
  rw [add_right_comm, ← read_mul h.real_acc, ← read_add, ← read_add,
    h.axial.read hs ht, read_zero]

lemma read_angular (hs : s ∈ domain) (ht : Lane.base s ∈ trusted) :
    (val (l.D l.v) + val W * val l.v + val l.v * val W) * (2 * val Y) +
      val (acc l W) * val (da Y) + val (da p) = 0 := by
  rw [← h.read_d_angular, add_right_comm, ← read_mul h.real_acc, ← read_add, ← read_add,
    h.angular.read hs ht, read_zero]

lemma read_radial (hs : s ∈ domain) (ht : Lane.base s ∈ trusted) :
    val (acc l W) * val (dq Y) + val (dq p) = 0 := by
  rw [add_comm, ← read_mul h.real_acc, ← read_add, h.radial.read hs ht, read_zero]

lemma read_z (hs : s ∈ domain) (ht : Lane.base s ∈ initial) :
    val l.u + val W * val (dz Y) = val (dz φ) + (val b + U) := by
  rw [← add_assoc, ← read_add, h.dz_phi.read hs ht, read_add, read_sub,
    read_smul, read_one, mul_one, read_mul h.real_W, add_right_comm _ _ U, sub_add_cancel]

lemma read_a (hs : s ∈ domain) (ht : Lane.base s ∈ initial) :
    val l.v * (2 * val Y) + val W * val (da Y) = val (da φ) := by
  rw [h.da_phi.read hs ht, read_add, read_mul h.real_W, h.read_twice, mul_comm (val l.v)]

lemma read_vert (hs : s ∈ domain) (ht : Lane.base s ∈ initial) :
    val (dq φ) = val W * val (dq Y) := by
  rw [h.dq_phi.read hs ht, read_mul h.real_W]

end Book.StripOK
end HarmonicTransfer

end

end

end OAI.MathematicalPhysics.NavierStokes
