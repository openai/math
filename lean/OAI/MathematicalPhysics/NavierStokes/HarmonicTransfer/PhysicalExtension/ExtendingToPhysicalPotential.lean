module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Complex
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.CylinderSelfPotential
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.PreservationByGraphConversion
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RestoringAngularDependence
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtensionPatch
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Span.Integrate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.PhysicalExtension

open Analysis.AsymptoticField Set ExteriorPotential Packet Function
open scoped FastPack Topology

namespace Finish

variable [Scale]

/-! ## Integrating gauge -/

section Gauge

variable [Vacuum] (s : Side) (y f pr ai : Skt)

/-- Time derivative of actual graph potential. -/
def rate := bern s y f - pr - (U : 𝓒) • gz (pot s y f)

def gauge : Skt := Span.last.gauge Time.start ai (rate s y f pr)

def flat := gauge s y f pr ai - intVel s y f .w

lemma dt_gauge : dt (gauge s y f pr ai) = rate s y f pr :=
  Span.last.dt_gauge Time.start_mem

lemma sync_gauge : Sync {Time.start} (gauge s y f pr ai) ai :=
  Span.last.start_gauge Time.start_mem

lemma gauge_start (z a : 𝓡) :
    eval (Time.start, z) a (gauge s y f pr ai) = eval (Time.start, z) a ai := by
  have hm := And.intro Time.start_mem (show z ∈ zTile.dom from trivial)
  exact eval_congr fun i => sync_gauge s y f pr ai i _ hm hm rfl

variable {s y f pr ai} (h : Input s y f pr ai)

include h

/-- Integration of the pressure forces the right reduction
`red gauge = pot`, so also the right axial derivative
`dz gauge = gz pot`. -/
lemma red_gauge : red (gauge s y f pr ai) = pot s y f := by
  have hr : red (rate s y f pr) = dt (pot s y f) := by
    rw [rate, map_sub, map_sub, map_smul, red_gz, h.pressure, pressure_eq]
    abel
  refine Span.last.red_gauge Time.start_mem ?_ hr
  rintro i ⟨t, z⟩ _ _ (ht : t = Time.start)
  rw [ht]
  exact h.initial i z

lemma red_flat : red (flat s y f pr ai) = flatPot s (cvt s y f) := by
  rw [flat, map_sub, red_gauge h, pot_eq, add_sub_cancel_right]

lemma compatible (t : 𝓡) :
    Compatible s t (cvt s y f) (flat s y f pr ai) := fun i z => by rw [red_flat h]

lemma norm_flat [ExteriorPotential.Global] : ‖flat s y f pr ai‖ ≤ Real.exp 1e36 / Real.exp 1 := by
  have q := all_bound h.valid h.norm_f
  have hu : ‖(U : 𝓒)‖ ≤ 1 := by simpa using (show ‖U‖ ≤ 1 by tfast)
  have hr : ‖dt (gauge s y f pr ai)‖ ≤ Real.exp 1e35 := by
    rw [dt_gauge, rate]
    refine um_sub (um_sub ((q.bern s).trans (by tfast)) h.norm_pr) (um_smul_left hu ?_)
    exact ((gz_bound _).trans
      (mul_le_mul_of_nonneg_left (q.pot s) (norm_nonneg _))).trans (by tfast)
  have ha := Span.last.norm_of_dt Time.start_mem (sync_gauge s y f pr ai) h.norm_ai hr
  have hw : ‖Span.last.hi - Span.last.lo‖ ≤ ‖emissionTimescale‖ :=
    um_sub Time.norm_stop.le Time.norm_start.le
  refine um_sub (ha.trans (max_le (by tfast) ?_)) ((q.intVel s .w).trans (by tfast))
  exact (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le).trans (by tfast)

end Gauge

/-! ## Real fields -/

lemma grad_cre {g : AsymptoticVector3 → 𝓒} {x} (hg : RegularAt g x) :
    cgrad univ (fun x => cre (g x)) x = fun i => cre (cgrad univ g x i) :=
  funext fun i => hg.cdr.dirDerivWithin_clm cre (asymptoticUnitVec i)

lemma grad_velocity {g : AsymptoticVector3 → 𝓒} {x} (hg : RegularAt g x) (v : Dir → 𝓒)
    (h : cgrad univ g x = velocity x v) :
    cgrad univ (fun x => cre (g x)) x =
      polarVec x (cre (v .z)) (cre (v .a)) (cre (v .w)) := by
  rw [grad_cre hg, h]
  apply ext3 <;> simp [velocity, polarVec, cre_mul]

/-- Reality conversion and boost in observable coordinates, also used
when checking the pre-match. -/
public lemma observe_real {g : AsymptoticVector3 → Bore.CV}
    {x} (hg : RegularAt g x) {d} (l : ObsKey d) :
    observe d (fun y => Bore.re (g y) + breeze) x l =
      cre (observe d g x l) + if l.i = 2 ∧ l.k = 0 then U else 0 := by
  unfold observe
  rw [(hg.clm Bore.re).cdr.cds_add (RegularAt.const _).cdr, hg.cdr.cds_clm, Pi.add_apply]
  refine congrArg (cre _ + ·) ?_
  by_cases he : l.word.map asymptoticUnitVec = []
  · have h : l.k = 0 := by simp [ObsKey.word] at he; exact he.1
    simp [he, cds_nil, h, breeze, asymptoticUnitVec, Pi.single_apply]
  · rw [cds_const _ he, Pi.zero_apply, ite_eq_right]
    rintro ⟨hi, hk⟩
    simp [ObsKey.word, l.axial hi, hk] at he

lemma observe_cre {g : AsymptoticVector3 → 𝓒} {x} (hg : RegularAt g x) {d} (l : ObsKey d) :
    observe d (fun z => breeze + cgrad univ (fun z => cre (g z)) z) x l =
      cre (observe d (cgrad univ g) x l) +
        (if l.i = 2 ∧ l.k = 0 then U else 0) := by
  rw [← observe_real hg.cgrad]
  refine congrFun (cds_congr_nhds ?_ _) l.i
  filter_upwards [hg.eventually] with y hy
  rw [add_comm, grad_cre hy]
  rfl

/-! ## Physical edge conditions -/

section Conditions

/-- Rate on the graph in direction (1, U, 0). -/
def drift (f : Skt) :=
  evalReal (dt f + (U : 𝓒) • dz f)

/-- Pointwise kinematic and Bernoulli equations in edge variables. -/
structure Rates (q : WallPoint) (y g : Skt) (p : 𝓡) (v : Dir → 𝓡) : Prop where
  flux :
    drift y q + v .z * evalReal (dz y) q + v .a * evalReal (da y) q =
      2 * evalReal y q * v .w
  pressure :
    drift g q + p =
      v .w * drift y q - (1 / 2) * (v .z) ^ 2 - evalReal y q * ((v .a) ^ 2 + (v .w) ^ 2)

lemma rates [Vacuum] [ExteriorPotential.Global] {s y f pr ai} (h : Input s y f pr ai) (q) :
    Rates q y (gauge s y f pr ai) (evalReal pr q) (fun d => evalReal (vel s y f d) q) := by
  have hi (d) : cim (Packet.eval q.1 q.2 (vel s y f d)) = 0 := by
    rw [← star_eq_iff, ← eval_star, (all_real h.valid h.real_y h.real_f).vel]
  constructor <;> unfold drift evalReal
  · rw [← h.kinematic, ← flux_eq s h.valid f, two_mul]
    simp only [map_sub, map_mul, map_add, cre_mul, hi, mul_zero, sub_zero]
    ring
  · have he : dt (gauge s y f pr ai) + (U : 𝓒) • dz (gauge s y f pr ai) + pr = bern s y f := by
      rw [dt_gauge, rate, ← red_gauge h, gz_red, sub_add_cancel, sub_add_cancel]
    rw [← map_add, ← map_add, he, bern, bernTerm]
    simp only [sq, map_sub, map_mul, map_add, cre_mul, cim_mul, Collar.eval_half, cre_ofReal,
      hi, add_zero, sub_zero, mul_zero, zero_mul]

variable {q : WallPoint} (ht : q.1.1 ∈ timeTile.dom)

include ht

lemma diff_read (f : Skt) (z a : 𝓡) :
    HasRegularDerivAlongAt q ((1, U + z), a) (evalReal f)
      (drift f q + z * evalReal (dz f) q + a * evalReal (da f) q) := by
  have dir : pd (1, U + z) f = dt f + (U : 𝓒) • dz f + (z : 𝓒) • dz f := by
    rw [show ((1 : 𝓡), U + z) = (1, 0) + (U + z) • (0, 1) by simp, pd_add_dir, pd_smul_dir,
      add_smul, ← add_assoc, algebraMap_smul, algebraMap_smul]
    rfl
  have h := (diff_eval (x := q) f ⟨ht, trivial⟩ ((1, U + z), a)).clm cre
  rw [dir] at h
  simpa only [drift, evalReal, map_add, map_smul, smul_eq_mul, cre_mul, cre_ofReal, cim_ofReal,
    zero_mul, sub_zero] using! h

/-- Equation transfer at an edge point. Use a direction following
the vacuum flow on the edge to check the kinematic law, but for Bernoulli
use the direction (1, U, 0) on the potential trace. -/
lemma transfer {y g p v} (hp : 0 < evalReal y q) (hr : Rates q y g p v) (φ : Potential)
    (he : (fun q : WallPoint => φ q.1.1 (edge y q)) =ᶠ[𝓝 q] evalReal g) :
    let x := edge y q
    let t := q.1.1
    RegularAt (uncurry φ) (t, x) →
    cgrad univ (φ t) x = polarVec x (v .z) (v .a) (v .w) →
    (∃ z a, HasRegularDerivAlongAt q ((1, z), a) (edge y) (φ.vel t x)) ∧ Bernoulli φ t x p := by
  intro x t hφ hg
  have edgeDir (z a) :
      HasRegularDerivAlongAt q ((1, U + z), a) (edge y) (polarVec x (U + z) a
        ((drift y q + z * evalReal (dz y) q + a * evalReal (da y) q) / (2 * evalReal y q))) :=
    Asymptotic.CDAt.polar HasRegularDerivAlongAt.id.fst.snd HasRegularDerivAlongAt.id.snd
      (diff_read ht y z a) hp
  have hv : φ.vel t x = polarVec x (U + v .z) (v .a) (v .w) := by
    rw [Potential.vel, hg]
    apply ext3 <;> simp [breeze, asymptoticUnitVec, polarVec]
  have hs : 2 * evalReal y q ≠ 0 := by positivity
  constructor
  · have h := edgeDir (v .z) (v .a)
    rw [hr.flux, mul_div_cancel_left₀ _ hs, ← hv] at h
    exact ⟨_, _, h⟩
  -- Bernoulli: d is edge derivative along (1, U, 0).
  let d := polarVec x U 0 (drift y q / (2 * evalReal y q))
  have ha : area x = evalReal y q := area_polar _ _ hp.le
  have hd : dirDerivWithin univ (1, d) (uncurry φ) (t, x) = drift g q := by
    have hx := edgeDir 0 0
    have hu := (diff_read ht g 0 0).eqn
    simp only [zero_mul, add_zero] at hx hu
    exact (HasRegularDerivAlongAt.after _
      (HasRegularDerivAlongAt.id.fst.fst.prod hx) hφ).eqn.symm.trans
      ((dirDerivWithin_congr_near he _).trans hu)
  rw [show ((1 : 𝓡), d) = (1, 0) + (0, d) by simp,
    dirDerivWithin_add_dir, ← hφ.dirDerivWithin_left, ← hφ.dirDerivWithin_right] at hd
  change dirDerivWithin univ 1 (φ · x) t + dirDerivWithin univ d (φ t) x = _ at hd
  rw [← cgrad_dotProduct _ (φ t), hg, polarVec_dot] at hd
  simp [d, ha, mul_div_cancel₀ _ hs] at hd
  rw [Bernoulli, hv, polarVec_dot, dArea_polarVec, angular_polarVec, polarVec_two, ha]
  linear_combination hr.pressure + hd

end Conditions

end Finish

/-! ## Extension -/

open Finish
variable [Scale] [ExRad] [Vacuum] [ExteriorPotential.API] [Operator] [Meters] [Laws]

/-- Extension of a potential flow with given wall and graph-trace data. -/
public theorem extension {s y f pr ai} (h : Input s y f pr ai) : ∃ φ, Output s y f pr ai φ := by
  let a := gauge s y f pr ai
  let p := flat s y f pr ai
  let g := cvt s y f
  let v := flatVel s g
  have hc (t) : Compatible s t g p := compatible h t
  have hv : inc (red p) (red g) = v := by
    rw [show red p = flatPot s g from red_flat h]
    rfl
  have hi : p + (balcony y).prim v .w = a := by
    have hprim : (balcony y).prim v .w = intVel s y f .w := by rw [intVel_series]; rfl
    rw [hprim]
    exact sub_add_cancel _ _
  have hj : (balcony y).val v = vel s y f := (vel_series ..).symm
  -- Flat compatible data g,p now ready; above identities for evaluating on graph.
  let b := bulk s (g, p)
  have nb : ‖b‖ ≤ Real.exp 1e36 := by
    refine (norm_bulk_le s g p).trans ?_
    rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _)]
    refine max_le ((norm_cvt_le s h.valid f).trans (h.norm_f.trans ?_)) (norm_flat h)
    tfast
  let φ (t x) := cre (b (t, x))
  have jb {t} (ht : t ∈ timeTile.dom) {x} (hx : x ∈ (cartTile s).dom) :=
    b.jet (x := (t, x)) ⟨ht, hx⟩
  have reg {t} (ht : t ∈ timeTile.dom) {x} (hx : x ∈ (cartTile s).dom) :
      RegularAt (fun x => b (t, x)) x :=
    (jb ht hx).reg.comp ((RegularAt.const t).prod RegularAt.id)
  have mem (q : WallPoint) : edge y q ∈ (cartTile s).dom :=
    collar_subset s (wall_mem_box (t := q.1.1) (z := q.1.2) h.valid.within q.2).2
  -- Continue bulk from reference wall to graph.
  have trace (q : WallPoint) (ht : q.1.1 ∈ timeTile.dom) :
      let x := edge y q
      let w d := evalReal (vel s y f d) q
      φ q.1.1 x = evalReal a q ∧
      cgrad univ (φ q.1.1) x = polarVec x (w .z) (w .a) (w .w) := by
    intro x w
    have hw := wall ht (bulk_patch ht (hc _) q.1.2) h.valid.within h.real_y q.2
    dsimp only at hw
    rw [hv, hi, hj] at hw
    exact ⟨congrArg cre hw.1, grad_velocity (reg ht (mem q))
      (fun d => Packet.eval q.1 q.2 (vel s y f d)) hw.2⟩
  have width (q) : ‖evalReal y q - 1 / 2‖ ≤ depth :=
    (Collar.wall_small h.valid.within q.1 q.2).le
  refine ⟨φ, {
    reg := b.reg.cre
    jet := fun ht hx => ((jb ht hx).mono nb).cre
    harmonic := ?_
    width := width
    initial := fun z θ =>
      (trace ((_, z), θ) Time.start_mem).1.trans (congrArg cre (gauge_start s y f pr ai z θ))
    wall := ?_
    read_bore := ?_
  }⟩
  · intro t x ht hx
    refine ((reg ht hx).clap_clm cre).trans ?_
    exact (congrArg cre (bulk_harmonic ht (hc t) hx)).trans (map_zero _)
  · intro q ht
    have hp : 0 < evalReal y q := half_before_pos (.of_dist' (width q))
    refine transfer ht hp (rates h q) φ ?_ (jb ht (mem q)).reg.cre (trace q ht).2
    filter_upwards [(continuous_fst.fst.tendsto q) (timeTile.isOpen.mem_nhds ht)] with q hq
    exact (trace q hq).1
  · rintro rfl t ht d l
    refine (observe_cre (reg ht cart_zero_mem) l).trans ?_
    have hg := ((all_macro h.valid h.macro_y h.macro_f).cvt .inner).z
    exact congrArg (cre · + _) (bulk_observe ht (hc t) hg ht (fun _ _ => rfl) l)

end HarmonicTransfer.PhysicalExtension

end

end OAI.MathematicalPhysics.NavierStokes
