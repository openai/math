module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report.Portrait
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RRays

/-!
# Radial development at the future endpoint

For a secant variation with stationary news, pull back the Cartan
connections to a fixed closed cone, including through the vertex,
in radial gauge relative to the reference connection.

Here the fixed sheet is for the reference only! For the varying
spacetimes we simply solve the development equations where we need
them; we have the fields and equations actually through a neighborhood.
This also lets us develop right up to the top (the seam) except for
the singular point itself.

The first-order boundary information for the pullback is in fact
known: use the rays along the boundary. Initialize at the vertex
with the gauge given by late extension from one angle. If we used
each ray's own angle, this would align the marked frames exactly.
By angle independence at first order at the vertex, we thus have
the correct alignment to first order everywhere along the ray.

Consequently we have the stationary curvature data on the cone
boundary. So by the energy argument we have the stationary
connection throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Coord Cartan NP NP.G Stage
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {x : V 4}

abbrev span01 := Icc (0 : ℝ) 1
lemma ini : 0 ∈ span01 := left_mem_Icc.mpr zero_le_one
lemma fin : 1 ∈ span01 := right_mem_Icc.mpr zero_le_one

def Passes (w : CapWing) (B : Conn) (x : V 4) (p : Pairing) :=
  (odeC (thread w B x)).Lives 0 p 1

def beam (w : CapWing) (B : Conn) (p : Pairing) (x) :=
  (odeC (thread w B x)).flow 0 p 1

namespace Passes
variable {w : CapWing} {B : Conn} {p : Pairing} (h : Passes w B x p)
include h

lemma eq_flow {t : ℝ} (ht : t ∈ span01) :
    beam w B p (t • x) = (odeC (thread w B x)).flow 0 p t := by
  have eq : thread w B (t • x) = warp (thread w B x) (fun s => s * t) := by
    funext y
    simp only [warp, thread, deriv_mul_const_field, deriv_id'', one_mul, evalOne_smul, smul_smul,
      field_scale]
  have hit : MapsTo (fun s => s * t) span01 ((odeC (thread w B x)).life 0 p) := by
    intro s hs
    exact (odeC_good _).uIcc_life h
      (Icc_subset_uIcc ⟨mul_nonneg hs.1 ht.1,
        (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩)
  rw [beam, eq]
  have z := (odeC_good _).eq_of_sol isPreconnected_Icc
    (flow_sol (fun _ _ => contDiffAt_id.mul contDiffAt_const) hit) ini fin
  simpa only [id_eq, Function.comp_apply, zero_mul, Evolution.flow_self, one_mul] using z

lemma apex : beam w B p 0 = p := by
  simpa only [zero_smul, Evolution.flow_self] using h.eq_flow ini

lemma sol : (odeC (thread w B x)).Sol (fun t => beam w B p (t • x)) span01 :=
  let g := odeC_good (thread w B x)
  g.congr (g.mono (g.sol_flow 0 p) (Icc_subset_uIcc.trans (g.uIcc_life h)))
    fun _ => h.eq_flow

lemma euler (d : DifferentiableAt ℝ (beam w B p) x) :
    fderiv ℝ (beam w B p) x x =
      cartanField (pot w (beam w B p x).1) (evalOne (B x) x) (beam w B p x).2 := by
  rw [← one_smul ℝ x] at d
  have e := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one _ fin)
    (ray_deriv d).hasDerivWithinAt (h.sol _ fin).2
  simpa only [thread, one_smul] using e

lemma gauge [GaugeAPI] (ga : IsGauge p.2)
    (hw : ∀ t ∈ span01, Regular (pot w) 1 (beam w B p (t • x)).1)
    (hb : ∀ t ∈ span01, Regular B 1 (t • x)) :
    IsGauge (beam w B p x).2 := by
  let z (t : ℝ) := beam w B p (t • x)
  have dz t (ht : t ∈ span01) := (h.sol t ht).2
  have g0 : IsGauge (z 0).2 := by simpa only [z, zero_smul, h.apex]
  suffices IsGauge (z 1).2 from by simpa only [z, one_smul]
  refine isGauge_of_ode (a := fun t => pot w (z t).1)
    (B := fun t => evalOne (B (t • x)) x) (H := fun t => (z t).2)
    ordConnected_Icc ?_ ?_ (fun t ht => (hw t ht).good)
    (fun t ht => skew_evalOne _ (hb t ht).good.sk _) (fun t ht => (dz t ht).snd)
    ini g0 1 fin
  · intro t ht
    exact (hw t ht).cd.continuousAt.tendsto.comp (dz t ht).continuousWithinAt.fst
  · intro t ht
    have d : ContDiffAt ℝ 1 (fun r => B (r • x)) t :=
      (hb t ht).cd.comp (f := fun r => r • x) t (contDiffAt_id.smul contDiffAt_const)
    exact (cd_evalOne d contDiffAt_const).continuousAt.continuousWithinAt

end Passes

def linked (A : Conn) (z : V 4 → Pairing) :=
  changeGauge (Cartan.pullback A (fun x => (z x).1)) (fun x => (z x).2)

section

variable {z : V 4 → Pairing}

lemma chain (A : Conn) (v)
    (d : DifferentiableAt ℝ z x) (g : IsGauge (z x).2) :
    (fderiv ℝ z x v).2 = (z x).2 * evalOne (A (z x).1) (fderiv ℝ z x v).1 -
      evalOne (linked A z x) v * (z x).2 := by
  have e1 : (fderiv ℝ z x v).1 = jacmat (fun x => (z x).1) x *ᵥ v := by
    rw [jacmat_mulVec, fderiv.fst d]; rfl
  have e2 : (fderiv ℝ z x v).2 = fderiv ℝ (fun x => (z x).2) x v := by
    rw [fderiv.snd d]; rfl
  rw [e1, e2, ← evalOne_pullback (y := fun x => (z x).1) (x := x), fderiv_apply_eq_sum_pd]
  simp only [linked, evalOne, Finset.sum_mul, smul_mul_assoc, changeGauge_mul
      (H := fun x => (z x).2) g.det_ne, smul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_smul_comm]
  abel

variable {A : Conn}

lemma chained {v M} (d : DifferentiableAt ℝ z x) (g : IsGauge (z x).2)
    (e : fderiv ℝ z x v = cartanField (A (z x).1) M (z x).2) :
    evalOne (linked A z x) v = M := by
  have k := chain A v d g
  rw [e] at k
  have q : evalOne (linked A z x) v * (z x).2 = M * (z x).2 := sub_right_inj.mp k.symm
  have i := isUnit_iff_ne_zero.mpr g.det_ne
  rw [← Matrix.mul_nonsing_inv_cancel_right _ (evalOne ..) i, q,
    Matrix.mul_nonsing_inv_cancel_right _ _ i]

lemma drive [GaugeAPI] (d : DifferentiableAt ℝ z x) (g : ∀ᶠ q in 𝓝 x, IsGauge (z q).2)
    (ha : Good (A (z x).1)) (hb : Good (linked A z x)) (v) :
    fderiv ℝ z x v = cartanField (A (z x).1) (evalOne (linked A z x) v) (z x).2 := by
  obtain ⟨c, t, rfl, dl⟩ : ∃ c : ℝ → V 4, ∃ t, x = c t ∧ HasDerivAt c v t :=
    ⟨_, 0, (AffineMap.lineMap_apply_zero x (v + x)).symm,
      by simpa only [add_sub_cancel_right] using
        AffineMap.hasDerivAt_lineMap (a := x) (b := v + x) (x := (0 : ℝ))⟩
  have h := chain A v d g.self_of_nhds
  have m : HasDerivAt (fun u => (z (c u)).2) (fderiv ℝ z (c t) v).2 t :=
    (d.hasFDerivAt.comp_hasDerivAt t dl).snd
  rw [h] at m
  have k := eq_cartanVel (mem_univ t) uniqueDiffWithinAt_univ ha (skew_evalOne _ hb.sk v)
    ((dl.continuousAt.tendsto.eventually g).filter_mono nhdsWithin_le_nhds)
    m.hasDerivWithinAt
  rw [cartanField, ← k]
  exact Prod.ext rfl h

end

lemma all_times {ι : Type} {l : Filter ι} {P : ι → ℝ → Prop}
    (h : ∀ t ∈ span01, ∀ᶠ p in l ×ˢ 𝓝 t, P p.1 p.2) :
    ∀ᶠ i in l, ∀ t ∈ span01, P i t := by
  refine isCompact_Icc.induction_on (p := fun K => ∀ᶠ i in l, ∀ t ∈ K, P i t)
    (by simp) (fun _ _ e g => g.mono fun _ hi t ht => hi t (e ht))
    (fun _ _ a b => (a.and b).mono fun _ hi t ht => ht.elim (hi.1 t) (hi.2 t)) ?_
  intro t ht
  obtain ⟨_, ha, K, hk, e⟩ := mem_prod_iff.mp (h t ht)
  exact ⟨K, mem_nhdsWithin_of_mem_nhds hk, mem_of_superset ha fun i hi r hr => e (a := (i,r)) ⟨hi,hr⟩⟩

variable {S : Stage} {R : ℝ}

lemma all_passages [Chords S] {P : S.Ix → V 4 → Prop}
    (h : ∀ t ∈ span01, ∀ᶠ p in S.ends ×ˢ 𝓝 (t • x), P p.1 p.2) :
    ∀ᶠ p in S.ends ×ˢ 𝓝 x, ∀ t ∈ span01, P p.1 (t • p.2) :=
  all_times fun t ht =>
    ((tendsto_fst.comp tendsto_fst).prodMk
      (tendsto_snd.smul (tendsto_snd.comp tendsto_fst))).eventually (h t ht)

namespace Sheet

variable {w : CapWing} (s : Sheet w R)

def ref (x : V 4) : Pairing := (s.Y x, 1)

lemma link_ref : linked (pot w) s.ref = s.model := changeGauge_one _

structure Near (s : Sheet w R) (x : V 4) : Prop where
  cd : ContDiffAt ℝ 2 s.Y x
  room : Clear w (s.Y x)
  model : Regular s.model 1 x

variable [GeometryAPI] (h : Plate w R)
include h

omit [GeometryAPI] in
lemma clear (hx : x ∈ s.bare) : Clear w (s.Y x) :=
  h.vacuum (s.Y_area (s.of_bare hx)) hx.2

lemma model_reg (hx : x ∈ s.bare) : Regular s.model ∞ x :=
  s.model_regular (s.of_bare hx) (s.clear h hx)

lemma near (hx : x ∈ s.bare) : ∀ᶠ q in 𝓝 x, Near s q :=
  let d := s.cdY' (s.of_bare hx)
  ((d.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by decide) |>.and
    (d.continuousAt.tendsto.eventually (s.clear h hx).near) |>.and
    (((s.model_reg h hx).of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).eventually (by decide))).mono
    fun _ e => ⟨e.1.1, e.1.2, e.2⟩

variable [GaugeAPI]

lemma along (hx : x ∈ s.bare) : ∀ᶠ q in 𝓝 x,
    (odeC (thread w s.model q)).Sol (fun t => s.ref (t • q)) span01 := by
  have k : ∀ᶠ q in 𝓝 x, ∀ t ∈ span01, Near s (t • q) :=
    all_times fun t ht => (tendsto_snd.smul tendsto_fst).eventually (s.near h (s.down hx ht))
  filter_upwards [k] with q hq
  intro t ht
  have m := hq t ht
  have d : DifferentiableAt ℝ s.ref (t • q) :=
    (m.cd.differentiableAt (by decide)).prodMk (differentiableAt_const _)
  refine ⟨thread_cd (m.room.reg.of_le (by decide)) m.model.cd, ?_⟩
  have e := drive d (.of_forall fun _ => isGauge_one) m.room.reg.good
    (by rw [s.link_ref]; exact m.model.good) q
  have z := ray_deriv d
  rw [e, s.link_ref] at z
  exact z.hasDerivWithinAt

lemma lives (hx : x ∈ s.bare) : Passes w s.model x (s.ref 0) := by
  have e := (odeC_good _).lives_of_sol isPreconnected_Icc (s.along h hx).self_of_nhds ini fin
  rwa [zero_smul] at e

lemma agrees (hx : x ∈ s.bare) : beam w s.model (s.ref 0) =ᶠ[𝓝 x] s.ref := by
  filter_upwards [s.along h hx] with q he
  have e := (odeC_good _).eq_of_sol isPreconnected_Icc he ini fin
  rwa [zero_smul, one_smul] at e

end Sheet

namespace Stage.Varies

lemma vehicle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : S.Ix → E → Fiber} {B H : S.Ix → E → Mat 6 6} {p}
    (ha : S.Varies a p) (hg : Good (a S.o p)) (hb : S.Varies B p) (hh : S.Varies H p) :
    S.Varies (fun i z => cartanField (a i z) (B i z) (H i z)) p :=
  (ha.pair (hb.pair hh)).post
    (cd_cartanField contDiffAt_fst hg.det_coframe contDiffAt_snd.fst contDiffAt_snd.snd)

lemma jac {y : S.Ix → V 4 → V 4} (hy : S.Varies y x) :
    S.Varies (fun i => jacmat (y i)) x :=
  .mat fun k j => (hy.pd j).app k

lemma link {A : S.Ix → Conn} {z : S.Ix → V 4 → Pairing}
    (hz : S.Varies z x) (ha : S.Varies A (z S.o x).1) (g : IsGauge (z S.o x).2) :
    S.Varies (fun i => linked (A i) (z i)) x :=
  .pi fun k => ((hz.snd.mm (.sum fun j => ((hz.fst.jac.elem j k).smul
    ((hz.fst.andThen ha).app j)))).sub (hz.snd.pd k)).mm (hz.snd.mi g.det_ne)

end Stage.Varies

/-! ## Varying Adjoined Geometry -/

/-- Everything needed here about the fields through the bare bulk. -/
structure Room (S : Stage) [Chords S] (w : S.Ix → CapWing) (p : V 4) : Prop where
  regG : S.Varies (fun i => (w i).c.g) p
  regΩ : S.Varies (fun i => (w i).c.Ω) p
  through : ∀ᶠ z in S.ends ×ˢ 𝓝 p, Clear (w z.1) z.2

structure Survey (S : Stage) [Chords S] (w : S.Ix → CapWing) (R : ℝ)
    extends Portrait S w R where
  s : Sheet (w S.o) R
  room {p : V 4} : p ∈ (w S.o).K → p ≠ 0 → Room S w p

variable [Chords S] {w : S.Ix → CapWing}

namespace Room
variable {p : V 4} (h : Room S w p)
include h

lemma here : Clear (w S.o) p := (S.here h.through.curry).self_of_nhds

lemma regPot : S.Varies (fun i => pot (w i)) p :=
  h.regG.potential h.here.sliced
lemma regLamp : S.Varies (fun i => lamp (w i)) p :=
  h.regG.tractor h.regΩ h.here.sliced

end Room

namespace Survey
variable (a : Survey S w R)

def fire (i : S.Ix) (d : V 4 × Pairing) :=
  beam (w i) a.s.model d.2 d.1

lemma atY (hx : x ∈ a.s.bare) : Room S w (a.s.Y x) :=
  a.room (a.s.Y_K hx.1) hx.2

section
variable [GeometryAPI]

lemma vehicle {p : (V 4 × Pairing) × ℝ × Pairing}
    (hx : p.2.1 • p.1.1 ∈ a.s.bare) (hz : Room S w p.2.2.1) :
    S.Varies (fun i d => thread (w i) a.s.model d.1.1 d.2) p :=
  let u : S.Varies (fun _ d => d) p := Varies.id
  let m := (u.snd.fst.smul u.fst.fst).post (a.s.model_reg a.toPlate hx).cd
  (u.snd.snd.fst.andThen hz.regPot).vehicle hz.here.reg.good
    (m.slotOne u.fst.fst) u.snd.snd.snd

lemma can_fire [GaugeAPI] (hx : x ∈ a.s.bare) :
    S.Varies a.fire (x, a.s.ref 0) ∧
    ∀ᶠ d in S.ends ×ˢ 𝓝 (x, a.s.ref 0), Passes (w d.1) a.s.model d.2.1 d.2.2 := by
  have hl := a.s.lives a.toPlate hx
  have i : S.Varies (fun _ q => ((0 : ℝ), q.2, (1 : ℝ))) (x,a.s.ref 0) :=
    .pair .const (Varies.id.snd.pair .const)
  obtain ⟨hv, hm⟩ := i.solve
    (v := fun i (q : V 4 × Pairing) => thread (w i) a.s.model q.1) hl (fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have hs := a.s.down hx ht
    rw [← hl.eq_flow ht, (a.s.agrees a.toPlate hs).self_of_nhds]
    apply a.vehicle
    · exact hs
    · exact (a.atY hs))
  have k := ((S.lim_i.comp tendsto_fst).prodMk (tendsto_snd.prodMk_nhds
    (S.lim_t.comp tendsto_fst))).eventually hm
  exact ⟨hv, k⟩

end

/-! ## Development from one angle -/

def north : V 3 := dir 1
lemma north_rad : rad north = 1 := rad_dir one_ne_zero

open Late

def start (_ : Survey S w R) (n : V 3) (i : S.Ix) : Pairing :=
  (Late.point (w i) R (tx 0 north), Portrait.beacon w R i (tx 0 n))

def track (i : S.Ix) (x) := a.fire i (x, a.start north i)
def y (i : S.Ix) (x) := (a.track i x).1
def H (i : S.Ix) (x) := (a.track i x).2
def B (i : S.Ix) := linked (pot (w i)) (a.track i)
def I (i : S.Ix) (x) := a.H i x *ᵥ lamp (w i) (a.y i x)

variable {n : V 3}
lemma crest (hn : rad n = 1) : tx 0 n ∈ Late.crest := ⟨tx_mem_cyl.mpr hn, rfl⟩

variable [GeometryAPI]

lemma reg_start (hn : rad n = 1) :
    S.Varies (fun i (_ : V 4) => a.start n i) x :=
  (Varies.const.andThen (a.series.reg_point (crest_lit (crest north_rad)))).pair
    (Varies.const.andThen (a.v_beacon (crest_lit (crest hn))))

variable [GAPI]

lemma base_start (hn : rad n = 1) : a.start n S.o = a.s.ref 0 := by
  rw [start, point_tip a.reads (crest north_rad), Portrait.beacon,
    target_self a.reads (crest_lit (crest hn)), Sheet.ref, a.s.Y0 a.toPlate]

variable [GaugeAPI]

lemma passes (hn : rad n = 1) (hx : x ∈ a.s.bare) :
    ∀ᶠ q in S.ends ×ˢ 𝓝 x, Passes (w q.1) a.s.model q.2 (a.start n q.1) :=
  (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds
    ((a.reg_start hn (x := x)).ends.tendsto))).eventually
    (by rw [a.base_start hn]; exact (a.can_fire hx).2)

lemma reg_track (hx : x ∈ a.s.bare) : S.Varies a.track x :=
  (Varies.id.pair (a.reg_start north_rad)).andThen
    (g := a.fire) (by rw [a.base_start north_rad]; exact (a.can_fire hx).1)

lemma reg_y (hx : x ∈ a.s.bare) : S.Varies a.y x := (a.reg_track hx).fst
lemma reg_H (hx : x ∈ a.s.bare) : S.Varies a.H x := (a.reg_track hx).snd

lemma base_near (hx : x ∈ a.s.bare) : a.track S.o =ᶠ[𝓝 x] a.s.ref := by
  change beam _ _ (a.start north S.o) =ᶠ[𝓝 x] _
  rw [a.base_start north_rad]
  exact a.s.agrees a.toPlate hx

lemma base_y (hx : x ∈ a.s.bare) : a.y S.o =ᶠ[𝓝 x] a.s.Y :=
  (a.base_near hx).mono fun _ e => congrArg Prod.fst e

lemma base_H (hx : x ∈ a.s.bare) : a.H S.o =ᶠ[𝓝 x] fun _ => 1 :=
  (a.base_near hx).mono fun _ e => congrArg Prod.snd e

lemma atTrack (hx : x ∈ a.s.bare) : Room S w (a.y S.o x) := by
  rw [(a.base_y hx).self_of_nhds]; exact a.atY hx

lemma reg_B (hx : x ∈ a.s.bare) : S.Varies a.B x := by
  have g : IsGauge (a.H S.o x) := by rw [(a.base_H hx).self_of_nhds]; exact isGauge_one
  exact (a.reg_track hx).link (a.atTrack hx).regPot g

lemma reg_I (hx : x ∈ a.s.bare) : S.Varies a.I x :=
  (a.reg_H hx).mv ((a.reg_y hx).andThen (a.atTrack hx).regLamp)

structure Here (i : S.Ix) (x : V 4) : Prop where
  safe : Passes (w i) a.s.model x (a.start north i)
  clear : Clear (w i) (a.y i x)
  cd : ContDiffAt ℝ 3 (a.track i) x
  det : (jacmat (a.y i) x).det ≠ 0
  launch : IsGauge (a.start north i).2
  model : Regular a.s.model 1 x

lemma here (hx : x ∈ a.s.bare) :
    ∀ᶠ q in S.ends ×ˢ 𝓝 x, a.Here q.1 q.2 := by
  have y := a.reg_y hx
  have d : (jacmat (a.y S.o) x).det ≠ 0 := by
    rw [(a.base_y hx).jacmat_eq]; exact a.s.detY (a.s.of_bare hx)
  filter_upwards [a.passes north_rad hx,
    (tendsto_fst.prodMk y.ends.tendsto).eventually (a.atTrack hx).through,
    (a.reg_track hx).ends.eventually_contDiffAt (k := 3) (by decide) (by decide),
    y.jac.ends.tendsto.matrix_det.eventually (eventually_ne_nhds d),
    tendsto_fst.eventually a.end_reads, tendsto_snd.eventually (a.s.near a.toPlate hx)]
    with q safe clear cd det read near
  exact ⟨safe, clear, cd, det, target_gauge read a.reads (crest north_rad), near.model⟩

lemma survives (hx : x ∈ a.s.bare) :
    ∀ᶠ q in S.ends ×ˢ 𝓝 x, a.Here q.1 q.2 ∧ IsGauge (a.H q.1 q.2) := by
  filter_upwards [a.here hx, all_passages (P := a.Here)
    (fun _ ht => a.here (a.s.down hx ht))] with q h r
  exact ⟨h, h.safe.gauge h.launch
    (fun t ht => (r t ht).clear.reg.of_le (by decide)) (fun t ht => (r t ht).model)⟩

structure Witness (i : S.Ix) (x : V 4) : Prop extends a.Here i x where
  patch : ∀ᶠ q in 𝓝 x, IsGauge (a.H i q)
  radial : (fun q => evalOne (a.B i q) q) =ᶠ[𝓝 x] fun q => evalOne (a.s.model q) q

lemma witnesses (hx : x ∈ a.s.bare) : ∀ᶠ i in S.ends, a.Witness i x := by
  filter_upwards [(a.survives hx).curry] with i hi
  refine ⟨hi.self_of_nhds.1, hi.mono (fun _ => And.right), ?_⟩
  filter_upwards [hi] with q h
  have d := h.1.cd.differentiableAt (by decide)
  exact chained d h.2 (h.1.safe.euler d)

end Survey

namespace Survey.Witness

variable {a : Survey S w R} {i : S.Ix} (h : a.Witness i x)
include h

lemma map_cd : ContDiffAt ℝ 3 (a.y i) x := h.cd.fst
lemma H_cd : ContDiffAt ℝ 3 (a.H i) x := h.cd.snd
lemma gauge : IsGauge (a.H i x) := h.patch.self_of_nhds

lemma ratio :
    omegaOf (a.I i) x = factor (a.H i x) * (w i).c.Ω (a.y i x) := by
  rw [omegaOf, I, h.gauge.top, ← light]
  rfl

variable [GeometryAPI] [GaugeAPI]

lemma law : Law (a.B i) (a.I i) x :=
  (h.clear.law.rechart h.map_cd h.det).change h.H_cd h.patch

lemma drive_eq (v) :
    fderiv ℝ (a.track i) x v =
      cartanField (pot (w i) (a.y i x)) (evalOne (a.B i x) v) (a.H i x) :=
  drive (h.cd.differentiableAt (by decide)) h.patch h.clear.reg.good h.law.regular.good _

omit [GaugeAPI] in
lemma shape : metric (a.B i x) =
    factor (a.H i x)^2 • Coord.pullback (a.y i) (w i).c.g x := by
  change metric (changeGauge (Cartan.pullback (pot (w i)) (a.y i)) (a.H i) x) = _
  rw [metric_changeGauge (skew_pullback h.clear.reg.good.sk)
    (h.H_cd.differentiableAt (by decide)) h.patch, metric_pullback, h.clear.shape]
  rfl

omit [GaugeAPI] in
lemma physical :
    Coord.pullback (a.y i) (w i).c.physical x =
      (omegaOf (a.I i) x)⁻¹ ^ 2 • metric (a.B i x) := by
  rw [h.shape, h.ratio, mul_inv_rev, mul_pow, inv_pow (factor _), ← smul_smul,
    inv_smul_smul₀ (pow_ne_zero _ h.gauge.factor_ne)]
  simp only [Coord.pullback, Cap.physical, pull, Matrix.mul_smul, Matrix.smul_mul]

lemma view_eq (j k) :
    Linear.fml a.B i x j k = view (pot (w i)) (a.track i x)
      (coframe (a.B S.o x) *ᵥ Linear.basis j) (coframe (a.B S.o x) *ᵥ Linear.basis k) :=
  spine_view (h.clear.reg.of_le (by decide)) (h.map_cd.of_le (by decide))
    (h.H_cd.of_le (by decide)) h.det h.patch _ _ _

end Survey.Witness

namespace Survey

variable (a : Survey S w R) {n : V 3} {u : ℝ}
variable [GeometryAPI] [GaugeAPI] [GAPI]

lemma root (hx : x ∈ a.s.bare) : a.Witness S.o x := S.here (a.witnesses hx)

lemma shadow (hn : rad n = 1) (hx : a.s.point n u ∈ a.s.bare) :
    (fun i => a.fire i (a.s.point n u, a.start n i))
      =ᶠ[S.ends] (fun i => look (w i) (w S.o) R (tx u n)) := by
  filter_upwards [a.end_reads, (a.passes hn hx).curry] with i hi hm
  have hl := hm.self_of_nhds
  rw [start, Late.point_tip hi (crest north_rad)] at hl ⊢
  exact a.s.align hi a.reads hn u hl

lemma coincides (hn : rad n = 1) (hx : a.s.point n u ∈ a.s.bare) :
    a.track S.o (a.s.point n u) = look (w S.o) (w S.o) R (tx u n) := by
  rw [track, a.base_start north_rad, ← a.base_start hn]
  exact S.here (a.shadow hn hx)

variable [SecondAPI]

omit [GaugeAPI] in
lemma start_common :
    ∃ v, ∀ n, rad n = 1 → S.Has (a.start n) v := by
  refine ⟨(S.dot (fun i => Late.point (w i) R) (tx 0 north),
    S.dot (Portrait.beacon w R) (tx 0 north)), fun n hn => ?_⟩
  rw [a.dot_eq north_rad hn]
  exact (a.series.reg_point (Late.crest_lit (crest north_rad))).has.pair
    (a.v_beacon (Late.crest_lit (crest hn))).has

lemma shot_common (hx : x ∈ a.s.bare) :
    ∃ v, ∀ n, rad n = 1 → S.Has (fun i => a.fire i (x, a.start n i)) v := by
  obtain ⟨v, hv⟩ := a.start_common
  refine ⟨fderiv ℝ (a.fire S.o) (x, a.s.ref 0) (0,v) + S.dot a.fire (x, a.s.ref 0), fun n hn => ?_⟩
  rw [← a.base_start hn]
  exact (Has.const.pair (hv n hn)).through (by rw [a.base_start hn]; exact (a.can_fire hx).1.sec)

lemma marking (hn : rad n = 1) (hx : a.s.point n u ∈ a.s.bare) :
    S.Has (fun i => a.track i (a.s.point n u))
      (S.dot (fun i => look (w i) (w S.o) R) (tx u n)) := by
  obtain ⟨v, h⟩ := a.shot_common hx
  rw [← (h n hn).eq (a.reg_look (tx_mem_cyl.mpr hn)).has (a.shadow hn hx)]
  exact h _ north_rad

lemma rim_stationary (hn : rad n = 1) :
    S.Still (fun i => a.track i (a.s.Z (tx 0 ((10*R) • n)))) := by
  have hx : a.s.point n (first R) ∈ a.s.bare :=
    a.s.in_bare ((a.bent_cut (nz hn)).mpr le_rfl)
      (a.face_ne_zero (a.maps (first R) (nz hn)).1)
  have hz : tx (first R) n ∈ cyl := tx_mem_cyl.mpr hn
  have m := a.marking hn hx
  rw [Sheet.point, Plate.rim_cut, dir_eq hn, (a.reg_look hz).has.zero
    (c := (tx 0 ((10*R) • n),1)) ?_] at m
  · exact m
  · filter_upwards [a.end_reads] with i hi
    rw [look, cut_tx, Plate.rim_cut, dir_eq hn, hi.rim_lens a.reads hz rfl]

variable [YMAPI]

lemma boundary_clear (hx : x ∈ a.s.bare) (hf : x ∈ scri) (hn : x ≠ 0) :
    S.Still (fun i => Linear.fml a.B i x) := by
  obtain ⟨u, n, hne, e⟩ := a.s.covers a.toPlate hf hn
  have ex : a.s.point (dir n) u = x := by rw [Sheet.point, cut_dir]; exact e
  clear e
  subst x
  have h := rad_dir hne
  have v := a.still_view_of (tx_mem_cyl.mpr h)
    (fun i => a.track i _) (a.coincides h hx) (a.marking h hx)
  exact Has.pi fun j => Has.pi fun k => (v _ _).has.congr
    ((a.witnesses hx).mono fun i w => (w.view_eq j k).symm)

omit [SecondAPI] [YMAPI] in
lemma reg_fml (hx : x ∈ a.s.bare) : S.Varies (Linear.fml a.B) x :=
  Linear.fml_reg (a.reg_B hx) (a.root hx).law.regular.good

lemma boundary (hx : x ∈ a.s.bare) (hf : x ∈ scri) :
    S.Still (fun i => Linear.fml a.B i x) := by
  rcases ne_or_eq x 0 with hn|rfl
  · exact a.boundary_clear hx hf hn
  apply (a.reg_fml hx).still_iff.mpr
  apply tendsto_nhds_unique_of_frequently_eq
    (a.reg_fml hx).dot_cd.continuousAt tendsto_const_nhds
  have e : ∀ᶠ y : V 4 in 𝓝 0, y 0 < seam :=
    (continuous_apply 0).continuousAt.eventually (gt_mem_nhds seam_pos)
  refine ((Face.frequent hf).and_eventually e).mono ?_
  rintro y ⟨⟨hy, hn⟩, ht⟩
  have m := a.s.bare_of_lt hy.1.le ht
  exact (a.reg_fml m).still_iff.mp (a.boundary_clear m hy hn)

lemma test : Linear.Test a.s.bare a.B where
  reg _ := a.reg_B
  solves _ hx := (a.witnesses hx).mono fun _ h =>
    ⟨h.law.regular, h.law.vac.normal.k, h.law.vanishes, h.radial.trans (a.root hx).radial.symm⟩
  boundary _ hx hf :=
    a.boundary hx ⟨hf, hx.1.2.trans_lt (by unfold seam topTime; norm_num)⟩

omit [YMAPI] [SecondAPI] in
lemma base_shape (hx : x ∈ a.s.bare) :
    Coord.pullback a.s.Y (w S.o).c.g x = metric (a.B S.o x) := by
  rw [(a.root hx).shape, (a.base_H hx).self_of_nhds, factor_one, one_pow, one_smul,
    Coord.pullback, Coord.pullback, (a.base_y hx).self_of_nhds, (a.base_y hx).jacmat_eq]

variable [EnergyAPI]

lemma rigidity (hx : x ∈ a.s.bare) : S.Still (fun i => a.B i x) := by
  have e := (a.s.radial_unique a.toPlate
    (a.test.bounds (fun _ => a.base_shape)) hx).2
  exact (a.reg_B hx).still_iff.mpr (congrArg Linear.unbox1 e)

omit [YMAPI] [SecondAPI] [EnergyAPI] in
lemma apex_I : S.Still (fun i => a.I i 0) := by
  apply Still.of_const (c := lamp (w S.o) (Late.point (w S.o) R (tx 0 north)))
  filter_upwards [a.end_reads, a.witnesses a.s.zero] with i hi k
  have he : a.track i 0 = a.start north i := k.safe.apex
  rw [I, H, y, he]
  exact Late.target_lamp hi a.reads (Late.crest_lit (crest north_rad))

lemma still_I (hx : x ∈ a.s.bare) : S.Still (fun i => a.I i x) := by
  rw [← one_smul ℝ x]
  refine propagate (c := fun t => t • x) (c' := fun _ => x)
    (fun i p => -(evalOne (a.B i (p.1 • x)) x *ᵥ p.2)) isPreconnected_Icc
    (fun t _ => by simpa using (hasDerivAt_id' t).smul_const x)
    (fun _ ht => a.reg_I (a.s.down hx ht)) ?_ ?_ ?_ ini (by simpa using a.apex_I) fin
  · intro t ht
    exact ((((Varies.id.fst.smul .const).andThen (a.reg_B (a.s.down hx ht))).slotOne
      .const).mv Varies.id.snd).neg
  · intro t ht
    exact ((a.rigidity (a.s.down hx ht)).post
      ((cd_evalOne contDiffAt_id contDiffAt_const).matrix_mulVec contDiffAt_const)).neg
  · intro t ht
    refine .of_const (c := 0) ((a.witnesses (a.s.down hx ht)).mono fun i hi => ?_)
    simp only
    rw [sub_neg_eq_add, ← eval_D, hi.law.vac.parallel]
    simp [evalOne]

lemma still_pull (hx : x ∈ a.s.bare) (hΩ : (w S.o).c.Ω (a.s.Y x) ≠ 0) :
    S.Still (fun i => Coord.pullback (a.y i) (w i).c.physical x) := by
  have hn : omegaOf (a.I S.o) x ≠ 0 := by
    rw [(a.root hx).ratio, (a.base_y hx).self_of_nhds]
    exact mul_ne_zero (a.root hx).gauge.factor_ne hΩ
  have v : S.Still (fun i => omegaOf (a.I i) x) := (a.still_I hx).app 0
  exact ((v.post ((contDiffAt_id.inv hn).pow 2)).smul
    ((a.rigidity hx).post (cd_metric contDiffAt_id))).agree
      ((a.witnesses hx).mono fun _ h => h.physical.symm)

lemma chain_still {c : ℝ → V 4} {U : Set ℝ} (hU : IsPreconnected U)
    (d : ∀ t ∈ U, ContDiffAt ℝ ∞ c t) (m : ∀ t ∈ U, c t ∈ a.s.bare)
    (still : ∀ t ∈ U, S.Still (fun i => pot (w i) (a.y S.o (c t))))
    {r t} (hr : r ∈ U) (h : S.Still (fun i => a.track i (c r))) (ht : t ∈ U) :
    S.Still (fun i => a.track i (c t)) := by
  refine propagate
    (fun i d => cartanField (pot (w i) d.2.1)
      (evalOne (a.B i (c d.1)) (deriv c d.1)) d.2.2)
    hU (fun t ht => ((d t ht).differentiableAt (by decide)).hasDerivAt)
    (fun _ ht => a.reg_track (m _ ht)) ?_ ?_ ?_ hr h ht
  · intro t ht
    have hx := m t ht
    have u : S.Varies (fun _ d => d) (t, a.track S.o (c t)) := Varies.id
    have dq : ContDiffAt ℝ ∞ (deriv c) t :=
      ((d t ht).fderiv_right (by decide)).clm_apply contDiffAt_const
    have k := a.atTrack hx
    exact (u.snd.fst.andThen k.regPot).vehicle k.here.reg.good
      (((u.fst.post (d t ht)).andThen (a.reg_B hx)).slotOne (u.fst.post dq)) u.snd.snd
  · intro t ht
    have hx := m t ht
    exact ((still t ht).pair (a.rigidity hx)).post
      (cd_cartanField contDiffAt_fst (a.atTrack hx).here.reg.good.det_coframe
        (cd_evalOne contDiffAt_snd contDiffAt_const) contDiffAt_const)
  · exact fun t ht => .of_const
      ((a.witnesses (m t ht)).mono fun _ k => sub_eq_zero.mpr (k.drive_eq _))

end Survey

/-- What we'll use from rigidity: in smoothly varying coordinates
(throughout the punctured cap), the physical metric is stationary.
Moreover we can pin this motion down on regions of a priori agreement
reached from the rim. -/
structure Pinned (S : Stage) [Chords S] (w : S.Ix → CapWing) (R : ℝ) where
  move : S.Ix → V 4 → V 4
  reg {p} : p ∈ (w S.o).K → p ≠ 0 → S.Varies move p
  base {p} : p ∈ (w S.o).K → p ≠ 0 → move S.o =ᶠ[𝓝 p] id
  metric {p} : p ∈ (w S.o).K → p ≠ 0 → (w S.o).c.Ω p ≠ 0 →
    S.Still (fun i => Coord.pullback (move i) (w i).c.physical p)
  fixed : V 4 → Prop
  pins {p} : fixed p → S.Still (fun i => move i p)
  rim {n} : rad n = 1 → fixed (tx 0 ((10*R) • n))
  reaches (c : ℝ → V 4) {U : Set ℝ} : IsPreconnected U →
    (∀ t ∈ U, ContDiffAt ℝ ∞ c t ∧ c t ∈ (w S.o).K ∧ c t ≠ 0 ∧
      ∀ᶠ i in S.ends, (w i).c.g =ᶠ[𝓝 (c t)] (w S.o).c.g) →
    ∀ {r}, r ∈ U → fixed (c r) → ∀ {t}, t ∈ U → fixed (c t)

theorem Survey.pinned [GeometryAPI] [GaugeAPI] [GAPI] [SecondAPI] [YMAPI] [EnergyAPI]
    (a : Survey S w R) : Nonempty (Pinned S w R) := by
  refine ⟨{ move := fun i => a.y i ∘ a.s.Z
            reg := fun hp hn => (Varies.fix (a.s.cdZ (.inl hp))).andThen (a.reg_y (a.s.in_bare hp hn))
            base := ?_
            metric := ?_
            fixed := fun p => S.Still (fun i => a.track i (a.s.Z p))
            pins := fun h => h.post contDiffAt_fst
            rim := a.rim_stationary
            reaches := ?_ }⟩
  · intro p hp hn
    exact ((a.base_y (a.s.in_bare hp hn)).comp_tendsto
      (a.s.cdZ (.inl hp)).continuousAt).trans (a.s.left (.inl hp))
  · intro p hp hn hΩ
    have hx := a.s.in_bare hp hn
    have e := a.still_pull hx (by rwa [a.s.YZ (.inl hp)])
    have g : S.Still (fun i =>
        Coord.pullback a.s.Z (Coord.pullback (a.y i) (w i).c.physical) p) :=
      e.post (contDiffAt_id.pull contDiffAt_const)
    exact g.agree ((a.witnesses hx).mono fun i hi =>
      (pullback_comp (hi.map_cd.differentiableAt (by decide))
        (d (a.s.cdZ (.inl hp))) _).symm)
  · intro c U hc h r hr hr' t ht
    have m t (ht : t ∈ U) := a.s.in_bare (h t ht).2.1 (h t ht).2.2.1
    refine a.chain_still (c := fun t => a.s.Z (c t)) hc
      (fun t ht => (a.s.cdZ (.inl (h t ht).2.1)).comp t (h t ht).1) m ?_ hr hr' ht
    intro u hu
    rw [(a.base_y (m u hu)).self_of_nhds, a.s.YZ (.inl (h u hu).2.1)]
    exact .of_const ((h u hu).2.2.2.mono fun _ e => (pot_congr e).self_of_nhds)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report
