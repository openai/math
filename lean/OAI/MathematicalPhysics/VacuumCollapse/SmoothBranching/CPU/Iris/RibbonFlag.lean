module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Iris.RibbonFlagMath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonGloss
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.BootStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Comp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.ExecVerifyAccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Exec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Polarization flags at stations

This is where the kinematic plans and gate algebra meet.

* At gates we take the prescribed frames and interpret the symbol bank
  in these frames.
* On a link we can choose flags by smooth Gram-Schmidt (based at the
  stable socket) in a neighborhood of the generic data.
* Thus we have regular flags: near-generic and with good twist control.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Iris

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll

section
open scoped Ultra.UPar
open Stab Code Ultra Param EAlg _root_.Matrix
open Hb (Cord Arm Socket)
open Cal (BootPlan BootPlanOK BootStrong BootSpecs)
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "ly" => Budget.level YY

section
variable [Built]

lemma cords {x : Hy Cord} (hx : Ev (x ∈ circuit.cords)) :
    (∃ a : Hy Arm, Ev (x = .arm a) ∧ Ev (a.gate ∈ circuit.gates)) ∨
      (∃ e : Hy Link, Ev (x = .link e) ∧ Ev (.link e .stable ∈ circuit.sockets)) := by
  have h : Ev ((∃ a, x = .arm a ∧ a.gate ∈ circuit.gates) ∨
      (∃ e, x = .link e ∧ .link e .stable ∈ circuit.sockets)) := by
    filter_upwards [hx] with i hi
    revert hi
    cases @x i with
    | arm a =>
      intro hi
      exact .inl ⟨a, rfl, (circuit.mem_arms.mp (circuit.arm_mem_cords.mp hi)).1⟩
    | link e =>
      intro hi
      exact .inr ⟨e, rfl, circuit.mem_sockets.mpr hi⟩
  rcases ev_or.mp h with h | h
  · obtain ⟨a, h⟩ := ev_exists.mp h
    exact .inl ⟨a, h.left, h.right⟩
  · obtain ⟨e, h⟩ := ev_exists.mp h
    exact .inr ⟨e, h.left, h.right⟩

end

lemma finite_std {α : Type*} [Finite α] (i : Hy α) : Std YY i :=
  (Std.const (Set.univ : Set α)).of_mem_finite (.of_forall Set.finite_univ)
    (.of_forall (Set.mem_univ _))

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {x p : Hy E}

lemma halo_iff (hp : Std YY p) :
    NearStd YY p x ↔ ‖x - p‖ ≺[ly] 1 := by
  simpa only [dist_eq_norm] using (NearStd.iff_dist (x := x) hp)

lemma halo_lip [NormedSpace ℝ E] [NormedSpace ℝ F] {f : Hy (E → F)}
    (sf : Std YY f) (hf : Ev (ContDiffAt ℝ 1 f p))
    (hx : NearStd YY p x) {y : Hy E} (hy : NearStd YY p y) :
    ‖f x - f y‖ ≲[ly] ‖x - y‖ :=
  halo_lipschitz
    (fun _ h => (((halo_iff hx.std).mpr h).nearJet (.const 1) sf (by simpa using hf)).jet)
    ((halo_iff hx.std).mp hx) ((halo_iff hx.std).mp hy)

end

/-! ## Regular variables on stations -/

section
variable [Bench] [Stock] [Cal.Device] [Cal.Program]

inductive Nice : Hy Station → Prop
  | baseline : Nice generic
  | tiny {q : Hy Req} : IsTiny q → Nice (factory q)

variable [Built]

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

structure Evenly (f : Hy (Station → E)) : Prop where
  near {s : Hy Station} : Nice s → NearStd YY (f generic) (f s)
  twist [Scale] {t u : Hy Trial} : Trial.Live t → Trial.Live u →
    Ev (t.Twist u (hh ^ (0.98 : ℝ))) →
    ‖f (factory t.req) - f (factory u.req)‖ ≲[sub] hh ^ (0.8 : ℝ)

namespace Evenly
variable {f : Hy (Station → E)} (hf : Evenly f)
include hf

lemma std : Std YY (f generic) := (hf.near .baseline).std

lemma prod {g : Hy (Station → F)} (hg : Evenly g) :
    Evenly (fun s => (f s, g s)) where
  near hs := (hf.near hs).prod (hg.near hs)
  twist ht hu e := (hf.twist ht hu e).max (hg.twist ht hu e)

lemma map [NormedSpace ℝ E] [NormedSpace ℝ F]
    {g : Hy (E → F)} (sg : Std YY g) (hg : Ev (ContDiffAt ℝ 1 g (f generic))) :
    Evenly (fun s => g (f s)) where
  near hs := (hf.near hs).map sg (hg.mono ContDiffAt.continuousAt)
  twist ht hu e := ((halo_lip sg hg (hf.near (.tiny ht.tiny))
      (hf.near (.tiny hu.tiny))).mono level_le_sub).trans (hf.twist ht hu e)

lemma congr {g : Hy (Station → E)} (he : Ev (f = g)) : Evenly g where
  near hs := by
    rw [halo_iff (hf.std.congr (he.mono fun e => congrFun e _))]
    have n := (halo_iff hf.std).mp (hf.near hs)
    refine Budget.Bound.trans_strict (.of_ev_eq ?_) n
    exact he.mono fun h => by rw [h]
  twist ht hu e := by
    refine Budget.Bound.trans (.of_ev_eq ?_) (hf.twist ht hu e)
    exact he.mono fun h => by rw [h]

end Evenly
end

/-! ## Face normals -/

section
open scoped Ultra.Grow
variable {f g : Hy Face}

lemma phase2 (h : SharpFace f) {x : Hy (V 4)} (hx : ‖x - f.center‖ ≺[ly] 1) :
    JetAt ly 2 1 f.phase x :=
  let ⟨_, sr, hr, h⟩ := h
  (h.phase _ ((OnPatch.small_lt hx sr hr).mono le_of_lt)).of_le (by upar)

lemma normal_diff (hf : SharpFace f) (hg : SharpFace g)
    (h : ‖f.center - g.center‖ ≺[ly] 1)
    {n : Hy ℕ} (hn : Ev (1 ≤ n)) :
    ‖f.normal - g.normal‖ ≲[ly]
      ‖f.center - g.center‖ + jnorm n (f.phase - g.phase) g.center := by
  have z {x : Hy (V 4)} : ‖x - x‖ ≺[ly] 1 := by
    simp only [sub_self, norm_zero]
    ugrow []
  have m : ‖fderiv ℝ f.phase f.center - fderiv ℝ f.phase g.center‖ ≲[ly]
      ‖f.center - g.center‖ :=
    halo_lipschitz (fun _ h => (phase2 hf h).fderiv) z h.norm_gap_symm
  have d : Ev (‖f.normal - g.normal‖ ≤
      ‖fderiv ℝ f.phase f.center - fderiv ℝ f.phase g.center‖ +
      jnorm n (f.phase - g.phase) g.center) := by
    filter_upwards [hn, (phase2 hf h.norm_gap_symm).cd, (phase2 hg z).cd] with _ hn hf hg
    calc
      _ ≤ ‖fderiv ℝ f.phase f.center - fderiv ℝ g.phase g.center‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
        simpa only [Pi.norm_single, norm_one, mul_one] using!
          (fderiv ℝ f.phase f.center - fderiv ℝ g.phase g.center).le_opNorm
            (Pi.single i 1)
      _ ≤ _ := by
        refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ f.phase g.center) _).trans
          (add_le_add le_rfl ?_)
        rw [← fderiv_sub (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
          ← norm_iteratedFDeriv_one]
        exact iteratedFDeriv_le_jnorm hn
  have j : Ev (0 ≤ jnorm n (f.phase - g.phase) g.center) := .of_forall (jnorm_nonneg ..)
  have l : Ev (0 ≤ ‖f.center - g.center‖) := .of_forall (norm_nonneg _)
  refine .norm_of_le d ?_
  ugrow [m, j, l]

lemma normal_near [Scale] (hf : SharpFace f) (hg : SharpFace g) {a : Hy ℝ}
    (h : ‖f.center - g.center‖ ≺[ly] 1)
    (d : NearFace f g a) :
    ‖f.normal - g.normal‖ ≲[sub] hh ^ a := by
  obtain ⟨_, sr, hr, d⟩ := d
  exact ((normal_diff hf hg h (by upar)).mono level_le_sub).trans
    (d.center.add (d.phase _ ((OnPatch.small_lt h.norm_gap_symm sr hr).mono le_of_lt)).2)

end

section
variable [Built] [BuiltOK]

lemma std_socket {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) : Std YY x :=
  (BuiltOK.std_layout.map (fun c => (c.sockets : Set Socket))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) hx

lemma std_gate {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) : Std YY g :=
  (BuiltOK.std_layout.map (fun c => (c.gates : Set Gate))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) hg

end

section
variable [Bench] [Stock] [Cal.Device] [Cal.Program] [Built] [Colors] [ColorsOK]

lemma Nice.color {s : Hy Station} (hs : Nice @s) : Colors.Good s := by
  cases hs with
  | baseline => exact ColorsOK.good_generic
  | tiny h => exact ColorsOK.good h

open Colors (face)

variable {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets))
include hx

lemma Nice.face_center {s : Hy Station} (hs : Nice s) :
    ‖(face s x 0).center - (face generic x 0).center‖ ≺[ly] 1 := by
  have z : tx 0 0 = (0 : V 4) := map_zero (txCLE 3)
  simpa only [Calendar.time_zero, z, add_zero] using hs.color.timing.near_face hx 0

lemma even_normal [BuiltOK] [StockOK] :
    Evenly (fun s => (face s x 0).normal) where
  near hs := by
    apply (halo_iff (by ustd [ColorsOK.std_face, StockOK.std_generic, std_socket hx])).mpr
    exact (normal_diff ((hs.color.at_cycle 0).sharp hx)
      ((Nice.baseline.color.at_cycle 0).sharp hx) (hs.face_center hx) (by upar)).trans_strict
      ((hs.face_center hx).add (hs.color.near_phase hx 0))
  twist ht hu e :=
    let nt := Nice.tiny ht.tiny; let nu := Nice.tiny hu.tiny
    normal_near ((nt.color.at_cycle 0).sharp hx) ((nu.color.at_cycle 0).sharp hx)
      ((nt.face_center hx).norm_gap_trans (nu.face_center hx).norm_gap_symm)
      ((ColorsOK.twist ht hu e).near hx 0)

end

open EAlg.Reduced

/-! ## A default pair on any socket -/

abbrev Spot := Ten ℝ × V 4

namespace Spot
variable (a : Spot)

abbrev u := a.1
abbrev k := a.2
abbrev g := mat (body a.u)
abbrev component (j : Fin 3) := sp a.k j

def prism (j : Fin 3) : Prism := (a.u, a.k, Spin.std j a.g (sp a.k))

structure Ok : Prop where
  good : Reduced.Good a.u
  wav : Bichar.Wav a.g a.k

def pick : Fin 3 := Classical.epsilon (a.component · ≠ 0)

lemma component_cd (j) : ContDiffAt ℝ 1 (fun a : Spot => a.component j) a :=
  contDiffAt_pi.mp contDiffAt_id.snd.sp j

lemma g_cd : ContDiffAt ℝ 1 g a :=
  mat.contDiff.contDiffAt.comp _ (body_cd contDiffAt_id.fst)

variable {a} (ha : a.Ok)
include ha

lemma Ok.pick_ne : a.component a.pick ≠ 0 :=
  Classical.epsilon_spec (Function.ne_iff.mp (ha.wav.sp_ne ha.good.sliced))

lemma Ok.prism_ok {j} (h : a.component j ≠ 0) : (a.prism j).Ok :=
  ⟨ha.good, ha.wav, Spin.std_pos ha.good.sliced h⟩

lemma Ok.prism_cd {j} (h : a.component j ≠ 0) :
    ContDiffAt ℝ 1 (fun a : Spot => a.prism j) a :=
  contDiffAt_id.fst.prodMk (contDiffAt_id.snd.prodMk
    ((Spin.contDiffAt_std ha.good.sliced h).comp (f := fun a : Spot => (a.g, sp a.k)) a
      (a.g_cd.prodMk contDiffAt_id.snd.sp)))

end Spot

lemma wav_of_symbol {u : Ten ℝ} {k : V 4}
    (hu : Reduced.Good u) (hc : bil (psym u) k k = 0)
    (ht : bil (psym u) (Pi.single 0 1) k < 0) :
    Bichar.Wav (mat (body u)) k := by
  unfold psym at *

  have hp := inv_pos.mpr hu.den_pos
  rw [bil, smul_mulVec, dotProduct_smul, smul_eq_mul] at hc ht
  rw [single_dotProduct, one_mul] at ht
  exact ⟨(mul_eq_zero.mp hc).resolve_left hp.ne',
    (mul_lt_mul_iff_right₀ hp).mp (by rwa [mul_zero])⟩

section
variable [Bench] [Scope] [Colors]
open Colors (face)

def spot [UIdx] (s : Station) (x : Socket) : Spot :=
  (Gloss.field s (face s x 0).center, (face s x 0).normal)

variable [Stock]

def pick [UIdx] (x : Socket) : Fin 3 := (spot generic x).pick

def simple [UIdx] (s : Station) (x : Socket) : Prism := (spot s x).prism (pick x)

variable [BootPlan] [Cal.Device] [Cal.Program] [Built]

variable [ColorsGloss]

lemma Nice.coat {s : Hy Station} (hs : Nice @s) : Gloss.Coat s := by
  cases hs with
  | baseline => exact ColorsGloss.gloss_generic
  | tiny h => exact ColorsGloss.gloss h

variable {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets))
include hx

lemma Nice.spot_ok {s : Hy Station} (hs : Nice s) : Ev (spot s x).Ok :=
  let l := (hs.coat.socket hx 0).center
  filter_all _ => ⟨¡l.good, wav_of_symbol ¡l.good ¡l.char ¡l.time⟩

lemma picked : Ev ((spot generic x).component (pick x) ≠ 0) :=
  (Nice.baseline.spot_ok hx).mono fun h => h.pick_ne

variable [StockOK] [BuiltOK] [ColorsOK]

lemma even_spot : Evenly (fun s => spot s x) :=
  Evenly.prod (f := fun s => Gloss.field s (face s x 0).center)
    { near := fun hs => (halo_iff (by
        unfold Gloss.field
        ustd [std_socket hx, StockOK.std_generic, ColorsOK.std_face])).mpr
          (hs.coat.near_face hx 0)
      twist := fun ht hu e => (ColorsGloss.twist ht hu e).face hx 0 }
    (even_normal hx)

lemma std_pick : Std YY (pick x) :=
  (even_spot hx).std.map Spot.pick

lemma Nice.component {s : Hy Station} (hs : Nice s) :
    (spot s x).component (pick x) ≐[ly] 1 :=
  (((even_spot hx).near hs).map ((std_pick hx).map (fun j a => Spot.component a j))
    (.of_forall fun {_} => (Spot.component_cd _ _).continuousAt)).order_one (picked hx)

lemma Nice.simple_ok {s : Hy Station} (hs : Nice s) :
    Ev (simple s x).Ok :=
  have hn := (hs.component hx).2.nz (.of_forall one_ne_zero)
  filter_all _ => (¡(hs.spot_ok hx)).prism_ok ¡hn

lemma even_simple : Evenly (fun s => simple s x) :=
  (even_spot hx).map ((std_pick hx).map (fun j a => Spot.prism a j))
    (filter_all _ => (¡(Nice.baseline.spot_ok hx)).prism_cd ¡(picked hx))

end

/-! ## Planned gate frames -/

section
def toBody (s : Pod) : Pod := (s.u, s.F, Real.exp (-size s.u) * s.b)

lemma toBody_cd (s) : ContDiffAt ℝ 1 toBody s :=
  contDiffAt_id.fst.prodMk (contDiffAt_id.snd.fst.prodMk
    ((size_cd contDiffAt_id.fst).neg.exp.mul contDiffAt_id.snd.snd))

variable [Bench] [Scope] [Colors]
open Colors (frame face)

def pod [UIdx] (s : Station) (g : Gate) : Pod :=
  toBody (Quad.bg s g 0, frame s g, Colors.scale s g)

variable [BootPlan] [Cal.Device] [Cal.Program] [Built] [Stock] [ColorsGloss]
variable {g : Hy Gate} (hg : Ev (g ∈ circuit.gates))
include hg

lemma Nice.pod_ok {s : Hy Station} (hs : Nice s) :
    Ev (pod s g).Ok :=
  filter_all _ => ⟨(¡hs.coat.at_mark) _ ¡hg _, Gloss.body_scale ((¡hs.coat.tetrad) _ ¡hg _)⟩

lemma even_pod [ColorsOK] [StockOK] [BuiltOK] : Evenly (fun s => pod s g) := by
  have sf := ColorsOK.std_frame
  have hs := ColorsOK.std_scale
  have sg := std_gate hg
  have su : Std YY (Quad.bg generic g 0) := by
    unfold Quad.bg
    ustd [sg, StockOK.std_generic, ColorsOK.std_mark]
  have u : Evenly (fun s => Quad.bg s g 0) :=
    ⟨fun h => (halo_iff su).mpr (h.coat.near_mark hg 0),
     fun ht hu e => (ColorsGloss.twist ht hu e).mark hg 0⟩
  have f : Evenly (fun s => frame s g) :=
    ⟨fun h => (halo_iff (by ustd [sg, StockOK.std_generic, sf])).mpr (h.color.near_frame hg),
     fun ht hu e => (ColorsOK.twist ht hu e).frame hg⟩
  have c : Evenly (fun s => Colors.scale s g) := by
    constructor
    · exact fun h => ⟨by ustd [sg, StockOK.std_generic, hs],
        (nearAt_real_iff (by ustd [sg, StockOK.std_generic, hs])).mpr (h.color.near_scale hg)⟩
    · exact fun ht hu e => ((ColorsOK.twist ht hu e).scale hg).abs
  exact (u.prod (f.prod c)).map (.const toBody) (.of_forall (toBody_cd _))

end

variable [WriterMap] [BootPlan]

def lamp [UIdx] (g : Gate) : Lamp := ⟨Cal.gatePattern g, Cal.gateKey g⟩

lemma lamp_good [BootPlanOK] [UIdx] (g) : (lamp g).Good :=
  BootPlanOK.patterns _

lemma strong [BootStrong] [UIdx] (g) : (lamp g).Strong :=
  BootStrong.strong _

lemma std_lamp [Built] [BuiltOK] [WriterOK] {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    Std YY (lamp g) := by
  unfold lamp
  ustd [std_gate hg, Cal.std_gatePattern, Cal.std_gateKey]

/-! ## Our flags -/

variable [Bench] [Scope] [Colors] [Stock]

/-- At link cords: default frame, using the stable socket.
At gates: frame and screen as planned.
We always use the logical normalization of the frequency
(before the scale adjustment at a transfer); this is harmless
for the flag itself. -/
def prism [UIdx] (s : Station) : Cord → Prism
  | .arm a => (lamp a.gate).prism (pod s a.gate) a.slot
  | .link e => simple s (.link e .stable)

@[instance_reducible]
def makeFlags : Flags where
  screen s x := (prism s x).e
  flag s x := (prism s x).flag

attribute [local instance] makeFlags

section
variable [Cal.Device] [Cal.Program] [Built]
variable [ColorsGloss] [BootPlanOK]
variable {g : Hy Gate}

lemma Nice.fit {s : Hy Station} (hs : Nice s) (hg : Ev (g ∈ circuit.gates)) :
    Ev ((lamp g).Fit (pod s g)) :=
  (hs.pod_ok hg).mono fun h => ⟨h, lamp_good _⟩

variable [ColorsOK] [BuiltOK] [StockOK]
variable {x : Hy Cord} (hx : Ev (x ∈ circuit.cords))
include hx

lemma Nice.prism_ok {s : Hy Station} (hs : Nice s) : Ev (prism s x).Ok := by
  rcases cords hx with ⟨a, h, hg⟩ | ⟨e, h, he⟩
  · exact filter_all _ => by rw [¡h]; exact (¡(hs.fit hg)).prism_ok _
  · exact filter_all _ => by rw [¡h]; exact ¡(hs.simple_ok he)

variable [WriterOK]

lemma even_prism : Evenly (fun s => prism s x) := by
  rcases cords hx with ⟨a, h, hg⟩ | ⟨e, h, he⟩
  · have sf := (std_lamp hg).map₂ (finite_std a.slot) (fun l i p => l.prism p i)
    exact ((even_pod hg).map sf ((Nice.baseline.fit hg).mono fun h => h.prism_cd _)).congr
      (h.mono fun h => by rw [h]; rfl)
  · exact (even_simple he).congr (h.mono fun h => by rw [h]; rfl)

lemma even_good : Evenly (fun s => (Flags.flag s x).good) :=
  (even_prism hx).map (.const (fun p : Prism => p.flag.good))
    ((Nice.baseline.prism_ok hx).mono Prism.Ok.good_cd)

lemma even_see : Evenly (fun s => (Flags.flag s x).see) :=
  (even_prism hx).map (.const (fun p : Prism => p.flag.see))
    ((Nice.baseline.prism_ok hx).mono Prism.Ok.see_cd)

lemma even_put : Evenly (fun s => (Flags.flag s x).put) :=
  (even_prism hx).map (.const (fun p : Prism => p.flag.put))
    ((Nice.baseline.prism_ok hx).mono Prism.Ok.put_cd)

lemma Nice.sound {s : Hy Station} (hs : Nice s) :
    PolFlag.Sound (Flags.flag s x) where
  ok := (hs.prism_ok hx).mono Prism.Ok.ok
  good := ((even_good hx).near hs).bound_norm
  see := ((even_see hx).near hs).bound_norm
  put := ((even_put hx).near hs).bound_norm

lemma twist [Scale] {t u : Hy Trial} (ht : Trial.Live t) (hu : Trial.Live u)
    (e : Ev (t.Twist u (hh ^ (0.98 : ℝ)))) :
    PolFlag.Close (Flags.flag (factory t.req) x) (Flags.flag (factory u.req) x) 0.8 where
  good := (even_good hx).twist ht hu e
  see := (even_see hx).twist ht hu e
  put := (even_put hx).twist ht hu e

end

/-! ## Kick at gates -/

open Colors (frame face)

section
omit [Stock]
variable [UIdx]

structure Lit (s : Station) (g : Gate) : Prop extends (lamp g).Fit (pod s g) where
  center (i) (hi : g.uses i) : (face s (.arm (.mk g i)) 0).center = Colors.mark s g 0
  phase (i) (hi : g.uses i) :
    (pod s g).Fᵀ *ᵥ (face s (.arm (.mk g i)) 0).normal =
      Cal.phaseRatio g i • (Iris.lamp g).pattern.phase i
  red (h : g.kind = .write) : (pod s g).Fᵀ *ᵥ Quad.slope s g 0 = Hb.red

namespace Lit
variable {s : Station} {g : Gate} (h : Lit s g)
include h

lemma recover (v) : ((pod s g).F⁻¹)ᵀ *ᵥ ((pod s g).Fᵀ *ᵥ v) = v := by
  rw [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ h.tetrad.orient.ne'.isUnit,
    transpose_one, one_mulVec]

lemma normal (i) (hi : g.uses i) :
    (face s (.arm (.mk g i)) 0).normal =
      Cal.phaseRatio g i • (lamp g).ξ (pod s g) i := by
  refine (h.recover _).symm.trans ?_
  rw [h.phase i hi, mulVec_smul, Lamp.ξ]

lemma zeta :
    Quad.zeta s g 0 = Cc.signedInputs ((lamp g).ξ (pod s g)) := by
  funext i
  unfold Quad.zeta Cc.signedInputs
  rw [← h.center (some i) (g.uses_some i)]
  congr 1
  exact (h.normal _ (g.uses_some i)).trans (one_smul ℝ _)

lemma red_slot (hw : (lamp g).write = true) :
    Quad.slope s g 0 = (lamp g).ξ (pod s g) none := by
  have we : g.kind = .write := of_decide_eq_true ((Cal.gateKey_isSome _).symm.trans hw)
  refine (h.recover _).symm.trans ?_
  rw [h.red we, Lamp.ξ, (h.lamp.wr hw).1]

lemma den :
    Quad.den s g 0 = (lamp g).den (pod s g) := by
  unfold Quad.den Lamp.den
  rw [h.zeta, ← Cal.gateKey_isSome]
  funext S
  change Cc.denom (psym (pod s g).u) _ (lamp g).write _ S = _
  unfold Cc.denom
  split
  · rename_i hw; rw [h.red_slot hw.1]
  · rfl

lemma kick :
    Quad.kick s g = (lamp g).action (pod s g) := by
  rw [Quad.kick, h.den, h.zeta, ← Cal.gateKey_isSome]
  rfl

end Lit

end

variable [Cal.Device] [Cal.Program] [Built]
variable [ColorsOK] [ColorsGloss] [BootPlanOK]
variable {s : Hy Station} {g : Hy Gate}

lemma Nice.lit [BootSpecs] (hs : Nice s) (hg : Ev (g ∈ circuit.gates)) :
    Ev (Lit s g) := by
  filter_upwards [hg, hs.fit hg, hs.color.timing.center_arm, hs.coat.phase,
    hs.coat.red_phase, BootSpecs.phase] with _ hg fit c ph r des
  refine ⟨fit, fun i hi => ?_, fun i hi => ?_, fun hw => ?_⟩
  · simpa only [Arm.gate_mk] using c _ (circuit.mk_mem_arms.mpr ⟨hg, hi⟩) 0
  · have e := ph _ (circuit.mk_mem_arms.mpr ⟨hg, hi⟩) 0
    rw [Hb.Design.normal, Arm.gate_mk, Arm.slot_mk, des] at e
    exact e
  · rw [Quad.slope, ite_eq_left hw]
    exact r _ (circuit.mem_writes.mpr ⟨hg, hw⟩) 0

variable [BuiltOK] [StockOK] [WriterOK] [BootStrong]

lemma Nice.coef (hs : Nice s) (hg : Ev (g ∈ circuit.gates)) :
    ‖(lamp g).coef (pod s g)‖ ≐[ly] 1 := by
  have h := Nice.baseline.fit hg
  have n := ((even_pod hg).near hs).map ((std_lamp hg).map Lamp.coef)
    (h.mono fun h => h.coef_cd.continuousAt)
  exact (n.map_const continuous_norm).order_one
    (h.mono fun h => norm_ne_zero_iff.mpr (h.coef_ne (strong _)))

variable [BootSpecs]

lemma Nice.den (hs : Nice s) (hg : Ev (g ∈ circuit.gates)) {S : Hy (Finset (Fin 4))}
    (hS : Ev (2 ≤ S.card ∧ S.card ≤ 3)) :
    Quad.den s g 0 S ≐[ly] 1 := by
  have h := Nice.baseline.fit hg
  have sf := (std_lamp hg).map₂ (finite_std S) (fun l t p => l.den p t)
  have n := ((even_pod hg).near hs).map sf
    (h.mono fun h => (h.den_cd S).continuousAt)
  refine (n.congr ((hs.lit hg).mono fun h => congrFun h.den.symm S)).order_one ?_
  exact filter_all _ => ((¡h).law (strong _)).1 _ (¡hS).1 (¡hS).2

theorem kickOK : KickOK where
  den hq := (Nice.tiny hq).den
  logic hq g hg := by
    have hs := Nice.tiny hq
    have m := hg.mono fun h => (circuit.mem_emitters.mp h).1
    refine ⟨_, hs.coef m, ?_⟩
    filter_upwards [hs.lit m, hg] with _ h hg v
    have we : (lamp g).axis = none := Cal.gateKey_of_emits _ (circuit.mem_emitters.mp hg).2
    dsimp only
    rw [h.kick]
    exact fun hv => ⟨h.good_out (strong _) hv,
      fun _ hz => h.logic (strong _) we hv hz⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Iris.makeFlags SmoothBranching.CPU.Iris.kickOK

/-!
## Computing flags

Our choice of frame at a link only requires a finite chart choice,
constant across queries. At an arm the frame uses bank data,
rational for exactly this purpose. Thus the flags are computable
at either precision.

For passage calculations, we also record computability of
tinting matrices.
-/

section
open Stab Code Ultra Param Feas EAlg EAlg.Reduced _root_.Matrix
open Hb (Cord Socket)
open Cal (BootPlan BootPlanOK)
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

attribute [local instance] makeFlags

variable {W : Work}

section
variable {P : Plan}

lemma comp_cx {m n : ℕ} {M : Var (Mat m n)} (h : Comp P W M) : Comp P W (cx M) :=
  .matrix_fixed fun i j => (h.entry i j).ofReal

lemma comp_hel : Comp P W Cc.helMatrix := by
  have half {z : Var ℂ} (h : Comp P W z) : Comp P W (z / 2) :=
    h.div_complex .ofNat_complex fun _ => .of_abs_le (.of_forall (by norm_num))
  refine .matrix_fixed fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact half .one_complex
  · exact half Comp.I.neg
  · exact half .one_complex
  · exact half .I

lemma comp_unhel : Comp P W Cc.unhelMatrix := by
  refine .matrix_fixed fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact Comp.one_complex
  · exact Comp.one_complex
  · exact Comp.I
  · exact Comp.I.neg

lemma comp_off {M : Var (ZM 2 2)} (h : Comp P W M) : Comp P W (off M) := by
  unfold off
  change Comp P W (M - diagonal M.diag)
  refine h.sub (.matrix_fixed fun i j => ?_)
  by_cases e : i = j
  · subst j
    simp only [diagonal_apply_eq]
    exact h.entry i i
  · simp only [diagonal_apply_ne _ e]
    exact Comp.zero

lemma comp_axes {p : Var Prism} (hp : Comp P W p) : Comp P W p.axes :=
  (comp_screen hp.snd.snd).mat_mul (comp_lift hp.fst)

end

variable [Session] {b : Precision}
local notation "C" => Comp (plan b) W

lemma comp_tint {f g : Var PolFlag} {M : Var Proc}
    (hf : PolFlag.Feasible b W f) (hg : PolFlag.Feasible b W g) (hM : C M) :
    C (tint f g M) :=
  have cw := hf.good.sub (hf.put.mat_mul hf.see)
  have co := comp_off ((hg.see.mat_mul hM).mat_mul hf.put)
  ((hg.good.mat_mul hM).mat_mul (Comp.mat_one.sub cw)).sub
    ((hg.put.mat_mul co).mat_mul hf.see)

lemma comp_flag {p : Var Prism} (h : C p)
    (s : ∀ [Point], Active W → NearWhere Prism.Ok p) :
    PolFlag.Feasible b W p.flag := by
  have cu : ∀ [Point], Active W → NearGood p.u := fun a =>
    (s a).map Prod.fst (fun _ _ => continuousAt_fst) (fun _ h => h.good)
  have ck : ∀ [Point], Active W → NearWhere (· ≠ 0) p.k := fun a =>
    (s a).map Prism.k (fun _ _ => continuousAt_snd.fst) (fun _ h => h.wav.ne)
  have ct := Comp.mat_one.sub (comp_proj2 h.fst h.snd.fst cu ck)
  have cs := comp_cx ((comp_axes h).mat_mul ct)
  have cp := (comp_lift_inv h.fst cu).mat_mul (comp_polar (comp_body h.fst) h.snd.snd)
  exact {
    good := comp_cx ct
    see := comp_hel.mat_mul cs
    put := (comp_cx ((comp_proj1 h.fst h.snd.fst cu ck).mat_mul cp)).mat_mul comp_unhel
  }

/-! ## Metric observations -/

variable [Bench] [Scope] [Stock] [Cal.Device] [Cal.Program] [TicketAccess]

lemma comp_field {q : Var Req} (cq : Req.Feasible b W q) {v : Var (V 4)}
    (cv : C v) (hv : Here W (rad (sp v) < 0.130)) :
    C (Gloss.field (factory q) v) :=
  cq.u (cv.app 0) (Spin.comp_sp cv) (hv.map fun h => h.le.trans (by norm_num))

variable [Built] [Colors] [ColorsExec] [ColorsOK] {q : Var Req}

lemma comp_bg (cq : Req.Feasible b W q) {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    C (Quad.bg (factory q) g 0) := by
  refine comp_field cq (ColorsExec.mark_zero cq hg) (.of fun a => ?_)
  exact filter_all _ => (¡((ColorsOK.good (cq.tiny a)).timing.rad_mark)) _ ¡hg _

lemma comp_spot (cq : Req.Feasible b W q)
    {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) :
    C (spot (factory q) x) := by
  have h := ColorsExec.socket_zero cq hx
  refine (comp_field cq h.center_zero (.of fun a => ?_)).pair h.normal
  exact filter_all _ => (¡((ColorsOK.good (cq.tiny a)).timing.rad_face)) _ ¡hx _

variable [BootPlan] [ColorsGloss] [BuiltOK] [StockOK] {g : Hy Gate}

lemma comp_pod (cq : Req.Feasible b W q) (hg : Ev (g ∈ circuit.gates)) :
    C (pod (factory q) g) := by
  have u := comp_bg cq hg
  have e : C (Real.exp (-size (Quad.bg (factory q) g 0))) := by
    refine (comp_size u).neg.exp fun a => ?_
    have h := ((even_pod hg).near (.tiny (cq.tiny a))).fst
    exact (h.map_const sizeL.continuous.neg.rexp).bound.mono
      (level_le_sub.trans b.sub_le)
  exact u.pair ((ColorsExec.frame cq hg).pair (e.mul (ColorsExec.scale cq hg)))

lemma comp_simple (cq : Req.Feasible b W q)
    {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) :
    C (simple (factory q) x) := by
  have c := comp_spot cq hx
  obtain ⟨j, ej⟩ : ∃ j : Fin 3, Ev (pick x = j) := std_zero_iff.mp <|
    (Std.const (Set.univ : Set (Fin 3))).of_mem_finite (.of_forall Set.finite_univ)
      (.of_forall (Set.mem_univ _))
  have h : C ((spot (factory q) x).prism j) := by
    refine c.fst.pair (c.snd.pair (Spin.comp_std (comp_mat (comp_body c.fst))
      (Spin.comp_sp c.snd) fun a => ?_))
    let F := fun z : Spot => (z.g, sp z.k)
    refine ⟨F (spot generic x), ?_, ((even_spot hx).near (.tiny (cq.tiny a))).map (.const F)
      (.of_forall fun {_} => ((Spot.g_cd _).prodMk contDiffAt_id.snd.sp).continuousAt)⟩
    filter_upwards [ej, Nice.baseline.spot_ok hx, picked hx] with _ e h p
    rw [e] at p
    exact ⟨h.good.sliced, p⟩
  exact h.congr (.of fun _ => ej.mono fun e => by rw [simple, e])

variable [WriterMap] [WriterOK] [BootPlanOK]

lemma comp_lamp (cq : Req.Feasible b W q) (hg : Ev (g ∈ circuit.gates)) (i : Hy PortIx) :
    C ((lamp g).prism (pod (factory q) g) i) := by
  have n : ∀ [Point], Active W → NearWhere Pod.Ok (pod (factory q) g) :=
    fun a => ⟨_, Nice.baseline.pod_ok hg, (even_pod hg).near (.tiny (cq.tiny a))⟩
  have c := comp_pod cq hg
  have im := comp_mat_inv c.snd.fst fun a =>
    (n a).sep_det Pod.F (fun _ _ => continuousAt_snd.fst) (fun _ h => h.tetrad.orient.ne')
  have ib := c.snd.snd.inv fun a =>
    (n a).sep Pod.b (fun _ _ => continuousAt_snd.snd) (fun _ h => h.tetrad.scale.ne')
  have sl := std_lamp hg
  have si := finite_std i
  have cp : C ((lamp g).pattern.phase i) := by
    refine .pi_fixed fun j => .rational_std (Std.mono (by ustd [sl, si]) YY_le_TicketLvl)
      (.of_forall ?_)
    intro
    obtain ⟨r, e⟩ := (lamp_good g).phase_rat i j
    exact ⟨r, e.symm⟩
  have cs : C ((lamp g).pattern.scr i) := by
    refine .pi_fixed fun j => .pi_fixed fun k => .rational_std
      (Std.mono (by ustd [sl, si]) YY_le_TicketLvl) (.of_forall ?_)
    intro
    obtain ⟨r, e⟩ := (lamp_good g).scr_rat i j k
    exact ⟨r, e.symm⟩
  have ck := (comp_transpose im).mulVec cp
  refine c.fst.pair (ck.pair (Spin.comp_sent (comp_mat (comp_body c.fst))
    (Spin.comp_sp ck) (ib.smul c.snd.fst) cs fun a => ?_))
  let F : Hy (Pod → Mat 4 4 × V 3) := fun z => (z.g, sp ((lamp g).ξ z i))
  have d := Nice.baseline.fit hg
  have u : Ev (ContinuousAt F (pod generic g)) :=
    d.mono fun {_} h => ((Pod.g_cd _).prodMk (h.ξ_cd i).sp).continuousAt
  exact ⟨_, d.mono (fun h => h.beam i),
    ((even_pod hg).near (.tiny (cq.tiny a))).map (by unfold F; ustd [sl, si]) u⟩

lemma comp_prism (cq : Req.Feasible b W q) {x : Hy Cord} (hx : Ev (x ∈ circuit.cords)) :
    C (prism (factory q) x) := by
  rcases cords hx with ⟨a, e, hg⟩ | ⟨_, e, he⟩
  · exact (comp_lamp cq hg a.slot).congr (.of fun _ => e.mono fun h => by rw [h]; rfl)
  · exact (comp_simple cq he).congr (.of fun _ => e.mono fun h => by rw [h]; rfl)

lemma feasible (cq : Req.Feasible b W q) {x : Hy Cord} (hx : Ev (x ∈ circuit.cords)) :
    PolFlag.Feasible b W (Flags.flag (factory q) x) :=
  comp_flag (comp_prism cq hx) fun a =>
    ⟨_, Nice.baseline.prism_ok hx, (even_prism hx).near (.tiny (cq.tiny a))⟩

omit [Session] in
theorem flagsOK : FlagsOK where
  sound hq _ hx := (Nice.tiny hq).sound hx
  twist ht hu e _ hx := twist hx ht hu e
  comp c _ hx := feasible c.req hx

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Iris.flagsOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Iris
