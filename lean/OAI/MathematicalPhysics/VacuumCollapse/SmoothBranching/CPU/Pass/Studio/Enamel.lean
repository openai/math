module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Iris.RibbonFlag
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Polarization flags for varying endpoints

At a small drop of transverse data, fixed slice, we make a flag which:

* is exactly shared at a lens junction;
* agrees with the circuit flag at drop zero;
* differs only to quadratic order from an exact flag at the actual crossing.

Once we have position-momentum alignment, this uses smooth dependence
around each generic cord (with a choice of screen axes fixed there once).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll

section
open SmoothBranching.Extensions

open Ultra Param FacePatch
open Hb (Cord Arm Socket)
open Stab Code EAlg Bichar
open Iris (Prism Nice Evenly)
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
local notation "ly" => Budget.level YY
attribute [local instance] Iris.makeFlags

/-! ## Comparing data near a common reference point -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma near_by {x y z : Hy E} (h : NearStd YY x y) (e : ‖z - y‖ ≺[ly] 1) :
    NearStd YY x z :=
  h.of_close (by simpa only [dist_eq_norm] using e)

variable [Scale]

structure Duet (x y z : Hy E) : Prop where
  fst : NearStd YY x y
  snd : NearStd YY x z
  hits : Hits y z

namespace Duet

variable {x y z : Hy E}

lemma self (h : NearStd YY x y) : Duet x y y := ⟨h, h, .refl y⟩

lemma via (ok : Scale.Ok) (h : NearStd YY x z) (e : Hits y z) : Duet x y z :=
  ⟨near_by h (e.small ok), h, e⟩

lemma prod {u v w : Hy F} (h : Duet x y z) (g : Duet u v w) :
    Duet (x, u) (y, v) (z, w) :=
  ⟨h.fst.prod g.fst, h.snd.prod g.snd, h.hits.prod g.hits⟩

lemma map [NormedSpace ℝ E] [NormedSpace ℝ F] (h : Duet x y z)
    {f : Hy (E → F)} (sf : Std YY f) (hf : Ev (ContDiffAt ℝ 1 f x)) :
    Duet (f x) (f y) (f z) :=
  have c := hf.mono ContDiffAt.continuousAt
  ⟨h.fst.map sf c, h.snd.map sf c, h.hits.lip (Iris.halo_lip sf hf h.fst h.snd)⟩

end Duet

end

/-! ## Changing the metric datum and spatial momentum of a prism -/

open EAlg.Reduced (body)

abbrev RayData := Ten ℝ × V 3

def data (r : Prism) : RayData := (r.u, sp r.k)

lemma data_cd (r : Prism) : ContDiffAt ℝ 1 data r :=
  contDiffAt_id.fst.prodMk contDiffAt_id.snd.fst.sp

namespace RayData

variable (d : RayData)

def g := mat (body d.1)
def k := wav d.g d.2
def frame (j : Fin 3) := Spin.std j d.g d.2

lemma g_cd : ContDiffAt ℝ 1 g d :=
  mat.contDiff.contDiffAt.comp _ (Reduced.body_cd contDiffAt_id.fst)

def Safe (j : Fin 3) := Reduced.Good d.1 ∧ d.2 j ≠ 0

variable {d} {j : Fin 3}

namespace Safe
variable (h : d.Safe j)
include h

lemma pos : Spin.Pos d.g d.2 (d.frame j) :=
  Spin.std_pos h.1.sliced h.2

lemma wav : Wav d.g d.k := wav_spec h.1.sliced h.pos.ne

lemma k_cd : ContDiffAt ℝ 1 k d :=
  (cd_wav h.1.sliced h.pos.ne).comp (f := fun d : RayData => (d.g, d.2)) d
    (d.g_cd.prodMk contDiffAt_id.snd)

lemma frame_cd : ContDiffAt ℝ 1 (fun d => d.frame j) d :=
  (Spin.contDiffAt_std h.1.sliced h.2).comp (f := fun d : RayData => (d.g, d.2)) d
    (d.g_cd.prodMk contDiffAt_id.snd)

lemma nhds : ∀ᶠ d' in nhds d, d'.Safe j :=
  Filter.Eventually.and ((Reduced.isOpen_good.preimage continuous_fst).mem_nhds h.1)
    (((continuous_apply j).comp continuous_snd).continuousAt.eventually_ne h.2)

end Safe

lemma safe_near {d d' : Hy RayData} {j : Hy (Fin 3)} (h : NearStd YY d d') (s : Ev (d.Safe j)) :
    Ev (d'.Safe j) :=
  h.ev ((Iris.finite_std j).map (fun j d => Safe d j)) (s.mono Safe.nhds)

end RayData

def twist (j : Fin 3) (r : Prism) : ℂ :=
  Spin.ratio (data r).g ((data r).frame j) r.e

def repair (j : Fin 3) (r : Prism) (d : RayData) : Prism :=
  (d.1, d.k, Spin.rot (d.frame j) (twist j r))

lemma data_repair (j r d) : data (repair j r d) = d := by
  simp [data, repair, Prism.u, Prism.k, RayData.k]

section
variable {j : Fin 3} {r : Prism} {d : RayData}
variable (hr : (data r).Safe j)
include hr

lemma twist_cd : ContDiffAt ℝ 1 (twist j) r :=
  Spin.contDiff_ratio.contDiffAt.comp r
    (((data r).g_cd.comp r (data_cd r)).prodMk
      ((hr.frame_cd.comp r (data_cd r)).prodMk contDiffAt_id.snd.snd))

lemma repair_cd :
    ContDiffAt ℝ 1 (Function.uncurry (repair j)) (r, data r) :=
  contDiffAt_id.snd.fst.prodMk
    ((hr.k_cd.comp (f := Prod.snd) (r, data r) contDiffAt_id.snd).prodMk
      (Spin.contDiff_rot.contDiffAt.comp _
        ((hr.frame_cd.comp (f := Prod.snd) (r, data r) contDiffAt_id.snd).prodMk
          ((twist_cd hr).comp (f := Prod.fst) (r, data r) contDiffAt_id.fst))))

lemma repair_ok (or' : r.Ok) (hd : d.Safe j) : (repair j r d).Ok := by
  refine ⟨hd.1, hd.wav, ?_⟩
  change Spin.Pos d.g (sp (wav _ _)) _
  rw [sp_wav]
  exact hd.pos.rotate (hr.pos.norm_ratio or'.pos)

lemma repair_self (or' : r.Ok) : repair j r (data r) = r :=
  Prod.ext rfl (Prod.ext (or'.wav.eq or'.good.sliced).symm (hr.pos.rot_ratio or'.pos))

end

/-! ## At the central mark -/

variable [WriterMap] [Cal.BootPlan] [Bench] [Stock] [Scope] [Colors]

def heart [UIdx] (s : Station) (c : Cord) : Prism :=
  let a := Iris.spot s (mainSocket c)
  (a.u, a.k, (Iris.prism s c).e)

open Iris (Lit)
open Colors (face)

section
lemma arm_heart [UIdx] {s : Station} {a : Arm} (h : Lit s a.gate)
    (ha : a.gate.uses a.slot) :
    heart s (.arm a) =
      let r := Iris.prism s (.arm a)
      (r.u, Cal.phaseRatio a.gate a.slot • r.k, r.e) := by
  have c := h.center _ ha
  have k := h.normal _ ha
  rw [Arm.mk_gate_slot] at c k
  unfold heart mainSocket Iris.spot
  rw [c, k]
  rfl

lemma arm_flag [UIdx] {s : Station} {a : Arm} (h : Lit s a.gate)
    (ha : a.gate.uses a.slot) :
    (heart s (.arm a)).Ok ∧ (heart s (.arm a)).flag = Flags.flag s (.arm a) := by
  have pos := Cal.phaseRatio_pos a.gate a.slot
  have ok : (Iris.prism s (.arm a)).Ok := h.toFit.prism_ok _
  rw [arm_heart h ha]
  refine ⟨⟨ok.good, ok.wav.smul pos, ?_⟩, Prism.flag_smul _ _ _ pos.ne'⟩
  dsimp only [Prism.k]
  rw [sp_smul]
  exact ok.pos.rescale pos

end

variable [Cal.Device] [Cal.Program] [Built]
variable [BuiltOK] [ColorsOK] [ColorsGloss] [StockOK] [Cal.BootPlanOK]
variable {c : Hy Cord}

section
variable (hc : Ev (c ∈ circuit.cords))
include hc

lemma even_heart [WriterOK] : Evenly (fun s => heart s c) :=
  ((Iris.even_spot (main_mem hc)).prod (Iris.even_prism hc)).map
    (.const (fun a => (a.1.1, a.1.2, a.2.2.2))) (.of_forall (contDiffAt_id.fst.fst.prodMk
      (contDiffAt_id.fst.snd.prodMk contDiffAt_id.snd.snd.snd)))

lemma heart_flag [Cal.BootSpecs] {s : Hy Station} (hs : Nice s) :
    Ev ((heart s c).Ok ∧ (heart s c).flag = Flags.flag s c) := by
  rcases Iris.cords hc with ⟨a, h, hg⟩ | ⟨e, h, _⟩
  · filter_upwards [hc, h, hs.lit hg] with i hc he lit
    rw [he] at hc ⊢
    exact arm_flag lit (circuit.mem_arms.mp (circuit.arm_mem_cords.mp hc)).2
  · filter_upwards [h, hs.prism_ok hc] with i he ok
    rw [he] at ok ⊢
    exact ⟨ok, rfl⟩

end

/-! ## At a small drop -/

def field [UIdx] (t : Trial) (x : V 4) := Gloss.field (factory t.req) x

def sample [UIdx] (t : Trial) (a : ℝ) (p : Phase) : RayData :=
  (field t (tx a p.1), p.2)

def here [UIdx] (t : Trial) (c : Cord) (y : V 3) : RayData :=
  sample t ((base t c).center 0) (spot (base t c) y)

/-- Field requirements at main centers. -/
structure Uniform (t : Hy Trial) : Prop where
  lip {c : Hy Cord} (hc : Ev (c ∈ circuit.cords)) {x y : Hy (V 4)} :
    ‖x - (base t c).center‖ ≺[ly] 1 → ‖y - (base t c).center‖ ≺[ly] 1 →
      ‖field t x - field t y‖ ≲[ly] ‖x - y‖
  echo : Ev (∀ x : V 4, ∀ i, field t (x + tx (cal.time i) 0) = field t x)

section
omit [WriterMap] [Cal.BootPlan] [BuiltOK] [ColorsGloss] [StockOK] [Cal.BootPlanOK]
variable {t : Hy Trial} (hu : Uniform t)
include hu

omit [Cal.Program] [ColorsOK] in
lemma sample_lip (hc : Ev (c ∈ circuit.cords)) {p q : Hy Phase}
    (hp : ‖p.1 - sp (base t c).center‖ ≺[ly] 1) (hq : ‖q.1 - sp (base t c).center‖ ≺[ly] 1) :
    ‖sample t ((base t c).center 0) p - sample t ((base t c).center 0) q‖ ≲[ly] ‖p - q‖ := by
  have h := hu.lip hc (to_center hp) (to_center hq)
  simp only [← tx_sub, norm_tx, sub_self, norm_zero, sup_of_le_right (norm_nonneg _)] at h
  exact (h.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_fst_le (p - q))))).max
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_snd_le (p - q))))

variable [Scale] {y : Hy (V 3)} (ht : Trial.Live t)
include ht

lemma sample_hit {p : Hy Phase} {a : Hy ℝ} {i : Hy ℤ} (hp : Glazed t c y i a p) :
    Hits (sample t a p) (here t c y) := by
  have e : Ev (sample t a p = sample t ((base t c).center 0) p) := by
    filter_upwards [hp.time, hu.echo] with j he echo
    have eq := echo (tx ((base t c).center 0) p.1) i
    rw [← tx_add, add_zero, ← he] at eq
    exact Prod.ext eq rfl
  refine (Hits.of_eq e).trans (hp.hit.lip (sample_lip hu hp.mem ?_ ?_))
  · refine small_trans (y := (spot (base t c) y).1) ?_
      ((sharp_base ht hp.mem).pos_small small0 (hp.drop.small ht.ok))
    exact fun g => hp.hit.small ht.ok (g.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_fst_le (p - spot (base t c) y)))))
  · exact (sharp_base ht hp.mem).pos_small small0 (hp.drop.small ht.ok)

lemma here_tiny (hc : Ev (c ∈ circuit.cords)) (dy : Drop y) :
    ‖here t c y - here t c 0‖ ≺[ly] 1 :=
  let h := sharp_base ht hc
  let a := dy.small ht.ok
  let b := drop_zero.small ht.ok
  fun g => a (by
    simpa using g.trans ((sample_lip hu hc (p := spot (base t c) y) (q := spot (base t c) 0)
       (h.pos_small small0 a)
      (h.pos_small small0 b)).trans (spot_lip h a b)))

end

def axis [UIdx] (c : Cord) := Iris.pick (mainSocket c)

def fresh [UIdx] (t : Trial) (c : Cord) : RayData → Prism :=
  repair (axis c) (heart (factory t.req) c)

/-- Shared prism at a small drop. -/
def enamel [UIdx] (t : Trial) (c : Cord) (y : V 3) : Prism :=
  fresh t c (here t c y)

/-- Exact prism at a ray endpoint. -/
def film [UIdx] (t : Trial) (c : Cord) (a : ℝ) (p : Phase) : Prism :=
  fresh t c (sample t a p)

omit [Cal.BootPlanOK] in
lemma safe_axis (hc : Ev (c ∈ circuit.cords)) {s : Hy Station} (hs : Nice s) :
    Ev ((data (heart s c)).Safe (axis c)) :=
  let m := main_mem hc
  have n := (hs.component m).2.nz (.of_forall one_ne_zero)
  filter_all _ => ⟨(¡(hs.spot_ok m)).good, ¡n⟩

variable [Scale] {t : Hy Trial} (ht : Trial.Live t)
include ht

omit [BuiltOK] [ColorsGloss] [StockOK] [Cal.BootPlanOK] in
lemma here_zero (hc : Ev (c ∈ circuit.cords)) :
    Ev (here t c 0 = data (heart (factory t.req) c)) := by
  filter_upwards [spot_zero (sharp_base ht hc) (phase_base ht hc)] with i e
  simp only [here, sample, e, tx_sp]
  rfl

variable [Cal.BootSpecs]

lemma enamel_zero (hc : Ev (c ∈ circuit.cords)) :
    Ev (enamel t c 0 = heart (factory t.req) c ∧
      (enamel t c 0).flag = Flags.flag (factory t.req) c) := by
  have hs := Nice.tiny ht.tiny
  filter_upwards [here_zero ht hc, safe_axis hc hs, heart_flag hc hs] with i e a b
  rw [enamel, fresh, e, repair_self a b.1]
  exact ⟨rfl, b.2⟩

/-- A pair of prisms in a common halo, matching quadratically. -/
structure Twin (p q : Hy Prism) : Prop where
  valid : Ev p.Ok
  ok : Ev q.Ok
  halo : ∃ r : Hy Prism, Ev r.Ok ∧ Duet r p q

variable [WriterOK] (hu : Uniform t)
include hu

lemma twins {p : Hy Phase} {a : Hy ℝ} {y : Hy (V 3)} {i : Hy ℤ}
    (hp : Glazed t c y i a p) :
    Twin (film t c a p) (enamel t c y) := by
  have hs := Nice.tiny ht.tiny
  have ns := (even_heart hp.mem).near hs
  have nd := ns.map (.const data) (.of_forall fun {_} => (data_cd _).continuousAt)
  have duet : Duet (data (heart generic c)) (sample t a p) (here t c y) :=
    Duet.via ht.ok
      (near_by (nd.congr ((here_zero ht hp.mem).mono Eq.symm))
        (here_tiny hu ht hp.mem hp.drop)) (sample_hit hu ht hp)
  have sg := safe_axis hp.mem Nice.baseline
  have ok := (heart_flag hp.mem hs).left
  have sr := safe_axis hp.mem hs
  have valid {d : Hy RayData} (n : NearStd YY (data (heart generic c)) d) :
      Ev (fresh t c d).Ok :=
    filter_all _ => (repair_ok ¡sr ¡ok ¡(RayData.safe_near n sg))
  refine ⟨valid duet.fst, valid duet.snd, ⟨_, ?_, ((Duet.self ns).prod duet).map
    ((Iris.finite_std (axis c)).map (fun j => Function.uncurry (repair j))) (sg.mono repair_cd)⟩⟩
  exact filter_all _ => (repair_ok ¡sg ¡(heart_flag hp.mem Nice.baseline).left ¡sg)

end

/-! ## The tinting operation on flags, with errors

We record stability of the operation under errors in its inputs in the
subpower budget. `Bill w` is a weight bound; `Rhyme w` a pair with
bounded weights and difference at weight `w`.
-/

open Ultra Param Iris
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
local notation "ly" => Budget.level YY

variable [Scale] {a b : Hy ℝ}
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

def Bill (a : Hy ℝ) (x : Hy E) := ‖x‖ ≲[sub] a

variable {x y z : Hy E}

namespace Bill

lemma out (h : Bill a x) : ‖x‖ ≲[sub] a := h

lemma relax (h : Bill a x) (g : a ≲[sub] b) : Bill b x := h.out.trans g

lemma congr (h : Bill a x) (e : Ev (x = y)) : Bill a y :=
  .trans (.norm_ev_eq (e.mono Eq.symm)) h

lemma zero : Bill a (0 : Hy E) := .norm_zero_bound

lemma eq (e : Ev (x = y)) : Bill a (x - y) := zero.congr (e.mono fun e => (sub_eq_zero.mpr e).symm)

lemma chain (h : Bill a (x - y)) (g : Bill a (y - z)) : Bill a (x - z) :=
  h.out.norm_gap_trans g

lemma rev (h : Bill a (x - y)) : Bill a (y - x) := h.out.norm_gap_symm

lemma add (h : Bill a x) (g : Bill a y) : Bill a (x + y) := h.out.norm_add g

lemma sub' (h : Bill a x) (g : Bill a y) : Bill a (x - y) := h.out.norm_sub g

lemma by_ly (h : ‖x‖ ≲[ly] 1) : Bill 1 x := h.mono level_le_sub

lemma const (x : E) : Bill 1 x := by_ly (Std.const _).level_bound

lemma halo (h : NearStd YY x y) : Bill 1 y := by_ly h.bound_norm

lemma real {x : Hy ℝ} (h : x ≲[sub] a) : Bill a x := h.abs
lemma scalar {x : Hy ℝ} (h : Bill a x) : x ≲[sub] a := (Budget.SameOrder.abs_self x).2.trans h.out

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma apply {L : Hy (E →L[ℝ] F)} (h : Bill a L) (g : Bill b x) :
    Bill (a * b) (L x) :=
  .norm_of_le (.of_forall (L.le_opNorm x)) (h.out.mul g.out)

lemma map (L : E →L[ℝ] F) (h : Bill a x) : Bill a (L x) := by
  simpa only [one_mul] using (const L).apply h

lemma bil (L : E →L[ℝ] F →L[ℝ] G) {y : Hy F} (h : Bill a x) (g : Bill b y) :
    Bill (a * b) (L x y) :=
  (h.map L).apply g

end

lemma mat {m n k} {x : Hy (ZM m n)} {y : Hy (ZM n k)} (h : Bill a x) (g : Bill b y) :
    Bill (a * b) (x * y) :=
  h.bil mm g

lemma smul {R : Type} [NormedRing R] [Module R E] [IsBoundedSMul R E]
    {c : Hy R} (h : Bill a c) (g : Bill b x) : Bill (a * b) (c • x) :=
  .norm_of_le (.of_forall (norm_smul_le c x)) (h.out.mul g.out)

lemma mul {R : Type} [NormedRing R] {x y : Hy R} (h : Bill a x) (g : Bill b y) :
    Bill (a * b) (x * y) :=
  h.smul g

lemma complex {x : Hy ℝ} (h : Bill a x) : Bill a (Complex.ofReal x) := h.map Complex.ofRealCLM

lemma eval {n} {x : Hy (Fin n → E)} (h : Bill a x) (i : Hy (Fin n)) : Bill a (x i) :=
  .norm_of_le (.of_forall (norm_le_pi_norm x i)) h

lemma rw_left (h : Bill a (x - y)) (e : Ev (x = z)) : Bill a (z - y) :=
  h.congr (e.mono (by intro _ g; rw [g]))

lemma rw_right (h : Bill a (x - y)) (e : Ev (y = z)) : Bill a (x - z) :=
  h.congr (e.mono (by intro _ g; rw [g]))

end Bill

structure Rhyme (a : Hy ℝ) (x y : Hy E) : Prop where
  l : Bill 1 x
  r : Bill 1 y
  diff : Bill a (x - y)

namespace Rhyme

lemma self (h : Bill 1 x) : Rhyme a x x := ⟨h, h, .eq (.of_forall rfl)⟩
lemma const (x : E) : Rhyme a x x := self (.const x)

lemma of_right (ha : a ≲[sub] 1) (r : Bill 1 y) (d : Bill a (x - y)) : Rhyme a x y :=
  ⟨by simpa using (d.relax ha).add r, r, d⟩

lemma symm (h : Rhyme a x y) : Rhyme a y x := ⟨h.r, h.l, h.diff.rev⟩

lemma trans (h : Rhyme a x y) (g : Rhyme a y z) : Rhyme a x z :=
  ⟨h.l, g.r, h.diff.chain g.diff⟩

lemma relax (h : Rhyme a x y) (g : a ≲[sub] b) : Rhyme b x y := ⟨h.l, h.r, h.diff.relax g⟩

lemma duet (h : Duet z x y) : Rhyme err x y := ⟨.halo h.fst, .halo h.snd, h.hits⟩

lemma rw_left (h : Rhyme a x y) (e : Ev (x = z)) : Rhyme a z y :=
  ⟨h.l.congr e, h.r, h.diff.rw_left e⟩

lemma rw_right (h : Rhyme a x y) (e : Ev (y = z)) : Rhyme a x z :=
  (h.symm.rw_left e).symm

lemma add {u v : Hy E} (h : Rhyme a x y) (g : Rhyme a u v) : Rhyme a (x + u) (y + v) :=
  ⟨h.l.add g.l, h.r.add g.r, (h.diff.add g.diff).congr (.of_forall (sub_add_sub_comm ..))⟩

lemma minus {u v : Hy E} (h : Rhyme a x y) (g : Rhyme a u v) : Rhyme a (x - u) (y - v) :=
  ⟨h.l.sub' g.l, h.r.sub' g.r, (h.diff.sub' g.diff).congr (.of_forall (sub_sub_sub_comm ..))⟩

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma map (L : E →L[ℝ] F) (h : Rhyme a x y) : Rhyme a (L x) (L y) :=
  ⟨h.l.map L, h.r.map L, by simpa only [map_sub] using h.diff.map L⟩

lemma bil (L : E →L[ℝ] F →L[ℝ] G) {u v : Hy F} (h : Rhyme a x y) (g : Rhyme a u v) :
    Rhyme a (L x u) (L y v) := by
  refine ⟨by simpa using h.l.bil L g.l, by simpa using h.r.bil L g.r,
    Bill.chain (y := L x v) ?_ ?_⟩
  · simpa using h.l.bil L g.diff
  · simpa using h.diff.bil L g.r

end

lemma mat {m n k} {x y : Hy (ZM m n)} {u v : Hy (ZM n k)} (h : Rhyme a x y) (g : Rhyme a u v) :
    Rhyme a (x * u) (y * v) :=
  h.bil mm g

lemma csmul [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {u v : Hy ℂ} (h : Rhyme a u v) (g : Rhyme a x y) :
    Rhyme a (u • x) (v • y) :=
  h.bil (ContinuousLinearMap.lsmul ℝ ℂ) g

lemma diag {k} {x y : Hy (ZM k k)} (h : Rhyme a x y) : Rhyme a x.diag y.diag :=
  h.map (Matrix.diagLinearMap (Fin k) ℝ ℂ).toContinuousLinearMap

end Rhyme

structure Paired (a : Hy ℝ) (f g : Hy PolFlag) : Prop where
  good : Rhyme a f.good g.good
  see : Rhyme a f.see g.see
  put : Rhyme a f.put g.put

lemma Twin.paired {p q : Hy Prism} (h : Twin p q) : Paired err p.flag q.flag := by
  obtain ⟨r, ok, d⟩ := h.halo
  exact ⟨.duet (d.map (.const _) (ok.mono Prism.Ok.good_cd)),
    .duet (d.map (.const _) (ok.mono Prism.Ok.see_cd)),
    .duet (d.map (.const _) (ok.mono Prism.Ok.put_cd))⟩

variable {f f' g g' : Hy PolFlag} {M N : Hy Proc}

lemma Paired.left (h : Paired a f g) : Paired b f f :=
  ⟨.self h.good.l, .self h.see.l, .self h.put.l⟩

lemma Paired.right (h : Paired a f g) : Paired b g g :=
  ⟨.self h.good.r, .self h.see.r, .self h.put.r⟩

lemma Rhyme.block (h : Rhyme a M N) (hf : Paired a f f') (hg : Paired a g g') :
    Rhyme a (ttBlock f g M) (ttBlock f' g' N) :=
  (hg.see.mat h).mat hf.put

lemma Rhyme.paint (h : Rhyme a M N) (hf : Paired a f f') (hg : Paired a g g') :
    Rhyme a (tint f g M) (tint f' g' N) :=
  ((hg.good.mat h).mat ((Rhyme.const (1 : Proc)).minus
      (hf.good.minus (hf.put.mat hf.see)))).minus
    ((hg.put.mat ((h.block hf hg).map off)).mat hf.see)

/-- The polarization statement through quadratic errors. The phase `z`
is measured with exact repair at the endpoints. -/
structure Flash (f g : Hy PolFlag) (M : Hy Proc) (z : Hy ℂ) : Prop where
  unit : Ev (‖z‖ = 1)
  lim : ‖M‖ ≲[ly] 1
  tinting : Rhyme err M (tint f g M)
  diag : ∃ r : Hy ℂ, ‖r‖ ≐[ly] 1 ∧ Hits (ttDiag f g M) (r • doublet z)

lemma flash {z r : Hy ℂ} (u : Ev (‖z‖ = 1)) (s : ‖r‖ ≐[ly] 1)
    (hf : Paired err f f') (hg : Paired err g g') (lim : ‖M‖ ≲[ly] 1)
    (t : Hits M (tint f g M)) (d : Ev (ttBlock f g M = Matrix.diagonal (r • doublet z))) :
    Flash f' g' M z :=
  let h := Rhyme.self (a := err) (.by_ly lim)
  let p := h.paint hf hg
  ⟨u, lim, (show Rhyme err M _ from ⟨h.l, p.l, t⟩).trans p,
    r, s, (show Hits _ _ from (h.block hf hg).diag.symm.diff).trans
      (.of_eq (filter_all _ => by rw [¡d, Matrix.diag_diagonal]))⟩

variable {z : Hy ℂ}

lemma Flash.reflag (h : Flash f g M z) (ef : Ev (f = f')) (eg : Ev (g = g')) :
    Flash f' g' M z where
  unit := h.unit
  lim := h.lim
  tinting := h.tinting.rw_right (filter_all _ => by rw [¡ef, ¡eg])
  diag := by
    obtain ⟨r, s, d⟩ := h.diag
    refine ⟨r, s, (Hits.of_eq ?_).trans d⟩
    exact filter_all _ => by rw [¡ef, ¡eg]

lemma Flash.ideal (h : Flash f g M z) (ok : Scale.Ok) :
    ‖tint f g M‖ ≲[ly] 1 := by
  have e := (show Hits _ _ from h.tinting.diff).symm.small ok
  simpa using e.bound.norm_add h.lim

omit [Scale] in
lemma norm_doublet {z : ℂ} (h : ‖z‖ = 1) (i : Fin 2) : ‖doublet z i‖ = 1 := by
  fin_cases i <;> simp [doublet, h]

lemma Flash.tt (h : Flash f g M z) (ok : Scale.Ok) (i : Hy (Fin 2)) :
    ‖ttDiag f g M i‖ ≐[ly] 1 := by
  obtain ⟨r, s, d⟩ := h.diag
  have e : Hits (ttDiag f g M i) ((r • doublet z) i) := Bill.eval d i
  have k : ‖(r • doublet z) i‖ ≐[ly] 1 :=
    (Budget.SameOrder.of_ev_eq
      (filter_all _ => by rw [Pi.smul_apply, norm_smul, norm_doublet ¡h.unit, mul_one])).trans s
  exact (Budget.SameOrder.norm_of_close ((e.small ok).trans_bound k.2)).trans k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio
