module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.CleanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumReaderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.KernelProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.PolyBudget
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecPoly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Taylor cut for gate driver

Estimates on the phase canvas near a gate. Match with chamber
phases. Execution.
Also Taylor proxies for smooth readings (in particular
wave coefficients and nonlinearity tables), including
forecasting up to quadratic errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad

set_option autoImplicit false
@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.UPar
section

open Ultra Stab Code Param Feas
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

lemma std_quadOrder : Std driverLvl quadOrder := by upar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Flatness estimate -/

lemma flat_iff {n : ℕ} {f : V 4 → E} (h : ContDiffAt ℝ n f 0) :
    jnorm n f 0 = 0 ↔ Taylor.cut n f = 0 := by
  constructor
  · intro e
    funext x
    rw [Taylor.cut_apply]
    refine Finset.sum_eq_zero (fun s hs => ?_)
    have h₁ : ‖Taylor.coeff f s‖ ≤ jnorm n f 0 :=
      norm_pds_le_jnorm h (by simpa using Taylor.mem_through.mp hs)
    rw [norm_le_zero_iff.mp (h₁.trans e.le), smul_zero]
  · intro e
    refine le_antisymm (jnorm_le_iff.mpr (fun m hm => ?_)) (jnorm_nonneg ..)
    rw [← Taylor.iterated_cut_zero (h.of_le (by exact_mod_cast hm)) hm, e]
    simp

local notation "yl" => Budget.level YY

section
variable [Scale] [Fact Scale.Ok] {x : Hy (V 4)}

lemma tiny_patch (hx : ‖x‖ ≲[sub] hh ^ q0) : ‖x‖ ≺[yl] 1 :=
  fun g => scaleOk.strict_rpow (a := q0) (by upar) (by upar) ((g.mono level_le_sub).trans hx)

lemma jet_flat {f : Hy (V 4 → E)}
    (h : ∀ y : Hy (V 4), ‖y‖ ≺[yl] 1 →
      JetAt sub (quadOrder + 1) 1 f y)
    (c : Ev (Taylor.cut quadOrder f = 0))
    (hx : ‖x‖ ≲[sub] hh ^ q0) :
    JetAt sub 2 (hh ^ (200 * (A : ℝ))) f x := by
  have l : Ev (2 ≤ quadOrder + 1) := by upar
  refine JetAt.of_iter ((h x (tiny_patch hx)).of_le l).cd (fun m hm => ?_)
  have u := PB.iter_sub_cut (x := x) (fun t ht => h (t • x) (by
    simp only [norm_smul]
    ugrow [tiny_patch hx, ht.mono And.left, ht.mono And.right]))
    ((hm.and l).mono fun e => e.1.trans e.2)

  simp only [one_mul] at u
  refine .trans (.of_ev_eq (c.mono (fun e => ?_))) (u.trans ?_)
  · rw [e, sub_zero]
  let n : Hy ℕ := quadOrder + 1 - m
  have sn : Std YY (Nat.cast (R := ℝ) n) :=
    ((show Std YY (quadOrder + 1) by upar).of_le (.of_forall (Nat.sub_le _ m))).map _
  have p := hx.rpow sub_powers sn (.of_forall (Nat.cast_nonneg _)) ((scaleOk.rpow_pos q0).mono le_of_lt)
  simp only [Real.rpow_natCast] at p
  refine p.trans (.trans (.of_ev_eq (scaleOk.pos.mono
    (fun h => (Real.rpow_mul_natCast h.le _ n).symm))) (scaleOk.rpow_le ?_))
  have e : Ev (200 * (A : ℝ) * 2 ≤ q0 * quadOrder) := by upar
  have pos : Ev (0 ≤ q0) := by upar
  filter_upwards [e, hm, pos, show Ev (2 ≤ quadOrder) by upar] with i e m p b
  have z : quadOrder ≤ 2 * n := by dsimp [n]; omega
  have z' : (quadOrder : ℝ) ≤ 2 * n := by exact_mod_cast z
  linarith [mul_le_mul_of_nonneg_left z' p]

end

/-! ## Chassis for Taylor approximation -/

namespace Loom

lemma std_order : Std YY quadOrder := std_quadOrder.mono (by decide)

/-- Quality needed of the data we cut at the ticket (in positions
relative to mark). The same YY level for extent and for bounds. -/
def Thick (g : Hy (V 4 → E)) :=
  ∀ y : Hy (V 4), ‖y‖ ≺[yl] 1 → JetAt yl (quadOrder + 1) 1 g y

abbrev Clay (f : Hy (V 4 → E)) := PolyBound driverLvl yl f 1

lemma powers : (yl).StdPowers driverLvl :=
  fun _ h => Budget.level_powers YY (h.mono (by decide))

structure Mold (f g : Hy (V 4 → E)) : Prop where
  clay : Clay f
  thick : Thick g
  cut : Ev (Taylor.cut quadOrder f = Taylor.cut quadOrder g)

variable {f g : Hy (V 4 → E)}

lemma Thick.jet (h : Thick g) : JetAt yl quadOrder 1 g 0 :=
  (h _ (by simp only [norm_zero]; ugrow [])).of_le (.of_forall (Nat.le_succ _))

lemma Thick.cut (h : Thick g) : Mold (Taylor.cut quadOrder g) g :=
  ⟨PolyBound.cut_of_jet powers std_quadOrder h.jet, h, .of_forall (Taylor.cut_cut le_rfl)⟩

lemma Clay.thick (h : Clay f) : Thick f :=
  fun y hy => h.jet (by ugrow [hy]) _

lemma Mold.sound [Scale] [Fact Scale.Ok] {a : Hy (V 4)} (h : Mold f (fun x => g (a + x))) :
    Match a f g := by
  have d : Thick (fun x => f x - g (a + x)) :=
    fun x hx => (h.clay.thick x hx).sub (h.thick x hx)
  have z : Ev (Taylor.cut quadOrder (fun y => f y - g (a + y)) = 0) := by
    filter_upwards [h.clay.thick.jet.cd, h.thick.jet.cd, h.cut] with i p q e
    rw [Taylor.cut_sub p q, e]
    funext
    rw [sub_self]; rfl
  refine ⟨?_, fun x => jet_flat (fun y e => (d y e).mono_budget level_le_sub) z⟩
  filter_upwards [d.jet.cd, z] with i a b using (flat_iff a).mpr b

lemma Mold.add (h : Mold f g) {f' g' : Hy (V 4 → E)} (h' : Mold f' g') :
    Mold (fun x => f x + f' x) (fun x => g x + g' x) := by
  refine ⟨h.clay.add h'.clay, fun y e => (h.thick y e).add (h'.thick y e), ?_⟩
  filter_upwards [h.clay.thick.jet.cd, h.thick.jet.cd, h.cut,
    h'.clay.thick.jet.cd, h'.thick.jet.cd, h'.cut] with i a b c d e k
  rw [Taylor.cut_add a d, Taylor.cut_add b e, c, k]

lemma Mold.mul {f g f' g' : Hy (V 4 → ℝ)} (h : Mold f g) (h' : Mold f' g') :
    Mold (fun x => f x * f' x) (fun x => g x * g' x) := by
  constructor
  · simpa only [mul_one] using h.clay.mul h'.clay
  · intro y e
    simpa only [mul_one] using (h.thick y e).mul (h'.thick y e)
      (Budget.level_powers YY (by upar))
  · filter_upwards [h.clay.thick.jet.cd, h.thick.jet.cd, h.cut,
      h'.clay.thick.jet.cd, h'.thick.jet.cd, h'.cut] with i a b c d e k
    rw [Taylor.cut_mul a d, Taylor.cut_mul b e, c, k]

lemma Thick.congr (h : Thick f) (e : Ev (f = g)) : Thick g :=
  fun y a => (h y a).congr (e.mono fun t => Filter.Eventually.of_forall (congrFun t.symm))

lemma Mold.congr (h : Mold f g) {f' g' : Hy (V 4 → E)} (e : Ev (f = f')) (e' : Ev (g = g')) :
    Mold f' g' := by
  refine ⟨h.clay.congr e, h.thick.congr e', ?_⟩
  filter_upwards [h.cut, e, e'] with i a b c
  rwa [← b, ← c]

lemma Mold.switch (h : Mold f g) {g' : Hy (V 4 → E)} (t : Thick g')
    (e : Ev (jnorm quadOrder (fun y => g' y - g y) 0 = 0)) :
    Mold f g' := by
  refine ⟨h.clay, t, ?_⟩
  filter_upwards [h.cut, h.thick.jet.cd, t.jet.cd, e] with i a b c e
  have z := (flat_iff (c.sub b)).mp e
  rw [Taylor.cut_sub c b] at z
  rw [a]
  exact (sub_eq_zero.mp z).symm

lemma tinyYY [Session] {p : Precision} {t : Hy ℝ}
    (e : t ≺[Budget.level (plan p).stage] 1) : t ≺[yl] 1 :=
  fun g => e (g.mono (Budget.level_mono YY_le_TicketLvl))

lemma exec_cut [Session] [Coords E] [CoordSpace E]
    {p : Precision} {W : Work} {f : Var (V 4 → E)}
    (h : ∀ [Point], Active W → ∀ y : Hy (V 4), ‖y‖ ≺[yl] 1 →
      JetAt (plan p).poly (quadOrder + 1) 1 f y)
    (hf : ∀ y : Var (V 4), Comp (plan p) W y → (∀ [Point], Active W → ‖y‖ ≺[yl] 1) →
      Comp (plan p) W (f y))
    {x : Var (V 4)} (cx : Comp (plan p) W x) :
    Comp (plan p) W (Taylor.cut quadOrder f x) := by
  have s := (std_quadOrder.mono (le_trans (by decide) p.min)).map (Taylor.through (Fin 4))
  refine Comp.poly_low s (fun m em => ?_) cx
  have sm : Std p.level m := (s.map (fun u => (u : Set (Multiset (Fin 4))))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) em
  refine Comp.taylor_coeff f (sm.mono (plan p).early.le) (.const 1)
    ⟨_, (sm.map Multiset.card), .of_forall (by simp)⟩ (fun a y e _ => ?_)
    (fun y cy e => hf y cy (fun a => tinyYY (p := p) (e a).1))
  have j := h a y (tinyYY (p := p) e)
  have l : Ev (m.card + 1 ≤ quadOrder + 1) :=
    em.mono fun hm => Nat.succ_le_succ (Taylor.mem_through.mp hm)
  exact ⟨(j.of_le l).cd, j.iter l⟩

lemma max_order : Ev (quadOrder + 1 ≤ J) := by upar

lemma thick_patch {a : Hy (V 4)} (h : OnPatch YY a (JetAt yl J 1 g)) :
    Thick (fun x => g (a + x)) :=
  fun y e => JetAt.comp_add_left a ((h.halo (by simpa using e)).of_le max_order)

lemma thick_arm {b : Hy Hinge} (h : Hinge.Ingress b) (i : Fin 4) :
    Thick (fun y => b.U (b.mark + y) i) :=
  fun y e => (thick_patch h.U y e).apply i

lemma comp_cut [Session] [Coords E] [CoordSpace E] {p : Precision} {W : Work}
    {f : Var (V 4 → E)} (c : HaloExec p W f)
    (h : ∀ [Point], Active W → Thick f)
    {x : Var (V 4)} (cx : Comp (plan p) W x) :
    Comp (plan p) W (Taylor.cut quadOrder f x) :=
  exec_cut (fun a y e => (h a y e).mono_budget (level_le_sub.trans p.sub_le))
    (fun _ => c.app) cx

end Loom

open Loom

structure Canvas.Bounded (w : Hy Canvas) : Prop where
  U (i : Fin 4) : Clay (w.U i)
  V : Clay w.V
  B : Clay w.B
  Y : Clay w.Y
  T : Clay w.T

lemma Canvas.Bounded.limited {w : Hy Canvas} (h : Canvas.Bounded w) : Canvas.Limited w :=
  ⟨fun i => (h.U i).coeff, h.V.coeff, h.B.coeff, h.Y.coeff, h.T.coeff⟩

/-! ## Canvas at a tiny request -/

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Colors] [ColorsOK]
    {g : Hy Gate} {q : Hy Req} (c : Hy ℤ)

namespace Kine.Mark

variable (h : Mark q g)

include h

lemma ingress : Hinge.Ingress (Colors.hinge (factory q) g c) :=
  ((ColorsOK.good h.tiny).at_cycle c).ingress h.mem

lemma mold_u (i : Fin 4) : Mold ((canvas (factory q) g c).U i)
    (fun x => (Colors.face (factory q) (.arm (arm g i)) c).phase (Colors.mark (factory q) g c + x)) :=
  (thick_arm (h.ingress c) i).cut

section
variable (w : Ev (g.kind = .write))
include w

omit [Bench] [Stock] [Colors] [ColorsOK] in
lemma writing : Ev (g ∈ circuit.writes) :=
  (h.mem.and w).mono fun e => circuit.mem_writes.mpr e

lemma writes : Hinge.Writes (Colors.hinge (factory q) g c) (Colors.red (factory q) g c) :=
  ((ColorsOK.good h.tiny).at_cycle c).writes (h.writing w)

lemma mold_V : Mold (canvas (factory q) g c).V
    (fun x => (Colors.red (factory q) g c).V (Colors.mark (factory q) g c + x)) :=
  (thick_patch (h.writes c w).V).cut.congr
    (w.mono fun e => (ite_eq_left e).symm) (.of_forall rfl)

lemma mold_B : Mold (canvas (factory q) g c).B
    (fun x => (Colors.red (factory q) g c).B (Colors.mark (factory q) g c + x)) :=
  (thick_patch (h.writes c w).B).cut.congr
    (w.mono fun e => (ite_eq_left e).symm) (.of_forall rfl)

lemma mold_Y : Mold (canvas (factory q) g c).Y
    (fun x => (Colors.red (factory q) g c).Y (Colors.mark (factory q) g c + x)) :=
  (thick_patch (h.writes c w).Y).cut.congr
    (w.mono fun e => (ite_eq_left e).symm) (.of_forall rfl)

lemma mold_T : Mold (canvas (factory q) g c).T
    (fun x => (Colors.red (factory q) g c).T (Colors.mark (factory q) g c + x)) := by
  refine ((h.mold_u c 0).add ((h.mold_V c w).mul (h.mold_B c w))).congr
    (w.mono (fun e => funext fun _ => (ite_eq_left (decide_eq_true e)).symm)) ?_
  filter_upwards [(ColorsOK.good h.tiny).match_T, h.writing w] with i a b
  exact funext fun x => (a g b c _).symm

lemma red [Scale] [Fact Scale.Ok] :
    Canvas.MatchesRed (canvas (factory q) g c) (Colors.red (factory q) g c) :=
  ⟨(h.mold_V c w).sound, (h.mold_B c w).sound, (h.mold_Y c w).sound, (h.mold_T c w).sound⟩

end

lemma bounded : Canvas.Bounded (canvas (factory q) g c) := by
  by_cases w : Ev (g.kind = .write)
  · exact ⟨fun i => (h.mold_u c i).clay, (h.mold_V c w).clay, (h.mold_B c w).clay,
      (h.mold_Y c w).clay, (h.mold_T c w).clay⟩
  replace w := ev_not.mpr w
  exact ⟨fun i => (h.mold_u c i).clay,
    (PolyBound.zero powers).congr (w.mono fun e => (ite_eq_right e).symm),
    (PolyBound.zero powers).congr (w.mono fun e => (ite_eq_right e).symm),
    (PolyBound.zero powers).congr (w.mono fun e => (ite_eq_right e).symm),
    (PolyBound.const powers (.const _)).congr
      (w.mono fun e => funext fun _ => (ite_eq_right (by simpa [canvas] using e)).symm)⟩

end Kine.Mark

namespace Kine.ReadMark

variable [ColorsExec] [Session] {p : Precision} {W : Work} {q : Var Req}
    (h : ReadMark p W q g) (c : Var ℤ)

include h

lemma U (i : Fin 4) {x : Var (V 4)} (cx : Comp (plan p) W x) :
    Comp (plan p) W ((canvas (factory q) g c).U i x) := by
  refine comp_cut ?_ (fun a => ((h.mark a).mold_u c i).thick) cx
  have hs : Ev (Hb.Socket.arm (arm g i) ∈ circuit.sockets) :=
    h.mem.mono fun e => by simpa using mem_arm e i
  intro _ e _ cy ey
  refine ((ColorsExec.socket h.req hs c).phase e cy ey).congr (.of fun a => ?_)
  exact ((h.mark (a.up e)).ingress c).center_in.mono fun b =>
    congrArg (fun z => (Colors.face (factory q) (.arm (arm g i)) c).phase (z + _)) (b i)

lemma comp {x : Var (V 4)} (cx : Comp (plan p) W x) :
    Canvas.CompAt (plan p) W (canvas (factory q) g c) x := by
  have u := fun i => h.U c i cx
  by_cases w : Ev (g.kind = .write)
  · have b := ColorsExec.red h.req ((h.mem.and w).mono fun e => circuit.mem_writes.mpr e) c
    have cV : Comp (plan p) W ((canvas (factory q) g c).V x) :=
      (comp_cut b.V (fun a => ((h.mark a).mold_V c w).thick) cx).congr
        (.of fun _ => w.mono fun e => congrFun (ite_eq_left e).symm x)
    have cB : Comp (plan p) W ((canvas (factory q) g c).B x) :=
      (comp_cut b.B (fun a => ((h.mark a).mold_B c w).thick) cx).congr
        (.of fun _ => w.mono fun e => congrFun (ite_eq_left e).symm x)
    have cY : Comp (plan p) W ((canvas (factory q) g c).Y x) :=
      (comp_cut b.Y (fun a => ((h.mark a).mold_Y c w).thick) cx).congr
        (.of fun _ => w.mono fun e => congrFun (ite_eq_left e).symm x)
    exact ⟨u, cV, cB, cY, .ite (.fixed (decide (g.kind = .write) = true))
      ((u 0).add (cV.mul cB)) .one⟩
  replace w := ev_not.mpr w
  constructor
  · exact u
  · exact Comp.zero.congr (.of fun _ => w.mono fun e => by simp [canvas, e])
  · exact Comp.zero.congr (.of fun _ => w.mono fun e => by simp [canvas, e])
  · exact Comp.zero.congr (.of fun _ => w.mono fun e => by simp [canvas, e])
  · exact Comp.one.congr (.of fun _ => w.mono fun e =>
      (ite_eq_right (by simpa [canvas] using e)).symm)

end Kine.ReadMark

/-! ## Actual canvas -/

variable [Annual] [AnnualOK] [Ribbons] [RibbonsOK]

lemma scene_ok [Scale] {c : Hy ℤ} (hc : AliveCycle c) (hg : Ev (g ∈ circuit.gates)) :
    SceneOK g c := by
  have m : Kine.Mark (actual (cal.label c)).req g := ⟨hc.plate.live.tiny, hg⟩
  let := hc.plate.live.ok.fact
  refine ⟨(m.bounded c).limited, fun i => (m.mold_u c i).sound,
    fun i => ?_, fun w => m.red c w⟩
  let x : Hy Hb.Socket := .arm (Kine.arm g i)
  let f : Hy Face := Colors.face (ticket (cal.label c)) x c
  let f' : Hy Face := Ribbons.cut x c
  let a : Hy (V 4) := (scene g c).mark
  have h : Hinge.Ingress (Ribbons.hinge g c) := (RibbonsOK.sharp hc).ingress hg
  have e : Ev ((Ribbons.hinge g c).mark = a) := RibbonsOK.clean_mark.mono fun b => b g c
  have t : Thick (fun y => f'.phase (a + y)) :=
    (thick_arm h i).congr (e.mono fun b => by rw [b]; rfl)
  have j : Ev (jnorm quadOrder (fun y => (f'.phase - f.phase) (a + y)) 0 = 0) := by
    have hx : Ev (x ∈ circuit.sockets) := hg.mono fun b => by simpa [x] using Kine.mem_arm b i
    have e' : Ev (f'.center = a) :=
      (h.center_in.and e).mono fun b => (b.1 i).trans b.2
    filter_upwards [RibbonsOK.phase hc, hx, e', max_order] with j p q r l
    rw [jnorm_comp_add_left, add_zero, ← r]
    exact le_antisymm
      ((jnorm_mono (Nat.le_of_succ_le l)).trans (p x q).le) (jnorm_nonneg ..)
  exact ((m.mold_u c i).switch t j).sound

lemma makeCanvasOK [ColorsExec] : CanvasOK where
  scene_ok := scene_ok
  comp hg ht cx := Kine.ReadMark.comp ⟨ht.req, hg⟩ _ cx

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Quad.makeCanvasOK

section

open Ultra Stab Code Param Feas EAlg
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Taylor cut for wave coefficients -/

namespace Loom

local notation "yl" => Budget.level YY
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reader costs use the sub budget; relax `Thick` to match,
without changing the extent. -/
abbrev Soft [Scale] (f : Hy (V 4 → E)) :=
  ∀ y : Hy (V 4), ‖y‖ ≺[yl] 1 → JetAt sub (quadOrder + 1) 1 f y

abbrev Resin [Scale] (f : Hy (V 4 → E)) := PolyBound driverLvl sub f 1

lemma sub_pow [Scale] : sub.StdPowers driverLvl :=
  fun _ h => sub_powers (h.mono (by decide))

section
variable [Scale] {f : Hy (V 4 → E)}

lemma Thick.soft (h : Thick f) : Soft f :=
  fun _ e => (h _ e).mono_budget level_le_sub

lemma Soft.jet (h : Soft f) : JetAt sub quadOrder 1 f 0 :=
  (h _ (by simp only [norm_zero]; ugrow [])).of_le (.of_forall (Nat.le_succ _))

lemma Soft.resin (h : Soft f) : Resin (Taylor.cut quadOrder f) :=
  PolyBound.cut_of_jet sub_pow std_quadOrder h.jet

end

lemma apoly_cut {f : Hy (ℝ → V 4 → E)} (hf : APoly f)
    (hd : ∀ t : Hy ℝ, Arc t → Ev (ContDiffAt ℝ quadOrder (f t) 0)) :
    APoly (fun t => Taylor.cut quadOrder (f t)) := by
  refine APoly.pi fun x => ?_
  simp only [Taylor.cut_apply]
  refine APoly.sum fun s hs => (APoly.const _).smul (hf.pds (fun t ht => ?_))
  filter_upwards [hs, hd t ht] with i a b
  rw [Multiset.length_toList]
  exact b.of_le (by exact_mod_cast Taylor.mem_through.mp a)

end Loom
open Loom

local notation "yl" => Budget.level YY

open scoped ContDiff

/-! ## Smooth readings -/

/-- A coefficient as a function of the state. -/
structure Gauge (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  read : State → E
  cd (z : State) : State.Good z → ContDiffAt ℝ ∞ read z

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Gauge

def lin : Gauge (WJ.LC SymIx ℝ) := ⟨Reduced.form.lin, ev_const.mp state_lin_cd⟩

variable [Bench] [Scope] [UIdx] (G : Gauge E) (t : Station)

def base (x : V 4) := G.read (stateT t x)

def change (m : Fld) (x : V 4) :=
  fderiv ℝ G.read (stateT t x) (dstateT t m x)

variable [Colors] (g : Gate) (c : ℤ)

def normal := cut t g c (G.base t)

def turn (m : Fld) := cut t g c (G.change t m)

def mix (h : ℝ) (m : Fld) := G.normal t g c + h • G.turn t g c m

end Gauge

variable [Cal.Device] [Cal.Program] [Bench] [Stock]

section
variable [Scope]

/-- Feasibility on clean data. -/
structure Gauge.Runs [Coords E] [CoordSpace E]
    [Session] (p : Precision) (W : Work) (G : Gauge E) : Prop where
  base {x : Var (V 4)} {q : Var Req} :
    DrumVisit p W x → Req.Feasible p W q → Comp (plan p) W (G.base (factory q) x)
  change {x : Var (V 4)} {q : Var Req} {m : Var Fld} :
    DrumVisit p W x → Req.Feasible p W q → VoiceExec p W x m →
    Comp (plan p) W (G.change (factory q) m x)

variable [Session] [DrumExec]

lemma Gauge.lin_runs (p : Precision) (W : Work) :
    lin.Runs p W := ⟨DrumVisit.lin, DrumVisit.dlin⟩

def Gauge.book (n : ℕ) : Gauge ((Fin n → Cc.JetIx SymIx) → Ten ℝ) :=
  ⟨fun z => Cc.taylor Reduced.form z n,
    fun _ h => Cc.taylor_cd _ _ (Reduced.form_smoothAt h) _⟩

set_option synthInstance.maxSize 192 in
lemma Gauge.book_runs [DrumClean] (n : ℕ) (p : Precision) (W : Work) :
    (book n).Runs p W := by
  have w {x : Var (V 4)} {q : Var Req} (v : DrumVisit p W x) (h : Req.Feasible p W q)
      [Point] (a : Active W) : Warm State.Good (stateT (factory q) x) :=
    ((cleanTicket (h.tiny a)).atPoint ((v.radius.ev a).mono fun r => r.trans (by norm_num))).warm
  exact
    { base := fun v h => Kine.book n (v.state h) (w v h)
      change := fun v h m => (Kine.book n).deriv (book n).cd (v.state h) (w v h) (v.dstate h m) }

end

variable [Built] [Colors] [ColorsOK] {g : Hy Gate}

namespace Kine.Mark

variable [Scale] {q : Hy Req} (h : Mark q g) (c : Hy ℤ)
include h

lemma rad_halo {y : Hy (V 4)} (e : ‖y‖ ≺[yl] 1) {b : ℝ} (hb : 0.130 < b) :
    Ev (rad (sp (Colors.mark (factory q) g c + y)) ≤ b) :=
  (Mic.of_zero (by simpa using e)).rad_le_of_lt hb ((h.rad_mark c).mono le_of_lt)

lemma clean_halo {y : Hy (V 4)} (e : ‖y‖ ≺[yl] 1) :
    CleanAt (factory q) (Colors.mark (factory q) g c + y) :=
  (cleanTicket h.tiny).atPoint (h.rad_halo c e (by norm_num))

variable [Scope] [DrumClean] (G : Gauge E)

lemma base : Thick (fun y => G.base (factory q) (Colors.mark (factory q) g c + y)) :=
  fun y e => JetAt.comp_add_left _ (((h.clean_halo c e).transform_bound
    (.const G.read) (.of_forall G.cd)).of_le (by upar))

variable [Fact Scale.Ok]

lemma change {m : Hy Fld} (hm : ReadCost 0 m) :
    Soft (fun y => G.change (factory q) m (Colors.mark (factory q) g c + y)) := by
  intro y e
  have j := Jet.zero_iff.mp ((h.clean_halo c e).dtransform_jet hm.voice
    (.const G.read) (.of_forall G.cd))
  simp only [Real.rpow_zero] at j
  exact JetAt.comp_add_left _ (j.of_le (by upar))

lemma turn_poly : ReadPoly (G.turn (factory q) g c) := by
  intro m a
  have p := (h.clean c).ticket.dstate_poly m a
  exact apoly_cut (APoly.pi fun y => (p.apply _).map _)
    (fun t ht => (h.change c G (a.2 t ht)).jet.cd)

end Kine.Mark

namespace Kine.ReadMark

variable [ColorsExec] [Session] {p : Precision} {W : Work} {q : Var Req}
    (h : ReadMark p W q g) (c : Var ℤ)

include h

omit [ColorsOK] in
lemma coord {y : Var (V 4)} (cy : Comp (plan p) W y) :
    Comp (plan p) W (Colors.mark (factory q) g c + y - tx (cal.time c) 0) := by
  simp only [add_sub_right_comm]
  exact (ColorsExec.mark h.req h.mem c).add cy

lemma visit_halo {y : Var (V 4)} (cy : Comp (plan p) W y)
    (e : ∀ [Point], Active W → ‖y‖ ≺[yl] 1) :
    DrumVisit p W (Colors.mark (factory q) g c + y) :=
  ⟨.of (fun a => (h.mark a).rad_halo c (e a) (by norm_num)), c, h.coord c cy⟩

variable [Coords E] [CoordSpace E] [Scope] [DrumClean] {G : Gauge E}

lemma normal (r : G.Runs p W) {x : Var (V 4)} (cx : Comp (plan p) W x) :
    Comp (plan p) W (G.normal (factory q) g c x) :=
  exec_cut (f := fun y => G.base (factory q) (Colors.mark (factory q) g c + y))
    (fun a y e => (((h.mark a).base c G).soft y e).mono_budget p.sub_le)
    (fun _ cy e => r.base (h.visit_halo c cy e) h.req) cx

lemma turn (r : G.Runs p W) {m : Var Fld} (cm : ReadExec p W (cal.time c) m)
    {x : Var (V 4)} (cx : Comp (plan p) W x) :
    Comp (plan p) W (G.turn (factory q) g c m x) :=
  exec_cut (f := fun y => G.change (factory q) m (Colors.mark (factory q) g c + y))
    (fun a y e => letI := session_ok.fact; ((h.mark a).change c G (cm.unit a) y e).mono_budget p.sub_le)
    (fun _ cy e => r.change (h.visit_halo c cy e) h.req (cm.voice (h.coord c cy))) cx

end Kine.ReadMark

variable [Scope] [DrumClean] [Annual] [AnnualOK]

lemma cleanResult [Scale] {c : Hy ℤ} (hc : AliveCycle c) (hg : Ev (g ∈ circuit.gates)) :
    CleanResult g c := by
  let := hc.plate.live.ok.fact
  have h : Kine.Mark (actual (cal.label c)).req g := ⟨hc.plate.live.tiny, hg⟩
  have b := h.base c .lin
  exact ⟨b.cut.sound, b.cut.clay.coeff, fun hx => (b.soft.resin.jet hx 0).val,
    fun hm hx => ((h.change c .lin hm).resin.jet hx 0).val, h.turn_poly c .lin⟩

lemma makeCleanOK [ColorsExec] [DrumExec] : CleanOK where
  result := cleanResult
  nom_comp hg ht cx := Kine.ReadMark.normal ⟨ht.req, hg⟩ _ (Gauge.lin_runs ..) cx
  vary_comp hg ht cm cx := Kine.ReadMark.turn ⟨ht.req, hg⟩ _ (Gauge.lin_runs ..) cm cx

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Quad.makeCleanOK

section

open Ultra Stab Code Param Feas EAlg
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix
local notation "yl" => Budget.level YY

namespace Loom

/-! ## Cut Nominal + Variation -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Scale] [Fact Scale.Ok] {x : Hy (V 4)}

lemma Soft.price {f : Hy (V 4 → E)} (h : Soft f) (hx : ‖x‖ ≲[sub] hh ^ q0) :
    ‖f x - Taylor.cut quadOrder f x‖ ≲[sub] hh ^ (200 * (A : ℝ)) := by
  have c : Soft (Taylor.cut quadOrder f) :=
    fun y e => h.resin.jet (by ugrow [e, level_le_sub]) _
  refine (jet_flat (fun y e => (h y e).sub (c y e)) ?_ hx).val
  filter_upwards [h.jet.cd, c.jet.cd] with i a b
  rw [Taylor.cut_sub a b, Taylor.cut_cut le_rfl]
  exact funext fun _ => sub_self _

/-- Cut both the nominal and the variation in a forecast. -/
lemma forecast_cut {N D : Hy (V 4 → E)} {z : Hy E} {h : Hy ℝ}
    (r : h ≲[sub] 1) (hx : ‖x‖ ≲[sub] hh ^ q0) (n : Soft N) (d : Soft D)
    (p : ‖z - N x - h • D x‖ ≲[sub] hh ^ (2 * nCost)) :
    ‖z - (Taylor.cut quadOrder N x + h • Taylor.cut quadOrder D x)‖ ≲[sub]
      hh ^ (1.995 * (A : ℝ)) := by
  have d' : ‖h • (D x - Taylor.cut quadOrder D x)‖ ≲[sub] hh ^ (200 * (A : ℝ)) := by
    simp only [norm_smul]
    ugrow [r, d.price hx]
  refine PB.congr (PB.add (p.trans (scaleOk.rpow_le (by upar)))
    ((PB.add (n.price hx) d').trans (scaleOk.rpow_le (by upar)))) ?_
  exact .of_forall (by intro; rw [smul_sub]; abel)

end Loom

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Colors] [Annual]

/-- Local reading, for comparing both wave and Taylor book. -/
structure Reading [Scale] (g : Hy Gate) (c : Hy ℤ) (h : Hy ℝ)
    (m n : Hy Fld) (x : Hy (V 4)) : Prop where
  mark : Kine.Mark (actual (cal.label c)).req g
  unit : h ≲[sub] 1
  reader : ReadCost 0 m
  valid : ValidN n
  chamber : InCh ((scene g c).mark + x)
  forecast : Forecast (ticket (cal.label c)) (((scene g c).mark + x) 0)
  echo : DrumEcho n (h • m) ((scene g c).mark + x)
  patch : ‖x‖ ≲[sub] hh ^ q0

variable [Cal.DeviceOK] [ColorsOK]

namespace Reading

variable [Scale] {g : Hy Gate} {c : Hy ℤ} {h : Hy ℝ} {m n : Hy Fld} {x : Hy (V 4)}

lemma build [AnnualOK] (hc : AliveCycle c) (hg : Ev (g ∈ circuit.gates))
    (hw : h ≐[sub] hh) (hm : ReadCost 0 m) (hn : ValidN n)
    (he : ReaderHere (scene g c).mark h m n) (hx : ‖x‖ ≲[sub] hh ^ q0) :
    Reading g c h m n x := by
  let := hc.plate.live.ok.fact
  have p : Kine.Mark (actual (cal.label c)).req g := ⟨hc.plate.live.tiny, hg⟩
  let a : Hy (V 4) := (scene g c).mark
  have cy : Ev (c = cal.cycle (a 0)) :=
    ((ColorsOK.good p.tiny).timing.time_mark.and hg).mono fun e =>
      (cal.cycle_eq_iff.mpr ⟨(e.1 g e.2 c).1.le, (e.1 g e.2 c).2⟩).symm
  have f : Forecast (ticket (cal.label c)) (a 0) :=
    ⟨aliveYear_iff_alive.mp (hc.congr_cycle cy), a 0, by simp only [sub_self]; ugrow [],
      cy.mono fun e => congrArg (fun i => ticket (cal.label i)) e⟩
  have mic : Mic 0 a (a + x) := .of_zero (by simpa using tiny_patch hx)
  have t := mic.time.lim
  have f' := f.shift (t.mono level_le_powb)
  have r := p.rad_halo c (tiny_patch hx) (b := 0.131) (by norm_num)
  refine ⟨p, hw.1.trans scaleOk.strict.bound, hm, hn,
    ⟨f'.alive, Inner.of_le (by unfold Rcpu; norm_num) r⟩, f', ?_, hx⟩
  refine ⟨(he _ t r).mono fun e => e.symm, fun y hy => ?_⟩
  exact (he y (by simpa only [a, sub_add_sub_cancel] using hy.time.add t)
    (hy.radius.mono fun e => e.trans (by norm_num))).mono fun e => e.symm

end Reading

variable [Scope] [DrumClean] [Drum] [DrumForecast] [DrumOK] [CbLow]

lemma Reading.price [Scale] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {g : Hy Gate} {c : Hy ℤ} {h : Hy ℝ} {m n : Hy Fld} {x : Hy (V 4)}
    (r : Reading g c h m n x) (G : Gauge E) :
    ‖G.read (state (Z n) ((scene g c).mark + x)) -
      G.mix (ticket (cal.label c)) g c h m x‖ ≲[sub] hh ^ (1.995 * (A : ℝ)) := by
  let := r.forecast.alive.ok.fact
  refine Loom.forecast_cut r.unit r.patch (r.mark.base c G).soft
    (r.mark.change c G r.reader) ?_
  have p := (r.valid.atZ r.chamber).echo r.forecast r.echo
  refine PB.congr (p.transform (.const G.read) (.of_forall G.cd)).val ?_
  exact (p.forecast.clean.scale_state p.direction).mono fun e => by
    rw [← e.self_of_nhds, Pi.smul_apply, map_smul]; rfl

lemma Reading.lc_price [Scale] {g : Hy Gate} {c : Hy ℤ} {h : Hy ℝ}
    {m n : Hy Fld} {x : Hy (V 4)} (r : Reading g c h m n x) :
    ‖lc n ((scene g c).mark + x) - clean g c h m x‖ ≲[sub] hh ^ (1.995 * (A : ℝ)) :=
  letI := r.forecast.alive.ok.fact
  Loom.forecast_cut r.unit r.patch (r.mark.base c .lin).soft (r.mark.change c .lin r.reader)
    ((r.valid.atZ r.chamber).lc_echo r.forecast r.echo).val

lemma makeCleanAgrees [AnnualOK] : CleanAgrees where
  approx hc hg _ hw hm hn he hx :=
    (Reading.build hc hg hw hm hn he hx).lc_price

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Quad.makeCleanAgrees

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad
