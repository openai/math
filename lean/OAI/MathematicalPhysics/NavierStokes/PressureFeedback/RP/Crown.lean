module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP.Duet
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP.Site
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Premium

/-!
# Joining the two geometry quotes

At a site, the stack's leading frames look just like
those of a single island — use a constant extension backwards
or forwards for the opposite slots. This works through all
the shifts tested in the geometry price; yards ensure separation.
Thus we can patch two geometry claims using these charts:

* every node and edge meets the vertical slack grade;
* the last node has a final geometry quote, now on the
  whole workspace.

Also verify kinematics for the slack certificate.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.RP

open PressureFeedback NonlinearStack Analysis.AsymptoticField Set Cadence DifferentialLayer
open scoped FastCol Matrix Matrix.Norms.Elementwise
open HarmonicTransfer (FarApart)
open Material (Farm)

section

open Vertical Vertical.Ladder MovingDomain
open BufferedCylinder (Day Hall)
open Real (exp)

variable [Scale] [p : Params] [Calendar]

/-! ## Kinematics, quote radius and spatial shift bounds -/

abbrev Moving (f : Vertical.Pt PolarPhase.KP → DifferentialLayer.Defo 𝓡) : Prop :=
  ∀ q ∈ world.S, (f q).1.det = 1 ∧ dirDerivWithin world.U 1 (fun t => (f (t, q.2)).1) q.1 = (f q).2

omit p in
theorem moving {row : Node 5 → DifferentialLayer.Defo world.Sym}
    {n} (h : Chamber.Follows (w := world) (row n) 0) :
    Moving (ladder row n) := by
  intro q hq
  have e := h.speed q hq
  rw [Pi.zero_apply, zero_mul, add_zero] at e
  exact ⟨h.det q hq, e⟩

omit p [Calendar] in
open Geo Geo.Final in
theorem arcs {f g H Z G a b} (h : Arcs f H Z G a)
    (ab : a ≤ b) (hfg : EqOn g f MovingDomain.slit) : Arcs g H Z G b :=
  let u := h.congr hfg
  { u with sector := u.sector.mono ab }

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [BannerID]

omit [Calendar] in
theorem shift_small [FarApart] {t v} (h : ‖(sheet banner VorticityClearance.air).cap t v‖ < 1) :
    ‖v.1‖ ≤ exp (-p.B 281) := by
  rw [pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
  intro i
  rw [Prod.norm_def, max_lt_iff] at h
  have hv : exp (if i = 2 then Wind.cut else Wind.hLog) * ‖v.1 i‖ < 1 := by
    rw [← norm_cpowN, ← norm_mul]
    exact (norm_le_pi_norm _ i).trans_lt h.1
  rw [← mul_le_mul_iff_right₀ (Real.exp_pos (if i = 2 then Wind.cut else Wind.hLog))]
  exact hv.le.trans (by split <;> trop)

/-! ## Charts and patching -/

structure Here (r g : Ladder) (q : Vertical.Pt PolarPhase.KP) : Prop where
  mem : q ∈ world.S
  eq (n) : r n q = g n q

/-- Chart at one spatial site. Its own stack `g`:
  - globally kinematic with good node prices;
  - on each edge either has a good quote, or is idle
    (only allowed at sites with closed gate).

It sees the joint stack `r`: agrees on an entire spatial neighborhood,
large enough for all prices (and all independent angles). -/
structure View (r g : Ladder) (x : AsymptoticVector3) : Prop where
  moving (n) : Moving (g n)
  node (n) : NodeGrade banner VorticityClearance.air (g n)
  edge (θ) (i : Slot 5) :
    EdgeGrade banner VorticityClearance.air i (g i.castSucc) (g i.succ) ∨
    (g i.castSucc = g i.succ ∧ ¬ banner.Active i (x, θ))
  see : ∀ y, ‖y - x‖ ≤ exp (-p.B 281) → ∀ t ∈ world.U, ∀ θ, Here r g (t, y, θ)

namespace View

variable {r g : Ladder} {x : AsymptoticVector3} (v : View r g x)
include v

lemma center {t} (ht : t ∈ world.U) θ : Here r g (t, x, θ) :=
  v.see x (by rw [sub_self, norm_zero]; positivity) t ht θ

lemma idle {q} (h : Here r g q) {n m} (e : g n = g m) :
    jumpMatrix (g n q) (g m q) = 0 := by
  have det : (g m q).1.det = 1 := (v.moving m q h.mem).1
  rw [e, jumpMatrix, Matrix.nonsing_inv_mul _ (det ▸ isUnit_one), sub_self]

omit v

wvariable Datebook GridOK Routes

variable {q : Vertical.Pt PolarPhase.KP}

lemma here (v : View r g q.2.1) (hq : q ∈ (sheet banner VorticityClearance.air).dom) : Here r g q :=
  v.center (Datebook.U.symm ▸ air_screen hq.1) q.2.2

lemma shift [FarApart] (v : View r g q.2.1) (hq : q ∈ (sheet banner VorticityClearance.air).dom)
    {u} (hu : ‖(sheet banner VorticityClearance.air).cap q.1 u‖ < 1) :
    Here r g (q + (0, u)) := by
  rcases q with ⟨t, z⟩
  rw [Prod.mk_add_mk, add_zero]
  apply v.see _ _ _ (v.here hq).mem.1
  simpa using shift_small hu

wvariable Assigned Anchored

lemma arc (v : View r g q.2.1) (hq : q ∈ (sheet banner VorticityClearance.air).dom)
    {w} (hw : w ∈ VorticityClearance.air.width q.1) {s} (hs : s ∈ MovingDomain.slit) :
    Here r g (q.1 + s * w, q.2) :=
  v.center (Datebook.U.symm ▸ page (air_screen hq.1) hw hs) q.2.2

end View

section
wvariable FarApart Datebook Assigned Anchored GridOK Routes

/-- Given these charts at every site, patch all node and edge quotes. -/
lemma grade {r : Ladder} (h : ∀ z ∈ banner.S, ∃ g, View r g z.1) :
    r.Grade banner VorticityClearance.air where
  det n q hq := by
    obtain ⟨g, v⟩ := h _ hq.2
    rw [(v.here hq).eq]
    exact (v.moving n q (v.here hq).mem).1
  node n := {
    columns q hq := by
      obtain ⟨g, v⟩ := h _ hq.2
      rw [(v.here hq).eq]
      exact (v.node n).columns q hq
    sector q hq w hw := by
      obtain ⟨g, v⟩ := h _ hq.2
      obtain ⟨a, ha, sec⟩ := (v.node n).sector q hq w hw
      exact ⟨a, ha, sec.congr (fun _ hs => congrArg Prod.fst ((v.arc hq hw hs).eq n))⟩
    strain q hq w hw := by
      obtain ⟨g, v⟩ := h _ hq.2
      exact ((v.node n).strain q hq w hw).congr fun _ hs =>
        congrArg strainRate ((v.arc hq hw hs).eq n)
    static z hz t ht u hu := by
      obtain ⟨g, v⟩ := h z hz
      rw [(v.here (q := (t, z)) ⟨ht, hz⟩).eq, (v.here (q := (u, z)) ⟨hu, hz⟩).eq]
      exact (v.node n).static z hz t ht u hu
    horizontal q hq := by
      obtain ⟨g, v⟩ := h _ hq.2
      rw [(v.here hq).eq]
      exact (v.node n).horizontal q hq
    relative q hq u hu := by
      obtain ⟨g, v⟩ := h _ hq.2
      rw [(v.here hq).eq, (v.shift hq hu).eq]
      exact (v.node n).relative q hq u hu
  }
  edge i := {
    plane z hz active := by
      obtain ⟨g, v⟩ := h z hz
      have e := (v.edge z.2 i).resolve_right (fun e => e.2 active)
      obtain ⟨m, brace, a⟩ := e.plane z hz active
      refine ⟨m, brace, fun t ht => ?_⟩
      rw [(v.here (q := (t, z)) ⟨ht, hz⟩).eq]
      exact a t ht
    drift strong q hq u hu := by
      obtain ⟨g, v⟩ := h _ hq.2
      simp only [(v.here hq).eq, (v.shift hq hu).eq]
      rcases v.edge q.2.2 i with e | ⟨e, -⟩
      · exact e.drift strong q hq u hu
      · rw [v.idle (v.here hq) e, v.idle (v.shift hq hu) e, sub_self, norm_zero]
        positivity
    weak weak q hq := by
      obtain ⟨g, v⟩ := h _ hq.2
      rw [(v.here hq).eq, (v.here hq).eq]
      rcases v.edge q.2.2 i with e | ⟨e, -⟩
      · have ⟨fare, spin⟩ := e.weak weak q hq
        refine ⟨fun w hw => (fare w hw).congr (fun _ hs => ?_), spin⟩
        rw [(v.arc hq hw hs).eq, (v.arc hq hw hs).eq]
      · rw [e, sub_self, norm_zero]
        refine ⟨fun w hw => ?_, (Real.exp_pos _).le⟩
        refine ((LineExtensionBound.zero _).mono
          (Real.exp_pos _).le).congr fun _ hs => ?_
        rw [(v.arc hq hw hs).eq, (v.arc hq hw hs).eq]
        exact v.idle (v.arc hq hw hs) e
  }

structure Crowned (r : Ladder) : Prop where
  speed (n) : ∀ q ∈ world.S,
    dirDerivWithin univ 1 (fun t => (r n (t, q.2)).1) q.1 = (r n q).2
  quote : Geo.Final.Quote (r 6)
  grade : r.Grade banner VorticityClearance.air

/-- Two charts; hence we can patch also the uniform final quote. -/
lemma patch (fit : banner.Fits world) {r i o : Ladder}
    (qi : Geo.Final.Quote (i 6))
    (qo : Geo.Final.Quote (o 6))
    (view : ∀ z ∈ world.W, View r i z ∨ View r o z) : Crowned r := by
  have charts z (hz : z ∈ world.W) : ∃ g, View r g z := by
    rcases view z hz with v | v <;> exact ⟨_, v⟩
  refine ⟨?_, ?_, grade fun _ hz => charts _ (fit.W.symm ▸ hz.1)⟩
  · intro n q hq
    obtain ⟨g, v⟩ := charts _ hq.2.1
    have eq : EqOn (fun t => (r n (t, q.2)).1) (fun t => (g n (t, q.2)).1) world.U :=
      fun _ ht => congrArg Prod.fst ((v.center ht q.2.2).eq n)
    rw [(v.center hq.1 q.2.2).eq n, dirDerivWithin_congr_open fit.world.open_U hq.1 eq,
      ← dirDerivWithin_of_mem_nhds (fit.world.open_U.mem_nhds hq.1)]
    exact (v.moving n q hq).2
  exact {
    arcs := by
      obtain ⟨a, ha, i⟩ := qi.arcs
      obtain ⟨b, hb, o⟩ := qo.arcs
      refine ⟨max a b, max_lt ha hb, fun u hu w hw z hz θ => ?_⟩
      rcases view _ (Datebook.W.symm ▸ hz) with v | v
      · exact arcs (i u hu w hw z hz θ) (le_max_left ..) fun _ hs => congrArg _
          ((v.center (Datebook.U.symm ▸ page hu hw hs) θ).eq 6)
      · exact arcs (o u hu w hw z hz θ) (le_max_right ..) fun _ hs => congrArg _
          ((v.center (Datebook.U.symm ▸ page hu hw hs) θ).eq 6)
    variation u hu z hz θ θ' d := by
      have hw : u ∈ world.U := Datebook.U.symm ▸ hu
      rcases view _ (Datebook.W.symm ▸ hz) with v | v <;>
        rw [(v.center hw θ).eq, (v.center hw θ').eq]
      · exact qi.variation u hu z hz θ θ' d
      · exact qo.variation u hu z hz θ θ' d
  }

end

/-! ## Producing the charts -/

namespace Duet

variable [Harp] [Material.Farm]
wvariable CastTicket

omit [BufferedCylinder.Day] [BufferedCylinder.Hall] in
lemma split_stack (h : Duet) (x n) :
    arrangement.F x n = isleI.tide x (min n 2) + isleO.ref x (max n 2) := by
  rcases lt_or_ge n 2 with a | a
  · have start : isleO.start = 2 := CastTicket.h_start
    have eq : arrangement.F x n = arrangement.reserve.ref x 0 + isleI.tide x n :=
      h.during (by change (0 : Node 5) < 6; decide) x (Fin.zero_le _) a
    rw [min_eq_left a.le, max_eq_right a.le, eq, reserve_base,
      ← start, Isle.ref_start, outer_base, add_comm]
  · rw [min_eq_right a, max_eq_left a]
    exact h.after x a

wvariable FarApart Datebook Assigned Anchored GridOK Routes Concert Postlude YardLaws

variable [Isle.Theory]

/-- Use the two leading reference rows with constant extensions.
For each spatial site choose one:

1. On the steps belonging to that island, get the edge quote already.
   On all other steps we have the idle case (the site is off the
   other island's shore).
2. For the actual joint stack, equality throughout the neighborhood:
   there the other island's tide is zero.
-/
theorem crowned (h : Duet) {x} (hx : banner.Plays 6 x) : Crowned (ladder (arrangement.F x)) := by
  have wi := Concert.focus.walk (hx.legal (by decide))
  have wo := Concert.halo.walk (hx.legal le_rfl)
  have ci := Postlude.focus wi
  have co := Postlude.halo wo
  refine patch (i := ladder (focus.frame x) ∘ (min · 2)) (o := ladder (halo.frame x) ∘ (max · 2))
    h.pan.fits ci.finish co.finish ?_
  intro z hz
  have low n : isleI.start ≤ n := CastTicket.f_start.le.trans (Fin.zero_le _)
  have start : isleO.start = 2 := CastTicket.h_start
  have stable {y} (d : ‖y - z‖ ≤ exp (-p.B 281)) : y ∈ world.W := by
    rw [Datebook.W] at hz ⊢
    exact YardLaws.stable hz d
  have region {y u} (d : ‖y - u‖ ≤ exp (-p.B 281)) (hu : u ∈ isleO.shore) :
      y ∈ isleO.shore := by
    rw [outer_shore] at hu ⊢
    exact YardLaws.stable hu d

  rcases (em (z ∈ isleO.shore)).symm with off | on
  · -- follow the inner stack
    have ready : isleO.Ready banner pantry terms (p.B 459) 6 :=
      (h.last (by change (2 : Node 5) ≤ 6; decide)).1.ready
    refine Or.inl ⟨fun n => moving (wi.follows _ (low _) (min_le_right n 2)),
      fun n => ci.node _ (Fin.zero_le _) (min_le_right n 2), ?_, ?_⟩
    · intro θ i
      simp only [Function.comp_apply]
      rcases le_or_gt i.succ 2 with e | e
      · rw [min_eq_left e, min_eq_left (Fin.castSucc_lt_succ.le.trans e)]
        exact Or.inl (ci.edge i (Fin.zero_le _) e)
      · have le : 2 ≤ i.castSucc := Nat.le_of_lt_succ e
        rw [min_eq_right le, min_eq_right e.le]
        exact Or.inr ⟨rfl, fun a =>
          off ((ready i (start.le.trans le) (Fin.le_last _)).shore hz a)⟩
    · intro y d t ht θ
      have iy : y ∉ isleO.shore := fun hy => off (region (by rwa [norm_sub_rev]) hy)
      refine ⟨⟨ht, stable d, trivial⟩, fun n => ?_⟩
      have le := Fin.le_last (max n 2)
      have zero := ((ready.mono le).tide h.pan).dormant
        (hx.legal le) (z := (y, θ)) (stable d) iy t ht
      change world.pathF (y, θ) (arrangement.F x n) t =
        world.pathF (y, θ) (isleI.ref x (min n 2)) t
      rw [h.split_stack, add_comm, Isle.ref, Isle.ref, pathF_add, pathF_add,
        zero, add_zero, pathF_add, inner_base, outer_base]
  · -- follow the outer stack
    have inside := disjoint_left.mp apart
    have ready : isleI.Ready banner pantry terms (p.B 459) 2 :=
      (h.middle (by change (0 : Node 5) < 6; decide)).1.ready
    have le n : isleO.start ≤ max n 2 := start.le.trans (le_max_right n 2)
    refine Or.inr ⟨fun n => moving (wo.follows _ (le n) (Fin.le_last _)),
      fun n => co.node _ (le_max_right n 2) (Fin.le_last _), ?_, ?_⟩
    · intro θ i
      simp only [Function.comp_apply]
      rcases le_or_gt i.succ 2 with e | e
      · rw [max_eq_right e, max_eq_right (Fin.castSucc_lt_succ.le.trans e)]
        exact Or.inr ⟨rfl, fun a => inside on ((ready i (low _) e).shore hz a)⟩
      · have le : 2 ≤ i.castSucc := Nat.le_of_lt_succ e
        rw [max_eq_left le, max_eq_left e.le]
        exact Or.inl (co.edge i le (Fin.le_last _))
    · intro y d t ht θ
      have iy := inside (region d on)
      refine ⟨⟨ht, stable d, trivial⟩, fun n => ?_⟩
      have zero := ((ready.mono (min_le_right n 2)).tide h.pan).dormant
        (hx.legal (Fin.le_last _)) (z := (y, θ)) (stable d) iy t ht
      change world.pathF (y, θ) (arrangement.F x n) t =
        world.pathF (y, θ) (isleO.ref x (max n 2)) t
      rw [h.split_stack, pathF_add, zero, zero_add]

theorem steps [PantryAPI] (h : Duet) {x} (hx : banner.Plays 6 x) (F) :
    Steps banner (arrangement.pack x F).toFrame where
  pref n := (h.bill (Fin.le_last n)).pref (hx.mono (Fin.le_last _))
  velocity i := (SPred.pref (h.fit hx i (Fin.le_last _)).ready.knob_loc.2).1
  child i := by
    have edge := (h.pass i (Fin.le_last _)).jump x
    rw [no_seam, ite_self, sub_eq_zero] at edge
    exact (h.fit hx i (Fin.le_last _)).child.trans edge
  speed n q hq :=
    have hr : RegularAt (fun q => (ladder (arrangement.F x) n q).1) q :=
      (h.pan.world.reg_mat _).regAt (h.pan.world.open_S.mem_nhds hq)
    (hr.dirDerivWithin_left 1).symm.trans ((h.crowned hx).speed n q hq)

attribute [local instance] planned

theorem crown [PantryAPI] (h : Duet) : Crown where
  geometry hx _ := (h.crowned hx).quote
  steps hx := h.steps hx
  grade hx _ := (h.crowned hx).grade

end Duet
end

public theorem checkout [Isle.Theory] [PantryAPI] [SolverTheory] :
    WStep (FarApart GridOK Depth₁ Datebook Assigned Anchored Ink Shape
      CastTicket Concert Postlude YardLaws Routes
      Hosted StressInverse.Law ApertureScript.Badged ApertureScript.CounterRP
      CoupledStages.TreePlan CoupledStages.Blossomed ApertureScript.HarpReplay Playbill.Playback)
      (Tree Purpose PivotSheet Crown : Fruit) := by
  filter_upwards
  intros
  have h := duet
  exact ⟨planned, h.purpose, h.pivot, h.crown, fruit⟩

end PressureFeedback.RP

end

end OAI.MathematicalPhysics.NavierStokes
