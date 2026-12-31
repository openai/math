module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build.Vet
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build

open scoped Names

open_stabilization_methods

/-!
# High gain for the corrected residual

Estimate the value by applying the packet identity to a short exact
motion through the eye. The Taylor error uses uniform smoothness in
the aligned coordinates; the indicial main term has high gain by
row cancellation.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar

section
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ SmoothBranching.Ultra
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

open scoped SmoothBranching.Weyl.Fast Quick
open Indicial hiding base
open SmoothBranching.Ultra.Budget (base)

variable {θ : Turf} (hθ : θ.Valid)

section
open SmoothBranching.Extensions
variable [Engine]

def Moment (i : Input θ) (t : ℝ) : Prop := ∃ T, Span T ∧ i.Motion T ∧ t ∈ T

include hθ in
lemma shoot [FlowAPI] {j : Input θ} {t}
    (cg : ContDiff ℝ (buffer θ) j.g)
    (ct : Continuous j.tip)
    (hg : (j.view t).Fine)
    (hok : ∀ s, (j.frame s).OK) : ∃ i, Moment i t ∧ study i t = study j t := by
  let T : Set ℝ := {s | Reduced.Good (j.g (j.tip s)).2}
  have hb : j.Base T := ⟨⟨hg.bright, fun s _ => hok s, fun _ h => h⟩,
    fun _ _ _ => cg.fst.contDiffAt, fun _ _ _ => cg.snd.contDiffAt⟩
  have ht : T ∈ 𝓝 t := ((cg.snd.continuous.comp ct).continuousAt).eventually (Reduced.isOpen_good.mem_nhds hg.good)
  obtain ⟨f, hf, U, hu, hm⟩ := FlowAPI.local_motion hθ hb (mem_interior_iff_mem_nhds.mpr ht)
  obtain ⟨p, q, hpq, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  have hT : Span (Ioo p q) := ⟨convex_Ioo .., (Set.Ioo_infinite (hpq.1.trans hpq.2)).nontrivial⟩
  refine ⟨j.setQ f, ⟨_, hT, ⟨hm.toBase.mono hs, fun _ h => hm.law _ (hs h), hm.qclass.mono hs⟩, hpq⟩, ?_⟩
  change (_, f t, jar _ j.g ((f t).frame.pt t))=_
  rw [hf]; rfl

include hθ in
lemma realize [FlowAPI] {a : Eye θ} (ha : a.Fine) (t) : ∃ i, Moment i t ∧ study i t = a := by
  rw [← show study (a.model t) t = a from Lens.lens_model ..]
  exact shoot hθ (Lens.cd_model ..) (continuous_id.tx (continuous_const (y := site a)))
    (by rw [Lens.view_model]; exact ha) (fun _ => ha.ok)

variable {i : Input θ} {t : ℝ}

lemma Moment.fine (m : Moment i t) : (study i t).Fine :=
  let ⟨_, _, h, e⟩ := m; h.lens e

lemma Moment.frame (m : Moment i t) : ContDiffAt ℝ 2 i.frame t :=
  let ⟨_, _, h, e⟩ := m; h.qclass.fclass _ e

variable [AlignAPI]

abbrev Letter := V 4 → Lead

def ribbon (i : Input θ) (t : ℝ) (l : Letter) : Slice := slice t (i.al l)

lemma Moment.ribbon (m : Moment i t) (l) : ribbon i t l =
    fun x => (slice t l ((i.frame t).X x)).push ((i.shot t).pull x) := by
  funext x
  unfold Build.ribbon slice Input.al chart
  simp only [tx_zero, sp_tx]
  rw [AlignAPI.unchart_jet m.fine.ok m.frame]
  rfl

lemma Moment.ribbon_eq {n} (m : Moment i t) {l l' : Letter} {c : ℝ}
    (h : EqJet n (slice t l) (c • slice t l') (site (study i t))) :
    EqJet n (Build.ribbon i t l) (c • Build.ribbon i t l') 0 := by
  have cp : ContDiffAt ℝ n ((i.shot t).pull) 0 := ((AlignAPI.cd_pull (F := i.shot t) m.fine.ok 0).of_le (le_smooth _)).comp 0
    (contDiffAt_const.prodMk contDiffAt_id)
  have cx : ContDiffAt ℝ n ((i.frame t).X) 0 := Slot.cd_X contDiffAt_const contDiffAt_id
  have g := ((h.comp_of_eq (EqJet.refl cx) rfl).prodMk (EqJet.refl cp)).post LC.push_cd.contDiffAt
  rw [m.ribbon, m.ribbon]
  simp only [Pi.smul_apply, LC.smul_push] at g
  exact g

def veto (a : Eye θ) (e : Book) : Letter := fun z => vet e (sp z, a)

omit [Engine] [AlignAPI] in
lemma slice_veto (a : Eye θ) (e : Book) (t) : slice t (veto a e) = fun x => vet e (x, a) := by
  funext x; simp [slice, veto]

variable [LocatorAPI]

include hθ

lemma vetted (m : Moment i t) (e : Book) (d0) :
    i.script (N θ) d0 (veto (study i t) e) t = e.1 • i.script (N θ) d0 i.lc t := by
  obtain ⟨T, hT, hi, ht⟩ := m
  have h := AlignAPI.aligned hθ (hi.lamp hθ) ht
  have cl : ContDiffAt ℝ (N θ) (ribbon i t i.lc) 0 := h.cd.of_le (by exact_mod_cast (show N θ ≤ 50 * N θ by omega))
  have jet : EqJet (N θ) (ribbon i t (veto (study i t) e)) (e.1 • ribbon i t i.lc) 0 :=
    Moment.ribbon_eq ⟨T, hT, hi, ht⟩ (by rw [slice_veto]; exact vet_jet hθ hi ht e)
  change Indicial.write _ _ _ (ribbon i t _) = _ • Indicial.write _ _ _ (ribbon i t _)
  rw [write_eq_code _ _ jet.left, write_eq_code _ _ cl, jet.jar_eq, ← (lin_code _ _).map_smul]
  exact congrArg _ (Jar.jar_smul _)

end

/-! ## Uniformity along the slice -/

variable {i : Hy (Input θ)} {t o : Hy ℝ}
 {A B : Hy ℝ}

section
variable [Engine]

structure Instant (i : Hy (Input θ)) (t : Hy ℝ) : Prop where
  m : Ev (Moment i t)
  ey : ∃ a, a.Fine ∧ Near (𝓝 a) (study i t)

lemma Instant.r (m : Instant i t) : ∃ r, Bright θ r ∧ Near (𝓝 r) i.r :=
  let ⟨_, h, n⟩ := m.ey; ⟨_, h.bright, n.fst⟩

lemma Instant.scan (m : Instant i t) {x : Hy (V 3)} (hx : ‖x‖ ≲[base] 1) : SumView ((x, study i t)) := by
  obtain ⟨_, ha, n⟩ := m.ey
  obtain ⟨y, h⟩ := nsNear hx
  exact ⟨(y, _), ha, h.prodMk n⟩

variable [AlignAPI] [LocatorAPI]
include hθ
lemma Instant.shot (m : Instant i t) : ∃ F, F.1.OK ∧ Near (𝓝 F) (i.shot t) := by
  obtain ⟨a, ha, n⟩ := m.ey
  have h : θ.a + 1 ≤ focus θ := by unfold focus; have := q_sizes hθ; omega
  let b := a.low h
  have c := AlignAPI.cd_shot hθ (a := b) (by rw [Lens.Fine]; unfold b; rw [Lens.view_low]; exact ha)
  refine ⟨_, ha.ok, ((n.map_nhds (Lens.lowL h).continuous.continuousAt).map_nhds c.continuousAt).congr ?_⟩
  filter_upwards [m.m] with _ m
  obtain ⟨T, hT, hi, ht⟩ := m
  exact (AlignAPI.sliceRead hθ hT (hi.lamp hθ) ht).shot

def RibbonBound (i : Hy (Input θ)) (t : Hy ℝ) (l : Hy Letter) (A : Hy ℝ) : Prop :=
  ∀ x : Hy (V 3), ‖x‖ ≲[base] 1 → JetAt base (N θ + 1) A (ribbon i t l) x

lemma Instant.align (m : Instant i t) {l : Hy Letter}
    (h : ∀ x : Hy (V 3), ‖x‖ ≲[base] 1 → JetAt base (N θ + 1) A (slice t l) x) :
    RibbonBound i t l A := by
  intro x hx
  obtain ⟨F, hF, hn⟩ := m.shot hθ
  obtain ⟨y, hy⟩ := nsNear hx
  have j : JetAt base (N θ + 1) 1 (fun y => (i.shot t, y)) x :=
    (JetAt.const (Budget.bound_base.mpr (near_bound hn.norm))).prodMk (.id hx)
  have cp := AlignAPI.cd_pull hF y
  have cx : ContDiffAt ℝ ∞ (fun z : Shot θ.a × V 3 => z.1.1.X z.2) (F, y) := Slot.cd_X contDiffAt_fst.fst contDiffAt_snd
  have vx := j.comp_left (.of_near (cx.of_le (le_smooth _)) (hn.prodMk hy)) (.const _)
  have vp := j.comp_left (.of_near (cp.of_le (le_smooth _)) (hn.prodMk hy)) (.const _)
  have vl := vx.comp_left (h _ vx.val) (.const _)
  have result := linearCost (l := fun J (u : Lead) => u.push J)
    (fun _ => ⟨fun _ _ => LC.add_push .., fun _ _ => LC.smul_push ..⟩)
    (by unfold Function.uncurry; exact (LC.push_cd.comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt)
    (f := fun y => (i.shot t).pull y) (x := x) ((hn.prodMk hy).map_nhds cp.continuousAt) vp vl
  refine result.congr ?_
  filter_upwards [m.m] with _ m
  rw [Moment.ribbon m]
  exact .of_forall fun _ => rfl

lemma Instant.veto (m : Instant i t) {e : Hy Book}
    (he : Thin θ base e A) :
    RibbonBound i t (veto (study i t) e) A := by
  have := enough hθ
  refine m.align hθ (fun x hx => ?_)
  simp only [slice_veto]
  obtain ⟨_, _, hn⟩ := m.ey
  have j : JetAt base (N θ + 1) 1 (fun y => (y, study i t)) x :=
   (JetAt.id hx).prodMk (.const (Budget.bound_base.mpr (near_bound hn.norm)))
  have p := j.comp_left (jet_vet (m.scan hx) he (by omega)) (.const _)
  exact p

end

def slate (i : Input θ) (t : ℝ) (l : Letter) : Triple := i.script (N θ) (fun _ => 1) l t

lemma RibbonBound.slate {l : Hy Letter} (h : RibbonBound i t l A)
    (nr : ∃ r, Near (𝓝 r) i.r) :
    ‖slate i t l‖ ≲[base] A := by
  obtain ⟨r, n⟩ := nr
  have j : JetAt base (N θ) A (ribbon i t l) 0 :=
   (h 0 (.const _)).of_le (.of_forall (by omega))
  have q := (ns_jar (n := N θ) (k := 0) (j.of_le (.of_forall (by omega)))).val
  have e := linearCost (l := fun r => code (n := N θ) r 1⁻¹) (fun _ => lin_code ..)
    (by unfold Function.uncurry; exact (cd_code.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).contDiffAt)
    (k := 0) (f := fun _ : ℝ => i.r) (x := 0) n
    (JetAt.const (Budget.bound_base.mpr (near_bound n.norm))) (JetAt.const q)
  exact Budget.Bound.trans (.norm_ev_eq (j.cd.mono (fun hc => write_eq_code _ _ hc))) e.val

/-! ## Word estimates -/

variable {d n : ℕ}

section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

structure Ticket (d : ℕ) (A : Hy ℝ) (w : Hy (WOp I J)) : Prop where
  dep : Ev (w.depth ≤ d)
  bound : ‖w‖ ≲[base] A

variable {w v : Hy (WOp I J)}

lemma Ticket.const (w : WOp I J) : Ticket w.depth 1 w := ⟨.of_forall le_rfl, .const _⟩

lemma Ticket.mono (h : Ticket d A w) (h1 : d ≤ n) (h2 : A ≲[base] B) : Ticket n B w :=
  ⟨h.dep.mono (fun hd => hd.trans h1), h.bound.trans h2⟩

lemma Ticket.mul (h : Ticket d A w) {v : Hy (WOp J K)} (g : Ticket n B v) : Ticket (d + n) (A * B) (w * v) := by
  have p := h.dep.and g.dep
  refine ⟨p.mono (fun hh => ?_), .trans (.norm_ev_eq (p.mono (fun hh => (WOp.boxMul_eq hh.1 hh.2).symm))) ?_⟩
  · exact (WOp.depth_mul_le ..).trans (Nat.add_le_add hh.1 hh.2)
  exact nsClm (nsMap _ h.bound) g.bound

lemma Ticket.add (h : Ticket d A w) (g : Ticket d A v) : Ticket d A (w + v) :=
  ⟨(h.dep.and g.dep).mono (fun hh => WOp.depth_add_le hh.1 hh.2), h.bound.norm_add g.bound⟩

end

lemma move_factor {a : ℕ} {r : Rates} (h : r.Valid a) (o t m) :
    r.moveFactor (o - t) m = r.d o t ^ m.gain r.weight := by
  rw [h.moveFactor_eq, Rates.d_eq, ← Real.exp_mul, ← neg_sub, neg_mul (t - o), neg_neg]

lemma Ticket.scale {w : Hy Word} {g : ℝ} {a : ℕ} {r : Hy Rates} (h : Ticket d A w) (z : Zoom a r o t)
    (he : Ev (w.On (Height r g))) :
    Ticket d (A * r.d o t ^ g) (w.scale ((o - t) • r.speed)) := by
  let W : Hy Word := w.scale ((o - t) • r.speed)
  have dep : Ev (W.depth ≤ d) := h.dep.mono (fun hd => (WOp.depth_scale ..).trans_le hd)
  have one (m : Mono) : ‖W.coeff m‖ ≲[base] A * r.d o t ^ g := by
   simp only [W, WOp.coeff_scale]
   by_cases p : Ev (g ≤ m.gain r.weight)
   · have cm := nsMap m.gainL (nsPi (fun i => (Zoom.weight z.valid i).abs))
     have s := z.toDim.mono (x := m.gain r.weight) (.trans (.of_abs_le (.of_forall (abs_abs _).ge)) cm) (.const _) p
     have a := nsSMul (.trans (.of_ev_eq (z.valid.mono (fun hr => move_factor hr _ _ m))) s)
       (nsMap (WOp.coeffL m) h.bound)
     exact a.trans (.of_ev_eq (.of_forall (mul_comm ..)))
   · refine .trans (.norm_ev_eq ?_) .norm_zero_bound
     filter_upwards [ev_not.mpr p, he] with _ p he
     rw [he.eq_zero p, smul_zero]
  exact ⟨dep, .trans (.norm_ev_eq (dep.mono (fun hd => (WOp.sum_box hd).symm)))
    (nsSumNorm (fun m _ => nsMap (WOp.singleL m) (one m)))⟩

lemma ticket_rot (r : Hy Rates) (u : Hy ℝ) : Ticket 0 1 (WOp.C (r.rot u)) := by
  refine ⟨.of_forall (WOp.depth_C _).le, ?_⟩
  unfold Frame.Rates.rot WOp.C
  have c := nsMap (WOp.singleL 0) (all_R (b := base) (2 * r.ω * u) 0).val
  exact c

lemma Ticket.move {w : Hy Word} {g : ℝ} {a : ℕ} {r : Hy Rates} (h : Ticket d A w) (z : Zoom a r o t)
    (he : Ev (w.On (Height r g))) :
    Ticket d (A * r.d o t ^ g) (r.moveIn (o - t) w) :=
  ((h.scale z he).mul (ticket_rot r (-(o - t)))).mono le_rfl (.mul_right .rfl .rfl)

structure Shelf (d : ℕ) (g : ℝ) (i : Hy (Input θ)) (t : Hy ℝ) (W : Hy (ℝ → Word)) : Prop where
  dep : Ev (∀ s, (W s).depth ≤ d)
  clean : Ev (Clean W t)
  height : Ev (∀ s, (W s).On (Height i.r g))
  out : JetAt base 2 1 (i.cam t W) t

variable {g : ℝ} {W : Hy (ℝ → Word)}

lemma Shelf.dep_cam (h : Shelf d g i t W) (o : Hy ℝ) :
    Ev (∀ s, (i.cam o W s).depth ≤ d) :=
  h.dep.mono (fun e s => (Rates.depth_moveIn ..).trans_le (e s))

lemma Shelf.ready (h : Shelf d g i t W) {j : Hy ℕ} (hj : Ev (j ≤ 2)) :
    Ticket d 1 (iteratedDeriv j (i.cam t W) t) := by
  refine ⟨(h.dep_cam t).mono (fun e => depth_iter (.of_forall e) _), ?_⟩
  simp only [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact h.out.iter hj

lemma iter_on {P} {W : ℝ → Word} (h : ∀ s, (W s).On P) (j s) : (iteratedDeriv j W s).On P := by
  induction j generalizing s with
  | zero => rw [iteratedDeriv_zero]; exact h _
  | succ j ih => rw [iteratedDeriv_succ]; exact WOp.on_deriv (.of_forall ih)

lemma Clean.replay {t : ℝ} {W : ℝ → Word} (h : Clean W t) (i : Input θ) (o) {j : ℕ} (hj : j ≤ 2) :
    iteratedDeriv j (i.cam o W) t = i.r.moveIn (o - t) (iteratedDeriv j (i.cam t W) t) := by
  interval_cases j <;> simp only [iteratedDeriv_zero, iteratedDeriv_one, h.cam₁, h.cam₂] <;>
     simp [Input.cam, Rates.moveIn_zero]

lemma Shelf.jet (h : Shelf d g i t W) (z : Zoom θ.a i.r o t) :
    JetAt base 2 (i.r.d o t ^ g) (i.cam o W) t := by
  refine .of_iter (h.clean.mono (fun c => (c.cam i o).cd)) ?_
  intro j hj
  have p := (h.ready hj).move z (g := g) (h.height.mono (fun e => iter_on (W := i.cam t W) (fun s => (Rates.on_moveIn ..).mpr (e s)) _ _))
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact .trans (.norm_ev_eq ((h.clean.and hj).mono (fun c => c.1.replay i o c.2))) (p.bound.trans (.mul_left .rfl .rfl))

lemma ns_eq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Hy (E → F)} {x : Hy E}
    (h : JetAt base n A f x) (e : Ev (EqJet n f g x)) : JetAt base n A g x :=
  .of_iter (e.mono (fun h => h.right)) (fun _ hj => .trans (.norm_ev_eq ((e.and hj).mono (fun h => h.1.symm.eq _ h.2))) (h.iter hj))

lemma ns_tick : JetAt base n 1 (fun s => s - t) t := by
  simp only [sub_eq_neg_add]
  exact JetAt.comp_add_left (-t) (JetAt.id (.trans (.norm_ev_eq (.of_forall (neg_add_cancel t))) (.const _)))

section
variable [Engine] [LocatorAPI]
include hθ
lemma Instant.view (m : Instant i t) : JetAt base 2 1 i.view t := by
  obtain ⟨a, ha, hn⟩ := m.ey
  have j := flowThrough
    ((JetAt.const (b := base) (Budget.bound_base.mpr (near_bound hn.norm))).prodMk ns_tick)
    (.of_near ((cd_proxy hθ ha).of_le (le_smooth 2)) (hn.prodMk (Near.const 0)))
    (x := t) (.of_forall (by intro; rw [sub_self]))
  simp only [Function.uncurry] at j
  exact ns_eq j (m.m.mono (fun ⟨_, hT, h, e⟩ => proxy_jet hθ hT h e))

lemma Instant.center [TransportAPI] (m : Instant i t) : Shelf (width θ) 0 i t i.center := by
  refine ⟨.of_forall (by intro _ _; exact View.depth_center _),
   m.m.mono (fun ⟨_, _, h, e⟩ => clean_center hθ h e),
   m.m.mono (fun h => height_center h.fine.bright.valid), ?_⟩
  obtain ⟨a, ha, hn⟩ := m.ey
  have c : ContDiffAt ℝ ∞ (fun z : View θ × ℝ => z.1.r.moveIn (-z.2) z.1.center) (a.view, 0) :=
    cd_moveIn contDiffAt_fst.fst contDiffAt_snd.neg
     ((View.cd_center (TransportAPI.smooth hθ (w := a.view) ha).cd_J).comp (f := Prod.fst) (a.view, (0 : ℝ)) contDiffAt_fst)
     (.of_forall fun _ => View.depth_center _)
  have hv : Near (𝓝 a.view) (i.view t) :=
    (hn.map_nhds Lens.viewL.continuous.continuousAt).congr (.of_forall (Input.view_lens ..))
  have j := flowThrough ((m.view hθ).prodMk ns_tick)
    (.of_near (c.of_le (le_smooth 2)) (hv.prodMk (Near.const 0))) (.of_forall (by intro; rw [sub_self]))
  simp only [neg_sub] at j
  exact j

end

def charge (i : Input θ) (t) (l) (W) := Indicial.apply i.r (slate i t l) W t

lemma Clean.charge {t : ℝ} {W : ℝ → Word} (h : Clean W t) (i : Input θ) (l) :
    Build.charge i t l W = ∑j : Fin 3, slate i t l j * iteratedDeriv j.val (i.cam t W) t := by
  have e := h.playthrough i (N θ) t (fun _ => 1) l
  simp only [Input.playthrough, induce, sub_self, zero_smul, WOp.zero_scale, Rates.moveIn_zero] at e
  exact e.symm

lemma Ticket.congr {w v : Hy Word} (h : Ticket d A w) (e : Ev (v = w)) : Ticket d A v := by
  refine ⟨?_, .trans (.norm_ev_eq e) h.bound⟩
  filter_upwards [e, h.dep] with _ e h; rw [e]; exact h

lemma Shelf.charge (h : Shelf d g i t W) {l : Hy Letter}
    (k : ‖slate i t l‖ ≲[base] A) :
    Ticket (N θ + 3 + d) A (Build.charge i t l W) := by
  have m (j : Fin 3) : Ticket (N θ + 3) A (slate i t l j) :=
    ⟨.of_forall (depth_write ..), nsApply k j⟩
  have p (j : Fin 3) := (m j).mul (h.ready (.of_forall (show j.val ≤ 2 from Nat.le_of_lt_succ j.isLt)))
  refine (((p 0).add (p 1) |>.add (p 2)).mono le_rfl (.mul_right .rfl .rfl)).congr ?_
  filter_upwards [h.clean] with _ c
  rw [c.charge, Fin.sum_univ_three]

/-! ## Weight of a screen test and accuracy of the screen reading -/

def screen (θ : Turf) (cut : ℝ) (r : Rates) (T : ℝ) (p : Page) (y : V 3) (w : Word) :=
  ((mask cut y * r.vol T) * Real.exp (T * r.κ)) •
  ((lon * r.moveIn T w).act (Dv θ.L p) (r.dil T * y))

lemma screen_add (θ : Turf) (cut r T p y w v) :
    screen θ cut r T p y (w + v) = screen θ cut r T p y w + screen θ cut r T p y v := by
  unfold screen; rw [map_add, WOp.mul_add, WOp.act_add, ← smul_add]; rfl

def read (i : Input θ) (t cut o p x l W) :=
  screen θ cut i.r (o - t) p (loc i (tx t x)) (charge i t l W)

lemma Clean.read {W : ℝ → Word} {t} (h : Clean W t) (i : Input θ) (cut o p x l) :
    Build.read i t cut o p x l W =
    i.signal cut o (fun _ => 1) (i.playthrough (N θ) o (fun _ => 1) l (i.cam o W)) (Dv θ.L p) (tx t x) := by
  unfold Build.read screen Input.signal Input.packet hit
  simp only [tx_zero]
  rw [one_mul, h.playthrough, WOp.act_smul, mul_smul]
  rfl

def actual (i : Input θ) (t cut o p x) (l : Letter) (W) :=
  (l (tx t x)).resid (j2 (i.packet cut o (i.cam o W) (Dv θ.L p)) (tx t x))

def font (θ : Turf) (p : Page) := size (θ.S ^ 4) p

lemma font_cost {k} (hk : k + θ.L ≤ θ.S ^ 4) (p : Hy Page) :
    size k (Dv θ.L p) ≲[base] font θ p :=
   .of_le (.of_forall (size_nonneg ..)) (.of_forall ((size_Dv ..).trans (size_mono hk p)))

lemma Ticket.act {w : Hy Word} (h : Ticket d A w) (p : Hy Page) (x : Hy (V 3))
    (hd : d ≤ θ.L) (hk : 2 * d + θ.L ≤ θ.S ^ 4) :
    ‖w.act (Dv θ.L p) x‖ ≲[base] A * font θ p := by
  obtain ⟨C, -, g⟩ := WOp.size_act SymIx (Fin 2) 0 d
  refine .norm_of_le (h.dep.mono (fun e => (norm_le_size 0 _ _).trans
      (g _ _ e ((mom_Dv ..).mono (e.trans hd))))) ?_
  rw [zero_add]
  exact .mul (.mul_left (.const C) h.bound) (font_cost hk p)

def broad (θ : Turf) := width θ + θ.a + 2

include hθ in
lemma palette {d} (hd : d ≤ broad θ) :
    N θ + d + 10 ≤ θ.L ∧ cost (N θ) d + θ.L ≤ θ.S ^ 4 ∧
    2 * (1 + (N θ + 3 + d)) + θ.L ≤ θ.S ^ 4 := by
  unfold broad width N at hd; unfold cost N
  constructor
  · upar at hθ.tower [hd]
  constructor <;>upar at hθ.tower [hd]

lemma dep_lon : lon.depth ≤ 1 :=
  WOp.depth_le.mpr (WOp.on_letter (by simp))

variable {cut : ℝ}

lemma cheapMask (hc : 0 < cut) (y : Hy (V 3)) : mask cut y ≲[base] 1 := by
  by_cases p : Ev (‖y‖ ≤ cut)
  · obtain ⟨_, h⟩ := exists_near_of_norm_le p
    exact Budget.bound_base.mpr (near_bound (h.map_nhds (mask_cd cut).continuous.continuousAt))
  exact .trans (.of_ev_eq ((ev_not.mpr p).mono (fun h => mask_zero hc (le_of_not_ge h)))) (.const _)

def tint (θ : Turf) (r : Rates) (o t : ℝ) := r.vol (o - t) * r.d o t ^ (burst θ - 1)

lemma amplify (r : Rates) (o t) : Real.exp ((o - t) * r.κ) = r.d o t ^ (-1 : ℝ) := by
  rw [Rates.d_eq, ← Real.exp_mul, mul_neg_one, ← neg_mul, neg_sub]

include hθ in
lemma screen_cost {r : Hy Rates} (z : Zoom θ.a r o t) (hc : 0 < cut) {w : Hy Word} (hd : d ≤ broad θ)
    (h : Ticket (N θ + 3 + d) A w) (he : Ev (w.On (Height r (burst θ)))) (p : Hy Page) (y : Hy (V 3)) :
    ‖screen θ cut r (o - t) p y w‖ ≲[base] A * (tint θ r o t * font θ p) := by
  have c := (Ticket.const lon).mono dep_lon .rfl
  have hg := palette hθ hd
  have u := c.mul (h.move z he)
  unfold screen; simp only [amplify]
  refine (nsSMul (.mul (.mul_left (cheapMask hc y) .rfl) .rfl) (u.act p _ (by omega) hg.2.2)).trans (.of_ev_eq (.of_forall ?_))
  intro; rw [tint, sub_eq_add_neg (burst θ), Real.rpow_add (r.d_pos ..), one_mul]; ac_rfl

variable [Engine]
include hθ

lemma read_price (m : Instant i t) (z : Zoom θ.a i.r o t) (hc : 0 < cut) (hd : d ≤ broad θ)
    (h : Shelf d g i t W) (hg : -1 ≤ g) {l : Hy Letter} (hl : RibbonBound i t l A) (p : Hy Page) (x : Hy (V 3)) :
    ‖actual i t cut o p x l W - read i t cut o p x l W‖ ≲[base] A * (tint θ i.r o t * font θ p) := by
  have cost := palette hθ hd
  let y : Hy (V 3) := loc i (tx t x)
  let E : Hy (Ten ℝ) := splitErr cut (N θ) i.r y (ribbon i t l) (bare i.r o t (i.cam o W) (Dv θ.L p))
  have mom : Ev (Mom (N θ + d + 10) (Dv θ.L p)) := .of_forall ((mom_Dv ..).mono cost.1)
  have dep := (h.dep_cam o).mono (fun e => Filter.Eventually.of_forall (f := 𝓝 t) e)
  refine .trans (.norm_ev_eq (g := i.r.vol (o - t) • E) ?_) ?_
  · filter_upwards [m.m, h.clean, mom, dep] with _ m c mom dep
    rw [c.read]
    have tm : (tx t x) 0 = t := tx_zero ..
    have eq := identity (i := i) (z := tx t x) m.fine.bright.valid
     (by rw [tm]; exact m.fine.ok) (by rw [tm]; exact m.frame) cut o (d0 := fun _ => 1) one_ne_zero l
     (W := i.cam o W) (by rw [tm]; exact (c.cam i o).cd) (by rw [tm]; exact dep) mom
    rw [tm] at eq
    exact eq
  have gap : burst θ - 1 ≤ g + (common θ.a * N θ / 2 - 4) := by
    change _ ≤ g + (θ.α * N θ / 2 - 4)
    unfold burst N; upar at hθ.tower [hg]
  refine (nsSMul .rfl (bare_est hc z (h.jet z) dep (mom.mono (fun e => e.mono (by omega)))
    (fun hy _ hu => hl _ (nsSegment hu (.norm_of_le hy (.const _)))))).trans ?_
  let D : Hy ℝ := i.r.d o t ^ g * i.r.d o t ^ (common θ.a * N θ / 2 - 4)
  have b : D ≲[base] i.r.d o t ^ (burst θ - 1) :=
   z.toDim.combine (.const _) (.const _) (.const _) (.of_forall gap)
  refine .trans (.of_ev_eq (.of_forall ?_)) (.mul .rfl (.mul (.mul .rfl b) (font_cost cost.2.1 p)))
  intro; unfold D; ac_rfl

omit hθ

lemma Instant.zoom (m : Instant i t) (h : Late (o - t)) : Zoom θ.a i.r o t := by
  obtain ⟨_, hr, hn⟩ := m.r
  refine { pos := .of_forall (Rates.d_pos ..)
           valid := m.m.mono (fun h => h.fine.bright.valid)
           upper := Budget.bound_base.mpr (near_bound hn.fst)
           bound := ?_ }
  have q := (h.mul hn.fst hr.valid.κ_pos).compare (.const (-1)) (.const 0) (.of_forall (by norm_num))
  simp only [neg_one_mul, ← neg_mul, neg_sub, zero_mul, Real.exp_zero] at q
  simp only [Rates.d_eq]
  exact Budget.bound_base.mpr q

omit [Engine] in
lemma tint_d (r : Rates) (o t) : tint θ r o t = r.d o t ^ (r.m + (burst θ - 1)) := by
  rw [tint, Real.rpow_add (r.d_pos ..), vol_eq, Rates.d_eq, ← Real.exp_mul, mul_neg, ← neg_mul, ← neg_mul, neg_sub, ← Real.exp_mul]

include hθ
lemma Instant.fee (m : Instant i t) (h : Late (o - t)) :
    tint θ i.r o t ≲[base] fee θ (o - t) (θ.S + 0.8 * burst θ) := by
  have hr : Ev (Bright θ i.r) := m.m.mono (fun m => m.fine.bright)
  simp only [tint_d]
  refine (h.access hθ hr ?_).1 ?_
  all_goals
    filter_upwards [hr] with _ hr
    obtain ⟨l, u⟩ := hr.m_bounds
    unfold burst N
  · rw [abs_le]
    constructor <;>upar at hθ.tower [l, u]
  · upar at hθ.tower [l]

variable [LocatorAPI] [AlignAPI] [SupportAPI] [TransportAPI] [LiftAPI] [RowAPI]

lemma vetted_gain {i : Input θ} {t} (m : Moment i t) (e : Book) :
    (charge i t (veto (study i t) e) i.center).On (Height i.r (burst θ)) := by
  rw [charge, slate, vetted hθ m, smul_apply]
  obtain ⟨_, hT, hi, ht⟩ := m
  exact (full_gain hθ hT hi ht _).smul _

variable [FlashAPI]
lemma Instant.audit (m : Instant i t) (hc : 0 < cut) (ht : Late (o - t)) {e : Hy Book} (he : Thin θ base e A)
    (p : Hy Page) (x : Hy (V 3)) :
    ‖fault hθ t cut o p e (x, study i t)‖ ≲[base] A * (Build.fee θ (o - t) (θ.S + 0.8 * burst θ) * font θ p) := by
  let l : Hy Letter := Build.veto (study i t) e
  have eq : Ev (fault hθ t cut o p e (x, study i t) = actual i t cut o p x l i.center) := by
   filter_upwards [m.m] with _ m
   obtain ⟨_, hT, hi, ht⟩ := m
   unfold fault actual l Build.veto
   rw [load_packet hθ hT hi ht, sp_tx]
   rfl
  have d : width θ ≤ broad θ := by unfold broad; omega
  have s := m.center hθ
  have r : RibbonBound i t l A := m.veto hθ he
  have z := m.zoom ht
  have a := read_price hθ m z hc d s (by norm_num) r p x
  have k := r.slate (let ⟨_, _, hn⟩ := m.r; ⟨_, hn⟩)
  have b : ‖read i t cut o p x l i.center‖ ≲[base] A * (tint θ i.r o t * font θ p) :=
   screen_cost hθ z hc d (s.charge k) (m.m.mono (fun m => vetted_gain hθ m _)) _ _
  have h := a.norm_add b
  simp only [sub_add_cancel] at h
  exact .trans (.norm_ev_eq eq) (h.trans (.mul .rfl (.mul (m.fee hθ ht) .rfl)))

variable [FlowAPI]

lemma audit {R : ℝ} {p : Hy Page} {e : Hy Book}
    (hc : 0 < cut) (hR : 0 < R) (hp : Ev (Page.In R p)) (ht : Late (o - t)) (he : Thin θ base e A)
    {w : Hy (Scan θ)} (hw : SumView w) :
    JetAt base (seek θ) (A * (fee θ (o - t) (θ.S + extra θ) * font θ p)) (fault hθ t cut o p e) w := by
  refine fault_interp hθ hc hR hp ht he ?_ hw
  intro w hw
  have v := hw.good
  obtain ⟨_, hf, hn⟩ := hw
  obtain ⟨i, hi⟩ := ev_exists.mp (v.mono (fun h => realize hθ h t))
  have m : Instant i t := ⟨hi.left, _, hf, hn.snd.congr (hi.right.mono (fun h => h.symm))⟩
  refine .trans (.norm_ev_eq ?_) (m.audit hθ hc ht he p w.1)
  filter_upwards [hi.right] with _ e
  rw [e]

end

/-!
## Localize and specialize the estimate

'PrismAPI', applied to trajectories later, gives single-page estimates
without any uniformity requirements on trajectories besides compact
containment of a finite-dimensional lens at the time in question.
'cover_price' uniformizes the corrected estimate with external coefficients
clipped outside the region of interest; on exact matches this now provides
the uncorrected estimate and its differentiated version.

For the accompanying cruder high derivative estimates, use directly
the weighted payload bounds without residual gain. Periodicity along
the trajectory lets us work over the central cube.
-/
section
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ SmoothBranching.Ultra
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

open scoped SmoothBranching.Weyl.Fast Quick
open Indicial hiding base
open SmoothBranching.Ultra.Budget (base)

variable {θ : Turf} (hθ : θ.Valid)

def cloth (δ : ℝ) (y : V 3) (l : Slice) : Slice := fun x => mask δ (x - y) • l x

variable {δ : ℝ}
lemma cloth_exact (hδ : 0 < δ) {x y : V 3} (hx : dist x y ≤ δ / 4) (l) :
    cloth δ y l x = l x := by
  rw [cloth, mask_one hδ ((dist_eq_norm ..).symm.trans_le (hx.trans (by linarith))), one_smul]

lemma cloth_here (hδ : 0 < δ) (y : V 3) (l) : cloth δ y l =ᶠ[𝓝 y] l := by
  filter_upwards [Metric.closedBall_mem_nhds y (show 0 < δ / 4 by positivity)] with _ h
  exact cloth_exact hδ h l

lemma cloth_out (hδ : 0 < δ) {x y : V 3} (hx : x ∉ Metric.closedBall y δ) (l) :
    cloth δ y l =ᶠ[𝓝 x] 0 := by
  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
  have m : δ ≤ ‖z - y‖ := by rw [← dist_eq_norm]; exact le_of_not_ge hz
  rw [cloth, mask_zero hδ m, zero_smul]; rfl

def Cheap (θ : Turf) (δ : ℝ) (y : V 3) (l : Slice) (M : ℝ) := SliceBound (depth θ) l (Metric.closedBall y δ) M

lemma Cheap.nn (hδ : 0 < δ) {y l M} (h : Cheap θ δ y l M) : 0 ≤ M :=
  (norm_nonneg _).trans ((h y (Metric.mem_closedBall_self hδ.le)).2 _ le_rfl)

lemma Cheap.cd (hδ : 0 < δ) {y l M} (h : Cheap θ δ y l M) : ContDiff ℝ (depth θ) (cloth δ y l) := by
  apply contDiff_iff_contDiffAt.mpr; intro x
  by_cases hx : x ∈ Metric.closedBall y δ
  · exact (((mask_cd δ).of_le (le_smooth _)).comp_contDiffAt x (contDiffAt_id.sub contDiffAt_const)).smul (h x hx).1
  · exact contDiffAt_const.congr_of_eventuallyEq (cloth_out hδ hx l)

lemma thin_cloth (hδ : 0 < δ) {y : Hy (V 3)} {l : Hy Slice} {M c : Hy ℝ}
    (h : Ev (Cheap θ δ y l M)) :
    Thin θ base (c, cloth δ y l) (M + |c|) := by
  have nn := h.mono (fun g => g.nn hδ)
  refine ⟨.of_abs_le ?_, ?_⟩
  · exact nn.mono (fun h => (le_add_of_nonneg_left h).trans (le_abs_self _))
  intro x
  refine JetAt.congr (f := cloth δ y l) ?_ (h.mono (fun h => .of_forall (fun _ => congrFun (paper_id (h.cd hδ)) _)))
  by_cases hx : Ev (x ∈ Metric.closedBall y δ)
  · have j := jetStd (b := base) ((h.and hx).mono (fun e => e.1 x e.2))
    have hv : Ev (‖x + -y‖ ≤ δ) := hx.mono (fun h => (dist_eq_norm ..).symm.trans_le h)
    have hv : Ev (‖ - y + x‖ ≤ δ) := hv.mono (fun h => by rw [add_comm]; exact h)
    have k := JetAt.comp_add_left (-y) (jet_cont ((mask_cd δ).of_le (le_smooth (depth θ))) (.norm_of_le hv (.const _)))
    unfold cloth; simp only [sub_eq_neg_add]
    exact (k.smul j (.const _)).mono (.mul_left .rfl (.of_le nn (.of_forall (le_add_of_nonneg_right (abs_nonneg _)))))
  · exact JetAt.zero.congr ((ev_not.mpr hx).mono (fun hn => cloth_out hδ hn l))

section
open SmoothBranching.Ultra.Extensions
variable {cut R : ℝ} {H : Set (Eye θ)}

set_option genInjectivity false in
structure Rack (θ : Turf) where
  a : Eye θ
  x : V 3
  t : ℝ
  o : ℝ
  p : Page

def Rack.d (v : Rack θ) : ℝ := v.a.r.d v.o v.t

structure Seats (H : Set (Eye θ)) (R : ℝ) (v : Rack θ) : Prop where
  eye : v.a ∈ H
  pos : ‖v.x‖ ≤ 0.6
  page : Page.In R v.p

lemma Seats.eye_good (hK : IsCompact H) (hf : ∀ a ∈ H, a.Fine) {v : Hy (Rack θ)}
    (h : Ev (Seats H R v)) : SumView (v.x, v.a) := by
  obtain ⟨a, ha, hn⟩ := hK.exists_near (h.mono (fun s => s.eye))
  obtain ⟨x, hx⟩ := exists_near_of_norm_le (h.mono (fun s => s.pos))
  exact ⟨(x, a), hf _ ha, hx.prodMk hn⟩

lemma rack_dim {A : ℝ} {v : Hy (Rack θ)} (hd : Ev (v.d ≤ A)) : Dim (v.d) where
  pos := .of_forall (Rates.d_pos ..)
  bound := .trans (.of_le (.of_forall (Rates.d_pos ..).le) hd) (.const _)

lemma size_pos (n : ℕ) (v : Rack θ) (q : ℝ) : 0 ≤ size n v.p * v.d ^ q :=
  mul_nonneg (size_nonneg ..) (Real.rpow_nonneg (Rates.d_pos ..).le _)

include hθ
variable (hc : 0 < cut) (hR : 0 < R) (hK : IsCompact H) (hf : ∀ a ∈ H, a.Fine)
include hc hR hK hf

set_option genInjectivity false in
structure Manifest (θ : Turf) where
  v : Rack θ
  l : Slice
  M : ℝ
  c : ℝ

lemma display [Engine] [LocatorAPI] [TransportAPI] (A : ℝ) (k : ℕ) :
    ∃ C, ∀ v : Rack θ, Seats H R v → v.d ≤ A →
      jnorm (k + 1) (loadJet hθ v.t cut v.o v.p) (v.x, v.a)
       ≤ C * (size (k + θ.S ^ 4) v.p * v.d ^ (v.a.r.m - k - 5)) := by
  simp only [← and_imp]
  suffices ∃ C > 0, ∀ v : Rack θ, Seats H R v ∧ v.d ≤ A →
    jnorm (k + 1) (loadJet hθ v.t cut v.o v.p) (v.x, v.a) ≤ C * (size (k + θ.S ^ 4) v.p * v.d ^ (v.a.r.m - k - 5)) from
    let ⟨_, _, e⟩ := this; ⟨_, e⟩
  refine uniformly (fun v _ => size_pos ..) ?_
  intro v hv
  have hw := Seats.eye_good hK hf hv.left
  have j := jet_load (t := v.t) (o := v.o) (k := k + 1) (n := k + θ.S ^ 4)
    hθ hw hc hR (hv.left.mono (fun h => h.page)) (by unfold width N; upar at hθ.tower)
  have a : v.d ^ (1.99 : ℝ) ≲[base] 1 := by
    simpa only [Real.rpow_zero] using (rack_dim hv.right).mono (.const 1.99) (.const 0) (.of_forall (by norm_num))
  refine j.bound.trans (.trans (.of_ev_eq (.of_forall ?_)) (.mul_left a .rfl))
  intro
  rw [mul_comm (size (k + θ.S ^ 4) v.p), ← mul_assoc (v.d ^ (1.99 : ℝ)), ← Real.rpow_add (show 0 < v.d from Rates.d_pos ..), Rack.d, Rates.d_eq, ← Real.exp_mul]
  push_cast; ring_nf

variable [Engine] [LocatorAPI] [AlignAPI] [SupportAPI] [TransportAPI] [LiftAPI] [RowAPI] [FlashAPI] [FlowAPI]

lemma cover_price (hδ : 0 < δ) :
    ∃ C > 0, ∀ m : Manifest θ,
    (Seats H R m.v ∧ m.v.d ≤ 1 ∧ Cheap θ δ (site m.v.a) m.l m.M) →
    jnorm (seek θ)
      (fault hθ m.v.t cut m.v.o m.v.p (m.c, cloth δ (site m.v.a) m.l))
      (m.v.x, m.v.a) ≤ C * ((m.M + |m.c|) * (font θ m.v.p * m.v.d ^ boost θ)) := by
  refine uniformly (fun _ h => mul_nonneg (add_nonneg (h.2.2.nn hδ) (abs_nonneg _)) (size_pos ..)) ?_
  intro m h
  have hw := Seats.eye_good hK hf h.left
  have hr : Ev (Bright θ m.v.a.r) := hw.good.mono (fun h => h.bright)
  have ht : Late (m.v.o - m.v.t) := by
    refine late (a := 0) ?_
    filter_upwards [hr, h.right.left] with _ hr h
    rw [Rack.d, Rates.d_eq, Real.exp_le_one_iff] at h
    exact sub_nonneg.mpr (sub_nonpos.mp ((mul_le_mul_iff_of_pos_right hr.valid.κ_pos).mp (by rw [zero_mul]; exact h)))
  have j := audit hθ hc hR (h.left.mono (fun s => s.page)) ht (thin_cloth (c := m.c) hδ h.right.right) hw
  have b : fee θ (m.v.o - m.v.t) (θ.S + extra θ) ≲[base] m.v.d ^ boost θ :=
    (ht.access hθ hr (.of_forall (by intro; unfold boost; rw [abs_le]; constructor <;>upar at hθ.tower))).2
     (.of_forall (by intro; unfold boost extra burst N; upar at hθ.tower))
  exact j.bound.trans (.mul .rfl (.trans (.mul b .rfl) (.of_ev_eq (.of_forall (mul_comm ..)))))

omit hc hR hK hf

end

section
open SmoothBranching.Micro
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}

def scanJet (t : ℝ) (u : Ground E) (x : V 3) := j2 u.uncurry (tx t x)

lemma scanPer {u : Ground E} {S} (hS : S ∈ 𝓝 t) (hu : u.Per S) : TPer (scanJet t u) := by
  intro x k
  have eq : tx t (x + grid k) = tx 0 (grid k) + tx t x := by rw [← tx_add, zero_add, add_comm x]
  rw [scanJet, eq, ← j2_shift_arg]
  have ht : Tendsto (fun z : V 4 => z 0) (𝓝 (tx t x)) (𝓝 t) := by simpa using (continuous_apply (0 : Fin 4)).tendsto (tx t x)
  apply j2_congr
  filter_upwards [show ∀ᶠz in 𝓝 (tx t x), z 0 ∈ S from ht hS] with z hz
  rw [Ground.uncurry_apply, sp_add, sp_tx, Pi.add_apply, tx_zero, zero_add, add_comm (grid k)]
  exact hu _ hz _ k

lemma by_center {f : V 3 → E} (hp : TPer f) {k : ℕ} {C : ℝ}
    (h : ∀ x, ‖x‖ < 0.6 → ContDiffAt ℝ ∞ f x ∧ jnorm k f x ≤ C) :
    ContDiff ℝ ∞ f ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  rw [contDiff_iff_contDiffAt, ← forall_and]
  intro x
  obtain ⟨n, e⟩ := PDE.exists_reduce x
  have ep : (fun y => f (y + PDE.latt n)) = f := funext (fun y => hp y n)
  obtain ⟨c, j⟩ := h (x + PDE.latt n) (by rw [← e]; exact (PDE.norm_reduce_le x).trans_lt (by norm_num))
  rw [← ep, iteratedFDeriv_comp_add_right]
  exact ⟨c.comp x (contDiffAt_id.add contDiffAt_const), (jnorm_le_iff.mp j k le_rfl)⟩

include hθ
variable [Engine] [EmitAPI] {T : Set ℝ} {i : Input θ}
lemma periodically (hi : i.Motion T) (ht : t ∈ T) {cut P} (hP : 0 < P) (hw : (i.view t).Well cut)
    (v p dp) :
    TPer (scanJet t (i.play cut P p)) ∧ TPer (scanJet t (i.dplay v cut P p dp)) := by
  let S : Set ℝ := {s| (i.view s).Well cut}
  have hS : S ∈ 𝓝 t := (view_valid hθ hi ht).continuousAt.eventually hw.eventually
  have e : i.Well cut S := by
    change i.Well cut {s | (i.view s).Well cut}
    refine ⟨⟨hw.bright, ?_, ?_⟩, hw.pos, ?_⟩
    all_goals intro s h; change (i.view s).Well cut at h
    · exact h.ok
    · exact h.good
    · exact h.small
  obtain ⟨h, g⟩ := EmitAPI.foot hθ hP e v p dp
  exact ⟨scanPer hS h.per, scanPer hS g.per⟩
end

section
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] {a : X} {k : ℕ} {C : ℝ}
 {g : V 3 → E} (hp : Micro.TPer g) {f : V 3 × X → E}
include hp
lemma centralSlice
    (h : ∀ x : V 3, ‖x‖ < 0.6 → ContDiffAt ℝ ∞ f (x, a) ∧ jnorm k f (x, a) ≤ C)
    (eq : ∀ x, ‖x‖ < 0.6 → g x = f (x, a)) :
    ContDiff ℝ ∞ g ∧ ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ C := by
  apply by_center hp
  intro x hx
  obtain ⟨c, j⟩ := h x hx
  have e : g =ᶠ[𝓝 x] (fun y => f (y, a)) := (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono eq
  refine ⟨(c.comp x (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq e, ?_⟩
  rw [jnorm_congr e]
  exact (jnorm_partial_left (c.of_le (le_smooth _))).trans j
end

theorem make_prism [Engine] [LocatorAPI] [AlignAPI] [SupportAPI] [TransportAPI] [LiftAPI] [RowAPI] [FlashAPI] [FlowAPI] [EmitAPI] : PrismAPI where
  spatial := by
    intro θ hθ cut P R hc hP hR H hK hf A k
    obtain ⟨C, h⟩ := display hθ hc hR hK hf A k
    refine ⟨C, ?_⟩
    intro T hT t ht i hi hw ha j d hd p hp c tape F
    let a := study i t
    have good : a.Fine := hf _ ha
    let f := loadJet hθ t cut (j * P) p
    have J (x : V 3) (hx : ‖x‖ < 0.6) : ContDiffAt ℝ ∞ f (x, a) ∧ jnorm (k + 1) f (x, a) ≤ c :=
      ⟨cd_loadJet hθ good _ _ _ _ _, (h ⟨a, x, t, _, p⟩ ⟨ha, hx.le, hp⟩ hd).trans_eq (mul_assoc ..).symm⟩
    have Jets (x : V 3) (hx : ‖x‖ < 0.6) := single_jets hθ hT hi ht hw hP hR hp j hx
    have m : ContDiff ℝ ∞ F ∧ ∀ x, ‖iteratedFDeriv ℝ k F x‖ ≤ c :=
      centralSlice (periodically hθ hi ht hP hw 0 tape 0).1
        (fun x hx => ⟨(J x hx).1, (jnorm_mono (Nat.le_succ k)).trans (J x hx).2⟩)
        (fun x hx => (Jets x hx).1)
    refine ⟨m.1, m.2, ?_⟩
    intro v hv G
    let da := dstudy i v t
    let u : Scan θ := (0, da)
    refine centralSlice (f := fun z => fderiv ℝ f z u) (a := a)
      (periodically hθ hi ht hP hw v tape 0).2 ?_ (fun x hx => (Jets x hx).2 v hv)
    intro x hx
    obtain ⟨cd, b⟩ := J x hx
    have D : ContDiffAt ℝ ∞ (fderiv ℝ f) (x, a) := cd.fderiv_right le_rfl
    refine ⟨D.clm_apply contDiffAt_const, (jnorm_clm_apply_const (D.of_le (le_smooth _)) u).trans ?_⟩
    rw [show ‖u‖ = ‖da‖ by simp [u, Prod.norm_def], mul_comm c]
    exact mul_le_mul_of_nonneg_left (jnorm_fderiv_le.trans b) (norm_nonneg _)
  residual := by
    intro θ hθ cut P R hc hP hR H hK hf δ hδ
    obtain ⟨C, -, h⟩ := cover_price hθ hc hR hK hf hδ
    refine ⟨C, ?_⟩
    intro T hT t ht i hi hw ha j d hd y x hx dx p hp c tape z jet l M el ql
    have ey : y = site (study i t) := sp_tx ..
    let a := study i t
    let w : Scan θ := (x, a)
    let o : ℝ := j * P
    let smooth (l : Letter) := cloth δ y (slice t l)
    let F (r : ℝ) (l : Letter) := fault hθ t cut o p (r, smooth l)
    let rack : Rack θ := ⟨a, x, t, o, p⟩
    have est (r l M) (q : Cheap θ δ y (slice t l) M) : jnorm (seek θ) (F r l) w ≤ (M + |r|) * c := by
      have q' : Cheap θ δ (site a) (slice t l) M := ey ▸ q
      have e : smooth l = cloth δ (site a) (slice t l) := congrArg (fun y => cloth δ y (slice t l)) ey
      unfold F; rw [e]
      refine (h ⟨rack, slice t l, M, r⟩ ⟨⟨ha, hx.le, hp⟩, hd, q'⟩).trans_eq ?_
      exact (mul_left_comm ..).trans (congrArg (_ * ·) (mul_assoc ..).symm)
    change Cheap θ δ y (slice t l) M at ql
    have b := est 1 l M ql
    rw [abs_one] at b
    have cl : ContDiff ℝ (depth θ) (smooth l) := ql.cd hδ
    have ex (l) : smooth l x = l z := cloth_exact hδ dx _
    have exl : smooth l =ᶠ[𝓝 (site a)] slice t i.lc := by rw [← ey]; exact (cloth_here hδ _ _).trans el
    obtain ⟨p0, p1⟩ := single_jets hθ hT hi ht hw hP hR hp j hx
    have ep0 : jet = loadJet hθ t cut o p w := p0
    rw [ep0, ← ex l]
    constructor
    · have e := fault_eq hθ hi ht cl exl cut o p x
      exact (congrArg norm e).symm.trans_le ((norm_le_jnorm ..).trans b)
    intro v hv m U em qm
    change Cheap θ δ y (slice t m) U at qm
    have exm : smooth m =ᶠ[𝓝 (site a)] slice t (i.dlc v) := by rw [← ey]; exact (cloth_here hδ _ _).trans em
    have e := dfault_eq hθ hi ht cl exl hv (qm.cd hδ) exm cut o p x
    have u := est 0 m U qm
    rw [abs_zero, add_zero] at u
    have ep1 : j2 (i.dplay v cut P tape 0).uncurry z = fderiv ℝ (loadJet hθ t cut o p) w (0, dstudy i v t) := p1 v hv
    rw [ep1, ← ex m, add_mul, mul_right_comm (M + 1)]
    refine (congrArg norm e).symm.trans_le ((norm_add_le ..).trans (add_le_add ?_ ((norm_le_jnorm ..).trans u)))
    have der := (fderiv_le_jnorm (show 1 ≤ seek θ by unfold seek; omega)).trans b
    refine ((fderiv ℝ (F 1 l) w).le_opNorm _).trans ((mul_le_mul_of_nonneg_right der (norm_nonneg _)).trans_eq ?_)
    simp [Prod.norm_def, dstudy]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.Build.make_prism

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build
