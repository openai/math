module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Archway.ExtensionPort
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBConvert
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# The tangent extension

The linear system on the chamber allows general **nonperiodic**
directions. Here we construct its canonical solution operator
`Extension.tangent`, with response bound; then identify it by
secants (for the periodic extension problem).

* `Port.buoyant`: existence and estimate. We can use the same dressing
  as in nonlinear extension and invert with `Reactor.API.inverts` at
  the dressed field. On the innermost part that field and pad coincide,
  so the needed residual discrepancy (`push`) vanishes there.
* `Diagram`: one system for both secants and tangents. Robust with
  respect to limits with only pointwise convergence of fields (plus
  uniform high bounds); uses the reactor's chord algebra and
  continuity including of scene feedback.
* `Port.diagram_limit`: compactness argument for the tangent and
  secant limit statements. Completeness at arbitrary levels of field
  compactness isn't needed here; we use only one fixed level and test
  convergence in the pointwise topology.

Also registers the provider of `Extension.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

@[expose] public section
noncomputable section
section
namespace Archway
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Set Filter Ground WJ EAlg Gear Ultra Reactor
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastGround

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
local notation "Xi" => Slots ℝ

attribute [local irreducible] Nat.sub

variable {θ : Turf} {P r : ℝ} {γ k : ℕ} {e : Setup} {ξ : Xi} {u : U}

open Micro
open Extension (Input Pair Close ClosePair Response Dir shift tangent)
variable {L : Lock} {b : Pair} {j : ℕ}
local notation "Dg" => Extension.gauge
local notation "s₀" => scene b.toInput

variable {d d' : Dir} {w w' : U}

/-! ## Linearity and uniqueness -/

variable {x : V 3}

theorem dg_valid : (Dg k).Valid := Iso_valid.prod slotsGauge_valid

theorem dg_fst (h : (Dg k).mem d) : (Iso k univ).mem d.1 :=
  h.imp fun _ l => l.1

theorem dg_down (h : (Dg k).mem d) (le : j ≤ k) : (Dg j).mem d :=
  h.imp fun _ l => ⟨Iso_of_le l.1 le,l.2⟩

theorem Layer.smul (h : Layer k w) (a : ℝ) : Layer k (a • w) :=
  ⟨Iso_valid.smul_mem _ h.iso, fun t ht x i =>
    congrArg (a • ·) (h.per t ht x i)⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Extension.Response.layer (h : Response r b d w) : Layer 100 w :=
  ⟨h.iso,h.per⟩

theorem dAcross_add : dAcross u (w+w') = dAcross u w + dAcross u w' :=
  funext fun _ => funext fun _ => map_add _ _ _

theorem dAcross_smul (a : ℝ) : dAcross u (a • w) = a • dAcross u w :=
  funext fun _ => funext fun _ => map_smul _ a (_ : G)

theorem dTrail_add (h : BandCD (dAcross u w)) (g : BandCD (dAcross u w'))
    (t) (hx : x ∈ ke r) :
    dTrail e u (w+w') t x = dTrail e u w t x + dTrail e u w' t x := by
  unfold dTrail
  by_cases l : x ∈ lip
  · rw [dAcross_add, j2_add_at (h _ (by simpa)) (g _ (by simpa)), LC.resid_add, smul_add]
  · rw [taper_out hx l]; simp

theorem dTrail_smul (a : ℝ) (t x) :
    dTrail e u (a • w) t x = a • dTrail e u w t x := by
  rw [dTrail, dAcross_smul, j2_smul_at, LC.resid_smul, smul_comm _ a]
  rfl

theorem response_smul (h : Response r b d w) (a : ℝ) :
    Response r b (a • d) (a • w) := by
  have l := h.layer.smul a
  refine ⟨⟨fun t x hx => ?_,fun t x hx => ?_⟩, canon_iff.mpr ?_, l.per,l.iso⟩
  · rw [Prod.smul_fst, dAcross_smul]
    exact congrArg (a • ·) (h.solves.rim _ _ hx)
  · rw [Prod.smul_fst,Prod.smul_snd,Scene.dFξ,Doctrine.devalξ_smul,dTrail_smul]
    exact congrArg (a • ·) (h.solves.solves _ _ hx)
  · rw [map_smul,canon_iff.mp h.canon]

theorem East.deval_sum [ClipAPI] (h : East γ r P e ξ u k)
    (p : Screen w univ) (q : Screen w' univ) (δ δ') :
    (clip γ).devalξ (e.expand ξ) u (w+w') (δ+δ') =
      (clip γ).devalξ (e.expand ξ) u w δ + (clip γ).devalξ (e.expand ξ) u w' δ' := by
  have l : (clip γ).ListenOK (e.expand ξ) u ((e.expand ξ).region univ) :=
    ⟨Scene.oneNear _ (h.screen.cd.of_le (by decide)),
     fun _ _ => ((ClipAPI.C_cd γ).of_le (by decide)).contDiffAt⟩
  exact funext fun t => (l.feed h.harp.shape.smooth).devalξ_add h.shape .univ
    p.cd q.cd δ δ' (mem_univ t)

namespace Port

variable [ClipAPI] (h : Port γ L θ r P k b)
include h

theorem deq (t) (hx : x ∈ ke r) (δ) :
    (clip γ).devalξ s₀ b.v w δ t x = (s₀).dFξ b.v w δ t x :=
  h.shield.core.matchClip.deval (h.shield.ready _ _ hx)

theorem dsum (p : Layer 100 w) (q : Layer 100 w') (δ δ') (t) (hx : x ∈ ke r) :
    (s₀).dFξ b.v (w+w') (δ+δ') t x =
      (s₀).dFξ b.v w δ t x + (s₀).dFξ b.v w' δ' t x := by
  rw [← h.deq t hx, ← h.deq t hx, ← h.deq t hx]
  exact congrArg (· t x) (h.shield.deval_sum (p.screen (by decide)) (q.screen (by decide)) δ δ')

theorem response_add (p : Response r b d w) (q : Response r b d' w')
    (a : d.1.Class 2 univ) (a' : d'.1.Class 2 univ) :
    Response r b (d+d') (w+w') := by
  have l := p.layer.add q.layer
  refine ⟨⟨fun t x hx => ?_,fun t x hx => ?_⟩,canon_iff.mpr ?_,l.per,l.iso⟩
  · rw [Prod.fst_add,dAcross_add]
    exact congrArg₂ (·+·) (p.solves.rim t _ hx) (q.solves.rim t _ hx)
  · rw [Prod.fst_add,dTrail_add (dAcross_cd h.transfer.tunnel h.cd a)
      (dAcross_cd h.transfer.tunnel h.cd a') t hx,
      ← p.solves.solves _ _ hx, ← q.solves.solves _ _ hx]
    exact h.dsum p.layer q.layer d.2 d'.2 t hx
  · rw [map_add,canon_iff.mp p.canon,canon_iff.mp q.canon]

theorem response_eq [PanelAPI] [RegAPI] [MoserAPI]
    (p : Response r b d w) (q : Response r b d w') : w = w' := by
  apply sub_eq_zero.mp
  have l := p.layer.sub q.layer
  refine h.shield.zero (canon_iff.mpr ?_) l ?_ ?_
  · rw [map_sub, canon_iff.mp p.canon, canon_iff.mp q.canon]
  · intro t x hx
    exact sub_eq_zero.mpr ((p.solves.rim t x hx).trans (q.solves.rim t x hx).symm)
  · intro t x hx
    have e := h.dsum l q.layer 0 d.2 t hx
    rw [sub_add_cancel, zero_add] at e
    have pe : (s₀).dFξ _ _ _ _ _ = _ := p.solves.solves t x hx
    have qe : (s₀).dFξ _ _ _ _ _ = _ := q.solves.solves t x hx
    rw [pe,qe] at e
    exact (add_eq_right.mp e.symm)

end Port

/-! ## Shifts -/

theorem dg_shift (h : (Dg k).mem d) (P e) : (Dg k).mem (shift P e d) :=
  h.imp fun _ l => ⟨advance_iso l.1 _,l.2.1,fun _ => l.2.2 _⟩

theorem across_neg (p : Function.Periodic u P) : Function.Periodic (across u) (-P) := by
  intro t; funext x
  simp only [across,World.switch_tx,uncurry_tx]
  rw [pass_congr (y := tx t x) (by simp), ← sub_sub,sub_neg_eq_add,p]

theorem dAcross_shift (p : Function.Periodic u P) :
    (fun t => dAcross u w (t + -P)) = dAcross u (advance P w) := by
  funext t x
  simp only [dAcross,World.switch_tx,uncurry_tx]
  rw [pass_congr (y := tx t x) (by simp), ← sub_sub,sub_neg_eq_add,p]
  rfl

namespace Port

variable (h : Port γ L θ r P k b)
include h

theorem dTrail_shift (t x) :
    dTrail b.east b.u w (t + -P) x = dTrail b.east b.u (advance P w) t x := by
  have e : Function.Periodic (b.east.expand 0).envBase (-P) :=
    h.shield.periodicScene.envBase.neg
  rw [dTrail,e,j2_shift,j2_shift,dAcross_shift h.periodic,
    funext (across_neg h.periodic)]
  rfl

theorem shift_eq (t) :
    (s₀).dFξ b.v w d.2 (t + -P) =
    (s₀).dFξ b.v (advance (-P) w) (shift P b.east d).2 t := by
  have g := h.shield.periodicScene.devalξ_shift orthodox b.v w d.2 (-1) t
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,h.safe.periodic.neg _,← sub_eq_add_neg (_ : ℤ)] at g
  exact g

theorem response_shift (p : Response r b d w) :
    Response r b (shift P b.east d) (advance (-P) w) := by
  have l := p.layer.advance (-P)
  refine ⟨⟨fun t x hx => ?_,fun t x hx => ?_⟩,fun _ => p.canon _,l.per,l.iso⟩
  · rw [advance,p.solves.rim _ _ hx]
    exact congrFun (congrFun (dAcross_shift h.periodic) t) x
  · change (s₀).dFξ _ _ _ _ _ = _
    rw [← h.shift_eq]
    exact (p.solves.solves _ _ hx).trans (h.dTrail_shift _ _)

end Port

/-! ## Solution -/

variable {B : Hy Box} {base : Hy Setup} {s : HC Scene}

set_option synthInstance.maxSize 512

theorem deval_cargo [Wiring.API] [ClipAPI] [RegAPI] [MoserAPI]
    {y v : HC U} {a : HC Xi}
    (h : Rig B k base s) (γ : ℕ) (p : Cargo B (j+2) y) (l : Cargo B (j+2) v)
    (m : a ≲g[slotsGauge.box B] 1) (le : j+13 ≤ k) (hi : 1 ≤ j) :
    Cargo B j ((clip γ).devalξ s y v a) := by
  have t := p.touch (by omega)
  have d : Cargo B j ((clip γ).denvξ s y v a) :=
    Cargo.of_iso h.dim (h.denvξ (h.ready γ t) t (l.touch (by omega))
      (Wiring.slotsOn_box_of_slots m) (.of_forall .univ))
      (h.shape.mono fun g _ i t _ => ((g i).denvξ (clip γ) _ _ _).per t) le
  exact (((h.state γ p le hi).prod (d.prod (l.j2 hi))).smooth
    ((((ClipAPI.resid_cd γ).fderiv_right (by decide)).comp contDiff_fst).clm_apply contDiff_snd) :)

abbrev dp (L : Lock) (r) (b : Pair) (d : Dir) := L.dp r b.u d.1

local notation "p₀" => pad L r b.toInput
local notation "y₀" => lifted L r b
local notation "dp₀" => dp L r b d

def push (γ : ℕ) (L : Lock) (r : ℝ) (b : Pair) (d : Dir) :=
  dgoal γ (scene b.toInput) (pad L r b.toInput) (dp L r b d) d.2 -
    (clip γ).devalξ (scene b.toInput) (lifted L r b) (dp L r b d) d.2

namespace Port

variable [PanelAPI] [RegAPI] [MoserAPI]

variable (h : Port γ L θ r P k b)
include h

theorem bridge (m : (Dg k).mem d) :
    Layer (k-20) dp₀ ∧ DBridge b.u d.1 dp₀ :=
  have := h.high
  h.opening.dp h.radius h.iso (dg_fst m) (by omega) (by omega)

variable [ClipAPI]

theorem push_vacant (d) : vacant (push γ L r b d) := by
  have := h.high
  have a := h.harp.toArena
  obtain ⟨l,g,_⟩ := h.rise
  intro t _ x hx
  have w : wick x = 1 := by rw [wick,Function.comp_apply,roll_eq (by rail [hx]),taper_one hx]
  rw [push, Pi.sub_apply,Pi.sub_apply,dgoal,tint_apply,w,one_smul,
      a.local_deval _ _ _ _ _ (by rail [hx]),a.local_deval _ _ _ _ _ (by rail [hx]),
      g.inner_jet (h.spec.1.screen (by omega)).cd (l.screen (by omega)).cd _ hx,sub_self]

variable [Extension.Stability]

theorem buoy (m : (Dg k).mem d) (l : Layer 106 w)
    (f : Fix γ r s₀ y₀ (push γ L r b d) w) :
    Response r b d (project r (dp₀ + w)) := by
  have := h.high
  obtain ⟨a,p⟩ := h.bridge m
  obtain ⟨lp,c,g⟩ := h.radius.project_layer (j := 100)
    ((a.down (by omega)).add l) le_rfl (by decide)
  refine ⟨⟨fun t x hx => ?_, fun t x hx => ?_⟩, c, lp.per,lp.iso⟩
  · have e := rim_lip hx
    rw [g.eq t (lip_ke h.radius e),Pi.add_apply,Pi.add_apply,
      f.vacant.rim t x hx,add_zero,p.eq t e]
  · have same := h.rise.2.2.1
    have a' := h.harp.toArena
    have sum : (clip γ).devalξ s₀ y₀ (dp₀+w) (d.2+0) =
        (clip γ).devalξ s₀ y₀ dp₀ d.2 + (clip γ).deval s₀ y₀ w :=
      h.post.deval_sum (a.screen (by omega)) (l.screen (by decide)) d.2 0
    rw [add_zero] at sum
    change (s₀).dFξ _ _ _ _ _ = _
    rw [← h.deq t hx,same.symm.deval a' h.harp.shape _ g _ _ hx,
      sum,Pi.add_apply,Pi.add_apply,f.solve t hx,push,Pi.sub_apply,Pi.sub_apply,
      add_sub_cancel]
    exact h.spec.2.dgoal_eq a' p t hx

end Port

variable {z : Hy Pair} {a : Hy Dir}

theorem dir_both (h : a ≲g[Dg k] 1) :
    a.1 ≲g[Iso k univ] 1 ∧ a.2 ≲g[slotsGauge] 1 :=
  ⟨h.map (.of_forall fun _ l => l.1),h.map (.of_forall fun _ l => l.2)⟩

structure Weight (k : ℕ) (w : Hy U) : Prop where
  per : Ev (w.Per univ)
  bound : w ≲g[Iso k univ] 1

variable {v : Hy U}

theorem Soft.weight (h : Soft k w v) : Weight k v := ⟨h.per,h.bound⟩

theorem Weight.layer (h : Weight k v) : Ev (Layer k v) :=
  filter_all _i => ⟨¡(h.bound.mem), ¡(h.per)⟩

theorem Weight.cargo [RegAPI] (h : Weight k v) (le : j+13 ≤ k) : Cargo box₀ j v :=
  Cargo.of_iso (.const _) (h.bound.const_box Iso_evValid _)
    (h.per.mono fun g _ _ => g) le

theorem weight [RegAPI] (h : Cargo box₀ k v) : Weight k v :=
  ⟨at_iff.mp h.per ∅ (ev_const.mpr (Finset.empty_subset _)),h.iso.of_const_box⟩

theorem cp_moor (m : ClosePair r P k b z) : Moor r k b z.toInput z.v := ⟨m.matchEv,m.v⟩

namespace Port

variable (h : Port γ L θ r P k b)
include h

theorem point_fleet {v : Hy Input} (g : Close P k b.toInput v) :
    Fleet P k b.toInput box₀ v := by
  refine ⟨ev_const.mpr (by decide),fun _ _ => g,
    GBound.const_box ?_ Iso_evValid _,GBound.const_box ?_ Score_valid.evValid _⟩
  · exact (Iso_evValid.add g.u.bound (Iso_valid.bound_const h.iso)).congr
      (.of_forall (sub_add_cancel ..))
  · exact (Score_valid.evValid.add (expand_sheet g.wires g.xi).bound
      (Score_valid.bound_const (h.shield.shape.score h.shield.periodicScene))).congr
      (.of_forall (sub_add_cancel ..))

variable (m : ClosePair r P k b z)

theorem closePair : ClosePair r P k b b :=
  ⟨h.self_close,ev_const.mpr h.self_match,h.moor_self.2⟩

include m

variable [ParaPhysAPI] [RegAPI] [MoserAPI]

theorem dp_cargo (d : a ≲g[Dg k] 1) :
    Cargo box₀ (k-14) (dp L r z a) :=
  have := h.high
  L.dp_cargo (.const _) (h.point_fleet m.input).u r
    ((dir_both d).1.const_box Iso_evValid _) (by omega)

theorem float : Soft (k-50) y₀ (lifted L r z) :=
  h.soft_lift m.input (h.soft (cp_moor m))

variable [Wiring.API] [ClipAPI]

theorem buoy_weight (d : a ≲g[Dg k] 1) :
    Weight (k-80) (push γ L r z a) := by
  have := h.high
  have f := h.point_fleet m.input
  have g := f.rig (j := k-80+13) (by omega)
  have v := (h.dp_cargo m d).down (show k-80+2 ≤ _ by omega)
  have s := (dir_both d).2.const_box slotsGauge_valid.evValid box₀
  exact weight ((wick_static.tint (deval_cargo g γ (f.pad_cargo L r (by omega)) v s le_rfl
    (by omega))).sub (deval_cargo g γ ((h.float m).weight.cargo (by omega)) v s le_rfl (by omega)))

variable [PanelAPI] [Entry] [Extension.Stability] [Reactor.API] (hi : 1000000 ≤ k)
include hi

theorem here : Ev (Port γ L θ r P k z) :=
  h.near m.input hi (by omega) le_rfl (cp_moor m)

theorem buoyant (d : a ≲g[Dg k] 1) :
    ∃ v : Hy U, Weight (k-1000) v ∧ Ev (Response r z a v) := by
  let x : Hy Cell := chamber r z.east z.ξ (lifted L r z)
  let f : Hy U := push γ L r z a
  let y : Hy U := Reactor.inverse γ (k-80) x f
  have fbd := h.buoy_weight m d
  have z' := h.here m hi
  have force : Ev (Force x f) :=
    filter_all _i => ⟨¡(fbd.per), ((¡z').push_vacant a).safe ¡(fbd.per)⟩
  have le : k-80 ≤ k-50 := by omega
  have p := h.post.down (by omega) le
  obtain ⟨sol,bd⟩ := Reactor.API.inverts p.working (p.lit ((nearby m.input).down (by omega))
    ((h.float m).down le) (z'.mono fun g => g.post.periodic)) force fbd.bound
  have w : Weight (k-80-100) y := ⟨sol.mono fun g => g.per,bd⟩
  refine ⟨project r (dp L r z a + y),
    weight (project_cargo (((h.dp_cargo m d).down (by omega)).add (w.cargo (by omega)))), ?_⟩
  filter_upwards [z',sol,w.layer,fbd.layer,d.mem] with _ g eq l q a'
  exact g.buoy a' (l.down (by omega)) (g.post.toEast.fix (l.screen (by omega)) (q.screen (by omega)) eq)

omit m

theorem exists_response (g : (Dg k).mem d) :
    ∃ w, Response r b d w ∧ Layer (k-1000) w := by
  obtain ⟨v,l,p⟩ := h.buoyant h.closePair hi (dg_valid.bound_const g)
  exact ev_const.mp (filter_all _i => ⟨v,¡p,¡(l.layer)⟩)

omit h hi in
theorem tangent_low (h : Port γ L θ r P 1000000 b) :
    ∀ d, (Dg 1000000).mem d → Response r b d (tangent r b d) := by
  apply Classical.epsilon_spec
    (p := fun L : Dir →ₗ[ℝ] U => ∀ d, (Dg 1000000).mem d → Response r b d (L d))
  let R (d : Dir) (w : U) := (Dg 1000000).mem d ∧ Response r b d w
  refine ⟨chooseLin R,fun d g => ?_⟩
  obtain ⟨w,p,_⟩ := h.exists_response le_rfl g
  refine (chooseLin_spec (R := R) ?_ ?_ ?_ d w ⟨g,p⟩).2
  · exact ⟨dg_valid.zero_mem,by simpa only [zero_smul] using response_smul p 0⟩
  · intro _ _ _ _ a e
    exact ⟨dg_valid.add_mem a.1 e.1,h.response_add a.2 e.2
      (iso_cd (dg_fst a.1) (by decide)) (iso_cd (dg_fst e.1) (by decide))⟩
  · exact fun c _ _ a => ⟨dg_valid.smul_mem c a.1,response_smul a.2 c⟩

theorem tangent_response (g : (Dg k).mem d) : Response r b d (tangent r b d) :=
  (h.down (by decide) hi).tangent_low d (dg_down g hi)

theorem tangent_eq (g : (Dg k).mem d) (p : Response r b d w) : tangent r b d = w :=
  h.response_eq (h.tangent_response hi g) p

theorem response (g : (Dg k).mem d) :
    Response r b d (tangent r b d) ∧ (Iso (k-1000) univ).mem (tangent r b d) := by
  obtain ⟨_,p,l⟩ := h.exists_response hi g
  rw [h.tangent_eq hi g p]
  exact ⟨p,l.iso⟩

theorem tangent_shift (g : (Dg k).mem d) :
    tangent r b (shift P b.east d) = fun t => tangent r b d (t - P) := by
  simp only [sub_eq_add_neg]
  exact h.tangent_eq hi (dg_shift g _ _) (h.response_shift (h.tangent_response hi g))

include m

theorem tangent_bound (g : a ≲g[Dg k] 1) :
    tangent r z a ≲g[Iso (k-1000) univ] 1 := by
  obtain ⟨_,l,p⟩ := h.buoyant m hi g
  exact l.bound.congr (filter_all _i => ((¡(h.here m hi)).tangent_eq hi ¡(g.mem) ¡p).symm)

end Port

/-! ## Limits -/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem iso_flow {f : Ground F} {g : Hy (Ground F)} (m : (Iso k univ).mem f)
    (t : g - f ≺₀g[Iso k univ] 1) (hi : 3 ≤ k) :
    Flow uf (@g) f :=
  let c := ct (iso_cd (m := 2) m hi)
  ⟨(iso_near m t).mono (fun h => ct (iso_cd (m := 2) h hi)),c,feel_tends c (iso_feel t)⟩

theorem edge_flow {l : Edge} {f : Ground F} {g : HC (Ground F)}
    (hi : 3 ≤ k) (m : g ≲g[(Iso k univ).box l.box] 1) (e : Ev (left g = f)) :
    Flow uf (fun _ => right g) f :=
  iso_flow (ev_const.mp ((((l.iff Iso_valid).mp m).1.congr e).mem))
    ((l.diff Iso_valid m).congr (e.mono fun g => by rw [g])) hi

end

theorem near_slot {v : Hy Xi} (h : v-ξ ≺₀g[slotsGauge] 1) : Near (𝓝 ξ) v :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_iff_norm_sub_tendsto_zero.mpr (tiny_iff.mp (gbound_ofNorm_iff.mp
      (h.map (.of_forall fun _ g => ((g.2 i).2 j)))))

variable {z₁ : Hy Input}

theorem Port.stream [Wiring.API] (h : Port γ L θ r P k b)
    (c : Close P k b.toInput z₁) : Stream uf (fun _ => scene z₁) s₀ := by
  have := h.high
  obtain ⟨l,m⟩ := (rig_edge h.shield.shape h.shield.periodicScene (nearby c).like
    (show 3+1 ≤ k by omega)).exists
  have w := m.bounds
  have q := Wiring.iso_box_iff.mp (Wiring.score_box_iff.mp m.score).1
  refine ⟨h.shield.shape.span_pos,c.keys.mono fun g => g.span.symm,
    edge_flow le_rfl w.envBase (.of_forall rfl),
    fun i => edge_flow (by decide) (q i).2.1 (.of_forall rfl),
    fun i => edge_flow (by decide) (q i).2.2.2.1 (.of_forall rfl),
    fun i => edge_flow (by decide) (q i).2.2.2.2.2.1 (.of_forall rfl),
    Flow.const continuous_const,near_slot c.xi,tendsto_const_nhds,?_⟩
  intro _ _ hm t y
  exact act_limit _ _ c.keys
    (fun i => (edge_flow le_rfl (w.XWire i) (.of_forall rfl)).point _ _)
    (fun i => (edge_flow le_rfl (w.CWire i) (.of_forall rfl)).point _ _)
    (fun i => (edge_flow le_rfl (w.AWire i) (.of_forall rfl)).point _ _)
    ((edge_flow le_rfl w.scaleWire (.of_forall rfl)).point _ _) hm

theorem closed_iso (R : ℝ) : IsClosed {f : U | Iso k univ f R} := by
  have c : Continuous (fun f : U => f.uncurry) :=
    continuous_pi fun z => (continuous_apply _).comp (continuous_apply _)
  exact (Gauge.isClosed_cube
    (fun _ => isClosed_le continuous_norm continuous_const)).preimage c

theorem dg_limit (g : a ≲g[Dg k] 1) (u : Near (𝓝 d) a) : (Dg k).mem d := by
  obtain ⟨R,pos,e⟩ := dg_valid.evValid.bound_one.mp g
  change Tendsto _ _ _ at u
  rw [nhds_prod_eq] at u
  refine ⟨R,(closed_iso _).mem_of_tendsto u.fst (e.mono fun g => g.1),
    pos.le,fun i => ⟨pos.le, fun j => ?_⟩⟩
  exact le_of_tendsto (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp u.snd i) j).norm
    (e.mono fun g => (g.2.2 i).2 j)

theorem Weight.flow (h : Weight k v) (n : Near (𝓝 w) v) (hi : 4 ≤ k) :
    Flow uf (fun _ => v.j2) w.j2 := by
  obtain ⟨_,_,e⟩ := Iso_evValid.bound_one.mp (h.bound.iso_of_le hi)
  exact flow_j2 e n

theorem canon_closed [RegAPI] [ParaExtraAPI] {s : ℝ} (h : Depth s j) (R r : ℝ) :
    IsClosed {w | w ∈ Reactor.round s j R ∧ Extension.Canon r w} := by
  have := isCompact_iff_compactSpace.mp (h.compact R)
  have c : IsClosed {w : Reactor.round s j R | Extension.Canon r w.val} := by
    simp only [Extension.Canon,ofPred_forall]
    exact isClosed_iInter fun t => isClosed_eq
      (h.slice (tor_band r).isOpen _ t) ((continuous_apply t).comp continuous_subtype_val)
  convert (c.isCompact.image continuous_subtype_val).isClosed using 1
  ext; simp [and_comm]

theorem Weight.limit [RegAPI] [ParaExtraAPI] (h : Weight k v) (hi : 100 ≤ k) :
    ∃ w, Near (𝓝 w) v ∧ Layer k w ∧
      ∀ r, Ev (Extension.Canon r v) → Extension.Canon r w := by
  obtain ⟨R,_,e⟩ := Tri_evValid.bound_one.mp
    (h.cargo (j := 6) (by omega)).tri.of_const_box
  have d : Depth (↑(6:ℕ) + 12) 6 := ⟨le_rfl,by norm_num⟩
  obtain ⟨w,m,n⟩ := near_of_isCompact (d.compact R) e
  obtain ⟨A,_,g⟩ := Iso_evValid.bound_one.mp h.bound
  exact ⟨w,n,⟨⟨A,(closed_iso A).mem_of_tendsto n g⟩,Tri_per m⟩,
    fun r c => ((canon_closed d R r).mem_of_tendsto n (e.and c)).2⟩

theorem Soft.flow (h : Soft k w v) (hi : 4 ≤ k) :
    Flow uf (fun _ => v.j2) w.j2 :=
  let p := iso_flow h.layer.iso h.tiny (by omega)
  h.weight.flow (tendsto_pi_nhds.mpr fun t => tendsto_pi_nhds.mpr (p.point t)) hi

/-! ## One diagram for secants and tangents -/

abbrev flapOp (L : Lock) (x) := fun q => L.op (roll x,q)

theorem flap_cd (L : Lock) (x) : ContDiff ℝ ∞ (flapOp L x) :=
  L.cd.comp (contDiff_const.prodMk contDiff_id)

def flap (L : Lock) (u u' w : U) : U := fun t x =>
  Reactor.delta (flapOp L x) (fetch u' t x,fetch u t x) (fetch w t x)

theorem flap_diag (h : L.Covers u) (t) :
    EqOn (flap L u u w t) (dAcross u w t) lip := by
  intro x hx
  rw [flap,(delta_spec (flap_cd L x)).2.2]
  exact h.dwr w t hx

theorem flap_secant {u' : U} (h : L.Covers u) (h' : L.Covers u') (c : ℝ) (t) (hx : x ∈ lip) :
    flap L u u' (c • (u'-u)) t x = c • (across u' t x - across u t x) := by
  rw [flap,map_smul,map_sub,Pi.smul_apply,Pi.smul_apply,map_smul,
    Pi.sub_apply,Pi.sub_apply,← (delta_spec (flap_cd L x)).2.1,
    ← h'.wrap t hx, ← h.wrap t hx]
  rfl

theorem flap_limit {u₀ u₁ : Hy U} (L : Lock)
    (p : Near (𝓝 u) u₀) (q : Near (𝓝 u) u₁) (g : Near (𝓝 w) v) (t x) :
    Near (𝓝 (flap L u u w t x)) (flap L u₀ u₁ v t x) := by
  have c : Continuous (fun u => fetch u t x) := by
    simp only [fetch_eq,uncurry]
    exact (continuous_apply _).comp (continuous_apply _)
  exact ((((((delta_spec (flap_cd L x)).1.continuous.comp continuous_fst).clm_apply
    continuous_snd).tendsto _).comp ((((c.tendsto _).comp q).prodMk_nhds
      ((c.tendsto _).comp p)).prodMk_nhds ((c.tendsto _).comp g))) :)

structure Diagram (γ : ℕ) (L : Lock) (r : ℝ) (b b' : Pair) (d : Dir) (w dp : U) : Prop where
  cover (t) : EqOn (dp t) (flap L b.u b'.u d.1 t) lip
  rim : Mutex w dp
  eq (t x) : x ∈ ke r →
    chord γ (scene b.toInput) b.v (scene b'.toInput) b'.v w d.2 t x =
      wick x • chord γ (scene b.toInput) (pad L r b.toInput)
        (scene b'.toInput) (pad L r b'.toInput) dp d.2 t x

namespace Port

variable [PanelAPI] [RegAPI] [MoserAPI] [ClipAPI]
variable (h : Port γ L θ r P k b)
include h

theorem diagram_eq {f : U} (bridge : DBridge b.u d.1 f) :
    Diagram γ L r b b d w f ↔ Tangent b.east b.ξ r b.u b.v d.1 w d.2 := by
  have rhs (t x) (hx : x ∈ ke r) :
      wick x • chord γ s₀ p₀ s₀ p₀ f d.2 t x = dTrail b.east b.u d.1 t x := by
    rw [chord_diag]
    exact h.spec.2.dgoal_eq h.harp.toArena bridge t hx
  constructor
  · intro g
    refine ⟨fun t x hx => (g.rim t x hx).trans (bridge.eq t (rim_lip hx)),
      fun t x hx => ?_⟩
    change (s₀).dFξ _ _ _ _ _ = _
    rw [← h.deq t hx, ← chord_diag,g.eq t x hx,rhs t x hx]
  · intro g
    refine ⟨fun t => (bridge.eq t).trans (flap_diag h.opening.covers t).symm,
      fun t x hx => (g.rim t x hx).trans (bridge.eq t (rim_lip hx)).symm,
      fun t x hx => ?_⟩
    rw [rhs t x hx,chord_diag,h.deq t hx]
    exact g.solves t x hx

theorem eval_eq (t) (hx : x ∈ ke r) :
    (clip γ).eval s₀ b.v t x = wick x • (clip γ).eval s₀ p₀ t x :=
  (h.shield.core.matchClip.eval (h.shield.ready _ _ hx)).trans
    ((h.transfer.solves _ _ hx).trans (h.spec.2.goal_eq h.harp.toArena t hx).symm)

theorem secant_diagram {b' : Pair} (h' : Port γ L θ r P k b') (e : b'.east = b.east) (c : ℝ) :
    Diagram γ L r b b' (c • (b'.toInput.point - b.toInput.point))
      (c • (b'.v - b.v)) (c • (pad L r b'.toInput - p₀)) := by
  have := h.high
  have changeChord {f g : U} (m : Screen f univ) (n : Screen g univ) :
      chord γ s₀ f (scene b'.toInput) g (g-f) (b'.ξ-b.ξ) =
        (clip γ).eval (scene b'.toInput) g - (clip γ).eval s₀ f := by
    have a : scene b'.toInput = {s₀ with xi := (s₀).xi + (b'.ξ-b.ξ)} := by
      simp only [scene,Setup.expand,e,add_sub_cancel]
    rw [a,eval_change γ h.harp.shape m.cd n.cd]
  constructor
  · intro t x hx
    change _ = flap _ _ _ (c • (b'.u - b.u)) t x
    simp only [Pi.smul_apply, Pi.sub_apply,h'.spec.2.eq t hx,h.spec.2.eq t hx,
      flap_secant h.opening.covers h'.opening.covers _ t hx]
  · intro t x hx
    simp only [Pi.smul_apply, Pi.sub_apply,
      h.spec.2.mutex h.transfer t x hx,h'.spec.2.mutex h'.transfer t x hx]
  · intro t x hx
    simp only [Extension.Input.point,Prod.smul_snd, Prod.snd_sub,chord_smul]
    rw [changeChord h.shield.screen h'.shield.screen,
      changeChord (h.spec.1.screen (by omega)) (h'.spec.1.screen (by omega))]
    simp only [Pi.smul_apply,Pi.sub_apply,h'.eval_eq t hx,h.eval_eq t hx]
    rw [← smul_sub,smul_comm]

end Port

structure Inbound (P : ℝ) (k : ℕ) (b : Pair) (z : Hy Pair) : Prop where
  input : Close P k b.toInput z.toInput
  value : Soft 100 b.v z.v

theorem Port.u_limit (h : Port γ L θ r P k b) (p : Inbound P k b z) :
    Near (𝓝 b.u) z.u :=
  tendsto_pi_nhds.mpr fun t => tendsto_pi_nhds.mpr
    ((iso_flow h.iso p.input.u (by have := h.high; omega)).point t)

namespace Port

variable [PanelAPI] [RegAPI] [MoserAPI] [ClipAPI] [ParaPhysAPI] [Wiring.API]
  [Reactor.API] [Entry] [Extension.Stability] [ParaExtraAPI]
  (h : Port γ L θ r P k b) (hi : 1000000 ≤ k)
include h hi

theorem diagram_limit {z' : Hy Pair} {f : Hy U}
    (p : Inbound P k b z) (q : Inbound P k b z')
    (g : a ≲g[Dg k] 1) (n : Near (𝓝 d) a)
    (wv : Weight 100 v) (wf : Weight 100 f)
    (c : Ev (Extension.Canon r v))
    (diag : Ev (Diagram γ L r z z' a v f)) :
    Near (𝓝 (tangent r b d)) v := by
  obtain ⟨w,nw,lw,cw⟩ := wv.limit le_rfl
  obtain ⟨e,ne,le,_⟩ := wf.limit le_rfl
  have fw := wv.flow nw (by decide)
  have fe := wf.flow ne (by decide)
  have dg := dg_limit g n
  rw [Near, nhds_prod_eq] at n
  have D : Diagram γ L r b b d w e := by
    constructor
    · intro t x hx
      exact tendsto_nhds_unique_of_eventuallyEq (fe.fst.fst.point _ _)
        (flap_limit L (h.u_limit p) (h.u_limit q) n.fst t x)
        (diag.mono fun g => g.cover t hx)
    · intro t x hx
      exact tendsto_nhds_unique_of_eventuallyEq (fw.fst.fst.point _ _) (fe.fst.fst.point _ _)
        (diag.mono fun g => g.rim _ _ hx)
    · intro t x hx
      have s := h.stream p.input
      have s' := h.stream q.input
      exact tendsto_nhds_unique_of_eventuallyEq
        (s.limit_chord γ s' (p.value.flow (by decide)) (q.value.flow (by decide)).fst fw n.snd t x)
        ((s.limit_chord γ s' ((h.soft_pad p.input).flow (by omega))
          ((h.soft_pad q.input).flow (by omega)).fst fe n.snd t x).const_smul _)
        (diag.mono fun g => g.eq _ _ hx)
  have bridge : DBridge b.u d.1 e :=
    dbridge h.opening.tunnel h.cd (iso_cd (dg_fst dg) (by omega))
      (le.screen (by decide)).cd (fun t => (D.cover t).trans (flap_diag h.opening.covers t))
  rw [h.tangent_eq hi dg ⟨(h.diagram_eq bridge).mp D,cw _ c,lw.per,lw.iso⟩]
  exact nw

theorem tangent_near (p : ClosePair r P k b z)
    (g : a ≲g[Dg k] 1) (n : Near (𝓝 d) a) :
    Near (𝓝 (tangent r b d)) (tangent r z a) := by
  have m : Inbound P k b z := ⟨p.input, (h.soft (cp_moor p)).down (by omega)⟩
  have here := h.here p hi
  have resp : Ev (Response r z a (tangent r z a)) := filter_all _i => (¡here).tangent_response hi ¡(g.mem)
  refine h.diagram_limit hi m m g n ⟨resp.mono (fun r => r.per),
    (h.tangent_bound p hi g).iso_of_le (by omega)⟩
    (weight ((h.dp_cargo p g).down (by omega))) (resp.mono fun r => r.canon) ?_
  exact filter_all _i =>
    ((¡here).diagram_eq ((¡here).bridge ¡(g.mem)).2).mpr (¡resp).solves

end Port

variable {δ : Hy ℝ}

theorem rescale {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : Gauge E} {q : Gauge F} (hp : p.Valid) (hq : q.Valid)
    {x : Hy E} {y : Hy F}
    (h : δ⁻¹ • x ≲g[p] 1) (g : (x ≲g[p] δ) → y ≲g[q] δ) :
    δ⁻¹ • y ≲g[q] 1 := by
  by_cases z : Ev (δ = 0)
  · exact hq.evValid.zero.congr (z.mono fun h => by simp [h])
  have ne := ev_not.mpr z
  have m := hp.evValid.smul (.refl δ) h
  simp only [mul_one] at m
  exact (hq.evValid.smul (.refl δ⁻¹)
    (g (m.congr (ne.mono fun n => smul_inv_smul₀ n _)))).trans (Budget.bound_base.mpr
      (.of_abs_le (ne.mono fun n => by rw [inv_mul_cancel₀ n])))

theorem scaled_weight {v' : Hy U} (h : Soft k w v) (g : Soft k w v')
    (l : δ⁻¹ • (v'-v) ≲g[Iso k univ] 1) : Weight k (δ⁻¹ • (v'-v)) :=
  ⟨filter_all _i => (((¡(g.atLayer)).sub ¡(h.atLayer)).smul δ⁻¹).per,l⟩

theorem canon_secant (h : Extension.Canon r w) (g : Extension.Canon r w') (c : ℝ) :
    Extension.Canon r (c • (w'-w)) := by
  rw [canon_iff,map_smul,map_sub,canon_iff.mp h,canon_iff.mp g]

namespace Port

variable [PanelAPI] [RegAPI] [MoserAPI] [ClipAPI] [ParaPhysAPI] [Wiring.API]
  [Reactor.API] [Entry] [Extension.Stability]
  (h : Port γ L θ r P k b) (hi : 1000000 ≤ k)
  {z₂ : Hy Input} (g₂ : Close P k b.toInput z₂) (g₁ : Close P k b.toInput z₁)
include h hi g₂

theorem inbound : Inbound P k b ⟨z₂,Extension.extend r b.v z₂⟩ :=
  ⟨g₂,((h.down (by omega) (Nat.sub_le k 200)).soft (h.extend g₂ hi)).down (by omega)⟩

variable (eq : Ev (z₂.east = z₁.east))
include g₁ eq

theorem lip_two (m : z₂.point - z₁.point ≲g[Dg k] δ) :
    Extension.extend r b.v z₂ - Extension.extend r b.v z₁ ≲g[Iso 100 univ] δ ∧
    pad L r z₂ - pad L r z₁ ≲g[Iso 100 univ] δ := by
  have u : z₂.u - z₁.u ≲g[Iso k univ] δ := m.map (.of_forall fun _ g => g.1)
  have s : z₂.ξ - z₁.ξ ≲g[slotsGauge] δ := m.map (.of_forall fun _ g => g.2)
  have w : z₂.east.wires - z₁.east.wires ≲g[Setup.iso k] δ :=
    Setup.iso_valid.evValid.zero.congr (eq.mono fun g => by rw [g,sub_self])
  refine ⟨(h.lip hi g₂ g₁ w u s).iso_of_le (by omega),?_⟩
  by_cases d : 1 ≲[Budget.base] δ
  · exact ((Iso_evValid.sub (h.soft_pad g₂).bound (h.soft_pad g₁).bound).trans d).iso_of_le
      (by omega)
  · refine Edge.transfer Iso_valid (inf_small.mp (.inr d)) fun l a => ?_
    have p := (h.tip_fleet g₁ g₂ w u s l a).pad_cargo L r (j := 100) (by omega)
    exact ((l.iff Iso_valid).mp p.iso).2

theorem secant [ParaExtraAPI]
    (g : δ⁻¹ • (z₂.point - z₁.point) ≲g[Dg k] 1)
    (n : Near (𝓝 d) (δ⁻¹ • (z₂.point - z₁.point))) :
    Near (𝓝 (tangent r b d)) (δ⁻¹ • (Extension.extend r b.v z₂ - Extension.extend r b.v z₁)) := by
  have p := h.around g₁ hi
  have q := h.around g₂ hi
  have m := h.inbound hi g₁
  have l := h.inbound hi g₂
  exact h.diagram_limit hi m l g n
    (scaled_weight m.value l.value
      (rescale dg_valid Iso_valid g (fun f => (h.lip_two hi g₂ g₁ eq f).1)))
    (scaled_weight ((h.soft_pad g₁).down (by omega)) ((h.soft_pad g₂).down (by omega))
      (rescale dg_valid Iso_valid g (fun f => (h.lip_two hi g₂ g₁ eq f).2)))
    (filter_all _i => canon_secant (¡p).canon (¡q).canon _)
    (filter_all _i => (¡p).secant_diagram ¡q ¡eq _)

end Port

/-! ## Assembly -/

theorem mkExtension [PanelAPI] [RegAPI] [MoserAPI] [ClipAPI] [ParaPhysAPI] [Wiring.API]
    [Reactor.API] [Entry] [Extension.Stability] [ParaExtraAPI] [LabelAPI]
    [ThermostatAPI] [ThermalLaw] [TurnAPI] : Extension.API where
  high := high
  extend_eq rg m₀ := by
    obtain ⟨_,_,h⟩ := port rg m₀
    exact h.eq
  extend_close rg m₀ p := by
    obtain ⟨_,_,h⟩ := port rg m₀
    exact h.close p rg.1
  extend_unique rg m₀ p := by
    obtain ⟨_,_,h⟩ := port rg m₀
    exact h.select p.input (cp_moor p)
  extend_box rg m₀ g m w u s := by
    obtain ⟨_,_,h⟩ := port rg m₀
    exact ((h.extends_box rg.1 (h.fleet g m w u s)).down (by omega)).iso
  extend_lip rg m₀ := by
    obtain ⟨_,_,h⟩ := port rg m₀
    exact fun p q => h.lip rg.1 p q
  secant rg m₀ := by
    obtain ⟨_,_,h⟩ := port rg m₀
    exact fun p q e => h.secant rg.1 p q e
  response rg m₀ := by
    obtain ⟨_,_,h⟩ := port rg m₀
    exact h.response rg.1
  tangent_unique rg m₀ := by
    obtain ⟨_,_,h⟩ := port rg m₀
    exact h.tangent_eq rg.1
  tangent_bound rg m₀ p := by
    obtain ⟨_,_,h⟩ := port rg m₀
    exact h.tangent_bound p rg.1
  tangent_near rg m₀ := by
    obtain ⟨_,_,h⟩ := port rg m₀
    exact h.tangent_near rg.1
  tangent_shift rg m₀ := by
    obtain ⟨_,_,h⟩ := port rg m₀
    exact h.tangent_shift rg.1

end Archway
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ha.Archway.mkExtension

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
