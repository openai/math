module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreCaliber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Inverse charts near the vertex

The plane map has a well-conditioned inverse near the vertex.
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section
open scoped Vec

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar

section IFT
open SmoothBranching.Extensions

variable {ι A X Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
lemma root_tends {i : ι} {l : Filter ι} (pure_i : pure i ≤ l)
    {r : ι → A × X → Y} {p : A} {x : X} {f : ι → A → X} {n : ℕ∞ω}
    (hn : 1 ≤ n) (h : TendsCAt n l r (r i) (p,x)) (e : r i (p,x) = 0)
    (u : (fderiv ℝ (fun z => r i (p,z)) x).IsInvertible)
    (s : ∀ᶠ z in l ×ˢ 𝓝 (p,x), r z.1 z.2 = 0 → z.2.2 = f z.1 z.2.1) :
    TendsCAt n l f (f i) p ∧ ∀ᶠ a in 𝓝 p, r i (a,f i a) = 0 := by
  obtain ⟨g,g₀,t,e₀,hg,b,-⟩ := h.exists_implicit hn e u
  subst x
  have i_ok {E : Type} (l' : Filter E) : Tendsto (fun _ => i) l' l :=
    tendsto_const_pure.trans pure_i
  have k : g₀ =ᶠ[𝓝 p] f i :=
    b.mp (((i_ok _).prodMk (tendsto_id.prodMk_nhds t.contDiffAt.continuousAt)).eventually s)
  exact ⟨t.congr (hg.mp ((tendsto_fst.prodMk (tendsto_snd.prodMk_nhds t.tendsto)).eventually s)) k,
    (k.and b).mono fun _ hb => hb.1 ▸ hb.2⟩

lemma root_jet {r : Hy (A × X → Y)} {f : Hy (A → X)} {p : Hy A} {β : Budget}
    (j : AllJetAt β 1 r (p,f p))
    (e : Ev (r (p,f p) = 0))
    (u : UnitOn β (fderiv ℝ (fun z => r (p,z)) (f p)))
    (g : ‖f p‖ ≲[β] 1)
    (s : Ev (∀ᶠ z in 𝓝 (p,f p), r z = 0 → z.2 = f z.1)) :
    AllJetAt β 1 f p ∧ Ev (∀ᶠ a in 𝓝 p, r (a,f a) = 0) := by
  have c : Ev (ContDiffAt ℝ 1 r (p,f p)) := by simpa using (j 1).cd
  have h : Ev (ContinuousAt f p ∧ ∀ᶠ a in 𝓝 p, r (a,f a) = 0) := by
    filter_upwards [c,e,u.isInvertible,s] with _ c e u s
    obtain ⟨t,o⟩ := root_tends (i:=()) (f:=fun _ => f) le_rfl le_rfl c.tendsCAt e u
      (tendsto_snd.eventually s)
    exact ⟨t.contDiffAt.continuousAt,o⟩
  have k : AllJetAt β 1 (fun a => f a - f p) p := by
    intro n
    exact ((j (n+1)).implicit (by omega)
      (u.congr (c.mono fun c => fderiv_slice2 c.differentiableAt_one)) h.left h.right).of_le
        (.of_forall n.le_succ)
  exact ⟨jet_total k (.const g) (.refl _),h.right⟩

end IFT

/-- Express a physical difference in launch units and frame. -/
def Desk.read (D : Desk) : V 4 →L[ℝ] V 4 :=
  D.v.L⁻¹ • mulVecB (D.v.E⁻¹)

lemma Desk.read_val (D : Desk) (x) :
    D.read x = D.v.L⁻¹ • D.v.E⁻¹ *ᵥ x := rfl

lemma Desk.readJ (D : Desk) (f : V 4 → V 4) (x) :
    D.read.comp (fderiv ℝ f x) = mulVecB (D.v.E⁻¹ * D.J f x) := by
  apply ContinuousLinearMap.ext; intro u
  change D.read _ = _ *ᵥ u
  rw [read_val,← mulVec_mulVec,J_apply,mulVec_smul]
  rfl

variable {β : Budget}

lemma unit_id : UnitOn β (ContinuousLinearMap.id ℝ (V 4)) :=
  .of_near ⟨.refl ..,rfl⟩ (.const ..)

lemma chord_id {f : V 4 → V 4} {x y}
    (h : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z ∧
      ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ (V 4)‖ ≤ 1/2) :
    ‖f x - f y‖ ≤ 2 * ‖x-y‖ ∧ ‖x-y‖ ≤ 2 * ‖f x - f y‖ := by
  have k := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z m => ((h z m).1.hasFDerivAt.sub (hasFDerivAt_id z)).hasFDerivWithinAt)
    (fun z m => (h z m).2) (right_mem_segment ..) (left_mem_segment ..)
  simp only [Pi.sub_apply,id_eq] at k
  rw [sub_sub_sub_comm] at k
  rcases abs_le.mp (abs_norm_sub_norm_le (f x - f y) (x-y)) with ⟨a,b⟩
  constructor <;> linarith only [a,b,k,norm_nonneg (x-y)]

namespace Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

lemma read_scale (x : Hy (V 4)) :
    ‖h.D.read x‖ ≐[low] h.D.v.L⁻¹ * ‖x‖ := by
  simp only [Desk.read_val]; rigrow [h.sound.inv.apply x]

lemma read_inj : Ev (Function.Injective h.D.read) := by
  unfold Function.Injective
  refine ev_forall.mpr fun x => ev_forall.mpr fun y => ev_imp.mpr fun e => ?_
  have k : Ev (h.D.read (x-y) = 0) := e.mono fun e => by rw [map_sub,e,sub_self]
  exact (show Ev (‖x-y‖ = 0) from by rigrow [k,h.read_scale (x-y),h.length]).mono fun e =>
    sub_eq_zero.mp (norm_eq_zero.mp e)

/-- Jacobian close to initial at all points close to origin, with nearness
`β` for the points and `low` loss for derivative. -/
def Head (h : Station d i) (β : Budget) (f : Hy (V 4 → V 4)) : Prop :=
  ∀ ⦃z : Hy (V 4)⦄, ‖z‖ ≺[β] 1 →
    Ev (DifferentiableAt ℝ f z) ∧ ‖h.D.J f z - h.D.v.E‖ ≺[low] 1

namespace Head

variable {h} {f : Hy (V 4 → V 4)} (g : h.Head β f) {z : Hy (V 4)}
include g

lemma error (gz : ‖z‖ ≺[β] 1) :
    ‖h.D.read.comp (fderiv ℝ f z) - ContinuousLinearMap.id ℝ (V 4)‖ ≺[low] 1 := by
  have e : Ev (h.D.read.comp (fderiv ℝ f z) - ContinuousLinearMap.id ℝ (V 4) =
      mulVecB (h.D.v.E⁻¹ * (h.D.J f z - h.D.v.E))) :=
    h.sound.unit.mono fun u => by
      rw [Desk.readJ,mul_sub,nonsing_inv_mul _ u,map_sub]
      congr 1
      symm
      exact ContinuousLinearMap.ext fun v => one_mulVec v
  rigrow [e,(g gz).2,h.sound.inv_bound]

lemma chord {x y : Hy (V 4)} (gx : ‖x‖ ≺[β] 1) (gy : ‖y‖ ≺[β] 1) :
    ‖f x - f y‖ ≐[low] h.D.v.L * ‖x-y‖ := by
  let p : Hy (V 4 → V 4) := fun z => h.D.read (f z)
  have m : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ p z ∧
        ‖fderiv ℝ p z - ContinuousLinearMap.id ℝ (V 4)‖ ≤ 1/2) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun m => ?_
    have gz : ‖z‖ ≺[β] 1 := by rigrow [gx,gy,seg m]
    have e : Ev (‖h.D.read.comp (fderiv ℝ f z) - ContinuousLinearMap.id ℝ (V 4)‖ ≤ 1/2) :=
      by rigrow [g.error gz]
    filter_upwards [e,(g gz).1] with _ e d
    have dp : HasFDerivAt p (h.D.read.comp (fderiv ℝ f z)) z :=
      h.D.read.hasFDerivAt.comp _ d.hasFDerivAt
    exact ⟨dp.differentiableAt,dp.fderiv.symm ▸ e⟩
  have l := m.mono chord_id
  simp only [p,← map_sub] at l
  rigrow [l,h.read_scale (f x - f y),h.length]

lemma injective {x y : Hy (V 4)} (gx : ‖x‖ ≺[β] 1) (gy : ‖y‖ ≺[β] 1)
    (e : Ev (f x = f y)) : Ev (x = y) := by
  have e : Ev (f x - f y = 0) := e.mono sub_eq_zero.mpr
  exact (show Ev (‖x - y‖ = 0) from by rigrow [e,g.chord gx gy,h.length]).mono
    fun e => sub_eq_zero.mp (norm_eq_zero.mp e)

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory] h g in
lemma deriv {z y : V 4} {D : Desk} {f : V 4 → V 4} (d : DifferentiableAt ℝ f z) :
    HasFDerivAt (fun u => D.read (f u - y)) (D.read.comp (fderiv ℝ f z)) z :=
  D.read.hasFDerivAt.comp _ (d.hasFDerivAt.sub_const y)

end Head

variable {h} in
lemma Head.onto {f : Hy (V 4 → V 4)} (g : h.Head low f) {r : Hy ℝ}
    (tiny : r ≺[low] 1) {z y : Hy (V 4)} (gz : ‖z‖ ≺[low] 1)
    (k : ‖f z - y‖ ≲[low] h.D.v.L * r) :
    ∃ u : Hy (V 4), Ev (f u = y) ∧ ‖u - z‖ ≲[low] r := by
  obtain ⟨u,e,w,-⟩ := (unit_id (β:=low)).solve (r:=r) (y:=z)
    (f:=fun u => h.D.read (f u - y)) (f':=fun u => h.D.read.comp (fderiv ℝ f u))
    (by rigrow [h.read_scale (f z - y),k])
    (fun v n => by
      have gv : ‖v‖ ≺[low] 1 := by rigrow! [n,tiny,gz]
      exact ⟨(g gv).1.mono (fun d => Head.deriv d),g.error gv⟩)
  exact ⟨u,(e.and h.read_inj).mono (fun p => sub_eq_zero.mp (p.2 (p.1.trans (map_zero _).symm))),w⟩

variable [CurvatureAPI] {n : Hy (V 3)} (bn : Ev (n ∈ bearings))
include bn

lemma head_page : h.Head low (h.D.page n) := by
  intro z gz
  have gy : rad z + γ ≺[low] 1 := by rigrow [gz,γ_tick]
  have j := h.caliber_page gy (by rigrow [γ_tick])
    (t:=(0 : Hy ℝ)) (p:=fun _ => n) (z:=fun _ => z)
    (by rigrow []) (by rijet [γ_tick]) bn (by rijet [(bearing_band bn).1])
  exact ⟨(h.image gz (bearing_band bn).2).mono Desk.Image.diff,j.linear_error⟩

end Station

namespace Desk

variable (D : Desk)

def door := Metric.ball (0 : V 4) D.γ

def locate (n : V 3) := Function.invFunOn (D.page n) D.door

def index (p : V 3 × V 4) := D.locate p.1 (D.v.L • p.2)

end Desk

lemma bearings_open : IsOpen bearings := isOpen_Ioo.preimage continuous_rad

namespace Station

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

variable {z : Hy (V 4)}

lemma door_near (hz : Ev (z ∈ h.D.door)) : ‖z‖ ≺[low] 1 := by
  have k : Ev (‖z‖ < γ) := by simpa [Desk.door,Metric.mem_ball] using! hz
  rigrow [k,γ_tick]

lemma door (gz : ‖z‖ ≺[light] 1) : Ev (z ∈ h.D.door) := by
  have k : Ev (‖z‖ < γ) := by rigrow [gz,γ_tick]
  simpa [Desk.door,Metric.mem_ball] using! k

variable [CurvatureAPI]

lemma door_inj : Ev (∀ n ∈ bearings, InjOn (h.D.page n) h.D.door) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun b =>
    ev_forall.mpr fun _ => ev_imp.mpr fun x =>
      ev_forall.mpr fun _ => ev_imp.mpr fun y =>
        ev_imp.mpr fun e => (h.head_page b).injective (h.door_near x) (h.door_near y) e

lemma locate_page : Ev (∀ n ∈ bearings, Set.LeftInvOn (h.D.locate n) (h.D.page n) h.D.door) :=
  h.door_inj.mono fun k _ b => (k _ b).leftInvOn_invFunOn

variable {n : Hy (V 3)} (bn : Ev (n ∈ bearings)) {y : Hy (V 4)}
include bn

lemma locate (l : Local light h.D.v.x y) :
    Ev (h.D.page n (h.D.locate n y) = y) ∧ ‖h.D.locate n y‖ ≺[light] 1 := by
  let r : Hy ℝ := h.D.v.L⁻¹ * ‖y - h.D.v.x‖
  have tiny : r ≺[light] 1 := by unfold r; rigrow [h.length,low_light,l.tiny]
  have k : ‖h.D.page n 0 - y‖ ≲[low] h.D.v.L * r := by
    simp only [Desk.page,Desk.plane_zero,norm_sub_rev,r]
    rigrow [h.length]
  obtain ⟨u,e,b⟩ := (h.head_page bn).onto (by rigrow [tiny,low_light]) (by rigrow []) k
  simp only [sub_zero] at b
  have gu : ‖u‖ ≺[light] 1 := by rigrow [b,tiny,low_light]
  have p : Ev (h.D.locate n y = u) := by
    filter_upwards [h.locate_page,bn,h.door gu,e] with _ l b m e
    rw [← e,l _ b m]
  exact ⟨(p.and e).mono (fun q => q.1.symm ▸ q.2),by rigrow [p,gu]⟩

lemma index (l : Local light h.D.v.x (h.D.v.L • y)) :
    AllJetAt low 1 h.D.index (n,y) ∧
    Ev (∀ᶠ p : V 3 × V 4 in 𝓝 (n,y), h.D.page p.1 (h.D.index p) = h.D.v.L • p.2) := by
  let z : Hy (V 4) := h.D.index (n,y)
  obtain ⟨e,gz⟩ := h.locate bn l
  change ‖z‖ ≺[light] 1 at gz
  have rz : ‖z‖ ≺[low] 1 := by rigrow [gz,low_light]
  have ry : ‖y‖ ≲[low] 1 := by rigrow! [l.tiny,low_light,h.length]
  let r : Hy ((V 3 × V 4) × V 4 → V 4) :=
    fun p => h.D.read (h.D.page p.1.1 p.2 - h.D.v.L • p.1.2)
  have j : AllJetAt low 1 r ((n,y),z) := by
    have q : AllJetAt low 1 (fun p : (V 3 × V 4) × V 4 => (p.1.1,p.2)) ((n,y),z) := by
      rijet [(bearing_band bn).1,ry,rz]
    simp only [r,Desk.read_val]
    rijet [q.comp_left (h.page_jet rz bn),ry,rz,(bearing_band bn).1,h.sound.inv_bound]
  have d := (h.head_page bn).error rz
  have u : UnitOn low (fderiv ℝ (fun v => r ((n,y),v)) z) :=
    (unit_id.perturb d).congr ((h.head_page bn rz).1.mono
      fun d => (Head.deriv (D:=h.D) (y:=h.D.v.L • y) d).fderiv.symm)
  have eq : Ev (∀ p, r p = 0 ↔ h.D.page p.1.1 p.2 = h.D.v.L • p.1.2) :=
    h.read_inj.mono fun g p => (map_eq_zero_iff _ g).trans sub_eq_zero
  have s : Ev (∀ᶠ p in 𝓝 ((n,y),z), r p = 0 → p.2 = h.D.index p.1) := by
    filter_upwards [eq,h.locate_page,bn,h.door gz] with _ eq l b m
    filter_upwards [continuousAt_fst.fst.eventually (bearings_open.eventually_mem b),
      continuousAt_snd.eventually (Metric.isOpen_ball.eventually_mem m)] with p b m e
    rw [Desk.index, ← (eq p).mp e,l _ b m]
  obtain ⟨k,c⟩ := root_jet (f:=h.D.index) j
    ((eq.and e).mono fun p => (p.1 _).mpr p.2) u (by change ‖z‖ ≲[low] _; rigrow [rz]) s
  exact ⟨k,(eq.and c).mono fun p => p.2.mono fun x e => (p.1 (x,h.D.index x)).mp e⟩

lemma locate_c1 (l : Local light h.D.v.x y) :
    Ev (DifferentiableAt ℝ (h.D.locate n) y ∧
      ∀ᶠ x in 𝓝 y, h.D.page n (h.D.locate n x) = x) := by
  let u : Hy (V 4 → V 3 × V 4) := fun x => (n,h.D.v.L⁻¹ • x)
  obtain ⟨j,e⟩ := h.index bn (y:=h.D.v.L⁻¹ • y)
    ⟨by
      have e : Ev (h.D.v.L • h.D.v.L⁻¹ • y - h.D.v.x = y - h.D.v.x) :=
        h.length.1.mono fun k => by rw [smul_inv_smul₀ k.ne']
      rigrow [e,l.tiny]⟩
  filter_upwards [(j 1).cd,e,h.length.1] with _ c e k
  have d : DifferentiableAt ℝ u y := by unfold u; fun_prop
  simpa only [Function.comp_def,u,Desk.index,smul_inv_smul₀ k.ne'] using
    And.intro ((c.differentiableAt (by simp)).comp (f:=u) _ d) (d.continuousAt.eventually e)

omit bn in
lemma locate_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : Hy ℝ} {p : Hy (E → V 3)} {x x' : Hy (E → V 4)} {t : Hy E}
    (b : Ev (p t ∈ bearings))
    (g : Local light h.D.v.x (x t)) (g' : Local light h.D.v.x (x' t))
    (j : AllJetAt low 1 p t)
    (jx : AllJetAt low h.D.v.L x t) (jx' : AllJetAt low h.D.v.L x' t)
    (k : AllJetAt low (h.D.v.L * r) (fun u => x u - x' u) t) :
    AllJetAt low r (fun u => h.D.locate (p u) (x u) - h.D.locate (p u) (x' u)) t := by
  let a : Hy (E → V 3 × V 4) := fun u => (p u,h.D.v.L⁻¹ • x u)
  let a' : Hy (E → V 3 × V 4) := fun u => (p u,h.D.v.L⁻¹ • x' u)
  have m : AllJetAt low r (fun u => a u - a' u) t := by
    simp only [a,a',Prod.mk_sub_mk,sub_self,← smul_sub]
    rijet [k]
  have z : AllJetAt low (1*r) (fun u => h.D.index (a u) - h.D.index (a' u)) t := by
    apply m.comp_sub (by unfold a; rijet [j,jx]) (by unfold a'; rijet [j,jx'])
    intro z hz
    have s : Ev (z.1 ∈ bearings ∧ h.D.v.L • z.2 - h.D.v.x ∈
        segment ℝ (x t - h.D.v.x) (x' t - h.D.v.x)) := by
      filter_upwards [b,h.length.1,hz] with _ b L hz
      rw [segment_eq_image] at hz ⊢
      obtain ⟨q,hq,e⟩ := hz
      rw [← e]
      simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,a,a',
        smul_add,smul_comm h.D.v.L q,smul_comm h.D.v.L (1-q),smul_inv_smul₀ L.ne']
      exact ⟨by simpa [← add_smul], q,hq,by module⟩
    exact (h.index s.left (y:=z.2) ⟨by rigrow [seg s.right,g.tiny,g'.tiny]⟩).1
  simp only [one_mul] at z
  exact z.congr (h.length.1.mono fun k => .of_forall fun u =>
    by simp only [Desk.index,a,a',smul_inv_smul₀ k.ne'])

end Station
end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
