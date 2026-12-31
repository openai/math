module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray.Gap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray.Port
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Extend
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Extracting nondegenerate congruences in the real pattern

Extract a nondegeneracy certificate (`Beacon`) for a fixed
real pattern. We first work in a jointly shrinking regime and
ultimately specialize to U fixed real, sufficiently small. The
real pattern is to carry a pair of ray charts on the slab, still
viable under metric perturbation. Here we certify
central rays and prove a gap even in regimes not governed by
open conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealLinear Ultra.Grow VRing

open _root_.Set _root_.Filter _root_.Matrix Hamilton
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

open Ultra Ultra.March Billing

/-!
## Applying the gap proof in the reciprocal chart
-/

section

attribute [local irreducible] land head read listen model vector path spoke Ref.ray

section Jet
open scoped Ultra.JPrice

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {b : Budget} {R : Hy ℝ}

/-- Finite jet bound. -/
def Quiet (n : ℕ) (R : ℝ) (f : E → F) (x : E) : Prop :=
  ContDiffAt ℝ n f x ∧ jnorm n f x ≤ R

lemma Quiet.trans {r s : ℝ} {f g h : E → F} {x : E}
    (h₁ : Quiet n r (f-g) x) (h₂ : Quiet n s (g-h) x) :
    Quiet n (r+s) (f-h) x := by
  rw [← sub_add_sub_cancel f g h]
  exact ⟨h₁.1.add h₂.1, (jnorm_add h₁.1 h₂.1).trans (add_le_add h₁.2 h₂.2)⟩

lemma Quiet.mono {r s : ℝ} {f : E → F} {x : E}
    (h : Quiet n r f x) (e : r ≤ s) : Quiet n s f x :=
  ⟨h.1,h.2.trans e⟩

variable {f : Hy (E → F)} {x : Hy E}

lemma hears (h : Ev (Quiet n R f x)) : JetAt .base n R f x :=
  ⟨h.mono fun h => h.1, Budget.bound_base.mpr
    (.of_le (.of_forall (jnorm_nonneg ..)) (h.mono fun h => h.2))⟩

lemma quiet {S : Hy ℝ} (h : JetAt .base n S f x) (hp : Ev (0 < R)) (hr : S ≺ R) :
    Ev (Quiet n R f x) :=
  h.cd.and (by ugrow [Budget.bound_base.mp h.bound,hp,hr])

lemma charge {f₀ : E → F} {q : E} (hf : NearJet n f f₀ x q)
    {g : Hy (F → G)} (hg : JetAt b n R g (f x)) :
    JetAt b n R (fun y => g (f y)) x :=
  (priced hf b).comp_left hg (.const _)

lemma jet_pull {g J : Hy (E → Mat 4 4)} (h : JetAt b n R g x)
    (hj : JetAt b n 1 J x) : JetAt b n R (fun y => pull (g y) (J y)) x := by
  ajprice [h,hj]

end Jet

lemma tx_head (u : ℝ) (x : V 3) :
    tx u (sp (head (tx u x))) = head (tx u x) := by
  simpa only [head_time] using! tx_sp (head (tx u x))

section Reading

variable {u : Hy ℝ} {t : ℝ} {x : Hy (V 3)} {y : V 3} {m J E : Hy ℝ}
  {g r w : Hy Form}

lemma slice {b : Budget} {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hu : u ≈≫ t) (hx : x ≈≫ y) {f : Hy (V 4 → F)}
    (h : JetAt b n E f (head (tx u x))) :
    JetAt b n E (fun y => f (tx u y)) (sp (head (tx u x))) := by
  have hx' := (scan_in (n:=0) hu hx).near.map_nhds (f := fun q => sp (head q))
    head_cd.contDiffAt.sp.continuousAt
  exact charge (scan_in hu hx') (h.congr_point (.of_forall (tx_head ..).symm))

lemma local_test (hu : u ≈≫ t) (hx : x ≈≫ y)
    (eqn : Ev (g =ᶠ[𝓝 (tx u x)] read r)) (base : Ev (model m J =ᶠ[𝓝 (tx u x)] read w))
    (cd : Ev (ContDiffAt ℝ ∞ r (head (tx u x))))
    (hr : JetAt .base 2 E (fun y => (r-w) (tx u y)) (sp (head (tx u x)))) :
    Ev (ContDiffAt ℝ ∞ g (tx u x)) ∧ Test.error g (model m J) u x ≲ E := by
  have scan := scan_in (n:=2) hu hx
  have fee := charge (scan.post (g := fun q => sp (head q))
    ((head_cd.contDiffAt.of_le (by decide)).sp)) hr
  have jac := priced (scan.post (g := jacmat head) (head_cd.contDiffAt.jacmat (by decide))) .base
  have k : JetAt .base 2 E (Ray.scan g u - Ray.scan (model m J) u) x := by
    refine (jet_pull fee jac).congr ?_
    filter_upwards [eqn,base] with _ h h₀
    have cx : ContinuousAt (tx u) x :=
      (show ContDiffAt ℝ 0 (tx u) x from contDiffAt_const.tx contDiffAt_id).continuousAt
    filter_upwards [cx.eventually h,cx.eventually h₀] with z hz hz₀
    change g (tx u z) - model m J (tx u z) = pull ((r-w) _) _
    rw [hz,hz₀,read,read,tx_head, Pi.sub_apply,sub_pull]
  exact ⟨(eqn.and cd).mono (fun h => (read_cd h.2).congr_of_eventuallyEq h.1),
    Budget.bound_base.mp k.bound⟩

end Reading

/-- Spatial points in a halo of some ring longitude. -/
def Edge (x : Hy (V 3)) := ∃ z, x ≈≫ vec3 z (1/3) 0

variable {x : Hy (V 3)} {u : Hy ℝ}

lemma edge {z : ℝ} (hx : x ≈≫ vec3 z (Ref.v 0) 0) : Edge x := by
  have : Ref.v 0 = 1/3 := by simp [Ref.v,Ref.D,Ref.n]
  exact ⟨_,by rwa [← this]⟩

lemma edge_here (hu : u ≈≫ 0) (hx : Edge x) : Ev (Here (tx u x)) := by
  obtain ⟨z,hx⟩ := hx
  exact (scan_in (n:=0) hu hx).near.open isOpen_here
    (here_axis z (u:=0) (v:=1/3) (by norm_num) (by norm_num))

lemma edge_harbor {b : Hy ℝ} (hu : u ≈≫ 0) (hx : Edge x) (hb : Ev (u < b)) :
    Ev (head (tx u x) ∈ harbor b) :=
  ((edge_here hu hx).and hb).mono fun h => h.1.harbor h.2

lemma model_schw (hu : u ≈≫ 0) (hx : Edge x) :
    Ev (model 1 0 =ᶠ[𝓝 (tx u x)] read Align.schwEnd) :=
  (edge_here hu hx).mono fun h =>
    mem_of_superset (isOpen_here.mem_nhds h) (fun _ h => (read_schw h).symm)

lemma model_vaidya (hu : u ≈≫ 0) (hx : Edge x) (m : Hy ℝ) :
    Ev (model m 0 =ᶠ[𝓝 (tx u x)] read (vaidyaEnd m)) :=
  (edge_here hu hx).mono fun h =>
    mem_of_superset (isOpen_here.mem_nhds h) (fun _ h => (read_vaidya h _).symm)

/-- The listener agrees with rectangular data near the ring. -/
def Hears (g r : Hy Form) (u : Hy ℝ) :=
  ∀ ⦃x : Hy (V 3)⦄, Edge x → Ev (g =ᶠ[𝓝 (tx u x)] read r)

lemma hears_self (r : Hy Form) (u : Hy ℝ) : Hears (read r) r u :=
  fun _ _ => .of_forall .rfl

lemma vector_congr {g f : Form} {z : Param} (h : g =ᶠ[𝓝 (site z)] f) :
    vector g z = vector f z := by
  have e : pitch g =ᶠ[𝓝 z] pitch f := by
    filter_upwards [((cd_site (k:=0)).continuous.continuousAt (x:=z)).eventually h]
      with y hy using congrArg (fun A => tone (A, y.2.2)) hy
  unfold vector field
  rw [e.fderiv_eq]

/-- Predicate about the rectangle through u=b: metric C² error
against Schwarzschild, and local symmetry, kick and geometry as in
the Cassette contract. -/
def Breeze (r : Form) (b S K δ : ℝ) : Prop :=
  ∃ p q, Sails p r ∧ Opening q S K r ∧ b < p ∧ b < q ∧
    ∀ z ∈ harbor p, z 0 ≤ b → Quiet 2 δ (r - Align.schwEnd) z

section Wind

variable {r : Hy Form} {b S K δ : Hy ℝ}
    (br : Ev (Breeze r b S K δ)) (hd : δ ≺ 1) (hu : u ≈≫ 0) (hb : Ev (u ≤ b))
include br hd hu hb

lemma breeze_read {g : Hy Form} (he : Hears g r u) : Reading g u 0 1 0 δ where
  time := hu
  mass := .of_forall (right_mem_Icc.mpr zero_le_one)
  shift := Near.const 0
  tiny := hd
  read hx := by
    have ex := edge hx
    rename_i x _
    have k : Ev (ContDiffAt ℝ ∞ r (head (tx u x)) ∧
        Quiet 2 δ (r - Align.schwEnd) (head (tx u x))) := by
      filter_upwards [br,hb,edge_here hu ex] with _ h l hr
      obtain ⟨_,_,s,_,p,_,e⟩ := h
      have hx := hr.harbor (l.trans_lt p)
      exact ⟨s.cd hx,e _ hx (by rw [head_time]; exact l)⟩
    exact local_test hu hx (he ex) (model_schw hu ex) k.left (slice hu hx (hears k.right))

lemma breeze_sym {v : Hy Pair} (hv : v ≈≫ phasePoint 0) :
    Ev (∀ᶠ y in 𝓝 (axis u 0 v.1), SymAxis (read r) y) ∧
    Ev (0 ≤ kick (read r) u 0 v.1 ∧ (S ≤ u → K ≤ kick (read r) u 0 v.1)) := by
  have test := (breeze_read br hd hu hb (hears_self ..)).halo (Near.const 1) 1 0
    (axial_lim (Near.const 0) 1 hv)
  have m : read r (axis u 0 v.1) ≈≫ model 1 0 (axis 0 0 (phasePoint 0).1) := test.form
  have sym := (near_model 1 0 0 0 (phasePoint 0).1).self_of_nhds
  have e := (m.map_nhds (continuousAt_id.matrix_elem 1 1)).ev_pos sym.east
  have n := (m.map_nhds (continuousAt_id.matrix_elem 3 3)).ev_pos sym.north
  rw [phase_zero] at hv
  have lo := (Near.const 0.25).ev_lt hv.fst (by norm_num)
  have hi := hv.fst.ev_lt (Near.const 0.42) (by norm_num)
  have r' : Ev (Here (axis u 0 v.1)) :=
    edge_here hu ⟨0,(axial_lim (Near.const 0) 1 hv).fst⟩
  apply ev_and.mp
  filter_upwards [br,hb,r',lo,hi,e,n] with _ br hb me lo hi e n
  obtain ⟨_,_,s,o,p,q,_⟩ := br
  have tp := hb.trans_lt p
  have tq := hb.trans_lt q
  refine ⟨?_, kick_read me s o tp tq e ⟨lo.le,hi.le⟩⟩
  have ct : ContinuousAt (fun x => x 0) (axis u 0 v.1) :=
    (continuous_apply 0).continuousAt
  have c := (read_cd (s.cd (me.harbor tp))).continuousAt
  filter_upwards [isOpen_here.mem_nhds me, ct.eventually (gt_mem_nhds tp),
    ct.eventually (gt_mem_nhds tq), (c.matrix_elem 1 1).eventually (lt_mem_nhds e),
    (c.matrix_elem 3 3).eventually (lt_mem_nhds n)]
    with y hy tp tq e n using read_symAxis hy s o tp tq e n

omit hu hb in
lemma breeze_wind {a : Hy ℝ} {g : Hy Form}
    (ha : a ≈≫ 0) (hb : b ≈≫ 0) (le : Ev (a ≤ b)) (hp : Ev (0 ≤ K))
    (he : ∀ u : Hy ℝ, Stop a b u → Hears g r u) :
    Wind g (read r) a b S K where
  begin := ha
  stop := hb
  forward := le
  strength := hp
  halo hu σ z := by
    simpa only [phase_zero,ring] using
      (breeze_read br hd (slideStop ha hb hu) (stop_hi le hu) (he _ hu)).halo (Near.const 1) σ z
  frame hu := {
    halo := (breeze_read br hd (slideStop ha hb hu) (stop_hi le hu)
      (hears_self ..)).halo (Near.const 1)
    error := by
      rename_i u
      intro x σ hx
      obtain ⟨z,hx⟩ := hx
      rw [phase_zero] at hx
      have e : Ev (‖vector g (u,x) - vector (read r) (u,x)‖ = 0) :=
        (he u hu ⟨z,hx.fst⟩).mono fun h => norm_eq_zero.mpr (sub_eq_zero.mpr (vector_congr h))
      ugrow [e]
    sym hv := (breeze_sym br hd (slideStop ha hb hu) (stop_hi le hu) hv).1
  }
  opens hu hx := by
    have hv := breeze_sym br hd (slideStop ha hb hu) (stop_hi le hu) hx.vp_lim
    filter_upwards [hv.2] with _ h
    unfold drive
    rlinear [h]

end Wind

section Turn

def lap (k : ℤ) : ℝ := k * (2 * Real.pi)
def hop (k : ℤ) : V 3 := vec3 (lap k) 0 0

lemma hop_loop (k : ℤ) : tx 0 (hop k) = loop k := by
  change @Eq (V 4) _ _; vring

lemma exists_lap (z : ℝ) : ∃ k, z + lap k ∈ Icc 0 (2 * Real.pi) := by
  obtain ⟨k,hk⟩ := (existsUnique_add_zsmul_mem_Ico
    (by positivity : 0 < 2 * Real.pi) z 0).exists
  exact ⟨k, by simpa [lap,zsmul_eq_mul] using Ico_subset_Icc_self hk⟩

lemma lap_wrap (z : Hy ℝ) : ∃ k : Hy ℤ, z + lap k ≲ 1 := by
  obtain ⟨k,h⟩ := ev_exists.mp (.of_forall (exists_lap z))
  obtain ⟨_,_,t⟩ := isCompact_Icc.exists_near h
  exact ⟨k,scalar t⟩

def Repeats (g : Form) := ∀ k, Function.Periodic g (loop k)

lemma Repeats.hop {g : Form} (h : Repeats g) (k : ℤ) : Function.Periodic g (tx 0 (Ray.hop k)) := by
  rw [hop_loop]; exact h k

lemma ring_lap (z σ : ℝ) (k : ℤ) :
    ring (z + lap k) σ = ring z σ + (hop k,0) := by vring

lemma spoke_lap {g : Form} (h : Repeats g) (a z σ u : ℝ) (k : ℤ) :
    spoke g a σ (z + lap k) u = spoke g a σ z u + (hop k,0) := by
  unfold spoke path
  rw [ring_lap]
  exact period_flow (period_vector (h.hop k))

lemma vp_hop (x : State) (k : ℤ) : vp (x + (hop k,0)) = vp x := by
  rw [vp_apply,vp_apply]
  vring

end Turn

def diffV (g : Form) (a u : ℝ) :=
  (gap (spoke g a 1 0 u) (spoke g a (-1) 0 u)).1

/-- Monotone radial gap in the early interval, with lower bound after
the kick starts. -/
structure Luff (g : Form) (U S K : ℝ) : Prop where
  axis (σ : ℝ) : σ^2 = 1 → ∀ z u, u ∈ Icc (launch U) U →
    away σ (spoke g (launch U) σ z u) = 0 ∧
    vp (spoke g (launch U) σ z u) = vp (spoke g (launch U) σ 0 u)
  mono (s t : ℝ) : launch U ≤ s → s ≤ t → t ≤ U →
    0 ≤ diffV g (launch U) s ∧ diffV g (launch U) s ≤ diffV g (launch U) t
  lower (u : ℝ) : S ≤ u → u ≤ U → (u-S)^3 * K ≤ diffV g (launch U) u

def WindRule (U : ℝ) :=
  ∀ (r : Form) (S K : ℝ), launch U ≤ S → 0 ≤ K → Breeze r U S K U → Luff (read r) U S K

lemma wind_luff {g f : Hy Form} {U S K : Hy ℝ}
    (h : Wind g f (launch U) U S K) (hr : Ev (Repeats g)) (hs : Ev (launch U ≤ S)) :
    Ev (Luff g U S K) := by
  have axis (σ : ℝ) : Ev (∀ z u, u ∈ Icc (launch U) U →
      away σ (spoke g (launch U) σ z u) = 0 ∧
      vp (spoke g (launch U) σ z u) = vp (spoke g (launch U) σ 0 u)) := by
    refine ev_forall.mpr fun z => ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    have ht : Stop (launch U) U u := hu.mono fun h => Icc_subset_uIcc h
    obtain ⟨k,hk⟩ := lap_wrap z
    have e : Ev (‖away σ (spoke g (launch U) σ (z+lap k) u)‖ = 0) :=
      by ugrow [h.axis σ hk ht]
    filter_upwards [e,hr,h.radial σ hk .zero ht] with _ e hr v
    rw [spoke_lap hr] at e v
    rw [vp_hop] at v
    refine ⟨?_,v⟩
    have eq : off (hop k,0) = 0 := rfl
    simpa only [away,map_add,eq,add_zero] using norm_eq_zero.mp e
  have mono : Ev (∀ s t, launch U ≤ s → s ≤ t → t ≤ U →
      0 ≤ diffV g (launch U) s ∧ diffV g (launch U) s ≤ diffV g (launch U) t) := by
    rw [ev_forall]
    intro s
    rw [ev_forall]
    intro t
    refine ev_imp.mpr fun l => ev_imp.mpr fun m => ev_imp.mpr fun r => ?_
    have ss := stop_of l ((m.and r).mono fun k => k.1.trans k.2)
    have st := stop_of ((l.and m).mono fun k => k.1.trans k.2) r
    exact (h.cone .zero .zero ss).fst.and (h.mono .zero .zero ss st m)
  have lower : Ev (∀ u, S ≤ u → u ≤ U → (u-S)^3 * K ≤ diffV g (launch U) u) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun l => ev_imp.mpr fun r => ?_
    have su := stop_of ((hs.and l).mono fun k => k.1.trans k.2) r
    have ss := stop_of hs ((l.and r).mono fun k => k.1.trans k.2)
    unfold diffV
    ugrow [h.tiny,length_le ss su,h.gain .zero .zero su hs l,(h.cone .zero .zero su).fst]
  filter_upwards [axis 1,axis (-1),mono,lower] with _ p n m l
  refine ⟨fun σ hs => ?_,m,l⟩
  rcases sq_eq_one_iff.mp hs with rfl|rfl
  · exact p
  · exact n

lemma wind_rule {U : Hy ℝ} (hp : Ev (0 < U)) (hu : U ≺ 1) : Ev (WindRule U) := by
  have hl : Ev (launch U ≤ U) := hp.mono fun h => by unfold launch; linarith
  have ha : launch U ≈≫ 0 := near_zero_iff.mpr (by unfold launch; ugrow [hu])
  refine ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
    ev_imp.mpr fun s => ev_imp.mpr fun p => ev_imp.mpr fun b => ?_
  exact wind_luff (breeze_wind b hu ha (near_zero_iff.mpr hu) hl p
    (fun _ _ => hears_self ..)) (.of_forall (read_period _)) s

def circle (a σ z u : ℝ) := ring (z + σ * P₀⁻¹ * (u-a)) σ

lemma circle_deriv {σ : ℝ} (h : σ^2 = 1) (a z u : ℝ) :
    HasDerivAt (circle a σ z) (vector (model 1 0) (u,circle a σ z u)) u := by
  unfold circle
  rw [ring_vector h]
  have t : HasDerivAt (fun u => z + σ * P₀⁻¹ * (u-a)) (σ * P₀⁻¹) u :=
    by simpa using ((((hasDerivAt_id' u).sub_const a).const_mul (σ * P₀⁻¹)).const_add z)
  exact (deriv_vec3 t (hasDerivAt_const _ _) (hasDerivAt_const _ _)).prodMk
    (deriv_vec3 (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _))

lemma sound_congr {g f : Form} {z : Param} (hf : Sound f z) (e : g =ᶠ[𝓝 (site z)] f) : Sound g z :=
  ⟨hf.cd.congr_of_eventuallyEq e, e.self_of_nhds.symm ▸ hf.allows⟩

lemma same_circle {σ : ℝ} (h : σ^2=1) {a z : ℝ} (ha : a < 0) {g : Form}
    (f : Flight g a (ring z σ) 0)
    (he : ∀ u ∈ Ico a 0, g =ᶠ[𝓝 (site (u,circle a σ z u))] model 1 0) :
    EqOn (spoke g a σ z) (circle a σ z) (Icc a 0) := by
  unfold spoke path
  refine EqOn.of_subset_closure ?_
    (fun u hu => (f.first (Icc_subset_uIcc hu)).deriv_flow.continuousAt.continuousWithinAt)
    (fun u _ => (circle_deriv h a z u).continuousAt.continuousWithinAt)
    Ico_subset_Icc_self (by rw [closure_Ico ha.ne])
  intro u hu
  have s : uIcc a u ⊆ Ico a 0 := by
    rw [uIcc_of_le hu.1]
    exact fun t ht => ⟨ht.1,ht.2.trans_lt hu.2⟩
  exact congrArg Prod.snd (of_solution (x:=ring z σ) (g:=g) (b:=u)
    (show circle a σ z a = _ by simp [circle])
    (fun t ht => sound_congr (model_sound _ _ _ (ring_ready ..)) (he t (s ht)))
    (fun t ht => by rw [vector_congr (he t (s ht))]; exact circle_deriv h a z t)).2

/-! ### Finite hypotheses for impulsive comparison -/

def betweenModel (J : ℝ) : Form := vaidyaEnd 0.5 + tailEnd (vec4 0 0 0 (-J))

lemma model_gap (hu : u ≈≫ 0) (hx : Edge x) (J : Hy ℝ) :
    Ev (model 0.5 J =ᶠ[𝓝 (tx u x)] read (betweenModel J)) := by
  refine (edge_here hu hx).mono fun h =>
    mem_of_superset (isOpen_here.mem_nhds h) (fun _ h => ?_)
  exact (show read (betweenModel J) _ = _ from by unfold read; exact read_model h 0.5 J).symm

/-- Full 2-jet bound through time b for Schwarzschild comparison. -/
def EarlyBand (U b : ℝ) (r : Form) :=
  ∀ z ∈ harbor (10*U), z 0 ≤ b → Quiet 2 (U/2) (r - Align.schwEnd) z

structure Mild (U e J : ℝ) (r : Form) : Prop where
  pos : 0 < U
  eps : 0 < e
  tiny : e^(0.0005:ℝ) ≤ U
  lo : e^(2.001:ℝ) ≤ J
  hi : J ≤ e^(1.999:ℝ)
  pulse : ∀ z ∈ harbor (10*U), Quiet 2 (e^(0.99:ℝ))
    (fun x => (r - vaidyaEnd (pulseMass U e (z 0))) (tx (z 0) x)) (sp z)
  early : EarlyBand U (a₁ U e) r
  gap : ∀ z ∈ harbor (10*U), z 0 ∈ Icc (b₁ U e) (a₂ U e) →
    Quiet 2 (e^(2.18:ℝ)) (r - betweenModel J) z
  late : ∀ z ∈ harbor (10*U), b₂ U e ≤ z 0 →
    Quiet 2 (e^(2.07:ℝ)) (r - vaidyaEnd 0) z
  opens : Opening (2*U-e^2/2) (0.25*U) (0.1*e^(2.2:ℝ)) r

lemma mild {U : ℝ} {e : Hy ℝ} {r : Hy Form} (hp : 0 < U) (he : Ev (0 < e)) (ht : e ≺ 1)
    (h : Motion U e r) : Ev (∃ J, Mild U e J r) := by
  obtain ⟨J,j,g⟩ := h.gap
  have ep : Ev (∀ z ∈ harbor (10*U), Quiet 2 (e^(0.99:ℝ))
      (fun x => (r - vaidyaEnd (pulseMass U e (z 0))) (tx (z 0) x)) (sp z)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz =>
      quiet (h.spatial hz 2) (by ugrow [he]) (by ugrow [he,ht])
  have ea : Ev (EarlyBand U (a₁ U e) r) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => ev_imp.mpr fun hu =>
      quiet (h.early (hz.and hu) 2) (by ugrow [hp]) (by ugrow [he,ht,hp])
  have el : Ev (∀ z ∈ harbor (10*U), b₂ U e ≤ z 0 →
      Quiet 2 (e^(2.07:ℝ)) (r - vaidyaEnd 0) z) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => ev_imp.mpr fun hu =>
      quiet (h.late (hz.and hu) 2) (by ugrow [he]) (by ugrow [he,ht])
  have eg : Ev (∀ z ∈ harbor (10*U), z 0 ∈ Icc (b₁ U e) (a₂ U e) →
      Quiet 2 (e^(2.18:ℝ)) (r - vaidyaEnd 0.5 - e^2 • tailEnd (vec4 0 0 0 (-J))) z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun hu =>
      quiet (g z (hz.and hu) 2) (by ugrow [he]) (by ugrow [he,ht])
  have lo : Ev (e^(2.001:ℝ) ≤ e^2*J) := by ugrow [he,ht,j]
  have hi : Ev (e^2*J ≤ e^(1.999:ℝ)) := by ugrow [he,ht,j]
  have tiny : Ev (e^(0.0005:ℝ) ≤ U) := by ugrow [he,ht,hp]
  filter_upwards [he,tiny,lo,hi,ep,ea,eg,el,h.launch] with _ e' t l h p a g' late o
  refine ⟨_, hp, e', t, l, h, p, a, ?_, late, o⟩
  have w : e^2 • tailEnd (vec4 0 0 0 (-J)) = tailEnd (vec4 0 0 0 (-(e^2*J))) := by
    funext z
    rw [Pi.smul_apply, tail_smul, show e^2 • vec4 0 0 0 (-J) = vec4 0 0 0 (-(e^2*J)) by vring]
  rwa [betweenModel, ← w, ← sub_sub]

lemma Mild.breeze {U e J : ℝ} {r : Form} (h : Mild U e J r) (hw : Wake U r) :
    Breeze r (a₁ U e) (0.25*U) (0.1*e^(2.2:ℝ)) (U/2) :=
  ⟨_,_,hw.toSails,h.opens,
    by unfold a₁; linarith [h.pos,sq_nonneg e],
    by unfold a₁; linarith [pow_pos h.eps 2], h.early⟩

lemma mass_bounds (U e t : ℝ) : pulseMass U e t ∈ Icc (0:ℝ) 1 := by
  unfold pulseMass
  generalize (0.5 + 2*((t-2*U)/e^2)) = x
  generalize (0.5 + 2*((t-4*U)/e^2)) = y
  rlinear [Real.smoothTransition.nonneg x, Real.smoothTransition.nonneg y,
    Real.smoothTransition.le_one x, Real.smoothTransition.le_one y]

/-- The finite hypotheses in the joint short/gap limit. -/
structure Sea (r : Hy Form) (U e J : Hy ℝ) : Prop where
  mild : Ev (Mild U e J r)
  wake : Ev (Wake U r)
  small : U ≺ 1

namespace Sea

variable {r g : Hy Form} {U e J : Hy ℝ} (h : Sea r U e J)
include h

lemma pos : Ev (0 < U) := h.mild.mono fun h => h.pos
lemma eps : Ev (0 < e) := h.mild.mono fun h => h.eps

lemma tiny : e^(0.001:ℝ) ≺ U := by
  have l : Ev (e^(0.0005:ℝ) ≤ U) := h.mild.mono fun h => h.tiny
  ugrow [h.pos,h.eps,h.small,l]

lemma small_e : e ≺ 1 := by ugrow [h.eps,h.small,h.tiny]

lemma limits : Ev (0 < e^2 ∧ e^2 < U/100 ∧ U < 0.001) :=
  ev_and.mpr ⟨by ugrow [h.eps], ev_and.mpr
    ⟨by ugrow [h.pos,h.eps,h.small_e,h.tiny], by ugrow [h.small]⟩⟩

lemma shift : Ev (e^(2.001:ℝ) ≤ J) := h.mild.mono fun h => h.lo

lemma small_shift : J ≈≫ 0 := by
  have j : Ev (J ≤ e^(1.999:ℝ)) := h.mild.mono fun h => h.hi
  exact near_zero_iff.mpr (by ugrow [j,h.eps,h.small_e,h.shift])

lemma edge_time (hu : Stop (launch U) (6*U) u) : u ≈≫ 0 :=
  slideStop (near_zero_iff.mpr (by unfold launch; ugrow [h.small]))
    (near_zero_iff.mpr (by ugrow [h.small])) hu

lemma harbor_hit (hu : Stop (launch U) (6*U) u) (hx : Edge x) :
    Ev (head (tx u x) ∈ harbor (10*U)) := by
  refine edge_harbor (h.edge_time hu) hx ?_
  filter_upwards [h.pos,hu]
  intro
  rlinear (expand := [launch,Set.uIcc])

lemma cd (hu : Stop (launch U) (6*U) u) (hx : Edge x) :
    Ev (ContDiffAt ℝ ∞ r (head (tx u x))) :=
  (h.wake.and (h.harbor_hit hu hx)).mono fun h => h.1.cd h.2

local macro "tide" "[" hs:term,* "]" : tactic =>
  `(tactic| (filter_upwards [$hs,*]; intro
             rlinear (expand := [launch,a₁,b₁,a₂,b₂,Set.uIcc])))

variable (he : ∀ u : Hy ℝ, Stop (launch U) (6*U) u → Hears g r u)
include he

lemma wind : Wind g (read r) (launch U) (a₁ U e) (0.25*U) (0.1*e^(2.2:ℝ)) :=
  breeze_wind ((h.mild.and h.wake).mono fun h => h.1.breeze h.2) (by ugrow [h.small])
    (h.edge_time stop_left) (h.edge_time (by tide [h.limits])) (by tide [h.limits])
    (by ugrow [h.eps])
    (fun u hu => he u (by tide [h.limits,hu]))

lemma pulse (hu : Stop (launch U) (6*U) u) : Reads g u 0 0 (e^(0.99:ℝ)) := by
  have t := h.edge_time hu
  refine ⟨pulseMass U e u,t,.of_forall (mass_bounds ..),Near.const 0,
    by ugrow [h.eps,h.small_e], ?_⟩
  intro x z hx
  have k := edge hx
  refine local_test t hx (he _ hu k) (model_vaidya t k _) (h.cd hu k) (hears ?_)
  filter_upwards [h.mild,h.harbor_hit hu k] with _ h k
  simpa only [head_time] using! h.pulse _ k

lemma gap_read (hu : Stop (b₁ U e) (a₂ U e) u) : Reads g u 0 J (e^(2.18:ℝ)) := by
  have s : Stop (launch U) (6*U) u := by tide [h.limits,hu]
  have t := h.edge_time s
  refine ⟨0.5,t,.of_forall (by intro; norm_num),h.small_shift,by ugrow [h.eps,h.small_e],?_⟩
  intro x z hx
  have k := edge hx
  refine local_test t hx (he _ s k) (model_gap t k _) (h.cd s k) (slice t hx (hears ?_))
  have i : Ev (u ∈ Icc (b₁ U e) (a₂ U e)) := by tide [h.limits,hu]
  filter_upwards [h.mild,h.harbor_hit s k,i] with _ h k i
  exact h.gap _ k (by rw [head_time]; exact i)

lemma late (hu : Stop (b₂ U e) (6*U) u) : Reading g u 0 0 0 (e^(2.07:ℝ)) := by
  have s : Stop (launch U) (6*U) u := by tide [h.limits,hu]
  have t := h.edge_time s
  refine ⟨t,.of_forall (left_mem_Icc.mpr zero_le_one),Near.const 0,
    by ugrow [h.eps,h.small_e],?_⟩
  intro x z hx
  have k := edge hx
  refine local_test t hx (he _ s k) (model_vaidya t k _) (h.cd s k) (slice t hx (hears ?_))
  have i : Ev (b₂ U e ≤ u) := by tide [h.limits,hu]
  filter_upwards [h.mild,h.harbor_hit s k,i] with _ h k i
  exact h.late _ k (by rw [head_time]; exact i)

lemma weather
    (hl : ∀ {u : Hy ℝ} {t : ℝ}, Stop (6*U) uEnd u → u ≈≫ t → Reading g u t 0 0 (e^(2.07:ℝ))) :
    Weather g (read r) U e J where
  pos := h.pos
  small := h.small
  eps := h.eps
  tiny := h.tiny
  shift := h.shift
  pre := h.wind he
  pulse₁ hu := h.pulse he (by tide [h.limits,hu])
  pulse₂ hu := h.pulse he (by tide [h.limits,hu])
  gap_read hu := h.gap_read he hu
  late hu ht := by
    rcases splitStop (6*U) hu with k|k
    · have r := h.late he k
      rwa [ht.unique r.time]
    · exact hl k ht

end Sea

end

/-!
## Extending the listening metric through final time
-/

section
open Ultra.NearJet.Extensions
open scoped KArith

open Deck.Slab

attribute [local irreducible] land head read listen model vector path spoke Ref.ray

/-- Fall back by at most .01 in time on extension samples. -/
def ceiling : Sweep.ExtCollar {x : V 4 | x 0 ≤ 0.25} where
  dep x := 100*(0.25 - x 0)
  step z := tx (0.25-z.2/100) (sp z.1)
  uniq := by
    refine uniqueDiffOn_convex (convex_halfSpace_le ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)
      ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (continuous_apply 0).continuousAt.eventually (ge_mem_nhds (by norm_num))
  mem {x} := by simp only [mem_ofPred_eq]; rlinear
  cont := by fun_prop
  cd_dep := by intros; fun_prop
  cd_step := by intros; exact ContDiffAt.tx (by fun_prop) contDiffAt_fst.sp
  step_id {x} _ := by rw [show 0.25 - 100*(0.25-x 0)/100 = x 0 by ring]; simp
  dep_step := by intros; simp; ring

variable {D : Deck} {q x y : V 4}

lemma sample (h : y ∈ ceiling.touch x) : sp y = sp x ∧ y 0 ≤ 0.25 ∧
    (y = x ∨ 0.25 < x 0 ∧ 0.24 < y 0) := by
  have top := ceiling.touch_subset _ h
  rcases le_or_gt (x 0) 0.25 with t|t
  · rw [ceiling.touch_eq t, mem_singleton_iff] at h; subst y; exact ⟨rfl,t,.inl rfl⟩
  have d : ceiling.dep x < 1 := by change 100*(0.25 - x 0)<_; rlinear [t]
  rw [ceiling.touch_collar d] at h
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨by simp [ceiling], top, .inr ⟨t, by simp [ceiling]; rlinear [ceiling.touch_lt d hu]⟩⟩

lemma Room.sample_slab (h : Room D q) (hy : y ∈ ceiling.touch (land D q)) :
    y ∈ slab := by
  obtain ⟨s,t,p⟩ := sample hy
  refine ⟨⟨?_,t⟩,?_⟩
  · rcases p with rfl|p
    · exact h.2.1.1.le
    · rlinear [p]
  · rw [R,s]; change R (land D q) ≤ _; rlinear [h.2.2]

def cover (D : Deck) (g : Form) : Form :=
  D.flat + ceiling.extend (g - D.flat)

def mast (D : Deck) (g : Form) := listen D (cover D g)

lemma repeats (D : Deck) (g : Form) : Repeats (mast D g) := listen_period _ _

variable {g : Form}

lemma cover_eq (h : x 0 ≤ 0.25) : cover D g x = g x := by simp [cover,ceiling.extend_eq h]

lemma mast_eq (h : land D q 0 ≤ 0.25) : mast D g q = listen D g q := by
  simp [mast,listen,cover_eq h]

variable [SlabAPI]

lemma Room.cd_mast [Seeley.Theory] (h : Room D q) (hD : D.Good)
    (cd : ∀ x ∈ slab, ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (mast D g) q := by
  have p := hD.geometry.model.flat
  exact h.1.listen_cd hD (p.contDiffAt.add (ceiling.cd_extend le_rfl
    fun x hx => ((cd _ (h.sample_slab hx)).sub p.contDiffAt).contDiffWithinAt))

attribute [local irreducible] ceiling cover mast

/-! ### Late bound as a real certificate -/

open CEFE (Raw)

def cloth (W : V 4 → Raw) : Form := fun x => (W x).metric
def rim (W : V 4 → Raw) (x : V 4) := (W x).I.Ω

def clearSky (D : Deck) (b : Pattern) :=
  ∀ x ∈ D.late (5.5*b.U),
    Quiet 2 (b.eps^(2.07:ℝ)) (cloth b.W - D.flat) x ∧
    Quiet 2 (b.eps^(2.07:ℝ)) (rim b.W - D.defining) x

structure MildSwell (D : Deck) (b : Pattern) (J : ℝ) : Prop where
  basic : b.Basic D
  wake : Wake b.U b.rect
  mild : Mild b.U b.eps J b.rect
  late : clearSky D b

lemma clearSky_late [RigAPI] (hD : D.Good) {b : Hy Pattern}
    (s : Shroud D b) (ht : b.eps ≺ 1) : Ev (clearSky D b) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have hy : Ev (x ∈ slab) := hx.mono fun h => h.1
  have he : Ev (0 < b.eps) := s.basic.mono fun h => h.eps.1
  have h := RigAPI.mink hD
  have hg : JetAt .base 2 1 D.mink x := .of_compact SlabAPI.compact_slab
    (fun y hy => ((h.solves.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds.cd.of_le (by decide))) hy
  have p : PairAt .base 2 (b.eps^(2.08:ℝ)) b.W D.mink x x :=
    .of_right hg (by ugrow [he,ht]) (s.late hx 2)
  have d : JetAt .base 2 (b.eps^(2.08:ℝ)) (cloth b.W - D.flat) x := by
    refine (p.map_smooth (q:=Raw.metric) (contDiff_iff_contDiffAt.mpr fun _ =>
      CEFE.cd_rawmetric contDiffAt_id)).sub_jet.congr ?_
    exact hy.mono fun hx => (h.made.filter_mono (nhds_le_nhdsSet hx)).mono
      fun _ e => congrArg (_ - ·) e.metric.symm
  have f : JetAt .base 2 (b.eps^(2.08:ℝ)) (rim b.W - D.defining) x := by
    refine (p.map_smooth (q:=fun y => y.I.Ω) contDiff_fst.fst).sub_jet.congr ?_
    exact hy.mono fun hx => (h.made.filter_mono (nhds_le_nhdsSet hx)).mono
      fun _ e => congrArg (_ - ·) e.omega.symm
  exact (quiet d (by ugrow [he]) (by ugrow [he,ht])).and
    (quiet f (by ugrow [he]) (by ugrow [he,ht]))

lemma mildSwell [RigAPI] (hD : D.Good) {U : ℝ} (hp : 0 < U) {b : Hy Pattern}
    (s : Shroud D b) (ht : b.eps ≺ 1)
    (hw : Ev (b.U = U ∧ Wake U b.rect)) (hm : Motion U b.eps b.rect) :
    Ev (∃ J, MildSwell D b J) := by
  have he : Ev (0 < b.eps) := s.basic.mono fun h => h.eps.1
  filter_upwards [s.basic,hw,mild hp he ht hm,clearSky_late hD s ht] with _ hb w m l
  rcases w with ⟨rfl,w⟩
  exact m.imp fun _ h => ⟨hb,w,h,l⟩

/-- The near-ring part of the corridor. -/
def Cabin (D : Deck) (q : V 4) :=
  Room D q ∧ q 2 ∈ Ioo 0.3 0.4 ∧ land D q 0 < 0.05

omit [SlabAPI] in
lemma cabin_loop (q : V 4) (k : ℤ) : Cabin D (q + loop k) ↔ Cabin D q := by
  simp [Cabin,room_loop,land_period D k q,show loop k 2 = 0 from rfl]

lemma isOpen_cabin (hD : D.Good) : IsOpen {q | Cabin D q} := by
  apply isOpen_iff_mem_nhds.mpr
  intro q h
  exact inter_mem ((isOpen_room hD).mem_nhds h.1) (inter_mem
    ((continuous_apply _).continuousAt (isOpen_Ioo.mem_nhds h.2.1))
    (((continuous_apply _).continuousAt.comp (h.1.1.land_cd hD).continuousAt) (gt_mem_nhds h.2.2)))

lemma ring_cabin (hD : D.Good) (z : ℝ) : Cabin D (axis 0 z (1/3)) := by
  have r : Room D (axis 0 z (1/3)) := (ring_box 0 z).room hD
  refine ⟨r,show (1/3:ℝ) ∈ Ioo _ _ by rlinear,?_⟩
  rw [land_time_zero D r.1 rfl rfl]; rlinear [hD.geometry.peel.star]

omit [SlabAPI] in
lemma Room.slab (h : Room D q) (top : land D q 0 ≤ 0.25) : land D q ∈ Seed.slab :=
  ⟨⟨h.2.1.1.le,top⟩, by rlinear [h.2.2]⟩

omit [SlabAPI] in
lemma Cabin.top (h : Cabin D q) : land D q 0 ≤ 0.25 := by rlinear [h.2.2]

omit [SlabAPI] in
lemma Cabin.slab (h : Cabin D q) : land D q ∈ Seed.slab := h.1.slab h.top

lemma Cabin.sector (h : Cabin D q) (hD : D.Good) {u : ℝ} (hu : q 0 ≤ u) :
    land D q ∈ D.sector u :=
  ⟨h.slab,by
    rw [h.1.1.phase hD]
    exact SlabAPI.mono_label.monotoneOn (by rlinear [h.1.1.1])
      (by rlinear [h.1.1.1,hu]) hu⟩

lemma Cabin.pattern (h : Cabin D q) (hD : D.Good) {b : Pattern} (hb : b.Basic D)
    (hu : q 0 ≤ 6*b.U) :
    mast D (cloth b.W) =ᶠ[𝓝 q] read b.rect ∧ 0 < rim b.W (land D q) := by
  have e := hb.made.filter_mono (nhds_le_nhdsSet (h.sector hD hu))
  constructor
  · filter_upwards [(isOpen_cabin hD).mem_nhds h,(h.1.1.land_cd hD).continuousAt.eventually e] with p hp eq
    exact (mast_eq (Cabin.top hp)).trans (hp.1.1.listen_read hD eq.metric)
  · rw [rim,e.self_of_nhds.omega]
    change 0 < D.defining _
    rw [Deck.defining,h.1.1.omg hD,← mul_assoc]
    exact mul_pos (h.1.1.scale_pos hD) (by rlinear [h.2.1])

/-! ### Samples after the pulses -/

lemma Here.below (h : Here q) (hD : D.Good) (hv : 0 < q 2) :
    land D q 0 < 0.25 := by
  rw [land_time h]
  set r := A q - B q
  have e : r = A q - B q := rfl
  have b : 0 < B q := div_pos hv h.Fpos
  have d : 0 < r := h.subpos
  have top : -r ≤ D.top r := by unfold Deck.top; rlinear [root_hi hD.eps.1 r,d,hD.eps]
  rw [div_lt_iff₀ (show 0 < D.lapse r by rlinear [hD.geometry.lapse r]), Deck.lapse]
  rlinear [top,b,e]

lemma Room.sample_late (h : Room D q) (hD : D.Good)
    {s : ℝ} (hs : s ∈ Icc 0 0.1) (hst : s ≤ q 0) (hor : 1 < q 0 ∨ 0 < q 2)
    (hy : y ∈ ceiling.touch (land D q)) : y ∈ D.late s := by
  have e := h.1.phase hD
  obtain ⟨sp,_,or⟩ := sample hy
  refine ⟨h.sample_slab hy, ?_⟩
  rcases or with rfl|t
  · rw [e]; exact SlabAPI.mono_label.monotoneOn (by rlinear [hs]) (by rlinear [h.1.1]) hst
  have ht : 1 < q 0 := hor.resolve_right (fun hv => t.1.not_ge (h.1.below hD hv).le)
  have p : 0.1 < D.phase (land D q) := by
    rw [e, show (0.1:ℝ) = label 1 by norm_num [label]]
    exact SlabAPI.mono_label (by rlinear) (by rlinear [ht]) ht
  have lo : label s ≤ 0.02 :=
    (SlabAPI.mono_label.monotoneOn (by rlinear [hs]) (by rlinear) hs.2).trans (by norm_num [label])
  have r : R y = R (land D q) := by rw [R,sp,R]
  unfold Deck.phase Deck.T at p ⊢
  rw [r]
  have l := hD.geometry.lapse (R (land D q))
  have pos : 0 < D.lapse (R (land D q)) := by rlinear [l]
  karith [pos*t.2,pos*h.2.1.2,l.2,p,lo]

lemma jet_listen {b : Budget} {n : ℕ} {A : Hy ℝ} {f : Hy Form} {p : Hy (V 4)}
    (h : Here q) (hD : D.Good) (hp : p ≈≫ q) (hf : JetAt b n A f (land D p)) :
    JetAt b n A (listen D f) p := by
  have cd := h.land_cd hD
  have l : JetAt b n 1 (land D) p := .of_near (cd.of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))) hp
  have r : JetAt b n 1 (fun y => (scale D y ^ 2)⁻¹) p :=
    .of_near ((((h.scale_cd hD).pow 2).inv (pow_ne_zero _ (h.scale_pos hD).ne')).of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))) hp
  have j : JetAt b n 1 (jacmat (land D)) p :=
    .of_near ((cd.jacmat (by decide : ∞ + 1 ≤ (∞ : ℕ∞ω))).of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))) hp
  unfold listen
  simpa only [one_mul] using! r.smul (jet_pull (l.comp_left hf (.const _)) j) (.const _)

omit [SlabAPI] in
lemma listen_sub (g f : Form) : listen D (g-f) = listen D g - listen D f := by
  funext p; simp [listen,sub_pull,smul_sub]

omit [SlabAPI] in
lemma near_tx {u : Hy ℝ} {t : ℝ} {x : Hy (V 3)} {y : V 3}
    (hu : u ≈≫ t) (hx : x ≈≫ y) : tx u x ≈≫ tx t y :=
  (scan_in (n:=0) hu hx).near

structure Swell (D : Deck) (b : Hy Pattern) (J : Hy ℝ) : Prop where
  good : D.Good
  mild : Ev (MildSwell D b J)
  small : b.U ≺ 1

def mainsail (D : Deck) (b : Pattern) := mast D (cloth b.W)

lemma cd_pattern [Seeley.Theory] (hD : D.Good) {b : Pattern} (hb : b.Basic D) (h : Room D q) :
    ContDiffAt ℝ ∞ (mainsail D b) q :=
  h.cd_mast hD fun _ hx => CEFE.cd_rawmetric
    ((hb.solves.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds.cd)

namespace Swell

variable {b : Hy Pattern} {J : Hy ℝ} (h : Swell D b J) {u : Hy ℝ} {t z : ℝ}
include h

omit [SlabAPI] in
lemma sea : Sea b.rect b.U b.eps J :=
  ⟨h.mild.mono fun h => h.mild,h.mild.mono fun h => h.wake,h.small⟩

lemma hears_early (hu : Stop (launch b.U) (6*b.U) u) :
    Hears (mainsail D b) b.rect u := by
  intro x hx
  obtain ⟨z,hx⟩ := hx
  have n := near_tx (h.sea.edge_time hu) hx
  filter_upwards [h.mild,n.open (isOpen_cabin h.good) (ring_cabin h.good z),hu]
    with _ m c t
  exact (Cabin.pattern c h.good m.basic (show u ≤ _ by unfold launch at t; rlinear (expand := [Set.uIcc]) [t,m.mild.pos])).1

section

variable (hu : Stop (6*b.U) uEnd u) (hn : u ≈≫ t)
include hu hn

omit [SlabAPI] in
lemma interval : t ∈ Icc 0 uEnd := by
  apply hn.closed isClosed_Icc
  filter_upwards [hu,h.sea.limits,h.sea.pos]
  intro i; unfold uEnd; rlinear (expand := [Set.uIcc])

lemma ref_room (z : ℝ) : Room D (axis t z (Ref.v t)) := by
  have m := (ref_box 0 z (h.interval hu hn)).room h.good
  simpa [site,Ref.ray,axial,axis] using! m

variable {x : Hy (V 3)} (hx : x ≈≫ vec3 z (Ref.v t) 0)
include hx

lemma rooms : Ev (Room D (tx u x)) :=
  (near_tx hn hx).open (isOpen_room h.good) (h.ref_room hu hn z)

lemma sample_late : Ev (ceiling.touch (land D (tx u x)) ⊆ D.late (5.5*b.U)) := by
  have d : Ev (1 < u ∨ 0 < tx u x 2) := by
    rcases lt_or_ge 1 t with ht|ht
    · exact (hn.ev (lt_mem_nhds ht)).mono fun h => .inl h
    · have p : 0 < Ref.v t := mul_pos (by unfold Ref.n; rlinear [ht]) (inv_pos.mpr (Ref.Dpos t))
      have e : tx u x 2 ≈≫ Ref.v t := (near_tx hn hx).apply 2
      exact (e.ev (lt_mem_nhds p)).mono fun h => .inr h
  filter_upwards [h.rooms hu hn hx,h.sea.limits,h.sea.pos,hu,d] with _ r l p t o
  exact fun _ => r.sample_late h.good (by rlinear [l,p])
    (show _ ≤ u by rlinear (expand := [uEnd,uIcc]) [l,p,t]) o

lemma clear_metric [Seeley.Theory] :
    JetAt .base 2 (b.eps^(2.07:ℝ)) (mainsail D b - model 0 0) (tx u x) := by
  have r := h.ref_room hu hn z
  have n := near_tx hn hx
  have nl := n.map_nhds (r.1.land_cd h.good).continuousAt
  have c : JetAt .base 2 (b.eps^(2.07:ℝ)) (cover D (cloth b.W) - D.flat) (land D (tx u x)) := by
    unfold cover
    simp only [add_sub_cancel_left]
    exact ceiling.jetAt_extend nl fun _ hy =>
      hears ((h.mild.and ((h.sample_late hu hn hx).and hy)).mono fun e =>
        (e.1.late _ (e.2.1 e.2.2)).1)
  refine (jet_listen r.1 h.good n c).congr ?_
  filter_upwards [h.rooms hu hn hx] with _ m
  filter_upwards [isOpen_here.mem_nhds m.1] with p hp
  rw [listen_sub,Pi.sub_apply,Pi.sub_apply,Here.listen_flat hp h.good,mainsail,mast]

lemma clear_rim (ht : Ev (land D (tx u x) 0 ≤ 0.25)) :
    JetAt .base 2 (b.eps^(2.07:ℝ)) (rim b.W - D.defining) (land D (tx u x)) := by
  apply hears
  filter_upwards [h.mild,h.sample_late hu hn hx,ht] with _ m s t
  exact (m.late _ (s (by rw [ceiling.touch_eq t]; rfl))).2

end

lemma weather [Seeley.Theory] :
    Weather (mainsail D b) (read b.rect) b.U b.eps J := by
  refine h.sea.weather (fun _ => h.hears_early) ?_
  intro u t hu hn
  refine ⟨hn,.of_forall (by intros; rlinear),?_,by ugrow [h.sea.eps,h.sea.small_e],?_⟩
  · exact tendsto_const_nhds
  intro x z hx
  refine ⟨(h.mild.and (h.rooms hu hn hx)).mono (fun h' =>
    cd_pattern h.good h'.1.basic h'.2),?_⟩
  exact Budget.bound_base.mp (charge (scan_in hn hx) (h.clear_metric hu hn hx)).bound

end Swell

omit [SlabAPI] in
lemma perturb {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Hy E} {y : E}
    {n : ℕ} {R : Hy ℝ} {g f : Hy (E → F)} {f₀ : E → F}
    (hf : NearJet n f f₀ x y) (d : JetAt .base n R (g - f) x) (s : R ≺ 1) :
    NearJet n g f₀ x y := by
  refine hf.trans ((d.cd.and hf.cd).mono fun h => ?_) (near_zero_iff.mpr ?_)
  · exact sub_add_cancel g f ▸ h.1.add h.2
  · ugrow [Budget.bound_base.mp d.bound,s]

def Safe (D : Deck) (q : V 4) (G : Mat 4 4) (v w : V 4) (Ω : V 4 → ℝ) :=
  land D q 0 ≤ 0.25 → Ω (land D q) = 0 →
    minorAt G v w (scriCov D Ω q) ≠ 0

omit [SlabAPI] in
lemma safe_loop (G : Mat 4 4) (v w : V 4) (Ω : V 4 → ℝ) (k : ℤ) :
    Safe D (q + loop k) G v w Ω ↔ Safe D q G v w Ω := by
  simp [Safe,scriCov,period_jac (land_period D k) q,land_period D k q]

lemma safe_transfer (hD : D.Good)
    {Q v w : Hy (V 4)} {v₀ w₀ : V 4} {G : Hy (Mat 4 4)} {G₀ : Mat 4 4}
    {Ω : Hy (V 4 → ℝ)} {Ω₀ : V 4 → ℝ}
    (hq : Here q) (hn : Q ≈≫ q) (hg : G ≈≫ G₀) (hv : v ≈≫ v₀) (hw : w ≈≫ w₀)
    (hΩ : Ev (land D Q 0 ≤ 0.25) → NearJet 1 Ω Ω₀ (land D Q) (land D q))
    (s : Safe D q G₀ v₀ w₀ Ω₀) :
    Ev (Safe D Q G v w Ω) := by
  refine ev_imp.mpr fun top => ev_imp.mpr fun z => ?_
  have cd := hq.land_cd hD
  have k := hΩ top
  have d : cov Ω (land D Q) ≈≫ cov Ω₀ (land D q) :=
    tendsto_pi_nhds.mpr fun i => (k.pd i (by decide : 0+1 ≤ 1)).near
  have r : scriCov D Ω Q ≈≫ scriCov D Ω₀ q := by
    have j := hn.map_nhds (cd.jacmat (by decide : 0 + 1 ≤ (∞:ℕ∞ω))).continuousAt
    exact (j.prodMk d).map_nhds (f:=fun p => p.1ᵀ *ᵥ p.2) (by fun_prop)
  have m := s (((hn.map_nhds cd.continuousAt).apply 0).closed isClosed_Iic top)
    ((k.near.congr z).unique (Near.const _))
  exact (((hg.prodMk hv).prodMk (hw.prodMk r)).map_nhds
    (f:=fun x => minorAt x.1.1 x.1.2 x.2.1 x.2.2) (by unfold minorAt triple; fun_prop)).ev (eventually_ne_nhds m)

lemma safe_box {σ u z : ℝ} (hD : D.Good) (hs : σ^2 = 1)
    (hb : Here (site (u,Ref.ray σ z u))) :
    Safe D (site (u,Ref.ray σ z u)) (model 0 0 (site (u,Ref.ray σ z u)))
      (velocity (model 0 0) (u,Ref.ray σ z u)) (vec4 0 1 0 0) D.defining := by
  unfold Ref.ray at *
  exact fun _ => scri_minor hD hs (Ref.Ppos u) hb

lemma Swell.late_rim {b : Hy Pattern} {J : Hy ℝ} (h : Swell D b J)
    {σ t z : ℝ} {u : Hy ℝ} {x : Hy State}
    (hu : Stop (6*b.U) uEnd u) (hn : u ≈≫ t) (hx : x ≈≫ Ref.ray σ z t)
    (ht : Ev (land D (site (u,x)) 0 ≤ 0.25)) :
    NearJet 1 (rim b.W) D.defining (land D (site (u,x))) (land D (site (t,Ref.ray σ z t))) := by
  have r := (ref_box σ z (h.interval hu hn)).here
  unfold Ref.ray at *
  have n := (near_tx hn hx.fst).map_nhds (r.land_cd h.good).continuousAt
  have d := h.clear_rim hu hn (z:=z+σ*Ref.angle t) hx.fst ht
  exact (perturb (((h.good.geometry.cd_defining.contDiffAt).of_le (by decide)).nearJet n)
    d (by ugrow [h.sea.eps,h.sea.small_e])).of_le (by decide)

end

/-!
## Launching congruences and a real nondegeneracy certificate

Joint small-width/short-duration comparison on behalf of the real
pattern. Once `Beacon` is extracted, its width and duration are fixed
real numbers. Later we work with sails in perturbations of this
fixed smooth model.
-/

section

attribute [local irreducible] land head read listen model vector path spoke Ref.ray mast mainsail

def face (s : Bool) : ℝ := if s then 1 else -1

lemma face_sq (s : Bool) : face s ^ 2 = 1 := by cases s <;> norm_num [face]

lemma chamber_speed (s : Bool) : Chamber.speed s = face s * P₀⁻¹ := by
  have e : P₀ = 3 * √3 := by
    unfold P₀
    rw [show (27:ℝ) = 3^2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e, Chamber.speed,div_eq_mul_inv,face]

def post (u z : ℝ) : V 4 := vec4 u z 0 0

lemma post_loop (u z : ℝ) (k : ℤ) : post u (z + lap k) = post u z + loop k := by vring

/-- Launch labels at `a`:
the required optical phase is z=q₁, by a quadratic correction at
launch. The actual Hamilton evolution uses covectors with the
additional sign of the sheet. -/
def send (a σ c : ℝ) (q : V 4) : Param :=
  (q 0, vec3 (q 1+c*a-27*c*q 2-σ*50*((q 2)^2+(q 3)^2)) (1/3+q 2) (q 3),
    vec3 σ (σ*27*c+100*q 2) (100*q 3))

def shoot (σ c : ℝ) (q v : V 4) : State :=
  (vec3 (v 1-27*c*v 2-σ*100*(q 2*v 2+q 3*v 3)) (v 2) (v 3),
    vec3 0 (100*v 2) (100*v 3))

@[local fun_prop]
lemma vec3_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {f g h : E → ℝ} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (hh : ContDiff ℝ k h) : ContDiff ℝ k (fun x => vec3 (f x) (g x) (h x)) :=
  contDiff_pi.mpr fun i => by fin_cases i <;> simpa

lemma send_cd (a σ c : ℝ) : ContDiff ℝ ∞ (send a σ c) := by
  unfold send
  fun_prop

lemma send_deriv (a σ c : ℝ) (q v : V 4) :
    fderiv ℝ (send a σ c) q v = (v 0, shoot σ c q v) := by
  apply (test_deriv ((send_cd a σ c).differentiable (by decide) q) v).unique
  have d := deriv_elem (test_line q v)
  unfold send shoot
  refine (d 0).prodMk ((deriv_vec3 ?_ ((d 2).const_add _) (d 3)).prodMk
    (deriv_vec3 (hasDerivAt_const _ _) (((d 2).const_mul _).const_add _) ((d 3).const_mul _)))
  convert! ((((d 1).add_const (c*a)).sub ((d 2).const_mul (27*c))).sub
    ((((d 2).pow 2).add ((d 3).pow 2)).const_mul (σ*50))) using 1
  simp only [zero_smul,add_zero]
  ring

lemma shoot_taut (s : Bool) (a c : ℝ) (q v : V 4) :
    (send a (face s) c q).2.2 ⬝ᵥ (shoot (face s) c q v).1 = face s * v 1 := by
  simp only [dotProduct,Fin.sum_univ_three]
  vring_mod [face_sq s]

lemma send_post (a u z : ℝ) (s : Bool) :
    (send a (face s) (Chamber.speed s) (post u z)).2 =
      ring (z+Chamber.speed s*a) (face s) := by
  rw [chamber_speed,P₀_inv]
  vring_mod [face_sq s]

lemma send_loop (a σ c : ℝ) (q : V 4) (k : ℤ) :
    send a σ c (q+loop k) = send a σ c q + (0,hop k,0) := by vring

structure Sail where
  g : Form
  a : ℝ
  s : Bool
  c : ℝ

namespace Sail

def start (S : Sail) (q : V 4) : State := (send S.a (face S.s) S.c q).2
def run (S : Sail) (q : V 4) : State := path S.g S.a (S.start q) (q 0)
def aim (S : Sail) : V 4 → V 4 := hit S.g S.a ∘ send S.a (face S.s) S.c
def nav (S : Sail) (D : Deck) := land D ∘ S.aim
def dir (S : Sail) (q : V 4) := velocity S.g (q 0,S.run q)
def Flying (S : Sail) (q : V 4) := Flight S.g S.a (S.start q) (q 0)

lemma aim_time (S : Sail) (q : V 4) : S.aim q 0 = q 0 := rfl

lemma aim_site (S : Sail) (q : V 4) : S.aim q = site (q 0,S.run q) := by
  rw [run,path]; rfl

variable {S : Sail} {q : V 4} {D : Deck}

namespace Flying

variable (f : S.Flying q)
include f

lemma flight : Flight S.g S.a (S.start q) (q 0) := f

lemma cd : ContDiffAt ℝ ∞ S.aim q := f.flight.hit_cd.comp q (send_cd ..).contDiffAt

lemma jac (v : V 4) :
    fderiv ℝ S.aim q v =
      fderiv ℝ (hit S.g S.a) (q 0,S.start q) (v 0, shoot (face S.s) S.c q v) := by
  have e := (send_cd S.a (face S.s) S.c).differentiable (by decide) q
  rw [aim,fderiv_comp q f.flight.hit_diff e,ContinuousLinearMap.comp_apply,send_deriv]
  rfl

lemma space (v : V 4) (h : v 0 = 0) :
    fderiv ℝ S.aim q v = tx 0 (variation S.g S.a (S.start q) (shoot (face S.s) S.c q v) (q 0)).1 := by
  rw [f.jac,f.flight.linear_hit,h,zero_smul,zero_add,variation]

lemma time (v : V 4) : fderiv ℝ S.aim q v 0 = v 0 := by
  rw [f.jac,f.flight.linear_hit]
  simp [velocity]

omit f in
lemma dir_def : S.dir q = velocity S.g (reach S.g S.a (q 0,S.start q)) := by
  rw [Sail.dir,run,path,reach]

lemma pd : pd 0 S.aim q = S.dir q := by
  have e : shoot (face S.s) S.c q (Pi.single 0 1) = 0 := by vring
  rw [SmoothBranching.pd,f.jac,e,Pi.single_eq_same,f.flight.time,one_smul,dir_def]

lemma optical (sym : (S.g (S.aim q)).IsSymm) {v : V 4} (hv : v 1 = 0) :
    bil (S.g (S.aim q)) (S.dir q) (fderiv ℝ S.aim q v) = 0 := by
  rw [dir_def,f.jac]
  exact f.flight.orthogonal sym _ _ (by rw [start,shoot_taut,hv,mul_zero])

end Flying

/-- Speed in slab time. -/
def tempo (D : Deck) (p v : V 4) := fderiv ℝ (land D) p v 0

/-- Good interior of an optical sleeve. -/
structure Bright (D : Deck) (S : Sail) (q : V 4) : Prop where
  flying : S.Flying q
  room : Room D (S.aim q)
  det : (jacmat S.aim q).det ≠ 0
  points : 0 < pd 1 S.aim q 1
  speed : 0 < tempo D (S.aim q) (pd 0 S.aim q)

/-- Good center over a site. -/
structure Lamp (D : Deck) (U : ℝ) (Ω : V 4 → ℝ) (S : Sail) (q : V 4) : Prop
    extends Bright D S q where
  cabin : q 0 ≤ U → Cabin D (S.aim q)
  safe : Safe D (S.aim q) (S.g (S.aim q)) (pd 0 S.aim q) (pd 1 S.aim q) Ω
  above : q 0 = uEnd → 0.25 < land D (S.aim q) 0

section

variable (r : Repeats S.g)
include r

lemma aim_loop (k : ℤ) (q : V 4) : S.aim (q+loop k) = S.aim q + loop k := by
  simp only [aim,Function.comp_apply,send_loop,shift_hit (r.hop k),hop_loop]

lemma nav_period (D : Deck) (k : ℤ) : Function.Periodic (S.nav D) (loop k) := by
  intro q
  simp only [nav,Function.comp_apply,aim_loop r,land_period D k (S.aim q)]

lemma jac_loop (k : ℤ) : Function.Periodic (jacmat S.aim) (loop k) := by
  intro q
  simp [jacmat,pd,equiv_fderiv (aim_loop r k) q]

lemma pd_loop (k : ℤ) (q : V 4) (i : Fin 4) : pd i S.aim (q+loop k) = pd i S.aim q := by
  simp [pd,equiv_fderiv (aim_loop r k) q]

lemma Flying.loop (f : S.Flying q) (k : ℤ) : S.Flying (q+loop k) := by
  rw [Flying,start,send_loop,Pi.add_apply,show Ray.loop k 0 = 0 by rfl,add_zero]
  exact f.flight.shift (r.hop k)

lemma Bright.loop (h : S.Bright D q) (k : ℤ) : S.Bright D (q+loop k) := by
  refine ⟨h.flying.loop r k, ?_, ?_, ?_, ?_⟩
  · simpa only [aim_loop r,room_loop] using h.room
  · rw [jac_loop r k q]; exact h.det
  · rw [pd_loop r]; exact h.points
  · rw [aim_loop r,pd_loop r,tempo,period_fderiv (land_period D k) (S.aim q)]
    exact h.speed

lemma Lamp.loop {U Ω} (h : S.Lamp D U Ω q) (k : ℤ) : S.Lamp D U Ω (q+loop k) := by
  have e : (q+Ray.loop k) 0 = q 0 := add_zero _
  refine ⟨h.toBright.loop r k, ?_, ?_, ?_⟩
  · rw [aim_loop r,cabin_loop,e]; exact h.cabin
  · rw [aim_loop r,r k (S.aim q),pd_loop r,pd_loop r,safe_loop]; exact h.safe
  · rw [aim_loop r,land_period D k (S.aim q),e]; exact h.above

end

end Sail

attribute [local irreducible] Sail.aim Sail.nav Sail.dir Sail.run

def course (a : ℝ) (g : Form) (s : Bool) : Sail := ⟨g,a,s,Chamber.speed s⟩

def ship (D : Deck) (b : Pattern) (s : Bool) : Sail :=
  course (launch b.U) (mainsail D b) s

lemma course_spoke (a : ℝ) (g : Form) (s : Bool) (u z : ℝ) :
    (course a g s).run (post u z) = spoke g a (face s) (z+Chamber.speed s*a) u := by
  rw [Sail.run,Sail.start,course]
  simp only [send_post,spoke]
  rfl

lemma course_fly (a : ℝ) (g : Form) (s : Bool) (u z : ℝ) :
    (course a g s).Flying (post u z) ↔ Flight g a (ring (z+Chamber.speed s*a) (face s)) u := by
  simp [course,Sail.Flying,Sail.start,send_post]
  rfl

def span (U : ℝ) := Icc (launch U) uEnd

def Faces (S T : Sail) (q p : V 4) :=
  bil (S.g (S.aim q)) (pd 0 S.aim q) (pd 0 T.aim p) ≠ 0

/-- Nondegeneracy and early controls required on the real pattern. -/
structure Beacon (D : Deck) (b : Pattern) : Prop where
  good : D.Good
  basic : b.Basic D
  wake : Wake b.U b.rect
  small : b.U ∈ Ioo 0 0.001
  rule : WindRule b.U
  band : EarlyBand b.U b.U b.rect
  cabin (u z : ℝ) : u ∈ Icc (launch b.U) 0 → Cabin D (axis u z (1/3))
  lights (s u z) : u ∈ span b.U → (ship D b s).Lamp D b.U (rim b.W) (post u z)
  apart (u z w) : u ∈ span b.U → b.U/2 ≤ u →
    (ship D b true).aim (post u z) 2 < (ship D b false).aim (post u w) 2
  faces (s s' u z w) : s ≠ s' → u ∈ Icc (launch b.U) b.U →
    Faces (ship D b s) (ship D b s') (post u z) (post u w)

lemma mainsail_repeats (D : Deck) (b : Pattern) : Repeats (mainsail D b) := by
  rw [mainsail]; exact repeats _ _

lemma ship_repeats (D : Deck) (b : Pattern) (s : Bool) : Repeats (ship D b s).g :=
  mainsail_repeats _ _

lemma faces_loop {S T : Sail} (r : Repeats S.g) (r' : Repeats T.g) (q p : V 4) (k l : ℤ) :
    Faces S T (q+loop k) (p+loop l) ↔ Faces S T q p := by
  simp [Faces,Sail.aim_loop r,r k (S.aim q),Sail.pd_loop r,Sail.pd_loop r']

lemma loop_neg (k : ℤ) : loop (-k) = -loop k := by
  rw [loop,loop,Int.cast_neg]
  vring

lemma lamp_iff {D : Deck} {S : Sail} {U : ℝ} {Ω : V 4 → ℝ}
    (r : Repeats S.g) (q : V 4) (k : ℤ) :
    S.Lamp D U Ω (q+loop k) ↔ S.Lamp D U Ω q :=
  ⟨fun h => by simpa [loop_neg] using h.loop r (-k), fun h => h.loop r k⟩

lemma det_test {M : Hy (Mat 4 4)}
    (h : ∀ (v : Hy (V 4)) (p : V 4), v ≈≫ p → Ev (M *ᵥ v = 0) → p = 0) :
    Ev (M.det ≠ 0) := by
  rw [ev_not]; intro e
  have d : Ev (∃ v ∈ Metric.sphere (0 : V 4) 1, M *ᵥ v = 0) := by
    filter_upwards [e] with _ e
    obtain ⟨v,n,w⟩ := exists_mulVec_eq_zero_iff.mpr e
    refine ⟨‖v‖⁻¹ • v,?_,by rw [mulVec_smul,w,smul_zero]⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr n)]
  obtain ⟨v,hv⟩ := ev_exists.mp d
  obtain ⟨p,hp,n⟩ := (isCompact_sphere _ _).exists_near (hv.mono fun h => h.1)
  simp [h v p n (hv.mono fun h => h.2)] at hp

lemma near_post {u z : Hy ℝ} {t w : ℝ} (hu : u ≈≫ t) (hz : z ≈≫ w) :
    post u z ≈≫ post t w :=
  tendsto_pi_nhds.mpr fun i => by fin_cases i; exact hu; exact hz; exact Near.const 0; exact Near.const 0

lemma cd_shoot (σ c : ℝ) : ContDiff ℝ ∞ (fun p : V 4 × V 4 => shoot σ c p.1 p.2) := by
  unfold shoot; fun_prop

lemma near_ring {z : Hy ℝ} {w : ℝ} (hz : z ≈≫ w) (σ : ℝ) : ring z σ ≈≫ ring w σ :=
  axial_lim (q:= (1/3,P₀)) hz σ (Near.const _)

lemma shoot_zero {σ c : ℝ} {q v : V 4} (e : shoot σ c q v = 0) (hv : v 0 = 0) : v = 0 := by
  have a : v 2 = 0 := congrArg (fun x : State => x.1 1) e
  have b : v 3 = 0 := congrArg (fun x : State => x.1 2) e
  have d : v 1 = 0 := by simpa [shoot,a,b] using congrArg (fun x : State => x.1 0) e
  funext i; fin_cases i; exact hv; exact d; exact a; exact b

variable {D : Deck} {b : Hy Pattern} {J u z : Hy ℝ} {t w : ℝ}

local macro "tide" "[" hs:term,* "]" : tactic =>
  `(tactic| (filter_upwards [$hs,*]; intro; rlinear (expand := [uIcc,span,launch,a₁,b₂,uEnd])))

structure Center (D : Deck) (b : Hy Pattern) (J u z : Hy ℝ) (t w : ℝ) : Prop
    extends Swell D b J where
  time : Ev (u ∈ span b.U)
  clock : u ≈≫ t
  longitude : z ≈≫ w

namespace Center

variable (h : Center D b J u z t w)
include h

lemma stop : Stop (launch b.U) uEnd u := by tide [h.time]

lemma start : launch b.U ≈≫ 0 := near_zero_iff.mpr (by unfold launch; ugrow [h.small])

lemma period : t ∈ Icc 0 uEnd :=
  ⟨h.start.le h.clock (h.time.mono fun h => h.1),h.clock.le (Near.const _) (h.time.mono fun h => h.2)⟩

lemma early (e : Ev (u ≤ 6*b.U)) : t = 0 :=
  h.clock.unique (h.sea.edge_time (by tide [e,h.time]))

variable (s : Bool)
local notation "P" => post u z
local notation "S" => ship D b s
local notation "X" => Sail.run (ship D b s) (post u z)
local notation "Y" => Ref.ray (face s) w t
local notation "Q" => site (t,Y)

lemma box : Box Q := ref_box _ _ h.period

variable [SlabAPI] [Seeley.Theory]

lemma ground : Ground (mainsail D b) (launch b.U) ((S).start P) (b₂ b.U b.eps) (face s) w := by
  apply h.weather.ground (face_sq s)
  simp only [ship,course,Sail.start,send_post]
  exact near_ring (by simpa using h.longitude.add ((Near.const (Chamber.speed s)).mul h.start)) _

lemma flying : Ev ((S).Flying P) := ((h.ground s).trip.first h.stop).ev

lemma state : X ≈≫ Y := by
  unfold Sail.run
  exact (h.ground s).near h.stop h.clock

lemma aim : (S).aim P ≈≫ Q := by
  simp only [Sail.aim_site]
  exact near_tx h.clock (h.state s).fst

lemma cabin (e : Ev (u ≤ 6*b.U)) : Ev (Cabin D ((S).aim P)) :=
  (h.aim s).open (isOpen_cabin h.good) (by rw [h.early e,Ref.ini]; exact ring_cabin h.good w)

lemma jac {v : Hy (V 4)} {p : V 4} (hv : v ≈≫ p) (vz : Ev (v 0 = 0)) :
    fderiv ℝ (S).aim P v ≈≫ tx 0
      (Ref.jac (face s) (shoot (face s) (Chamber.speed s) (post t w) p) t).1 := by
  have n := ((near_post h.clock h.longitude).prodMk hv).map_nhds
    (cd_shoot (face s) (Chamber.speed s)).continuous.continuousAt
  refine (near_tx (Near.const 0) ((h.ground s).jac h.stop h.clock n rfl).fst).congr ?_
  filter_upwards [h.flying s,vz] with _ f z
  exact (f.space _ z).symm

lemma det : Ev ((jacmat (S).aim P).det ≠ 0) := by
  refine det_test fun v p n e => ?_
  simp only [jacmat_mulVec] at e
  have vz : Ev (v 0 = 0) := by
    filter_upwards [h.flying s,e] with _ f e
    rw [← f.time v,e]; rfl
  have eq := ((h.jac s n vz).congr e).unique (Near.const _)
  have d : (Ref.jac (face s) (shoot (face s) (Chamber.speed s) (post t w) p) t).1 = 0 := by
    simpa using congrArg sp eq
  exact shoot_zero (Ref.projects h.period (by rfl) d) (((n.apply 0).congr vz).unique (Near.const _))

lemma points : pd 1 (S).aim P ≈≫ vec4 0 1 0 0 := by
  have a := h.jac s (Near.const (Pi.single 1 1)) (.of_forall (by intros; rfl))
  rw [show shoot (face s) (Chamber.speed s) (post t w) (Pi.single 1 1) =
    axial 1 0 (0,0) by vring, Ref.longitude,show tx 0 (axial 1 0 (0,0)).1 = vec4 0 1 0 0 by change @Eq (V 4) _ _; vring] at a
  exact a

lemma test :
    ∃ m ∈ Icc (0:ℝ) 1, (t = 0 ∨ m = 0) ∧ Test (mainsail D b) u X (model m 0) t Y := by
  unfold Sail.run
  exact (h.ground s).check h.stop h.clock

omit h [SlabAPI] [Seeley.Theory] in
lemma metric {m : ℝ} (d : Test (mainsail D b) u X (model m 0) t Y) :
    (S).g ((S).aim P) ≈≫ model m 0 Q := by
  simp only [Sail.aim_site]; exact d.form

lemma dir {m : ℝ} (d : Test (mainsail D b) u X (model m 0) t Y) :
    pd 0 (S).aim P ≈≫ velocity (model m 0) (t,Y) := by
  refine (near_tx (Near.const 1) d.vec.fst).congr ((h.flying s).mono fun f => ?_)
  rw [f.pd,Sail.dir,velocity]
  rfl

lemma tempo : Ev (0 < Sail.tempo D ((S).aim P) (pd 0 (S).aim P)) := by
  obtain ⟨m,hm,e,d⟩ := h.test s
  have cd := (h.box s).here.land_cd h.good
  have j := (h.aim s).map_nhds (cd.fderiv_right (by decide : 0+1 ≤ (∞:ℕ∞ω))).continuousAt
  refine ((j.clm_apply (h.dir s d)).apply 0).ev (lt_mem_nhds ?_)
  rcases e with rfl|rfl
  · rw [Ref.ini]; exact pulse_rate h.good (face_sq s) _ hm.1
  · exact ref_rate h.good (face_sq s) _ h.period

lemma safe :
    Ev (Safe D ((S).aim P) ((S).g ((S).aim P)) (pd 0 (S).aim P) (pd 1 (S).aim P) (rim b.W)) := by
  rcases ev_or.mp (show Ev (u ≤ 6*b.U ∨ 6*b.U ≤ u) from .of_forall (le_total ..)) with e|e
  · filter_upwards [e,h.cabin s e,h.mild] with _ e c m _ zero
    exact ((c.pattern h.good m.basic (by rw [Sail.aim_time]; exact e)).2.ne' zero).elim
  · have l : Stop (b₂ b.U b.eps) uEnd u := by tide [e,h.time,h.sea.limits]
    have d := (h.ground s).late l h.clock (h.state s)
    refine safe_transfer h.good (h.box s).here (h.aim s) (metric s d) (h.dir s d) (h.points s)
      ?_ (safe_box h.good (face_sq s) (h.box s).here)
    simp only [Sail.aim_site]
    exact h.late_rim (u:=u) (by tide [e,h.time]) h.clock (h.state s)

lemma lamp : Ev ((S).Lamp D b.U (rim b.W) P) := by
  have cabin : Ev (u ≤ b.U → Cabin D ((S).aim P)) :=
    ev_imp.mpr fun e => h.cabin s (by tide [e,h.sea.pos])
  have endpt : Ev (u = uEnd → 0.25 < land D ((S).aim P) 0) := by
    refine ev_imp.mpr fun e => ?_
    have ht := (h.clock.congr e).unique (Near.const _)
    have c := (h.aim s).map_nhds ((h.box s).here.land_cd h.good).continuousAt
    exact (c.apply 0).ev (lt_mem_nhds (by rw [ht]; exact ref_above h.good ..))
  filter_upwards [h.flying s,(h.aim s).open (isOpen_room h.good) ((h.box s).room h.good),
    h.det s,((h.points s).apply 1).ev (lt_mem_nhds (show (0:ℝ)<1 by norm_num)),h.tempo s,
    cabin,h.safe s,endpt] with _ f r d p t c a e
  exact ⟨⟨f,r,d,p,t⟩,c,a,e⟩

lemma pre_test (e : Ev (u ≤ b.U)) :
    Test (mainsail D b) u X (model 1 0) t Y := by
  have n := h.state s
  rw [h.early (by tide [e,h.sea.pos]), Ref.ini] at n ⊢
  exact h.weather.pre.halo (by tide [e,h.time,h.sea.limits]) _ _ n

end Center

lemma near_bil {G : Hy (Mat 4 4)} {G₀ : Mat 4 4} {v p : Hy (V 4)} {v₀ p₀ : V 4}
    (hg : G ≈≫ G₀) (hv : v ≈≫ v₀) (hp : p ≈≫ p₀) :
    bil G v p ≈≫ bil G₀ v₀ p₀ :=
  ((hg.prodMk hv).prodMk hp).map_nhds (f:=fun x => bil x.1.1 x.1.2 x.2)
    (continuous_fst.fst.bil continuous_fst.snd continuous_snd).continuousAt

lemma ring_faces {s s' : Bool} (hs : s ≠ s') (z w : ℝ) :
    bil (model 1 0 (site (0, Ref.ray (face s) z 0)))
      (velocity (model 1 0) (0, Ref.ray (face s) z 0))
      (velocity (model 1 0) (0, Ref.ray (face s') w 0)) ≠ 0 := by
  refine ne_of_eq_of_ne (b:=(-2/27)) ?_ (by norm_num)
  rw [Ref.ini,Ref.ini,velocity,velocity,ring_vector (face_sq s),ring_vector (face_sq s'),model,
    show (site (0, ring z (face s))) 3 = 0 by rfl,Real.cos_zero,bil,expand_mv,P₀_inv]
  simp only [dotProduct,Fin.sum_univ_four]
  have e : face s * face s' = -1 := by cases s <;> cases s' <;> first | contradiction | norm_num [face]
  change @Eq ℝ _ _
  vring_mod [e,P₀_sq]

namespace Swell

variable (h : Swell D b J)
include h

lemma center (hu : Ev (u ∈ span b.U)) (z : Hy ℝ) :
    ∃ (k : Hy ℤ) (t w : ℝ), Center D b J u (z+lap k) t w := by
  have p : Stop (launch b.U) uEnd u := by tide [hu]
  obtain ⟨t,_,n⟩ := shadowStop (h.sea.edge_time stop_left) (Near.const _) p
  obtain ⟨k,hk⟩ := lap_wrap z
  obtain ⟨w,nw⟩ := limit hk
  exact ⟨k,t,w,h,hu,n,nw⟩

variable [SlabAPI]

lemma cabins : Ev (∀ u z, u ∈ Icc (launch b.U) 0 → Cabin D (axis u z (1/3))) := by
  refine ev_forall.mpr fun u => ev_forall.mpr fun z => ev_imp.mpr fun ht => ?_
  have n := h.sea.edge_time (u:=u) (by tide [ht,h.sea.pos])
  obtain ⟨k,t,w,c⟩ := h.center (u:=u) (by tide [ht]) z
  have p : axis u (z+lap k) (1/3) ≈≫ axis 0 w (1/3) :=
    near_tx n (near_ring c.longitude 0).fst
  filter_upwards [p.open (isOpen_cabin h.good) (ring_cabin h.good w)] with _ a
  apply (cabin_loop _ k).mp
  rwa [show axis u z (1/3) + loop k = axis u (z+lap k) (1/3) by vring]

variable [Seeley.Theory]

lemma lights : Ev (∀ s u z, u ∈ span b.U →
    (ship D b s).Lamp D b.U (rim b.W) (post u z)) := by
  refine eventually_all.mpr fun s => ev_forall.mpr fun u => ev_forall.mpr fun z =>
    ev_imp.mpr fun ht => ?_
  obtain ⟨_,_,_,c⟩ := h.center ht z
  filter_upwards [c.lamp s] with _ a
  rwa [post_loop,lamp_iff (ship_repeats D b s)] at a

lemma faces : Ev (∀ s s' u z w, s ≠ s' → u ∈ Icc (launch b.U) b.U →
    Faces (ship D b s) (ship D b s') (post u z) (post u w)) := by
  refine eventually_all.mpr fun s => eventually_all.mpr fun s' =>
    ev_forall.mpr fun u => ev_forall.mpr fun z => ev_forall.mpr fun w =>
    ev_imp.mpr fun hs => ev_imp.mpr fun ht => ?_
  have hu : Ev (u ∈ span b.U) := by tide [ht,h.sea.limits]
  have e : Ev (u ≤ b.U) := by tide [ht]
  have e' : Ev (u ≤ 6*b.U) := by tide [ht,h.sea.pos]
  obtain ⟨k,t,z₀,c⟩ := h.center hu z
  obtain ⟨l,t',w₀,d⟩ := h.center hu w
  obtain rfl := c.early e'
  obtain rfl := d.early e'
  have p := c.pre_test s e
  have n := near_bil (Center.metric s p) (c.dir s p) (d.dir s' (d.pre_test s' e))
  filter_upwards [n.ev (eventually_ne_nhds (ring_faces hs.exists.choose_spec z₀ w₀))] with _ a
  apply (faces_loop (ship_repeats D b s) (ship_repeats D b s') _ _ k l).mp
  rw [← post_loop, ← post_loop]; exact a

lemma apart : Ev (∀ u z w, u ∈ span b.U → b.U/2 ≤ u →
    (ship D b true).aim (post u z) 2 < (ship D b false).aim (post u w) 2) := by
  refine ev_forall.mpr fun u => ev_forall.mpr fun z => ev_forall.mpr fun w =>
    ev_imp.mpr fun ht => ev_imp.mpr fun hu => ?_
  obtain ⟨k,_,_,c⟩ := h.center ht z
  obtain ⟨l,_,_,d⟩ := h.center ht w
  have a := h.weather.separation
    (scalar (c.longitude.add ((Near.const (Chamber.speed true)).mul c.start)))
    (scalar (d.longitude.add ((Near.const (Chamber.speed false)).mul d.start))) c.stop hu
  filter_upwards [a] with _ p
  have e : (ship D b true).aim (post u (z+lap k)) 2 <
      (ship D b false).aim (post u (w+lap l)) 2 := by
    rw [Sail.aim_site,Sail.aim_site,ship,ship,course_spoke,course_spoke]
    exact sub_pos.mp p
  rw [post_loop,post_loop,Sail.aim_loop (ship_repeats D b true),
    Sail.aim_loop (ship_repeats D b false)] at e
  simpa [loop] using e

lemma beacon : Ev (Beacon D b) := by
  filter_upwards [h.mild,h.sea.limits,wind_rule h.sea.pos h.small,
    h.cabins,h.lights,h.apart,h.faces] with _ m l r c g a f
  exact ⟨h.good,m.basic,m.wake,⟨m.mild.pos,l.2.2⟩,r,
    fun _ hz ht => m.mild.early _ hz (by unfold a₁; rlinear [l,ht,m.mild.pos]),
    c,g,a,f⟩

end Swell

variable [SlabAPI] [Seeley.Theory]

/-- Return to standard widths U: under the full hypotheses in the
small-epsilon ultra, the real certificate holds eventually. -/
theorem beacon [RigAPI] (hD : D.Good) :
    ∀ᶠ U in 𝓝[>] (0:ℝ), ∀ {b : Hy Pattern},
      Shroud D b → (b.eps ≺ 1) →
      Ev (b.U = U ∧ Wake U b.rect) →
      Motion U b.eps b.rect →
      Ev (Beacon D b) := by
  have e : ∀ᶠ U in 𝓝[>] (0:ℝ), ∀ (b : Pattern) (J : ℝ),
      b.U = U → MildSwell D b J → Beacon D b := by
    refine eventually_iff_near.mpr fun U n =>
      ev_forall.mpr fun b => ev_forall.mpr fun J =>
        ev_imp.mpr fun e => ev_imp.mpr fun m => ?_
    exact Swell.beacon ⟨hD,m,near_zero_iff.mp
      ((n.mono nhdsWithin_le_nhds).congr (e.mono fun h => h.symm))⟩
  filter_upwards [e,self_mem_nhdsWithin] with U p hu b s ht w m
  filter_upwards [w,mildSwell hD hu s ht w m] with _ w k
  exact p _ _ w.1 k.choose_spec

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray
