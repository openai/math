module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ExtensionWeather
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWard
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBConvert
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Archway

open scoped Names

open_stabilization_methods

/-!
# Through the overlap

Switching on a closed collar, exact coupling, and the passage to a lifted
equation. This also gives high-order persistence of transfer solutions.

One issue is how to specify a target for the equation in E even without
solving the I equation. Adapting Ha4, ask for matching switched values,
and a tapered copy of the switched residual. There are no sensors or
actuators in the overlap, so the copy is literal. A lift through the extended
inflow region then gives a wave problem with a prescribed inner part,
suited to the general Reactor theorem. We formalize both the
correspondence of solutions and what happens in the case of a vanishing
I residual.

* Locality (on the *closed* collar), radial uniqueness and covariance
  give exact coupling (`mkCoupling`).
* `Lock`: smooth version of switching near given data, with a global
  pad (`Lock.pad`) matching the switched field on the lip.
* `goal`, `gap`, `Passage`: lifted problem using the pad.
* `dress` and `project`: moving between original and lifted problems.
* `high`: recovery of high orders on E from high orders across it, via
  persistence for the lifted problem.

Here `lip` is through depth 0.133. It is important that the taper runs
out strictly before this. We ask to match through 0.130; the taper is
still one through there.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Ha

open _root_.Set _root_.Filter Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Gear SmoothBranching.Gear Branching.Ultra SmoothBranching.Ultra Reactor
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped FastGround

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
local notation "Xi" => Slots ℝ

attribute [local irreducible] Nat.sub

variable {θ : Turf} {P r : ℝ} {γ k : ℕ} {e : Setup} {ξ : Xi} {u : U}

open SmoothBranching.World (switchF switchF_add switchF_tx contDiff_switchF continuous_switchF)

variable {x : V 3} {z : V 4} {v du dv : U}

theorem lip_compact : IsCompact lip := isCompact_ke _

theorem lip_radius (h : x ∈ lip) : radF x ∈ Icc 0.123 0.133 := h

theorem lip_ke (hr : Radius r) : lip ⊆ ke r := fun _ h => by rail [lip_radius h, hr]

theorem rim_lip (h : Rim (radF x)) : x ∈ lip := by unfold lip; rail [h]

/-! ## A smooth representative for switching near the given data -/

local notation "Y" => V 3 × G

private def mat (y : Y) := switchMat (tx 0 y.1) y.2
private def port (y : Y) := pass (tx 0 y.1) y.2

private theorem mat_cd : ContDiff ℝ ∞ mat :=
  switchMat_cd.comp ((contDiff_const.tx contDiff_fst).prodMk contDiff_snd)

open _root_.Matrix in
private theorem symm (y : Y) : (mat y).IsSymm := by
  apply IsSymm.smul
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    (Reduced.decode_sym _).eq, Matrix.mul_assoc]

private theorem mat_open : IsOpen {y | Sliced (mat y)} := by
  have h : {y | Sliced (mat y)} = mat ⁻¹' {g | Matrix.IsSymm g → Sliced g} :=
    Set.ext fun y => ⟨fun h _ => h, fun h => h (symm y)⟩
  rw [h]
  exact isOpen_sliced.preimage mat_cd.continuous

private theorem port_cd {y} (h : Sliced (mat y)) : ContDiffAt ℝ ∞ port y :=
  Reduced.encode_cd mat_cd.contDiffAt h
def trace (u : U) : Set (V 3 × G) :=
  {y | ∃ z, sp z ∈ lip ∧ (sp z, u.uncurry (switchF z)) = y}

theorem trace_mem (u : U) (h : sp z ∈ lip) : (sp z, u.uncurry (switchF z)) ∈ trace u :=
  ⟨z,h,rfl⟩

theorem trace_compact (c : Continuous u.uncurry) (hp : 0 < P) (p : Function.Periodic u P) :
    IsCompact (trace u) := by
  let f := fun t x => u.uncurry (switchF (tx t x))
  have d : Continuous (fun z : ℝ × V 3 => f z.1 z.2) :=
    (c.comp continuous_switchF).comp (continuous_fst.tx continuous_snd)
  have q : Function.Periodic f P := by
    intro t
    funext x
    simp only [f,switchF_tx,uncurry_tx,← sub_sub,p.sub_eq]
  convert ((isCompact_Icc (a := 0) (b := 0 + P)).prod lip_compact).image
    (continuous_snd.prodMk d) using 1
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    have m : f (z 0) ∈ f '' Icc 0 (0+P) := q.image_Icc hp 0 ▸ mem_range_self _
    obtain ⟨t,h,e⟩ := m
    exact ⟨(t,sp z), ⟨h,hz⟩, Prod.ext rfl (by simpa [f,switchF] using congrFun e (sp z))⟩
  · rintro ⟨⟨t,x⟩,⟨_,h⟩,rfl⟩
    exact ⟨tx t x,by simpa,rfl⟩

structure Lock where
  op : Y → G
  zone : Set Y
  cd : ContDiff ℝ ∞ op
  garage : IsOpen zone
  sliced (z q) : (sp z, q) ∈ zone → Sliced (switchMat z q)
  through (z q) : (sp z, q) ∈ zone → op (sp z, q) = pass z q

def Lock.Covers (L : Lock) (u : U) := trace u ⊆ L.zone

theorem lock (h : Tunnel u) (k : IsCompact (trace u)) : ∃ L : Lock, L.Covers u := by
  let A := {y | Sliced (mat y)}
  have a : IsOpen A := mat_open
  have b : trace u ⊆ A := by
    rintro _ ⟨z,hz,rfl⟩
    change Sliced (switchMat (tx 0 (sp z)) _)
    rw [switchMat_congr (y := z) (by simp)]
    exact h.sliced z hz
  obtain ⟨f,c,_,one,zero⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    k.isClosed a.isClosed_compl (disjoint_compl_right.mono_left b)
  refine ⟨⟨f • port,A ∩ interior {y | f y = 1},?_,a.inter isOpen_interior,?_,?_⟩,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ A
    · exact c.contDiffAt.smul (port_cd hy)
    · apply (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq
      filter_upwards [zero.filter_mono (nhds_le_nhdsSet (show y ∈ Aᶜ from hy))] with x e
      simp [e]
  · intro z q hx
    rw [switchMat_congr (y := tx 0 (sp z)) (by simp)]
    exact hx.1
  · intro z q hx
    have e : f (sp z,q) = 1 := (interior_subset hx.2 :)
    rw [Pi.smul_apply',e,one_smul,pass_congr (y := tx 0 (sp z)) (by simp)]
    rfl
  · exact subset_inter b (subset_interior_iff_mem_nhdsSet.mpr one)

theorem across_lip (hp : 0 < P) (h : Tunnel u) (c : Continuous u.uncurry)
    (p : Function.Periodic u P) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ z : V 4, sp z ∈ lip →
      ∀ q q' : G, ‖q - u.uncurry (switchF z)‖ < ε →
        ‖q' - u.uncurry (switchF z)‖ < ε →
        ‖pass z q - pass z q'‖ ≤ C * ‖q - q'‖ := by
  have k := trace_compact c hp p
  obtain ⟨L,g⟩ := lock h k
  obtain ⟨ε,a,b⟩ := k.exists_cthickening_subset_open L.garage g
  obtain ⟨r,s⟩ := (k.cthickening (r := ε)).isBounded.subset_closedBall 0
  obtain ⟨C,d⟩ := L.cd.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall 0 r) (isCompact_closedBall ..)
  refine ⟨C,ε,a,fun z hz q q' l l' => ?_⟩
  have m : ∀ {q}, ‖q - u.uncurry (switchF z)‖ < ε → (sp z,q) ∈ Metric.cthickening ε (trace u) :=
    fun {_} t => Metric.mem_cthickening_of_dist_le _ _ _ _ (trace_mem u hz)
      (by simp [dist_eq_norm]; exact le_of_lt t)
  rw [← L.through _ _ (b (m l)),← L.through _ _ (b (m l'))]
  simpa [dist_eq_norm] using d.dist_le_mul _ (s (m l)) _ (s (m l'))

/-! ## Local switching -/

def BandCD (u : U) := ∀ z, sp z ∈ lip → ContDiffAt ℝ 2 u.uncurry z

theorem band (c : u.Class 2 univ) : BandCD u := fun _ _ => c.at trivial

theorem BandCD.same {s : Set (V 3)} (c : BandCD u) (d : BandCD v)
    (h : UniqueDiffOn ℝ s) (sub : s ⊆ lip) (e : ∀ t, EqOn (u t) (v t) s)
    (t) : EqOn (u.j2 t) (v.j2 t) s := by
  intro x hx
  rw [← uncurry_tx u.j2 t x, ← uncurry_tx v.j2 t x, uncurry_j2, uncurry_j2]
  exact same_j2 (uniqueDiffOn_tx uniqueDiffOn_univ h)
    (fun _ hz => c _ (sub hz.2)) (fun _ hz => d _ (sub hz.2)) (fun _ hz => e _ hz.2)
    (by simp [hx])

theorem pass_cd (h : Tunnel u) (hz : sp z ∈ lip) :
    ContDiffAt ℝ ∞ (Function.uncurry pass) (z, u.uncurry (switchF z)) :=
  Reduced.encode_cd switchMat_cd.contDiffAt (h.sliced z hz)

theorem across_cd (h : Tunnel u) (c : u.Class 2 univ) : BandCD (across u) := by
  intro z hz
  have e : (across u).uncurry = fun y => pass y (u.uncurry (switchF y)) := by
    funext; simp [uncurry,across]
  rw [e]
  exact (((pass_cd h hz).of_le (show 2 ≤ ∞ by decide)).comp z
    (contDiffAt_id.prodMk ((c.at trivial).comp z
      (contDiff_switchF.contDiffAt.of_le (by decide)))) :)

theorem dAcross_cd (h : Tunnel u) (c : u.Class 2 univ) (d : du.Class 2 univ) :
    BandCD (dAcross u du) := by
  intro z hz
  have e : (dAcross u du).uncurry = fun y =>
      fderiv ℝ (pass y) (u.uncurry (switchF y)) (du.uncurry (switchF y)) := by
    funext; simp [uncurry,dAcross]
  rw [e]
  have g : ContDiffAt ℝ 2 switchF z := contDiff_switchF.contDiffAt.of_le (by decide)
  exact ((pass_cd h hz).fderiv (g := u.uncurry ∘ switchF)
    ((c.at trivial).comp z g) (by decide)).clm_apply ((d.at trivial).comp z g)

/-- A representative through the lip. -/
structure Bridge (u v : U) : Prop where
  tunnel : Tunnel u
  jets (t) : EqOn (v.j2 t) ((across u).j2 t) lip

def DBridge (u du dv : U) := ∀ t, EqOn (dv.j2 t) ((dAcross u du).j2 t) lip

theorem lip_unique : UniqueDiffOn ℝ lip := uniqueDiffOn_radF_ring (by rail []) (by rail []) (by rail [])

theorem bridge (h : Tunnel u) (c : u.Class 2 univ) (d : v.Class 2 univ)
    (f : ∀ t, EqOn (v t) (across u t) lip) : Bridge u v :=
  ⟨h,(band d).same (across_cd h c) lip_unique Subset.rfl f⟩

theorem dbridge (h : Tunnel u) (c : u.Class 2 univ) (d : du.Class 2 univ)
    (g : dv.Class 2 univ) (f : ∀ t, EqOn (dv t) (dAcross u du t) lip) :
    DBridge u du dv :=
  (band g).same (dAcross_cd h c d) lip_unique Subset.rfl f

theorem DBridge.eq (h : DBridge u du dv) (t) : EqOn (dv t) (dAcross u du t) lip :=
  fun _ hx => congrArg (fun j => j.1.1) (h t hx)

theorem lip_low (hx : x ∈ lip) : radF x ≤ 0.138 := by rail [lip_radius hx]

theorem taper_out (hx : x ∈ ke r) (n : x ∉ lip) : taper x = 0 :=
  taper_zero (by unfold lip at n; rail [hx,n])

namespace Bridge

variable (h : Bridge u v)
include h

theorem eq (t) : EqOn (v t) (across u t) lip :=
  fun _ hx => congrArg (fun j => j.1.1) (h.jets t hx)

theorem good (t) (hx : x ∈ lip) : Reduced.Good (v t x) := by
  rw [h.eq t hx]
  exact Reduced.good_encode (h.tunnel.sliced (tx t x) (by simpa [lip] using hx))

variable (a : Arena r (e.expand ξ))
include a

theorem trail_eq (t) (hx : x ∈ ke r) :
    trail e u t x = taper x • (e.expand ξ).F v t x := by
  unfold trail Scene.F
  by_cases n : x ∈ lip
  · rw [a.local_eval _ _ _ (ke_cube n) (lip_low n),h.jets _ n]; rfl
  · simp [taper_out hx n]

theorem dTrail_eq (hw : DBridge u du dv) (δ t) (hx : x ∈ ke r) :
    dTrail e u du t x = taper x • (e.expand ξ).dFξ v dv δ t x := by
  unfold dTrail Scene.dFξ
  by_cases n : x ∈ lip
  · rw [← h.jets _ n, ← hw _ n, Reduced.lin_resid, a.local_deval _ _ _ _ _ (ke_cube n) (lip_low n)]
    · rfl
    exact h.good _ n
  · simp [taper_out hx n]

end Bridge

namespace Arena

variable [ClipAPI] {s} (a : Arena r s)
include a

theorem eval_near (g : Ready γ lip u) (t) (hx : x ∈ lip) :
    (clip γ).eval s u t x = s.F u t x := by
  rw [a.local_eval _ _ _ (ke_cube hx) (lip_low hx),Scene.F,a.local_eval _ _ _ (ke_cube hx) (lip_low hx)]
  exact (ClipAPI.resid_eq (z := (s.envBase t x,u.j2 t x)) (g t x hx)).self_of_nhds

theorem deval_near (g : Ready γ lip u) (du δ t) (hx : x ∈ lip) :
    (clip γ).devalξ s u du δ t x = s.dFξ u du δ t x := by
  have e := ClipAPI.resid_eq (z := (s.envBase t x,u.j2 t x)) (g t x hx)
  rw [a.local_deval _ _ _ _ _ (ke_cube hx) (lip_low hx),Scene.dFξ,a.local_deval _ _ _ _ _ (ke_cube hx) (lip_low hx),
    e.fderiv_eq]
  rfl

end Arena

/-! ## Radial uniqueness -/

def Mutex (u v : U) := ∀ t x, Rim (radF x) → u t x = v t x

namespace BandCD

variable (c : BandCD u)
include c

theorem sub (d : BandCD v) : BandCD (u-v) := fun z hz => (c z hz).sub (d z hz)

theorem onLip : u.ClassOn 2 univ lip := fun t _ x hx => c (tx t x) (by simpa)

theorem ct : ContinuousOn u.j2.uncurry (verge univ) := by
  rw [uncurry_j2]
  exact fun _ hz => ((j2_cd (c _ hz.2) (show 0+2 ≤ 2 by decide)).continuousAt).continuousWithinAt

theorem init (d : BandCD v) (e : Mutex u v) (t) (hx : radF x = 0.123) :
    (u-v).j1 t x = 0 := by
  have ha : Rim (radF x) := by rail [hx]
  suffices (u-v).j2 t x = 0 from congrArg Prod.fst this
  rw [c.onLip.j2_sub d.onLip trivial (rim_lip ha)]
  exact sub_eq_zero.mpr (c.same d (uniqueDiffOn_radF_ring (by rail []) (by rail []) (by rail []))
    (fun _ => rim_lip) (fun _ _ => e _ _) t ha)

end BandCD

namespace Wind

variable [ClipAPI]

private def fork (p : Reduced.Param) (j k : Jet2 G) : Frame :=
  (p,(p,k),p,j.1)

private theorem sec {γ} {p j k} (sj : Safe γ j.1.1) (sk : Safe γ k.1.1)
    (e : Reduced.form.resid (p,j) = Reduced.form.resid (p,k)) :
    ((fork p j k).lc γ).resid (j-k) = 0 := by
  have h : (clip γ).form.resid (p,j) - (clip γ).form.resid (p,k) =
      ((fork p j k).lc γ).resid (j-k) + ((fork p j k).recv γ) (p-p) :=
    (fork p j k).wave γ j.2
  rw [(ClipAPI.resid_eq (z := (p,j)) sj).self_of_nhds,
    (ClipAPI.resid_eq (z := (p,k)) sk).self_of_nhds, e, sub_self, sub_self,
    map_zero, add_zero] at h
  exact h.symm

variable [PanelAPI] [PDE.FinitePropagation] {s : Scene}
  (h : Wind γ u) (ru : Ready γ lip u) (shape : Shape 1 s)
include h ru shape

set_option synthInstance.maxSize 512 in
theorem agree (d : BandCD v) (rv : Ready γ lip v) (m : Mutex u v)
    (e : ∀ t x, x ∈ lip →
      Reduced.form.resid (s.envBase t x,u.j2 t x) =
        Reduced.form.resid (s.envBase t x,v.j2 t x))
    (t) : EqOn (u t) (v t) lip := by
  have c := band h.cd
  let f := fun z => fork (s.envBase.uncurry z) (u.j2.uncurry z) (v.j2.uncurry z)
  have cf : ContinuousOn f (verge univ) := by
    have cp := (shape.smooth.envBase (k := 0)).cd.continuous.continuousOn (s := verge univ)
    exact cp.prodMk ((cp.prodMk d.ct).prodMk (cp.prodMk c.ct.fst))
  have hz : EqOn (u-v).uncurry 0 (verge univ) := by
    refine h.zero isLowerSet_univ _ (fun _ g => c.sub d _ g.2) (Frame.lc γ ∘ f)
      ((Frame.lc_cd γ).continuous.comp_continuousOn cf) ?_ ?_ ?_
    · exact fun z _ => (Frame.lc_good γ (f z)).1.inv_inv.symm
    · intro z g
      rw [← uncurry_j2,uncurry,c.onLip.j2_sub d.onLip trivial g.2]
      exact sec (ru _ _ g.2) (rv _ _ g.2) (e _ _ g.2)
    · intro _ _ r
      rw [← uncurry_j1]; exact c.init d m _ r
  intro x hx
  have : (u-v).uncurry (tx t x) = 0 := hz (by simp [verge,hx])
  rw [uncurry_tx] at this
  exact sub_eq_zero.mp this

theorem dagree (c : BandCD du) (d : BandCD dv) (m : Mutex du dv)
    (e : ∀ t x, x ∈ lip →
      (Reduced.form.lin (s.envBase t x,u.j2 t x)).resid (du.j2 t x) =
      (Reduced.form.lin (s.envBase t x,u.j2 t x)).resid (dv.j2 t x))
    (t) : EqOn (du t) (dv t) lip := by
  intro x hx
  apply sub_eq_zero.mp
  refine h.resid_zero shape isLowerSet_univ (du-dv) (fun _ g => c.sub d _ g.2)
    (fun t _ _ => c.init d m t) ?_ t trivial x hx
  intro t _ x g
  rw [c.onLip.j2_sub d.onLip trivial g, ← (ClipAPI.regular _).lin_resid,
    ClipAPI.lin_eq (z := (s.envBase t x,u.j2 t x)) (ru _ _ g), ← LC.residL_apply,
    map_sub, LC.residL_apply, LC.residL_apply, e _ _ g, sub_self]

end Wind

theorem ready_across [ClipAPI] (h : Tunnel u) (k : IsCompact (trace u)) :
    ∀ᶠ γ in atTop, Ready γ lip (across u) := by
  obtain ⟨L,f⟩ := lock h k
  have g : ∀ q ∈ L.op '' trace u, Reduced.Good q := by
    rintro _ ⟨⟨x,q⟩,hq,rfl⟩
    have m : (sp (tx 0 x),q) ∈ L.zone := by simpa using f hq
    rw [show L.op (x,q) = pass (tx 0 x) q by simpa using L.through _ _ m]
    exact Reduced.good_encode (L.sliced _ _ m)
  filter_upwards [ClipAPI.eventually_safe (k.image L.cd.continuous) g] with γ good
  intro t x hx
  have m := trace_mem (z := tx t x) u (by simpa)
  exact good _ ⟨_,m,L.through _ _ (f m)⟩

/-! ## Exact coupling -/

structure Twin (i e : Setup) (r P : ℝ) (ξ : Xi) (u v : U) : Prop where
  cipher : Cipher i e 100 P
  studio : StudioE e ξ r v 100 P
  iso : (Iso 100 univ).mem u
  iso' : (Iso 100 univ).mem v
  periodic : Function.Periodic u P
  periodic' : Function.Periodic v P
  tunnel : Tunnel u
  good : ∀ t x, x ∈ ki → Reduced.Good (u t x)
  quiet : Extension.ZeroRim (i.shrink.F u)

theorem cd_three (h : (Iso 100 univ).mem u) :
    ∀ z ∈ westOverlap, ContDiffAt ℝ 3 u.uncurry z :=
  fun _ _ => (show u.Class 3 univ from iso_cd h (by decide)).at trivial

namespace Twin

variable {i : Setup} (b : Twin i e r P ξ u v)
include b

theorem c : u.Class 2 univ := iso_cd b.iso (by decide)

theorem d : v.Class 2 univ := iso_cd b.iso' (by decide)

theorem arena : Arena r (e.expand ξ) := Archway.arena b.cipher.east b.studio.radius

theorem shape : Shape 1 (e.expand ξ) := (b.cipher.east.shape _).of_le (by decide)

theorem winds [ClipAPI] [PanelAPI] : ∃ γ, Wind γ v ∧ Ready γ lip v ∧ Ready γ lip (across u) := by
  have hp := b.cipher.east.periodic.pos
  obtain ⟨γ,rv,ru⟩ := ((ClipAPI.eventually_ready (isCompact_ke r) (ct b.d) hp b.periodic'
    b.studio.good).and (ready_across b.tunnel (trace_compact (ct b.c) hp b.periodic))).exists
  exact ⟨γ,(core b.studio rv).wind b.d hp b.periodic' b.studio.rim,
    fun _ _ hx => rv _ _ (lip_ke b.studio.radius hx),ru⟩

private theorem away (hx : rad x ∈ Icc 0.123 0.133) (t) : tx t x ∉ i.shrink.senders := by
  rintro (h|h)
  · have g : rad x < 0.120 := by simpa using b.cipher.west.supp (.inr h)
    rail [hx,g]
  · have : tx t x ∈ tsupport (fun _ : V 4 => (0 : Vec ℝ)) := h.1
    simp at this

omit b in
private theorem center (hx : rad x ∈ Icc 0.123 0.133) (t : ℝ) : sp (tx t x) ∈ cube := by
  rw [sp_tx]
  exact mem_cube_of_rad (by rail [hx])

private theorem env (hx : rad x ∈ Icc 0.123 0.133) (t) : i.shrink.env u t x = i.shrink.envBase t x := by
  simpa only [uncurry_tx] using
    (orthodox.env_outside u (center hx t) (b.away hx t)).eq_of_nhds

private theorem denv (hx : rad x ∈ Icc 0.123 0.133) (t du) : orthodox.denvξ i.shrink u du 0 t x = 0 := by
  by_contra ne
  apply b.away hx t
  apply orthodox.denvξ_subset _ u du 0
  exact ⟨subset_closure (by rwa [Function.mem_support,uncurry_tx]), center hx t⟩

variable [LapAPI]

theorem laps : LapEffect i e u := by
  apply LapAPI.pass_local b.cipher.compatible
    (fun _ _ => b.cipher.west.smooth.localS.cd.contDiffAt.of_le (by decide))
    (cd_three b.iso) (fun _ h => b.good _ _ h.2) b.tunnel
  intro t x hx
  rw [← b.env hx t]
  exact b.quiet t x hx

theorem dlaps (c : (Iso 100 univ).mem du) (h : Extension.ZeroRim (i.shrink.dF u du))
    (hx : x ∈ lip) (t) :
    (Reduced.form.lin ((e.expand ξ).envBase t x,(across u).j2 t x)).resid
      ((dAcross u du).j2 t x) = 0 := by
  refine b.laps.lap_dlocal (cd_three c) ?_ _ _ hx
  intro t x hx
  rw [← b.env hx,Reduced.lin_resid]
  · rw [← b.denv hx t du]
    exact h t x hx
  · exact b.good _ _ hx.2

variable [ClipAPI] [PanelAPI] [PDE.FinitePropagation]

theorem pairing (tr : Transfer e ξ r u v) : Pairing e ξ r u v := by
  have sol : ∀ t x, x ∈ ke r → (e.expand ξ).F v t x = 0 := by
    intro t x hx
    rw [tr.solves _ _ hx,trail]
    by_cases n : x ∈ lip
    · rw [b.laps.lap_local _ _ n, smul_zero]
    · rw [taper_out hx n,zero_smul]
  obtain ⟨γ,w,g,f⟩ := b.winds
  refine ⟨b.tunnel,fun t _ n => w.agree g b.shape (across_cd b.tunnel b.c)
    f tr.rim ?_ t n,sol⟩
  intro t x hx
  refine Eq.trans (b.arena.local_eval orthodox v t (ke_cube hx) (lip_low hx)).symm
    ((sol t x (lip_ke b.arena.radius hx)).trans ?_)
  exact (b.laps.lap_local _ _ hx).symm

theorem variation (p : Pairing e ξ r u v)
    (c : (Iso 100 univ).mem du) (d : (Iso 100 univ).mem dv)
    (h : Extension.ZeroRim (i.shrink.dF u du))
    {δ} (tan : Tangent e ξ r u v du dv δ) : Variation e ξ r u v du dv δ := by
  have sol : ∀ t x, x ∈ ke r → (e.expand ξ).dFξ v dv δ t x = 0 := by
    intro t x hx
    rw [tan.solves _ _ hx, dTrail]
    by_cases n : x ∈ lip
    · exact smul_eq_zero.mpr (.inr (b.dlaps c h n t))
    · rw [taper_out hx n,zero_smul]
  obtain ⟨γ,w,g,_⟩ := b.winds
  have j := bridge b.tunnel b.c b.d (fun t _ => p.rim t _)
  refine ⟨fun t _ n => w.dagree g b.shape (band (iso_cd d (by decide)))
    (dAcross_cd b.tunnel b.c (iso_cd c (by decide))) tan.rim ?_ t n,sol⟩
  intro t x hx
  trans 0
  · rw [Reduced.lin_resid]
    · exact (b.arena.local_deval orthodox v dv δ t (ke_cube hx) (lip_low hx)).symm.trans
        (sol _ _ (lip_ke b.arena.radius hx))
    · exact j.good _ hx
  · rw [j.jets _ hx, b.dlaps c h hx]

end Twin

private theorem cd (h : (Iso 100 univ).mem u) : u.Class 2 univ := iso_cd h (by decide)

theorem mkCoupling [LapAPI] [ClipAPI] [PanelAPI] [PDE.FinitePropagation] :
    Extension.Coupling where
  pairing g s u v a b good m z :=
    Twin.pairing ⟨g,s,u,v,a,b,m.tunnel,good,z⟩ m
  variation g s u v a b good c d m z t h :=
    Twin.variation ⟨g,s,u,v,a,b,m.tunnel,good,z⟩ m c d h t
  transfer := by
    intro _ _ _ ξ _ _ s u v p
    have j := bridge p.tunnel (cd u) (cd v) (fun t _ => p.rim t _)
    refine ⟨p.tunnel,fun _ _ h => p.rim _ _ (rim_lip h),fun t x h => ?_⟩
    rw [j.trail_eq (arena (ξ := ξ) s.setup s.radius) t h, p.solves _ _ h, smul_zero]
  tangent := by
    intro _ _ _ ξ _ _ _ _ δ s u v c d p g
    have j := bridge p.tunnel (cd u) (cd v) (fun t _ => p.rim t _)
    have k := dbridge p.tunnel (cd u) (cd c) (cd d) (fun t _ => g.rim t _)
    refine ⟨fun _ _ h => g.rim _ _ (rim_lip h),fun t x h => ?_⟩
    rw [j.dTrail_eq (arena (ξ := ξ) s.setup s.radius) k δ t h,g.solves _ _ h,smul_zero]

/-! ## Padding operator -/

open Branching.Micro SmoothBranching.Micro
variable {j : ℕ} {B : Hy Box} {z' w' : HC U}

def fetch : U →ₗ[ℝ] U := pull (switchF ∘ dome)

theorem fetch_eq (u t x) :
    fetch u t x = u.uncurry (switchF (tx t (roll x))) := rfl

theorem fetch_per (u) : (fetch u).Per univ := by
  intro _ _ _ _
  rw [fetch_eq, fetch_eq, roll_per]

theorem fetch_periodic (p : Function.Periodic u P) : Function.Periodic (fetch u) P := by
  intro t; funext
  rw [fetch_eq, fetch_eq, switchF_tx, switchF_tx, uncurry_tx, uncurry_tx, ← sub_sub,
    p.sub_eq]

theorem fetch_cargo [RegAPI] (dim : Std 0 B.dim)
    (h : z' ≲g[(Iso k univ).box B] 1) (le : j+14 ≤ k) :
    Cargo B j (fetch z') := by
  obtain ⟨C,_,bd⟩ := pull_bd (F := G) (contDiff_switchF.comp dome_cd)
    (fun t i => ⟨-tx t 0,fun z => by
      rw [Function.comp_apply,dome_add,switchF_add (by simp),sub_eq_add_neg]; rfl⟩) (j+13)
  refine Cargo.of_iso dim ?_ (.of_forall fun _ => fetch_per _) (le_refl (j+13))
  refine h.box_map (.of_forall Iso_valid) fetch ?_
  rintro v ⟨s,d,g⟩
  refine ⟨C*s,?_,by simpa using (Budget.Bound.const C).mul g⟩
  exact filter_all _i => bd _ _ (Iso_of_le (¡d) le)

namespace Lock

variable (L : Lock)

def pad (u : U) : U := fun t x => L.op (roll x,fetch u t x)

def dp (u du : U) : U := fun t x =>
  fderiv ℝ (fun q => L.op (roll x,q)) (fetch u t x) (fetch du t x)

theorem pad_periodic (p : Function.Periodic u P) : Function.Periodic (L.pad u) P :=
  fun t =>
    congrArg (fun f : V 3 → G => fun x => L.op (roll x, f x)) (fetch_periodic p t)

section
variable [RegAPI] [MoserAPI] (dim : Std 0 B.dim)
  (h : z' ≲g[(Iso k univ).box B] 1)
include dim h

theorem pad_cargo (le : j+14 ≤ k) : Cargo B j (L.pad z') :=
  ((roll_static.cargo dim).prod (fetch_cargo dim h le)).smooth L.cd

theorem dp_cargo (g : w' ≲g[(Iso k univ).box B] 1) (le : j+14 ≤ k) :
    Cargo B j (L.dp z' w') := by
  have cd : ContDiff ℝ ∞ (fun p : (V 3 × G) × G =>
      fderiv ℝ (fun q => L.op (p.1.1,q)) p.1.2 p.2) :=
    (ContDiff.fderiv (L.cd.comp (contDiff_fst.fst.fst.prodMk contDiff_snd))
      contDiff_fst.snd (by simp)).clm_apply contDiff_snd
  exact (((roll_static.cargo dim).prod (fetch_cargo dim h le)).prod
    (fetch_cargo dim g le)).smooth cd

end

variable {L}

theorem Covers.pad (h : L.Covers u) (t) : EqOn (L.pad u t) (across u t) lip := by
  intro x hx
  have m := h (trace_mem (z := tx t x) u (by simpa))
  rw [Lock.pad,fetch_eq,roll_eq_depth (by rail [lip_radius hx])]
  simpa only [sp_tx,across] using L.through _ _ m

theorem Covers.dp (h : L.Covers u) (du t) :
    EqOn (L.dp u du t) (dAcross u du t) lip := by
  intro x hx
  have m := h (trace_mem (z := tx t x) u (by simpa))
  have g : (fun q => L.op (x,q)) =ᶠ[𝓝 (u.uncurry (switchF (tx t x)))] pass (tx t x) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt
      (L.garage.mem_nhds m)] with q hq
    simpa using L.through _ _ hq
  rw [Lock.dp,fetch_eq,fetch_eq,roll_eq_depth (by rail [lip_radius hx]),g.fderiv_eq]
  rfl

end Lock

structure Opened (γ : ℕ) (L : Lock) (u : U) : Prop where
  covers : L.Covers u
  tunnel : Tunnel u
  ready : Ready γ lip (across u)

theorem opened [ClipAPI] (h : Tunnel u) (c : Continuous u.uncurry)
    (hp : 0 < P) (p : Function.Periodic u P) :
    ∀ᶠ γ in atTop, ∃ L, Opened γ L u := by
  have k := trace_compact c hp p
  obtain ⟨L,f⟩ := lock h k
  exact (ready_across h k).mono (fun _ r => ⟨L,f,h,r⟩)

theorem ct_pad (L : Lock) (c : Continuous u.uncurry) : Continuous (L.pad u).uncurry :=
  L.cd.continuous.comp (((roll_cd.continuous.comp continuous_sp)).prodMk
    (c.comp (continuous_switchF.comp dome_cd.continuous)))

variable {L : Lock}

theorem Lock.Covers.opened (h : L.Covers u) :
    Opened γ L u ↔ OutflowE (met (L.pad u)) (Icc 0.123 0.133) ∧ Ready γ lip (L.pad u) := by
  have s : ∀ z, sp z ∈ lip → Sliced (switched u z) :=
    fun _ hz => L.sliced _ _ (h (trace_mem u hz))
  have g : ∀ z, sp z ∈ lip → met (L.pad u) z = switched u z := by
    intro z hz
    change Reduced.decode _ = _
    rw [uncurry,h.pad _ hz,across,show tx _ _ = z by simp]
    exact Reduced.decode_encode_sliced (s _ hz)
  constructor
  · intro m
    exact ⟨fun z hz => g z hz ▸ m.tunnel.out _ hz,
      fun t _ hx => h.pad t hx ▸ m.ready t _ hx⟩
  · rintro ⟨o,r⟩
    exact ⟨h,⟨s,fun z hz => g z hz ▸ o z hz⟩,
      fun t _ hx => h.pad t hx ▸ r t _ hx⟩

abbrev NearLip (u v : U) (a : ℝ) :=
  ∀ t x, x ∈ lip → ‖v t x - u t x‖ < a

theorem Lock.Covers.near (h : L.Covers u) (k : IsCompact (trace u)) {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∀ v, (∀ t x, ‖v t x - u t x‖ < δ) → L.Covers v ∧ NearLip (L.pad u) (L.pad v) a := by
  obtain ⟨d,hd,f⟩ := k.exists_cthickening_subset_open L.garage h
  obtain ⟨b,hb,g⟩ := Metric.mem_uniformity_dist.mp
    (k.uniformContinuousAt_of_continuousAt L.op (fun _ _ => L.cd.continuous.continuousAt)
      (Metric.dist_mem_uniformity ha))
  refine ⟨min d b,lt_min hd hb,fun v m => ⟨?_,?_⟩⟩
  · rintro _ ⟨z,hz,rfl⟩
    refine f (Metric.mem_cthickening_of_dist_le _ _ _ _ (trace_mem u hz) ?_)
    simp [dist_eq_norm]
    exact le_trans (m _ _).le (min_le_left ..)
  · intro t x hx
    rw [← dist_eq_norm, dist_comm, Lock.pad, Lock.pad, fetch_eq, fetch_eq,
      roll_eq_depth (by rail [lip_radius hx])]
    have hx' : (x,u.uncurry (switchF (tx t x))) ∈ trace u :=
      ⟨tx t x,by simpa,rfl⟩
    refine g ?_ hx'
    rw [dist_comm]; simp [dist_eq_norm]
    exact lt_of_lt_of_le (m _ _) (min_le_right ..)

theorem Opened.near [ClipAPI] [PanelAPI] (h : Opened γ L u) (c : Continuous u.uncurry)
    (hp : 0 < P) (p : Function.Periodic u P) {v : Hy U}
    (d : v - u ≺₀g[Iso k univ] 1) :
    Ev (Opened γ L v) := by
  obtain ⟨s,r⟩ := h.covers.opened.mp h
  obtain ⟨a,ha,f⟩ := ClipAPI.ready_open lip_compact (ct_pad L c) hp (L.pad_periodic p) r
  obtain ⟨b,hb,g⟩ := PanelAPI.outflow_openE isCompact_Icc (fun _ m => by rail [m])
    (ct_pad L c) hp (L.pad_periodic p) (fun _ _ m => ClipAPI.safe_good (r _ _ m)) s
  obtain ⟨δ,hδ,n⟩ := h.covers.near (trace_compact c hp p) (lt_min ha hb)
  have q : Ev (∀ t x, ‖v t x - u t x‖ < δ) :=
    ev_forall.mpr fun t => ev_forall.mpr fun x =>
      (inf_small.mp (Budget.little_base.mpr
        (iso_feel d t x (.of_forall (mem_univ _))))).ev (eventually_lt_nhds hδ)
  filter_upwards [q] with i hi
  obtain ⟨l,m⟩ := n (@v i) hi
  exact l.opened.mpr ⟨g _ (fun _ _ h => lt_of_lt_of_le (m _ _ h) (min_le_right ..)),
    f _ (fun _ _ h => lt_of_lt_of_le (m _ _ h) (min_le_left ..))⟩

structure Pad (γ : ℕ) (u p : U) : Prop extends Bridge u p where
  ready : Ready γ lip p

theorem iso_box (h : (Iso k univ).mem u) : u ≲g[(Iso k univ).box B] 1 :=
  (Iso_valid.bound_const h).const_box (.of_forall Iso_valid) _

namespace Opened

variable [RegAPI] [MoserAPI]
  (h : Opened γ L u) (c : (Iso k univ).mem u)
include h c

theorem pad (le : j+20 ≤ k) (hi : 3 ≤ j) :
    Layer j (L.pad u) ∧ Pad γ u (L.pad u) := by
  have l : Layer j (L.pad u) := layer (L.pad_cargo (.const _) (iso_box c) (by omega))
  have b : Bridge u (L.pad u) := bridge h.tunnel (iso_cd c (by omega)) (l.screen hi).cd h.covers.pad
  exact ⟨l,b,fun t _ hx => b.eq t hx ▸ h.ready t _ hx⟩

theorem dp (d : (Iso k univ).mem du) (le : j+20 ≤ k) (hi : 3 ≤ j) :
    Layer j (L.dp u du) ∧ DBridge u du (L.dp u du) := by
  have l : Layer j (L.dp u du) :=
    layer (L.dp_cargo (.const _) (iso_box c) (iso_box d) (by omega))
  exact ⟨l,dbridge h.tunnel (iso_cd c (by omega)) (iso_cd d (by omega)) (l.screen hi).cd
    (h.covers.dp _)⟩

end Opened

/-! ## Lifting through the pad

Equation on E is tested only on the chamber (`ke r`). The pad gives
prescribed values through depth 0.130. To use this as an inflow
condition for a wave solve we extend past the inner rim, and
impose the lifted equation on all space.
`Place` below means correct values there,
`Passage` is the lifted equation. They are what make it possible to
use `Corr`, a problem for a correction vanishing in an inner chamber.
-/

variable {p y w : U}

def dress (p v : U) := p + bind (v-p)

structure Place (p y : U) : Prop where
  inner (t) (x) : torRadF x ≤ 0.130 → y t x = p t x

theorem Place.sub (h : Place p y) (g : Place p w) : vacant (y-w) :=
  fun _ _ _ hx => sub_eq_zero.mpr ((h.inner _ _ hx).trans (g.inner _ _ hx).symm)

theorem Place.fit [ParaPhysAPI] [RegAPI] [PanelAPI] (h : Place p y) (g : Place p w)
    (r : ℝ) (l : Layer 7 y) (m : Layer 7 w) :
    (shopE r).FitsOn univ (y-w) :=
  (h.sub g).fit (l.sub m) le_rfl r

theorem Place.refl : Place p p := ⟨fun _ _ _ => rfl⟩

theorem Place.add (h : Place p y) (a : vacant w) : Place p (y+w) :=
  ⟨fun t x hx => by
    change y t x + _ = _
    rw [a t trivial _ hx,add_zero,h.inner _ _ hx]⟩

theorem Place.inner_jet (h : Place p y) (cp : p.Class 2 univ) (cy : y.Class 2 univ)
    (t) (hx : torRadF x ≤ 0.130) : y.j2 t x = p.j2 t x := by
  have hk := (tor_ballE 0.130).isOpen
  have j := same_jet .univ cy cp hk.uniqueDiffOn
    (fun _ _ _ hx => h.inner _ _ (le_of_lt hx)) t trivial
  exact j.closure (slice_ct (cy.j2 (k := 0)) trivial) (slice_ct (cp.j2 (k := 0)) trivial)
    ((mem_closure_ballE (by rail []) (by rail [])).mpr hx)

theorem dress_spec [RegAPI] [MoserAPI] (hr : Radius r)
    (lp : Layer k p) (lv : Layer k v) (m : Mutex v p)
    (le : j+19 ≤ k) (hi : 3 ≤ j) :
    Layer j (dress p v) ∧ Place p (dress p v) ∧ Same r (dress p v) v := by
  obtain ⟨l,a,h⟩ := bind_layer hr (lv.sub lp)
    (fun _ _ hx => sub_eq_zero.mpr (m _ _ hx)) le hi
  have g := (lp.down (by omega)).add l
  refine ⟨g,Place.refl.add a,
    same hr (g.screen hi).cd (lv.screen (by omega)).cd (fun t x hx => ?_)⟩
  change p t x + _ = _
  rw [h.eq t hx]; exact add_sub_cancel ..

theorem recover [PanelAPI] (hr : Radius r) (h : Layer 10 y) (vcd : Screen v univ)
    (c : Extension.Canon r v) (g : Same r y v) :
    project r y = v := by
  obtain ⟨l,q,e⟩ := hr.project_layer h (j := 3) (by decide) le_rfl
  exact hr.ext q c (l.screen le_rfl) vcd (e.trans g).eq

theorem dress_periodic (hp : Function.Periodic p P) (hv : Function.Periodic v P) :
    Function.Periodic (dress p v) P := hp.add ((hv.sub hp).comp (fun f => bind (fun _ => f) 0))

/-- Global target. -/
def goal (γ : ℕ) (s : Scene) (p : U) := tint wick ((clip γ).eval s p)

def gap (γ : ℕ) (s : Scene) (p y : U) := goal γ s p - (clip γ).eval s y

def Passage (γ : ℕ) (s : Scene) (p y : U) :=
  ∀ t, EqOn ((clip γ).eval s y t) (goal γ s p t) univ

variable {s : Scene}

theorem Passage.zero (h : Passage γ s p y) : gap γ s p y = 0 :=
  sub_eq_zero.mpr (funext fun t => funext fun _ => (h t trivial).symm)

structure Harp (r : ℝ) (s : Scene) : Prop extends Arena r s where
  shape : Shape 1 s

namespace Harp

variable (a : Harp r s)
include a

section
variable (D : Doctrine) (u w : U) (δ : Xi)
  (t : ℝ) {x : V 3} (hx : torRadF x ≤ 0.138)
include hx

theorem inlet_env : D.env s u t x = s.envBase t x := by
  obtain ⟨k,hk,e⟩ := torRadF_cube x
  rw [← (a.shape.env (k := 0) D u).per t x k,
    ← (a.shape.smooth.envBase (k := 0)).per t x k]
  exact a.local_env D u t hk (e.ge.trans hx)

theorem inlet_denv : D.denvξ s u w δ t x = 0 := by
  obtain ⟨k,hk,e⟩ := torRadF_cube x
  rw [← (a.shape.denvξ (k := 0) D u w δ).per t x k]
  exact a.local_denv D u w δ t hk (e.ge.trans hx)

theorem inlet_eval : D.eval s u t x = D.form.resid (s.envBase t x, u.j2 t x) := by
  rw [← a.inlet_env D u t hx]
  rfl

theorem inlet_deval :
    D.devalξ s u w δ t x =
      fderiv ℝ D.form.resid (s.envBase t x, u.j2 t x) (0, w.j2 t x) := by
  rw [← a.inlet_env D u t hx, ← a.inlet_denv D u w δ t hx]
  rfl

end

variable (cp : Screen p univ) (cy : Screen y univ) (h : Place p y)
include cp cy h

theorem inner (t) (hx : torRadF x ≤ 0.130) :
    (clip γ).eval s y t x = goal γ s p t x := by
  rw [goal,tint_apply,wick_one hx,one_smul,a.inlet_eval _ _ _ (by rail [hx]),
    a.inlet_eval _ _ _ (by rail [hx]),h.inner_jet cp.cd cy.cd _ hx]

theorem vacant : vacant (gap γ s p y) :=
  fun _ _ _ hx => sub_eq_zero.mpr (a.inner cp cy h _ hx).symm

theorem iff : Passage γ s p y ↔
    ∀ t, EqOn ((clip γ).eval s y t) (goal γ s p t) (ke r) :=
  ⟨fun g t => (g t).mono (subset_univ _),
   fun g t => a.radius.eq_of_ke (cy.eval a.shape trivial)
    (wick_static.per.map₂ (cp.eval a.shape trivial) (· • ·))
    (fun _ hc hx => a.inner cp cy h _ ((torRadF_eq hc).le.trans (by rail [hx]))) (g t)⟩

end Harp

variable {δ : Xi}
local notation "X" => e.expand ξ

def dgoal (γ : ℕ) (s : Scene) (p w : U) (δ : Xi) :=
  tint wick ((clip γ).devalξ s p w δ)

namespace Pad

variable (hp : Pad γ u p)
include hp

theorem mutex (tv : Transfer e ξ r u v) : Mutex v p :=
  fun _ _ hx => (tv.rim _ _ hx).trans (hp.eq _ (rim_lip hx)).symm

variable [ClipAPI]

section
variable (a : Arena r (e.expand ξ))
include a

theorem goal_eq (t) (hx : x ∈ ke r) :
    goal γ X p t x = trail e u t x := by
  rw [goal,tint_apply,wick_eq (ke_cube hx),
    hp.trail_eq a _ hx]
  by_cases n : x ∈ lip
  · rw [a.eval_near hp.ready _ n]
  · simp [taper_out hx n]

theorem dgoal_eq (dw : DBridge u du w) (t) (hx : x ∈ ke r) :
    dgoal γ X p w δ t x = dTrail e u du t x := by
  rw [dgoal,tint_apply,wick_eq (ke_cube hx),
    hp.dTrail_eq a dw δ _ hx]
  by_cases n : x ∈ lip
  · rw [a.deval_near hp.ready _ _ _ n]
  · simp [taper_out hx n]

end

variable (a : Harp r (e.expand ξ))
include a

theorem transfer_iff (cp : Screen p univ) (cy : Screen y univ) (h : Place p y)
    (g : Same r y v) (rv : Ready γ (ke r) v) :
    Transfer e ξ r u v ↔ Passage γ X p y := by
  have c : Core γ r X v := ⟨a.toArena,rv⟩
  have f (t) {x} (hx : x ∈ ke r) :
      (clip γ).eval X y t x = (X).F v t x :=
    (g.eval a.toArena a.shape _ t hx).trans (c.matchClip.eval (rv _ _ hx))
  rw [a.iff cp cy h]
  constructor
  · intro tv t _ hx
    rw [f t hx, hp.goal_eq a.toArena t hx, tv.solves _ _ hx]
  · intro py
    refine ⟨hp.tunnel,fun t _ hx => ?_,fun t _ hx => ?_⟩
    · rw [← g.eq t (lip_ke a.radius (rim_lip hx)),
        h.inner _ _ ((torRadF_eq (ke_cube (rim_lip hx))).le.trans hx.2)]
      exact hp.eq _ (rim_lip hx)
    · rw [← f t hx,py t hx,hp.goal_eq a.toArena t hx]

theorem lower [PanelAPI] (cp : Screen p univ) (l : Layer 10 y) (h : Place p y)
    (ry : Ready γ (ke r) y) (py : Passage γ X p y) :
    Extension.Match r ⟨⟨e,ξ,u⟩, project r y⟩ := by
  obtain ⟨m,c,g⟩ := a.radius.project_layer l (j := 3) (by decide) le_rfl
  exact ⟨(hp.transfer_iff a cp (l.screen (by decide)) h g.symm (g.symm.ready ry)).mpr py,
    m.per,c⟩

theorem raise [PanelAPI] [MoserAPI] [RegAPI]
    (lp : Layer k p) (l : Layer k v) (tv : Transfer e ξ r u v) (cv : Extension.Canon r v)
    (rv : Ready γ (ke r) v) (le : j+19 ≤ k) (hi : 10 ≤ j) :
    let y := dress p v
    Layer j y ∧ Place p y ∧ Same r y v ∧ Passage γ X p y ∧ project r y = v := by
  obtain ⟨m,h,g⟩ := dress_spec a.radius lp l (hp.mutex tv) le (by omega)
  exact ⟨m,h,g,(hp.transfer_iff a (lp.screen (by omega)) (m.screen (by omega))
    h g rv).mp tv, recover a.radius (m.down hi) (l.screen (by omega)) cv g⟩

end Pad

/-! ## A correction equation -/

variable {v₀ f : U}

def Shoots (γ : ℕ) (s : Scene) (y f : U) :=
  ∀ t, EqOn ((clip γ).eval s y t) (f t) univ

theorem Shoots.corr [ParaPhysAPI] [RegAPI] [PanelAPI]
    (h : Shoots γ s y f) (r : ℝ)
    (pl : Place p v₀) (py : Place p y)
    (l : Layer 7 v₀) (m : Layer 7 y) :
    Corr γ ⟨shopE r,s,v₀⟩ (f - (clip γ).eval s v₀) (y-v₀) := by
  refine ⟨py.fit pl r m l,(m.sub l).per,fun t x hx => ?_⟩
  change (clip γ).eval s (v₀ + _) t x - _ = f t x - _
  rw [add_sub_cancel,h t hx]

theorem passage_corr
    (h : Corr γ ⟨shopE r,s,v₀⟩ (gap γ s p v₀) w) :
    Passage γ s p (v₀+w) :=
  fun t _ hx => sub_left_inj.mp (h.solves t hx)

theorem place_corr (pl : Place p v₀) (d : w.Class 2 univ)
    (h : Corr γ ⟨shopE r,s,v₀⟩ f w) : Place p (v₀+w) :=
  pl.add (vacant_of_fit (r := r) d h.fits)

/-! ## Regularity and persistence -/

theorem eval_periodic (h : s.Periodic P) (l : Function.Periodic y P) :
    Function.Periodic ((clip γ).eval s y) P := by
  have e := advance_eval h γ y
  rw [show advance P y = y from funext l] at e
  exact congrFun e

theorem gap_periodic (h : s.Periodic P) (l : Function.Periodic p P)
    (m : Function.Periodic y P) :
    Function.Periodic (gap γ s p y) P :=
  ((eval_periodic h l).comp (fun f => fun x => wick x • f x)).sub (eval_periodic h m)

set_option synthInstance.maxSize 512 in
theorem rig_const (h : Shape k s) (p : s.Periodic P) (le : j+1 ≤ k) :
    Rig box₀ j s.setup s := by
  have a : Shape ↑(j+1) s := h.of_le (by exact_mod_cast le)
  exact ⟨.const _, .of_forall (fun _ => .refl _),
    .of_forall (fun _ => by simpa using a), .const _,
    (Score_valid.bound_const (a.score p)).const_box (.of_forall Score_valid) _⟩

section
variable [Wiring.API] [RegAPI] [ClipAPI] [MoserAPI]
  {base : Hy Setup} {s' : HC Scene} (h : Rig B k base s')
include h

theorem goal_cargo (lp : Cargo B (j+2) z') (le : j+13 ≤ k) (hi : 1 ≤ j) :
    Cargo B j (goal γ s' z') :=
  wick_static.tint (h.eval γ lp le hi)

theorem gap_cargo (lp : Cargo B (j+2) z') (ly : Cargo B (j+2) w')
    (le : j+13 ≤ k) (hi : 1 ≤ j) :
    Cargo B j (gap γ s' z' w') :=
  (goal_cargo h lp le hi).sub (h.eval γ ly le hi)

end

variable [RegAPI] [PanelAPI] [ClipAPI] [MoserAPI] [Wiring.API]
  [ParaPhysAPI] [Reactor.API] [LabelAPI] [ThermostatAPI] [ThermalLaw] [TurnAPI]

/-- High-frequency recovery for an existing solution. There is no need
for linear uniqueness at higher level. -/
theorem persist {m} (h : Shield γ θ r P e ξ y j) (sh : Shape k (e.expand ξ))
    (lp : Layer k p)
    (pl : Place p y) (pass : Passage γ X p y)
    (le : j ≤ m) (up : m+15 ≤ k) (hi : 200*m ≤ 199*θ.S) :
    Layer (m-50) y := by
  have hj := h.range.1
  have ly : Layer j y := ⟨h.iso,h.per⟩
  have lg : Layer m (goal γ X p) :=
    layer (goal_cargo (rig_const sh h.periodicScene (j := m+13) (by omega))
      (lp.cargo (by omega)) le_rfl (by omega))
  refine ⟨Reactor.API.persist (x := chamber r e ξ y) hj le
    (h.hub h.one rim) (sh.of_le ?_) ⟨_,Radius.accept r rim⟩ ?_
    (ly.canon (by omega) r) (pl.fit .refl r (ly.down (by omega)) (lp.down (by omega)))
    lp.per (lp.down (by omega)).iso lg.per lg.iso pass,h.per⟩
  · exact_mod_cast (by omega : m ≤ k)
  · intro n hn
    obtain ⟨_,_⟩ := hn
    exact h.cold h.guard hj rim (by omega) (by omega)

theorem high [Extension.Stability] {b : Extension.Pair} (rg : Extension.Range θ k)
    (h : Extension.Base θ r P 1000000 b) (re : b.east.RightE k P)
    (hu : (Iso k univ).mem b.u) :
    (Iso (k-100) univ).mem b.v := by
  obtain ⟨high,ceiling⟩ := rg
  have lv : Layer 1000000 b.v := ⟨h.safe.iso,h.safe.per⟩
  have ra : Range θ 1000000 := ⟨by decide,by omega⟩
  obtain ⟨γ,g,L,o⟩ := ((shield ra h.safe).and
    (opened h.transfer.tunnel (ct (show b.u.Class 2 univ from iso_cd hu (by omega)))
      re.periodic.pos h.periodic)).exists
  obtain ⟨lp,hp⟩ := o.pad hu (j := k-20) (by omega) (by omega)
  have a : Harp r (b.east.expand b.ξ) := ⟨g.core.toArena,g.shape1⟩
  obtain ⟨ly,pl,t,u,e⟩ := hp.raise a (lp.down (show 999980 ≤ _ by omega))
    (lv.down (by decide)) h.transfer h.canon g.ready (j := 999900) (by decide) (by decide)
  have d := (g.down (j := 999900) (by decide) (by decide)).same t.symm ly.iso ly.per
    (dress_periodic (L.pad_periodic h.periodic) g.periodic)
  have l := persist d ((re.shape _).of_le (by exact_mod_cast Nat.sub_le k 20)) lp
    pl u (m := k-35) (by omega) (by omega) (by omega)
  rw [← e]
  exact (g.core.radius.project_layer l (by omega) (by omega)).1.iso

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Archway.mkCoupling

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Archway
