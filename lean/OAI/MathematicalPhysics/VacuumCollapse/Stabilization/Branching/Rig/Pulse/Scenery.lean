module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Haul
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Scene geometry

The chart side of `Scene` (remaining part is transport on each
region). The `Prism` fields give direct Euclidean-control estimates;
the work here is turning these into regularity properties of the
coframe, and comparison between charts.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra _root_.Matrix _root_.Filter _root_.Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "N" => V 3

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : Hy P} {z : Hy X}

section

def toJacmat : (X →L[ℝ] X) →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => matOf L
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

variable {b : Budget} {l α : Hy ℝ}

lemma Cell.jac {φ : Hy (P → X → X)} (h : Cell b l α φ p z) (hl : Ev (0 < l)) :
    Cell b l (α/l) (fun q => jacmat (φ q)) p z :=
  (h.fd hl).map toJacmat

lemma Cell.jac_sub_id {φ : Hy (P → X → X)}
    (h : Cell b l α (fun q x => φ q x - x) p z) (hl : Ev (0 < l)) :
    Cell b l (α/l) (fun q x => jacmat (φ q) x - 1) p z := by
  refine (h.jac hl).congr ((h.near_cd hl 1).mono fun {i} c => c.mono fun y e => ?_)
  have g : DifferentiableAt ℝ (φ y.1) y.2 := by
    have d := (e.differentiableAt (by simp)).fun_add differentiableAt_id
    simpa using d
  rw [← jacmat_id (z := y.2)]
  change toJacmat _ - toJacmat _ = toJacmat _
  rw [← map_sub, ← fderiv_fun_sub g differentiableAt_id]
  rfl

private lemma compare_sturdy {L : Hy ℝ} {R J : Hy (P → Co)}
    (hL : Ev (0 < L)) (hL' : L ≐[b] 1)
    (hr : Sturdy b l 1 R p z) (hj : Sturdy b l α J p z) :
    Sturdy b l α (fun q x => Prism.compare L (R q x) (J q x)) p z := by
  refine ⟨hj.size,hj.width,?_,?_,?_⟩
  · unfold Prism.compare
    pjet [hr.inverse,hj.cell,hL']
  · filter_upwards [hL,hr.det,hj.det] with i h d e
    rw [Prism.compare,det_smul,det_mul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h.ne')) (mul_ne_zero (det_inv_ne d) e)
  · have g : Cell b l α⁻¹ (fun q x => L • ((J q x)⁻¹ * R q x)) p z := by
      pjet [hr.cell,hj.inverse,hL']
    have w : Ev ((Prism.compare L (R p z) (J p z))⁻¹ = L • ((J p z)⁻¹ * R p z)) :=
      hr.det.mono fun h => by rw [Prism.compare,mat_inv_real_smul,inv_inv,
        Matrix.mul_inv_rev,mat_inv_inv h]
    ugrow [w.mono (fun e => congrArg norm e),g.val]

variable {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {t : Hy I}

lemma Arrives.jac {φ : Hy (I → X → X)} (h : Arrives K φ t z) :
    Arrives K (fun u => jacmat (φ u)) t z :=
  h.fderiv.map toJacmat

lemma Both.jac {φ : Hy (I → P → X → X)} (h : Both K φ t p z) :
    Both K (fun u q => jacmat (φ u q)) t p z :=
  h.fd.map toJacmat

lemma Arrives.compare {L : Hy (I → P → ℝ)} {R J : Hy (I → P → M)}
    (h : Arrives K L t p) (hr : Arrives K R t p) (hj : Arrives K J t p)
    (hL : Ev (L t p ≠ 0)) (hd : Ev ((R t p).det ≠ 0)) :
    Arrives K (fun u q => Prism.compare (L u q) (R u q) (J u q)) t p :=
  (h.inv hL).smul ((hr.minv hd).mm hj)

end

private lemma anchored_compare {g : Fabric} {Y φ : X → X} {L : ℝ} {R : Co} {x : X}
    (hl : L ≠ 0) (hc : ContDiffAt ℝ 3 φ x) (hd : (jacmat φ x).det ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, (R y).det ≠ 0 ∧ pull (mat (g (φ y))) (R y) = eta 4 ∧
      R y *ᵥ e₀ = Y (φ y)) :
    Anchored g Y L⁻¹ φ R (fun y => Prism.compare L (R y) (jacmat φ y)) x :=
  ⟨⟨inv_ne_zero hl,hc,hd⟩, h.mono fun _ e =>
    ⟨e.1,e.2.1,e.2.2,by rw [Prism.compare,Matrix.mul_smul,← mul_assoc,mul_inv_mat e.1,one_mul]⟩⟩

private lemma spatial_of_two {G : M} {L R : M}
    (hl : L.det ≠ 0) (hr : R.det ≠ 0)
    (a : pull G L = eta 4) (b : pull G R = eta 4) (e : L *ᵥ e₀ = R *ᵥ e₀) :
    Spatial (R⁻¹ * L) := by
  refine ⟨by rw [det_mul]; exact mul_ne_zero (det_inv_ne hr) hl,?_,?_⟩
  · rw [← mulVec_mulVec,e,mulVec_mulVec,inv_mul_mat hr,one_mulVec]
  · apply mat_injective
    rw [mat_bg,mat_mink,← b,← pull_mul,← mul_assoc,mul_inv_mat hr,one_mul,a,b]

lemma warp_of_pair {g : Fabric} {Y φ ψ χ : X → X} {L R S T : Co} {a : ℝ} {x : X}
    (hl : Anchored g Y a φ L S x) (hr : Anchored g Y a ψ R T (χ x))
    (hc : ContDiffAt ℝ 3 χ x) (he : φ =ᶠ[𝓝 x] ψ ∘ χ) :
    Warp S T (fun y => (R (χ y))⁻¹ * L y) 1 χ x := by
  have eq : ∀ᶠ y in 𝓝 x, jacmat φ y = jacmat ψ (χ y) * jacmat χ y := by
    filter_upwards [he.eventuallyEq_nhds,hc.continuousAt.eventually hr.nhds,
      hc.eventually (by simp)] with y e r c
    rw [e.jacmat_eq]
    exact jacmat_comp (r.switch.cd.differentiableAt (by decide)) (c.differentiableAt (by decide))
  have d := hl.switch.det
  rw [eq.self_of_nhds,det_mul] at d
  refine ⟨⟨one_ne_zero,hc,(mul_ne_zero_iff.mp d).2⟩,?_⟩
  filter_upwards [he,eq,hl.near,hc.continuousAt.eventually hr.near] with y e h l r
  change φ y = ψ (χ y) at e
  constructor
  · apply spatial_of_two l.det r.det l.pull
    · rw [e]; exact r.pull
    · rw [l.pole,e,r.pole]
  · rw [one_smul,mul_assoc,l.map,h,← Matrix.smul_mul,← r.map,
      ← mul_assoc,← mul_assoc,inv_mul_mat r.det,one_mul]

lemma ev_neighborhood {E : Type*} [TopologicalSpace E] {z : Hy E}
    {D : Hy (Set E)} {g : Hy (E → Prop)}
    (h : Ev (D ∈ 𝓝 z)) (hg : ∀ y : Hy E, Ev (y ∈ D) → Ev (g y)) :
    Ev (∀ᶠ y in 𝓝 z, g y) := by
  have a : Ev (∀ y ∈ D, g y) := ev_forall.mpr fun y => ev_imp.mpr (hg y)
  exact (h.and a).mono fun e => mem_of_superset e.1 (fun _ => e.2 _)

private lemma anchored_ev {g : Hy Fabric} {Y φ : Hy (X → X)} {L : Hy ℝ} {R : Hy Co}
    (hl : Ev (0 < L)) (hc : Ev (ContDiffAt ℝ 3 φ z)) (hd : Ev ((jacmat φ z).det ≠ 0))
    (h : Ev (∀ᶠ y in 𝓝 z, (R y).det ≠ 0 ∧ pull (mat (g (φ y))) (R y) = eta 4 ∧
      R y *ᵥ e₀ = Y (φ y))) :
    Ev (Anchored g Y L⁻¹ φ R (fun y => Prism.compare L (R y) (jacmat φ y)) z) := by
  filter_upwards [hl,hc,hd,h] with i l c d e using anchored_compare l.ne' c d e

section
variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]
  {a : Hy Lot} {t : Hy Seat}
  (ha : Sweep a) (ht : Ev (t ∈ seats a))

namespace SetUp

include ha ht

omit [Slow] in
lemma patch_sturdy (hz : Ev (z ∈ patchSet a t)) (p : Hy P) :
    Sturdy subp (R r z) (tail r z) (fun _ => cloth a t) p z := by
  have h := (ha.seat_prism ht).here hz
  have l := ha.seat_length ht
  have w := positive_R r_pos z
  unfold cloth Prism.tensor
  refine compare_sturdy l.1 (by ugrow [l.2,mac_subp])
    ⟨.of_forall one_pos,w,Cell.second h.M p,h.mdet,by simpa using h.minv.mono mac_subp⟩
    ⟨.of_forall (tail_pos ..),w,Cell.second (h.jac.mono ?_) p,h.jdet,?_⟩
  · ugrow [l.2,mac_subp]
  · ugrow [h.jinv,l.2,mac_subp]

omit [Early] [Slow] in
lemma patch_arrives (hz : Ev (z ∈ patchSet a t)) :
    Arrives (seats a) (cloth a) t z :=
  Arrives.compare (.const (ha.seat_L ht)) (ha.seat_M ht hz) ((ha.seat_ψ ht hz).jac)
    ((ha.seat_length ht).1.mono fun h => h.ne') ((ha.seat_prism ht).here hz).mdet

lemma patch_scene (hz : Ev (z ∈ patchSet a t)) : OnPatch a t z := by
  have m : Ev (patchSet a t ∈ 𝓝 z) :=
    (Ω_open.and hz).mono fun e => (e.1 ..).mem_nhds e.2
  have k := ha.seat_prism ht
  refine ⟨fun p => patch_sturdy ha ht hz p,patch_arrives ha ht hz,?_,?_⟩
  · intro h hc
    have d : Ev ({y ∈ patchSet a t | OnCone h r y} ∈ 𝓝 z) :=
      (m.and hc).mono fun e => inter_mem e.1 e.2.eventually
    have a : Ev (∀ᶠ y in 𝓝 z, Prism.Aligned (cloth a t y) (bearing h y)) := by
      refine ev_neighborhood d fun y hy => ?_
      exact ((k.here (hy.mono fun e => e.1)).align.and hy).mono fun e => e.1 _ e.2.2
    filter_upwards [hc,a,(patch_sturdy ha ht hz (0 : Hy ℝ)).sound] with i c e s
    exact ⟨s,fan_good _ c.pos,e⟩
  · refine anchored_ev (ha.seat_length ht).1 ((ha.seat_ψ ht hz).cd 3)
      (k.here hz).jdet (ev_neighborhood m fun y hy => ?_)
    have u := k.here hy
    exact u.mdet.and (u.pull.and u.axis)
end SetUp

end

section

variable {Y F : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b : Budget} {l A : Hy ℝ} {n : Hy (P → Y)}

lemma Cell.reparam {g : Hy (Y → X → F)}
    (hg : Cell b l A g (n p) z) (hn : AllJetAt b 1 n p) :
    Cell b l A (fun q => g (n q)) p z :=
  hg.jet.probe (u := fun y => n y.1) (v := Prod.snd)
    (.of_forall rfl) (.of_forall rfl)
    ((Joint.first hn _).sub (.const hn.val)) (jet_center_snd b p 0)

lemma Sturdy.reparam {S : Hy (Y → Co)}
    (hs : Sturdy b l A S (n p) z) (hn : AllJetAt b 1 n p) :
    Sturdy b l A (fun q => S (n q)) p z :=
  ⟨hs.size,hs.width,hs.cell.reparam hn,hs.det,hs.inv⟩

lemma Both.reparam {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {t : Hy I}
    {g : Hy (I → Y → X → F)}
    (hg : Both K g t (n p) z) (hn : AllJetAt b 1 n p) :
    Both K (fun u q => g u (n q)) t p z :=
  hg.probe (Both.first (.fixed fun i => (hn i).cd) z) Arrives.id.snd

lemma Cell.shift {g : Hy (P → X → F)} {φ : Hy (P → X → X)}
    (hg : Cell b l A g p (φ p z)) (hl : Ev (0 < l))
    (hc : Cell b l l (fun q x => φ q x - x) p z) :
    Cell b l A (fun q x => g q (φ q x)) p z := by
  refine hg.probe (x := (p,(0:X))) (u := Prod.fst) (v := fun y => φ y.1 (z+l • y.2))
    hl (.of_forall rfl) (.of_forall (by simp)) (jet_center_fst b p 0) ?_
  have t : AllJetAt b l (fun y =>
      φ y.1 (z+l • y.2) - (z+l • y.2) + l • y.2 - (φ p z - z)) (p,0) := by
    pjet [hc,hc.val,jet_snd_zero (E := X) b p]
  exact t.congr (.of_forall (.of_forall fun _ => by dsimp only; abel))

lemma cell_warp {S T R : Hy (P → Co)} {φ : Hy (P → X → X)}
    (hs : Sturdy b l 1 S p z) (hA : A ≲[b] 1)
    (hs' : Cell b l A (fun q x => S q x - 1) p z)
    (ht : Cell b l A (fun q x => T q x - 1) p (φ p z))
    (hc : Cell b l (l*A) (fun q x => φ q x - x) p z)
    (hw : Ev (∀ᶠ y in 𝓝 (p,z), Warp (S y.1) (T y.1) (R y.1) 1 (φ y.1) y.2)) :
    Cell b l A (fun q x => R q x - 1) p z := by
  have t := ht.shift hs.width (hc.mono (by ugrow [hA]))
  have j := hc.jac_sub_id hs.width
  have j0 : Cell b l 1 (fun q => jacmat (φ q)) p z := by
    have k := (j.mono (B := 1) (by ugrow [hA,hs.width])).add
      (.const (v := 1) (by ugrow []))
    simpa only [sub_add_cancel] using k
  refine Cell.congr (f := fun q x =>
    ((T q (φ q x) - 1) * jacmat (φ q) x + (jacmat (φ q) x - 1) -
      (S q x - 1)) * (S q x)⁻¹)
    (by pjet [t,j0,j,hs',hs.inverse,hs.width]) ?_
  filter_upwards [hw,hs.near_sound] with i w e
  filter_upwards [w,e] with y h d
  have eq := h.near.self_of_nhds.2
  rw [one_smul] at eq
  rw [sub_mul (T _ _),one_mul,sub_add_sub_cancel,sub_sub_sub_cancel_right,← eq,
    sub_mul,mul_assoc,mul_inv_mat d.det,mul_one]

end

lemma radial_comparison (b : Budget) (r : Hy ℝ) {x : Hy X}
    (h : Ev (rad (x-z) ≤ rad z / 100)) :
    R r x ≐[b] R r z := by
  have f {r : ℝ} {x z : X} (h : rad (x-z) ≤ rad z / 100) :
      0 ≤ R r x ∧ 0 ≤ R r z ∧ R r x ≤ 3 * R r z ∧ R r z ≤ 3 * R r x := by
    have g := rad_sub_rad_le z x
    rw [← neg_sub x z,rad_neg] at g
    have := rad_sub_rad_le x z
    have := R_le r x
    have := R_le r z
    have := r_le_R r x
    have := r_le_R r z
    have := rad_le_R r x
    have := rad_le_R r z
    have := abs_nonneg r
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  ugrow [h.mono (fun e => f (r := r) e)]

variable [Bench]

lemma recoil_bounds {b : Budget} {x : Hy ℝ} (hx : Ev (0 < x)) (hx' : x ≲[b] 1) :
    Ev (0 < recoil x) ∧ recoil x ≲[b] x ∧ x^2 ≲[b] recoil x := by
  by_cases w : weak = true
  · simp only [recoil,ite_eq_left w]; ugrow [hx,hx']
  · simp only [recoil,ite_eq_right w]; ugrow [hx,hx']

lemma recoil_mono {b : Budget} {x y : Hy ℝ} (h : x ≲[b] y) :
    recoil x ≲[b] recoil y := by
  by_cases w : weak = true
  · simp only [recoil,ite_eq_left w]; ugrow [h]
  · simp only [recoil,ite_eq_right w]; exact h

lemma nook_open : Ev (IsOpen nook) :=
  .of_forall (isOpen_lt continuous_rad continuous_const)

omit [Bench] in
lemma bearings_open : IsOpen bearings := isOpen_Ioo.preimage continuous_rad

variable [Zoom] [Depth]

lemma center_nook {d : Hy Kit} {i : Hy Lift} (hz : Ev (z ∈ center d i)) :
    Ev (z ∈ nook) :=
  hz.mono fun e => by
    have := e.2
    change rad z < _
    linarith [rad_nonneg z]

variable [Early] [Brief] [Slow]

lemma nook_size (hz : Ev (z ∈ nook)) : Ev (R r z ≤ 2) := by
  have h : Ev (0 < r ∧ r ≤ 1) := by ugrow [r_tick,b_tick]
  filter_upwards [h,δ_tick.1,hz] with i a b c
  change rad z < _ at c
  have v := R_le r z
  rw [abs_of_pos a.1] at v
  linarith

lemma nook_R (hz : Ev (z ∈ nook)) : R r z ≲[subp] 1 := by
  ugrow [positive_R r_pos z,nook_size hz]

lemma tail_nook (hz : Ev (z ∈ nook)) : tail r z ≐[subp] 1 := by
  have t : Ev (1 ≤ tail r z ∧ tail r z ≤ Real.exp (2 / √2)) :=
    (nook_size hz).mono fun e =>
      ⟨one_le_tail .., Real.exp_le_exp.mpr (by gcongr)⟩
  ugrow [t]

namespace SetUp

variable {a : Hy Lot} {t : Hy Seat} {v : Hy N}
  (ha : Sweep a) (ht : Ev (t ∈ seats a)) (hv : Ev (v ∈ bearings))
include ha ht

lemma patch_waver (hz : Ev (z ∈ center (useKit a t) (lift0 t))) (p : Hy P) :
    Waver subp (R r z) (recoil (R r z)) (fun _ => cloth a t) p z :=
  ⟨(patch_sturdy ha ht (hz.mono fun e => e.1) p).changeSize (.of_forall one_pos)
      (tail_nook (center_nook hz)),
   (recoil_bounds (positive_R r_pos z) (nook_R (center_nook hz))).1.mono (fun h => h.ne'),
   Cell.second (((ha.seat_prism ht).close hz).compare.mono_budget mac_subp) p⟩

include hv

private lemma plane_scene (hz : Ev (z ∈ nook)) :
    Sturdy subp 1 1 (screenCo a t) v z ∧
    Waver subp (R r z) (recoil (R r z)) (screenCo a t) v z ∧
    Both (seats a) (screenCo a) t v z ∧
    Ev ((sheet (dir v)).Ride (screenCo a t v) z) ∧
    Ev (Anchored (useKit a t).g (pole (useKit a t))
      ((useKit a t).vertex (lift0 t)).L⁻¹ ((patch a t).plane v)
      ((patch a t).planeM v) (screenCo a t v) z) := by
  have k := ha.seat_prism ht
  have l := ha.seat_length ht
  have h := k.plane hv hz
  have one : Ev ((0:ℝ) < 1) := .of_forall one_pos
  have hφ : Cell subp 1 ((useKit a t).vertex (lift0 t)).L (patch a t).plane v z :=
    Cell.unit.mpr (h.plane.mono_budget mac_subp)
  have s : Sturdy subp 1 1 (screenCo a t) v z := by
    unfold screenCo Prism.planeTensor
    refine compare_sturdy l.1 (by ugrow [l.2,mac_subp])
      ⟨one,one,Cell.unit.mpr (h.planeM.mono_budget mac_subp),h.mdet,
       by simpa using h.minv.mono mac_subp⟩
      ⟨one,one,(hφ.jac one).mono (by ugrow [l.2,mac_subp]), h.jdet,
       by ugrow [h.jinv,l.2,mac_subp]⟩
  have hr := nook_R hz
  have rp := positive_R r_pos z
  have hvz : Ev ((v,z) ∈ bearings ×ˢ nook) := hv.and hz
  have mem : Ev (nook ∈ 𝓝 z) := (nook_open.and hz).mono fun e => e.1.mem_nhds e.2
  refine ⟨s, ⟨s.shrink rp hr, (recoil_bounds rp hr).1.mono (fun e => e.ne'),
    h.compare.mono_budget mac_subp⟩, ?_, ?_, ?_⟩
  · have f : Both (seats a) (fun u => (patch a u).plane) t v z :=
      ha.seat_plane ht hvz
    exact Arrives.compare (.const (ha.seat_L ht)) (ha.seat_planeM ht hvz) f.jac
      (l.1.mono fun e => e.ne') h.mdet
  · have e : Ev (∀ᶠ y in 𝓝 z, Prism.Aligned (screenCo a t v y) (dir v)) :=
      ev_neighborhood mem fun _ g => (k.plane hv g).align
    filter_upwards [s.sound,e,hv] with i d g u
    have nv : v ≠ 0 := by
      intro ne
      have : 1/2 < rad v := u.1
      rw [ne,rad_zero] at this
      norm_num at this
    exact ⟨d,sheet_good (rad_eq_one.mp (rad_dir nv)) _,g⟩
  · refine anchored_ev l.1 (hφ.fix.cd one 3) h.jdet (ev_neighborhood mem fun _ e => ?_)
    have w := k.plane hv e
    exact w.mdet.and (w.pull.and w.axis)

omit hv

variable {n : Hy (P → N)} (hn : AllJetAt subp 1 n p) (hm : Ev (n p ∈ bearings))

structure StageSheet (a : Hy Lot) (t : Hy Seat) (n : Hy (P → N)) (p : Hy P)
    (z : Hy X) : Prop where
  mem : Ev (t ∈ seats a)
  w : AllJetAt subp 1 (fun q => dir (n q)) p
  sturdy : Sturdy subp 1 1 (sheetCo n a t) p z
  waver : Waver subp (R r z) (recoil (R r z)) (sheetCo n a t) p z
  both : Both (seats a) (sheetCo n a) t p z
  ride : Ev ((sheet (dir (n p))).Ride (sheetCo n a t p) z)

include hn hm in
lemma sheet_scene (hz : Ev (z ∈ nook)) : StageSheet a t n p z := by
  have e : Ev (1/2 < rad (n p)) := hm.mono fun h => h.1
  obtain ⟨s,w,f,g,_⟩ := plane_scene ha ht hm hz
  refine ⟨ht,jet_dir hn (by ugrow [e]) (by ugrow [e]),s.reparam hn,
    ⟨w.toSturdy.reparam hn,w.nonzero,w.change.reparam hn⟩,
    f.reparam hn,g⟩

omit ha ht in
private lemma center_mem (hz : Ev (z ∈ center (useKit a t) (lift0 t))) :
    Ev (center (useKit a t) (lift0 t) ∈ 𝓝 z) :=
  (Ω_open.and hz).mono fun h =>
    ((h.1 _ _).inter (isOpen_lt continuous_rad continuous_const)).mem_nhds h.2

include hv in
private lemma warp (hz : Ev (z ∈ center (useKit a t) (lift0 t))) :
    Ev (Warp (cloth a t) (screenCo a t v) (sheetRot id a t v) 1 (sheetPath id a t v) z) := by
  have k := ha.seat_prism ht
  have m := (k.through hv hz).mem
  have q := (patch_scene ha ht (hz.mono fun e => e.1)).anchored
  have s := (plane_scene ha ht hv m).2.2.2.2
  have c : Both (seats a) (sheetPath id a) t v z := ha.seat_into ht (hv.and hz)
  have e : Ev ((patch a t).ψ =ᶠ[𝓝 z] (patch a t).plane v ∘ sheetPath id a t v) :=
    ev_neighborhood (center_mem hz) fun _ hy => (k.through hv hy).maps.mono fun e => e.symm
  filter_upwards [q,s,c.fix.cd 3,e] with i h j d r
  exact warp_of_pair h j d r

include hv in
private lemma bridge (hz : Ev (z ∈ center (useKit a t) (lift0 t))) :
    SheetBridge a t id v z := by
  have k := ha.seat_prism ht
  have m := k.through hv hz
  have h : Cell subp (R r z) (R r z ^ 3) (fun q y => sheetPath id a t q y - y) v z :=
    m.err.mono_budget mac_subp
  have c : Both (seats a) (sheetPath id a) t v z := ha.seat_into ht (hv.and hz)
  refine ⟨warp ha ht hv hz,m.mem,h,?_,c,?_⟩
  · have hs := patch_waver ha ht hz v
    have t1 := (plane_scene ha ht hv m.mem).2.1
    have r1 := nook_R (center_nook hz)
    have r2 := recoil_bounds (positive_R r_pos z) r1
    have e := radial_comparison subp r m.near
    refine cell_warp hs.toSturdy (by ugrow [r1,r2]) hs.change
      ((t1.change.shrink (positive_R r_pos _) e.2).mono (recoil_mono e.1))
      (φ := sheetPath id a t) (h.mono (by ugrow [r2])) ?_
    have v0 : Ev ((bearings ×ˢ center (useKit a t) (lift0 t)) ∈ 𝓝 (v,z)) :=
      (hv.and (center_mem hz)).mono fun h => prod_mem_nhds (bearings_open.mem_nhds h.1) h.2
    exact ev_neighborhood v0 fun _ g => warp ha ht (g.mono fun e => e.1) (g.mono fun e => e.2)
  · have q := (Arrives.id (K := seats a) (t := t) (x := (v,z))).fst
    have b := (q.prodMk c).andThen (ha.seat_planeM ht (hv.and m.mem))
    exact (b.minv (k.plane hv m.mem).mdet).mm
      (Both.second (ha.seat_M ht (hz.mono fun e => e.1)) v)

include hn hm in
lemma sheet_bridge (hz : Ev (z ∈ center (useKit a t) (lift0 t))) :
    SheetBridge a t n p z := by
  have g := bridge ha ht hm hz
  exact ⟨g.warp,g.mem,g.path.reparam hn,g.rot.reparam hn,
    g.path_both.reparam hn,g.rot_both.reparam hn⟩

end SetUp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
