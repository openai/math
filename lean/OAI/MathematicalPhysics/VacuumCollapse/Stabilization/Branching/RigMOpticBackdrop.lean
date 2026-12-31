module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Foundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Phase.RigMPotentialPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.WaveFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Background geometry in the macroscopic regime

For the optical estimates, we use estimates on the smooth station at
macroscopic points (radius of order one). Here we organize certain uses
of compactness and regular algebraic operations. Also handle vertex frames
and time orientation.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching

open _root_.Set _root_.Filter Topology _root_.Matrix
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- Sliced condition is closed as long as determinant and time condition
stay nondegenerate. -/
lemma sliced_closure {n : ℕ} [NeZero n] {g : Mat n n}
    (h : g ∈ closure {g | Sliced g}) (hd : g.det ≠ 0)
    (ht : g⁻¹ 0 0 ≠ 0) : Sliced g := by
  have hs : g.IsSymm := closure_minimal (fun _ hg => hg.isSymm) isClosed_isSymm h
  have hl : g⁻¹ 0 0 < 0 := by
    apply lt_of_le_of_ne _ ht
    have : NeBot (𝓝[{g | Sliced g}] g) := mem_closure_iff_nhdsWithin_neBot.mp h
    have ht' : Tendsto id (𝓝[{g | Sliced g}] g) (𝓝 g) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ((ht'.matrix_inv hd).matrix_elem 0 0) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using hx.inv_neg.le
  have hn v (hv : v 0 = 0) : 0 ≤ bil g v v := by
    obtain rfl | hv' := eq_or_ne v 0
    · exact (bil_zero_left ..).ge
    exact closure_minimal (fun _ hx => (hx.bil_pos hv hv').le)
      (show IsClosed {x | 0 ≤ bil x v v} from isClosed_le continuous_const (by unfold bil; fun_prop)) h
  let u := g⁻¹ *ᵥ Pi.single 0 1
  have hu : u 0 < 0 := by unfold u; rw [mulVec_single_one]; exact hl
  have hu' (v) : bil g u v = v 0 := by
    unfold u; rw [bil_raise_left hs hd, single_one_dotProduct]
  refine sliced_of_pos hs ((hu' _).trans_lt hu) fun v hv hv' => lt_of_le_of_ne (hn v hv) ?_
  intro e
  let w := bilOrth g u (g⁻¹ *ᵥ v)
  have hw : w 0 = 0 := by
    rw [← hu' w]
    exact bil_bilOrth ((hu' _).trans_lt hu).ne _
  have hp : 0 < bil g v w := by
    unfold w
    rw [hs.bil_comm, bilOrth, bil_sub_left, bil_smul_left,
      hu' v, hv, mul_zero, sub_zero, bil_raise_left hs hd]
    rw [← rad_sq]; exact sq_pos_of_pos (rad_pos_iff.mpr hv')
  specialize hn (((-1 - bil g w w) / (2 * bil g v w)) • v + w) (by simp [hw,hv])
  rw [bil_add_self hs, bil_smul_smul, bil_smul_left, ←e, mul_zero] at hn
  have hcoef := div_mul_cancel₀ (-1 - bil g w w) (by positivity : 2 * bil g v w ≠ 0)
  linarith only [hn, hcoef]

namespace Ultra
open SmoothBranching.Ultra

/-! ### Shadow conversions -/

variable {E F : Type*} {k : ℕ} {a b x y : Hy E} {s : Set E}

section
variable [TopologicalSpace E] [TopologicalSpace F]

lemma Halo.extract_st (h : Halo k s x) :
    ∃ a : Hy E, NearStd k a x ∧ Ev (a ∈ s) :=
  let ⟨a, ha, hm, h⟩ := h
  ⟨a, ⟨ha,h⟩, hm⟩

namespace NearStd
open SmoothBranching.Ultra.NearStd

lemma halo_st (h : NearStd k a x) (hm : Ev (a ∈ s)) : Halo k s x :=
  ⟨_, h.std, hm, h.near⟩

lemma mem_st [T2Space E] (h : NearStd k a x) (hx : Halo k s x) :
    Ev (a ∈ s) := hx.lift_mem h.std h.near

lemma closed_st (h : NearStd k a x) (hs : IsClosed s) (hx : Ev (x ∈ s)) :
    Ev (a ∈ s) := by
  by_contra hh
  apply ev_not.mp (h.ev (.const (· ∉ s)) _) hx
  exact (ev_not.mpr hh).mono fun h => hs.isOpen_compl.mem_nhds h

lemma open_st (h : NearStd k a x) (hs : IsOpen s) (ha : Ev (a ∈ s)) :
    Ev (x ∈ s) := (h.halo_st ha).mem hs

lemma le_st [Preorder E] [OrderClosedTopology E] (hx : NearStd k a x) (hy : NearStd k b y)
    (h : Ev (x ≤ y)) : Ev (a ≤ b) :=
  (hx.prod hy).closed_st (isClosed_le continuous_fst continuous_snd) h

lemma eq_st [T2Space E] (hx : NearStd k a x) (hy : NearStd k b y)
    (h : Ev (x = y)) : Ev (a = b) :=
  nearAt_unique hx.std hy.std (hx.congr h).near hy.near

lemma at_st (h : NearStd k a x) (f : E → F) (hf : Ev (ContinuousAt f a)) :
    NearStd k (f a) (f x) :=
  h.map (.const f) hf

lemma lt_st [LinearOrder E] [OrderClosedTopology E] (hx : NearStd k a x) (hy : NearStd k b y)
    (h : Ev (a < b)) : Ev (x < y) :=
  (hx.prod hy).open_st (isOpen_lt continuous_fst continuous_snd) h

end NearStd
end

open SmoothBranching.Ultra.Budget

section
variable [NormedAddCommGroup E]

lemma NearStd.ne_st (h : NearStd k a x) (hb : 1 ≲[level k] ‖x‖) : Ev (a ≠ 0) :=
  h.mem_st ((h.halo_st (.of_forall (mem_univ _))).punctured hb)

lemma NearStd.unit_st (h : NearStd k a x) (ha : Ev (a ≠ 0)) : ‖x‖ ≐[level k] 1 :=
  (h.map_const continuous_norm).order_one (ha.mono norm_ne_zero_iff.mpr)

lemma Halo.unit_st (h : Halo k {y|y ≠ 0} x) : ‖x‖ ≐[level k] 1 :=
  let ⟨_, ha, hm⟩ := h.extract_st
  ha.unit_st hm

lemma Halo.of_unit_st [ProperSpace E] (h : ‖x‖ ≐[level k] 1) :
    Halo k {y|y ≠ 0} x :=
  (Halo.univ_of_norm h.1).punctured h.2

end

lemma NearStd.ne_real_st {x a : Hy ℝ} (h : NearStd k a x) (hb : x ≐[level k] 1) :
    Ev (a ≠ 0) :=
  h.ne_st (by simp only [Real.norm_eq_abs]; ugrow [hb])

end Ultra

namespace Rig.Optic
open scoped SmoothBranching.FilterAll
open SmoothBranching.Rig
open Branching.Ultra SmoothBranching.Ultra SmoothBranching.Rig.Zoom SmoothBranching.Cyl

/-! ### Sliced with macroscopic slack -/

/-- Sliced macroscopically. -/
structure Sound (G : Hy (Mat 4 4)) : Prop where
  halo : Halo 2 {g | Sliced g} G
  symm : Ev (G.IsSymm)

namespace Sound

variable {G H : Hy (Mat 4 4)}

lemma bound (h : Sound G) : ‖G‖ ≲[mac] 1 := h.halo.bound

lemma perturb (h : Sound G) (hs : Ev (H.IsSymm)) (he : ‖H - G‖ ≺[mac] 1) : Sound H :=
  ⟨h.halo.perturb_norm he, hs⟩

lemma sliced (h : Sound G) : Ev (Sliced G) := by
  have hh : Ev (G.IsSymm → Sliced G) := h.halo.ev fun _ h => Sliced.eventually_symm h
  exact filter_all _ => (¡hh) ¡(h.symm)

lemma of_bounds (hs : Ev (Sliced G)) (hb : ‖G‖ ≲[mac] 1)
    (hd : G.det ≐[mac] 1) (ht : G⁻¹ 0 0 ≐[mac] 1) : Sound G := by
  obtain ⟨A, h⟩ := NearStd.of_bounded hb
  refine ⟨h.halo_st ?_, hs.mono fun h => h.isSymm⟩
  have hc : Ev (A ∈ closure {g | Sliced g}) :=
    h.closed_st isClosed_closure (hs.mono fun h => subset_closure h)
  have hd' := (h.map_const continuous_id'.matrix_det).ne_real_st hd
  have ht' := (h.at_st (fun g => g⁻¹ 0 0)
    (hd'.mono fun hd => (tendsto_id.matrix_inv hd).matrix_elem ..)).ne_real_st ht
  exact filter_all _ => sliced_closure ¡hc ¡hd' ¡ht'

lemma det (h : Sound G) : G.det ≐[mac] 1 := by
  obtain ⟨A,h,m⟩ := h.halo.extract_st
  exact (h.map_const continuous_id'.matrix_det).order_one (m.mono fun h => h.det_ne)

lemma lapse (h : Sound G) : G⁻¹ 0 0 ≐[mac] 1 := by
  obtain ⟨A,h,m⟩ := h.halo.extract_st
  exact (h.at_st (fun g => g⁻¹ 0 0)
    (m.mono fun h => (tendsto_id.matrix_inv h.det_ne).matrix_elem ..)).order_one
      (m.mono fun h => h.inv_neg.ne)

end Sound

lemma RawJet.bound_z {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : Budget} {A s : Hy ℝ} {f : Hy (V 4 → E)} {z : Hy (V 4)}
    (h : RawJet β A s f z) : ‖f z‖ ≲[β] A := by
  simpa only [Raw, smul_zero, add_zero] using h.val

lemma Background.sound {p : Hy ℕ} {g : Hy Fabric} (h : Background p g)
    (z : Hy (V 4)) (hz : Ev (z ∈ X)) :
    Sound (met g z) := by
  refine .of_bounds (filter_all _ => (¡(h.good)) _ ¡hz) ?_ (h.det z hz) (h.lapse z hz)
  obtain ⟨_, h⟩ := NearStd.of_bounded (h.jet z hz).bound_z
  exact (h.map_const EAlg.mat.continuous).bound_norm

lemma Background.halo {p : Hy ℕ} {g : Hy Fabric} (h : Background p g)
    (z : Hy (V 4)) (hz : Ev (z ∈ X)) :
    Halo 2 {G | Sliced G} (met g z) := (h.sound z hz).halo

/-! ### Vertex frames -/

/-- A vertex frame, without the separate conformal length. -/
structure Ortho (G F : Mat 4 4) : Prop where
  sliced : Sliced G
  eqn : pull G F = eta 4
  orient : 0 ≤ F 0 0

namespace Ortho

variable {G F : Mat 4 4} (h : Ortho G F)
include h

lemma det : F.det ≠ 0 :=
  (pull_det_ne_iff.mp (h.eqn.symm ▸ (sliced_eta _).det_ne)).2

lemma pull_back : pull (eta 4) F⁻¹ = G := by rw [← h.eqn, pull_pull_inv _ h.det]

lemma pull_dual : pull (eta 4) Fᵀ = G⁻¹ := by
  rw [pull, transpose_transpose, ← h.pull_back, inv_pull, inv_eta, mat_inv_inv h.det]

lemma rad_lt : rad (sp (F 0)) < F 0 0 := by
  have hh := h.sliced.bil_neg_single
  rw [← h.pull_dual, bil_pull, mulVec_single_one] at hh
  change bil (eta 4) (F 0) (F 0) < 0 at hh
  rw [bil_eta, ← rad_sq, ← sq] at hh
  exact lt_of_pow_lt_pow_left₀ 2 h.orient (by linarith only [hh])

lemma future : 0 < F 0 0 := (rad_nonneg _).trans_lt h.rad_lt

lemma waveFrame : Bichar.WaveFrame (eta 4) G F :=
  .of_eta h.sliced zero_lt_one (by rw [one_smul, h.eqn]) h.future

end Ortho

structure BasisOK (G F : Hy (Mat 4 4)) : Prop where
  sound : Sound G
  actual : Ev (Ortho G F)
  bound : ‖F‖ ≲[mac] 1

namespace BasisOK

variable {G F : Hy (Mat 4 4)} (h : BasisOK G F)
include h

lemma halo : Halo 2 {x | Ortho x.1 x.2} (G, F) := by
  obtain ⟨G',hg,hs⟩ := h.sound.halo.extract_st
  obtain ⟨F',hf⟩ := NearStd.of_bounded h.bound
  have he := ((hg.prod hf).map_const
    (show Continuous (fun x => pull x.1 x.2) by unfold pull; fun_prop)).eq_st (.const (eta 4))
      (h.actual.mono Ortho.eqn)
  have hp := (NearStd.const 0).le_st (hf.map_const
    (show Continuous (fun x => x 0 0) by fun_prop)) (h.actual.mono Ortho.orient)
  exact (hg.prod hf).halo_st (filter_all _ => ⟨¡hs, ¡he, ¡hp⟩)

lemma det : F.det ≐[mac] 1 := by
  obtain ⟨_,h,hm⟩ := h.halo.extract_st
  exact (h.snd.map_const continuous_id'.matrix_det).order_one (hm.mono Ortho.det)

lemma inv_bound : ‖F⁻¹‖ ≲[mac] 1 := by
  obtain ⟨_,h,hm⟩ := h.halo.extract_st
  exact (h.snd.at_st _ (hm.mono fun h => tendsto_id.matrix_inv h.det)).bound_norm

lemma time : Halo 2 {t | rad (sp t) < t 0} (F 0) :=
  h.halo.map (f := fun x => x.2 0) (fun _ _ => by fun_prop) fun _ h => Ortho.rad_lt h

end BasisOK

attribute [local fun_prop] continuous_rad continuous_sp

lemma temporal_of_halo [Zoom] [Early] {t : Hy (V 4)}
    (h : Halo 2 {s | rad (sp s) < s 0} t) :
    Phase.Temporal t := by
  obtain ⟨_,h,m⟩ := h.extract_st
  have hp := h.map_const (show Continuous (fun x => x 0 - rad (sp x)) by fun_prop)
  refine ⟨h.open_st (isOpen_lt (by fun_prop) (by fun_prop)) m,
    (hp.order_one (m.mono fun hm => (sub_pos.mpr hm).ne')).2.mono mac_subp,
    h.bound_norm.mono mac_subp⟩

namespace Foundation

variable {d : Hy Kit} (h : Foundation d) {i : Hy Lift} (hi : Ev (d.has i))
include h hi

lemma vg : Ev (Vertex.Good (met d.g) (d.vertex i)) :=
  filter_all _ => (¡(h.vertex)) _ ¡hi

lemma vx : Ev ((d.vertex i).x ∈ X) := (h.vg hi).mono Vertex.Good.mem

lemma basis : BasisOK (met d.g (d.vertex i).x) (d.vertex i).E := by
  have hs := h.g.sound _ (h.vx hi)
  exact ⟨hs, filter_all _ => ⟨¡(hs.sliced), (¡(h.vg hi)).pull, (¡(h.vg hi)).future.le⟩,
    h.frame _ hi⟩

lemma temporal [Zoom] [Early] : Phase.Temporal ((d.vertex i).E 0) :=
  temporal_of_halo (h.basis hi).time

end Foundation

/-! ## Working region at macroscopic scale -/

section Vector

variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma rad_norm (x : Hy (V n)) : Ev (0 ≤ rad x) ∧ rad x ≐ ‖x‖ := by
  have h : Ev (‖x‖ ≤ rad x ∧ rad x ≤ √n * ‖x‖) :=
    .of_forall ⟨norm_le_rad _, rad_le _⟩
  ugrow [h]

/-- A vector with magnitude one up to macroscopic constants. -/
def Solid (x : Hy E) : Prop := ‖x‖ ≐[mac] 1

namespace Solid

variable {x y : Hy E}

lemma size (h : Solid x) : ‖x‖ ≐[mac] 1 := h

lemma bound (h : Solid x) : ‖x‖ ≲[mac] 1 := h.size.1

lemma pos (h : Solid x) : Ev (0 < ‖x‖) := by ugrow [h.size]

lemma nz (h : Solid x) : Ev (x ≠ 0) := h.pos.mono norm_pos_iff.mp

lemma perturb (h : Solid x) (hd : ‖y - x‖ ≺[mac] 1) : Solid y := by
  have h' : Ev (|‖y‖ - ‖x‖| ≤ ‖y - x‖) := .of_forall (abs_norm_sub_norm_le ..)
  unfold Solid
  ugrow [h', h.size, hd]

lemma congr (h : Solid x) (he : Ev (x = y)) : Solid y :=
  h.perturb (by
    have : Ev (‖y - x‖ = 0) := filter_all _ => by rw [¡he, sub_self, norm_zero]
    ugrow [this])

lemma halo [ProperSpace E] (h : Solid x) : Halo 2 {y|y ≠ 0} x := .of_unit_st h

variable {z : Hy (V n)}

lemma radius (h : Solid z) : rad z ≐[mac] 1 := by ugrow [h.size, rad_norm z]

lemma rpos (h : Solid z) : Ev (0 < rad z) := h.nz.mono rad_pos_iff.mpr

lemma of_radius (h : rad z ≐[mac] 1) : Solid z := by
  unfold Solid; ugrow [h, rad_norm z]

lemma of_sphere (h : Ev (rad z = 1)) : Solid z := of_radius (by ugrow [h])

lemma direction (h : Ev (z ≠ 0)) : Solid (dir z) := of_sphere (h.mono rad_dir)

lemma smul [NormedSpace ℝ E] (h : Solid x) {a : Hy ℝ} (ha : a ≐[mac] 1) :
    Solid (a • x) := by
  simp only [Solid, norm_smul, Real.norm_eq_abs]; ugrow [h.size, ha]

end Solid

structure Width (B : Hy ℝ) : Prop where
  one : Ev (1 ≤ B)
  bound : B ≲[mac] 1

namespace Width

variable {B a : Hy ℝ}

lemma size (h : Width B) : B ≐[mac] 1 := by ugrow [h.one,h.bound]

lemma pos (h : Width B) : Ev (0 < B) := by ugrow [h.one]

lemma range (h : Width B) (ha : Ev (a ∈ Icc B⁻¹ B)) :
    Ev (0 < a) ∧ a ≐[mac] 1 := by
  simp only [mem_Icc] at ha
  ugrow [ha,h.pos,h.size]

lemma solid {z : Hy (V n)} (h : Width B) (hz : Ev (rad z ∈ Icc B⁻¹ B)) : Solid z :=
  .of_radius (h.range hz).2

end Width

end Vector

/-- A spacetime position with room in our working region. -/
structure Stage (cap : Hy ℝ) (z : Hy (V 4)) : Prop where
  solid : Solid z
  pos : Ev (lat z < cap)
  margin : 1 ≲[mac] cap - lat z

namespace Stage

variable {cap : Hy ℝ} {y z : Hy (V 4)}

lemma of_window {B : Hy ℝ} (hw : Width B)
    (hz : Ev (z ∈ Flight.work (cap - B⁻¹) ∧ rad z ∈ Icc B⁻¹ B)) :
    Stage cap z := by
  have hm : Ev (B⁻¹ ≤ cap - lat z) := hz.mono fun h => le_sub_comm.mp h.1.2
  have hp : Ev (0 < B⁻¹) := hw.pos.mono inv_pos.mpr
  exact ⟨hw.solid hz.right, filter_all _ => sub_pos.mp ((¡hp).trans_le ¡hm),
    by ugrow [hp,hm,hw.size]⟩

lemma mem (h : Stage cap z) : Ev (z ∈ X) := h.solid.nz

lemma bound (h : Stage cap z) : ‖z‖ ≲[mac] 1 := h.solid.bound

lemma congr (h : Stage cap z) (he : Ev (z = y)) : Stage cap y :=
  ⟨h.solid.congr he, filter_all _ => by rw [←¡he]; exact ¡(h.pos),
    h.margin.trans (.of_ev_eq (he.mono fun he => by rw [he]))⟩

lemma perturb (h : Stage cap z) (hd : ‖y - z‖ ≺[mac] 1) : Stage cap y := by
  obtain ⟨z₀,hz,m⟩ := h.solid.halo.extract_st
  have hy := hz.of_close (y := y) (by simpa only [dist_eq_norm] using hd)
  have hc := m.mono fun hm => (contDiffAt_lat (k := 0) hm).continuousAt
  have hd' : (cap - lat y) - (cap - lat z) ≺[mac] 1 := by
    have he : Ev ((cap - lat y) - (cap - lat z) =
        (lat z - lat z₀) - (lat y - lat z₀)) := .of_forall (by intro; ring)
    have hz' := (hz.at_st lat hc).close
    have hy' := (hy.at_st lat hc).close
    simp only [Real.dist_eq] at hz' hy'
    ugrow [he,hz',hy']
  have hp := h.pos.mono sub_pos.mpr
  have hp' : Ev (0 < cap - lat y) := by ugrow [hd', hp, h.margin]
  exact ⟨h.solid.perturb hd,hp'.mono sub_pos.mp,by ugrow [hd',h.margin]⟩

end Stage

namespace Foundation

lemma representative {d : Hy Kit} (h : Foundation d) {z : Hy (V 4)} (hz : Ev (z ∈ X)) :
    ∃ j : Hy ℤ, Solid (dy (j * d.period) z) := by
  have hrep : Ev (∃ j : ℤ,
      1 ≤ rad (dy (j * d.period) z) ∧ rad (dy (j * d.period) z) ≤ 2 ^ d.period) := by
    filter_upwards [hz,h.positive] with i hz hp
    simpa only [mem_band_iff, mem_Icc, Real.exp_zero, zero_add, exp_shift, zpow_natCast]
      using exists_dy_mem_band hz 0 (Int.natCast_pos.mpr hp)
  obtain ⟨j,hj⟩ := ev_exists.mp hrep
  exact ⟨j,.of_radius (by ugrow [hj,h.period])⟩

end Foundation

/-! ## Relative distance -/

lemma rel_le_add_one (d : Kit) (s : ℝ) (z : V 4) : d.rel s z ≤ s + 1 := by
  obtain hz|hz := eq_or_ne z 0
  · simp [hz,Kit.rel]
  exact add_le_add (le_refl _) ((div_le_one (rad_pos_iff.mpr hz)).mpr
    ((d.distTo_le z).trans (norm_le_rad z)))

lemma rel_cont (d : Kit) (s : ℝ) {z} (hz : z ∈ X) : ContinuousAt (d.rel s) z := by
  have h : Continuous d.distTo := Metric.continuous_infDist_pt _
  exact continuousAt_const.add (h.continuousAt.div continuous_rad.continuousAt
    (rad_pos_iff.mpr hz).ne')

section

variable [Zoom] [Depth] [Early] [Slow]

lemma rel_tick (d : Hy Kit) (z : Hy (V 4)) :
    Ev (0 < d.rel r z ∧ r ≤ d.rel r z) ∧ d.rel r z ≲ 1 := by
  have h : Ev (r ≤ d.rel r z ∧ d.rel r z ≤ r + 1) :=
    .of_forall ⟨Kit.scale_le_rel .., rel_le_add_one ..⟩
  ugrow [h,r_pos,r_lt]

omit [Slow] in
lemma distTo_tick (d : Hy Kit) {z : Hy (V 4)} (hz : Solid z) :
    Ev (0 ≤ d.distTo z) ∧ d.rel r z ≐[mac] (r + d.distTo z) := by
  have h : Ev (0 ≤ d.distTo z) := .of_forall (Kit.distTo_nonneg ..)
  unfold Kit.rel
  ugrow [h,r_pos,hz.rpos,hz.radius]

variable {d : Hy Kit} {y z : Hy (V 4)}

lemma rel_move (hz : Solid z) (hy : Solid y) :
    d.rel r y - d.rel r z ≲[mac] ‖y-z‖ := by
  have hr : rad y - rad z ≲[mac] ‖y-z‖ := by
    have h : Ev (|rad y - rad z| ≤ rad (y-z)) := .of_forall (abs_rad_sub_rad_le ..)
    ugrow [h,rad_norm (y-z)]
  have hd : Ev (|d.distTo y - d.distTo z| ≤ ‖y-z‖) := .of_forall (Kit.abs_distTo_sub_le ..)
  have he : Ev (d.rel r y - d.rel r z = ((d.distTo y - d.distTo z)
      - (rad y - rad z) * (d.rel r z - r)) / rad y) := by
    filter_upwards [hy.rpos,hz.rpos] with i hy hz
    unfold Kit.rel
    field_simp
    ring
  ugrow [he,hr,hd,hy.radius,rel_tick d z,r_pos,r_lt]

lemma rel_near (hz : Solid z) (hd : ‖y-z‖ ≺[mac] d.rel r z) :
    d.rel r y ≐[mac] d.rel r z := by
  have hy := hz.perturb (y := y) (by ugrow [hd,rel_tick d z])
  ugrow [hd,rel_move (d := d) hz hy]

omit [Slow]

lemma rel_at (hz : Solid z) {i : Hy Lift} (hi : Ev (d.big i)) :
    d.rel r z ≲[mac] (r + ‖z - (d.vertex i).x‖) := by
  have h := hi.mono fun hi => d.distTo_le_vertex hi z
  ugrow [h,distTo_tick d hz,r_pos]

lemma rel_witness (d : Hy Kit) (hz : Solid z) :
    1 ≲[mac] d.rel r z ∨
      ∃ i : Hy Lift, Ev (d.big i) ∧ (r + ‖z - (d.vertex i).x‖) ≐[mac] d.rel r z := by
  have hw := r_pos.mono fun h => d.distTo_approx (z := z) (lt_add_of_pos_left _ h)
  rcases ev_or.mp hw with h|h
  · left; ugrow [h,distTo_tick d hz,hz.size]
  obtain ⟨i,h⟩ := ev_exists.mp h
  right
  refine ⟨i,h.left,?_,rel_at hz h.left⟩
  ugrow [h.right,distTo_tick d hz,r_pos]

lemma rel_lower {β : Budget} (bm : mac ≤ β) (hz : Solid z) {A : Hy ℝ}
    (hb : A ≲[β] 1)
    (h : ∀ i : Hy Lift, Ev (d.big i) → A ≲[β] (r + ‖z - (d.vertex i).x‖)) :
    A ≲[β] d.rel r z := by
  rcases rel_witness d hz with h' | ⟨i,hi,h'⟩
  · exact hb.trans (h'.mono bm)
  · exact (h i hi).trans (h'.1.mono bm)

end

end Rig.Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
