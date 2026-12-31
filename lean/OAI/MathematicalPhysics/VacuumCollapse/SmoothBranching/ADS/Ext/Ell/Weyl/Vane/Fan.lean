module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Vane.Arch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Morn

/-!
# Circularization through the axis in the zoom field

Adds metric geometry and prices to the meridian-path argument. We work in
the regular frame: no losses to estimate the shift on paths staying away from
the axis, and the Schur complement matches to the high precision **everywhere**.

Compare ADS rattach, “Stationary coordinates and normalization”.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Vane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Cal Orbit Filter
open scoped ZoomCalc.Fast ZoomCalc.Fast.Table Matrix
open scoped Reel

variable [Zoom]
open Drum

variable {w p : ℝ} {u : Set Space} {x : Plane} {z : Space} {g : Harbor.Pot}

def hook (g : Harbor.Pot) : Form := slide ∘ slice g

/-- Shift differential matrix. -/
def band (g : Harbor.Pot) : Form :=
  fun x => Matrix.of ![(hook g x) 0, fun i => Slot.divide (fun x => hook g x 1 i) x]

def flag (g : Harbor.Pot) : Harbor.Shift :=
  fun z => let a := arch (band g) (spoke z); (a 0, a 1)

/-- Mounted domain. -/
structure Tent (w : ℝ) (u : Set Space) : Prop extends Rim w (edge ⁻¹' u) where
  patch : Pad w u
  axial (s : K) : Set.MapsTo (AxK.rot s) u u
  time (t : K) : Set.MapsTo (AxK.shiftT t) u u
  rev : Set.MapsTo AxK.rev u u

structure Fan (w : ℝ) (u : Set Space) (g : Harbor.Pot) : Prop
    extends Tent w u, Sail w u g where
  toric : ∀ ⦃x⦄, x ∈ u → AxK.ToricAt g x
  odd : ∀ ⦃x⦄, x ∈ u → AxK.ReversibleAt g x
  price : ∀ ⦃x⦄, x ∈ u → Price 0 (g x)
  det : ∀ ⦃x⦄, x ∈ u → Low 0 (g x).det
  symm : ∀ ⦃x⦄, x ∈ u → (g x).IsSymm
  vacuum : ∀ ⦃x⦄, x ∈ u → EE.Spot.ricci g x = 0
  firm : ∀ ⦃x⦄, edge x ∈ u → Firm (slice g x)
  low : ∀ ⦃x⦄, edge x ∈ u → Low 0 (gram (slice g x)).det

def sill (w : ℝ) (u : Set Space) := east w (edge ⁻¹' u)

section Seat
open AxK

def seat (t φ : K) (x : Plane) : Space := AxK.rot φ (shiftT t (edge x))
def helm (φ : K) : Ten K := rotM φ * swap

lemma seat_eq (t φ : K) (x : Plane) :
    seat t φ x = vec4 t (φ.cos * x 0) (φ.sin * x 0) (x 1) := by
  have e : shiftT t (edge x) = vec4 t (x 0) 0 (x 1) :=
    ext4 (zero_add _) rfl rfl rfl
  simp [seat, e, AxK.rot]

variable [AxK.Theory]

lemma seat_surj (z : Space) : ∃ t φ, seat t φ (spoke z) = z := by
  obtain ⟨φ, a, b⟩ := Drum.angle z
  exact ⟨z 0, φ, by rw [seat_eq]; exact ext4 rfl a b rfl⟩

lemma Tent.seated (hu : Tent w u) (t φ) :
    seat t φ x ∈ u ↔ edge x ∈ u := by
  refine ⟨fun h => ?_, fun h => hu.axial _ (hu.time _ h)⟩
  simpa only [seat, rot_neg_rot, ← shiftT_add, neg_add_cancel, shiftT_zero] using
    hu.time (-t) (hu.axial (-φ) h)

lemma Tent.on_sill (hu : Tent w u) (hz : z ∈ u) : spoke z ∈ sill w u := by
  obtain ⟨t, φ, he⟩ := seat_surj z
  exact ⟨(hu.seated t φ).mp (he.symm ▸ hz), east_spoke _⟩

lemma helm_orth (φ) : helm φ * (helm φ)ᵀ = 1 := by
  simp only [helm, Matrix.transpose_mul, swap_transpose, mul_assoc,
    show ∀ A : Ten K, swap * (swap * A) = A from fun _ => by rw [← mul_assoc, swap_sq, one_mul],
    transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero]

lemma helm_inj (φ) : Function.Injective (EE.pull (helm φ)) := fun _ _ he => by
  simpa only [← pull_mul, helm_orth, pull_one] using congrArg (EE.pull (helm φ)ᵀ) he

lemma load_seat (t φ) (h : ToricAt g (edge x)) (h' : ToricAt g (shiftT t (edge x))) :
    EE.pull (helm φ) (g (seat t φ x)) = slice g x := by
  rw [seat, helm, pull_mul]
  have e := ((torus_K _ _).mpr h').pull φ
  change EE.pull (rotM φ) (g (AxK.rot φ _)) = _ at e
  rw [e, h.time, slice]

lemma Fan.load (h : Fan w u g) (t φ) (hx : edge x ∈ u) :
    EE.pull (helm φ) (g (seat t φ x)) = slice g x :=
  load_seat _ _ (h.toric hx) (h.toric (h.time _ hx))

end Seat

lemma Tent.south (hu : Tent w u) (hx : edge x ∈ u) : edge (Flip.south.run x) ∈ u := by
  simpa [AxK.rev, edge, Flip.run, Flip.south] using hu.rev hx

lemma Tent.across (hu : Tent w u) (f : Flip K) (hx : edge x ∈ u) :
    edge (f.across.run x) ∈ u := by
  have : f.z = 1 ∨ f.z = -1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq, f.z2, one_pow])
  rcases this with e|e
  · have : f.across.run x = x := by
      ext i; fin_cases i <;> simp [Flip.across, e]
    rwa [this]
  · simpa [Flip.across, e, Flip.south, Flip.run] using hu.south hx

omit [Zoom] in
private lemma four {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, P i := by intro i; fin_cases i <;> assumption

lemma sail_edge {s} : Sail w s (edge (F := K)) where
  lifts := by
    apply LiftsOn.pi
    apply four <;> simp only [edge, vec4_0, vec4_1, vec4_2, vec4_3]
    · exact .const _
    · exact LiftsOn.id.apply 0
    · exact .const _
    · exact LiftsOn.id.apply 1
  hol _ _ _ ha _ := by
    apply four <;> simp only [edge, vec4_0, vec4_1, vec4_2, vec4_3]
    · exact Arc.const _
    · exact ha 0
    · exact Arc.const _
    · exact ha 1

lemma edge_disc : Set.MapsTo edge (disc w x) (disc w (edge x)) := by
  intro y hy
  rw [mem_disc, high_pi_iff] at *
  apply four <;> simp [edge]
  · exact hy 0
  · exact hy 1

lemma Sail.edge_pull {A R : Type} [Arcs A] [Reps A R]
    {f : Space → A} (hf : Sail w u f) :
    Sail w (edge ⁻¹' u) (f ∘ edge) :=
  hf.comp sail_edge (fun _ hx => hx) (fun _ _ => edge_disc)

lemma slice_entry (g : Harbor.Pot) (x : Plane) (i j : Fin 4) :
    slice g x i j = g (edge x) (switch i) (switch j) := by
  rw [slice, EE.pull, swap_transpose, col_swap, swap_mul]

lemma gram_hook (hd : (gram (slice g x)).det ≠ 0) :
    gram (slice g x) * hook g x = mixed (slice g x) := by
  rw [hook, Function.comp_apply, slide, ← mul_assoc, Matrix.mul_nonsing_inv _ hd.isUnit, one_mul]

namespace Fan
open scoped ZoomCalc.ZMove
variable (h : Fan w u g)
include h

lemma slice_run [AxK.Theory] (f : Flip K) (hx : edge x ∈ u) :
    slice g (f.run x) = EE.pull f.robe (slice g x) :=
  f.slice_run (south_K (h.odd hx)) ((torus_K _ _).mpr (h.toric (h.across f hx)))

lemma hook_axis [AxK.Theory] (hx : edge x ∈ u) (he : x 0 = 0) (i) : hook g x 1 i = 0 := by
  let m := g (edge x)
  have eq : m * AxK.rotM (K.pi/2) = AxK.rotM (K.pi/2) * m := by
    have e : AxK.rot (K.pi/2) (edge x) = edge x := by simp [AxK.rot, edge, he]
    unfold m
    conv => lhs; rw [← e, h.toric hx |>.axial]
    rw [mul_assoc, AxK.transpose_rotM, ← AxK.rotM_add, neg_add_cancel, AxK.rotM_zero, mul_one]
  have e (i j) := congrArg (fun a : Ten K => a i j) eq
  simp [Matrix.mul_apply, Fin.sum_univ_four, AxK.rotM] at e
  have a := e 1 0
  have b := e 2 0
  have c := e 1 3
  have d := e 2 3
  have q := e 1 1
  simp at a b c d q
  have g0 : gram (slice g x) 1 0 = 0 := by
    rw [gram, Matrix.submatrix_apply, slice_entry]; change m 2 0 = 0; linarith
  have g1 : mixed (slice g x) 1 i = 0 := by
    rw [mixed, Matrix.submatrix_apply, slice_entry]
    fin_cases i
    · change m 2 1 = 0
      linarith [show m 1 2 = m 2 1 from (h.symm hx).apply 2 1]
    · change m 2 3 = 0; linarith
  have hn := (h.low hx).ne_zero
  rw [← gram_hook hn, Matrix.mul_apply, Fin.sum_univ_two, g0, zero_mul, zero_add] at g1
  rw [Matrix.det_fin_two, g0, mul_zero, sub_zero] at hn
  exact (mul_eq_zero.mp g1).resolve_left (right_ne_zero_of_mul hn)

lemma sail_slice : Sail w (edge ⁻¹' u) (slice g) where
  hol _ hx := by
    unfold slice EE.pull
    exact ((Hol.const _).mul (h.toSail.edge_pull.hol hx)).mul (.const _)
  lifts :=
    ((LiftsOn.const _).matMul h.toSail.edge_pull.lifts).matMul (.const _)

lemma price_slice (hx : edge x ∈ u) : Price 0 (slice g x) := by
  intro i j; rw [slice_entry]; exact h.price hx _ _

lemma price_gram (hx : edge x ∈ u) : Price 0 (gram (slice g x)) :=
  fun _ _ => h.price_slice hx _ _

lemma price_gram_inv (hx : edge x ∈ u) : Price 0 (gram (slice g x))⁻¹ := by
  simpa using (h.price_gram hx).matrix_invZ (h.low hx)

lemma sail_hook [ArcTheory] : Sail w (edge ⁻¹' u) (hook g) where
  hol x hx := by
    have hs := h.sail_slice.hol hx
    have hg : Hol (fun y => gram (slice g y)) (disc w x) := fun _ a b i j => hs a b _ _
    refine (hg.matrix_invZ (p := 0) ?_).mul (fun _ a b i j => hs a b _ _)
    intro y hy
    have ym := h.pad hx hy
    exact ⟨by simpa using (h.price_gram ym).detZ, h.low ym⟩
  lifts := by
    have hg : LiftsOn (fun y => gram (slice g y)) (edge ⁻¹' u) := by
      unfold gram; zmove [h.sail_slice.lifts]
    unfold hook slide Function.comp
    apply (Reel.lifts_inv hg (fun _ hx => (h.low hx).ne_zero)).matMul
    unfold mixed; zmove [h.sail_slice.lifts]

lemma sail_hook_entry [ArcTheory] (i j) :
    Sail w (edge ⁻¹' u) (fun y => hook g y i j) :=
  ⟨h.sail_hook.lifts.entry i j, fun _ hx => (h.sail_hook.hol hx).entryZ i j⟩

variable [AxK.Theory]

lemma angular_band (hx : edge x ∈ u) :
    angular (x 0) * band g x = hook g x := by
  ext i j; rw [angular, Matrix.diagonal_mul]
  fin_cases i
  · exact one_mul _
  · exact (mul_comm ..).trans (Slot.divide_mul (f := fun x => hook g x 1 j)
      (fun he => h.hook_axis hx he j))

private lemma band_off (f : Flip K) (hx : edge x ∈ u)
    (hy : edge (f.run x) ∈ u) (he : x 0 ≠ 0) :
    band g (f.run x) * f.plate = f.z • band g x := by
  have d : f.hat.det ≠ 0 := by rw [f.hat_det]; exact f.p_ne
  have i : f.hat⁻¹ = f.hat := by
    simpa only [f.hat_sq, mul_one] using Matrix.nonsing_inv_mul_cancel_left _ f.hat d.isUnit
  have eq : hook g (f.run x) = f.hat * hook g x * f.plate := by
    rw [hook, Function.comp_apply, h.slice_run f hx, Flip.robe, double_slide _ _ _ d, i]; rfl
  have hm : f.z • angular (f.run x 0) = f.hat * angular (x 0) := by
    ext i j
    simp only [angular, Flip.hat, Matrix.diagonal_mul, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [mul_assoc]
  have e : angular (f.run x 0) * (band g (f.run x) * f.plate) =
      angular (f.run x 0) * (f.z • band g x) := by
    rw [← mul_assoc, h.angular_band hy, eq, mul_assoc, f.plate_sq, mul_one, Matrix.mul_smul,
      ← Matrix.smul_mul, hm, mul_assoc, h.angular_band hx]
  have t : (angular (f.run x 0)).det ≠ 0 := by rw [angular_det]; exact mul_ne_zero f.p_ne he
  simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ t.isUnit] using
    congrArg ((angular (f.run x 0))⁻¹ * ·) e

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [TransferTheory] [FilterTheory]

lemma sail_band : Sail w (edge ⁻¹' u) (band g) := by
  have s (i j) : Sail w (edge ⁻¹' u) (fun x => band g x i j) := by
    fin_cases i
    · exact h.sail_hook_entry 0 j
    · exact Slot.sail_divide (h.sail_hook_entry 1 j) h.pad h.nonneg
        (fun _ hx he => h.hook_axis hx he j)
  exact ⟨.matrix fun i j => (s i j).lifts, fun _ hx _ a b i j => (s i j).hol hx a b⟩

variable [ZoomTheory]

lemma band_odd (f : Flip K) (hx : edge x ∈ u)
    (hy : edge (f.run x) ∈ u) :
    band g (f.run x) * f.plate = f.z • band g x := by
  apply sub_eq_zero.mp
  have hm := (h.sail_band.hol hy).comp ((Riser.sail_run (u := edge ⁻¹' u) f).hol hx) (Riser.run_disc f)
  have hh := (hm.mul (.const f.plate)).sub ((Hol.const f.z).smul (h.sail_band.hol hx))
  ext i j
  exact zero_through (niceM_zoom.mpr ⟨w, hh⟩ i j) 0 ⟨w, fun y hxy hy0 => by
    simp only [h.band_off f (h.pad hx hxy) (h.pad hy (Riser.run_disc _ hxy)) hy0,
      sub_self, Matrix.zero_apply]⟩

end Fan

/-! ### Closedness -/

namespace Fan

variable (h : Fan w u g)
include h

lemma metric (hz : z ∈ u) : EE.Spot.IsMetricAt g z :=
  ⟨niceM_zoom.mpr (h.toSail.here hz),
    ⟨w, fun _ hy => h.symm (h.patch hz hy)⟩, (h.det hz).ne_zero⟩

variable [AxisTwistTheory]

lemma sail_Z : Sail w u (Z g) where
  lifts := AxisTwistTheory.lifts_Z w h.lifts (fun _ hz =>
    ⟨h.patch hz, h.hol hz, (h.det hz).ne_zero⟩)
  hol _ hz := AxisTwistTheory.hol_Z (h.hol hz)
    (fun _ hy => by simpa using (h.price (h.patch hz hy)).detZ)
    (h.det hz)

variable [ZoomTheory]

lemma d_Z (hz : z ∈ u) (v) : difZ (Z g) z v = 0 := by
  have d := AxisTwistTheory.conserved_Z (Λ := 0) (h.metric hz)
    ⟨w, fun y hy => ⟨h.toric (h.patch hz hy), by rw [h.vacuum (h.patch hz hy), zero_smul]⟩⟩
  have hh := h.sail_Z.here hz
  have e (i) : D i (Z g) z = 0 := by
    ext a
    rw [ZoomTheory.D_pi (niceV_zoom.mpr hh) i a, d, Pi.zero_apply]
  rw [difZ_eq_sum_D hh]
  simp [e]

variable [ArcTheory] [IntegrationTheory] [ElemTheory] [AxK.Theory]

lemma zero (hx : x ∈ sill w u) : Z g (edge x) = 0 := by
  have d (x) (hx : x ∈ sill w u) (v) : difZ (fun x => Z g (edge x)) x v = 0 :=
    ((h.sail_Z.here hx.1).difZ_comp (sail_edge.here (w := w) hx) v).trans (h.d_Z hx.1 _)
  have e {x} := h.toRim.transport (x := x) (h.sail_Z.edge_pull.mono (fun _ hz => hz.1)) d
  let n : Plane := ![0, 4.2]
  have hn : r n = 4.2 := by
    rw [← sq_eq_sq₀ (r_nonneg _) (by norm_num), r_sq]
    norm_num [n, dotProduct, Fin.sum_univ_two]
  exact (e hx).trans ((e ⟨h.circle hn, Or.inl le_rfl⟩).symm.trans
    (AxisTwistTheory.axis_Z (by simp [cylrad_edge, n])))

lemma circular (hx : x ∈ sill w u) (he : x 0 ≠ 0) : Circular (body g) (dock x) := by
  apply body_circular he
  · rw [cyl_dock]; exact h.metric hx.1
  · rw [dock_project]; exact h.firm hx.1
  · refine ⟨w, fun y hy => ?_⟩
    have hp : edge (project y) ∈ u := h.pad hx.1 (by
      rw [← dock_project x, mem_disc, high_pi_iff]
      exact fun _ => (mem_disc.mp hy).apply _)
    have hc : cyl y ∈ u := by
      rw [show cyl y = seat (y 0) (y 1) (project y) by rw [seat_eq]; rfl]
      exact (h.seated ..).mpr hp
    exact cyl_body ((torus_K _ _).mpr (h.toric hc)) ((torus_K _ _).mpr (h.toric hp))
  · rw [cyl_dock]; exact h.zero hx

variable [TransferTheory] [FilterTheory] [GenericTheory]

lemma curl_off (hx : x ∈ sill w u) (he : x 0 ≠ 0) (a) :
    D 0 (fun y => band g y a 1) x = D 1 (fun y => band g y a 0) x := by
  have hp : ∀ᶠ z in hood (dock x), edge (project z) ∈ u := by
    refine ⟨w, fun z hz => h.pad hx.1 ?_⟩
    rw [← dock_project x, mem_disc, high_pi_iff]
    exact fun _ => (mem_disc.mp hz).apply _
  have d (j i) : D i (fun y => band g y a j) x =
      D (bas i) (fun z => slide (body g z) a j) (dock x) := by
    have q : nice (fun y => band g y a j) (project (dock x)) := by
      rw [dock_project]
      exact niceM_zoom.mpr (h.sail_band.here hx.1) a j
    nth_rw 1 [← dock_project x]
    rw [← D_project_bas q]
    apply D_congr (q.comp (nice_project _))
    filter_upwards [hp, (nice_proj (x := dock x) 2).eventually_ne he] with z hz ho
    change _ = slide (EE.pull (double (angular (z 2)) 1) (slice g (project z))) a j
    have hu := (angular_det (z 2)).trans_ne ho
    rw [double_slide _ _ _ hu, mul_one]
    change _ = (_ * hook g (project z)) a j
    rw [← h.angular_band hz]
    change _ = ((angular (z 2))⁻¹ * (angular (z 2) * _)) a j
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu.isUnit]
  rw [d, d]
  exact h.circular hx he a

lemma shut (hx : x ∈ sill w u) : Shut (band g) x := by
  have hn := h.sail_band.here hx.1
  have hm := niceM_zoom.mpr hn
  intro v t
  rw [difZ_eq_sum_D hn, difZ_eq_sum_D hn]
  ext a
  have e : D 0 (band g) x a 1 = D 1 (band g) x a 0 := by
    rw [D_zoom, D_zoom, hm.difZ_D, hm.difZ_D]
    exact sub_eq_zero.mp (zero_through (((hm a 1).diff 0).sub ((hm a 0).diff 1)) 0
      ⟨w, fun _ hy he => sub_eq_zero.mpr (h.curl_off (h.toRim.e_pad hx hy) he a)⟩)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, e]
  ring

lemma riser : Riser w (edge ⁻¹' u) (band g) where
  toRim := h.toRim
  sail := h.sail_band.mono (fun _ hx => hx.1)
  shut _ hx := h.shut hx
  south x hx := ⟨h.south hx.1, by simpa [East, Flip.south] using hx.2⟩
  odd f _ hx hy := h.band_odd f hx.1 hy.1

lemma sail_flag : Sail w u (flag g) := by
  have k : Sail w u (arch (band g) ∘ spoke) :=
    ⟨h.riser.sail_arch.lifts.comp (lifts_spoke.mono (Set.subset_univ _))
      (fun _ hz => h.on_sill hz), fun _ hz => h.riser.hol_wing (h.on_sill hz).1⟩
  exact ⟨(k.lifts.apply 0).pair (k.lifts.apply 1),
    fun _ hz => ((k.hol hz).apply 0).pair ((k.hol hz).apply 1)⟩

lemma parity_flag (hz : z ∈ u) : flag g (AxK.parity z) = - flag g z := by
  rw [flag, spoke_parity, h.riser.arch_south (h.on_sill hz)]
  rfl

end Fan

/-! ### Shifted metric in the unit frame -/

namespace Rails

/-- Cartesian frame parameters: time, unit azimuthal, p, z. -/
def bed (t : K) (x : Plane) : Space := vec4 t 0 (x 0) (x 1)

lemma frame_vec (x : Plane) (v : Space) :
    frame (slice g x) *ᵥ v =
      vec4 (v 0 - (hook g x *ᵥ project v) 0) (v 1 - (hook g x *ᵥ project v) 1) (v 2) (v 3) := by
  have a (i) : (frame (slice g x) *ᵥ v) (fib i) =
      v (fib i) - (hook g x *ᵥ project v) i := by
    simp [frame, shear, block, Matrix.mulVec, dotProduct, sum4, combine_fib, combine_bas,
      Matrix.one_apply, hook, project, sub_eq_add_neg]
  have b (i) : (frame (slice g x) *ᵥ v) (bas i) = v (bas i) := by
    simp [frame, shear, block, Matrix.mulVec, dotProduct, sum4, combine_fib, combine_bas, Matrix.one_apply]
  exact ext4 (a 0) (a 1) (b 0) (b 1)

lemma swap_vec (v : Space) :
    swap *ᵥ v = vec4 (v 0) (v 2) (v 1) (v 3) := by
  have eq (i) : (swap *ᵥ v) i = v (switch i) := by
    simp [swap, Matrix.mulVec, dotProduct, Matrix.one_apply]
  exact ext4 (eq _) (eq _) (eq _) (eq _)

def hum (g : Harbor.Pot) (z : Space) : Plane :=
  arch (band g) (spoke (swap *ᵥ z))

variable [AxK.Theory]

lemma helm_vec (φ) (v : Space) :
    helm φ *ᵥ v = vec4 (v 0) (φ.cos * v 2 - φ.sin * v 1)
      (φ.sin * v 2 + φ.cos * v 1) (v 3) := by
  rw [helm, ← Matrix.mulVec_mulVec, AxK.rotM_mulVec, swap_vec]; rfl

lemma helm_bed (φ t) (x) : helm φ *ᵥ bed t x = seat t φ x := by
  simp [helm_vec, bed, seat_eq]

omit [AxK.Theory] in
lemma hum_bed (t) (x) : hum g (bed t x) = arch (band g) (spoke (edge x)) := by
  rw [hum, swap_vec]; rfl

def send (g : Harbor.Pot) := Harbor.slide (-flag g)

def move (y : Space) (d : K) : Space := vec4 d (y 1) (y 2) (y 3)

lemma send_helm (φ) (z : Space) :
    send g (helm φ *ᵥ z) = helm (φ - hum g z 1) *ᵥ move z (z 0 - hum g z 0) := by
  rw [send, Harbor.slide, helm, ← Matrix.mulVec_mulVec, AxK.rotM_mulVec]
  have q : (-flag g) (AxK.rot φ (swap *ᵥ z)) = (-hum g z 0, -hum g z 1) := by
    simp [flag, hum, spoke_rot]
  rw [q, ← AxK.rot_shiftT, ← AxK.rot_add, add_comm (-hum g z 1), helm, ← Matrix.mulVec_mulVec,
    AxK.rotM_mulVec, swap_vec, swap_vec]
  simp only [sub_eq_add_neg]
  congr 1
  exact ext4 rfl rfl rfl rfl

lemma send_bed (φ t) (x) :
    send g (seat t φ x) = seat (t - hum g (bed t x) 0) (φ - hum g (bed t x) 1) x := by
  rw [← helm_bed, send_helm, ← helm_bed]
  rfl

omit [AxK.Theory] in
private lemma side (t : K) (x : Plane) (b : K) :
    difZ (hum g) (bed t x) (-(vec4 0 b 0 0)) = difZ (hum g) (bed t x) (vec4 0 b 0 0) := by
  refine difZ_congr_line (.of_forall fun _ => ?_)
  simp [hum, spoke, AxK.cylrad, swap_vec, bed]

private lemma d_move [ElemTheory] (φ t) {k : Space → Plane} {d v}
    (hd : HasDifZ k (bed t x) v d) :
    HasDifZ (fun z => helm (φ - k z 1) *ᵥ move z (z 0 - k z 0)) (bed t x) v
      (helm (φ - k (bed t x) 1) *ᵥ vec4 (v 0 - d 0) (v 1 - x 0 * d 1) (v 2) (v 3)) := by
  simp only [helm_vec, move, vec4_0, vec4_1, vec4_2, vec4_3]
  have q := (HasDifZ.const φ).sub (hd.apply 1)
  have l (i : Fin 4) := (HasDifZ.id (x := bed t x) (v := v)).apply i
  apply hasDifZ_pi_iff.mpr
  apply four <;> simp only [vec4_0, vec4_1, vec4_2, vec4_3]
  · exact (l 0).sub (hd.apply 0)
  · refine ((q.cos.mul (l 2)).sub (q.sin.mul (l 1))).congr_value ?_
    simp only [bed, vec4_2, vec4_1]; ring
  · refine ((q.sin.mul (l 2)).add (q.cos.mul (l 1))).congr_value ?_
    simp only [bed, vec4_2, vec4_1]; ring
  · exact l 3

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]
  [ZoomTheory] [AxisTwistTheory]

lemma d_hum (h : Fan w u g) (hx : x ∈ sill w u) (t : K) (v) :
    HasDifZ (hum g) (bed t x) v (band g x *ᵥ project v) := by
  have hv : swap *ᵥ bed t x ∈ u := by
    convert h.time t hx.1 using 1
    rw [swap_vec]
    exact ext4 (zero_add _).symm rfl rfl rfl
  have hh : HolAt (hum g) (bed t x) :=
    HolAt.comp (g := arch (band g) ∘ spoke) ⟨w, h.riser.hol_wing (h.on_sill hv).1⟩
      ((HolAt.const _).mulVecZ .id)
  have h0 : difZ (hum g) (bed t x) (vec4 0 (v 1) 0 0) = 0 := by
    exact neg_eq_self.mp ((hh.difZ_dir_neg _).symm.trans (side ..))

  let vx := bed (v 0) (project v)
  have e : v = vx + vec4 0 (v 1) 0 0 :=
    ext4 (add_zero _).symm (zero_add _).symm (add_zero _).symm (add_zero _).symm
  refine (hh.hasDifZ v).congr_value ?_
  nth_rw 1 [e]
  rw [hh.difZ_dir_add, h0, add_zero, ← h.riser.d_arch hx]
  obtain ⟨p, hp⟩ := exists_price (project v)
  refine difZ_congr_line ⟨w-p, fun s hs => ?_⟩
  have hd : x + s • project v ∈ disc w x := by
    rw [mem_disc, add_sub_cancel_left]
    zprice [hp, show High (w-p) s by simpa only [mem_disc, sub_zero] using hs]
  have e1 : bed t x + s • vx = bed (t + s * v 0) (x + s • project v) := by
    apply ext4 <;> simp [vx, bed]
  simp only [Set.mem_ofPred_eq, e1, hum_bed, h.riser.edge_wing (h.toRim.e_pad hx hd)]

lemma d_send (h : Fan w u g) (hx : x ∈ sill w u) (φ t) (v) :
    HasDifZ (send g) (seat t φ x) (helm φ *ᵥ v)
      ((helm (φ - hum g (bed t x) 1) * frame (slice g x)) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, frame_vec, ← h.angular_band hx.1, ← Matrix.mulVec_mulVec,
    angular, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  refine (d_move φ t (d_hum h hx t v)).congr_line (.of_forall fun _ => ?_)
  rw [← send_helm, Matrix.mulVec_add, Matrix.mulVec_smul, helm_bed]

lemma jac_send (h : Fan w u g) (hx : x ∈ sill w u) (φ t) :
    Jac (send g) (seat t φ x) * helm φ =
      helm (φ - hum g (bed t x) 1) * frame (slice g x) := by
  have q : Jac (send g) (seat t φ x) =
      (helm (φ - hum g (bed t x) 1) * frame (slice g x)) * (helm φ)ᵀ := by
    ext i j
    have d := d_send h hx φ t ((helm φ)ᵀ *ᵥ Pi.single j 1)
    rw [Matrix.mulVec_mulVec, helm_orth, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at d
    exact (d.apply i).difZ
  rw [q, mul_assoc _ (helm φ)ᵀ, mul_eq_one_comm.mp (helm_orth φ), mul_one]

end Rails

namespace Fan

variable [AxK.Theory]
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]
  [ZoomTheory] [AxisTwistTheory]

/-- In regular frames at meridian points, the circularized metric drops
the fiber-meridian connection form. -/
lemma split (h : Fan w u g) (hx : x ∈ sill w u) (t φ : K) :
    EE.pull (helm φ) (Harbor.shifted (flag g) g (seat t φ x)) =
      splitForm (slice g x) := by
  change EE.pull _ (EE.pull (Jac (Rails.send g) _) (g (Rails.send g _))) = _
  rw [← pull_mul, Rails.jac_send h hx, Rails.send_bed, pull_mul, h.load _ _ hx.1]
  exact frame_pull (h.firm hx.1).symm (h.low hx.1).ne_zero

end Fan

section Turn

open Harbor (turn)

def tint : Ten K := double (-1) 1

lemma tint_diag : tint = Matrix.diagonal (vec4 (-1) (-1) 1 1) := by
  apply ext4 <;> apply ext4 <;> first | rfl | exact neg_zero

lemma turn_transpose : turnᵀ = turn := Matrix.diagonal_transpose _

lemma turn_helm (φ : K) :
    turn * helm φ = helm (-φ) * tint := by
  apply ext4 <;> ext j <;>
    rw [Harbor.turn, Matrix.diagonal_mul, tint_diag, Matrix.mul_diagonal, helm, helm, col_swap, col_swap]
  all_goals
    fin_cases j <;> simp [switch, AxK.rotM]

lemma turn_seat (φ t : K) (x : Plane) :
    turn *ᵥ seat t φ x = seat (-t) (-φ) x := by
  rw [seat_eq, seat_eq, Harbor.turn]
  apply ext4 <;> rw [Matrix.mulVec_diagonal] <;> simp

lemma turn_pull (φ : K) (A : Ten K) :
    EE.pull (helm φ) (turn * A * turn) = EE.pull tint (EE.pull (helm (-φ)) A) := by
  have e : turn * A * turn = EE.pull turn A := by rw [EE.pull, turn_transpose]
  rw [e, ← pull_mul, turn_helm, pull_mul]

lemma tint_split (A : Ten K) : EE.pull tint (splitForm A) = splitForm A := by
  change EE.pull (double _ _) (double _ _) = _
  rw [double_pull, pull_one, EE.pull]
  simp only [Matrix.transpose_neg, Matrix.transpose_one, neg_mul, mul_neg, neg_neg, one_mul, mul_one]
  rfl

lemma gap (A : Ten K) :
    (2:K) • splitForm A - A - EE.pull tint A =
      double 0 (-((2:K) • ((mixed A)ᵀ * slide A))) := by
  rw [two_smul, two_smul]
  have dist (a b c d : Ten K) (r s : Fin 2 → Fin 4) : (a+b-c-d).submatrix r s =
      a.submatrix r s + b.submatrix r s - c.submatrix r s - d.submatrix r s := rfl
  apply block_ext <;> rw [dist] <;>
    simp [splitForm, gram, EE.pull, tint, double, split_mul, transpose_block,
      block_ff, block_fb, block_bf, block_bb]
  unfold base
  abel

lemma price_double {a b : Mat} (ha : Price p a) (hb : Price p b) : Price p (double a b) := by
  intro i j
  cases i using cases4 <;> cases j using cases4 <;>
    simp only [double, block, Matrix.of_apply, combine_fib, combine_bas, Matrix.zero_apply]
  · exact ha _ _
  · exact .zero
  · exact .zero
  · exact hb _ _

lemma price_gap {A : Ten K} (hm : Price p (mixed A)) (hs : Price p (slide A)) :
    Price (2*p) ((2:K) • splitForm A - A - EE.pull tint A) := by
  rw [gap, two_mul, two_smul]
  have h : Price (p+p) ((mixed A)ᵀ * slide A) := Price.matMul (fun _ _ => hm _ _) hs
  exact price_double .zero (h.add h).neg

end Turn

structure Gale (w p : ℝ) (u : Set Space) (g : Harbor.Pot) : Prop extends Fan w u g where
  tiny : ∀ ⦃x⦄, edge x ∈ u → Price p (mixed (slice g x))

lemma price_swap : Price 0 (swap : Ten K) := by
  intro i j
  simp [swap, Matrix.one_apply]
  split <;> [exact .one; exact .zero]

lemma price_helm [AxK.Theory] (φ) : Price 0 (helm φ) := by
  simpa only [zero_add, helm] using (AxK.price_rotM φ).matMul price_swap

lemma price_pull_helm [AxK.Theory] {φ} {A : Ten K}
    (h : Price p (EE.pull (helm φ) A)) : Price p A := by
  rw [← pull_one A, ← helm_orth φ, pull_mul, EE.pull, Matrix.transpose_transpose]
  zprice [h, price_helm φ]

lemma price_angular {t : K} (ht : Low 0 t) {a : Mat} (ha : Price p (angular t * a)) :
    Price p a := by
  intro i j
  have hp := ha i j
  rw [angular, Matrix.diagonal_mul] at hp
  fin_cases i
  · rwa [show ![1, t] ⟨0, _⟩ = 1 from rfl, one_mul] at hp
  · change Price p (t * a 1 j) at hp
    change Price p (a 1 j)
    zprice [ht, hp]

namespace Gale
variable (h : Gale w p u g)
include h

lemma price_hook (hx : edge x ∈ u) : Price p (hook g x) := by
  simpa only [hook, Function.comp_apply, slide, zero_add] using
    (h.price_gram_inv hx).matMul (h.tiny hx)

variable [AxK.Theory] [ArcTheory] [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]

lemma price_band (hx : edge x ∈ u) : Price (p-w) (band g x) := by
  intro i j
  fin_cases i
  · exact (h.price_hook hx 0 j).mono (sub_le_self _ h.nonneg)
  · exact Slot.price_divide (h.sail_hook_entry 1 j) h.pad h.nonneg
      (fun _ hy he => h.hook_axis hy he j) (fun _ hy => h.price_hook hy _ j) hx

variable [ElemTheory]

lemma price_flag (hz : z ∈ u) : Price (p-w) (flag g z) := by
  have q := h.toRim.price_arch (h.sail_band.mono (fun _ hx => hx.1))
    (h.on_sill hz) (fun _ hx => h.price_band hx.1)
  exact ⟨q 0, q 1⟩

lemma price_sharp (hz : z ∈ u) (hs : Low 0 (AxK.cylrad z)) : Price p (flag g z) := by
  have q := h.toRim.price_arch_sharp (p := p) (h.sail_band.mono (fun _ hx => hx.1))
    (h.on_sill hz) hs (fun _ hx sh =>
      price_angular sh (by rw [h.angular_band hx.1]; exact h.price_hook hx.1))
  exact ⟨q 0, q 1⟩

variable [AxisTwistTheory] [ZoomTheory]

lemma schur (hz : z ∈ u) :
    Price (2*p) ((2:K) • Harbor.shifted (flag g) g z - g z -
      Harbor.turn * g (Harbor.turn *ᵥ z) * Harbor.turn) := by
  have hx := h.on_sill hz
  obtain ⟨t, φ, e⟩ := seat_surj z
  rw [← e, turn_seat]
  apply price_pull_helm (φ := φ)
  have dist (M A B C : Ten K) : EE.pull M ((2:K) • A - B - C) =
      (2:K) • EE.pull M A - EE.pull M B - EE.pull M C := by simp [EE.pull, mul_sub, sub_mul]
  rw [dist, turn_pull, h.load _ _ hx.1, h.load _ _ hx.1, h.split hx]
  exact price_gap (h.tiny hx.1) (h.price_hook hx.1)

end Gale

namespace Fan

variable (h : Fan w u g)
include h

lemma bounded_hook (hx : edge x ∈ u) : Price 0 (hook g x) := by
  rw [← zero_add (0:ℝ)]
  exact (h.price_gram_inv hx).matMul (fun _ _ => h.price_slice hx _ _)

lemma compare_hook {f : Harbor.Pot} {v} (k : Fan w v f)
    (hx : edge x ∈ u) (hy : edge x ∈ v) (hp : Price p (g (edge x) - f (edge x))) :
    Price p (hook g x - hook f x) := by
  have hs : Price p (slice g x - slice f x) := by
    intro i j; rw [Matrix.sub_apply, slice_entry, slice_entry]; exact hp _ _
  have ha : Price p (gram (slice g x) - gram (slice f x)) := fun _ _ => hs _ _
  have hb : Price p (mixed (slice g x) - mixed (slice f x)) := fun _ _ => hs _ _
  have d := (h.low hx).ne_zero
  rw [← Matrix.nonsing_inv_mul_cancel_left _ (hook g x - _) d.isUnit]
  have eq : gram (slice g x) * (hook g x - hook f x) =
      (mixed (slice g x) - mixed (slice f x)) -
      (gram (slice g x) - gram (slice f x)) * hook f x := by
    rw [mul_sub, gram_hook d, sub_mul, gram_hook (k.low hy).ne_zero]; abel
  rw [eq]
  zprice [h.price_gram_inv hx, ha, hb, k.bounded_hook hy]

variable [AxK.Theory] [ArcTheory] [TransferTheory] [FilterTheory]
  [GenericTheory] [IntegrationTheory] [ElemTheory]

lemma compare_flag {f : Harbor.Pot} {v} (k : Fan w v f) (i : u ⊆ v)
    (hp : ∀ z ∈ u, Price p (g z - f z)) (hz : z ∈ u) (hs : Low 0 (AxK.cylrad z)) :
    Price p (flag g z - flag f z) := by
  have q := h.toRim.price_arch_sharp (p := p) (a := band g - band f)
    ((h.sail_band.mono (fun _ hx => hx.1)).sub (k.sail_band.mono (fun _ hx => i hx.1)))
    (h.on_sill hz) hs (fun _ hx sh => price_angular sh (by
      rw [Pi.sub_apply, mul_sub, h.angular_band hx.1, k.angular_band (i hx.1)]
      exact h.compare_hook k hx.1 (i hx.1) (hp _ hx.1)))
  rw [arch_sub] at q
  exact ⟨q 0, q 1⟩

variable [ZoomTheory] [AxisTwistTheory]

lemma circular_flag (hz : z ∈ u) :
    Harbor.TurnAt (Harbor.shifted (flag g) g) z := by
  have hx := h.on_sill hz
  obtain ⟨t, φ, e⟩ := seat_surj z
  rw [← e, Harbor.TurnAt, turn_seat]
  apply helm_inj (-φ)
  rw [turn_pull, neg_neg, h.split hx, h.split hx, tint_split]

end Fan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Vane
