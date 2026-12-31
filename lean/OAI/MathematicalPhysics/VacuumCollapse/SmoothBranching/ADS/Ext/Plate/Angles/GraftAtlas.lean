module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Chart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Calculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Annular phase coordinates

Change of chart for slit Hamiltonians (ADS `dann`, `roptic`),
§ coordinate properties (`Plate.GraftTheory.coordinates`):

* momentum transformation, using invertibility of the spatial block;
* holomorphy, Lipschitz price losses (none for momentum bounds
  from Cartesian into annular), liftability;
* deck action, spin and time translations;
* installing an annular field as a Cartesian field:
  `mount_chart`, `mount_rot`, `mount_time`;
* homogeneous canonical property for extended phase space,
  via the Liouville form (`cot_canonical`).

A width here is a cost (larger width argument means we may
use a smaller disc). Momentum slit excludes spatial zero;
full momentum `ktx τ p` includes the first component,
which is unchanged in this transformation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Angles

set_option autoImplicit false

@[expose] public section
noncomputable section
open Set Filter
open scoped Matrix

open scoped RealArith

open ZoomCalc Ultra T.Glide

variable [Zoom] {b : Spine K} {w : ℝ}

local notation "J" => T.Glide.jac

/-! ## Momentum transformation -/

/-- Cartesian to annular momentum over q. -/
def collect (b : Spine K) (q : KV 4) (p : KV 3) : KV 3 :=
  ksp ((J b.chart q)ᵀ *ᵥ ktx 0 p)

/-- Annular to Cartesian. (Spatial momentum of qchart.) -/
def send (b : Spine K) (q : KV 4) (p : KV 3) : KV 3 :=
  ksp (((J b.chart q)⁻¹)ᵀ *ᵥ ktx 0 p)

variable {q : KV 4}

lemma send_smul (r : K) (p : KV 3) : send b q (r • p) = r • send b q p := by
  unfold send
  rw [show ktx 0 (r • p) = r • ktx 0 p by simpa using ktx_smul r 0 p, Matrix.mulVec_smul,
    ksp_smul]

lemma collect_zero : collect b q 0 = 0 := by simp [collect]
lemma send_zero : send b q 0 = 0 := by simp [send]

lemma holKa {X : Type} [Arcs X] {s : Set X} {f : X → KV 3} (hf : Hol f s) :
    Hol (fun x => ktx 0 (f x)) s := by
  apply hol_pi_iff.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact .const _
  | succ i => simp only [ktx_succ]; exact hf.apply i

lemma holSp {X : Type} [Arcs X] {s : Set X} {f : X → KV 4} (hf : Hol f s) :
    Hol (fun x => ksp (f x)) s := hol_pi_iff.mpr fun i => hf.apply i.succ

lemma readKa {p : KV 3} {v : Hy (Fin 3 → ℝ)} (hp : Reads p v) :
    Reads (ktx 0 p) (fun [UIdx] => (Fin.cons 0 v : Fin 4 → ℝ)) := by
  intro i
  cases i using Fin.cases with
  | zero => exact Reads.zero
  | succ i => simp only [ktx_succ, Fin.cons_succ]; exact hp i

variable (h : b.Regular w)
include h

lemma undoA (hq : q ∈ b.band) (v) :
    (J b.chart q)ᵀ *ᵥ ((J b.chart q)⁻¹)ᵀ *ᵥ v = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.chart_det hq)),
    Matrix.transpose_one, Matrix.one_mulVec]

lemma undoB (hq : q ∈ b.band) (v) :
    ((J b.chart q)⁻¹)ᵀ *ᵥ (J b.chart q)ᵀ *ᵥ v = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.chart_det hq)),
    Matrix.transpose_one, Matrix.one_mulVec]

lemma tau (hq : q ∈ b.band) (v) : ((J b.chart q)ᵀ *ᵥ v) 0 = v 0 := by
  change (J b.chart q)ᵀ 0 ⬝ᵥ v = _
  have e : (J b.chart q)ᵀ 0 = (Pi.single 0 1 : KV 4) := by
    ext i
    rw [Matrix.transpose_apply, h.jac_time_col hq]
  rw [e]
  simp

lemma collect_zero_full (hq : q ∈ b.band) (p) :
    ktx 0 (collect b q p) = (J b.chart q)ᵀ *ᵥ ktx 0 p := by
  simpa only [collect, tau h hq, ktx_zero] using ktx_ksp ((J b.chart q)ᵀ *ᵥ ktx 0 p)

lemma send_zero_full (hq : q ∈ b.band) (p) :
    ktx 0 (send b q p) = ((J b.chart q)⁻¹)ᵀ *ᵥ ktx 0 p := by
  have e : (((J b.chart q)⁻¹)ᵀ *ᵥ ktx 0 p) 0 = 0 := by
    rw [← tau h hq (_ *ᵥ _), undoA h hq, ktx_zero]
  simpa only [send, e] using ktx_ksp (((J b.chart q)⁻¹)ᵀ *ᵥ ktx 0 p)

lemma collect_send (hq : q ∈ b.band) (p) :
    collect b q (send b q p) = p := by
  rw [collect, send_zero_full h hq, undoA h hq, ksp_ktx]

lemma send_collect (hq : q ∈ b.band) (p) :
    send b q (collect b q p) = p := by
  rw [send, collect_zero_full h hq, undoB h hq, ksp_ktx]

omit h in
private lemma split_time (t) (p : KV 3) :
    ktx t p = t • Pi.single 0 1 + ktx 0 p := by
  ext i
  cases i using Fin.cases <;> simp

lemma collect_full (hq : q ∈ b.band) (t p) :
    ktx t (collect b q p) = (J b.chart q)ᵀ *ᵥ ktx t p := by
  rw [split_time _ p, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one,
    show (J b.chart q)ᵀ.col 0 = J b.chart q 0 from rfl, h.jac_time_row hq,
    ← collect_zero_full h hq, ← split_time]

lemma send_full (hq : q ∈ b.band) (t p) :
    ktx t (send b q p) = ((J b.chart q)⁻¹)ᵀ *ᵥ ktx t p := by
  rw [← collect_send h hq p, send_collect h hq, collect_full h hq, undoB h hq]

lemma collect_pen [ElemTheory] (hq : q ∈ b.band) (p) :
    collect b q p 0 = AxK.axis (b.chart q) ⬝ᵥ ktx 0 p := by
  change (J b.chart q)ᵀ 1 ⬝ᵥ ktx 0 p = _
  have e : (J b.chart q)ᵀ 1 = AxK.axis (b.chart q) := by
    ext i
    rw [Matrix.transpose_apply, h.jac_axis_col hq]
  rw [e]

omit h in
lemma rot_as (θ : K) (x : KV 4) : AxK.rot θ x = AxK.rotM θ *ᵥ x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;> simp [AxK.rot, AxK.rotM, sub_eq_add_neg]

omit h in
lemma rot_orth (θ : K) (x : KV 4) :
    (AxK.rotM θ)ᵀ *ᵥ AxK.rot θ x = x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply]
  fin_cases i <;> simp [AxK.rot, AxK.rotM]
  · linear_combination x 1 * K.sin_sq_add_cos_sq θ
  · linear_combination x 2 * K.sin_sq_add_cos_sq θ

section
variable [ArcTheory]

lemma send_slide (hq : q ∈ b.band) (t θ p) :
    ktx 0 (send b (slide t θ q) p) = AxK.rot θ (ktx 0 (send b q p)) := by
  have hs := Spine.Regular.slide_mem hq t θ
  have e : ktx 0 p =
      (J b.chart (slide t θ q))ᵀ *ᵥ AxK.rot θ (ktx 0 (send b q p)) := by
    rw [h.jac_slide hq, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, rot_orth,
      ← collect_zero_full h hq, collect_send h hq]
  rw [send_zero_full h hs, e, undoB h hs]

lemma send_deck (hq : q ∈ b.band) {d} (hd : Deck d) (p) :
    send b (q+d) p = send b q p := by
  unfold send
  rw [h.jac_deck hq hd]

lemma send_price (hq : q ∈ b.band) {p : KV 3} {e} (hp : Price e p) :
    Price (e-w) (send b q p) := by
  rw [sub_eq_add_neg, add_comm]
  exact ((h.price_inv_jac hq).transposeZ.mulVec (Price.zero.ktx hp)).ksp

lemma collect_price (hq : q ∈ b.band) {p : KV 3} {e} (hp : Price e p) :
    Price e (collect b q p) := by
  have v : Price (0+e) (collect b q p) :=
    ((h.price_jac hq).transposeZ.mulVec (Price.zero.ktx hp)).ksp
  rwa [zero_add] at v

lemma send_hol (hq : q ∈ b.band) (p) :
    Hol (fun z => send b z.1 z.2) (disc (2*w) (q, p)) := by
  apply holSp
  refine Hol.mulVecZ ?_ (holKa Hol.id.snd)
  exact ((h.hol_inv_jac hq).comp Hol.id.fst
    (by rw [disc_prod]; exact fun _ hz => hz.1)).transposeZ

lemma collect_hol (hq : q ∈ b.band) (p) :
    Hol (fun z => collect b z.1 z.2) (disc w (q, p)) := by
  apply holSp
  refine Hol.mulVecZ ?_ (holKa Hol.id.snd)
  exact ((h.hol_jac hq).comp Hol.id.fst
    (by rw [disc_prod]; exact fun _ hz => hz.1)).transposeZ

lemma collect_close (hq : q ∈ b.band) {p : KV 3} (hp : Price 0 p)
    {d} (hd : w ≤ d) {y} (ey : y ∈ disc d (q, p)) :
    collect b y.1 y.2 ∈ disc (d - 2*w) (collect b q p) := by
  refine ((collect_hol h hq p).high_sub_disc (p := -w) ?_ (disc_anti hd ey)
    (by simp) (mem_disc.mp ey)).mono (by rarith)
  rw [disc_prod]
  intro z hz
  have e : Price 0 z.2 := by
    rw [← sub_add_cancel z.2 p]
    exact ((mem_disc.mp hz.2).price.mono h.width).add hp
  rw [← add_zero (-w)]
  exact ((h.price_jac_disc hq _ hz.1).transposeZ.mulVec (Price.zero.ktx e)).ksp

end

/-! ## The phase-space change -/

variable {z : Pt K}

theorem qchart_collect (hq : q ∈ b.band) (p) :
    qchart b (q, collect b q p) = (b.chart q, p) :=
  Prod.ext rfl (send_collect h hq p)

theorem qchart_onto (hz : z.1 ∈ b.tube) :
    ∃ u, u.1 ∈ b.band ∧ qchart b u = z := by
  obtain ⟨q, hq, e⟩ := h.onto hz
  exact ⟨(q, _), hq, (qchart_collect h hq z.2).trans (Prod.ext e rfl)⟩

theorem qchart_slit (hz : z.1 ∈ b.band) :
    qchart b z ∈ slit ↔ z ∈ slit := by
  apply not_congr
  change send b z.1 z.2 = 0 ↔ z.2 = 0
  constructor
  · intro e
    rw [← collect_send h hz z.2, e, collect_zero]
  · intro e
    rw [e, send_zero]

omit h in
theorem qchart_zoom (z r) :
    qchart b (zoom r z) = zoom r (qchart b z) :=
  Prod.ext rfl (send_smul (q := z.1) r z.2)

omit h in
lemma phi_axis (z : Pt K) :
    pPhi z = AxK.axis z.1 ⬝ᵥ ktx 0 z.2 := by
  rw [pPhi, Hall.pPhi, dotProduct, Fin.sum_univ_four]
  change _ = 0*0 + -z.1 2 * z.2 0 + z.1 1 * z.2 1 + 0*z.2 2
  ring

theorem qchart_phi [ElemTheory] (hz : z.1 ∈ b.band) :
    pPhi (qchart b z) = Graft.pen z := by
  rw [phi_axis]
  change AxK.axis (b.chart z.1) ⬝ᵥ ktx 0 (send b z.1 z.2) = z.2 0
  rw [← collect_pen h hz, collect_send h hz]

omit h in
lemma shift_as (t) (q : KV 4) :
    q + (Pi.single 0 t : KV 4) = AxK.shiftT t q := by
  ext i
  cases i using Fin.cases <;> simp [AxK.shiftT, ksp]

omit h in
lemma rot0 (q : KV 4) : AxK.rot 0 q = q := by
  ext i
  fin_cases i <;> simp [AxK.rot]

omit h in
lemma turn_eq (t : K) : Turn 1 t ↔ T.Glide.Turn t := by
  simp [Plate.Turn, T.Glide.Turn]

omit h in
lemma band_shift (hz : z.1 ∈ b.band) (t) : (shift t z).1 ∈ b.band := by
  change b.Wide (z.1 2 + (Pi.single 0 t : KV 4) 2)
  simp
  exact hz

omit h in
lemma band_longitude (hz : z.1 ∈ b.band) (θ) : (Graft.slide 1 θ z).1 ∈ b.band := by
  change b.Wide (z.1 2 + (Pi.single 1 θ : KV 4) 2)
  simp
  exact hz

section
variable [ArcTheory]

theorem qchart_shift (hz : z.1 ∈ b.band) (t) :
    qchart b (shift t z) = shift t (qchart b z) := by
  have e : (shift t z).1 = slide t 0 z.1 := by
    unfold slide shift
    ext i
    fin_cases i <;> simp
  apply Prod.ext
  · change b.chart (shift t z).1 = b.chart z.1 + _
    rw [e, h.chart_slide hz, rot0, shift_as]
  · change send b (shift t z).1 z.2 = send b z.1 z.2
    rw [e]
    simpa only [rot0, ksp_ktx] using congrArg ksp (send_slide h hz t 0 z.2)

theorem qchart_longitude (hz : z.1 ∈ b.band) (θ) :
    qchart b (Graft.slide 1 θ z) = rot θ (qchart b z) := by
  have e : (Graft.slide 1 θ z).1 = slide 0 θ z.1 := by
    unfold Graft.slide slide
    ext i
    fin_cases i <;> simp
  apply Prod.ext
  · change b.chart (Graft.slide 1 θ z).1 = AxK.rot θ (b.chart z.1)
    rw [e, h.chart_slide hz, ← shift_as]
    simp
  · change send b (Graft.slide 1 θ z).1 z.2 = ksp (AxK.rot θ (ktx 0 (send b z.1 z.2)))
    rw [e, ← send_slide h hz 0, ksp_ktx]

theorem qchart_loop (hz : z.1 ∈ b.band) (θ) (ht : Turn 1 θ) :
    qchart b (Graft.slide 3 θ z) = qchart b z := by
  rw [turn_eq] at ht
  have hd : Deck (Pi.single 3 θ) := by
    simp [Deck, ht]
    simp [T.Glide.Turn]
  exact Prod.ext (h.deck_chart hz hd) (send_deck h hz hd _)

theorem qchart_hol (hz : z.1 ∈ b.band) :
    Hol (qchart b) (disc (2*w) z) := by
  refine Hol.pair ((h.chart_reg.hol _ hz).comp Hol.id.fst ?_) (send_hol h hz z.2)
  rw [disc_prod]
  exact fun _ hy => disc_anti (by rarith [h.width]) hy.1

end

omit h in
lemma rt {A : KMat 4 4} {B : Hy (Matrix (Fin 4) (Fin 4) ℝ)} (e : Reads A B) :
    Reads Aᵀ Bᵀ := fun i j => e j i

omit h in
lemma spReads {x : KV 4} {y : Hy (Fin 4 → ℝ)} (g : Reads x y) :
    Reads (ksp x) (fun i => y i.succ) := fun _ => g _

theorem qchart_lifts [TransferTheory] [FilterTheory] :
    LiftsOn (qchart b) {z | z.1 ∈ b.band} := by
  obtain ⟨c, hc⟩ := h.chart_reg.lifts
  obtain ⟨m, hm⟩ := h.lift_jac
  refine ⟨fun z => (c z.1, fun i => (((m z.1)⁻¹)ᵀ *ᵥ Fin.cons 0 z.2) i.succ),
    fun z hz _ r => ⟨hc hz r.1, spReads ((rt ((hm hz r.1).inv_mat (h.chart_det hz))).mulVec (readKa r.2))⟩⟩

/-! ## Mounting -/

theorem mount_empty {z : Pt K} (hz : z.1 ∉ b.tube) (f : Fn K) : mount b f z = 0 := by
  rw [mount, dite_eq_right]
  rintro ⟨_, hq, rfl⟩
  exact hz (h.toCharted.into hq)

variable {f : Fn K} [ArcTheory]

omit h [ArcTheory] in
lemma deck_invariant (hf : Decks f) {d} (hd : Deck d) (hs : z ∈ slit) :
    f (z.1+d, z.2) = f z := by
  have e : Graft.slide 3 (d 3) (Graft.slide 1 (d 1) z) = (z.1+d, z.2) := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp [Graft.slide, hd.1, hd.2.2.1]
  rw [← e, hf.loop _ ((turn_eq _).mpr hd.2.2.2) (Graft.slide 1 (d 1) z) hs,
    hf.longitude _ ((turn_eq _).mpr hd.2.1) z hs]

theorem mount_chart (hf : Decks f) (hz : z.1 ∈ b.band) (hs : z ∈ slit) :
    mount b f (qchart b z) = f z := by
  have hex : ∃ u, u.1 ∈ b.band ∧ qchart b u = qchart b z := ⟨z, hz, rfl⟩
  rw [mount, dite_eq_left hex]
  obtain ⟨hy, eq⟩ := hex.choose_spec
  generalize hex.choose = y at *
  have hd := (h.chart_eq hy hz).mp (congrArg Prod.fst eq)
  have e : y.2 = z.2 := by
    have ea : send b y.1 y.2 = send b z.1 z.2 := congrArg Prod.snd eq
    have eb := send_deck h hz hd z.2
    rw [add_sub_cancel] at eb
    rw [← collect_send h hy y.2, ea, ← eb, collect_send h hy]
  have ey : (z.1+(y.1-z.1), z.2) = y := Prod.ext (add_sub_cancel ..) e.symm
  exact (congrArg f ey).symm.trans (deck_invariant hf hd hs)

theorem mount_rot (hf : Decks f) (θ : K)
    (hi : ∀ z ∈ slit, f (Graft.slide 1 θ z) = f z) (hs : z ∈ slit) :
    mount b f (rot θ z) = mount b f z := by
  by_cases hz : z.1 ∈ b.tube
  · obtain ⟨u, hu, rfl⟩ := qchart_onto h hz
    have hsu := (qchart_slit h hu).mp hs
    rw [← qchart_longitude h hu, mount_chart h hf (band_longitude hu θ) hsu,
      mount_chart h hf hu hsu, hi _ hsu]
  · rw [mount_empty h hz, mount_empty h]
    change ¬ b.Wide (b.pitch (AxK.rot θ z.1))
    rwa [h.pitch_rot]

theorem mount_time (hf : Decks f) {ν} (ht : Time ν f) :
    Time ν (mount b f) := by
  intro t p z hs
  by_cases hz : z.1 ∈ b.tube
  · obtain ⟨u, hu, rfl⟩ := qchart_onto h hz
    have hsu := (qchart_slit h hu).mp hs
    rw [← qchart_shift h hu, mount_chart h hf (band_shift hu t) hsu, mount_chart h hf hu hsu,
      ht t p _ hsu]
  · rw [mount_empty h hz, mount_empty h]
    change ¬ b.Wide (b.pitch (z.1 + Pi.single 0 t))
    rwa [shift_as, h.pitch_time]

theorem coordinates [ElemTheory] [TransferTheory] [FilterTheory] : Coordinates b w where
  onto := qchart_onto h
  slit_iff := qchart_slit h
  zoom_eq := qchart_zoom
  phi := qchart_phi h
  shift_eq := qchart_shift h
  rot_eq := qchart_longitude h
  loop_eq := qchart_loop h
  hol hz := (qchart_hol h (h.near_wide hz)).mono (disc_anti (by rarith [h.width]))
  lifts := (qchart_lifts h).mono (fun _ hz => h.near_wide hz)
  price hz := send_price h (h.near_wide hz)
  price_back {z} _ hz p := by
    have hw : z.1 ∈ b.band := h.near_wide hz
    rw [← collect_send h hw z.2]
    exact collect_price h hw p
  mount_eq := mount_chart h
  mount_empty f _ hz := mount_empty h hz f
  mount_time hf := mount_time h hf
  mount_spin hf hi θ hθ _ hs := mount_rot h hf θ (hi θ hθ) hs

/-! ## Full canonical lift -/

def cot (b : Spine K) (u : OpticK.Phase 4) : OpticK.Phase 4 :=
  hang (qchart b (drop u)) (u.2 0)

variable {u : OpticK.Phase 4}

omit h [ArcTheory] in
lemma drop_hol : HolAt drop u :=
  HolAt.id.fst.pair (holAt_pi_iff.mpr (fun i => HolAt.id.snd.apply i.succ))

lemma qchart_at (hz : z.1 ∈ b.band) : HolAt (qchart b) z := ⟨_, qchart_hol h hz⟩

lemma cot_hol (hu : u.1 ∈ b.band) : HolAt (cot b) u := by
  have hp := (qchart_at h (z := drop u) hu).comp drop_hol
  refine hp.fst.pair (holAt_pi_iff.mpr ?_)
  intro i
  cases i using Fin.cases with
  | zero => exact HolAt.id.snd.apply 0
  | succ i => simp only [Fin.cons_succ]; exact hp.snd.apply i

lemma cot_liouville (hu : u.1 ∈ b.band) (v) :
    OpticK.liouville (cot b u) (difZ (cot b) u v) = OpticK.liouville u v := by
  have e : (cot b u).2 = ((J b.chart u.1)⁻¹)ᵀ *ᵥ u.2 := by
    change ktx (u.2 0) (send b u.1 (ksp u.2)) = _
    rw [send_full h hu, ktx_ksp]
  have f : (difZ (cot b) u v).1 = J b.chart u.1 *ᵥ v.1 := by
    rw [← ((cot_hol h hu).hasDifZ v).fst.difZ]
    change difZ (fun x => b.chart x.1) u v = _
    rw [(h.chart_at hu).difZ_comp (f := Prod.fst) HolAt.id.fst,
      (show difZ Prod.fst u v = v.1 from (HasDifZ.id (x := u) (v := v)).fst.difZ), jac_mulVec (h.chart_at hu)]
  rw [OpticK.liouville, e, f, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, undoA h hu]
  rfl

theorem cot_canonical (hu : u.1 ∈ b.band) : OpticK.HCanonAt (cot b) u := by
  apply OpticK.HCanonAt.of_liouville (cot_hol h hu)
  have h1 : HolAt Prod.fst u := HolAt.id.fst
  filter_upwards [h1.contAtZ.tendsto (Spine.Regular.band_nhds hu)] with z hz using
    cot_liouville h hz

omit h [ArcTheory] in
theorem drop_cot : drop (cot b u) = qchart b (drop u) := by
  unfold cot
  generalize (qchart b (drop u)) = z
  exact Prod.ext rfl (ksp_ktx (u.2 0) z.2)

omit h [ArcTheory] in
theorem time_cot : (cot b u).2 0 = u.2 0 := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Angles
