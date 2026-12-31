module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Link.Graph
public import OAI.MathematicalPhysics.NewtonianGravity.One.Link.Edge
import OAI.MathematicalPhysics.NewtonianGravity.One.Jac
import OAI.MathematicalPhysics.NewtonianGravity.Jacobian
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Flight straightening

Use stretched coordinates as a function `U` of key on an actual
flight. This local chart remains tame, thanks to the small velocity
error on the fiber, while now the absolute Jacobian is a unit.
Thus we can use `U` in both directions.

Apply to the unicity test required in preparing the track measure.
Also construct tape coordinates by a final linear change, completing
the analytic normalization for matched links. Works before any
coordinate packing or processor codec conventions.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Link
open Problem Filter Set MeasureTheory
open scoped ENNReal FastNormed FastBox FastVolume

open Module
open scoped RealInnerProductSpace

variable {P : Problem}
variable {α : Type} {l : Filter α} {q : α → P.Query}
local notation "A" => fun i => Query.a (q i)
local notation "L" => fun i => Query.L (q i)
local notation "W" => fun i => Query.w (q i)
local notation "T" => fun i => Query.t (q i)
variable (s : Side) {j : α → ℤ} {c : α → C P} {k : α → K P}

-- Evaluate on site or on node
local notation:max f "ᵒˢ" => (fun i => f (q i) s (c i))
local notation:max f "ᵒⁿ" => (fun i => f (q i) s (j i) (c i))

/-! ## Stretching on a flight -/

section
variable (q : P.Query) (s : Side) (j : ℤ) (c : C P)

/-- Ticket on the flight. -/
def used : K P → J P :=
  (spanAt q c).ticketAt s (laps q j) c

/-- Aligned coordinates on the flight. -/
def localize (k : K P) :=
  align q s c (chart q s j c k)

/-- Stretched coordinates on the flight. -/
def U (k : K P) :=
  project q s j c (chart q s j c k)

end

namespace Cargo
variable (h : Cargo l q j c k)
include h

theorem key_tiny : Tiny l A k := h.tiny_w.of_modLe h.key

private theorem used_tame : Tame 2 l A k usedᵒⁿ := (h.flights s).ticket

theorem used_err : ModLe l A (fun i => usedᵒⁿ i (k i) - aimᵒˢ i) W := by
  have u : ModLe l A (fun i => usedᵒⁿ i (k i) - ticketᵒˢ i) W :=
    (h.flights s).ticket_err
  growth [u, h.aim_err s,
    fun i => sub_sub_sub_cancel_right (usedᵒⁿ i (k i)) (aimᵒˢ i) (ticketᵒˢ i)]

private theorem used_tiny :
    Tiny l A (fun i => usedᵒⁿ i (k i) - aimᵒˢ i) :=
  h.tiny_w.of_modLe (h.used_err s)

theorem chart_tame : Tame 2 l A k chartᵒⁿ :=
  ((h.terminal_iso s).tame.of_le (by decide : 2 ≤ 3)).comp (h.used_tame s) (h.used_tiny s)

theorem chart_err : ModLe l A (fun i => chartᵒⁿ i (k i) - originᵒˢ i) W :=
  ((h.terminal_iso s).tame.lip (h.used_tiny s)).trans (h.used_err s)

private theorem local_tame : Tame 2 l A k localizeᵒⁿ :=
  ((h.box_tame s).of_le (by decide : 2 ≤ 3)).comp (h.used_tame s) (h.used_tiny s)

theorem local_bound : ModLe l A (fun i => localizeᵒⁿ i (k i)) W := by
  unfold localize align
  growth [h.chart_err s, (h.frame_iso s).moderate_inverse]

theorem narrow_bound : ModLe l A (fun i => (localizeᵒⁿ i (k i)).2) W := by
  growth [h.local_bound s]

private theorem graph_micro :
    ∀ᶠ i in micro l A k,
      graphᵒˢ i.1 (focusᵒˢ i.1 (usedᵒⁿ i.1 i.2)) = (localizeᵒⁿ i.1 i.2).1 :=
  have ht := micro_fst (l := l) (a := A) (x := k)
  have d := ((h.used_tame s).reindex ht).tiny (x' := Prod.snd) tiny_micro
  (h.toSite.reindex ht).graph_left s (d.trans ((h.used_tiny s).comp_tendsto ht))

-- The two inputs for the thin graph: one at actual split velocity,
-- one at the ideal ray, both at the actual thick coordinate.
-- Their difference just uses the Join velocity error.
private theorem focus_err :
    Tame 2 l A k
      (fun i t => focusᵒˢ i (usedᵒⁿ i t) - (rayᵒⁿ i, (localizeᵒⁿ i t).2))
      (fun i => (q i).L⁻¹) := by
  refine ((h.flights s).velocity.prod Tame.zero).congr ?_
  filter_upwards [micro_fst.eventually h.winds] with i hi
  rw [hi]
  refine Prod.ext rfl ?_
  exact (sub_self (localizeᵒⁿ i.1 i.2).2).symm

-- Therefore the two outputs also differ at order 1/L, through
-- two derivatives (with respect to fiber key), using that graph
-- is tame through three derivatives. Use the left identity
-- microscopically to recognize the actual thin coordinate.
private theorem graph_err :
    Tame 2 l A k
      (fun i t => (localizeᵒⁿ i t).1 - sheetᵒⁿ i (localizeᵒⁿ i t).2)
      (fun i => (q i).L⁻¹) := by
  have inner := (Tame.const (h.ray_mod s)).prod (h.local_tame s).snd
  have outer := (h.graph_tame s).move (h.tiny_w.of_modLe (h.ray_in s (h.narrow_bound s)))
  refine (inner.trans_sub (p := fun i t => focusᵒˢ i (usedᵒⁿ i t))
    outer (h.focus_err s) (by growth [h.sep])).congr ?_
  filter_upwards [h.graph_micro s] with i hi
  rw [hi]
  rfl

theorem U_tame : Tame 2 l A k Uᵒⁿ :=
  have b : ModLe l A L L := by growth
  (((Tame.const_weight b).smul_weight (h.graph_err s)).unit (by growth)).prod
    (h.local_tame s).snd

theorem U_range : Rapid l q j c (fun i => Uᵒⁿ i (k i)) :=
  ⟨h.toNode, (h.U_tame s).moderate, (h.narrow_bound s)⟩

end Cargo

/-! ## Derivative and Jacobian -/

section

variable (q : P.Query) (s : Side) (j : ℤ) (c : C P)

private theorem shear_jac (x : J P)
    (h : DifferentiableAt ℝ (sheet q s j c) x.2) :
    DifferentiableAt ℝ (shear q s j c) x ∧
      jac (fderiv ℝ (shear q s j c) x) = q.L ^ P.D.d := by
  have dt := hasFDerivAt_fst.sub (h.hasFDerivAt.comp x hasFDerivAt_snd)
  have d : HasFDerivAt (shear q s j c) _ x :=
    (dt.const_smul q.L).prodMk hasFDerivAt_snd
  refine ⟨d.differentiableAt, ?_⟩
  rw [d.fderiv, jac_upper_triangular rfl _ (q.L • ContinuousLinearMap.id ℝ _)
    (.id ℝ _) _ (fun _ => rfl)]
  · rw [jac_smul, jac_id, abs_of_pos q.L_pos, dimV, mul_one, mul_one]
  · intro v
    change q.L • (v - fderiv ℝ (sheet q s j c) x.2 0) = q.L • v
    rw [map_zero, sub_zero]

private theorem local_jac (k : K P)
    (hi : (frame q s c).IsInvertible) (hf : jac (frame q s c) = 1)
    (hd : DifferentiableAt ℝ (localize q s j c) k) :
    jac (fderiv ℝ (localize q s j c) k) = D q s j c k := by
  have e : chart q s j c = fun k => frame q s c (localize q s j c k) + origin q s c := by
    funext k
    rw [localize, align, hi.self_apply_inverse, sub_add_cancel]
  have d : HasFDerivAt (chart q s j c)
      (frame q s c ∘L fderiv ℝ (localize q s j c) k) k := by
    rw [e]
    exact ((frame q s c).hasFDerivAt.comp _ hd.hasFDerivAt).add_const _
  change _ = jac (fderiv ℝ (chart q s j c) k)
  rw [d.fderiv, jac_comp (by rw [dimK, dimJ]), hf, one_mul]

end

namespace Cargo
variable (h : Cargo l q j c k)
include h

theorem U_jac : ∀ᶠ i in l,
    jac (fderiv ℝ (Uᵒⁿ i) (k i)) = (q i).L ^ P.D.d * Dᵒⁿ i (k i) := by
  filter_upwards [(h.local_tame s).diff, (h.frame_iso s).invertible, h.frame_jac s,
    (h.sheet_tame s (h.narrow_bound s)).diff] with i hd hi hf hs
  obtain ⟨d, eq⟩ := shear_jac _ _ _ _ (localizeᵒⁿ i (k i)) hs
  change jac (fderiv ℝ (shearᵒⁿ i ∘ localizeᵒⁿ i) (k i)) = _
  rw [fderiv_comp _ d hd, jac_comp' rfl, eq, local_jac _ _ _ _ _ hi hf hd]

theorem U_iso : TameIso 2 l A k Uᵒⁿ := by
  refine ⟨le_rfl, h.key_tiny.moderate, h.U_tame s, modIso_iff_jac.mpr
    ⟨(h.U_tame s).fderiv.moderate, ?_⟩⟩
  have d := h.D_size s
  simp only [inv_pow] at d
  growth [d, h.U_jac s, fun i => pow_pos (q i).L_pos P.D.d]

end Cargo

/-! ## Unicity

To prove injectivity at either port we recover the node and booking.
-/

section
variable (q : P.Query) (s : Side)

def scanner (c : C P) (z : P.D.Z) : ℤ :=
  round (readout q s c (sensor P (align q s c z)))

def unproject (j : ℤ) (c : C P) (z : P.D.Z) :=
  inverseNear (U q s j c) 0 (project q s j c z)

/-- Recover node and booking at this end. -/
def identify (y : Tile P.D) : ℤ × Booking P.D :=
  let j := scanner q s y.1 y.2
  (j, y.1, unproject q s j y.1 y.2)

/-- From arrival recover node and booking at departure. -/
def recall (y : Tile P.D) : ℤ × Booking P.D :=
  let x := identify q .past y
  (x.1, (spanAt q x.2.1).flip .past (laps q x.1) x.2)

theorem relief_U (j c k) :
    relief q s j c (U q s j c k) = align q s c (chart q s j c k) :=
  relief_shear ..

end

private theorem tiny_round {a u : α → ℝ} (d : Tiny l a (fun i => u i - (j i : ℝ))) :
    ∀ᶠ i in l, round (u i) = j i := by
  have e : ∀ᶠ i in l, round (u i - (j i : ℝ)) = 0 := by
    simp only [round_eq_zero_iff, mem_Ico]
    growth [d]
  simpa only [round_sub_intCast, sub_eq_zero] using e

namespace Cargo
variable (h : Cargo l q j c k)
include h

private theorem scanned :
    ∀ᶠ i in l, scannerᵒˢ i (chartᵒⁿ i (k i)) = j i := by
  have d := (h.U_range s).readout_err s
  simp only [relief_U] at d
  exact tiny_round d

private theorem unprojected :
    ∀ᶠ i in l, unprojectᵒⁿ i (chartᵒⁿ i (k i)) = k i :=
  have d : Tiny l A (fun i => k i - 0) := by simpa only [sub_zero] using h.key_tiny
  (h.empty.U_iso s).left_at d

theorem identified :
    ∀ᶠ i in l, identify (q i) s (port (q i) s (j i) (c i, k i)) = (j i, c i, k i) := by
  change ∀ᶠ i in l, identify (q i) s (c i, chartᵒⁿ i (k i)) = _
  filter_upwards [h.scanned s, h.unprojected s] with i hs hu
  dsimp only [identify]
  rw [hs, hu]

end Cargo

theorem Sailing.recalled {p : Layer} (h : Sailing p l q j c k) :
    ∀ᶠ i in l, recall (q i) (dock (q i) (j i) (c i, k i)) = (j i, c i, k i) := by
  filter_upwards [h.arrived.identified .past, h.unloaded, h.agree_span,
    (h.flights .future).exact] with i hi he hs hx
  change dock (q i) _ _ = port (q i) .past (j i)
      (land (q i) (j i) (c i) (k i), post (q i) (j i) (c i) (k i)) at he
  rw [recall, he, hi]
  dsimp only
  rw [hs]
  exact Prod.ext rfl hx.flip_flip

theorem unique (r : Setup P) :
    ∀ᶠ q in P.queries,
      ∀ j x j' y, x ∈ page q .track j → y ∈ page q .track j' →
        port q .future j x = port q .future j' y ∨ dock q j x = dock q j' y →
        j = j' ∧ x = y := by
  have e : ∀ᶠ q in P.queries, ∀ x : ℤ × Booking P.D,
      x.2 ∈ page q .track x.1 →
        identify q .future (port q .future x.1 x.2) = x ∧ recall q (dock q x.1 x.2) = x := by
    apply every
    intro α l q x w hx
    have h : Sailing .track l q (fun i => (x i).1) (fun i => (x i).2.1) (fun i => (x i).2.2) :=
      World.sail ⟨w, r⟩ hx
    exact (h.identified .future).and h.recalled
  refine e.mono fun q h j x j' y hx hy hp => Prod.mk.inj ?_
  rcases hp with hp | hp
  · exact (h (j, x) hx).1.symm.trans
      ((congrArg (identify q .future) hp).trans (h (j', y) hy).1)
  · exact (h (j, x) hx).2.symm.trans
      ((congrArg (recall q) hp).trans (h (j', y) hy).2)

/-! ## Unimodular normalization -/

section
variable (q : P.Query) (s : Side) (j : ℤ) (c : C P)

/-- Widths to undo tag normalization. -/
def expand : K P →L[ℝ] K P :=
  (spin q s.flip • ContinuousLinearMap.id ℝ (B P)).prodMap
    (cap q s j c • ContinuousLinearMap.id ℝ (ℝ × ℝ))

theorem expand_tag (hc : 0 < cap q s j c) (k : K P) :
    expand q s j c (tag q s j c k) = k :=
  Prod.ext (smul_inv_smul₀ (spin_pos q s.flip).ne' k.1) (smul_inv_smul₀ hc.ne' k.2)

theorem expand_jac (hc : 0 < cap q s j c) :
    jac (expand q s j c) = spinVol q s.flip * cap q s j c ^ 2 := by
  rw [expand, jac_prodMap, jac_smul, jac_smul, jac_id, jac_id,
    mul_one, mul_one, abs_of_pos (spin_pos _ _), abs_of_pos hc, finrank_prod (R := ℝ)
      (M := ℝ), finrank_self]
  rfl

/-- The unimodular linear map. -/
def normal : K P →L[ℝ] J P :=
  (thick q s c)⁻¹ • (fderiv ℝ (U q s j c) 0 ∘L expand q s j c)

/-- From tape into stretched coordinates. This linear-affine
playback matches the constant and linear terms of U in tag units. -/
def play (y : K P) :=
  U q s j c 0 + thick q s c • normal q s j c y

/-- Recording a flight. -/
def tape (k : K P) :=
  (normal q s j c).inverse ((thick q s c)⁻¹ • (U q s j c k - U q s j c 0))

theorem play_tape (hi : (normal q s j c).IsInvertible) (ht : 0 < thick q s c) (k) :
    play q s j c (tape q s j c k) = U q s j c k := by
  rw [play, tape, hi.self_apply_inverse, smul_inv_smul₀ ht.ne', add_sub_cancel]

theorem play_err (hc : 0 < cap q s j c) (ht : 0 < thick q s c) (k y) :
    thick q s c • normal q s j c (y - tag q s j c k) =
      (U q s j c k - U q s j c 0 - fderiv ℝ (U q s j c) 0 k) -
      (U q s j c k - play q s j c y) := by
  have e : thick q s c • normal q s j c (tag q s j c k) =
      fderiv ℝ (U q s j c) 0 k := by
    rw [normal, smul_apply, smul_inv_smul₀ ht.ne', ContinuousLinearMap.comp_apply,
      expand_tag _ _ _ _ hc]
  rw [play]
  vector [e]

end

namespace Node
variable (h : Node l q j c)
include h

theorem expand_size : ModLe l A expandᵒⁿ T := by
  have e (i) : ‖expandᵒⁿ i‖ = ‖(spin (q i) s.flip • ContinuousLinearMap.fst ℝ (B P) (ℝ × ℝ),
      capᵒⁿ i • ContinuousLinearMap.snd ℝ (B P) (ℝ × ℝ))‖ := by
    rw [← ContinuousLinearMap.opNorm_prod]; rfl
  growth [e, h.spin_size s.flip, h.cap_size s]

theorem normal_jac : ∀ᶠ i in l, jac (normalᵒⁿ i) = 1 := by
  filter_upwards [h.empty.U_jac s, h.cap_pos s, h.cap_paid s, h.thick_pow s, h.thick_pos s]
    with i hu hc hp he ht
  rw [normal, jac_smul, dimK, abs_inv, abs_of_pos ht, inv_pow,
    jac_comp rfl, hu, expand_jac _ _ _ _ hc, mul_assoc, hp,
    mul_comm ((q i).L ^ _), ← he, inv_mul_cancel₀ (pow_pos ht _).ne']

theorem normal_iso : ModIso l A normalᵒⁿ := by
  refine modIso_iff_jac.mpr ⟨?_, by growth [h.normal_jac s]⟩
  unfold normal
  growth [(h.empty.U_iso s).regular.moderate, h.thick_size s, h.expand_size s,
    fun i => (fderiv ℝ (Uᵒⁿ i) 0).opNorm_comp_le (expandᵒⁿ i)]

variable {y : α → K P}

theorem play_size (hy : Moderate l A y) :
    ModLe l A (fun i => playᵒⁿ i (y i) - Uᵒⁿ i 0) T := by
  simp only [play, add_sub_cancel_left]
  growth [(h.normal_iso s).moderate, h.thick_size s, hy]

theorem play_range (hy : Moderate l A y) :
    Rapid l q j c (fun i => playᵒⁿ i (y i)) := by
  have d := h.play_size s hy
  have r := h.empty.U_range s
  have e : ModLe l A (fun i => (playᵒⁿ i (y i)).2 - (Uᵒⁿ i 0).2) T := by
    change ModLe l A (fun i => (playᵒⁿ i (y i) - Uᵒⁿ i 0).2) T
    growth [d]
  exact ⟨h, by growth [d, h.spanT, h.tiny_w, r.short], by growth [e, r.narrow, h.spanT]⟩

/-- Comparison of recorded coordinates with the tag in either
direction, using a second-order estimate before normalizing. -/
theorem close_tag (hk : ModLe l A k T)
    (herr : ModLt l A (fun i => Uᵒⁿ i (k i) - playᵒⁿ i (y i)) T) :
    Tiny l A (fun i => y i - tagᵒⁿ i (k i)) := by
  have t : Tiny l A (fun i => k i - 0) := by growth [hk, h.spanT, h.tiny_w]
  have rem := (h.empty.U_tame s).remainder t
  simp only [sub_zero] at rem
  have e := ((h.cap_pos s).and (h.thick_pos s)).mono fun i hi =>
    play_err _ _ _ _ hi.1 hi.2 (k i) (y i)
  growth [hk, herr, rem, e, h.spanT, h.tiny_w, h.thick_size s,
    (h.normal_iso s).apply (fun i => y i - tagᵒⁿ i (k i))]

theorem played : ∀ᶠ i in l, playᵒⁿ i (tapeᵒⁿ i (k i)) = Uᵒⁿ i (k i) :=
  ((h.normal_iso s).invertible.and (h.thick_pos s)).mono fun _ hi =>
    play_tape _ _ _ _ hi.1 hi.2 _

/-- Recorded exactly. -/
theorem replay : ∀ᶠ i in l,
    chartᵒⁿ i (k i) = displayᵒⁿ i (playᵒⁿ i (tapeᵒⁿ i (k i))) := by
  filter_upwards [h.played s (k := k), (h.frame_iso s).invertible] with i hi hf
  rw [hi]
  exact (display_project _ _ _ _ hf _).symm

/-- Recorded coordinates approximate a moderate tag. -/
theorem tape_err (hm : Moderate l A (fun i => tagᵒⁿ i (k i))) :
    Tiny l A (fun i => tapeᵒⁿ i (k i) - tagᵒⁿ i (k i)) := by
  apply h.close_tag s
  · growth [hm, h.expand_size s, (h.cap_pos s).mono fun i hi =>
      expand_tag _ _ _ _ hi (k i)]
  · growth [(h.played s (k := k)).mono fun _ hi => sub_eq_zero.mpr hi.symm]

/-- Reverse: a moderate recording, even played back up to
superpolynomial errors, yields an exact booking with the
desired endpoint. -/
theorem restore {z : α → P.D.Z} (hy : Moderate l A y)
    (hz : Tiny l L (fun i => z i - displayᵒⁿ i (playᵒⁿ i (y i)))) :
    ∃ k : α → K P, (∀ᶠ i in l, chartᵒⁿ i (k i) = z i) ∧
      Tiny l A (fun i => y i - tagᵒⁿ i (k i)) := by
  let r i := projectᵒⁿ i (z i)
  have m : ModLt l A (fun i => r i - playᵒⁿ i (y i)) T := by
    dsimp only [r]
    growth [(h.play_range s hy).stable s hz, h.spanT, h.sep]
  have d : ModLe l A (fun i => r i - Uᵒⁿ i 0) T := by
    growth [m, h.play_size s hy,
      fun i => sub_add_sub_cancel (r i) (playᵒⁿ i (y i)) (Uᵒⁿ i 0)]
  let k i := inverseNear (Uᵒⁿ i) 0 (r i)
  have g := h.empty.U_iso s
  obtain ⟨tk, e⟩ := g.solve (h.tiny_w.of_modLe (d.trans h.spanT.1.le))
  change ∀ᶠ i in l, Uᵒⁿ i (k i) = r i at e
  refine ⟨k, ?_, h.close_tag s ?_ ?_⟩
  · filter_upwards [e, (h.frame_iso s).invertible] with i hi hf
    rw [← display_project _ _ _ _ hf (z i)]
    change _ = displayᵒⁿ i (r i)
    rw [← hi]
    exact (display_project _ _ _ _ hf _).symm
  · have lip := g.lips (x' := k) tk
    growth [lip, d, e.mono fun i hi => congrArg (· - Uᵒⁿ i 0) hi]
  · growth [m, e.mono fun i hi => congrArg (· - playᵒⁿ i (y i)) hi]

end Node

/-! ## Playback across the processor -/

/-- Tape at arrival. -/
def record (q : P.Query) (j : ℤ) (c : C P) (k : K P) :=
  tape q .past j (land q j c k) (post q j c k)

variable {d : α → C P} {j' : α → ℤ}

local notation "dst" => fun i => land (q i) (j i) (c i) (k i)
local notation "outK" => fun i => post (q i) (j i) (c i) (k i)
local notation "recording" => fun i => record (q i) (j i) (c i) (k i)
-- Evaluate at incoming and outgoing nodes at meeting
local notation:max f "ᵒⁱ" => (fun i => f (q i) Side.past (j i) ((dst) i))
local notation:max f "ᵒᵘ" => (fun i => f (Query.next (q i)) Side.future (j' i) (d i))

namespace Meeting
variable (h : Meeting l q j c k d)
include h

theorem incoming :
    ∀ᶠ i in l,
      |latitudeᵒⁱ i| ≤ 1 ∧ ‖tagᵒⁱ i ((outK) i)‖ ≤ 1 := by
  filter_upwards [h.dst_load, (h.shaped .past).surj] with i hl hs
  exact ⟨(Ell.standard_le hs _ _).trans ((level_load ..).trans hl.le),
    (tag_load ..).trans hl.le⟩

theorem record_err :
    Tiny l A (fun i => (recording) i - tagᵒⁱ i ((outK) i)) :=
  h.arrived.tape_err .past (.of_bounded 1 (h.incoming.mono fun _ hi => hi.2))

theorem record_bound :
    ∀ᶠ i in l, ‖(recording) i‖ ≤ 3/2 := by
  have e : ∀ᶠ i in l, ‖(recording) i - tagᵒⁱ i ((outK) i)‖ ≤ 1/2 := by
    growth [h.record_err]
  filter_upwards [e, h.incoming] with i hi ht
  exact (norm_le_norm_sub_add ..).trans ((add_le_add hi ht.2).trans (by norm_num))

theorem recorded :
    ∀ᶠ i in l,
      (dock (q i) (j i) (c i, k i)).2 = displayᵒⁱ i (playᵒⁱ i ((recording) i)) := by
  filter_upwards [h.unloaded, h.arrived.replay .past (k := outK)] with i he hi
  rw [he]
  exact hi

/-- Sending on the next link. -/
theorem send {y' : α → K P} {z : α → P.D.Z}
    (hl : Tiny l A (fun i => latitudeᵒᵘ i - latitudeᵒⁱ i))
    (hy : Tiny l A (fun i => y' i - (recording) i))
    (hz : Tiny l (fun i => (q i).next.L)
      (fun i => z i - displayᵒᵘ i (playᵒᵘ i (y' i)))) :
    ∀ᶠ i in l, (d i, z i) ∈ track (q i).next .track := by
  have n : Node l (fun i => (q i).next) j' d :=
    h.right.of_latitude .future (by growth [hl, h.incoming, h.scale_next])
  have m : Moderate l (fun i => (q i).next.a) y' := by
    growth [hy, h.record_bound, h.scale_next]
  obtain ⟨k', ez, ey⟩ := n.restore .future m hz
  have p := h.takeover (k' := k') n hl
    ((ey.scale h.scale_next.2).symm.trans (hy.trans h.record_err))
  filter_upwards [p, ez] with i hp he
  rw [← he]
  exact mem_iUnion.mpr ⟨j' i, (d i, k' i), hp, rfl⟩

end Meeting

end OAI.MathematicalPhysics.NewtonianGravity.One.Link
