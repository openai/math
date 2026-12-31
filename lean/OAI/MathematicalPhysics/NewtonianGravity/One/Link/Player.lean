module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Link.Straighten
import OAI.MathematicalPhysics.NewtonianGravity.NC.VolCoord
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Card
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge.Basic

/-!
# Link codec for the processor

Present our normalization as a codec as required by the
processor permutation proof. Split and pack coordinates into the
prescribed blocks. Check playback and stretch.

The predictability conditions and final assembly are treated separately.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Link
open Problem Filter Set MeasureTheory
open scoped ENNReal FastNormed FastBox FastVolume

open Module
open scoped RealInnerProductSpace

variable {P : Problem}
open Processor (Codec)
open Three (Axis)
open NC (Late Coord)
open scoped FastCoord

/-! ## Fixed coordinate permutations -/

section
variable (P)

theorem dimZ : finrank ℝ P.D.Z = 2 * P.D.d := by
  simp [Three.Dim.Z, Three.Pairs, Axis, two_mul]

/-- Forget the Euclidean norm. -/
def rows : V P.D.d ≃L[ℝ] (Fin P.D.d → ℝ) :=
  PiLp.continuousLinearEquiv ..

/-- From aligned coordinates to axes: thick block first. -/
def weave : J P ≃L[ℝ] P.D.Z :=
  (ContinuousLinearEquiv.prodComm ..).trans <|
    ((rows P).prodCongr (rows P)).trans <|
      (ContinuousLinearEquiv.sumPiEquivProdPi _ _ _ (fun _ => ℝ)).symm

theorem weave_jac : jac (weave P).toContinuousLinearMap = 1 := by
  have s : MeasurePreserving (Prod.swap : J P → J P) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have r := PiLp.volume_preserving_ofLp (Fin P.D.d)
  have w : MeasurePreserving (weave P) :=
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ => ℝ)).comp
      ((r.prod r).comp s)
  exact jac_eq_one_of_map_volume (weave P).bijective w.map_eq

-- Any fixed permutation works; a finite piece of wiring.
def packIndex : Fin (Coord.d (K P)) ≃ Axis P.D.d :=
  Fintype.equivOfCardEq (by
    have h := (Coord.e (K P)).toLinearEquiv.finrank_eq
    rw [dimK, finrank_fintype_fun_eq_card] at h
    rw [← h]
    simp [Axis, two_mul])

/-- From tape to processor recording. -/
def pack : K P ≃L[ℝ] P.D.Z :=
  (Coord.e (K P)).trans (Coord.reorder (packIndex P))

theorem pack_jac : jac (pack P).toContinuousLinearMap = 1 := by
  have w : MeasurePreserving (pack P) :=
    (volume_preserving_arrowCongr' (packIndex P) (MeasurableEquiv.refl ℝ) (.id _)).comp
      NC.VolCoord.mp
  exact jac_eq_one_of_map_volume (pack P).bijective w.map_eq

-- We also want coordinatewise bounds with no loss. The tape space
-- uses product norms on blocks that are Euclidean; thus packing
-- into a product of scalars can only decrease norm.
private def Tight (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] : Prop :=
  ∀ x i, ‖Coord.e E x i‖ ≤ ‖x‖

private theorem tight_real : Tight ℝ := fun _ _ => le_rfl

private theorem tight_V (d : ℕ) : Tight (V d) :=
  fun x i => PiLp.norm_apply_le x (((Coord.rowIndex (Fin d) 1).symm i).1)

private theorem Tight.prod
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    (he : Tight E) (hf : Tight F) : Tight (E × F) := by
  intro x i
  change ‖Sum.elim (Coord.e E x.1) (Coord.e F x.2) (finSumFinEquiv.symm i)‖ ≤ _
  cases finSumFinEquiv.symm i with
  | inl j => exact (he _ j).trans (le_max_left ..)
  | inr j => exact (hf _ j).trans (le_max_right ..)

theorem norm_pack (x : K P) : ‖pack P x‖ ≤ ‖x‖ :=
  have t : Tight (K P) :=
    ((tight_V _).prod (tight_V _)).prod (tight_real.prod tight_real)
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => t x ((packIndex P).symm i)

end

/-! ## Codec definitions -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) →L[ℝ] (ι → ℝ))

def matrix := LinearMap.toMatrix' f.toLinearMap

theorem matrix_det : |(matrix f).det| = jac f := by
  rw [matrix, LinearMap.det_toMatrix', jac_eq_abs_det]

theorem matrix_apply (i j) : matrix f i j = f (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply ..

theorem matrix_mulVec (x) : (matrix f).mulVec x = f x :=
  LinearMap.toMatrix'_mulVec ..

end

section
variable (q : P.Query) (s : Side) (j : ℤ) (c : C P)

def prelinear :=
  frame q s c ∘L (weave P).symm.toContinuousLinearMap

def keylinear :=
  (weave P).toContinuousLinearMap ∘L
    normal q s j c ∘L (pack P).symm.toContinuousLinearMap

def thin :=
  q.L⁻¹ * thick q s c

def apertures : P.D.Z :=
  Sum.elim (fun _ => thick q s c) (fun _ => thin q s c)

/-- Stretched coordinates for decoding a packed recording. -/
def spinup (Y) :=
  play q s j c ((pack P).symm Y)

/-- Aligned coordinates. -/
def drivers (Y) :=
  relief q s j c (spinup q s j c Y)

/-- Graph correction, including thin offset. -/
def correction (y : V P.D.d) :=
  q.L⁻¹ • (U q s j c 0).1 + sheet q s j c y

/-- Processor codec at this seat. -/
def player : Codec P.D where
  p := pole q s c
  r := room q s c
  h := apertures q s c
  center := origin q s c
  P := matrix (prelinear q s c)
  C j := matrix (keylinear q s j c)
  c j := rows P (U q s j c 0).2
  g j Y := rows P (correction q s j c (spinup q s j c Y).2)

variable (Y : P.D.Z)

theorem aligned :
    (player q s c).aligned j Y = weave P (drivers q s j c Y) := by
  dsimp only [Codec.aligned, Codec.raw, player]
  rw [matrix_mulVec]
  let u := U q s j c 0
  let v := normal q s j c ((pack P).symm Y)
  let w := sheet q s j c (spinup q s j c Y).2
  funext i
  cases i with
  | inl r =>
    change thick q s c * v.2 r + u.2 r = u.2 r + thick q s c * v.2 r
    rw [add_comm]
  | inr r =>
    change q.L⁻¹ * thick q s c * v.1 r + (q.L⁻¹ * u.1 r + w r) =
      q.L⁻¹ * (u.1 r + thick q s c * v.1 r) + w r
    rw [← add_assoc, mul_add, mul_assoc]
    rw [add_comm (q.L⁻¹ * (thick q s c * v.1 r)) (q.L⁻¹ * u.1 r)]

theorem thick_coords :
    (player q s c).q j Y = rows P (spinup q s j c Y).2 := by
  funext i
  rw [Codec.q, aligned]
  rfl

theorem reader_input :
    sensor P (drivers q s j c Y) =
      ((player q s c).t j Y 0, (rows P).symm ((player q s c).q j Y)) := by
  rw [thick_coords, ContinuousLinearEquiv.symm_apply_apply, Codec.t, aligned]
  rfl

/-- Decoding realizes playback. -/
theorem decode :
    (player q s c).decode j Y = display q s j c (play q s j c ((pack P).symm Y)) := by
  rw [Codec.decode, aligned]
  change origin q s c + (matrix _).mulVec _ = _
  rw [matrix_mulVec]
  change _ + frame q s c ((weave P).symm (weave P _)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

end

variable {α : Type} {l : Filter α} {q : α → P.Query}
local notation "A" => fun i => Query.a (q i)
local notation "L" => fun i => Query.L (q i)
variable (s : Side) {j : α → ℤ} {c : α → C P} {k : α → K P}

-- Evaluate on site or on node
local notation:max f "ᵒˢ" => (fun i => f (q i) s (c i))
local notation:max f "ᵒⁿ" => (fun i => f (q i) s (j i) (c i))

/-! ## Bounds at a seat and a node -/

private theorem moderate_entry {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : α → ℝ} {f : α → (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (h : Moderate l a f) (i j : ι) :
    Moderate l a (fun u => matrix (f u) i j) := by
  simp only [matrix_apply]
  growth [h, fun u => norm_le_pi_norm (f u (Pi.single j 1)) i]

namespace Site
variable (h : Site l q c)
include h

theorem det_P : ∀ᶠ i in l, |(playerᵒˢ i).P.det| = 1 := by
  filter_upwards [h.frame_jac s] with i hi
  dsimp only [player]
  rw [matrix_det, prelinear, jac_comp (by rw [dimZ, dimJ]), hi,
    jac_symm, weave_jac, inv_one, one_mul]

theorem moderate_P (u v) :
    Moderate l A (fun i => (playerᵒˢ i).P u v) :=
  have m : Moderate l A prelinearᵒˢ :=
    (h.frame_iso s).moderate.clm_comp (Moderate.const _)
  moderate_entry m u v

theorem pos_r : ∀ᶠ i in l, 0 < roomᵒˢ i :=
  ((h.shaped s).surj.and h.safe).mono fun _ hi =>
    div_pos (Ell.width_pos hi.1) (spacing_pos hi.2)

theorem std : ∀ᶠ i in l, (playerᵒˢ i).standard (j i) = latitudeᵒⁿ i :=
  h.safe.mono fun _ hi => standard _ _ hi

theorem of_std
    (m : Moderate l A (fun i => (playerᵒˢ i).standard (j i))) :
    Node l q j c :=
  h.of_latitude s (m.congr (h.std s))

theorem pos_h : ∀ᶠ i in l, ∀ u, 0 < aperturesᵒˢ i u := by
  filter_upwards [h.thick_pos s] with i hi u
  cases u with
  | inl => exact hi
  | inr => exact mul_pos (inv_pos.mpr (q i).L_pos) hi

theorem thin_size :
    ModBoth l A thinᵒˢ (fun i => (q i).L⁻¹ * (q i).t) := by
  unfold thin
  growth [h.thick_size s]

theorem tiny_h : Tiny l A aperturesᵒˢ := by
  apply Tiny.pi
  rintro (u|u)
  · change Tiny l A thickᵒˢ
    growth [h.thick_size s, h.spanT, h.tiny_w]
  · change Tiny l A thinᵒˢ
    growth [h.thin_size s, h.spanT, h.tiny_w, h.sep]

theorem moderate_h_inv :
    Moderate l L (fun i => (aperturesᵒˢ i)⁻¹) := by
  apply Moderate.pi
  rintro (u|u)
  · change Moderate l L (fun i => (thickᵒˢ i)⁻¹)
    growth [h.thick_size s, h.spanT, h.sep]
  · change Moderate l L (fun i => (thinᵒˢ i)⁻¹)
    growth [h.thin_size s, h.spanT, h.sep]

/-- Processor aperture product is exactly our budget. -/
theorem prod_h : ∀ᶠ i in l, (∏ u, aperturesᵒˢ i u) = budgetZᵒˢ i := by
  filter_upwards [h.thick_pow s] with i hi
  rw [Fintype.prod_sum_type]
  change (∏ _u : Fin P.D.d, thickᵒˢ i) * (∏ _u : Fin P.D.d, thinᵒˢ i) = _
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, thin]
  rw [mul_pow, inv_pow, mul_comm _ (thickᵒˢ i ^ _), ← mul_assoc, ← pow_add, ← two_mul, hi,
    mul_assoc, mul_inv_cancel₀ (pow_pos (q i).L_pos _).ne', mul_one]

end Site

namespace Node
variable (h : Node l q j c)
include h

theorem det_C : ∀ᶠ i in l, |((playerᵒˢ i).C (j i)).det| = 1 := by
  filter_upwards [h.normal_jac s] with i hi
  dsimp only [player]
  rw [matrix_det, keylinear, jac_comp (by rw [dimZ, dimJ]),
    jac_comp (by rw [dimZ, dimK]), weave_jac, hi, jac_symm, pack_jac,
    inv_one, one_mul, one_mul]

theorem moderate_C (u v) :
    Moderate l A (fun i => (playerᵒˢ i).C (j i) u v) :=
  have m : Moderate l A keylinearᵒⁿ :=
    (Moderate.const _).clm_comp
      ((h.normal_iso s).moderate.clm_comp (Moderate.const _))
  moderate_entry m u v

theorem tiny_c : Tiny l A (fun i => (playerᵒˢ i).c (j i)) :=
  have t := h.tiny_w.of_modLe (h.empty.U_range s).narrow
  (Moderate.const (rows P).toContinuousLinearMap).clm_apply_tiny t

variable {Y : α → P.D.Z}

theorem spinup_rapid (hy : Moderate l A Y) :
    Rapid l q j c (fun i => spinupᵒⁿ i (Y i)) :=
  h.play_range s ((Moderate.const (pack P).symm.toContinuousLinearMap).clm_apply hy)

theorem tiny_g (hy : Moderate l A Y) :
    Tiny l A (fun i => (playerᵒˢ i).g (j i) (Y i)) := by
  have t : Tiny l A (fun i => correctionᵒⁿ i (spinupᵒⁿ i (Y i)).2) := by
    unfold correction
    growth [h.sheet_bound s (h.spinup_rapid s hy).narrow,
      (h.empty.U_range s).short.fst, h.tiny_w, h.sep]
  exact (Moderate.const (rows P).toContinuousLinearMap).clm_apply_tiny t

end Node

/-! ## Pairing -/

variable {d : α → C P}
local notation "An" => fun i => Query.a (Query.next (q i))
local notation "outPlayer" => fun i => player (Query.next (q i)) Side.future (d i)

private theorem ratio_moderate {a x y : α → ℝ} (h : ModLe l a x y) :
    Moderate l a (fun i => x i / y i) := by growth [h]

namespace Seam

theorem r_both (h : Seam l q c d) :
    ModBoth l An (fun i => room (q i).next .future (d i))
      (fun i => room (q i) .past (c i)) := by
  growth [h.room_size .past, h.right.room_size .future, h.pitch_size, h.next.pitch_size,
    h.compare_next P.w_regular, h.compare_next P.L_regular, h.scale_next]

theorem h_both (h : Seam l q c d) (u) :
    ModBoth l An (fun i => apertures (q i).next .future (d i) u)
      (fun i => apertures (q i) .past (c i) u) := by
  cases u <;> simp only [apertures, Sum.elim_inl, Sum.elim_inr]
  · growth [h.thick_size .past, h.right.thick_size .future, h.compare_next P.t_regular,
      h.scale_next]
  · growth [h.thin_size .past, h.right.thin_size .future, h.compare_next P.t_regular,
      h.compare_next P.L_regular, h.scale_next]

theorem paired_stretch {S : Late P.Outer α} (h : Seam S.l q c d) :
    Codec.Stretch S An (fun i => player (q i) .past (c i)) outPlayer where
  r := ratio_moderate h.r_both.1
  r' := ratio_moderate h.r_both.2
  h := Moderate.pi (fun u => ratio_moderate (h.h_both u).1)
  h' := Moderate.pi (fun u => ratio_moderate (h.h_both u).2)
  det := by
    refine (h.stretch.tiny.scale h.scale_next.1).congr ?_
    filter_upwards [h.prod_h .past, h.right.prod_h .future] with i x y
    dsimp only [fat, player]
    rw [Finset.prod_div_distrib, x, y, mul_div_mul_comm]

end Seam

local notation "dst" => fun i => land (q i) (j i) (c i) (k i)
local notation "recording" => fun i => record (q i) (j i) (c i) (k i)
local notation "inPlayer" => fun i => player (q i) Side.past ((dst) i)

/-- Pairing once we know both players are good. -/
theorem Meeting.paired_of_good {S : Late P.Outer α} (h : Meeting S.l q j c k d)
    (hs : Subscale S.l (fun i => (q i).next.L) S.L)
    (hi : Codec.Good S An inPlayer) (ho : Codec.Good S An outPlayer) :
    (route P).Paired S (fun i => (q i).next)
      (fun i => dock (q i) (j i) (c i, k i)) d := by
  have lat := h.arrived.std .past (j := j)
  refine ⟨inPlayer, outPlayer, j, (fun i => pack P ((recording) i)),
    hi, ho, h.mating.paired_stretch, ?_, ?_, ?_⟩
  · filter_upwards [lat, h.incoming, h.record_bound] with i e hi hr
    rw [e]
    exact ⟨hi.1.trans (by norm_num), (norm_pack ..).trans hr⟩
  · filter_upwards [h.recorded] with i he
    rw [decode, ContinuousLinearEquiv.symm_apply_apply]
    exact he
  intro j' Y' _ hl hy z hz
  refine h.send (j' := j') (y' := fun i => (pack P).symm (Y' i)) ?_ ?_ ?_
  · refine (hl.scale h.scale_next.2).congr ?_
    filter_upwards [lat, h.right.std .future (j := j')] with i a b
    rw [a, b]
  · refine ((Moderate.const (pack P).symm.toContinuousLinearMap).clm_apply_tiny
      (hy.scale h.scale_next.2)).congr (.of_forall fun i => ?_)
    change (pack P).symm (Y' i - pack P ((recording) i)) = _
    rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]
  · simp only [decode] at hz
    exact hz.scale hs

/-! ## Small center for codec headroom -/

theorem Site.origin_small (h : Site l q c) :
    ∀ᶠ i in l, ‖originᵒˢ i‖ ≤ ((q i).pier s).a ^ (-1/8000 : ℝ) := by
  have n := h.range.near s (t := aimᵒˢ) (h.tiny_w.of_modLe (h.aim_err s))
  filter_upwards [n.z_small h.terminals h.half] with i hi
  rw [← span_pier (q i) s (c i)]
  exact hi

variable {S : Late P.Outer α}

theorem headroom_le (w : Here S q) (hn : ∀ᶠ i in S.l, S.n i = (q i).n) :
    ∀ᶠ i in S.l, 0 < Codec.headroom S i ∧ Codec.headroom S i ≤ (q i).u := by
  have small : ∀ᶠ k in Three.hierarchy, k.prog ≤ k.η := by knobs
  filter_upwards [hn, w.proj, w.query.eventually (P.query_k.eventually small)] with i hi ei hs
  rw [Codec.headroom, w.rate, ei]
  refine ⟨Real.rpow_pos_of_pos (S.L_pos _) _, ?_⟩
  have e : S.L i = (q i).L := congrArg (fun n : ℕ => (2 : ℝ) ^ n) hi
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le (q i).one_le_L hs

theorem Site.center_headroom (h : Site S.l q c)
    (w : Here S (fun i => (q i).pier s)) (hn : ∀ᶠ i in S.l, S.n i = ((q i).pier s).n) :
    Tendsto (fun i => Codec.headroom S i • originᵒˢ i) S.l (nhds 0) := by
  growth [h.origin_small s, headroom_le w hn, (h.pier s).big,
    P.sep_u_a.comp_tendsto w.query]

/-! ## Closing the local geometric proof obligations

The same small-center estimate verifies a remaining size test on
actual tracks; this completes all inputs needed by the link
measure theory.
-/

theorem Cargo.chart_small (h : Cargo l q j c k) :
    ∀ᶠ i in l, ‖chartᵒⁿ i (k i)‖ ≤ 1/4 := by
  growth [h.origin_small s, h.chart_err s, h.tiny_w, (h.pier s).big]

theorem ready (r : Setup P) : ∀ᶠ q in P.queries, Ready q := by
  have a : ∀ᶠ q in P.queries, ∀ x : ℤ × C P,
      Admits q .track x.1 x.2 → CapOK q x.1 x.2 := by
    apply every
    intro α l q x h hx
    exact (World.admitted ⟨h, r⟩ hx).cap_ok
  have b : ∀ᶠ q in P.queries, ∀ x : ℤ × Booking P.D,
      x.2 ∈ page q .track x.1 → Waybill q x.1 x.2 := by
    apply every
    intro α l q x h hx
    have g : Sailing .track l q (fun i => (x i).1) (fun i => (x i).2.1) (fun i => (x i).2.2) :=
      World.sail ⟨h, r⟩ hx
    exact g.waybill (g.chart_small .future) (g.arrived.chart_small .past)
  filter_upwards [borders, fits r, a, b, unique r] with q d f a b u
  exact ⟨d, f, fun {_ _} => a (_, _), fun {_ _} => b (_, _), u⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Link
