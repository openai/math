module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.RouterAndNodalStability

/-!
# Latch design: mesh and tiles

Here we construct the specific latch K used in the nodal strategy on
the decision mesh from Game, Fabric.

Indices increase as time runs **backwards**. Successor in time:
`after` (clamps the endpoint). Cyclic predecessor: `prev`.
A decision `i` begins a closed `tile`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw.Spool.Nodal

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale] [Params]

/-! ## Numbering -/

section
open Index (encode integer)

def first : Node := ⟨_, count.last_mem⟩
def last : Node := ⟨_, count.zero_idx⟩

variable {i j : Node}

lemma low (i : Node) : encode last ≤ encode i := (Index.mem i).2.1
lemma high (i : Node) : encode i ≤ encode first := (Index.mem i).2.2

open Classical

/-- Next, or last at the end. -/
def after (i : Node) : Node :=
  ⟨if i = last then 0 else encode i - 1, by
    split
    · exact Index.mem last
    · next h =>
        exact irange_here (irange_pred (zero_mem _) (Index.mem i)
          ((low i).lt_of_ne (Index.inj.ne (Ne.symm h))))⟩

/-- Cyclic predecessor. -/
def prev (i : Node) : Node :=
  ⟨if i = first then 0 else encode i + 1, by
    split
    · exact Index.mem last
    · next h =>
        exact ⟨add_mem (integer i) (one_mem _), add_nonneg (low i) zero_le_one,
          (cInt_succ_le_iff (integer i) (integer first)).mpr
            ((high i).lt_of_ne (Index.inj.ne h))⟩⟩

lemma sel (j : Node) : Select (fun i => i = j) :=
  Change.id.select_eq (.const j)

lemma change_after : Change after :=
  (sel last).branch_ite (.const 0) (Varies.encode.sub (.const 1))

lemma change_prev : Change prev :=
  (sel first).branch_ite (.const 0) (Varies.encode.add (.const 1))

lemma after_last : after last = last := Subtype.ext (ite_eq_left rfl)
lemma prev_first : prev first = last := Subtype.ext (ite_eq_left rfl)

lemma after_code (h : i ≠ last) : encode (after i) = encode i - 1 := ite_eq_right h
lemma prev_code (h : i ≠ first) : encode (prev i) = encode i + 1 := ite_eq_right h

lemma after_ne (h : i ≠ last) : after i ≠ first := by
  have : encode (after i) < encode i := by rw [after_code h]; exact sub_one_lt _
  exact fun e => (this.trans_le (high i)).ne (congrArg _ e)

lemma prev_ne (h : i ≠ first) : prev i ≠ last := by
  have : encode i < encode (prev i) := by rw [prev_code h]; exact lt_add_one _
  exact fun e => ((low i).trans_lt this).ne' (congrArg _ e)

lemma prev_after (h : i ≠ last) : prev (after i) = i :=
  Index.inj (by rw [prev_code (after_ne h), after_code h, sub_add_cancel])

lemma after_prev (h : i ≠ first) : after (prev i) = i :=
  Index.inj (by rw [after_code (prev_ne h), prev_code h, add_sub_cancel_right])

/-! ## Tiles -/

lemma time_sub (i j : Node) :
    time i - time j = mesh * (encode j - encode i) := by
  unfold time center
  ring

lemma apart_aux (h : encode j < encode i) : time i + mesh ≤ time j := by
  rw [← le_sub_iff_add_le', time_sub]
  exact le_mul_of_one_le_right mesh_pos.le
    (le_sub_iff_add_le'.mpr ((cInt_succ_le_iff (integer j) (integer i)).mpr h))

lemma apart (h : i ≠ j) : time i + mesh ≤ time j ∨ time j + mesh ≤ time i :=
  (lt_or_gt_of_ne (Index.inj.ne h.symm)).imp apart_aux apart_aux

lemma earliest (i) : time first ≤ time i := by
  rw [← sub_nonneg, time_sub]
  exact mul_nonneg mesh_pos.le (sub_nonneg.mpr (high i))

lemma time_after (h : i ≠ last) : time (after i) = time i + mesh := by
  rw [add_comm, ← sub_eq_iff_eq_add, time_sub, after_code h, sub_sub_cancel, mul_one]

lemma after_ge (i) : time i ≤ time (after i) := by
  by_cases h : i = last
  · rw [h, after_last]
  · rw [time_after h]
    exact le_add_of_nonneg_right mesh_pos.le

def right (i) := if i = last then finish else time (after i)

/-- Tile beginning at a decision. -/
def tile (i) := Icc (time i) (right i)
def dawnSpan := Icc start (time first)

lemma length (i) : right i - time i ∈ Icc (mesh / 3) mesh := by
  unfold right
  split
  · subst i
    rw [time, center, sub_sub_cancel, show encode last = 0 from rfl, zero_add, div_eq_mul_one_div]
    exact ⟨mul_le_mul_of_nonneg_left phase_band.1 mesh_pos.le,
      mul_le_of_le_one_right mesh_pos.le (phase_band.2.trans (by norm_num))⟩
  · rw [time_after ‹_›, add_sub_cancel_left]
    exact ⟨div_le_self mesh_pos.le (by norm_num), le_rfl⟩

lemma right_le (i) : right i ≤ time i + mesh := sub_le_iff_le_add'.mp (length i).2

lemma left_mem (i) : time i ∈ tile i :=
  left_mem_Icc.mpr (sub_nonneg.mp ((div_nonneg mesh_pos.le (by norm_num)).trans (length i).1))

lemma right_mem (i) : right i ∈ tile i := right_mem_Icc.mpr (left_mem i).2

lemma tile_ord (i) : (tile i).OrdConnected := ordConnected_Icc

lemma dawn_ord : dawnSpan.OrdConnected := ordConnected_Icc

variable {t : 𝓡}

lemma near (h : t ∈ tile i) : ‖t - time i‖ ≤ ‖mesh‖ :=
  norm_mono (sub_nonneg.mpr h.1) ((sub_le_sub_right h.2 _).trans (length i).2)

lemma near_prev (h : t ∈ tile i) (hi : i ≠ first) :
    ‖t - time (prev i)‖ ≤ ‖mesh‖ := by
  have e := time_after (prev_ne hi)
  rw [after_prev hi] at e
  exact um_trans (near h) (by rw [e, add_sub_cancel_left])

/-- Use a ceiling (we number backward) to locate an arbitrary time. -/
lemma cover (ht : t ∈ span) : t ∈ dawnSpan ∨ ∃ i, t ∈ tile i := by
  rcases le_total t (time first) with h | h
  · exact .inl ⟨ht.1, h⟩
  right
  rcases le_total (time last) t with u | u
  · exact ⟨last, u, by rw [right, ite_eq_left rfl]; exact ht.2⟩
  let q := (time last - t) / mesh
  have lo : 0 ≤ q := div_nonneg (sub_nonneg.mpr u) mesh_pos.le
  have diff (i) : time last - time i = encode i * mesh := by
    rw [time_sub, show encode last = 0 from rfl, sub_zero, mul_comm]
  have cmp i : time i ≤ t ↔ q ≤ encode i := by
    unfold q
    rw [div_le_iff₀ mesh_pos, ← diff, sub_le_sub_iff_left]
  let i : Node := ⟨_, cceil_mem q, lo.trans (le_cceil q),
    (cceil_le (integer first)).mpr ((cmp first).mp h)⟩
  refine ⟨i, (cmp i).mpr (le_cceil q), ?_⟩
  unfold right
  split
  · exact ht.2
  · rename_i ne
    by_contra! lt
    have v := (cceil_le (integer (after i))).mpr ((cmp _).mp lt.le)
    rw [after_code ne] at v
    exact (sub_one_lt (encode i)).not_ge v

lemma tile_sub (i) : tile i ⊆ span := by
  refine Icc_subset_Icc (time_span i).1 ?_
  unfold right
  split
  · exact le_rfl
  · exact (time_span _).2

lemma dawn_sub : dawnSpan ⊆ span := Icc_subset_Icc le_rfl (time_span first).2

lemma first_in : time first ∈ dawnSpan := ⟨(time_span first).1, le_rfl⟩

lemma first_bound : time first < hand 20 + mesh := by
  by_contra! h
  have eq : center (encode first + 1) = time first - mesh := by
    unfold time center
    ring
  obtain ⟨i, hi⟩ := (decision_iff _).mp (show Decision (time first - mesh) from
    ⟨le_sub_iff_add_le.mpr h, _, add_mem (integer first) (one_mem _),
      add_nonneg (low first) zero_le_one, eq.symm⟩)
  exact (earliest i).not_gt (hi.trans_lt (sub_lt_self _ mesh_pos))

section
variable [HarmonicTransfer.FarApart]

private lemma mesh_margin : mesh < margin := col_lt margin_pos.le (by trop)

lemma hand_tick {k l : 𝓡} (h : k + 1 ≤ l) : hand k + mesh < hand l :=
  lt_of_lt_of_le (by rw [← hand_next]; gcongr; exact mesh_margin) (hand_mono h)

lemma first_short : time first < hand 21 :=
  first_bound.trans (hand_tick (by norm_num))

lemma late_cover (ht : t ∈ span) (lt : hand 24 ≤ t) : ∃ i, i ≠ first ∧ t ∈ tile i := by
  have h : right first < t := calc
    right first ≤ time first + mesh := right_le first
    _ < hand 21 + mesh := by gcongr; exact first_short
    _ < t := (hand_tick (by norm_num)).trans_le lt
  obtain h' | ⟨i, hi⟩ := cover ht
  · exact False.elim (h.not_ge (h'.2.trans (left_mem first).2))
  · exact ⟨i, fun eq => h.not_ge (eq ▸ hi.2), hi⟩

lemma dawn_short (ht : t ∈ dawnSpan) : ‖t - start‖ ≤ ‖margin‖ := by
  have h := norm_mono (sub_nonneg.mpr ht.1)
    (sub_le_sub_right (ht.2.trans first_short.le) _)
  exact h.trans_eq (hand_separated (by
    rw [show (21 : 𝓡) - -8 = 29 from by norm_num, norm_ofNat_col]))

end

/-! ## Telescope estimate for an error field -/

private lemma norm_telescope {f : Node → AsymptoticVector3} {A} (hf : Varies f) (hi : ‖f first‖ ≤ A)
    (step : ∀ j, j ≠ last → ‖f (after j) - f j‖ ≤ A)
    (i : Node) : ‖f i‖ ≤ ‖Index.size Node‖ * A := by
  have span : irange (encode i) (encode first) ⊆ count.idx :=
    irange_mono (low i) le_rfl
  have e := norm_sub_le_of_forall_succ_le (A := A) (integer i) (integer first) (high i)
    (hf.ni.mono span) (fun k hk => by
      have p := ((low i).trans hk.2.1).trans_lt (lt_add_one k)
      let j : Node := ⟨k + 1, span (irange_succ hk)⟩
      have ne : j ≠ last := fun eq => p.ne' (congrArg encode eq)
      have u : encode (after j) = k := (after_code ne).trans (add_sub_cancel_right k 1)
      rw [show k + 1 = encode j from rfl, ← u, Index.decode_encode, Index.decode_encode]
      exact um_symm (step j ne))
  rw [Index.decode_encode, Index.decode_encode] at e
  have nn := (norm_nonneg _).trans hi
  have s1 : 1 ≤ ‖Index.size Node‖ := count.cost
  exact um_transfer (hi.trans (le_mul_of_one_le_left nn s1)) (um_symm e)
    (mul_le_mul_of_nonneg_right (norm_mono (sub_nonneg.mpr (high i))
      ((sub_le_self _ (low i)).trans (Index.less first).le)) nn)

/-- Telescope a regular family, estimating any priced jet by the discrete
norm inequality on the encoded interval. -/
theorem telescope {b : Box AsymptoticVector3}
    {D : Node → AsymptoticVector3 → AsymptoticVector3} {A : ℝ}
    (hb : IsOpen b.U) (hd : Store b.U D) (init : Tab b (D first) A)
    (step : ∀ i, i ≠ last → Tab b (D (after i) - D i) A)
    (i : Node) : Tab b (D i) (‖Index.size Node‖ * A) := by
  have nn := mul_nonneg (norm_nonneg (Index.size Node)) init.nonneg
  refine ⟨hd.slice i, nn, fun x hx h => ?_⟩
  have reg j := (hd.slice j).regAt (hb.mem_nhds hx)
  refine .of_bound (reg i) fun u v hu hv hlen =>
    norm_telescope ((hd.cds hb (u ++ v)).varies hx)
      ((init.pass x hx h).bound u v hu hv hlen) (fun j ne => ?_) i
  rw [← (reg (after j)).cdr.cds_sub (reg j).cdr]
  exact ((step j ne).pass x hx h).bound u v hu hv hlen

end

/-!
## Short pulses

We sample just before each decision; kick just after. Pulses are
derivatives of ramps. The ramp `weight i` for a kick thus transitions
during a short part of the tile. To transmit to the next node's
sample, hold using the difference of two successive ramps.
-/

section
open Filter Topology

abbrev beat := gap 617

lemma positive : 0 < beat := cpowN_pos _

abbrev rise (a : 𝓡) := cramp a beat
def pulse (a : 𝓡) := dirDerivWithin univ 1 (rise a)

variable {a t : 𝓡}
abbrev ticks := {v : 𝓡 | ‖v‖ ≤ ‖beat‖}

lemma left_germ (h : t < a) : rise a =ᶠ[𝓝 t] fun _ => 0 :=
  (eventually_lt_nhds h).mono fun _ hx => cramp.left positive hx.le

lemma pulse_support (h : pulse a t ≠ 0) : t ∈ Icc a (a + beat) := by
  have no c (he : rise a =ᶠ[𝓝 t] fun _ => c) :=
    h ((cds_congr_nhds he [1]).trans (dirDerivWithin_const _ _))
  refine ⟨le_of_not_gt fun ht => no 0 (left_germ ht), le_of_not_gt fun ht => no 1 ?_⟩
  filter_upwards [lt_mem_nhds ht] with x hx
  exact cramp.right positive hx.le

lemma pulse_narrow (h : pulse a t ≠ 0) : ‖t - a‖ ≤ ‖beat‖ :=
  norm_mono (sub_nonneg.mpr (pulse_support h).1) (sub_le_iff_le_add'.mpr (pulse_support h).2)

lemma pulse_regular (a) : Regular (pulse a) :=
  (cramp.reg a beat).cd uniqueDiffOn_univ _

lemma pulse_vector (a u t : 𝓡) (x : AsymptoticVector3) :
    intervalIntegral u t (fun r => pulse a r • x) = (rise a t - rise a u) • x := by
  have mass : intervalIntegral u t (pulse a) = rise a t - rise a u :=
    (intervalIntegral_dirDerivWithin (cramp.reg a beat) _ _ _).trans (one_smul _ _)
  rw [← mass]
  exact intervalIntegral_smul_const ((pulse_regular a).ni.mono (subset_univ _)) x

lemma rise_jet {P} (hp : a ≤ t → P ⊆ ticks) : JetBound P (rise a) t 1 := by
  rcases lt_or_ge t a with h | h
  · exact ((JetBound.const 0).mono (by simp)).congr (left_germ h)
  · exact (cramp.jetNorm le_rfl).mono_set (hp h)

lemma pulse_jet {P} (hp : a ≤ t → P ⊆ ticks) : JetBound P (pulse a) t ‖beat‖⁻¹ := by
  have h := rise_jet (fun ht => union_subset (hp ht) (Subset.refl ticks))
  exact ((h.dirDerivWithin_of_smul_mem positive.ne'
    (.inr (by simp [ticks]))).mono_set subset_union_left).mono
    (by simp)

lemma pulse_size (a t) : ‖pulse a t‖ ≤ ‖beat‖⁻¹ :=
  (pulse_jet (fun _ => Subset.rfl)).norm

lemma rise_store {s : Node → 𝓡} (hs : Varies s) :
    Store univ (fun i => rise (s i)) := by
  have h : Store univ (fun (_ : Node) (x : 𝓡) => x) := Store.const RegularOn.id
  unfold rise cramp
  simp only [div_eq_mul_inv]
  exact ((h.sub hs.store).joint.mul (.const _)).cstep

/-! ### Pricing pulses -/

def earlier i := time i - (beat + beat)
def later i := time i + beat
def listen i := pulse (earlier i)
def kick i := pulse (later i)

/-- Current decision's weight in interpolation across its tile. -/
abbrev weight i := rise (later i)

/-- Hold for the next decision's listening window. -/
def hold i := weight i - weight (after i)

lemma weight_price i t : ‖weight i t‖ ≤ 1 := (cramp.jetNorm le_rfl).norm

section
variable [HarmonicTransfer.FarApart]

lemma gap_small : gap 642 < beat :=
  col_lt positive.le (by trop)

lemma narrow : beat + beat < mesh / 3 :=
  col_lt (div_nonneg mesh_pos.le (by norm_num))
    (by trop [show ‖(3 : 𝓡)‖ = 1 by rw [norm_ofNat_col]])

lemma early (i) : hand 14 < earlier i :=
  lt_sub_iff_add_lt.mpr <| calc
    _ < hand 14 + mesh :=
      add_lt_add_right (narrow.trans_le (div_le_self mesh_pos.le (by norm_num))) _
    _ < _ := (hand_tick (by norm_num)).trans_le (hand_le_time i)

omit [HarmonicTransfer.FarApart] in
lemma later_variation : Varies later :=
  time_varies.add (.const _)

omit [HarmonicTransfer.FarApart] in
lemma late (i) : hand 14 < later i :=
  ((hand_mono (by norm_num)).trans (hand_le_time i)).trans_lt
    (lt_add_of_pos_right _ positive)

section
variable (v : Venue)

lemma pace_small (h : hand 14 < t) : (clock v).thin t ⊆ ticks := by
  rintro u (hu | hu | hu)
  · exact False.elim (h.not_ge hu.1)
  · exact hu.2.trans (by trop)
  · exact hu.2.trans (by trop)

lemma pulse_bill {s : Node → 𝓡} (hs : Varies s) (he : ∀ i, hand 14 < s i) :
    Bill (clock v) (fun i => pulse (s i)) (cost 641) :=
  have store := ((rise_store hs).cd isOpen_univ 1).mono (subset_univ v.b.U)
  ⟨store, fun i => Tab.of_cjet rfl (store.slice i) (by trop) fun _ _ _ =>
    (pulse_jet (fun h => pace_small v ((he i).trans_le h))).mono (by trop)⟩

lemma hold_bill : Bill (clock v) hold (cost 641) :=
  have store := (rise_store later_variation).mono (subset_univ v.b.U)
  have bill : Bill (clock v) weight 1 :=
    ⟨store, fun i => Tab.of_cjet rfl (store.slice i) zero_le_one fun _ _ _ =>
      rise_jet fun h => pace_small v ((late i).trans_le h)⟩
  (bill.sub (bill.pull change_after)).mono (by trop)

end

/-! ### Windows and timing -/

variable {i j : Node}

omit [HarmonicTransfer.FarApart] in
lemma before (i) : earlier i + beat ≤ time i - beat :=
  le_sub_iff_add_le.mpr (by rw [add_assoc, earlier, sub_add_cancel])

lemma listen_early (h : listen i t ≠ 0) : t < time i - gap 642 :=
  ((pulse_support h).2.trans (before i)).trans_lt (by gcongr; exact gap_small)

lemma listen_fits (i) : Icc (earlier i) (earlier i + beat) ⊆ span :=
  Icc_subset_Icc ((hand_mono (by norm_num)).trans (early i).le)
    ((before i).trans ((sub_le_self _ positive.le).trans (time_span i).2))

lemma listen_mass (i) : rise (earlier i) finish - rise (earlier i) start = 1 := by
  have h := le_add_of_nonneg_right (a := earlier i) positive.le
  rw [rise, cramp.right positive (listen_fits i (right_mem_Icc.mpr h)).2,
    cramp.left positive (listen_fits i (left_mem_Icc.mpr h)).1, sub_zero]

lemma listen_short (h : listen i t ≠ 0) : ‖t - time i‖ ≤ ‖mesh‖ := by
  refine (um_trans (pulse_narrow h) ?_).trans (by trop)
  rw [earlier, sub_right_comm, sub_self, zero_sub, norm_neg]
  exact um_add le_rfl le_rfl

omit [HarmonicTransfer.FarApart] in
lemma kick_narrow (h : kick i t ≠ 0) : ‖t - time i‖ ≤ ‖beat‖ :=
  um_trans (pulse_narrow h) (by rw [later, add_sub_cancel_left])

lemma setback (i) : time i + gap 642 < later i := add_lt_add_right gap_small _

lemma kick_late (h : kick i t ≠ 0) : time i + gap 642 < t :=
  (setback i).trans_le (pulse_support h).1

omit [HarmonicTransfer.FarApart] in
lemma weight_start (i) : weight i (time i) = 0 :=
  cramp.left positive (le_add_of_nonneg_right positive.le)

lemma later_end (i) : later i + beat < right i := by
  rw [later, add_assoc]
  exact lt_sub_iff_add_lt'.mp (narrow.trans_le (length i).1)

lemma weight_end (i) : weight i (right i) = 1 :=
  cramp.right positive (later_end i).le

lemma kick_unique (ht : t ∈ tile i) (hj : kick j t ≠ 0) : j = i := by
  by_contra ne
  rcases apart ne with h | h
  · exact ((pulse_support hj).2.trans_lt (later_end j)).not_ge
      ((right_le j).trans (h.trans ht.1))
  · exact (lt_add_of_pos_right (time j) positive).not_ge
      ((pulse_support hj).1.trans (ht.2.trans ((right_le i).trans h)))

section

omit [HarmonicTransfer.FarApart]

lemma kick_dawn (ht : t ∈ dawnSpan) (i) : kick i t = 0 := by
  by_contra ne
  exact (lt_add_of_pos_right (time i) positive).not_ge
    ((pulse_support ne).1.trans (ht.2.trans (earliest i)))

lemma later_after (i) : later i ≤ later (after i) :=
  add_le_add_left (after_ge i) _

lemma hold_window (h : hold i t ≠ 0) : t ∈ Ioo (later i) (later (after i) + beat) := by
  change cramp _ _ t - cramp _ _ t ≠ 0 at h
  constructor <;> by_contra! ht <;> apply h
  · rw [cramp.left positive ht, cramp.left positive (ht.trans (later_after i)), sub_self]
  · rw [cramp.right positive ((add_le_add_left (later_after i) _).trans ht),
      cramp.right positive ht, sub_self]

end

lemma hold_late (h : hold i t ≠ 0) : time i + gap 642 < t :=
  (setback i).trans (hold_window h).1

lemma between_windows (h : time i + mesh ≤ time j) :
    later i + beat ≤ earlier j := by
  have k : beat + beat + (beat + beat) ≤ mesh :=
    (col_lt mesh_pos.le (by trop)).le
  rw [later, add_assoc, earlier, le_sub_iff_add_le, add_assoc]
  exact (add_le_add_right k _).trans h

lemma holds (hi : i ≠ first) (h : listen i t ≠ 0) : hold (prev i) t = 1 := by
  have e := time_after (prev_ne hi)
  rw [after_prev hi] at e
  have ht : t ≤ later i :=
    (listen_early h).le.trans ((sub_le_self _ (cpowN_pos _).le).trans
      (le_add_of_nonneg_right positive.le))
  rw [hold, after_prev hi]
  change cramp _ _ t - cramp _ _ t = _
  rw [cramp.right positive ((between_windows e.ge).trans (pulse_support h).1),
    cramp.left positive ht, sub_zero]

lemma isolated (h : hold i t ≠ 0) (hj : listen j t ≠ 0) : i ≠ last ∧ after i = j := by
  have ne : i ≠ last := by
    rintro rfl
    exact h (by simp [hold, after_last])
  refine ⟨ne, ?_⟩
  by_contra bad
  rcases apart bad with k | k
  · exact (hold_window h).2.not_ge ((between_windows k).trans (pulse_support hj).1)
  · rw [time_after ne] at k
    have lt : time i < time j :=
      ((lt_add_of_pos_right _ positive).trans (hold_window h).1).trans
        ((listen_early hj).trans_le (sub_le_self _ (cpowN_pos _).le))
    exact k.not_gt (add_lt_add_left lt _)

end

end

/-! ## Assemble our latch -/

open Classical Loom

variable [Loom]

/-- Passive transport to the next decision. -/
def shift (i) (x : AsymptoticVector3) :=
  (g.L (time (after i), x)).G * (g.V (time i, x))ᵀ

/-- Our latch. -/
def K : Latch where
  next := after
  listen := listen
  kick := kick
  hold := hold
  carry i := if i = last then 0 else shift i

theorem valid [HarmonicTransfer.FarApart] : K.OK where
  next := change_after
  ear := pulse_bill v (time_varies.sub (.const _)) early
  boot := pulse_bill v later_variation late
  pause := hold_bill v
  early _ _ _ := listen_early
  late _ _ _ := kick_late
  late_hold _ _ _ := hold_late
  next_time := after_ge
  movement := by
    have V := day.rate.L.fst.fst
    have G := (Bill.const V.adjugate.transpose).atTime time_varies time_mem time_wide
    have fee := (G.pull change_after).matMul
      ((Bill.const V.transpose).atTime time_varies time_mem time_wide)
    have s : sunny.Gives (design (cost 548) geometryPace) :=
      .design (by trop) fun _ => Subset.rfl
    exact (sel last).bill_ite (Bill.zero.mono (by trop)) ((fee.restrict s.spatial).mono (by trop))

end PressureFeedback.PressureLaw.Spool.Nodal

end

end OAI.MathematicalPhysics.NavierStokes
