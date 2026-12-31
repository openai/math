module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Layer.SmoothRepresentatives
import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.Patches
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.Tactic.TinyLinarith.SmallLinearGoals


open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.PhysicalTransfer.Layer.Tapes

open Analysis.AsymptoticField Set Function Filter
open scoped ContDiff Topology FastNormed FastVector FastCol

section Periodic

/-! ### Real construction

In coordinate `j`, on the patch `(-1/2, 1)`, interpolate from `g` to its unit
translate. This works as long as the cutoff is 0 to the left of 0, 1 to the
right of 1/2. Repeat periodically.
-/

abbrev X := ℝ × R3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Real
variable (j : Fin 3)

def turn (n : ℝ) (x : X) : X :=
  (x.1, x.2 - n • unitVec j)

theorem turn_coord (n : ℝ) (x : X) :
    (turn j n x).2 j = x.2 j - n := by
  simp [turn, unitVec]

theorem turn_add (n m : ℝ) (x : X) :
    turn j n (turn j m x) = turn j (m + n) x := by
  simp [turn, add_smul, sub_sub]

def patch (g : X → E) (x : X) : E :=
  g x + Real.smoothTransition (x.2 j + x.2 j) • (g (turn j 1 x) - g x)

def glue (g : X → E) (x : X) : E :=
  patch j g (turn j ⌊x.2 j⌋ x)

theorem smooth_turn (n : ℝ) : ContDiff ℝ ∞ (turn j n) :=
  contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)

public theorem smooth_coord : ContDiff ℝ ∞ (fun x : R3 => x j) :=
  (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff

theorem smooth_var : ContDiff ℝ ∞ (fun x : X => x.2 j) :=
  (smooth_coord j).comp contDiff_snd

theorem smooth_patch {g : X → E} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (patch j g) :=
  hg.add ((Real.smoothTransition.contDiff.comp ((smooth_var j).add (smooth_var j))).smul
    ((hg.comp (smooth_turn j 1)).sub hg))

theorem patch_left (g : X → E) {x : X} (hx : x.2 j ≤ 0) :
    patch j g x = g x := by
  rw [patch, Real.smoothTransition.zero_of_nonpos (add_nonpos hx hx), zero_smul, add_zero]

theorem patch_right (g : X → E) {x : X} (hx : 1/2 ≤ x.2 j) :
    patch j g x = g (turn j 1 x) := by
  have : 1 ≤ x.2 j + x.2 j := by tiny_linarith
  rw [patch, Real.smoothTransition.one_of_one_le this, one_smul, add_sub_cancel]

theorem agree (g : X → E) (n : ℤ) (y : X)
    (hy : y.2 j ∈ Ioo ((n : ℝ) - 1/2) (n + 1)) :
    glue j g y = patch j g (turn j n y) := by
  obtain ⟨hl, hr⟩ := hy
  rcases lt_or_ge (y.2 j) n with h | h
  · have e : ⌊y.2 j⌋ = n - 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> tiny_linarith)
    rw [glue, e, Int.cast_sub, Int.cast_one, patch_right, turn_add, sub_add_cancel]
    · exact (patch_left j g (by rw [turn_coord]; tiny_linarith)).symm
    · rw [turn_coord]; tiny_linarith
  · rw [glue, Int.floor_eq_iff.mpr ⟨h, hr⟩]

/-- Germ at an arbitrary point: don't differentiate a floor. -/
theorem germ (g : X → E) (x : X) :
    glue j g =ᶠ[𝓝 x] patch j g ∘ turn j ⌊x.2 j⌋ := by
  have hl : (⌊x.2 j⌋ : ℝ) - 1/2 < x.2 j := by tiny_linarith [Int.floor_le (x.2 j)]
  filter_upwards [(smooth_var j).continuous.continuousAt
    (Ioo_mem_nhds hl (Int.lt_floor_add_one _))] with y hy using agree j g _ y hy

theorem smooth_glue {g : X → E} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (glue j g) := contDiff_iff_contDiffAt.mpr fun x =>
  ((smooth_patch j hg).comp (smooth_turn j _)).contDiffAt.congr_of_eventuallyEq (germ j g x)

theorem glue_turn (g : X → E) (n : ℤ) (x : X) :
    glue j g (turn j n x) = glue j g x := by
  rw [glue, turn_coord, Int.floor_sub_intCast, turn_add, Int.cast_sub, add_sub_cancel, glue]

theorem turns (k : Fin 3) (n m : ℝ) (x : X) :
    turn j n (turn k m x) = turn k m (turn j n x) := by
  simp only [turn]
  rw [sub_right_comm]

theorem glue_preserve {k : Fin 3} (h : j ≠ k) {g : X → E} {n : ℝ}
    (hg : ∀ x, g (turn k n x) = g x) (x : X) :
    glue j g (turn k n x) = glue j g x := by
  have e (y : X) : (turn k n y).2 j = y.2 j := by
    simp [turn, unitVec, h]
  rw [glue, glue, e, turns j k, patch, e, turns j k, hg, hg, patch]

def repeatBoth (g : X → E) : X → E := glue 1 (glue 0 g)

theorem per_repeat (g : X → E) (s : ℝ) : Per (fun q => repeatBoth g (s, q)) := by
  rintro q q' ⟨⟨n, hn⟩, ⟨m, hm⟩, hz⟩
  change q 0 - q' 0 = _ at hn
  change q 1 - q' 1 = _ at hm
  have e : (s, q') = turn 1 m (turn 0 n (s, q)) := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> simp [turn, unitVec, ← hn, ← hm]
    exact (sub_eq_zero.mp hz).symm
  change glue _ _ _ = glue _ _ (s, q')
  rw [e, glue_turn, glue_preserve 1 (by decide) (glue_turn 0 g n)]

theorem pattern {g : X → E} (hg : ContDiff ℝ ∞ g) :
    Pattern (curry (repeatBoth g)) :=
  ⟨smooth_glue _ (smooth_glue _ hg), per_repeat g⟩

end Real

/-! ### Smooth representation

On every representative sequence a fixed (possibly sequence-valued)
shift works locally. The patch and each of its floor translates represent
the desired field (because it is periodic). -/

variable [Scale]

public abbrev slabS : Set (CEu 3) := cslab 10
public abbrev strip (I : Set 𝓡) := I ×ˢ slabS

public theorem sm_coord (j : Fin 3) :
    SMRep (fun _ (q : R3) => q j) (fun q : CEu 3 => q.toVc j) :=
  CEu.toVc_smooth.proj j

theorem open_slab : OpenRep slabS := by
  have : slabS = (fun q : CEu 3 => q.toVc 2) ⁻¹' Ioo (-10) 10 :=
    ext fun _ => abs_lt
  rw [this]
  exact (OpenRep.Ioo _ _).preimage (sm_coord 2).regOn.ni

abbrev CX := 𝓡 × CEu 3

def cturn (j : Fin 3) (k : 𝓡) (x : CX) : CX :=
  (x.1, x.2 - k • CEu.ofVc (asymptoticUnitVec j))

variable {I : Set 𝓡}

public theorem axis_deck {j : Fin 3} (hj : j ≠ 2) {k : 𝓡} (hk : k ∈ cInt) :
    CDeck (k • asymptoticUnitVec j) := by
  simp [CDeck, asymptoticUnitVec, Pi.single_apply, Ne.symm hj]
  constructor <;> split <;> simp [hk]

section General
variable {Y : Type} [Model Y (fun _ => E)]
variable {g : ℕ → (ℝ × R3) → E} {f : (𝓡 × CEu 3) → Y} {j : Fin 3}

def periodic (f : CX → Y) (I : Set 𝓡) : Prop :=
  ∀ s ∈ I, CPerOn (cslab 10) (fun q => f (s, CEu.ofVc q))

/-- A fixed horizontal deck translation (variable upstairs with
moderate size) gives the same field. -/
theorem sm_turn (hg : SMRepOn g f (strip I)) (hf : periodic f I)
    (hj : j ≠ 2) {n : ℕ → ℝ} {k : 𝓡} (hn : Represents n k) (hk : k ∈ cInt) :
    SMRepOn (fun i => g i ∘ turn j (n i)) f (strip I) := by
  have t : SMRepOn (fun i => turn j (n i)) (cturn j k) (strip I) :=
    SMRepOn.id.fst.prodMk (SMRepOn.id.snd.sub
      (.const (hn.smul (SMRepOn.represents_unitVec j))))
  have d := axis_deck hj hk
  have m : MapsTo (cturn j k) (strip I) (strip I) := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    change |x.2.toVc 2 - (k • asymptoticUnitVec j) 2| < 10
    rw [d.2.2, sub_zero]
    exact hx.2
  refine (hg.comp t m).congr fun x hx =>
    hf _ hx.1 x.2.toVc hx.2 (cturn j k x).2.toVc (m hx).2 ?_
  change CDeck (x.2.toVc - (x.2.toVc - k • asymptoticUnitVec j))
  rwa [sub_sub_cancel]

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y (fun _ => E)]

theorem sm_patch (hg : SMRepOn g f (strip I)) (hf : periodic f I)
    (hj : j ≠ 2) : SMRepOn (fun i => patch j (g i)) f (strip I) := by
  have x := (sm_coord j).comp_univ (SMRepOn.id (S := strip I)).snd
  have a := sm_cstep.comp_univ (x.add x)
  have t := sm_turn hg hf hj Represents.one (one_mem _)
  refine (hg.add (a.smul (t.sub hg))).congr ?_
  intro y _
  simp only [sub_self, smul_zero, add_zero]

/-- At each probe sequence we can take the deck translation given by
the sequence of floors. The translated patch has the right field on
the whole strip; gluing agrees locally at the probe, enough for
`SMRepOn` (values and tameness of derivatives at probe points).
No uniform choice of shift, and no particular floor function in Col, required. -/
theorem sm_glue (hg : SMRepOn g f (strip I)) (hf : periodic f I)
    (hj : j ≠ 2) : SMRepOn (fun i => glue j (g i)) f (strip I) := by
  have patchAt {x : ℕ → X} {z : CX} (hx : Represents x z) :
      SMRepOn (fun i => patch j (g i) ∘ turn j ⌊(x i).2 j⌋) f (strip I) := by
    obtain ⟨k, hk, -⟩ := (Rep.ofEuclid hx.snd j).floor
    exact sm_turn (sm_patch hg hf hj) hf hj hk hk.mem
  constructor
  · intro x z hz hx
    exact ((patchAt hx).tameOn hz hx).congr (Eventually.of_forall fun _ => germ ..)
  · intro x z hz hx
    exact (patchAt hx).repOn hz hx

theorem make [CompleteSpace E] (hi : OpenRep I)
    (r : RegularOn f (strip I)) (p : periodic f I) :
    ∃ g : ℕ → ℝ → R3 → E, SMRepOn (fun i => uncurry (g i)) f (strip I) ∧
      ∀ i, Pattern (g i) := by
  obtain ⟨g, hg, h⟩ := RegOn.exists_sMRepOn r (hi.prod open_slab)
  exact ⟨fun i => curry (repeatBoth (g i)),
    sm_glue (sm_glue hg p (by decide)) p (by decide), fun i => pattern (h i)⟩

end General

/-! ### Vector spacetime and scalar spatial versions -/

theorem flatten :
    RegularOn (fun x : CX => x.2.toVc) (strip I) :=
  (CEu.toVc_smooth.comp_univ SMRepOn.id.snd).regOn

/-- Arrange exact periodicity (e.g., use as-is for the chart). -/
public theorem makeVector {a b : 𝓡} {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (r : RegularOn (uncurry f) (Ioo a b ×ˢ cslab 10))
    (p : ∀ s ∈ Ioo a b, CPerOn (cslab 10) (f s)) :
    ∃ g, SV g f (Ioo a b ×ˢ cslab 10) ∧ ∀ i, Pattern (g i) := by
  have pair := (RegularOn.id (S := strip (Ioo a b))).fst.prod flatten
  have r' : RegularOn (fun x : CX => CEu.ofVc (f x.1 x.2.toVc)) (strip (Ioo a b)) :=
    CEu.ofVc_smooth.regOn.comp
      (r.comp pair (fun _ h => h)) (mapsTo_univ ..)
  exact make (OpenRep.Ioo ..) r' p

theorem makeScalar {f : AsymptoticVector3 → 𝓡} (h : CMotif f) :
    ∃ g, SMRepOn g (fun q : CEu 3 => f q.toVc) slabS ∧
      ∀ i, ContDiff ℝ ∞ (g i) ∧ Per (g i) := by
  have r : RegularOn (fun x : CX => f x.2.toVc) (strip univ) :=
    h.regular.comp flatten fun _ h => h.2
  obtain ⟨g, hg, p⟩ := make OpenRep.univ r (fun _ _ => h.per)
  exact ⟨fun i => g i 0, hg.comp (SMRepOn.zero.prodMk .id) (fun _ h => ⟨trivial, h⟩),
    fun i => ⟨(p i).smooth.comp (contDiff_const.prodMk contDiff_id), (p i).per _⟩⟩

end Periodic

/-! ### Vertical cutoff -/

/-- Vertical gate at height `b`, with transition width $1/4$. -/
def cut (b : ℝ) (q : R3) :=
  Real.smoothTransition (4*(b - q 2)) * Real.smoothTransition (4*(b + q 2))

theorem cut_zero {b : ℝ} {q : R3} (h : b < |q 2|) : cut b q = 0 := by
  unfold cut
  rcases lt_abs.mp h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by tiny_linarith), zero_mul]
  · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by tiny_linarith))

theorem cut_one {b : ℝ} {q : R3} (h : |q 2| ≤ b - 1/4) : cut b q = 1 := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  unfold cut
  rw [Real.smoothTransition.one_of_one_le (by tiny_linarith), one_mul]
  exact Real.smoothTransition.one_of_one_le (by tiny_linarith)

theorem unit_mul {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    a*b ∈ Icc 0 1 :=
  ⟨mul_nonneg ha.1 hb.1, ProductBound.le_one ha.2 hb.1 hb.2⟩

theorem cut_range (b : ℝ) (q : R3) : cut b q ∈ Icc 0 1 :=
  let r (x : ℝ) : Real.smoothTransition x ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  unit_mul (r _) (r _)

structure Axis (g : R3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  per : Per g
  eq {q q' : R3} : q 0 = q' 0 → q 2 = q' 2 → g q = g q'

theorem axis_cut (b : ℝ) : Axis (cut b) where
  smooth :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub (smooth_coord _)))).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.add (smooth_coord _))))
  per _ _ h := by rw [cut, cut, h.level]
  eq _ h := by rw [cut, cut, h]

theorem apply_cut {g : R3 → ℝ} (hg : Axis g) (b : ℝ) :
    Motif b (fun q => cut b q * g q) where
  smooth := (axis_cut b).smooth.mul hg.smooth
  per q q' h := congrArg₂ _ ((axis_cut b).per q q' h) (hg.per q q' h)
  axis _ _ hx hz := congrArg₂ _ ((axis_cut b).eq hx hz) (hg.eq hx hz)
  support _ h := le_of_not_gt fun H => h (mul_eq_zero_of_left (cut_zero H) _)

variable [Scale]

def cvertical (b : 𝓡) (q : CEu 3) :=
  cgate (-b) b (1/4) (q.toVc 2)

theorem cvertical_zero {b : 𝓡} {q : CEu 3} (h : b < |q.toVc 2|) : cvertical b q = 0 :=
  not_ne_iff.mp fun n => h.not_ge (cgate.abs_lt (by norm_num) n).le

theorem cvertical_one {b : 𝓡} {q : CEu 3} (h : |q.toVc 2| ≤ b - 1/4) : cvertical b q = 1 :=
  cgate.one_of_abs_le (by norm_num) h

theorem four : Represents (fun _ => 4) (4 : 𝓡) := Represents.natCast 4

theorem sm_cut {b : ℝ} {B : 𝓡} (h : Represents (fun _ => b) B) :
    SMRep (fun _ => cut b) (cvertical B) := by
  have c := SMRepOn.const (S := (univ : Set (CEu 3))) h
  have l := sm_cstep.comp_univ ((SMRepOn.const four).mul (c.add (sm_coord 2)))
  have r := sm_cstep.comp_univ ((SMRepOn.const four).mul (c.sub (sm_coord 2)))
  refine (r.mul l).congr ?_
  intro q _
  rw [cvertical, cgate, mul_comm, cramp, cramp]
  congr 2 <;> ring

/-! ### Ink, without enforcing solenoidality yet -/

/-- Arrange exact support and periodicity at once. -/
public theorem makeInk {lo hi B : 𝓡}
    {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (h : CInk (Ioo lo hi) B f)
    {b : ℝ} (hb : Represents (fun _ => b) (B+1/4)) :
    ∃ g, SV g f (Ioo lo hi ×ˢ cslab 10) ∧ ∀ i, Ink b (g i) := by
  obtain ⟨g, hg, p⟩ := makeVector h.regular h.per
  refine ⟨fun i s q => cut b q • g i s q, ?_, fun i => ?_⟩
  · have sc := (sm_cut hb).comp_univ (SMRepOn.id (S := strip (Ioo lo hi))).snd
    refine (sc.smul hg).congr ?_
    rintro ⟨s, q⟩ ⟨hs, hq⟩
    change f s q.toVc = cvertical _ q • f s q.toVc
    by_cases H : f s q.toVc = 0
    · rw [H, smul_zero]
    · rw [cvertical_one (by rw [add_sub_cancel_right]; exact h.support s hs _ hq H), one_smul]
  · exact {
      smooth := ((axis_cut b).smooth.comp contDiff_snd).smul (p i).smooth
      per := fun s q q' d => congrArg₂ _ ((axis_cut b).per q q' d) ((p i).per s q q' d)
      support := fun s q h => le_of_not_gt fun H => h (by simp only [cut_zero H, zero_smul]) }

/-! ### Start scalar representatives, killing dependence on angle -/

abbrev scalar (f : AsymptoticVector3 → 𝓡) (q : CEu 3) := f q.toVc

def freeze (q : R3) := q - q 1 • unitVec 1

omit [Scale] in
theorem frozen {g : R3 → ℝ} (hg : ContDiff ℝ ∞ g) (p : Per g) :
    Axis (g ∘ freeze) where
  smooth := hg.comp (contDiff_id.sub ((smooth_coord 1).smul contDiff_const))
  per q q' h := by
    obtain ⟨hx, -, hz⟩ := h
    apply p
    refine ⟨?_, ⟨0, ?_⟩, ?_⟩
    · simpa [freeze, unitVec] using hx
    · simp [freeze, unitVec]
    · simpa [freeze, unitVec] using hz
  eq hx hz := by
    apply congrArg g
    ext j
    fin_cases j <;> simp [freeze, unitVec, hx, hz]

def cfreeze (q : CEu 3) := q - q.toVc 1 • CEu.ofVc (asymptoticUnitVec 1)

theorem sm_freeze : SMRepOn (fun _ => freeze) cfreeze slabS :=
  SMRepOn.id.sub (((sm_coord 1).mono (subset_univ _)).smul (.const (SMRepOn.represents_unitVec 1)))

theorem cfreeze_side {j : Fin 3} (h : j ≠ 1) (q : CEu 3) :
    (cfreeze q).toVc j = q.toVc j := by
  change (q.toVc - q.toVc 1 • (asymptoticUnitVec 1 : AsymptoticVector3)) j = _
  simp [asymptoticUnitVec, h]

theorem start {f : AsymptoticVector3 → 𝓡} (h : CMotif f) :
    ∃ g, SMRepOn g (scalar f) slabS ∧ ∀ i, Axis (g i) := by
  obtain ⟨g, hg, p⟩ := makeScalar h
  have m : MapsTo cfreeze slabS slabS := by
    intro q hq
    change |(cfreeze q).toVc 2| < 10
    rw [cfreeze_side (by decide)]
    exact hq
  refine ⟨fun i => g i ∘ freeze, (hg.comp sm_freeze m).congr ?_,
    fun i => frozen (p i).1 (p i).2⟩
  exact fun q hq => (h.axis _ (m hq) q.toVc hq
    (cfreeze_side (by decide) q) (cfreeze_side (by decide) q)).symm

theorem nine : Represents (fun _ => 9) (9 : 𝓡) := Represents.natCast 9

/-- Clock motif: just cut off vertically. -/
public theorem makeClock {f : AsymptoticVector3 → 𝓡} (h : CMotif f) :
    ∃ g, SMRepOn g (fun q : CEu 3 => f q.toVc) (cslab 8.5) ∧ ∀ i, Motif 9 (g i) := by
  obtain ⟨g, hg, p⟩ := start h
  refine ⟨_, ?_, fun i => apply_cut (p i) 9⟩
  have s : (cslab 8.5 : Set (CEu 3)) ⊆ slabS := cslab_mono (by norm_num)
  refine (((sm_cut nine).mono (subset_univ _)).mul (hg.mono s)).congr ?_
  intro q hq
  have : |q.toVc 2| ≤ 9 - 1/4 := lt_of_lt_of_le hq (by norm_num) |>.le
  simp only [cvertical_one this, one_mul, scalar]

/-! ### Enforce range by an affine change

On the height box of interest, maximize distance from the middle of
the range. The maximizers may be taken in a compact box, so smooth
representation shows the excess is rapid.
-/

def box := {q : R3 | ∀ j, |q j| ≤ 10} ∩ {q : R3 | |q 2| ≤ 9}

omit [Scale] in
theorem maximum {g : R3 → ℝ} (hg : Axis g) :
    ∃ q ∈ box, ∀ x : R3, |x 2| ≤ 9 → |2*g x - 1| ≤ |2*g q - 1| := by
  have h : IsCompact box :=
    compact_box.inter_right (isClosed_le (smooth_coord 2).continuous.abs continuous_const)
  have nh : box.Nonempty := ⟨0, by norm_num [box]⟩
  have c : Continuous fun q => |2*g q - 1| :=
    ((continuous_const.mul hg.smooth.continuous).sub continuous_const).abs
  obtain ⟨q, hq, m⟩ := h.exists_isMaxOn nh c.continuousOn
  refine ⟨q, hq, fun x hx => ?_⟩
  obtain ⟨y, d, hy⟩ := Deck.reduce_ten (hx.trans (by norm_num))
  rw [hg.per x y d]
  rw [d.level] at hx
  exact m ⟨hy, hx⟩

theorem two : Represents (fun _ => 2) (2 : 𝓡) := Represents.natCast 2

/-- One tolerance, equal to 1 in Col, suffices for the range
constraint through the box of interest. -/
theorem slack {g : ℕ → R3 → ℝ} {f : CEu 3 → 𝓡}
    (r : ∀ q ∈ slabS, f q ∈ Icc 0 1) (hg : SMRepOn g f slabS) (a : ∀ i, Axis (g i)) :
    ∃ b : ℕ → ℝ, Represents b (1 : 𝓡) ∧
      ∀ i, 1 ≤ b i ∧ ∀ x : R3, |x 2| ≤ 9 → |2*g i x - 1| ≤ b i := by
  choose q h m using fun i => maximum (a i)
  obtain ⟨p, hp⟩ := box_represents (q := q) (Eventually.of_forall fun i => (h i).1)
  have z : |p 2| ≤ 9 := (Rep.ofEuclid hp 2).abs.le nine (Eventually.of_forall fun i => (h i).2)
  have s : CEu.ofVc p ∈ slabS := lt_of_le_of_lt z (by norm_num)
  obtain ⟨l, u⟩ := r _ s
  have v := Represents.one.max (((two.mul (hg.repOn s hp)).sub Represents.one).abs)
  have d : |2*f (CEu.ofVc p) - 1| ≤ 1 := abs_le.mpr ⟨by tiny_linarith, by tiny_linarith⟩
  rw [max_eq_left d] at v
  exact ⟨_, v, fun i => ⟨le_max_left .., fun x hx => (m i x hx).trans (le_max_right ..)⟩⟩

/-- Rescale to remove the tolerance. -/
def adjust (b x : ℝ) := (x + (b - 1)/2) * b⁻¹

omit [Scale] in
theorem adjust_axis {g : R3 → ℝ} (hg : Axis g) (b : ℝ) :
    Axis (adjust b ∘ g) where
  smooth := (hg.smooth.add contDiff_const).mul contDiff_const
  per _ _ h := congrArg (adjust b) (hg.per _ _ h)
  eq hx hz := congrArg (adjust b) (hg.eq hx hz)

omit [Scale] in
theorem adjust_range {b x : ℝ} (hb : 1 ≤ b) (hx : |2*x - 1| ≤ b) :
    adjust b x ∈ Icc 0 1 := by
  have bp : 0 < b := by tiny_linarith
  obtain ⟨l, u⟩ := abs_le.mp hx
  rw [adjust, ← div_eq_mul_inv]
  exact ⟨div_nonneg (by tiny_linarith) bp.le, (div_le_one bp).mpr (by tiny_linarith)⟩

theorem bounded {f : AsymptoticVector3 → 𝓡} (h : CMotif f)
    (r : ∀ q ∈ cslab 10, f q ∈ Icc 0 1) :
    ∃ g, SMRepOn g (scalar f) slabS ∧
      ∀ i, Axis (g i) ∧ ∀ q : R3, |q 2| ≤ 9 → g i q ∈ Icc 0 1 := by
  obtain ⟨g, hg, a⟩ := start h
  obtain ⟨b, hb, hr⟩ := slack (fun q => r q.toVc) hg a
  refine ⟨fun i => adjust (b i) ∘ g i, ?_, fun i => ⟨adjust_axis (a i) _,
    fun q hq => adjust_range (hr i).1 ((hr i).2 q hq)⟩⟩
  have shift := (hb.sub Represents.one).div two (by norm_num)
  refine ((hg.add (.const shift)).mul (.const (hb.inv one_ne_zero))).congr ?_
  intro q _
  simp

/-! ### Both cutoffs on weight: enforce core and exterior -/

def core (g : R3 → ℝ) (q : R3) :=
  1 - (1 - cut 4 q)*(1 - g q)

omit [Scale] in
theorem axis_core {g : R3 → ℝ} (hg : Axis g) : Axis (core g) where
  smooth := contDiff_const.sub
    ((contDiff_const.sub (axis_cut 4).smooth).mul (contDiff_const.sub hg.smooth))
  per q q' d := by rw [core, core, (axis_cut 4).per q q' d, hg.per q q' d]
  eq hx hz := by rw [core, core, (axis_cut 4).eq hx hz, hg.eq hx hz]

omit [Scale] in
theorem compl {x : ℝ} (h : x ∈ Icc 0 1) : 1 - x ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

theorem quarter : Represents (fun _ => 1/4) (1/4 : 𝓡) :=
  Represents.one.div four (by norm_num)

public theorem narrow : Represents (fun _ => 2.25) (2+1/4 : 𝓡) := by
  rw [show (2.25 : ℝ) = 2+1/4 by norm_num]
  exact two.add quarter

public theorem wide : Represents (fun _ => 6.25) (6+1/4 : 𝓡) := by
  rw [show (6.25 : ℝ) = 6+1/4 by norm_num]
  exact Represents.add (Represents.natCast 6) quarter

variable [Slab] [SlabLaw]
open Slab

theorem core_rep {g : ℕ → R3 → ℝ} (hg : SMRepOn g (scalar piece) slabS) :
    SMRepOn (fun i => core (g i)) (scalar piece) slabS := by
  have inner := SMRepOn.one.sub ((sm_cut four).mono (subset_univ slabS))
  refine (SMRepOn.one.sub (inner.mul (SMRepOn.one.sub hg))).congr ?_
  intro q _
  rcases le_or_gt |q.toVc 2| 4 with h | h
  · simp only [scalar, SlabLaw.core _ h, sub_self, mul_zero, sub_zero]
  · simp only [cvertical_zero h, sub_zero, one_mul, sub_sub_cancel]

/-- Weight motif: enforce range and both plateaus as well. -/
public theorem makePiece :
    ∃ g, SMRepOn g (fun q : CEu 3 => piece q.toVc) slabS ∧
      ∀ i, Motif 6.25 (g i) ∧ (∀ q, g i q ∈ Icc 0 1) ∧
        ∀ q : R3, |q 2| ≤ 3.75 → g i q = 1 := by
  obtain ⟨g, hg, r⟩ := bounded SlabLaw.weight SlabLaw.range
  refine ⟨_, ?_, fun i => ⟨apply_cut (axis_core (r i).1) _, ?_, ?_⟩⟩
  · refine (((sm_cut wide).mono (subset_univ _)).mul (core_rep hg)).congr ?_
    intro q hq
    change piece q.toVc = cvertical _ q * piece q.toVc
    by_cases h : piece q.toVc = 0
    · rw [h, mul_zero]
    · rw [cvertical_one, one_mul]
      rw [add_sub_cancel_right]
      exact SlabLaw.support _ hq h
  · intro q
    rcases le_or_gt |q 2| 6.25 with h | h
    · have hq := (r i).2 q (h.trans (by norm_num))
      exact unit_mul (cut_range _ _) (compl (unit_mul (compl (cut_range _ _)) (compl hq)))
    · simp [cut_zero h]
  · intro q hq
    rw [cut_one (hq.trans (by norm_num)), one_mul, core, cut_one (hq.trans (by norm_num)),
      sub_self, zero_mul, sub_zero]

end HarmonicTransfer.PhysicalTransfer.Layer.Tapes

end

end OAI.MathematicalPhysics.NavierStokes
