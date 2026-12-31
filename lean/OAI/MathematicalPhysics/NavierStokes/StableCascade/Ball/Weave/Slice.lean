module

import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.OneSlotEstimatesCriterion

/-!
# Slicing into columns

Used to prove the superposition estimate, the clamp contraction,
and the immediate extraction estimate:

* `superpose`: transfer from columns to mega-inputs.
* `sunny_slicing`: linearly combine three special columns.
* `Grid.fire`: radii for combining columns in the clamp estimate.
  When using this, a typical `test` might be a claimed bound on a
  seminorm of a plant output on the row.

`superpose` and `Grid.fire` are proved by explicit slicing according to `Kind`
(which also separates the J ages).
In particular we don't need a claim of uniqueness of representatives
for the stitched histories.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.NormEstimates
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.Restart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Ball.Weave

open Analysis.AsymptoticField RegularStages Age Budget MCad Set
open scoped FastNormed FastCol DelayedFeedback.FastGL
open PressureLaw (cost)
open Real (exp)

section
variable [Scale] [p : Params] [Width] [Width.Poly] {B : VS}

/-- Multiply each column type independently in a row. -/
def tint (c : Case B) (f : Kind → 𝓡) : Case B :=
  ((f .X • c.1.1, f .U • c.1.2), f .K • c.2.1,
    fun a => (f (.J a) • (c.2.2.1 a).1, f .R • (c.2.2.1 a).2),
    f .B • c.2.2.2)

namespace tint
variable (c : Case B) (f g : Kind → 𝓡)

lemma one : tint c 1 = c := by
  simp only [tint, Pi.one_apply, one_smul]
  rfl

lemma add : tint c (f + g) = tint c f + tint c g := by
  simp only [tint, Pi.add_apply, add_smul]
  rfl

lemma smul (a : 𝓡) : tint c (a • f) = a • tint c f := by
  simp only [tint, Pi.smul_apply, smul_eq_mul, mul_smul]
  rfl

lemma x : (tint c f).x = f .X • c.x := rfl
lemma u : (tint c f).u = f .U • c.u := rfl
lemma b : (tint c f).b = f .B • c.b := rfl
lemma k : (tint c f).k = f .K • c.k :=
  map_smul (Age.join (X := Col FrameRegistration.HighJet)) (f .K) c.2.1
lemma d : (tint c f).d = f .R • c.d :=
  map_smul (Age.join (X := 𝓡)) (f .R) (fun a => (c.2.2.1 a).2.1)
lemma w : (tint c f).w = f .R • c.w :=
  map_smul (Age.join (X := 𝓡)) (f .R) (fun a => (c.2.2.1 a).2.2)

lemma j (t : Hyper ℝ) :
    (tint c f).j t = 0 ∨ ∃ a : edge, t ∈ window a.val ∧ (tint c f).j t = f (.J a) • c.j t := by
  unfold Case.j
  by_cases h : t ∈ Ico 0 (Age.start (width + 1))
  · obtain ⟨a, ha⟩ := IV.Age.Clock.exists_window _ h
    right
    refine ⟨a, ha, ?_⟩
    erw [join_apply _ a ha, join_apply _ a ha, ← MCad.smul_apply]
    rfl
  · exact Or.inl (join_zero _ h)

end tint

/-- Rectangular input prices. -/
structure Grid (D : ℝ) (R : Kind → ℝ) (c : Case B) : Prop where
  x : ‖c.x‖ ≤ R .X
  u : ‖c.u‖ ≤ R .U
  k : ∀ t, ‖c.k t‖ ≤ R .K * height maskK t.col
  j (a : edge) : ∀ t ∈ window a.val, ‖c.j t‖ ≤ R (.J a) * height maskJ t.col
  d : ‖c.d‖ ≤ R .R
  w : ‖c.w‖ ≤ R .R
  b : ‖c.b‖ ≤ R .B * D
  prim : IILe 0 last c.k (R .K * (PressureLaw.cost 566)⁻¹)

variable {c : Case B} {D : ℝ} {R : Kind → ℝ}

lemma Grid.column (h : Grid D R c) (hD : 0 ≤ D) (l : Kind)
    (z : 𝓡) (hz : ‖z‖ * R l ≤ 1) :
    Column D (tint c (Pi.single l z)) l := by
  let f : Kind → 𝓡 := Pi.single l z
  change Column D (tint c f) l
  have sup {m} (hne : l ≠ m) : f m = 0 := Pi.single_eq_of_ne hne.symm _
  have val (m) : ‖f m‖ * R m ≤ 1 := by
    by_cases he : l = m
    · rwa [← he, show f l = z from Pi.single_eq_same ..]
    · simpa only [sup he, norm_zero, zero_mul] using zero_le_one (α := ℝ)
  have val' (m) {v : ℝ} (hv : 0 ≤ v) : ‖f m‖ * (R m * v) ≤ v := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hv (val m)
  constructor
  · rw [tint.x]; exact (norm_smul_le_of_le le_rfl h.x).trans (val _)
  · rw [tint.u]; exact (norm_smul_le_of_le le_rfl h.u).trans (val _)
  · intro t
    rw [tint.k, MCad.smul_apply]
    exact (norm_smul_le_of_le le_rfl (h.k t)).trans (val' _ (height_pos ..).le)
  · intro t
    rcases tint.j c f t with e | ⟨a, ha, e⟩
    · rw [e, norm_zero]; exact (height_pos ..).le
    rw [e]
    exact (norm_smul_le_of_le le_rfl (h.j a t ha)).trans (val' _ (height_pos ..).le)
  · rw [tint.d]; exact (norm_smul_le_of_le le_rfl h.d).trans (val _)
  · rw [tint.w]; exact (norm_smul_le_of_le le_rfl h.w).trans (val _)
  · rw [tint.b]; exact (norm_smul_le_of_le le_rfl h.b).trans (val' _ hD)
  · rw [tint.k]
    exact (h.prim.smul _).mono (val' _ (inv_nonneg.mpr (Real.exp_pos _).le))
  · intro h; rw [tint.x, sup h, zero_smul]
  · intro h; rw [tint.u, sup h, zero_smul]
  · intro h; rw [tint.k, sup h, zero_smul]
  · intro h
    refine MCad.ext fun t => ?_
    rw [MCad.zero_apply]
    rcases tint.j c f t with e | ⟨a, _, e⟩
    · exact e
    rw [e, sup (h a), zero_smul]
  · intro a ha t ht
    rcases tint.j c f t with e | ⟨b, hb, e⟩
    · exact e
    rw [e, sup (by rintro h; cases ha.symm.trans h; exact ht hb), zero_smul]
  · intro h; rw [tint.d, sup h, zero_smul]
  · intro h; rw [tint.w, sup h, zero_smul]
  · intro h; rw [tint.b, sup h, zero_smul]

/-- The core slicing argument. Prescribing any nonzero multipliers `z l`
with norm `R l`, we can test on columns with those multipliers; the rate
column slice comes with an identification allowing clock tests. -/
lemma Grid.slice (h : Grid D R c) (hD : 0 ≤ D) (test : Case B → Prop)
    (z : Kind → 𝓡) (zn : ∀ l, ‖z l‖ = R l) (pos : ∀ l, 0 < R l)
    (single : ∀ y l, Column D y l →
      (l = .R → y.d = (z l)⁻¹ • c.d ∧ y.w = (z l)⁻¹ • c.w) → test (z l • y))
    (add : ∀ x y, test x → test y → test (x + y)) : test c := by
  -- Add together the independent slices.
  let : Fintype Kind := ⟨{.X, .U, .K, .R, .B} ∪ Finset.univ.image Kind.J, by
    intro l; cases l
    case J => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    all_goals apply Finset.mem_union_left; simp⟩
  have : Nonempty Kind := ⟨.X⟩
  rw [← tint.one c, ← Finset.univ_sum_single (1 : Kind → 𝓡)]
  refine Finset.sum_induction_nonempty _ (fun f => test (tint c f))
    (fun f g hf hg => (tint.add c f g).symm ▸ add _ _ hf hg) Finset.univ_nonempty ?_
  intro l _
  -- Normalize this one slice to the column conditions.
  rw [Pi.one_apply]
  have hn : z l ≠ 0 := norm_pos_iff.mp ((zn l).symm ▸ pos l)
  have he : (Pi.single l 1 : Kind → 𝓡) = z l • (Pi.single l (z l)⁻¹ : Kind → 𝓡) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_inv_cancel₀ hn]
  rw [he, tint.smul]
  refine single _ l (h.column hD _ _ ?_) ?_
  · rw [norm_inv, zn, inv_mul_cancel₀ (pos l).ne']
  · rintro rfl
    rw [tint.d, tint.w, Pi.single_eq_same]
    exact ⟨rfl, rfl⟩

/-- Transfer from columns to mega-inputs (no dependence on any plant). -/
lemma superpose [HarmonicTransfer.FarApart] (hD : 0 ≤ D) (test : Case B → Prop)
    (single : ∀ c l, Column D c l → test (boost • c))
    (add : ∀ a b, test a → test b → test (a + b))
    (c) (hc : Mega D c) : test c := by
  have he : PressureLaw.cost 575 ≤ PressureLaw.cost 577 := by trop []
  have he' {x : ℝ} (hx : 0 ≤ x) := mul_le_mul_of_nonneg_right he hx
  have h : Grid D (fun _ => PressureLaw.cost 577) c :=
    ⟨hc.x.trans he, hc.u.trans he, (fun t => (hc.k t).trans (he' (height_pos ..).le)),
    (fun _ t _ => (hc.j t).trans (he' (height_pos ..).le)),
    hc.d.trans he, hc.w.trans he, hc.b.trans (he' hD), hc.prim.mono (by trop [])⟩
  exact h.slice hD test (fun _ => boost) (fun _ => norm_cpowN _) (fun _ => Real.exp_pos _)
    (fun _ _ hc _ => single _ _ hc) add

variable [Tests.Weight]

lemma sunny_slicing (hD : 0 ≤ D)
    (hx : ‖c.x‖ ≤ 1) (hu : ‖c.u‖ ≤ 1) (hk : Sun c.k)
    (hj : c.j = 0) (hd : c.d = 0) (hw : c.w = 0) (hb : c.b = 0)
    (test : Case B → Prop)
    (single : ∀ y, Special D y → test y)
    (add : ∀ x y, test x → test y → test (x + y)) : test c := by
  let ext (x : Tests.X) (u : Tests.U) : Case B := ((x, u), 0)
  have pure (l : Kind) (x : Tests.X) (u : Tests.U)
      (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1)
      (hx' : l ≠ .X → x = 0) (hu' : l ≠ .U → u = 0) : Column D (ext x u) l := by
    have k : (ext x u).k = 0 := map_zero (Age.join (X := Col FrameRegistration.HighJet))
    have j : (ext x u).j = 0 := map_zero (Age.join (X := Col FrameRegistration.HighJet))
    have d : (ext x u).d = 0 := map_zero (Age.join (X := 𝓡))
    have w : (ext x u).w = 0 := map_zero (Age.join (X := 𝓡))
    refine ⟨hx, hu, ?_, ?_, ?_, ?_, norm_zero.trans_le hD, ?_, hx', hu', fun _ => k,
      fun _ => j, ?_, fun _ => d, fun _ => w, fun _ => rfl⟩
    · intro t; rw [k, MCad.zero_apply, norm_zero]; exact (height_pos ..).le
    · intro t; rw [j, MCad.zero_apply, norm_zero]; exact (height_pos ..).le
    · rw [d, norm_zero]; exact zero_le_one
    · rw [w, norm_zero]; exact zero_le_one
    · rw [k]; exact IILe.zero (inv_nonneg.mpr (Real.exp_pos _).le)
    · intros; rw [j, MCad.zero_apply]
  have e : c = (ext c.x 0 + ext 0 c.u) + ((0, 0), c.2) := by
    simp only [ext, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  rw [e]
  refine add _ _ (add _ _ (single _ (Or.inl ?_)) (single _ (Or.inr (Or.inl ?_)))) ?_
  · exact pure .X _ _ hx (by simp) (by simp) (fun _ => rfl)
  · exact pure .U _ _ (by simp) hu (fun _ => rfl) (by simp)
  · exact single _ (Or.inr (Or.inr ⟨rfl, rfl, hk, hj, hd, hw, hb⟩))

end

/-! ## Choosing the radii -/

section
variable [p : Params]

abbrev save := exp (-p.S 1121)

/-- Singular port radius. Grows for a transient, until the decaying part
of the J fee takes over. -/
def high (a : edge) := rad (20 + ((min a.val (p.K 569) : ℕ) : ℝ))

/-- Rate port radius. Growth pays even for transport at coefficient 1. -/
def walk (a : edge) := rad 4 * exp (a.val * p.S 1121)

/-- Column multipliers. The packet one is relative to its allowance. -/
def roll : Kind → ℝ
| .X | .U => 1
| .K => rad 10
| .R => rad 6
| .J a => high a
| .B => rad 1

lemma save_pos : 0 < save := Real.exp_pos _

lemma rad_pos (x) : 0 < rad x := Real.exp_pos _

lemma rad_mono : Monotone rad :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (p.B_pos _).le)

lemma high_pos (a) : 0 < high a := rad_pos _

lemma walk_pos (a) : 0 < walk a := mul_pos (rad_pos _) (Real.exp_pos _)

lemma roll_pos (l) : 0 < roll l := by
  cases l
  · exact zero_lt_one
  · exact zero_lt_one
  all_goals exact rad_pos _

lemma high_low (a) : rad 20 ≤ high a :=
  rad_mono (le_add_of_nonneg_right (Nat.cast_nonneg _))

lemma walk_low (a) : rad 4 ≤ walk a :=
  le_mul_of_one_le_right (rad_pos _).le
    (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (p.S_pos _).le))

lemma walk_step (a b : edge) (h : b.val = a.val + 1) : save * walk b = walk a := by
  rw [walk, walk, h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  trop []

lemma high_step (a b : edge) (ha : a.val < p.K 569) (h : a.val < b.val) :
    roll (.J a) * rad 1 ≤ high b := by
  change high a * _ ≤ _
  rw [high, min_eq_left ha.le]
  calc
    _ = rad (20 + (a.val + 1 : ℝ)) := by
      unfold rad
      rw [← Real.exp_add, ← add_mul, add_assoc]
    _ ≤ _ := rad_mono (by
      have ht : a.val + 1 ≤ min b.val (p.K 569) := le_min h ha
      gcongr
      exact_mod_cast ht)

variable [HarmonicTransfer.FarApart]

lemma high_upper (a : edge) : high a ≤ PressureLaw.cost 575 := calc
  _ ≤ rad (20 + (p.K 569 : ℝ)) :=
    rad_mono (by gcongr; exact min_le_right ..)
  _ ≤ _ := by trop []

lemma walk_upper (a : edge) : walk a ≤ rad 5 := calc
  _ ≤ rad 4 * exp (width * p.S 1121) := by
    unfold walk
    have := (rad_pos 4).le
    have := (p.S_pos 1121).le
    gcongr
    exact Nat.lt_succ_iff.mp a.isLt
  _ ≤ _ := by trop []

lemma roll_upper (l) : roll l ≤ PressureLaw.cost 575 := by
  cases l <;> rw [roll]
  case J => exact high_upper _
  all_goals trop []

lemma k_margin (l) : roll l * l.kFee ≤ save * rad 10 := by
  cases l <;> rw [roll, Kind.kFee]
  case J a => trop [high_upper a]
  all_goals trop []

/-- The shift in the J ages (`grow`) ensures a gain: either already
in the transient-free regime (cheap `jFee`), or from the increasing
radius `high`. -/
lemma j_margin (b : edge) (l : Kind) (grow : ∀ a, l = .J a → a.val < b.val) :
    roll l * l.jFee ≤ save * high b := by
  cases l <;> dsimp only [Kind.jFee]
  case J a =>
    have h := grow a rfl
    split
    · have h' : roll (.J a) ≤ high b :=
        rad_mono (by gcongr)
      trop [h', high_pos b]
    · trop [high_step a b (not_le.mp ‹_›) h, high_pos b]
  all_goals rw [roll]; trop [high_low b]

end

variable [Scale]

section Warp
variable {d w d' w' : MCad 𝓡} {x y : ℝ}

lemma warp_mono (h : Warp d w x) (hxy : x ≤ y) : Warp d w y :=
  fun t ht => (h t ht).trans hxy

lemma warp_smul (h : Warp d w x) (z : 𝓡) : Warp (z • d) (z • w) (‖z‖ * x) :=
  fun t ht => by
    rw [MCad.smul_apply, map_smul, ← smul_sub]
    exact norm_smul_le_of_le le_rfl (h t ht)

lemma warp_add (h : Warp d w x) (h' : Warp d' w' x) : Warp (d + d') (w + w') x :=
  fun t ht => by
    rw [MCad.add_apply, map_add, add_sub_add_comm]
    exact um_add (h t ht) (h' t ht)

lemma warp_congr (h : Warp d w x) (hd : EqOn d d' (Ico 0 1)) (hw : EqOn w w' (Ico 0 1)) :
    Warp d' w' x := by
  intro t ht
  rw [← ii_epoch_congr hd (Ico_subset_Icc_self ht), ← hw ht]
  exact h _ ht

lemma warp_inner (hd : ‖d‖ ≤ x) (hw : ‖w‖ ≤ x) : Warp d w x := by
  intro t ht
  refine um_sub ((w.norm_apply_le _).trans hw) ?_
  rw [← Hyper.col_zero]
  exact IILe.of_slow Hyper.slow_zero Hyper.slow_one hd t (by
    rw [uIcc_of_le zero_le_one]; exact ⟨ht.1, ht.2.le⟩)

end Warp

variable [p : Params] [Width] [Width.Poly] {B : VS} {c : Case B} {D : ℝ} [HarmonicTransfer.FarApart]

/-- Transfer from columns at `roll` radii. Warp criterion for the R column
comes by homogeneity, from the warp bound on the row itself. -/
lemma Grid.fire (h : Grid D roll c) (hD : 0 ≤ D) (warp : Warp c.d c.w (rad (-14)))
    (test : Case B → Prop)
    (single : ∀ y l (z : 𝓡), ‖z‖ = roll l → Column D y l →
      (l = .R → Warp y.d y.w (rad (-18))) → test (z • y))
    (add : ∀ x y, test x → test y → test (x + y)) : test c := by
  let z l := cpowN (Real.log (roll l))
  have zn (l) : ‖z l‖ = roll l := norm_cpowN_log (roll_pos l)
  refine h.slice hD test z zn roll_pos (fun y l hy he => single _ _ _ (zn l) hy ?_) add
  rintro rfl
  rw [(he rfl).1, (he rfl).2]
  apply warp_mono (warp_smul warp _)
  rw [norm_inv, zn, roll]
  trop []

lemma Grid.mega (h : Grid D roll c) (hD : 0 ≤ D) : Mega D c := by
  have mul (l) {x : ℝ} (hx : 0 ≤ x) := mul_le_mul_of_nonneg_right (roll_upper l) hx
  refine ⟨h.x.trans (roll_upper _), h.u.trans (roll_upper _),
    fun t => (h.k t).trans (mul _ (height_pos ..).le), ?_,
    h.d.trans (roll_upper _), h.w.trans (roll_upper _), h.b.trans (mul _ hD),
    h.prim.mono (by rw [roll]; trop [])⟩
  intro t
  by_cases ht : t ∈ Ico 0 (Age.start (width + 1))
  · obtain ⟨a, ha⟩ := IV.Age.Clock.exists_window _ ht
    exact (h.j a t ha).trans (mul _ (height_pos ..).le)
  erw [Case.j, join_zero _ ht, norm_zero]
  exact mul_nonneg (Real.exp_pos _).le (height_pos ..).le

end StableCascade.Ball.Weave

end

end OAI.MathematicalPhysics.NavierStokes
