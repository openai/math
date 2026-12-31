module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame.Polish
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame

open Symp Metric Set Filter
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

abbrev E := PC 3
abbrev P := Rn 3

def X (z : E) : ℝ := z.1 0
def V (z : E) : ℝ := z.2 2

def point (x v : ℝ) : E := (Pi.single 0 x, Pi.single 2 v)

def middle : E := point 150 4

def centerX : Bool → ℝ
  | false => 198
  | true => 104

def center (b : Bool) : E := point (centerX b) 0

def offset (b : Bool) : E := point (centerX b) (5 / 4)

def expand (z : E) : E := ((2 : ℝ) • z.1, (1 / 2 : ℝ) • z.2)

def turn (z : E) : E := (z.2, -z.1)

def testMap (G : GateTest 3) : Bool → G.ι → E → E
  | false => G.g
  | true => G.h

private lemma test_patches (G : GateTest 3) (b : Bool) :
    Patches (std 3) G.K (testMap G b) :=
  match b with
  | false => G.inputs
  | true => G.outputs

private lemma box_disjoint (G : GateTest 3) (b : Bool) (i : G.ι) :
    Disjoint (G.box b '' (G.D ×ˢ G.A)) (testMap G b i '' G.K i) :=
  match b with
  | false => G.exit_disjoint i
  | true => G.entry_disjoint i

/-- A small enough spatial scale for the off-plane copy. -/
structure Layout (G : GateTest 3) (δ radius : ℝ) where
  box : BoxRadius G δ
  s : ℝ
  pos : 0 < s
  small : s ≤ 1 / 16
  room : Room G radius
  fits (z : E) : z ∈ closedBall 0 radius → ‖s • z‖ ≤ 1 / 8

variable {G : GateTest 3} {δ radius : ℝ}

private lemma Layout.test_room (L : Layout G δ radius) (b : Bool) (i : G.ι) :
    MapsTo (testMap G b i) (G.K i) (closedBall 0 radius) := by
  cases b
  · exact L.room.g i
  · exact (L.room.output i).mono_right (closedBall_subset_closedBall (sub_le_self _ zero_le_one))

lemma Layout.exists_layout (h : BoxRadius G δ) (hr : Room G radius) :
    Nonempty (Layout G δ radius) := by
  have hpos := zero_lt_one.trans_le hr.le
  have hs : 0 < 1 / 16 / radius := div_pos (by est) hpos
  refine ⟨h, _, hs, div_le_self (by est) hr.le, hr, ?_⟩
  intro z hz
  est [hpos, mem_closedBall_zero_iff.mp hz]

/-- Off-plane patch before or after mirroring: the gate patches (`.inl`) and
the strips (`.inr`, indexed by side). -/
abbrev Off (G : GateTest 3) := G.ι ⊕ Bool

/-- All patch indices: `.inl b` saddle (mirror invariant),
`.inr (m,o)` primary (`m=false`) or mirror (`m=true`) copy of `o`. -/
abbrev Slot (G : GateTest 3) := Bool ⊕ (Bool × Off G)

def flip : Slot G → Slot G
  | .inl b => .inl b
  | .inr (m, o) => .inr (!m, o)

def mirror : Bool → E → E
  | false => id
  | true => pcRefl

namespace Layout
variable (L : Layout G δ radius)

/-- Linear dilation. -/
def dil (z : E) : E := L.s • z

/-- Placement of the gate disk. -/
def place (z : E) : E := middle + L.dil z

def placed (f : E → E) (z : E) : E := L.place (f (L.s⁻¹ • z))

lemma placed_dil (f : E → E) (z : E) : L.placed f (L.dil z) = L.place (f z) := by
  rw [placed, dil, inv_smul_smul₀ L.pos.ne']

def base : Off G → Set E
  | .inl i => L.dil '' G.K i
  | .inr _ => L.dil '' closedBall 0 (2 * δ)

def primary (d : Bool) : Off G → E → E
  | .inl i => L.placed (testMap G d i)
  | .inr b => if d = b then L.placed (G.box b) else fun z => offset b + turn z

/-- Domains of the patches in compressed coordinates. -/
def dom : Slot G → Set E
  | .inl _ => closedBall 0 (7 / 4)
  | .inr (false, o) => L.base o
  | .inr (true, o) => pcRefl '' L.base o

/-- The two lists of patches. `d=false` is input, `d=true` output.
Notice that in direction `b` the saddle and strip of side `b` prescribe the
kind of map we want (`patch (!b)` after the inverse of `patch b`). -/
def patch (d : Bool) : Slot G → E → E
  | .inl b => if d = b then fun z => center b + z else fun z => center b + expand z
  | .inr (m, o) => mirror m ∘ L.primary d o ∘ mirror m

private lemma mirror_dom {m : Bool} {o : Off G} {z}
    (hz : z ∈ L.dom (.inr (m, o))) : mirror m z ∈ L.base o := by
  cases m
  · exact hz
  obtain ⟨y, hy, rfl⟩ := hz
  simpa only [mirror, pcRefl_refl]

end Layout

/-! ## Geometry

For each input or output list, x roughly distinguishes three sites:
the middle and the two saddle regions. Within a site, if there are
any off-plane prescriptions their V coordinate lies above 1 (or
below -1 for their mirrors), and any simultaneous saddle prescription
has |V| ≤ 1. -/

/-- Required strict x windows for inputs (`false`) and outputs (`true`).
See `Force.testDomain`. -/
def window : Bool → Set ℝ
  | false => Ioo 100 200
  | true => Ioo 102 202

def stage (d : Bool) : Set E :=
  ball 0 512 ∩ pcSplit ⁻¹' ball 0 256 ∩ X ⁻¹' window d

lemma stage_open (d : Bool) : IsOpen (stage d) :=
  (isOpen_ball.inter (isOpen_ball.preimage pcSplit.continuous)).inter
    ((show IsOpen (window d) by cases d <;> exact isOpen_Ioo).preimage
      ((continuous_apply 0).comp continuous_fst))

private structure Loc (x r : ℝ) (z : E) : Prop where
  near : |X z - x| ≤ r
  pos : ‖z.1‖ ≤ 210
  mom : ‖z.2‖ ≤ 10

private lemma coord_abs (p : P) (i : Fin 3) : |p i| ≤ ‖p‖ :=
  (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm p i)

private lemma V_point (x v : ℝ) (z : E) : V (point x v + z) = v + V z := by
  simp only [V, point, Prod.snd_add, Pi.add_apply, Pi.single_eq_same]

private lemma loc_point {x v r : ℝ} {z : E}
    (hx : |x| ≤ 200) (hv : |v| ≤ 4) (hr : r ≤ 4)
    (hz : ‖z‖ ≤ r) : Loc x r (point x v + z) := by
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hz
  constructor
  · simpa only [point, X, Prod.fst_add, Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left]
      using (coord_abs z.1 0).trans h₁
  · change ‖Pi.single 0 x + z.1‖ ≤ 210
    est [hx, h₁, hr, Pi.norm_single (G := fun _ : Fin 3 => ℝ) (i := 0) x]
  · change ‖Pi.single 2 v + z.2‖ ≤ 10
    est [hv, h₂, hr, Pi.norm_single (G := fun _ : Fin 3 => ℝ) (i := 2) v]

private lemma Loc.norm_split {x r} {z : E} (h : Loc x r z) : ‖pcSplit z‖ < 256 := by
  have shrink (p : P) : ‖(rnSplit p).1‖ ≤ ‖p‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr fun i => norm_le_pi_norm p i.castSucc
  refine max_lt ?_ ?_
  · exact max_lt ((shrink z.1).trans h.pos |>.trans_lt (by est))
      ((shrink z.2).trans h.mom |>.trans_lt (by est))
  · exact (Complex.norm_le_abs_re_add_abs_im (pcSplit z).2).trans_lt
      ((add_le_add ((coord_abs z.1 2).trans h.pos) ((coord_abs z.2 2).trans h.mom)).trans_lt
        (by est))

private def anchor : Option Bool → ℝ
  | none => 150
  | some b => centerX b

private def width (d : Bool) : Option Bool → ℝ
  | none => 4
  | some b => if d = b then 7 / 4 else 7 / 2

private def At (d : Bool) (site : Option Bool) :=
  Loc (anchor site) (width d site)

private lemma At.stage {d site} {z : E} (h : At d site z) : z ∈ stage d := by
  have hn : ‖z‖ < 512 :=
    max_lt ((Loc.pos h).trans_lt (by est)) ((Loc.mom h).trans_lt (by est))
  refine ⟨⟨mem_ball_zero_iff.mpr hn, mem_ball_zero_iff.mpr (Loc.norm_split h)⟩, ?_⟩
  change X z ∈ window d
  have hh := Loc.near h
  rcases site with _ | (_ | _) <;> cases d <;>
    dsimp [anchor, width, centerX] at hh <;>
    constructor <;> est [hh]

private lemma width_bounds (d site) : 1 / 8 ≤ width d site ∧ width d site ≤ 4 := by
  unfold width
  split
  · norm_num
  · split <;> norm_num

private lemma At.unique {d s t} {z : E} (h : At d s z) (k : At d t z) : s = t := by
  have near : |anchor s - anchor t| ≤ 4 + 4 := by
    est [Loc.near h, Loc.near k, width_bounds d s, width_bounds d t]
  rcases s with _ | (_ | _) <;> rcases t with _ | (_ | _) <;> dsimp [anchor, centerX] at near <;>
    first | rfl | exfalso; est [near]

private lemma rnRefl_cast (p : P) (i : Fin 2) : rnRefl p i.castSucc = p i.castSucc := by
  rw [rnRefl_apply, rnJoin_castSucc]
  rfl

private lemma rnRefl_last (p : P) : rnRefl p 2 = -(p 2) := by
  change rnRefl p (Fin.last 2) = _
  rw [rnRefl_apply, rnJoin_last]
  rfl

lemma rnRefl_norm (p : P) : ‖rnRefl p‖ = ‖p‖ := by
  have h (q : P) : ‖rnRefl q‖ ≤ ‖q‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg q)]
    intro i
    cases i using Fin.lastCases
    · change ‖rnRefl q 2‖ ≤ ‖q‖
      rw [rnRefl_last, norm_neg]
      exact norm_le_pi_norm ..
    · rw [rnRefl_cast]
      exact norm_le_pi_norm ..
  exact le_antisymm (h _) (by simpa only [rnRefl_refl] using h (rnRefl p))

lemma pcRefl_norm (z : E) : ‖pcRefl z‖ = ‖z‖ := by
  simp only [Prod.norm_def, pcRefl_fst, pcRefl_snd, rnRefl_norm]

private lemma At.of_mirror {d site} {z : E} (h : At d site z) (m : Bool) :
    At d site (mirror m z) := by
  cases m
  · exact h
  have hx : X (mirror true z) = X z := rnRefl_cast z.1 0
  exact ⟨by rw [hx]; exact Loc.near h, (rnRefl_norm _).le.trans (Loc.pos h),
    (rnRefl_norm _).le.trans (Loc.mom h)⟩

private def side (d : Bool) : Off G → Option Bool
  | .inl _ => none
  | .inr b => if d = b then none else some b

private lemma center_bound (b : Bool) : |centerX b| ≤ 200 := by
  cases b <;> norm_num [centerX]

private lemma high {d site} {v : ℝ} {z : E}
    (hv : 5 / 4 ≤ v) (hvb : |v| ≤ 4) (hz : ‖z‖ ≤ 1 / 8) :
    At d site (point (anchor site) v + z) ∧ 1 < V (point (anchor site) v + z) := by
  have hc : |anchor site| ≤ 200 := by
    cases site
    · norm_num [anchor]
    · exact center_bound _
  constructor
  · exact loc_point hc hvb (width_bounds ..).2 (hz.trans (width_bounds ..).1)
  rw [V_point]
  have h : |V z| ≤ 1 / 8 := (coord_abs z.2 2).trans (max_le_iff.mp hz).2
  est [hv, h]

private lemma turn_norm (z : E) : ‖turn z‖ = ‖z‖ := by
  simpa only [Prod.norm_def, turn, norm_neg] using max_comm ‖z.2‖ ‖z.1‖

namespace Layout
variable (L : Layout G δ radius)

private lemma high_middle (d) (z) (hz : z ∈ closedBall 0 radius) :
    At d none (L.place z) ∧ 1 < V (L.place z) :=
  high (v := 4) (by est) (by est) (L.fits z hz)

lemma place_norm {z} (hz : z ∈ closedBall (0 : E) radius) : ‖L.place z‖ ≤ 256 := by
  have h := (L.high_middle false z hz).1
  exact max_le ((Loc.pos h).trans (by est)) ((Loc.mom h).trans (by est))

private lemma dil_small {z} (hz : z ∈ closedBall (0 : E) (2 * δ)) : ‖L.dil z‖ ≤ 1 / 8 := by
  unfold dil; est [mem_closedBall_zero_iff.mp hz, L.box.le, L.small, L.pos]

private lemma high_primary (d) (o) {z} (hz : z ∈ L.base o) :
    At d (side d o) (L.primary d o z) ∧ 1 < V (L.primary d o z) := by
  cases o with
  | inl i =>
    obtain ⟨w, hw, rfl⟩ := hz
    rw [primary, placed_dil]
    exact L.high_middle d _ (L.test_room d i hw)
  | inr b =>
    obtain ⟨w, hw, rfl⟩ := hz
    rw [primary, side]
    split
    · rw [placed_dil]
      exact L.high_middle d _ (L.room.box b (L.box.sub hw))
    exact high le_rfl (by est) ((turn_norm _).le.trans (L.dil_small hw))

private lemma off_loc (d m) (o) {z} (hz : z ∈ L.dom (.inr (m, o))) :
    At d (side d o) (L.patch d (.inr (m, o)) z) ∧
      (if m then V (L.patch d (.inr (m, o)) z) < -1 else 1 < V (L.patch d (.inr (m, o)) z)) := by
  obtain ⟨ha, hv⟩ := L.high_primary d o (L.mirror_dom hz)
  refine ⟨ha.of_mirror _, ?_⟩
  cases m
  · exact hv
  simp only [patch, Function.comp_apply, mirror, ↓reduceIte]
  exact (rnRefl_last _).trans_lt (neg_lt_neg hv)

private lemma saddle_loc (d b) {z} (hz : z ∈ L.dom (.inl b)) :
    At d (some b) (L.patch d (.inl b) z) ∧
      (d ≠ b → |V (L.patch d (.inl b) z)| ≤ 1) := by
  have h : ‖z‖ ≤ 7 / 4 := mem_closedBall_zero_iff.mp hz
  rw [patch]
  split
  · subst b
    refine ⟨?_, by simp⟩
    rw [At, width, ite_eq_left rfl]
    exact loc_point (center_bound d) (by est) (by est) h
  rename_i hne
  have hp : ‖(expand z).1‖ ≤ 7 / 2 := by
    dsimp only [expand]
    est [(max_le_iff.mp h).1]
  have hv : ‖(expand z).2‖ ≤ 1 := by
    dsimp only [expand]
    est [(max_le_iff.mp h).2]
  constructor
  · rw [At, width, ite_eq_right hne]
    exact loc_point (center_bound b) (by est) (by est)
      (max_le hp (hv.trans (by est)))
  · intro _
    change |V (center b + expand z)| ≤ 1
    rw [center, V_point, zero_add]
    exact (coord_abs ..).trans hv

lemma mem_stage (d i) {z} (hz : z ∈ L.dom i) : L.patch d i z ∈ stage d := by
  rcases i with b | ⟨m, o⟩
  · exact (L.saddle_loc d b hz).1.stage
  · exact (L.off_loc d m o hz).1.stage

/-! ## Disjointness -/

private lemma not_saddle (d b m o) {z w}
    (hz : z ∈ L.dom (.inl b)) (hw : w ∈ L.dom (.inr (m, o))) :
    L.patch d (.inl b) z ≠ L.patch d (.inr (m, o)) w := by
  intro e
  have hs := L.saddle_loc d b hz
  rw [e] at hs
  obtain ⟨ho, hv⟩ := L.off_loc d m o hw
  have label := ho.unique hs.1
  have hne : d ≠ b := by
    rintro rfl
    cases o
    · cases label
    rw [side] at label
    split at label
    · cases label
    · cases label; contradiction
  obtain ⟨h₁, h₂⟩ := abs_le.mp (hs.2 hne)
  split at hv
  · exact h₁.not_gt hv
  · exact h₂.not_gt hv

private lemma place_injective : Function.Injective L.place := by
  intro z w h
  have hh : L.s • z = L.s • w := add_left_cancel h
  rw [← inv_smul_smul₀ L.pos.ne' z, hh, inv_smul_smul₀ L.pos.ne']

private lemma gate_strip (d i b) {z w}
    (hz : z ∈ L.base (.inl i)) (hw : w ∈ L.base (.inr b))
    (hside : side d (.inl i : Off G) = side d (.inr b : Off G)) :
    L.primary d (.inl i) z ≠ L.primary d (.inr b) w := by
  obtain ⟨z, hz, rfl⟩ := hz
  obtain ⟨w, hw, rfl⟩ := hw
  rw [side, side] at hside
  split at hside
  · subst b
    rw [primary, primary, ite_eq_left rfl, placed_dil, placed_dil]
    intro e
    exact disjoint_left.mp (box_disjoint G d i) ⟨w, L.box.sub hw, rfl⟩
      ⟨z, hz, L.place_injective e⟩
  cases hside

private lemma primary_inj (d o o') {z w}
    (hz : z ∈ L.base o) (hw : w ∈ L.base o')
    (hside : side d o = side d o')
    (e : L.primary d o z = L.primary d o' w) : o = o' := by
  cases o <;> cases o'
  · obtain ⟨z, hz, rfl⟩ := hz
    obtain ⟨w, hw, rfl⟩ := hw
    rw [primary, primary, placed_dil, placed_dil] at e
    congr
    by_contra hn
    exact disjoint_left.mp ((test_patches G d).disjoint hn) ⟨z, hz, L.place_injective e⟩
      ⟨w, hw, rfl⟩
  · exact (L.gate_strip d _ _ hz hw hside e).elim
  · exact (L.gate_strip d _ _ hw hz hside.symm e.symm).elim
  · rw [side, side] at hside
    split_ifs at hside <;> subst_vars <;> cases hside <;> rfl

private lemma mirror_unique (m m' : Bool) (v : ℝ)
    (h : if m then v < -1 else 1 < v)
    (h' : if m' then v < -1 else 1 < v) : m = m' := by
  cases m <;> cases m' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h h' <;>
    first | rfl | exfalso; est [h, h']

private lemma patch_inj (d i j) {z w}
    (hz : z ∈ L.dom i) (hw : w ∈ L.dom j)
    (e : L.patch d i z = L.patch d j w) : i = j := by
  rcases i with b | ⟨m, o⟩ <;> rcases j with c | ⟨m', o'⟩
  · have h := (L.saddle_loc d b hz).1
    rw [e] at h
    cases h.unique (L.saddle_loc d c hw).1
    rfl
  · exact (L.not_saddle _ _ _ _ hz hw e).elim
  · exact (L.not_saddle _ _ _ _ hw hz e.symm).elim
  · have h := L.off_loc d m o hz
    rw [e] at h
    have k := L.off_loc d m' o' hw
    cases mirror_unique _ _ _ h.2 k.2
    have hm : Function.Injective (mirror m) :=
      match m with
      | false => Function.injective_id
      | true => pcRefl.injective
    cases L.primary_inj d o o' (L.mirror_dom hz) (L.mirror_dom hw)
      (h.1.unique k.1) (hm e)
    rfl

end Layout

/-! ## Symmetry -/

lemma flip_flip : Function.Involutive (flip (G := G)) := by
  rintro (b | ⟨(_ | _), o⟩) <;> rfl

lemma pcRefl_center (b : Bool) : pcRefl (center b) = center b := by
  have fixed (p : P) (h : p 2 = 0) : rnRefl p = p := by
    funext i
    cases i using Fin.lastCases
    · change rnRefl p 2 = p 2
      rw [rnRefl_last, h, neg_zero]
    · exact rnRefl_cast ..
  apply Prod.ext
  · exact fixed (Pi.single 0 (centerX b)) (Pi.single_eq_of_ne (by decide) _)
  · exact fixed (Pi.single 2 0) (Pi.single_eq_same ..)

private lemma pcRefl_expand (z : E) : pcRefl (expand z) = expand (pcRefl z) :=
  Prod.ext (map_smul rnRefl _ _) (map_smul rnRefl _ _)

namespace Layout
variable (L : Layout G δ radius)

lemma patch_refl (d i) (z : E) :
    L.patch d (flip i) (pcRefl z) = pcRefl (L.patch d i z) := by
  rcases i with b | ⟨m, o⟩
  · rw [flip, patch]
    split
    · rw [map_add, pcRefl_center]
    · rw [map_add, pcRefl_center, pcRefl_expand]
  cases m <;> simp [patch, flip, mirror]

lemma patchesSym (d) : PatchesSym pcRefl.toContinuousLinearMap flip L.dom (L.patch d) where
  mapsTo := by
    rintro (b | ⟨m, o⟩) z hz
    · change z ∈ closedBall (0 : E) (7 / 4) at hz
      change pcRefl z ∈ closedBall (0 : E) (7 / 4)
      simpa only [mem_closedBall_zero_iff, pcRefl_norm] using hz
    cases m
    · exact ⟨z, hz, rfl⟩
    · exact L.mirror_dom hz
  equivariant i := Eventually.of_forall (L.patch_refl d i)

end Layout

/-! ## Symplecticity -/

def expandCLE : E ≃L[ℝ] E :=
  (scaleCLE P 2 (by est)).prodCongr (scaleCLE P (1 / 2) (by est))

private lemma expand_chart : IsChart (std 3) (std 3) expandCLE.toEquiv 1 := by
  refine .linear _ one_ne_zero ?_
  rw [one_smul]
  intro x y
  change std 3 (expand x) (expand y) = _
  simp only [std_apply, expand, smul_dotProduct, dotProduct_smul]
  rw [← mul_smul, ← mul_smul, show (1 / 2 : ℝ) * 2 = 1 by est, one_smul, one_smul]

def turnCLE : E ≃L[ℝ] E :=
  (ContinuousLinearEquiv.prodComm ..).trans
    ((ContinuousLinearEquiv.refl ℝ P).prodCongr (ContinuousLinearEquiv.neg ℝ))

private lemma turn_chart : IsChart (std 3) (std 3) turnCLE.toEquiv 1 := by
  refine .linear _ one_ne_zero ?_
  rw [one_smul]
  intro x y
  change std 3 (turn x) (turn y) = _
  simp only [std_apply, turn, dotProduct_neg]
  rw [dotProduct_comm x.2, dotProduct_comm y.2, neg_sub_neg]

private lemma reflection_chart : IsChart (std 3) (std 3) pcRefl.toEquiv 1 :=
  .linear _ one_ne_zero (by rw [one_smul]; exact std_refl)

namespace Layout
variable (L : Layout G δ radius)

def dilCLE := scaleCLE E L.s L.pos.ne'

def placeE : E ≃ E := L.dilCLE.toEquiv.trans (Equiv.addLeft middle)

lemma dil_chart : IsChart (std 3) (std 3) L.dilCLE.toEquiv (L.s ^ 2) :=
  .scale _ _

lemma place_chart : IsChart (std 3) (std 3) L.placeE (L.s ^ 2) :=
  L.dil_chart.trans_one (.addLeft ..)

private lemma placed_patch {K f} (h : PatchEmb (std 3) K f) :
    PatchEmb (std 3) (L.dil '' K) (L.placed f) :=
  h.transport (isSymp_std _) L.dil_chart L.place_chart
    (h.convex.linear_image L.dilCLE.toLinearEquiv.toLinearMap)

private lemma primary_patch (d o) : PatchEmb (std 3) (L.base o) (L.primary d o) := by
  cases o with
  | inl i => exact L.placed_patch ((test_patches G d).patch i)
  | inr b =>
    rw [primary]
    split
    · have h := G.box_patch b
      have hd := nhdsSet_mono L.box.sub
      exact L.placed_patch ⟨isCompact_closedBall .., convex_closedBall ..,
        h.smooth.filter_mono hd, h.injOn.mono L.box.sub, h.preserves.filter_mono hd⟩
    · exact (turn_chart.trans_one (.addLeft _ (offset b))).patch
        ((isCompact_closedBall ..).image L.dilCLE.continuous)
        ((convex_closedBall ..).linear_image L.dilCLE.toLinearEquiv.toLinearMap)

lemma patches (d) : Patches (std 3) L.dom (L.patch d) where
  patch := by
    rintro (b | ⟨(_ | _), o⟩)
    · rw [patch]
      split
      · exact (IsChart.addLeft (std 3) (center b)).patch
          (isCompact_closedBall ..) (convex_closedBall ..)
      · exact (expand_chart.trans_one (.addLeft _ (center b))).patch
          (isCompact_closedBall ..) (convex_closedBall ..)
    · exact L.primary_patch d o
    · have h := L.primary_patch d o
      exact h.transport (isSymp_std _) reflection_chart reflection_chart
        (h.convex.linear_image pcRefl.toLinearEquiv.toLinearMap)
  disjoint := by
    intro i j hij
    rw [disjoint_left]
    rintro _ ⟨_, hz, rfl⟩ ⟨_, hw, e⟩
    exact hij (L.patch_inj _ _ _ hz hw e.symm)

end Layout
end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame
