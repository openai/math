module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Gauge
public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateBasic
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.One.Late
import OAI.MathematicalPhysics.NewtonianGravity.NC.Special

/-!
# Expressions and analytic estimates for shape coordinates

Give analytic/tame estimates and low-rate prediction API under a `Fit`
criterion on the reference sticking array. Shape coordinates are used near
transforms of the reference under group elements in `Gr.box`.

* We show stability of the `Tall` (pivot) part of `Fit`. Check power lower
  bounds for denominators, even at perturbed data (in buffered neighborhoods,
  i.e. micro tubes as in Tame).
* For treatments of both regularity and prediction we want to show that
  the chart formulas have certain closure properties on **families**:
  analytic functions with tame derivative bounds, and cheaply predictable
  data, respectively. We abstract this in `Arithmetic`, just on scalars,
  and check coordinate by coordinate.
* The estimates of the first step are just what we need when taking
  reciprocals and square roots.
* For the last identity (encode after decode), we also use the regularity
  results themselves: at micro scale, the one-sided inverse between
  equal-dimensional spaces is a two-sided inverse by tame IFT.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Gauge

open Filter
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 3

variable {p d : ℕ} {α : Type} {l : Filter α} {a : α → ℝ}

section
/-! ## Pivot estimates -/

variable {E : Type} [SeminormedAddCommGroup E] {f g : α → E}

lemma unit_eq (h : ModUnit l a f) (e : f =ᶠ[l] g) :
    ModUnit l a g :=
  ModBoth.trans (.of_eventuallyEq e.symm) h

lemma unit_near (h : ModUnit l a f) (e : Tiny l a (fun i => g i - f i)) :
    ModUnit l a g := by growth [h, e]

lemma unit_sq {f : α → ℝ} (h : ModUnit l a f) :
    ModUnit l a (fun i => f i ^ (2 : ℕ)) := by growth [h]

lemma unit_mul {f g : α → ℝ} (h : ModUnit l a f) (h' : ModUnit l a g) :
    ModUnit l a (fun i => f i * g i) := by growth [h, h']

lemma unit_div {f g : α → ℝ} (h : ModUnit l a f) (h' : ModUnit l a g) :
    ModUnit l a (fun i => f i / g i) := by growth [h, h']

end

lemma nearby {E : Type} [SeminormedAddCommGroup E] {x z : α → E}
    (h : Moderate l a z) (d : Tiny l a (fun i => x i - z i)) :
    Moderate l a x :=
  (d.moderate.add h).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)

local notation "Rows" => Y (Fin p) d

variable {y : α → Y (Fin p) d}

namespace Tall
variable (h : Tall l a y)
include h

public lemma gram : ∀ᶠ i in l, GramOK (gapL 0 (y i)) (gapL 1 (y i)) :=
  h.areaU.ne_zero.mono fun _ hi => gramOK_of_wedge (norm_ne_zero_iff.mp hi)

lemma gapU : ModUnit l a (fun i => ‖gapL 0 (y i)‖) := by
  have ha (j) : Moderate l a (fun i => gapL j (y i)) :=
    (Moderate.const (gapL j)).clm_apply h.mod
  have hb (i) : area (y i) ≤ ‖gapL 0 (y i)‖ * ‖gapL 1 (y i)‖ := norm_wedge_le ..
  growth [ha 0, ha 1, h.areaU, hb, (fun i => show 0 ≤ area (y i) from norm_nonneg _)]

lemma remU : ModUnit l a (fun i => ‖orthoRem (gapL 0 (y i)) (gapL 1 (y i))‖) := by
  have ha := h.areaU
  simp only [area, norm_wedge_eq] at ha
  growth [ha, h.gapU]

lemma b00U (hd : d = 2 ∨ d = 3) :
    ModUnit l a (fun i => b (canon (y i)) 0 0) := by
  simp only [canon_b00 hd]; exact h.gapU

lemma p00U (hd : d = 2 ∨ d = 3) :
    ModUnit l a (fun i => p00 (canon (y i))) := by
  have ha := h.pivotU
  simp only [← pivotal hd] at ha
  growth [ha, h.b00U hd]

lemma diag0 (hd : d = 2 ∨ d = 3) (ξ : α → Shape p d) :
    ModUnit l a (fun i => b (raw (y i) (ξ i)) 0 0) := by
  simp only [raw, b, map_add, gap0_expand, add_zero]
  exact h.b00U hd

lemma diag1 {ξ : α → Shape p d} (hp : 1 < p) (hd : d = 3) (hξ : Tiny l a ξ) :
    ModUnit l a (fun i => b (raw (y i) (ξ i)) 1 1) ∧
    ∀ᶠ i in l, 0 < b (raw (y i) (ξ i)) 1 1 := by
  have he := h.gram.mono fun i hi => canon_b11 hd _ hi
  have hu : ModUnit l a (fun i => b (canon (y i)) 1 1) :=
    unit_eq h.remU (he.mono fun _ hi => hi.symm)
  have hn : ∀ᶠ i in l, 0 ≤ b (canon (y i)) 1 1 := he.mono fun _ hi => hi.symm ▸ norm_nonneg _
  have ht : Tiny l a (fun i => b (raw (y i) (ξ i)) 1 1 - b (canon (y i)) 1 1) := by
    refine hξ.of_bound (Eventually.of_forall fun i => ?_)
    rw [raw, b, map_add, inner_add_right, b, add_sub_cancel_left,
      inner_axis_left (by omega), gapL, dite_eq_left hp, Y.gap_some_apply, expand_fst,
      dite_eq_left ⟨le_rfl, one_ne_zero⟩]
    exact PiLp.norm_apply_le ..
  refine ⟨unit_near hu ht, ?_⟩
  growth [hu, hn, ht]

lemma near {z : α → Rows} (he : Tiny l a (fun i => z i - y i)) :
    Tall l a z := by
  have hy := Tame.id (k := 1) h.mod
  have hg (j) : Tame 1 l a y (fun _ x => gapL j x) := hy.clm (gapL j)
  refine ⟨(hy.move he).moderate, unit_near h.areaU ?_, unit_near h.pivotU ?_⟩
  · exact (((hg 0).bilin wedge (hg 1)).tiny he).of_bound
      (Eventually.of_forall fun _ => abs_norm_sub_norm_le ..)
  · exact ((hg 0).bilin (innerSL ℝ) (hy.clm (momL 0))).tiny he

lemma transform {R : α → V d →L[ℝ] V d} {r s : α → ℝ}
    (hR : ∀ᶠ i in l, IsRot (R i)) (hr : ModUnit l a r) (hs : ModUnit l a s)
    (hm : Moderate l a (fun i => Y.act (R i) (Y.scale (r i) (s i) (y i)))) :
    Tall l a (fun i => Y.act (R i) (Y.scale (r i) (s i) (y i))) := by
  refine ⟨hm, unit_eq (unit_mul (unit_sq hr) h.areaU) ?_,
    unit_eq (unit_mul (unit_mul hr hs) h.pivotU) ?_⟩
  · filter_upwards [hR] with i hi
    rw [area_act hi.isOrth, area_scale]
  · filter_upwards [hR] with i hi
    rw [pivot_act hi.isOrth, pivot_scale]

end Tall

local notation "X" => GaugeCoord p d

/-- Group variables moderate and valid with moderate reciprocal scales. -/
public structure Room (l : Filter α) (a : α → ℝ) (g : α → Gr d) : Prop where
  mod : Moderate l a g
  sigmaU : ModUnit l a (fun i => (g i).sigma)
  zetaU : ModUnit l a (fun i => (g i).zeta)
  pos : ∀ᶠ i in l, (g i).Positive

variable {g : α → Gr d}

public lemma room_box (hg : ∀ᶠ i in l, g i ∈ Gr.box d) : Room l a g := by
  have h1 : ∀ᶠ i in l, 1 / 2 ≤ (g i).sigma := hg.mono fun _ hi => hi.2.1.1
  have h2 : ∀ᶠ i in l, 1 / 2 ≤ (g i).zeta := hg.mono fun _ hi => hi.2.2.1
  have hm : Moderate l a g := by
    obtain ⟨r, hr⟩ := (Gr.isCompact_box d).exists_bound_of_continuousOn continuousOn_id
    exact .of_bounded r (hg.mono fun _ hi => hr _ hi)
  refine ⟨hm, ⟨hm.snd.fst, ?_⟩, ⟨hm.snd.snd, ?_⟩,
    hg.mono fun _ hi => Gr.positive_of_mem_box hi⟩
  · growth [h1]
  · growth [h2]

lemma unit_pos_near {p q : α → ℝ} (h : ModUnit l a p)
    (hp : ∀ᶠ i in l, 0 < p i) (he : Tiny l a (fun i => q i - p i)) :
    ∀ᶠ i in l, 0 < q i := by growth [h, hp, he]

namespace Room
variable (h : Room l a g)
include h

public lemma near {v : α → Gr d} (he : Tiny l a (fun i => v i - g i)) :
    Room l a v :=
  ⟨nearby h.mod he,
    unit_near h.sigmaU he.snd.fst, unit_near h.zetaU he.snd.snd,
    (unit_pos_near h.sigmaU (h.pos.mono fun _ hi => hi.sigma) he.snd.fst).and
      (unit_pos_near h.zetaU (h.pos.mono fun _ hi => hi.zeta) he.snd.snd)⟩

lemma center_mod : Moderate l a (fun i => center p (g i)) :=
  (Moderate.const 0).prod (h.mod.prod (Moderate.const 0))

lemma lengthU : ModUnit l a (fun i => (g i).lengthFactor) :=
  unit_div h.zetaU (unit_sq h.sigmaU)

lemma rotU : ModUnit l a (fun i => 1 + ‖(g i).rot‖ ^ (2 : ℕ)) := by
  have : Moderate l a (fun i => (g i).rot) := h.mod.fst
  growth [this]

lemma denU : ModUnit l a (fun i => cayleyDen (g i).Q) := by
  simp only [Gr.Q, cayleyDen_cayleyRot]
  exact unit_div (by growth) h.rotU

end Room

lemma tiny_shape {x : α → X} (hx : Tiny l a (fun i => x i - center p (g i))) :
    Tiny l a (fun i => (x i).2.2) :=
  hx.snd.snd.congr <| Eventually.of_forall fun _ => sub_zero _

lemma Fit.ready (h : Fit l a y) (hg : Room l a g)
    {x : α → X} (hx : Tiny l a (fun i => x i - center p (g i))) :
    ∀ᶠ i in l, Ready (y i) (x i).2.2 ∧ (x i).2.1.Positive := by
  have hd : ∀ᶠ i in l, d = 3 → 0 < b (raw (y i) (x i).2.2) 1 1 := by
    by_cases he : d = 3
    · exact (h.tall.diag1 h.hp he (tiny_shape hx)).2.mono fun _ hi _ => hi
    · exact Eventually.of_forall fun _ hi => (he hi).elim
  filter_upwards [h.tall.gram, h.tall.pivotU.ne_zero, hd, (hg.near hx.snd.fst).pos]
    with i h1 h2 h3 h4
  exact ⟨⟨h.hp, h.hd, h1, h2, h3⟩, h4⟩

/-! ## Expressions in an abstract arithmetic

We group all the chart formulas into an arithmetic closed under basic
operations (and reciprocal and square root when we can check a pivot).
This lets us verify both regularity and computational properties by
the same proofs.
-/

variable {β : Type}

/-- Good scalar-valued expressions on the index set `β`
(e.g. `β = α × E`, for families of functions on `E`). `c` gives the centers where
we check unit bounds. -/
structure Arithmetic (l : Filter α) (a : α → ℝ) (c : α → β) where
  ok : (β → ℝ) → Prop
  zero : ok (fun _ => 0)
  one : ok (fun _ => 1)
  add {x y} : ok x → ok y → ok (fun i => x i + y i)
  sub {x y} : ok x → ok y → ok (fun i => x i - y i)
  mul {x y} : ok x → ok y → ok (fun i => x i * y i)
  inv {x} : ok x → ModUnit l a (fun i => x (c i)) → ok (fun i => (x i)⁻¹)
  sqrt {x} : ok x → ModUnit l a (fun i => x (c i)) →
    ok (fun i => Real.sqrt (x i))

namespace Arithmetic

variable {c : α → β} (D : Arithmetic l a c)

def vec {κ : Type} (x : β → EuclideanSpace ℝ κ) : Prop :=
  ∀ j, D.ok fun i => x i j

local notation "Rot" => V d →L[ℝ] V d

def mat (x : β → Rot) : Prop :=
  ∀ j : Fin d, D.vec fun i => x i (axis d j)

def rows (x : β → Rows) : Prop :=
  ∀ j, D.vec (fun i => (x i j).1) ∧ D.vec (fun i => (x i j).2)

def gr (g : β → Gr d) : Prop :=
  D.vec (fun i => (g i).rot) ∧ D.ok (fun i => (g i).sigma) ∧ D.ok (fun i => (g i).zeta)

def coord (x : β → X) : Prop :=
  D.vec (fun i => (x i).1) ∧ D.gr (fun i => (x i).2.1) ∧ D.vec (fun i => (x i).2.2)

variable {r s : β → ℝ} {κ : Type}

lemma okSq (hr : D.ok r) : D.ok (fun i => r i ^ (2 : ℕ)) := by
  simp only [sq]; exact D.mul hr hr

lemma div (hr : D.ok r) (hs : D.ok s) (hu : ModUnit l a (fun i => s (c i))) :
    D.ok (fun i => r i / s i) := by
  simp only [div_eq_mul_inv]; exact D.mul hr (D.inv hs hu)

lemma sum (s : Finset κ) {x : κ → β → ℝ} (h : ∀ j, D.ok (x j)) :
    D.ok (fun i => ∑ j ∈ s, x j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact D.zero
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact D.add (h a) ih

lemma nat (n : ℕ) : D.ok (fun _ => n) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact D.zero
  | succ n ih => rw [Nat.cast_succ]; exact D.add ih D.one

lemma two : D.ok (fun _ => 2) := by rw [← one_add_one_eq_two]; exact D.add D.one D.one

lemma unitTwo : ModUnit l a (fun _ => (2 : ℝ)) := by growth

section
variable {u v : β → V d}

lemma vzero : D.vec (fun _ => (0 : V d)) :=
  fun _ => D.zero

lemma vadd (hu : D.vec u) (hv : D.vec v) : D.vec (fun i => u i + v i) :=
  fun j => D.add (hu j) (hv j)

lemma vsub (hu : D.vec u) (hv : D.vec v) : D.vec (fun i => u i - v i) :=
  fun j => D.sub (hu j) (hv j)

lemma smul (hr : D.ok r) (hu : D.vec u) : D.vec (fun i => r i • u i) :=
  fun j => D.mul hr (hu j)

lemma vsum [Fintype κ] {x : β → κ → V d} (h : ∀ j, D.vec (fun i => x i j)) :
    D.vec (fun i => ∑ j, x i j) := by
  intro j
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  exact D.sum _ (fun k => h k j)

lemma okInner (hu : D.vec u) (hv : D.vec v) : D.ok (fun i => ⟪u i, v i⟫) := by
  simp only [PiLp.inner_apply, Real.inner_apply]
  exact D.sum _ (fun k => D.mul (hu k) (hv k))

lemma normSq (hu : D.vec u) : D.ok (fun i => ‖u i‖ ^ (2 : ℕ)) := by
  simp only [← real_inner_self_eq_norm_sq]
  exact D.okInner hu hu

lemma okUnitDir (hu : D.vec u) (hn : ModUnit l a (fun i => ‖u (c i)‖)) :
    D.vec (fun i => unitDir (u i)) := by
  have h := D.sqrt (D.normSq hu) (unit_sq hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  exact D.smul (D.inv h hn) hu

lemma okAxis (d j) : D.vec (fun _ => axis d j) := by
  intro k
  simp only [axis_apply]
  split
  · exact D.one
  · exact D.zero

lemma okWedge (hu : D.vec u) (hv : D.vec v) : D.vec (fun i => wedge (u i) (v i)) := by
  intro k
  simp only [wedge_apply]
  exact D.sub (D.mul (hu _) (hv _)) (D.mul (hu _) (hv _))

end

/-! ### Rotation operations -/

variable {R S : β → V d →L[ℝ] V d}

lemma app {u : β → V d} (hR : D.mat R) (hu : D.vec u) : D.vec (fun i => R i (u i)) := by
  have e (i) : R i (u i) = ∑ j, u i j • R i (axis d j) := by
    simp_rw [← map_smul, ← map_sum, sum_axis]
  simp only [e]
  exact D.vsum (fun j => D.smul (hu j) (hR j))

lemma comp (hR : D.mat R) (hS : D.mat S) : D.mat (fun i => R i * S i) :=
  fun j => D.app (R := R) hR (hS j)

lemma adj (hR : D.mat R) : D.mat (fun i => vadj (R i)) := by
  intro j k
  simp only [← inner_axis_left_fin, vadj_inner_right]
  exact D.okInner (hR k) (D.okAxis _ _)

lemma okWedgeMap (hR : D.mat R) : D.mat (fun i => wedgeMap (R i)) := by
  intro j
  simp only [axis_fin, wedgeMap_single]
  simp only [← axis_fin]
  exact D.okWedge (hR _) (hR _)

lemma okSpin {u : β → Biv d} (hu : D.vec u) : D.mat (fun i => spin (u i)) := by
  intro j k
  simp only [← inner_axis_left_fin, inner_spin_right]
  exact D.okInner hu (D.okWedge (D.okAxis _ _) (D.okAxis _ _))

lemma okCayleyRot {u : β → Biv d} (hu : D.vec u)
    (h : ModUnit l a (fun i => 1 + ‖u (c i)‖ ^ (2 : ℕ))) :
    D.mat (fun i => cayleyRot (u i)) := by
  have hS := D.okSpin hu
  have hr := D.div D.two (D.add D.one (D.normSq hu)) h
  intro j
  exact (D.vadd (D.okAxis d j) (D.smul hr (D.vadd (hS j) (D.comp hS hS j))) : _)

lemma okUnspin (hR : D.mat R) : D.vec (fun i => unspin (R i)) := by
  simp only [unspin_apply]
  exact D.smul (D.inv D.two unitTwo)
    (D.vsum (fun j => D.okWedge (D.okAxis _ _) (hR j)))

lemma okDen (hR : D.mat R) : D.ok (fun i => cayleyDen (R i)) := by
  have h4 := D.nat 4
  rw [Nat.cast_ofNat] at h4
  exact D.div (D.add (D.sub h4 (D.nat d)) (D.sum _ (fun j => hR j j))) D.two unitTwo

lemma okInv (hR : D.mat R) (h : ModUnit l a (fun i => cayleyDen (R (c i)))) :
    D.vec (fun i => cayleyInv (R i)) :=
  D.smul (D.inv (D.okDen hR) h) (D.okUnspin hR)

lemma okPerp : D.mat (fun _ => perp) := by
  rw [perp, ← axis_fin]
  exact D.okSpin (D.okAxis _ _)

lemma okMkFrame {u v : β → V d} (hd : d = 2 ∨ d = 3)
    (hu : D.vec u) (hv : D.vec v) :
    D.mat (fun i => mkFrame (u i) (v i)) := by
  intro j
  rcases hd with rfl | rfl
  · fin_cases j
    · simp only [mkFrame_axis_zero (.inl rfl)]
      exact hu
    · simp only [mkFrame_axis_one_two]
      exact D.app D.okPerp hu
  · fin_cases j
    · simp only [mkFrame_axis_zero (.inr rfl)]
      exact hu
    · simp only [mkFrame_axis_one_three]
      exact hv
    · simp only [mkFrame_axis_two]
      exact D.okWedge hu hv

/-! ### Operations on rows -/

variable {w z : β → Y (Fin p) d}

lemma radd (hw : D.rows w) (hz : D.rows z) : D.rows (fun i => w i + z i) :=
  fun j => ⟨D.vadd (hw j).1 (hz j).1, D.vadd (hw j).2 (hz j).2⟩

lemma rsub (hw : D.rows w) (hz : D.rows z) : D.rows (fun i => w i - z i) :=
  fun j => ⟨D.vsub (hw j).1 (hz j).1, D.vsub (hw j).2 (hz j).2⟩

lemma okScale (hr : D.ok r) (hs : D.ok s) (hw : D.rows w) :
    D.rows (fun i => Y.scale (r i) (s i) (w i)) := by
  intro j
  simp only [Y.scale_row, SiteRow.scale_apply]
  exact ⟨D.smul hr (hw j).1, D.smul hs (hw j).2⟩

lemma okPos (hw : D.rows w) (k : Fin p) : D.vec (fun i => Y.gap (some k) (w i)) := by
  intro j
  simp only [Y.gap_some_apply]
  exact (hw j).1 k

lemma okMom (hw : D.rows w) (k : Fin p) : D.vec (fun i => Y.mom (some k) (w i)) := by
  intro j
  simp only [Y.mom_some_apply]
  exact (hw j).2 k

lemma okAct (hR : D.mat R) (hw : D.rows w) :
    D.rows (fun i => Y.act (R i) (w i)) := by
  intro j
  constructor
  · intro k
    simp only [← Y.gap_some_apply, Y.gap_act]
    exact D.app hR (D.okPos hw k) j
  · intro k
    simp only [← Y.mom_some_apply, Y.mom_act]
    exact D.app hR (D.okMom hw k) j

lemma okAngular (hw : D.rows w) : D.vec (fun i => Y.angular (w i)) := by
  intro j
  simp only [Y.angular_apply, SiteRow.omega_apply]
  exact D.sub (D.okInner (hw _).1 (hw _).2) (D.okInner (hw _).1 (hw _).2)

lemma okGap (hw : D.rows w) (k) : D.vec (fun i => gapL k (w i)) := by
  by_cases hk : k < p
  · simp only [gapL, dite_eq_left hk]; exact D.okPos hw _
  · simp only [gapL, dite_eq_right hk]; exact D.vzero

lemma okB (hw : D.rows w) (j k) : D.ok (fun i => b (w i) j k) :=
  D.okInner (D.okAxis d j) (D.okGap hw k)

lemma okP (hw : D.rows w) : D.ok (fun i => p00 (w i)) := by
  by_cases hp : 0 < p
  · simp only [p00, momL, dite_eq_left hp]
    exact D.okInner (D.okAxis d _) (D.okMom hw _)
  · simp only [p00, momL, dite_eq_right hp]
    exact D.okInner (D.okAxis d _) D.vzero

lemma okFrame (hd : d = 2 ∨ d = 3) (hw : D.rows w) (tw : Tall l a (fun i => w (c i))) :
    D.mat (fun i => frame (w i)) := by
  have hu := D.okUnitDir (D.okGap hw 0) tw.gapU
  have hv := D.okGap hw 1
  exact D.okMkFrame hd hu (D.okUnitDir (D.vsub hv (D.smul (D.okInner hu hv) hu)) tw.remU)

lemma okCanon (hd : d = 2 ∨ d = 3) (hw : D.rows w) (tw : Tall l a (fun i => w (c i))) :
    D.rows (fun i => canon (w i)) := by
  simp only [canon]
  exact D.okAct (D.adj (D.okFrame hd hw tw)) hw

lemma okProject (hw : D.rows w) : D.vec (fun i => project (w i)) := by
  rintro ⟨(_ | _), ⟨⟨j, k⟩, _⟩⟩
  · exact (hw j).1 k
  · exact (hw j).2 k

/-! ### Encoding -/

variable {ξ : β → Shape p d} {A : β → Biv d}

lemma okExpand (h : D.vec ξ) : D.rows (fun i => expand (ξ i)) := by
  intro j
  constructor
  · intro k
    by_cases he : j.val ≤ k.val ∧ k.val ≠ 0
    · simp only [expand_fst, dite_eq_left he]; exact h _
    · simp only [expand_fst, dite_eq_right he]; exact D.zero
  · intro k
    by_cases he : j.val ≤ k.val ∧ k.val ≠ 0
    · simp only [expand_snd, dite_eq_left he]; exact h _
    · simp only [expand_snd, dite_eq_right he]; exact D.zero

lemma okCorrection (hw : D.rows w) (hA : D.vec A)
    (h0 : ModUnit l a (fun i => b (w (c i)) 0 0))
    (h1 : d = 3 → ModUnit l a (fun i => b (w (c i)) 1 1)) :
    D.rows (fun i => correction (w i) (A i)) := by
  have hm (j k) : D.ok (fun i => moment (A i) j k) :=
    D.okInner (D.okWedge (D.okAxis d j) (D.okAxis d k)) hA
  have hq : D.ok (fun i => cq (w i) (A i)) :=
    D.div (hm 0 1) (D.okB hw 0 0) h0
  have ht : D.ok (fun i => ct (w i) (A i)) := by
    by_cases hd : d = 3
    · simp only [ct, ite_eq_left hd]
      exact D.div (hm 1 2) (D.okB hw 1 1) (h1 hd)
    · simp only [ct, ite_eq_right hd]
      exact D.zero
  have hs : D.ok (fun i => cs (w i) (A i)) :=
    D.div (D.sub (hm 0 2) (D.mul (D.okB hw 0 1) ht)) (D.okB hw 0 0) h0
  intro j
  simp only [correction]
  refine ⟨D.vzero, ?_⟩
  by_cases hj : j.val = 1
  · simp only [ite_eq_left hj]
    exact D.smul hq (D.okAxis p _)
  simp only [ite_eq_right hj]
  by_cases hj : j.val = 2
  · simp only [ite_eq_left hj]
    exact D.vadd (D.smul hs (D.okAxis p _)) (D.smul ht (D.okAxis p _))
  · simp only [ite_eq_right hj]
    exact D.vzero

lemma okEncode {x : β → X} (hw : D.rows w) (hx : D.coord x)
    (fw : Fit l a (fun i => w (c i))) (hg : Room l a g)
    (he : Tiny l a (fun i => x (c i) - center p (g i))) :
    D.rows (fun i => encode (w i) (x i)) := by
  have rg := hg.near he.snd.fst
  obtain ⟨ha, ⟨hr, hs, hz⟩, hξ⟩ := hx
  have tw := fw.tall
  have hR := D.comp (D.okCayleyRot hr rg.rotU) (D.okFrame fw.hd hw tw)
  have hl := D.div hz (D.okSq hs) (unit_sq rg.sigmaU)
  have hF := D.inv (D.div hz hs rg.sigmaU) (unit_div rg.zetaU rg.sigmaU)
  have hm := D.smul hF (D.app (D.okWedgeMap (D.adj hR)) ha)
  have hv := D.radd (D.okCanon fw.hd hw tw) (D.okExpand hξ)
  have hc := D.okCorrection hv (D.vsub hm (D.okAngular hv))
    (tw.diag0 fw.hd _) (fun d3 => (tw.diag1 fw.hp d3 (tiny_shape he)).1)
  exact (D.okAct hR (D.okScale hl hs (D.radd hv hc)) : _)

/-! ### Decoding -/

section
variable (hd : d = 2 ∨ d = 3) (hw : D.rows w) (hz : D.rows z)
  (tw : Tall l a (fun i => w (c i))) (tz : Tall l a (fun i => z (c i)))
include hd hw hz tw tz

lemma okLook :
    D.mat (fun i => (look (w i) (z i)).1) ∧
    D.ok (fun i => (look (w i) (z i)).2.1) ∧
    D.ok (fun i => (look (w i) (z i)).2.2.1) ∧
    D.vec (fun i => (look (w i) (z i)).2.2.2) := by
  constructor
  · simp only [look, readRot]
    exact D.comp (D.okFrame hd hz tz) (D.adj (D.okFrame hd hw tw))
  have hu := D.okCanon hd hw tw
  have hv := D.okCanon hd hz tz
  have hl := D.div (D.okB hv 0 0) (D.okB hu 0 0) (tw.b00U hd)
  have hs := D.div (D.okP hv) (D.okP hu) (tw.p00U hd)
  have hl' := D.inv hl (unit_div (tz.b00U hd) (tw.b00U hd))
  have hs' := D.inv hs (unit_div (tz.p00U hd) (tw.p00U hd))
  have := D.okProject (D.rsub (D.okScale hl' hs' hv) hu)
  exact ⟨hs, D.mul (D.okSq hs) hl, this⟩

lemma okReadDen : D.ok (fun i => cayleyDen (readRot (w i) (z i))) :=
  D.okDen (D.okLook hd hw hz tw tz).1

lemma okDecode
    (h : ModUnit l a (fun i => cayleyDen (readRot (w (c i)) (z (c i))))) :
    D.coord (fun i => decode (w i) (z i)) := by
  obtain ⟨hR, hs, hl, hξ⟩ := D.okLook hd hw hz tw tz
  exact ⟨D.okAngular hz, ⟨D.okInv hR h, hs, hl⟩, hξ⟩

end
end Arithmetic

/-! ## Regularity arithmetic -/

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Analytic/tame expression: at the centers, eventually analytic;
each fixed order has tame bounds on the tube. -/
structure Smooth (l : Filter α) (a : α → ℝ) (x : α → E)
    (f : α × E → F) : Prop where
  tame (k : ℕ) : Tame k l a x (fun i z => f (i, z))
  cd : ∀ᶠ i in l, ContDiffAt ℝ ⊤ (fun z => f (i, z)) (x i)

namespace Smooth

variable {x : α → E}

lemma const {y : α → F} (h : Moderate l a y) :
    Smooth l a x (fun i => y i.1) :=
  ⟨fun _ => Tame.const h, Eventually.of_forall fun i => contDiffAt_const (c := y i)⟩

lemma ident (h : Moderate l a x) : Smooth l a x Prod.snd :=
  ⟨fun _ => Tame.id h, Eventually.of_forall fun _ => contDiffAt_id⟩

def arithmetic (l : Filter α) (a : α → ℝ) (x : α → E) :
    Arithmetic l a (fun i => (i, x i)) where
  ok := Smooth l a x
  zero := const (y := fun _ => 0) (Moderate.const _)
  one := const (y := fun _ => 1) (Moderate.const _)
  add hf hg :=
    ⟨fun _ => (hf.tame _).add (hg.tame _), hf.cd.mp <| hg.cd.mono fun _ g f => f.add g⟩
  sub hf hg :=
    ⟨fun _ => (hf.tame _).sub (hg.tame _), hf.cd.mp <| hg.cd.mono fun _ g f => f.sub g⟩
  mul hf hg :=
    ⟨fun _ => (hf.tame _).mul (hg.tame _), hf.cd.mp <| hg.cd.mono fun _ g f => f.mul g⟩
  inv hf h :=
    ⟨fun k => ((hf.tame (k + 1)).inv h).of_le k.le_succ,
      (hf.cd.and h.ne_zero).mono fun _ hi => hi.1.inv hi.2⟩
  sqrt hf h :=
    ⟨fun k => ((hf.tame (k + 1)).sqrt h).of_le k.le_succ,
      (hf.cd.and h.ne_zero).mono fun _ hi => hi.1.sqrt hi.2⟩

lemma prod {f : α × E → F × G} : Smooth l a x f ↔
    Smooth l a x (fun i => (f i).1) ∧ Smooth l a x (fun i => (f i).2) := by
  constructor
  · intro h
    exact ⟨⟨fun _ => (h.tame _).fst, h.cd.mono fun _ hi => hi.fst⟩,
      ⟨fun _ => (h.tame _).snd, h.cd.mono fun _ hi => hi.snd⟩⟩
  · rintro ⟨hf, hg⟩
    exact ⟨fun _ => (hf.tame _).prod (hg.tame _),
      (hf.cd.and hg.cd).mono fun _ hi => hi.1.prodMk hi.2⟩

lemma clm {f : α × E → F} (h : Smooth l a x f) (L : F →L[ℝ] G) :
    Smooth l a x (fun i => L (f i)) :=
  ⟨fun _ => (h.tame _).clm L, h.cd.mono fun _ hi => L.contDiff.contDiffAt.comp _ hi⟩

variable {ι : Type} [Fintype ι]

lemma pi {f : α × E → ι → F} :
    Smooth l a x f ↔ ∀ j, Smooth l a x (fun i => f i j) := by
  refine ⟨fun h j => h.clm (ContinuousLinearMap.proj j), fun h => ⟨
    fun _ => Tame.pi (fun j => (h j).tame _), ?_⟩⟩
  simp only [contDiffAt_pi, eventually_all]
  exact fun j => (h j).cd

lemma vec {f : α × E → EuclideanSpace ℝ ι} :
    Smooth l a x f ↔ (arithmetic l a x).vec f := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  refine Iff.trans ?_ (pi (f := fun i => e (f i)))
  exact ⟨fun h => h.clm e.toContinuousLinearMap, fun h => h.clm e.symm.toContinuousLinearMap⟩

lemma rows {f : α × E → Y (Fin p) d} :
    Smooth l a x f ↔ (arithmetic l a x).rows f :=
  pi.trans (forall_congr' fun _ => prod.trans (and_congr vec vec))

lemma gr {f : α × E → Gr d} :
    Smooth l a x f ↔ (arithmetic l a x).gr f :=
  prod.trans (and_congr vec prod)

lemma coord {f : α × E → GaugeCoord p d} :
    Smooth l a x f ↔ (arithmetic l a x).coord f :=
  prod.trans (and_congr vec (prod.trans (and_congr gr vec)))

end Smooth
end

/-! ### Bounds -/

lemma tinyRefl {E : Type} [SeminormedAddCommGroup E] (x : α → E) :
    Tiny l a (fun i => x i - x i) := by
  simp only [sub_self]; exact Tiny.zero

namespace Fit

variable (h : Fit l a y)
include h

lemma center_eq : ∀ᶠ i in l, encode (y i) (center p (g i)) = (g i).act (y i) :=
  (h.tall.gram.and h.angular).mono fun _ hi => makeY_center h.hd hi.1 hi.2 _

variable (hg : Room l a g)
include hg

lemma smooth_encode {x : α → X} (hx : Tiny l a (fun i => x i - center p (g i))) :
    Smooth l a x (fun i => encode (y i.1) i.2) :=
  Smooth.rows.mpr <| (Smooth.arithmetic l a x).okEncode
    (Smooth.rows.mp (Smooth.const h.tall.mod))
    (Smooth.coord.mp (Smooth.ident (nearby hg.center_mod hx))) h hg hx

lemma tame_encode (k : ℕ) :
    Tame k l a (fun i => center p (g i)) (fun i => encode (y i)) :=
  (h.smooth_encode hg (tinyRefl _)).tame k

lemma tall_act : Tall l a (fun i => (g i).act (y i)) := by
  have hm := (h.tame_encode hg 1).moderate.congr h.center_eq
  simp only [Gr.act_apply] at hm ⊢
  exact h.tall.transform (Eventually.of_forall fun i => (g i).isRot_Q h.hd)
    hg.lengthU hg.sigmaU hm

lemma den_center :
    ModUnit l a (fun i => cayleyDen (readRot (y i) ((g i).act (y i)))) := by
  refine unit_eq hg.denU ?_
  filter_upwards [h.ready hg (tinyRefl _), h.center_eq (g := g)] with i hi he
  rw [← he]
  exact congrArg cayleyDen (hi.1.readRot_makeY hi.2 _).symm

lemma den_near {z : α → Rows}
    (hz : Tiny l a (fun i => z i - (g i).act (y i))) :
    ModUnit l a (fun i => cayleyDen (readRot (y i) (z i))) := by
  have t := h.tall_act hg
  have hD : Smooth l a (fun i => (g i).act (y i))
      (fun i => cayleyDen (readRot (y i.1) i.2)) :=
    (Smooth.arithmetic l a _).okReadDen h.hd (Smooth.rows.mp (Smooth.const h.tall.mod))
      (Smooth.rows.mp (Smooth.ident t.mod)) h.tall t
  exact unit_near (h.den_center hg) ((hD.tame 1).tiny hz)

lemma smooth_decode {z : α → Rows}
    (hz : Tiny l a (fun i => z i - (g i).act (y i))) :
    Smooth l a z (fun i => decode (y i.1) i.2) := by
  have t := (h.tall_act hg).near hz
  exact Smooth.coord.mpr <| (Smooth.arithmetic l a z).okDecode h.hd
    (Smooth.rows.mp (Smooth.const h.tall.mod))
    (Smooth.rows.mp (Smooth.ident t.mod)) h.tall t (h.den_near hg hz)

lemma tame_decode (k : ℕ) :
    Tame k l a (fun i => (g i).act (y i)) (fun i => decode (y i)) :=
  (h.smooth_decode hg (tinyRefl _)).tame k

end Fit

/-! ### Finishing by local inversion -/

lemma other_side {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : α → E → F} {g : α → F → E} {x : α → E} {y z : α → F}
    (hf : Tame 2 l a x f) (hg : Tame 1 l a y g)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (hy : ∀ᶠ i in l, f i (x i) = y i)
    (hz : Tiny l a (fun i => z i - y i))
    (h : ∀ᶠ p in micro l a x, g p.1 (f p.1 p.2) = p.2) :
    ∀ᶠ i in l, f i (g i (z i)) = z i := by
  have h0 : Tiny l a (fun i => f i (x i) - y i) :=
    Tiny.zero.congr (hy.mono fun _ hi => (sub_eq_zero.mpr hi).symm)
  exact (hz.trans h0.symm).along_micro.eventually
    (hf.right_inv_of_left_inv (hg.move h0) hd h)

/-- Shape chart and its inverse, at a reference satisfying the pivot
criterion, about any group element in the box. -/
public lemma Fit.patch (h : Fit l a y) (hg : ∀ᶠ i in l, g i ∈ Gr.box d) :
    Patch l a y g := by
  have r := room_box (a := a) hg
  refine {
    encode_center := h.center_eq
    tame_encode := h.tame_encode r
    tame_decode := h.tame_decode r
    ready := fun hx => h.ready r hx
    analytic_encode := fun hx => (h.smooth_encode r hx).cd.mono fun _ hi => hi.analyticAt
    analytic_decode := fun hz => (h.smooth_decode r hz).cd.mono fun _ hi => hi.analyticAt
    encode_decode := ?_ }
  intro z hz
  refine other_side (h.tame_encode r 2) (h.tame_decode r 1)
    (finrank_coord h.hp h.hd) h.center_eq hz ?_
  have hp := micro_fst (l := l) (a := a) (x := fun i => center p (g i))
  exact ((h.reindex hp).ready (room_box (hp.eventually hg)) tiny_micro).mono
    fun _ hi => decode_encode hi.1 hi.2

/-!
## Computing in shape coordinates (Paper I)

Given a reference cheaply available and fitting the pivot criterion,
we can cheaply encode and decode with it, at arguments near a group
reference. The encoding also supports measurements in the absence
of the absolute frame and scale, as needed for local prediction using
the processors.
-/

open NC

variable {κ : Type} {S : Late κ α}

open scoped FastNormed FastBox FastBoxCLM FastCoord

section
variable (ha : Subscale S.l a S.L)

def D : Arithmetic S.l a id where
  ok := Cheap S
  zero := .zero
  one := .one
  add := .add
  sub := .sub
  mul := .mul
  inv hx hu := hx.inv (by growth [hu.scale ha])
  sqrt hx _ := hx.sqrt

lemma cheap_vec {ι : Type} [Fintype ι] {v : α → EuclideanSpace ℝ ι} :
    Cheap S v ↔ (D ha).vec v :=
  ⟨fun h j => h.ofLp_pi.apply j, fun h => (Cheap.pi h).toLp_pi⟩

lemma cheap_mat {R : α → V d →L[ℝ] V d} (h : (D ha).mat R) :
    Cheap S R :=
  .clm fun _ hb => (cheap_vec ha).mpr ((D ha).app h ((cheap_vec ha).mp hb))

lemma cheap_rows : Cheap S y ↔ (D ha).rows y := by
  simp only [Arithmetic.rows, ← cheap_vec]
  exact ⟨fun h j => ⟨(h.apply j).fst, (h.apply j).snd⟩, fun h => .pi fun j =>
    (h j).1.pair (h j).2⟩

lemma cheap_gr : Cheap S g ↔ (D ha).gr g := by
  rw [Arithmetic.gr, ← cheap_vec]
  exact ⟨fun h => ⟨h.fst, h.snd.fst, h.snd.snd⟩, fun h => h.1.pair (Cheap.pair h.2.1 h.2.2)⟩

lemma cheap_coord {x : α → GaugeCoord p d} :
    Cheap S x ↔ (D ha).coord x := by
  rw [Arithmetic.coord, ← cheap_vec, ← cheap_gr, ← cheap_vec]
  exact ⟨fun h => ⟨h.fst, h.snd.fst, h.snd.snd⟩, fun h => h.1.pair (h.2.1.pair h.2.2)⟩

include ha in
lemma cheap_look {z : α → Y (Fin p) d} (hd : d = 2 ∨ d = 3)
    (hy : Cheap S y) (hz : Cheap S z)
    (ty : Tall S.l a y) (tz : Tall S.l a z) :
    Cheap S (fun i => look (y i) (z i)) := by
  obtain ⟨h, h₁, h₂, hξ⟩ := (D ha).okLook hd ((cheap_rows ha).mp hy) ((cheap_rows ha).mp hz)
    ty tz
  exact (cheap_mat ha h).pair (.pair h₁ (.pair h₂ ((cheap_vec ha).mpr hξ)))

end

namespace Fit

variable (h : Fit S.l a y) (hg : ∀ᶠ i in S.l, g i ∈ Gr.box d)
    (ha : Subscale S.l a S.L) (hy : Cheap S y)
include h hg ha hy

public lemma cheap_encode {x : α → GaugeCoord p d}
    (hx : Cheap S x) (hx' : Tiny S.l a (fun i => x i - center p (g i))) :
    Cheap S (fun i => encode (y i) (x i)) := by
  exact (cheap_rows ha).mpr ((D ha).okEncode ((cheap_rows ha).mp hy)
    ((cheap_coord ha).mp hx) h (room_box hg) hx')

public lemma cheap_decode {z : α → Y (Fin p) d}
    (hz : Cheap S z) (hz' : Tiny S.l a (fun i => z i - (g i).act (y i))) :
    Cheap S (fun i => decode (y i) (z i)) := by
  have rg : Room S.l a g := room_box hg
  exact (cheap_coord ha).mpr ((D ha).okDecode h.hd ((cheap_rows ha).mp hy)
    ((cheap_rows ha).mp hz) h.tall ((h.tall_act rg).near hz') (h.den_near rg hz'))

/-- Recovery when the encoded rows were measured up to rotation and a
similarity (or even two scale factors). -/
public lemma recover {x : α → GaugeCoord p d}
    (hx : Tiny S.l a (fun i => x i - center p (g i)))
    {R : α → V d →L[ℝ] V d} {l s : α → ℝ}
    (hv : ∀ᶠ i in S.l, IsRot (R i) ∧ 0 < l i ∧ 0 < s i)
    (hl : ModUnit S.l S.L l) (hs : ModUnit S.l S.L s)
    (hz : Cheap S (fun i => Y.act (R i) (Y.scale (l i) (s i) (encode (y i) (x i))))) :
    Cheap S (fun i => R i * (x i).2.1.Q) ∧
    Cheap S (fun i => s i * (x i).2.1.sigma) ∧
    Cheap S (fun i => ((s i) ^ (2 : ℕ) * l i) * (x i).2.1.zeta) ∧
    Cheap S (fun i => (x i).2.2) := by
  have hp := h.patch hg
  have he : Tiny S.l a (fun i => encode (y i) (x i) - (g i).act (y i)) :=
    ((hp.tame_encode 1).tiny hx).congr (hp.encode_center.mono fun _ e => congrArg (_ - ·) e)
  have te := ((h.tall_act (room_box hg)).near he).scale ha
  have tz := te.transform (hv.mono fun _ v => v.1) hl hs
    (late_moderate_iff.mp hz.moderate)
  have hh := cheap_look (.refl ..) h.hd hy hz (h.tall.scale ha) tz
  have r := hh.congr (((hp.ready hx).and hv).mono fun i e =>
    look_encode e.1.1 e.1.2 e.2.1 e.2.2.1 e.2.2.2.ne')
  exact ⟨r.fst, r.snd.fst, r.snd.snd.fst, r.snd.snd.snd⟩

end Fit
end OAI.MathematicalPhysics.NewtonianGravity.One.Gauge
