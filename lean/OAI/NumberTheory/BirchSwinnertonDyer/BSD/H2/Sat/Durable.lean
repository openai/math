module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Stab.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Spin

/-!
# Durable anchors

Two strengthened tests on anchor data with respect to an additional
register Z. They will let us retain anchors through the independent
spectator construction. Both tests amount to metric inequalities built
from states at a site by finite operations (including interpolation).
Thus they'll persist in ultralimits.

We show both whenever Z too realizes a label (up to isomorphism).

* A left-hand window for the coil displacement estimate EA: test
  the value shear on the right part leaving Z alone.
* A bounce estimate on the cylinder line in a label register joint with Z.
  Two interpolations toward opposite ends of that line would cancel if it
  were splitting. We bound the error in that identity in terms of the
  independence gap. The bound uses a second copy of Z, so the splitting of
  the joint label's actual anchor line can be applied.

Also the converse bounce criterion for splitting a line.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT

open CategoryTheory MonoidalCategory
open P2.Count (Scale)

namespace Sat

open Set _root_.Filter Filter Topology
open Device Stab Functor.LaxMonoidal Functor.Monoidal

/-! ### Bounce -/

section
variable {W : Type*} [MetricSpace W] [CAT0 W] [Zero W]

def arc (q t : ℝ) (a : ℝ → W) (x : W) : W :=
  mix q (mix q x (a (-t))) (a ((1-q)*t))

def echo (q t : ℝ) (a : ℝ → W) (x : W) : ℝ :=
  dist (arc q t a x) (arc q t (fun _ => 0) x)

def Bounces (a : ℝ → W) : Prop :=
  ∀ (q : ℝ), q ∈ Icc 0 1 → ∀ t x, echo q t a x = 0

variable (q t : ℝ)

omit [Zero W] in
lemma dist_arc (a : ℝ → W) (x y : W) : dist (arc q t a x) (arc q t a y) ≤ dist x y :=
  (dist_mix_left_change ..).trans (dist_mix_left_change ..)

lemma echo_le_of_zero (a : ℝ → W) (x y : W) (h : echo q t a y = 0) :
    echo q t a x ≤ 2 * dist x y := by
  rw [echo, dist_eq_zero] at h
  refine (dist_triangle _ (arc q t a y) _).trans ?_
  rw [two_mul]
  apply add_le_add (dist_arc ..)
  rw [h, dist_comm]
  exact dist_arc ..

lemma bounces (S : Splitter W) : Bounces (fun t => S.shift t 0) := by
  intro q hq t x
  rw [echo, dist_eq_zero]
  unfold arc
  nth_rw 1 [← S.shift_zero x]
  rw [S.mix_shift hq, S.mix_shift hq, show (1-q)*((1-q)*0+q*(-t))+q*((1-q)*t) = 0 by ring,
    S.shift_zero]

variable [CompleteSpace W]


lemma Bounces.split {a : ℝ → W} (b : Bounces a) {r : ℝ}
    (ha : a 0 = 0) (line : ∀ t u, dist (a t) (a u) = |t-u| * r) :
    ∃ S : Splitter W, ∀ t, S.shift t 0 = a t := by
  have f : Ray a r := fun _ _ _ _ => line ..
  have g : Ray (fun t => a (-t)) r := by
    intro s t _ _
    rw [line, neg_sub_neg, abs_sub_comm]
  have inv (x : W) (s : ℝ) (hs : 0 ≤ s) :
      f.dir.flow (g.dir.flow x s) s = x := by
    let y := g.dir.flow x s
    have h₁ : Tendsto (fun t => mix (s/t) x (a (-t))) atTop (𝓝 y) :=
      g.approx.project x hs
    have h₂ : Tendsto (fun t => mix (s/t) y (a t)) atTop (𝓝 (f.dir.flow y s)) :=
      f.approx.project y hs
    have hc : Continuous (fun q => mix q (mix q x 0) 0) := by fun_prop
    have hq : Tendsto (fun t => s/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h₃ : Tendsto (fun t => mix (s/t) (mix (s/t) x 0) 0) atTop (𝓝 x) := by
      simpa [Function.comp_def] using (hc.tendsto 0).comp hq
    apply dist_le_zero.mp
    rw [← show dist y y + 0*(|s| * r) = 0 by simp]
    apply le_of_tendsto_of_tendsto (h₂.dist h₃)
      ((tendsto_const_nhds.dist h₁).add (hq.mul_const _))
    filter_upwards [eventually_gt_atTop s] with t ht
    have e := b _ (in_div hs ht.le) t x
    rw [echo, dist_eq_zero, arc, arc] at e
    rw [← e]
    refine (dist_triangle _ (mix (s/t) (mix (s/t) x (a (-t))) (a t)) _).trans ?_
    apply add_le_add (dist_mix_left_change ..)
    refine (dist_mix_right_le (in_div hs ht.le) ..).trans_eq ?_
    rw [line, show t-(1-s/t)*t = s by rw [sub_mul, div_mul_cancel₀ _ (hs.trans_lt ht).ne']; ring]
  refine ⟨.ofInverse _ _ inv, fun t => ?_⟩
  rcases le_total 0 t with ht | ht
  · rw [Splitter.ofInverse_shift _ _ _ _ ht, ← ha]
    exact f.dir_flow ht
  · rw [← neg_neg t, Splitter.ofInverse_shift_neg _ _ _ _ (neg_nonneg.mpr ht)]
    simpa [ha] using g.dir_flow (neg_nonneg.mpr ht)

end

variable {P : Places} {G : Rig} {σ : Scale}

/-! ### A fresh copy -/

section
variable {U : Raw G} [U.Geo] {A B Z : G}

lemma echo_act (q t : ℝ) (a : ℝ → U.pt A) (x : U.pt A) (e : A ≅ B) :
    echo q t (fun s => e ◃ a s) (e ◃ x) = echo q t a x := by
  unfold echo arc
  rw [← U.act_zero e, ← Raw.act_mix, ← Raw.act_mix, ← Raw.act_mix, ← Raw.act_mix, dist_act]

lemma bounces_of_act (a : ℝ → U.pt A) (e : A ≅ B)
    (h : Bounces (fun s => e ◃ a s)) : Bounces a := by
  intro q hq t x
  rw [← echo_act _ _ _ _ e]
  exact h _ hq t _

lemma echo_ten (q t : ℝ) (a : ℝ → U.pt A) (b : ℝ → U.pt B)
    (x : U.pt A) (y : U.pt B) (h : echo q t b y = 0) :
    echo q t (fun s => a s ⊗ₛ b s) (x ⊗ₛ y) = echo q t a x := by
  unfold echo arc at *
  rw [dist_eq_zero] at h
  rw [← U.ten_zero_zero A B, ← Raw.ten_mix, ← Raw.ten_mix,
    ← Raw.ten_mix, ← Raw.ten_mix, h, dist_ten_right]

lemma echo_cyl (q t : ℝ) (a : ℝ → U.pt A) (x : U.pt A) (B : G) :
    echo q t (fun s => a s ⊗ₛ (0 : U.pt B)) (x ⊗ₛ 0) = echo q t a x :=
  echo_ten q t a (fun _ => 0) x _ (dist_self _)

/-- The independence gap in the spectator register. -/
def gap (x : U.pt (A ⊗ Z)) : ℝ :=
  dist (slots A (β_ Z Z) ◃ (x ⊗ₛ 0)) (x ⊗ₛ 0)

/-- Bound the bounce error with a second spectator slot. -/
lemma echo_le (a : ℝ → U.pt A) (b : ℝ → U.pt Z)
    (hb : Bounces b) (hab : Bounces (fun s => a s ⊗ₛ b s))
    {q : ℝ} (hq : q ∈ Icc 0 1) (t : ℝ) (x : U.pt (A ⊗ Z)) :
    echo q t (fun s => a s ⊗ₛ 0) x ≤ 2 * gap x := by
  rw [← echo_ten _ _ _ b x 0 (hb _ hq t 0), ← echo_act _ _ _ _ (slots _ (β_ Z Z))]
  have e (s) : slots _ (β_ Z Z) ◃ ((a s ⊗ₛ 0) ⊗ₛ b s) = (a s ⊗ₛ b s) ⊗ₛ 0 := by
    simp [slots]
  simp only [e]
  exact echo_le_of_zero _ _ _ _ (x ⊗ₛ 0) ((echo_cyl ..).trans (hab _ hq t x))

end

/-! ### A left window -/

variable {A B C D : Label σ} {U : Raw G} {Z W : G}

section
variable (F : Assignment G σ)

def frame (x : U.pt (Z ⊗ F.F.obj A)) (y : F.point U B) :
    U.pt (Z ⊗ F.F.obj (A ⊗ B)) :=
  (Z ◁ᵢ μIso F.F A B) ◃ α_ _ _ _ ◃ (x ⊗ₛ y)

def drift (x : U.pt (Z ⊗ F.F.obj A)) (f : Label.Map A B) (y : F.point U B) : ℝ :=
  dist ((Z ◁ᵢ F.F.mapIso (Label.S f)) ◃ frame F x y) (frame F x y)

lemma drift_cyl (x : F.point U A) (f : Label.Map A B) (y : F.point U B) (Z : G) :
    drift F ((0 : U.pt Z) ⊗ₛ x) f y =
      displacement (X := F.dev U) x f y := by
  simp only [drift, frame, act_assoc, act_whiskerLeft, dist_ten_left]
  rfl

lemma frame_act (x : U.pt (Z ⊗ F.F.obj A)) (y : F.point U B) (e : Z ≅ W) :
    frame F ((e ▷ᵢ _) ◃ x) y = (e ▷ᵢ _) ◃ frame F x y := by
  unfold frame
  rw [← act_whiskerRight]
  simp only [← act_trans]
  apply act_congr
  simp
  rw [associator_naturality_left_assoc, whisker_exchange]

lemma drift_act (x : U.pt (Z ⊗ F.F.obj A)) (f : Label.Map A B) (y : F.point U B)
    (e : Z ≅ W) : drift F ((e ▷ᵢ _) ◃ x) f y = drift F x f y := by
  unfold drift
  rw [frame_act, ← dist_act _ (e ▷ᵢ _) _ (frame F x y)]
  congr 1
  rw [← act_trans, ← act_trans]
  exact act_congr (whisker_exchange _ _).symm _

lemma frame_assoc (x : U.pt (F.F.obj D ⊗ F.F.obj A)) (y : F.point U B) :
    μIso F.F D (A ⊗ B) ◃ frame F x y =
      F.act (α_ _ _ _) (F.ten (μIso F.F D A ◃ x) y) := by
  unfold frame Assignment.ten Assignment.act
  rw [← act_whiskerRight]
  simp only [← act_trans, Iso.trans_assoc]
  exact act_congr (associativity ..).symm _

lemma shear_assoc (D : Label σ) (f : Label.Map A B) :
    α_ D A B ≪≫ (D ◁ᵢ Label.S f) =
      Label.S (A := D ⊗ A) (B := B) (fun n p => f n p.2) ≪≫ α_ D A B := by
  ext
  rfl

lemma act_slide (e : B ≅ C) (x : U.pt (F.F.obj D ⊗ F.F.obj B)) :
    μIso F.F D C ◃ (_ ◁ᵢ F.F.mapIso e) ◃ x =
      F.act (D ◁ᵢ e) (μIso F.F D B ◃ x) := by
  unfold Assignment.act
  rw [← act_trans, ← act_trans]
  exact act_congr (μ_natural_right ..) _

/-- If the extra register is assigned too, this is an ordinary shear
displacement test in the enlarged label. -/
lemma drift_assigned (x : U.pt (F.F.obj D ⊗ F.F.obj A))
    (f : Label.Map A B) (y : F.point U B) :
    drift F x f y =
      displacement (X := F.dev U) (A := D ⊗ A) (B := B) (U.act (μIso F.F D A) x)
        (fun n p => f n p.2) y := by
  unfold drift
  rw [← dist_act _ (μIso F.F D (A ⊗ B)), act_slide, frame_assoc,
    ← F.act_trans, shear_assoc, F.act_trans, F.dist_act]
  rfl

end

/-! ### The two durability tests -/

structure Durable (F : Assignment G σ) (U : Raw G) [U.Geo]
    (c : ℝ → ∀ A, F.point U A) (Z : G) : Prop where
  echo_le {A : Label σ} {q : ℝ} (hq : q ∈ Icc 0 1) (t : ℝ) (x : U.pt (F.F.obj A ⊗ Z)) :
    echo q t (fun s => c s A ⊗ₛ 0) x ≤ 2 * gap x
  ea {A B C : Label σ} (t : ℝ) (f : Label.Map A B) (g : Label.Map B C)
      (x : U.pt (Z ⊗ F.F.obj A)) :
    drift F (A := A) x (fun n => g n ∘ f n) (c t C) ≤ 4 * drift F x f (c t B)

variable (X : Anchored P G σ) (j : Option P)

abbrev Hard (Z : G) :=
  Durable X.toAssignment (X.site j) (X.c j) Z

lemma anchor_bounces (A : Label σ) : Bounces (fun s => X.c j s A) := by
  simpa only [X.spin_zero] using bounces (X.spin j A)

theorem hard (e : Z ≅ X.F.obj D) : Hard X j Z where
  echo_le {A _} hq t x := by
    let b (s : ℝ) := e.symm ◃ X.c j s D
    apply Sat.echo_le (b := b) _ _ _ hq t x
    · apply bounces_of_act _ e
      simpa only [b, act_symm_act] using anchor_bounces X j D
    · let r := (X.F.obj A ◁ᵢ e) ≪≫ μIso X.F A D
      have hr (s : ℝ) : r ◃ (X.c j s A ⊗ₛ b s) = X.c j s (A ⊗ D) := by
        dsimp only [r, b]
        rw [act_trans, act_whiskerLeft, act_symm_act]
        exact X.ten_c j (mem_univ s) A D
      apply bounces_of_act _ r
      simp only [hr]
      exact anchor_bounces X j _
  ea {A _ _} t f g x := by
    rw [← drift_act _ _ _ _ e, ← drift_act _ _ f _ e, drift_assigned, drift_assigned]
    exact (X.coil j).ea t trivial (A := D ⊗ A) (fun n p => f n p.2) g _

end Sat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
