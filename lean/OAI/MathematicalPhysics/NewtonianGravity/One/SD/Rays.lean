module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Launch
public import OAI.MathematicalPhysics.NewtonianGravity.One.UTrop

/-!
# Transverse speeds at a cut (Paper I, SD.1)

We are starting a flight at an early (well-aligned) cut. The four
cross edges point from a sibling to an outsider. Each has a root
displacement and an actual relative velocity: think of a ray of
free motion starting at the root data. In `Ray` we define
longitudinal (`l`) and transverse (`p`, speed `w`) components,
and the kick and lever arm used to predict an angular momentum
transfer. Its predicted result has magnitude `Z`.

Here we define the inequalities we'll require on the ray data,
and get a suitable stopping distance. Notably:
* At most **two** edges can have w as small as the reciprocal
  of the stopping distance.
* If the product of two transverse speeds is small, Z (in either
  order, as applicable) dominates a certain error scale.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.SD
section
open Ul

abbrev E [World] := Ul (V 3)

/-- Ambient gauge and length scale. In this whole section (SD) the
gauge contains log L but doesn't contain L. -/
class Scale [World] where
  g : Gauge K
  L : K
  pos : 0 < L
  large : g.LT 1 L
  log_le : g.LE (log L) 1

open Scale

scoped infix:50 " ≼ " => Gauge.LE g
scoped infix:50 " ≺ " => Gauge.LT g
scoped infix:50 " ≍* " => Gauge.Eqv g

/-- Adjacent edges are distinct and have one endpoint in common. -/
def Adj (i j : Edge) : Prop :=
  i.src = j.src ∧ i.dst ≠ j.dst ∨ i.src ≠ j.src ∧ i.dst = j.dst

lemma Adj.ne {i j : Edge} (h : Adj i j) : i ≠ j := by
  rintro rfl
  exact h.elim (fun h => h.2 rfl) (fun h => h.1 rfl)

lemma Adj.symm {i j : Edge} (h : Adj i j) : Adj j i :=
  h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.1.symm, h.2.symm⟩)

/-- Any three edges form a tree. -/
structure Tree (i j k : Edge) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

/-! ## Cross product in space -/

variable [World]

@[ultra] def cross (x y : E) : E := uwedge x y

scoped infix:70 " ×ₚ " => cross

@[scoped trop_rule] lemma un_cross (x y : E) :
    Trop.Rule (un (x ×ₚ y)) (un (x ×ₚ y) ≤ un x * un y) :=
  un_uwedge_le ..

lemma triple (x y z : E) :
    (x ×ₚ y) ×ₚ z = inn x z • y - inn y z • x := by
  transfer
  exact wedge_wedge ..

lemma cycle (x y z : E) :
    inn x (y ×ₚ z) = inn y (z ×ₚ x) := by
  transfer
  exact inner_wedge_cycle ..

lemma inn_cross (x y : E) :
    inn x (x ×ₚ y) = 0 := by
  transfer
  exact inner_wedge_left ..

lemma un_cross_of_orth {x y : E} (hx : un x = 1) (h : inn x y = 0) :
    un (x ×ₚ y) = un y := by
  have e := un_uwedge_sq x y
  rw [hx, h, one_pow, one_mul, sq (0 : K), mul_zero, sub_zero] at e
  exact (sq_eq_sq₀ (un_nonneg _) (un_nonneg _)).mp e

@[ultra] def dir (x : E) := (un x)⁻¹ • x

lemma un_dir {x : E} (hx : 0 < un x) : un (dir x) = 1 := by
  rw [dir, un_smul, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']

lemma smul_dir (x : E) : un x • dir x = x := by
  by_cases hx : x = 0
  · rw [hx, un_zero, zero_smul]
  exact smul_inv_smul₀ (un_eq_zero.not.mpr hx) x

/-! ## Ray data -/

structure Ray where
  x : E
  v : E

namespace Ray
variable (a b : Ray)

/- Root length, direction, longitudinal and transverse velocity,
angular momentum normalized by reduced mass and root length,
and transverse speed. -/
def r := un a.x
def n := dir a.x
def l := inn a.n a.v
def p := a.v - a.l • a.n
def J := a.n ×ₚ a.v
def w := un a.J

/-!
For an incoming ray a and adjacent ray b:

* `kick` on a contributes to velocity on b, with some coefficient c.
* `lever` predicts longitudinal displacement on b when a's longitudinal
  component vanishes, in units of b's root length.
* Thus `Z`, predicting the size of the normalized angular momentum
  on b after this deflection.
-/

def kick := (2 / (a.r * a.w^2)) • a.p

def ratio := b.l / a.l

def lever := 1 - a.r / b.r * a.ratio b

def Z (c : K) := un (b.n ×ₚ (b.v + (c * a.lever b) • a.kick))

lemma Z_plain : a.Z b 0 = b.w := by
  rw [Z, zero_mul, zero_smul, add_zero]; rfl

lemma smul_n : a.r • a.n = a.x := smul_dir _

lemma w_nonneg : 0 ≤ a.w := un_nonneg _

lemma r_nonneg : 0 ≤ a.r := un_nonneg _

lemma un_J : un a.J = a.w := rfl

lemma un_x : un a.x = a.r := rfl

lemma J_eq : a.J = a.n ×ₚ a.p := by
  unfold J p
  uvector [@wedge_swap 3]

variable (hr : 0 < a.r)
include hr

lemma un_n : un a.n = 1 := un_dir hr

lemma inn_n : inn a.n a.n = 1 := by
  rw [inn_self, a.un_n hr, one_pow]

lemma inn_n_p : inn a.n a.p = 0 := by
  unfold p l
  uvector [a.inn_n hr]

lemma un_p : un a.p = a.w := by
  rw [w, J_eq, un_cross_of_orth (a.un_n hr) (a.inn_n_p hr)]

lemma cross_J : a.n ×ₚ a.J = -a.p := by
  unfold J p l
  uvector [a.inn_n hr, triple a.n a.v a.n, @wedge_swap 3]

variable [Scale]

lemma w_le : a.w ≼ un a.v := by
  unfold w J
  trop [a.un_n hr]

end Ray

/-! ## Tests and stopping distance -/

variable [Scale]

/-- Width tests on the rays. Here e will be the inverse of our cut
time; equivalently for the tests, of the shortest cross root length.
Use coefficient zero (uncorrected width test); when i has substantial
longitudinal velocity, also test the predicted width with a finite
list of impulse coefficients. The choice of θ will give a pair of
estimates; cf. the two estimates at the end of SD. -/
def Tests (R : Edge → Ray) (e : K) (coef : Vertex → K) : Prop :=
  ∀ ⦃i j k⦄, Tree i j k → ∀ b : Option Vertex,
    (b.elim 0 coef ≠ 0 → (R i).w ≠ 0 ∧ 1 ≼ (R i).l) →
    ∀ θ, e^2 ≺ (R θ).w * (R i).w * (R k).w * (R i).Z (R j) (b.elim 0 coef)

lemma Tests.basic {R : Edge → Ray} {e : K} {coef : Vertex → K}
    (h : Tests R e coef) {i j k} (t : Tree i j k) :
    e^2 ≺ (R i).w^2 * (R j).w * (R k).w := by
  rw [sq (R i).w, mul_right_comm _ (R j).w, ← (R i).Z_plain (R j)]
  exact h t none (fun h => (h rfl).elim) i

/-- The distance D can serve as our stopping threshold. -/
structure Certificate (R : Edge → Ray) (e : K) (coef : Vertex → K) (D : K) : Prop where
  pos : 0 < D
  large : 1 ≺ D
  wide (i) : D * e ≺ (R i).w
  third {i j k} (ht : Tree i j k)
    (hi : (R i).w ≼ D⁻¹) (hj : (R j).w ≼ D⁻¹) :
    D⁻¹ ≺ (R k).w
  gap {i j} (ne : i ≠ j) (b : Vertex)
    (hl : 1 ≼ (R i).l) (hw : (R i).w * (R j).w ≼ e) :
    D * (e * (1 + e / (R i).w^2)) ≺ (R i).Z (R j) (coef b)

open Filter

/-- Choosing D just above x: any finite family of strict bounds is preserved. -/
private lemma inflate {x a b : K} (hx : 0 < x) (h : x * a ≺ b) :
    ∀ᶠ D : {y : K // 0 < y ∧ x ≺ y} in atBot, D.val * a ≺ b := by
  let t := L⁻¹ + |x * a / b|
  let z := x / sqrt t
  have hz : 0 < z ∧ x ≺ z := by utrop [hx, h, pos, large]
  have keep : z * a ≺ b := by utrop [hx, h, pos, large]
  let cut : {y : K // 0 < y ∧ x ≺ y} := ⟨z, hz⟩
  refine (eventually_le_atBot cut).mono fun D (hd : D.val ≤ z) => ?_
  trop [D.property, hd, keep]

private def max3 (x y z : K) := max x (max y z)

omit [Scale] in
private lemma thirdWidth (w : Edge → K) :
    ∃ u, (∃ i j k, Tree i j k ∧ u = max3 (w i) (w j) (w k)) ∧
      ∀ i j k, Tree i j k → u ≤ max3 (w i) (w j) (w k) := by
  let T := {t : Edge × Edge × Edge // Tree t.1 t.2.1 t.2.2}
  have t : Nonempty T := ⟨⟨((false, false), (false, true), (true, true)), by constructor <;> decide⟩⟩
  obtain ⟨t', h⟩ := Finite.exists_min fun t : T => max3 (w t.val.1) (w t.val.2.1) (w t.val.2.2)
  exact ⟨_, ⟨_, _, _, t'.property, rfl⟩, fun i j k h' => h ⟨(i, j, k), h'⟩⟩

omit [World] [Scale] in
private lemma two_of_three {P : Edge → Prop}
    (h : ∃ a b c, Tree a b c ∧ P a ∧ P b ∧ P c) (i : Edge) :
    ∃ j k, Tree i j k ∧ P j ∧ P k := by
  obtain ⟨a, b, c, h, ha, hb, hc⟩ := h
  by_cases e : i = a
  · exact e ▸ ⟨_, _, h, hb, hc⟩
  by_cases f : i = b
  · exact f ▸ ⟨a, c, ⟨h.ij.symm, h.jk, h.ik⟩, ha, hc⟩
  exact ⟨a, b, ⟨e, f, h.ij⟩, ha, hb⟩

/-- Pick D a little larger (on gauge scale) than 1/(third smallest w).
Then D·e still lies below every w. For the gap bound we will use
`Tests` with θ = i and θ = j. Indeed they imply (taking k
among the three narrowest edges)

* e² ≺ w_i² · u · Z
* e² ≺ w_j w_i · u · Z

where u is the third width. Thus when w_i w_j ≼ e we dominate both
terms of the gap error for D = 1/u; then almost the same works taking
D just a little larger. -/
lemma Tests.certificate {R : Edge → Ray} {e : K} {coef : Vertex → K}
    (h : Tests R e coef) (hw : ∀ i, (R i).w ≼ 1) :
    ∃ D, Certificate R e coef D := by
  obtain ⟨u, ⟨i, j, k, t, hu⟩, u_min⟩ := thirdWidth fun i => (R i).w
  unfold max3 at hu u_min
  have up : 0 < u := by trop [hu, (R i).w_nonneg, (h.basic t).ne_zero]
  have bounded : u ≼ 1 := by trop [hu, hw i, hw j, hw k]
  have three : ∃ i j k, Tree i j k ∧ (R i).w ≼ u ∧ (R j).w ≼ u ∧ (R k).w ≼ u := by
    refine ⟨_, _, _, t, ?_⟩
    trop [hu, (R i).w_nonneg, (R j).w_nonneg, (R k).w_nonneg]
  clear i j k t hu
  -- Basic margin
  have wide (i) : u⁻¹ * e ≺ (R i).w := by
    obtain ⟨j, k, t, hj, hk⟩ := two_of_three three i
    trop [h.basic t, hj, hk, up]
  -- Now choose D barely above the critical scale.
  let I := {D : K // 0 < D ∧ u⁻¹ ≺ D}
  have : Nonempty I := ⟨⟨L / u, by trop [up, pos, large]⟩⟩
  have w : ∀ᶠ D : I in atBot, ∀ i, D.val * e ≺ (R i).w :=
    eventually_all.mpr fun i => inflate (inv_pos.mpr up) (wide i)
  have gap : ∀ᶠ D : I in atBot, ∀ i j, i ≠ j → ∀ b, 1 ≼ (R i).l → (R i).w * (R j).w ≼ e →
      D.val * (e * (1 + e / (R i).w^2)) ≺ (R i).Z (R j) (coef b) := by
    simp only [eventually_all]
    intro i j hne b hl hw
    obtain ⟨k, t, hk⟩ : ∃ k, Tree i j k ∧ (R k).w ≼ u := by
      obtain ⟨a, b, t, ha, hb⟩ := two_of_three three i
      by_cases e : j = a
      · subst a; exact ⟨_, t, hb⟩
      exact ⟨_, ⟨hne, t.ij, e⟩, ha⟩
    apply inflate (inv_pos.mpr up)
    have lower := h t (some b) (fun _ => ⟨(wide i).ne_zero, hl⟩)
    rw [Option.elim_some] at lower
    trop [up, hw, hk, lower i, lower j]
  obtain ⟨⟨D, pos, large⟩, hw, hg⟩ := (w.and gap).exists
  refine ⟨D, pos, by trop [up, bounded, large], hw, ?_, hg _ _⟩
  intro i j k t hi hj
  trop [u_min i j k t, hi, hj, up, large]

end

/-! ## Ray data at a launch -/

open scoped Gauge
open Set Ul Scale
open Site (A B C D)

section
variable [World] {ι : Type} {m : Mass ι} (s : Sites m Bool)

abbrev Config3 (ι : Type) := Ul (Config ι 3)

/-- Coefficient in a prediction, indexed by the site supplying force.
With our cross-edge orientations the coefficient is always negative. -/
def coef (i : Vertex) := -std (s.wt i)

def ray (q v : Config3 ι) (i : Edge) : Ray where
  x := (s.uretro q v).at i.2
  v := disp s v i

end

section
variable [World] {ι : Type} {m : Mass ι} {s : Sites m Bool}

lemma uredge_eq (x : Config3 Bool) (i : Edge) :
    Sites.uredge i.src i.dst x = x.at i.2 := by
  transfer
  exact sub_zero _

lemma disp_formula (s : Sites m Bool) (q : Config3 ι) (i : Edge) :
    disp s q i = (s.uX q).at i.2 - std (s.coeff i.src) • s.uY q := by
  rw [disp, s.uedge_lift, Sites.uliftEdge, uredge_eq, show s.coeff i.dst = 0 from rfl]
  transfer
  rw [zero_sub, neg_smul, ← sub_eq_add_neg]

variable [Scale] {q v : Config3 ι} {τ H : K}

namespace Launch
variable (h : Launch g L s q v τ H)
include h

lemma upper : τ ≼ L := (h.lower default).trans (h.bound default)

lemma cd : un (s.uedge C D q) ≍* L := h.miss.init h.nonneg

lemma ab : un (s.uY q) ≍* τ := by trop [h.align, h.speed, h.large]

lemma side : ∀ i j, i ≠ j → τ ≼ un (s.uedge i j q) :=
  pairs _ (by intro i j; rw [s.uedge_swap _ i j, un_neg]; exact id)
    h.ab.2 (h.upper.trans h.cd.2) h.lower

lemma clock : s.uclock q v - τ ≼ 1 := by
  unfold Sites.uclock
  have hv := h.speed
  have ha := h.align
  generalize s.uY q = y, s.uY v = z at hv ha ⊢
  have hz : un z ≠ 0 := by trop [hv]
  have e : inn y z / un z ^ 2 - τ =
      inn (y - τ • z) z / un z ^ 2 := by
    uvector [inn_self z, hz]
  rw [e]
  trop [hv, ha]

private lemma clock_align : un (s.uY q - s.uclock q v • s.uY v) ≼ 1 := by
  vtrop [h.align, h.speed, h.clock] via [(s.uclock q v - τ) • s.uY v]

lemma velocity (i) : un (disp s v i) ≼ 1 := by
  utrop <disp, Sites.uedge> [h.vel i.src, h.vel i.dst]

lemma error (i) :
    un (disp s q i - ((ray s q v i).x + τ • disp s v i)) ≼ 1 := by
  have err : un (disp s q i - ((ray s q v i).x + s.uclock q v • disp s v i)) ≼ 1 := by
    change un (s.uedge i.src i.dst q - ((s.uretro q v).at i.2 + _)) ≼ 1
    rw [← uredge_eq _ i, disp, s.retro_eq]
    trop [h.clock_align]
  vtrop [err, h.velocity i, h.clock] via [(s.uclock q v - τ) • disp s v i]

lemma length (i) : (ray s q v i).r ≍₀ un (disp s q i) := by
  utrop <Ray.r> [h.error i, h.early i, h.lower i, h.large]

lemma radius (i) : τ ≼ (ray s q v i).r :=
  (h.lower i).trans ((h.length i).2.mono bot_le)

lemma cut : s.Cut g q v := by
  refine ⟨by trop [h.pos, h.clock, h.large], h.speed, h.clock_align, h.binary, h.vel,
    fun _ _ hn => h.large.trans_le (h.side _ _ hn), ?_⟩
  obtain ⟨i, hi⟩ := h.near
  refine ⟨i.src, i.dst, nofun, ?_⟩
  rw [uredge_eq]
  change (ray s q v i).r ≍* _
  trop [h.length i, hi, h.lower i, h.large, h.clock]

/-- Labeling the shorter and longer root lengths. -/
lemma labels : ∃ a : Bool, un ((s.uretro q v).at a) ≍* τ ∧ un ((s.uretro q v).at (!a)) ≍* L := by
  obtain ⟨⟨sibling, a⟩, hi⟩ := h.near
  let i : Edge := (sibling, a)
  let j : Edge := (sibling, !a)
  have small : un (disp s q i) ≍* τ := ⟨hi, h.lower i⟩
  have cd : un (disp s q i - disp s q j) ≍* L := by
    change un (_ - s.upos i.src q - (_ - s.upos i.src q)) ≍* L
    rw [sub_sub_sub_cancel_right]
    cases a
    · rw [← neg_sub, un_neg]; exact h.cd
    · exact h.cd
  refine ⟨a, (show (ray s q v i).r ≍* τ by trop [small, h.length i]), ?_⟩
  change (ray s q v j).r ≍* L
  trop [small, cd, h.lower j, h.bound j, h.length j]

end Launch

end

end OAI.MathematicalPhysics.NewtonianGravity.One.SD
