module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Wander
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy

/-!
# Preset sheets: the geometry if the brushes are suppressed

Control this approximation (`Address.clean`, the address with
brush doses suppressed) to the short-path frame, at both partial
and full activations. Repeated strokes along one normal combine
additively. Within each stamp this allows tabulation by the
available wide sheets.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Sharp

open Analysis.AsymptoticField Set Matrix GramTriple Loom
open Real (exp)
open scoped FastCol Matrix.Norms.Elementwise Estimates Rules

set_option autoImplicit false

/-!
## Suppressing brush pulses

Very rough polynomial bounds suffice at short-path prices.
Compare one perturbed and one ideal frame. Their next strokes
with one common normal still differ little: the difference of
response vectors can itself be read as a tangent solve in the
second frame, avoiding subtraction at the dual denominator.

From one pulse to the next a common allowance `c` for actual
and cleaned path grows to `c ^ 13`, still affordable for the finite
chain; we carry along a large fixed saving on their difference
(the `δ` of `Twain`, ultimately from smallness of brush doses).
Apply to the pair of frames at the last flag before firing; their
shape difference too has a large saving, which also controls the
difference in elapsed clocks.

This is a geometry proxy, not the frame used to fire actual
signals.
-/

section Smudge
variable [Scale]

variable {Y : Type} [NormedAddCommGroup Y]

/-- Two approximants costing at most c; error small at that scale. -/
structure Twain (δ c : ℝ) (x y : Y) : Prop where
  left : ‖x‖ ≤ c
  right : ‖y‖ ≤ c
  diff : ‖y - x‖ ≤ |δ| * c

variable {δ c : ℝ}

namespace Twain

omit [Scale] in
lemma mono {x y : Y} (h : Twain δ c x y) {d} (e : c ≤ d) : Twain δ d x y :=
  ⟨h.left.trans e, h.right.trans e, h.diff.trans (by gcongr)⟩

omit [Scale] in
lemma refl {x : Y} (h : ‖x‖ ≤ c) : Twain δ c x x :=
  ⟨h, h, by rw [sub_self]; trop [h]⟩

lemma mul {x y z w : AsymptoticMatrix3} {d} (h : Twain δ c x y) (k : Twain δ d z w) :
    Twain δ (c * d) (x * z) (y * w) :=
  ⟨by trop [h.left, k.left], by trop [h.right, k.right], by
    rw [← sub_add_sub_cancel _ (y * z), ← Matrix.mul_sub, ← Matrix.sub_mul]
    trop [h.right, h.diff, k.left, k.diff]⟩

private lemma update {x y k : AsymptoticVector3} {d} (h : Twain δ c x y)
    (hk : ‖k‖ ≤ d) (hc : 1 ≤ c * d) :
    Twain δ (c * d) (1 + vecMulVec x k) (1 + vecMulVec y k) :=
  ⟨by trop [h.left, hk, hc], by trop [h.right, hk, hc], by
    rw [add_sub_add_left_eq_sub, ← sub_vecMulVec]
    trop [h.diff, hk, hc]⟩

variable {s v : Stroke} {t : 𝓡} {g h : AsymptoticVector3}

open Stroke in
private lemma resp_eq (d : (s.F t).det = 1) (e : (v.F t).det = 1)
    (k : v.k = s.k) :
    v.L t *ᵥ h - s.L t *ᵥ g =
      v.L t *ᵥ ((h - g) - (v.G t - s.G t) *ᵥ (s.L t *ᵥ g)) := by
  apply eq_L e
  · rw [dotProduct_sub, L_tan, k, L_tan, sub_self]
  · intro u hu
    rw [mulVec_sub, dotProduct_sub, test_L e hu,
      sub_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_sub,
      test_L d (k ▸ hu), sub_sub_sub_cancel_right]

lemma response (a : Twain δ c (s.F t) (v.F t)) (θ : Twain δ c g h)
    (d : (s.F t).det = 1) (e : (v.F t).det = 1) (k : v.k = s.k)
    (hc : 1 ≤ c) :
    Twain δ (c ^ 11) (s.L t *ᵥ g) (v.L t *ᵥ h) := by
  have l := norm_L d
  have r := norm_L e
  refine ⟨by trop [a.left, l, hc, θ.left], by trop [a.right, r, hc, θ.right], ?_⟩
  rw [resp_eq d e k]
  have tr : Twain δ c (s.F t)ᵀ (v.F t)ᵀ :=
    ⟨by trop [a.left], by trop [a.right], by rw [← transpose_sub, norm_transpose]; exact a.diff⟩
  have dg : Twain δ (c * c) (s.G t) (v.G t) := tr.mul a
  trop [dg.diff, a.left, a.right, l, r, hc, θ.left, θ.diff]

lemma child {U : Set 𝓡} {a : 𝓡} (f : ∀ t ∈ U, Twain δ c (s.F t) (v.F t))
    (θ : Twain δ c g h) (k : v.k = s.k) (hk : ‖s.k‖ ≤ c)
    (d : s.Good U) (e : v.Good U) (n : s.Flash U g) (m : v.Flash U h)
    (ha : a ∈ U) (ht : t ∈ U) (hl : ‖t - a‖ ≤ 1)
    (hc : 1 ≤ c) :
    Twain δ (c ^ 13) (s.child a t) (v.child a t) := by
  have span := d.ord.uIcc_subset ha ht
  have r u (hu : u ∈ uIcc a t) : Twain δ (c ^ 11) (s.n u) (v.n u) := by
    rw [n u (span hu), m u (span hu)]
    exact (f u (span hu)).response θ (d.det u (span hu)) (e.det u (span hu)) k hc
  have l : Twain δ (c ^ 11) (s.l a t) (v.l a t) :=
    have i := d.nreg.ni.mono span
    have j := e.nreg.ni.mono span
    ⟨norm_intervalIntegral_le_short i hl (fun u hu => (r u hu).left),
      norm_intervalIntegral_le_short j hl (fun u hu => (r u hu).right),
      diff_intervalIntegral j i hl (fun u hu => (r u hu).diff)⟩
  rw [Stroke.child, Stroke.child, Stroke.H, Stroke.H, k]
  exact ((f t ht).mul (l.update hk (by trop [hc]))).mono (by trop [hc])

end Twain

namespace Address
variable (q : Address)

/-- Suppress just the brushes. -/
def clean : Address :=
  ((fun i => ((q.1 i).slope, if (Part.ofIndex i).holds then (q.1 i).dose else 0)), q.2)

lemma clean_slope (i) : (q.clean.1 i).slope = (q.1 i).slope := rfl

lemma clean_dose (r : Part) : (q.clean.1 r.index).dose =
    if r.holds then (q.1 r.index).dose else 0 := by
  simp only [clean, Shot.dose, Part.ofIndex_index]

variable [p : Params] {e : AsymptoticVector2}

lemma clean_k (i) : q.clean.k e i = q.k e i := rfl

/-- The comparison of inputs to actual and cleaned path. -/
private lemma smudge [Separated p] (hq : q.Ordinary) (i) :
    Twain (cap 800.99)⁻¹ (kp 8) (q.clean.g i) (q.g i) := by
  induction i using Fin.lastCases with
  | last =>
    refine Twain.refl (x := (q.dose 14 / α₂) • asymptoticUnitVec 2) ?_
    trop [hq.dose 14]
  | cast i =>
    obtain ⟨r, rfl⟩ := Part.index_bij.2 i
    rw [g_cast, g_cast, clean_dose]
    split
    · have h := hq.dose r.index.castSucc
      rw [dose_cast] at h
      exact .refl (by trop [h])
    · rename_i bad
      obtain ⟨j, rfl⟩ : ∃ j, r = Part.brush j := by
        cases r <;> simp [Part.holds] at bad
        exact ⟨_, rfl⟩
      have h := hq.brush j
      rw [Part.place, dose_cast] at h
      constructor <;> trop [h]

end Address

variable [p : Params] [Separated p]

private abbrev allowance (i : Fin 16) := kp 8 ^ (13 ^ i.val)

omit [Scale] in
private lemma allowance_low (i : Fin 16) : kp 8 ≤ allowance i :=
  le_self_pow₀ (by tfast) (by positivity)

omit [Scale] in
private lemma allowance_high (i : Fin 16) : allowance i ≤ cap 800.01 :=
  (pow_le_pow_right₀ (by tfast) (pow_le_pow_right₀ (by decide) (Nat.le_of_lt_succ i.isLt))).trans
    (by tfast)

namespace Arena.Ready
variable {w : Arena} (r : w.Ready) {x : AsymptoticVector3} (hx : x ∈ w.patch)
variable {q : Address} (hq : q.Ordinary) {t : 𝓡}
include r hx hq

private lemma compare (i : Fin 16) : ∀ t ∈ w.c.U',
    Twain (cap 800.99)⁻¹ (allowance i)
      (w.shortFilm x q.clean i t) (w.shortFilm x q i t) := by
  induction i using Fin.induction with
  | zero =>
    intro t ht
    rw [shortFilm, shortFilm, Address.film_zero, Address.film_zero]
    exact Twain.refl ((r.cost x hx t ht).trans (allowance_low 0))
  | succ i ih =>
    intro t ht
    have step : allowance i.succ = allowance i.castSucc ^ 13 := by
      simp only [allowance, Fin.val_succ, Fin.val_castSucc]
      rw [pow_succ, pow_mul]
    rw [step, shortFilm, shortFilm, Address.film_succ, Address.film_succ]
    have f := r.short_ok hx
    have low := allowance_low i.castSucc
    have kh : ‖q.k w.e i‖ ≤ kp 8 := by
      rw [norm_asymptoticVector3]
      trop [hq.steep r.unit i, q.k_h r.unit i]
    exact Twain.child ih ((q.smudge hq i).mono low)
      (q.clean_k i).symm (kh.trans low) (f.stroke w.e q.clean i) (f.stroke w.e q i)
      (Stroke.flash_flash _ _ _ _) (Stroke.flash_flash _ _ _ _) f.mem ht (r.short t ht)
      (le_trans (by tfast) low)

private lemma twain (i) (ht : t ∈ w.c.U') :
    Twain (cap 800.99)⁻¹ (cap 800.01)
      (w.shortFilm x q.clean i t) (w.shortFilm x q i t) :=
  (r.compare hx hq i t ht).mono (allowance_high i)

lemma short_cost (i) (ht : t ∈ w.c.U') :
    ‖w.shortFilm x q i t‖ ≤ cap 800.01 :=
  (r.twain hx hq i ht).right

lemma clean_firm (i) (ht : t ∈ w.c.U') :
    Firm (w.shortFilm x q.clean i t) (w.shortFilm x q i t) (cap 800.8)⁻¹ := by
  have k := r.twain hx hq i ht
  have f := r.short_det hx q.clean i t ht
  refine ⟨f, r.short_det hx q i t ht, by tfast, ?_⟩
  rw [← mi f, ← Matrix.sub_mul]
  trop [k.diff, k.left, unimod f]

omit r hx hq in
private lemma perturb_abs {u v : ShearAmplifier.State} (p : Priced u.1 (cap 800.01 ^ 4))
    (l : Likes u v (cap 800.8)⁻¹) :
    ‖v.1 - u.1‖ ≤ (cap 800.1)⁻¹ := by
  have go {x y : ℝ} (h : x ≤ (cap 800.8)⁻¹ * y) (k : y ≤ cap 800.01 ^ 4) :
      x ≤ (cap 800.1)⁻¹ :=
    h.trans ((mul_le_mul_of_nonneg_left k (by positivity)).trans (by tfast))
  rw [shape_norm]
  exact max_le (max_le (go l.Q p.Q) (go l.eta p.r)) (go l.D p.D)

/-- Error in the full readout, including its accrued clock. -/
lemma clean_error (ht : t ∈ w.c.U') :
    ‖w.shortState x q t - w.shortState x q.clean t‖ ≤ (cap 800.1)⁻¹ := by
  have f := r.short_ok hx
  have d := f.film w.e q.clean 14
  have cost u (hu : u ∈ w.c.U') :
      ‖(w.shortState x q u).1 - (w.shortState x q.clean u).1‖ ≤ (cap 800.1)⁻¹ :=
    perturb_abs (u := w.shortState x q.clean u) (v := w.shortState x q u)
      (d.price r.unit (by tfast) hu (r.twain hx hq 14 hu).left)
      ((r.clean_firm hx hq 14 hu).likes_state r.unit)
  rw [Prod.norm_def]
  refine max_le (cost t ht) (d.clock_diff r.unit (f.film w.e q 14) ht (r.short t ht) ?_)
  intro u hu
  have c := cost u (f.span ht hu)
  rw [shape_norm] at c
  exact (max_le_iff.mp (max_le_iff.mp c).1).1

end Arena.Ready

end Smudge

/-!
## Repeating a stroke in one normal

After one stroke, a second stroke along the same normal sees
the same metric pairing on tangent vectors (unchanged image);
with fixed covector input, its response vector is unchanged. Thus doses
add. The frame is affine in dose.
-/

section Repeat
variable [Scale]

open Stroke
variable {U : Set 𝓡} {a t : 𝓡} {F G : Path} {k : AsymptoticVector3}

private lemma child_eq (F k a t) (g : AsymptoticVector3) :
    (Stroke.flash F k g).child a t =
      F t + vecMulVec (F t *ᵥ (Stroke.flash F k g).l a t) k := by
  rw [child, H, Matrix.mul_add, mul_one, mul_vecMulVec]; rfl

lemma Shot.move_zero (q : Shot) (h : q.dose = 0) (e a F) : q.move e a F = F := by
  ext1 t
  rw [Shot.move, h, neg_zero, zero_smul]
  apply child_idle _ ordConnected_univ (mem_univ _) (mem_univ t)
  intro z hz
  rw [flash_flash _ _ _ _ _ hz, mulVec_zero, Pi.zero_apply]

namespace PathOK
variable (h : PathOK F a U) (ht : t ∈ U)
include h ht

private lemma scale_l (k g) (c : 𝓡) :
    (Stroke.flash F k (c • g)).l a t = c • (Stroke.flash F k g).l a t := by
  rw [l, l, ← intervalIntegral_smul ((h.flash k g).nreg.ni.mono (h.span ht))]
  exact intervalIntegral_congr fun z _ => mulVec_smul ((⟨F, k, 0⟩ : Stroke).L z) c g

private lemma add_l (k g f) :
    (Stroke.flash F k (g + f)).l a t = (Stroke.flash F k g).l a t + (Stroke.flash F k f).l a t := by
  have n x := (h.flash k x).nreg.ni.mono (h.span ht)
  rw [l, l, l, ← intervalIntegral_add (n _) (n _)]
  exact intervalIntegral_congr fun z _ => mulVec_add ((⟨F, k, 0⟩ : Stroke).L z) g f

private lemma scale_child (k g) (c : 𝓡) :
    (Stroke.flash F k (c • g)).child a t =
      F t + c • ((Stroke.flash F k g).child a t - F t) := by
  rw [child_eq, child_eq, add_sub_cancel_left, h.scale_l ht,
    mulVec_smul, smul_vecMulVec]

/-- Affine parameterization. -/
lemma scale_move (e b d c) :
    Shot.move (b, c * d) e a F t =
      F t + c • (Shot.move (b, d) e a F t - F t) := by
  unfold Shot.move
  simp only [Shot.dose, Shot.slope, ← mul_neg, ← smul_smul]
  exact h.scale_child ht ..

private lemma same_l (i : PathOK G a U)
    (e : ∀ t ∈ U, ∀ v, k ⬝ᵥ v = 0 → G t *ᵥ v = F t *ᵥ v) (g) :
    (Stroke.flash G k g).l a t = (Stroke.flash F k g).l a t := by
  apply intervalIntegral_congr
  intro z hz
  have hz := h.span ht hz
  let r := Stroke.flash F k g
  let s := Stroke.flash G k g
  apply eq_L (s := r) (h.det z hz) (L_tan s z g)
  intro u hu
  rw [← test_L (s := s) (i.det z hz) hu g, G_dot, G_dot]
  change _ = (G z *ᵥ u) ⬝ᵥ (G z *ᵥ (s.L z *ᵥ g))
  rw [e z hz u hu, e z hz _ (L_tan s z g)]
  rfl

lemma move_congr (eq : EqOn G F U) (e) (q : Shot) :
    q.move e a G t = q.move e a F t := by
  unfold Shot.move
  apply Match.child _ h.ord h.mem ht
  exact Match.flash eq rfl (flash_flash _ _ _ _) (flash_flash _ _ _ _)

private lemma add_child (k g f) :
    (Stroke.flash ((Stroke.flash F k g).child a) k f).child a t =
      (Stroke.flash F k (g + f)).child a t := by
  have slip := h.same_l ht (h.child k g)
    (k := k) (fun u _ _ => child_tangent (Stroke.flash F k g) a u) f
  rw [child_eq, slip,
    child_tangent (Stroke.flash F k g) a t ((h.flash k f).l_tan h.mem ht),
    child_eq, child_eq, h.add_l ht, mulVec_add, add_vecMulVec, ← add_assoc]
  rfl

lemma add_strong (e b c d) :
    (strong b d).move e a ((strong b c).move e a F) t =
      (strong b (c + d)).move e a F t := by
  simp only [Shot.move, strong, Shot.dose, Shot.slope, neg_add, add_smul]
  exact h.add_child ht ..

end PathOK

end Repeat

/-!
## Clean frames on plates

With brushes suppressed, just consult a sheet up through the
stamped pre-frame. The sheet is over the whole patch (the stamp
only needs to license a point/branch); it enjoys wide regularity.
For a partial strong shot, an effective parameter gives the
post-frame too, similarly for a partial kick.
-/

section Preset
variable [Scale] [p : Params]

omit [Scale] p in
lemma Part.strong_iff {r : Part} : r.strong ↔ r.holds ∧ r ≠ .kick := by
  cases r <;> simp [holds, Part.strong]

variable {w : Arena} {x : AsymptoticVector3} {t : 𝓡}

omit p in
lemma Arena.one_zero (w : Arena) (a) : w.one a 0 = w.N :=
  funext fun _ => Shot.move_zero (strong a 0) rfl ..

lemma Arena.Access.base (b : w.Access) : w.Panel w.N := by
  have g := b.strong α .base 0 (by rw [norm_zero]; positivity)
  rwa [w.one_zero] at g

lemma Lens.frame_zero (l : Lens) (w : Arena) : l.frame w 0 = l.start w := by
  ext1 x
  rw [Lens.frame, zero_mul]
  exact Shot.move_zero (_, 0) rfl ..

namespace Arena.Ready
variable (a : w.Ready) (hx : x ∈ w.patch) (ht : t ∈ w.c.U')
include a hx ht

lemma one_affine (b m) :
    w.one b m x t = w.one b 0 x t + m • (w.one b 1 x t - w.one b 0 x t) := by
  rw [w.one_zero]
  simpa only [one, strong, mul_one] using (a.short_ok hx).scale_move ht w.e (-b⁻¹) 1 m

lemma frame_affine (l : Lens) (m) :
    l.frame w m x t = l.frame w 0 x t + m • (l.frame w 1 x t - l.frame w 0 x t) := by
  have g : PathOK (l.start w x) w.c.a' w.c.U' :=
    (a.short_ok hx).move w.e (strong α (l.power x))
  rw [l.frame_zero, Lens.frame, Lens.frame, one_mul]
  exact g.scale_move ht ..

end Arena.Ready

namespace Stamp
variable (s : Stamp)

def sight : Part → 𝓡
  | .clock j | .brush j | .reset j => s.tilt j
  | _ => α

/-- For tabulating the cleaned pre-frame just before a shot
(other than kick and final), this is the power of a single,
equivalent strong shot. -/
def base : Part → 𝓡
  | .brush j | .reset j => s.power j
  | .clock _ | .lens | .kick => 0

/-- Power to use to give also the post-frame (after a strong shot). -/
def setting (q : Address) (r : Part) := s.base r + q.dose r.place

def page (w : Arena) (r : Part) :=
  if r = .kick then s.lens.frame w 0 else w.one (s.sight r) (s.base r)

/-- The cleaned short-path pre-frame to consult for any prefix,
valid at a stamp plate (all earlier non-brush doses complete).
Cf. `Plate.through`. -/
def sheet (w : Arena) : I → AsymptoticVector3 → Path :=
  Fin.lastCases (s.lens.frame w 1) (fun i => s.page w (Part.ofIndex i))

variable {s} {i : I} {q : Address} {r : Part}

private lemma sheet_place : s.sheet w r.place = s.page w r := by
  rw [sheet, Part.place, Fin.lastCases_castSucc, Part.ofIndex_index]

lemma sheet_end : s.sheet w 14 = s.lens.frame w 1 := rfl

attribute [irreducible] sheet

lemma sheet_kick : s.sheet w Part.kick.place = s.lens.frame w 0 := by
  rw [sheet_place, page, ite_eq_left rfl]

lemma sheet_one (hr : r ≠ .kick) :
    s.sheet w r.place = w.one (s.sight r) (s.base r) := by
  rw [sheet_place, page, ite_eq_right hr]

lemma sheet_lens : s.sheet w Part.lens.place = w.N := by
  rw [sheet_one (by decide), base, w.one_zero]

private lemma sheet_clock (j) : s.sheet w (Part.clock j).place = w.N := by
  rw [sheet_one (by simp), base, w.one_zero]

namespace Good
variable (g : s.Good w)
include g

lemma sight (r) : Sight (s.sight r) := by
  cases r
  all_goals first | exact g.tilt _ | exact Sight.base

lemma base (r) : ‖s.base r‖ ≤ spn 1.062 := by
  cases r
  all_goals first | exact g.power _ | rw [Stamp.base, norm_zero]; positivity

lemma setting (hq : q.Ordinary) (r) : ‖s.setting q r‖ ≤ spn 1.062 := by
  unfold Stamp.setting
  trop [g.base r, hq.dose r.place]

lemma panel (b : w.Access) (i) : w.Panel (s.sheet w i) := by
  induction i using Fin.lastCases with
  | last =>
    change w.Panel (s.sheet w 14)
    rw [sheet_end]; exact g.lens.panel 1 (by simp)
  | cast i =>
    obtain ⟨r, rfl⟩ := Part.index_bij.2 i
    change w.Panel (s.sheet w r.place)
    by_cases hr : r = .kick
    · rw [hr, sheet_kick]; exact g.lens.panel 0 (by simp)
    rw [sheet_one hr]; exact b.strong _ (g.sight r) _ (g.base r)

end Good

private lemma next_reset (j) : s.sheet w (Part.reset j).index.succ = w.N := by
  rcases lt_or_ge j.val 3 with h | h
  · let k : Fin 4 := ⟨j.val + 1, by omega⟩
    rw [show (Part.reset j).index.succ = (Part.clock k).place by
      simp [Part.place, Part.index, k, Nat.mul_add]]
    exact sheet_clock k
  · rw [show j = 3 by omega]; exact sheet_lens

-- Each triple returns us to the same sheet; then read the two lens sheets.
private lemma shift_sheet (a : w.Ready) (hx : x ∈ w.patch) (r : Part)
    (ht : t ∈ w.c.U') :
    (s.full 0 x r).move w.e w.c.a' (s.sheet w r.place x) t =
      s.sheet w r.index.succ x t := by
  cases r with
  | clock j =>
    rw [sheet_clock, show (Part.clock j).index.succ = (Part.brush j).place by rfl,
      sheet_one (by simp)]
    rfl
  | brush j =>
    rw [Shot.move_zero _ rfl, sheet_one (by simp),
      show (Part.brush j).index.succ = (Part.reset j).place by rfl, sheet_one (by simp)]
    rfl
  | reset j =>
    rw [sheet_one (by simp), next_reset, full, sight, base,
      Arena.one, (a.short_ok hx).add_strong ht, add_neg_cancel, Shot.move_zero _ rfl]
  | lens =>
    rw [sheet_lens, show Part.lens.index.succ = Part.kick.place by rfl,
      sheet_kick, Lens.frame_zero]
    rfl
  | kick =>
    rw [sheet_kick, show Part.kick.index.succ = 14 by rfl,
      Lens.frame_zero, sheet_end, Lens.frame, one_mul]
    rfl

lemma strong_slope (h : r.strong) :
    (s.full 0 x r).slope = -(s.sight r)⁻¹ := by
  cases r <;> first | rfl | cases h

namespace Plate

private lemma fill_clean (l : s.Plate i x q) (h : r.place < i) :
    q.clean.1 r.index = s.full 0 x r := by
  refine Prod.ext ((q.clean_slope _).trans (l.slope r h.le)) ((q.clean_dose r).trans ?_)
  split
  · exact l.fill r h ‹_›
  · cases r <;> first | rfl | contradiction

private lemma today (l : s.Plate r.place x q) (h : r.holds) :
    q.clean.1 r.index = ((s.full 0 x r).slope, q.dose r.place) :=
  Prod.ext ((q.clean_slope _).trans (l.slope r le_rfl))
    ((q.clean_dose r).trans ((ite_eq_left h).trans (q.dose_cast r.index).symm))

variable (a : w.Ready) (hx : x ∈ w.patch)
include a hx

private lemma advance
    (ih : EqOn (w.shortFilm x q.clean r.place.castSucc) (s.sheet w r.place x) w.c.U')
    (ht : t ∈ w.c.U') :
    w.shortFilm x q.clean r.place.succ t =
      (q.clean.1 r.index).move w.e w.c.a' (s.sheet w r.place x) t := by
  rw [Arena.shortFilm, Part.place, Address.film_cast]
  exact (((a.short_ok hx).film w.e q.clean _).move_congr ht ih.symm _ _).symm

lemma through (l : s.Plate i x q) {m : I} (h : m ≤ i) :
    EqOn (w.shortFilm x q.clean m.castSucc) (s.sheet w m x) w.c.U' := by
  induction m using Fin.induction with
  | zero =>
    rw [Arena.shortFilm, Fin.castSucc_zero, Address.film_zero,
      show (0 : I) = (Part.clock 0).place by rfl, sheet_clock]
    exact fun _ _ => rfl
  | succ m ih =>
    obtain ⟨r, rfl⟩ := Part.index_bij.2 m
    have hr : r.place < i := lt_of_lt_of_le Fin.castSucc_lt_succ h
    intro t ht
    refine (advance a hx (r := r) (ih hr.le) ht).trans ?_
    rw [l.fill_clean hr]
    exact shift_sheet a hx _ ht

lemma pre (l : s.Plate i x q) (ht : t ∈ w.c.U') :
    w.shortFilm x q.clean i.castSucc t = s.sheet w i x t :=
  l.through a hx le_rfl ht

lemma post_strong (l : s.Plate r.place x q) (h : r.strong) (ht : t ∈ w.c.U') :
    w.shortFilm x q.clean r.place.succ t =
      w.one (s.sight r) (s.setting q r) x t := by
  obtain ⟨holds, ne⟩ := Part.strong_iff.mp h
  rw [advance a hx (l.through a hx le_rfl) ht, l.today holds,
    strong_slope h, sheet_one ne]
  exact (a.short_ok hx).add_strong ht ..

lemma post_kick (l : s.Plate Part.kick.place x q) {m}
    (d : q.dose Part.kick.place = m * (s.lens.kick x).dose) (ht : t ∈ w.c.U') :
    w.shortFilm x q.clean Part.kick.place.succ t = s.lens.frame w m x t := by
  rw [advance a hx (l.through a hx le_rfl) ht, l.today rfl, d, sheet_kick, Lens.frame_zero]
  rfl

end Plate
end Stamp

end Preset

end PressureFeedback.ShearAmplifier.Sharp

end

end OAI.MathematicalPhysics.NavierStokes
