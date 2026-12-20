module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Cell
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Compare
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Sight
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Descent
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul

/-!
# Profiles in coupled sights
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Coh Sheet OAI.NumberTheory.HeckeWeil.AR Filter

variable {W : Coh} {p : Scale} {u : ℕ → W.G.Cut}

namespace Scale

/-- A sequence of intervals with law given by a single law times scale. -/
structure Frame (p : Scale) (A : W.C.Ob) (x y : ℕ → W.G.Cut) (σ : SLaw) : Prop where
  box (n) : Box A (x n) (y n)
  law (n) : cellLaw A (x n) (y n) = p.mass n • σ

namespace Frame
variable [W.Metric] {A : W.C.Ob} {x y : ℕ → W.G.Cut} {σ : SLaw}

lemma roof (h : p.Frame A x y σ) : p.Roof (W.D A) y x := by
  refine roof_of_bound ?_ (fun n ↦ (h.box n).left) (fun n ↦ (h.box n).le) ?_
  · exact (h.box 0).bundle.good.toLaw
  intro ε he t
  obtain ⟨s, ts, hs⟩ := ((eventually_ge_atTop t).and
    (σ.call_tail.eventually (gt_mem_nhds he))).exists
  refine ⟨s, ts, fun n _ hz l r ↦ ((h.box n).le_call s hz l r).trans ?_⟩
  rw [h.law, SLaw.call_smul, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hs.le (p.mass_pos n).le

lemma floor (h : p.Frame A ⊥ y σ) : p.Floor (W.D A) y := by
  refine floor_of_bound (h.box 0).bundle.good.toLaw (fun n ↦ (h.box n).right) ?_
  intro ε he t
  obtain ⟨s, st, hs⟩ := ((eventually_le_atBot t).and
    (σ.put_tail.eventually (gt_mem_nhds he))).exists
  refine ⟨s, st, fun n _ hz r ↦ ((h.box n).le_put s hz bot_le r).trans ?_⟩
  rw [h.law, SLaw.put_smul, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hs.le (p.mass_pos n).le

lemma at_peak (h : p.Frame A x y σ) (t) :
    p.Peak (W.D A) x y σ t (fun n ↦ peak A (x n) (y n) t) where
  reg n := ((h.box n).lower t).right
  lower n := ((h.box n).lower t).le
  upper n := ((h.box n).upper t).le
  opt n := (h.box n).score_le t
  size n := by rw [(h.box n).tail, h.law, SLaw.μ_smul, MeasureTheory.measureReal_nnreal_smul_apply,
    mul_comm]

lemma profile (h : p.Frame A x y σ) (l : p.Floor (W.D A) x) (r : p.Roof (W.D A) u y) :
    p.Profile (W.D A) u x y σ :=
  ⟨l, r, fun t ↦ ⟨_, h.at_peak t⟩⟩

end Frame
end Scale

namespace Sight

variable {B C D P Q : W.C.Ob} {L : Sight B} {R : Sight C} {x x' y y' : W.G.Cut}

def sky (P B : W.C.Ob) : W.G.Cut := (gen P).full * (gen B).full

def ceiling (P : W.C.Ob) (u : ℕ → W.G.Cut) : ℕ → W.G.Cut := fun n ↦ (gen P).full * u n

structure Window (L : Sight B) (P : W.C.Ob) (x y : W.G.Cut) : Prop where
  lo : L.Sees P x
  hi : L.Sees P y
  le : x ≤ y

namespace Good

variable (g : L.Good D u)
include g

lemma bot (a : W.Bundle P) : L.Sees P ⊥ := by simpa using g.old a.reg_bot

lemma view_bot (a : W.Bundle P) : L.view P ⊥ = ⊥ := by
  funext n; simpa using g.old_view a.reg_bot n

lemma low (hx : L.Sees P x) : L.Window P ⊥ x :=
  ⟨g.bot (g.bundle hx), hx, bot_le⟩

lemma sees_sky (a : W.Bundle P) : L.Sees P (sky P B) := g.old a.reg_full

lemma view_sky (a : W.Bundle P) : L.view P (sky P B) = ceiling P u := funext (g.old_view a.reg_full)

lemma box (w : L.Window P x y) : Box (P*B) x y :=
  ⟨g.reg w.lo, g.reg w.hi, w.le⟩

lemma mono (w : L.Window P x y) : L.view P x ≤ L.view P y :=
  inf_eq_left.mp (by rw [← g.view_inf w.lo w.hi, inf_eq_left.mpr w.le])

lemma measured (w : L.Window P x y) (n) : Box (P*D) (L.view P x n) (L.view P y n) :=
  ⟨g.reg_view w.lo n, g.reg_view w.hi n, g.mono w n⟩

lemma window_left (a : W.Bundle P) (w : L.Window Q x y) :
    L.Window (P*Q) ((gen P).full * x) ((gen P).full * y) :=
  ⟨g.left a w.lo, g.left a w.hi, mul_le_mul' le_rfl w.le⟩

variable [W.Strict]

lemma le (hx : L.Sees P x) : x ≤ (gen P * gen B).full := gen_mul P B ▸ (g.reg hx).le

lemma high (hx : L.Sees P x) : L.Window P x (sky P B) :=
  ⟨hx, g.sees_sky (g.bundle hx), by rw [sky, ← Ob.full_mul]; exact g.le hx⟩

lemma bounded (hx : L.Sees P x) : L.view P x ≤ ceiling P u :=
  (g.mono (g.high hx)).trans_eq (g.view_sky (g.bundle hx))

lemma insert_cyl (hx : L.Sees P x) (a : W.Bundle Q) : L.Sees (P*Q) (gcyl B P Q x) :=
  g.map (W.isom_swap a (g.bundle hx)).toIntegral (g.left a hx)

lemma window_cyl (w : L.Window P x y) (a : W.Bundle Q) :
    L.Window (P*Q) (gcyl B P Q x) (gcyl B P Q y) :=
  ⟨g.insert_cyl w.lo a, g.insert_cyl w.hi a, cyl_mono w.le⟩

end Good

/-- A good sight measuring all interval laws up to scale. -/
structure Exact (L : Sight B) (D : W.C.Ob) (u : ℕ → W.G.Cut) (p : Scale) : Prop
    extends L.Good D u where
  law {P : W.C.Ob} {x y : W.G.Cut} : L.Window P x y → ∀ n,
    cellLaw (P*D) (L.view P x n) (L.view P y n) = p.mass n • cellLaw (P*B) x y

namespace Exact

variable (g : L.Exact D u p)
include g

lemma frame (w : L.Window P x y) :
    p.Frame (P*D) (L.view P x) (L.view P y) (cellLaw (P*B) x y) :=
  ⟨g.measured w, g.law w⟩

variable [W.Metric]

lemma scales : L.Scales p := by
  intro P x hx n
  have e := congrArg SLaw.mass (g.law (g.low hx) n)
  rwa [g.view_bot (g.bundle hx), Pi.bot_apply, mass_low (g.reg_view hx n),
    SLaw.mass_smul, mass_low (g.reg hx), mul_comm] at e

lemma dist_view (hx : L.Sees P x) (hy : L.Sees P y) (n) :
    dist (L.view P x n) (L.view P y n) = p.mul (dist x y) n := by
  rw [Cut.dist_eq, d1_eq_sub, ← Pi.sup_apply, ← Pi.inf_apply,
    ← g.view_sup hx hy, ← g.view_inf hx hy,
    g.scales (g.sup hx hy), g.scales (g.inf hx hy), Scale.mul, Cut.dist_eq, d1_eq_sub, sub_mul]

lemma floor (hx : L.Sees P x) : p.Floor (W.D (P*D)) (L.view P x) := by
  have f := g.frame (g.low hx)
  rw [g.view_bot (g.bundle hx)] at f
  exact f.floor

lemma peak_view (w : L.Window P x y) (t) :
    p.Peak (W.D (P*D)) (L.view P x) (L.view P y) (cellLaw (P*B) x y) t
      (L.view P (peak (P*B) x y t)) := by
  suffices L.view P (peak (P*B) x y t) =
      fun n ↦ peak (P*D) (L.view P x n) (L.view P y n) t from
    this.symm ▸ (g.frame w).at_peak t
  have z := g.opt w.lo w.hi w.le t
  have l : L.Window P x (peak (P*B) x y t) := ⟨w.lo, z, ((g.box w).lower t).le⟩
  have r : L.Window P (peak (P*B) x y t) y := ⟨z, w.hi, ((g.box w).upper t).le⟩
  exact funext fun n ↦ ((g.box w).peak_smul (g.measured l n) (g.measured r n)
    (g.law w n) (g.law l n)).symm

variable [W.Strict]

lemma roof (hx : L.Sees P x) : p.Roof (W.D (P*D)) (ceiling P u) (L.view P x) := by
  rw [← g.view_sky (g.bundle hx)]
  exact (g.frame (g.high hx)).roof

lemma profile (w : L.Window P x y) :
    p.Profile (W.D (P*D)) (ceiling P u) (L.view P x) (L.view P y) (cellLaw (P*B) x y) :=
  (g.frame w).profile (g.floor w.lo) (g.roof w.hi)

end Exact

variable [W.Strict]

namespace Coupled

variable (h : L.Coupled R D u p)
include h

omit [W.Strict] in
lemma mixed_bot_left (a : W.Bundle P) (b : W.Bundle Q) (y) : mixed L R P Q ⊥ y = ⊥ := by
  rw [mixed, gcyl, cyl_bot, h.left.view_bot (a.mul b), bot_inf_eq]

omit [W.Strict] in
lemma mixed_bot_right (a : W.Bundle P) (b : W.Bundle Q) (x) : mixed L R P Q x ⊥ = ⊥ := by
  rw [mixed, show (gen P).full * ⊥ = ⊥ by simp, h.right.view_bot (a.mul b), inf_bot_eq]

private lemma mixed_unit_left (hy : R.Sees Q y) :
    mixed L R 1 Q (sky 1 B) y = R.view Q y := by
  rw [mixed, one_mul, sky, gcyl, cyl_prod le_rfl le_rfl]
  have e : (gen (W := W) 1).full = 1 := by rw [gen, W.η.ob_one, Ob.full_one]
  rw [e, one_mul, one_mul, ← sky, h.left.view_sky (h.right.bundle hy)]
  exact inf_eq_right.mpr (h.right.bounded hy)

private lemma mixed_unit_right (hx : L.Sees P x) :
    mixed L R P 1 x (sky 1 C) = L.view P x := by
  have e : gen (W := W) 1 = 1 := W.η.ob_one
  rw [mixed, mul_one, sky, gcyl, e, Ob.full_one, one_mul, cyl_one (h.left.le hx), ← sky,
    h.right.view_sky (h.left.bundle hx)]
  exact inf_eq_left.mpr (h.left.bounded hx)

variable [W.Metric]

omit h in
private lemma law_unit (g : L.Good D u) : cellLaw (1*B) ⊥ (sky 1 B) = 1 := by
  rw [sky, ← Ob.full_mul, ← gen_mul, one_mul, cellLaw_full g.anchor, g.slope]

lemma exLeft : L.Exact D u p where
  toGood := h.left
  law w n := by
    have z := h.right.low (h.right.sees_sky W.bundle_one)
    have e := h.law w.lo w.hi w.le z.lo z.hi z.le n
    rwa [law_unit h.right, mul_one, h.mixed_bot_right (h.left.bundle w.lo) W.bundle_one,
      Pi.bot_apply, sup_bot_eq, h.mixed_unit_right w.lo, h.mixed_unit_right w.hi, mul_one] at e

lemma exRight : R.Exact D u p where
  toGood := h.right
  law w n := by
    have z := h.left.low (h.left.sees_sky W.bundle_one)
    have e := h.law z.lo z.hi z.le w.lo w.hi w.le n
    rwa [law_unit h.left, one_mul, h.mixed_bot_left W.bundle_one (h.right.bundle w.lo),
      Pi.bot_apply, bot_sup_eq, h.mixed_unit_left w.lo, h.mixed_unit_left w.hi, one_mul] at e

lemma degLaw (a : W.Bundle P) : (W.D (P*D)).Law :=
  (a.mul (h.cap 0).bundle).good.toLaw

omit [W.Metric] in
private lemma frame (v : L.Window P x x') (w : R.Window Q y y') :
    p.Frame (P*Q*D)
      (mixed L R P Q x y' ⊔ mixed L R P Q x' y) (mixed L R P Q x' y')
      (cellLaw (P*B) x x' * cellLaw (Q*C) y y') where
  law := h.law v.lo v.hi v.le w.lo w.hi w.le
  box n :=
    have l := h.left.measured (h.left.window_cyl v (h.right.bundle w.lo)) n
    have r := h.right.measured (h.right.window_left (h.left.bundle v.lo) w) n
    ⟨(l.left.inf r.right).sup (l.right.inf r.left), l.right.inf r.right,
     sup_le (inf_le_inf l.le le_rfl) (inf_le_inf le_rfl r.le)⟩

private lemma floor (hx : L.Sees P x) (hy : R.Sees Q y) :
    p.Floor (W.D (P*Q*D)) (mixed L R P Q x y) := by
  have a := h.left.bundle hx
  have b := h.right.bundle hy
  have f := h.frame (h.left.low hx) (h.right.low hy)
  rw [h.mixed_bot_left a b, h.mixed_bot_right a b, sup_idem] at f
  exact f.floor

lemma mixed_profile (v : L.Window P x x') (w : R.Window Q y y') :
    p.Profile (W.D (P*Q*D)) (ceiling (P*Q) u)
      (mixed L R P Q x y' ⊔ mixed L R P Q x' y) (mixed L R P Q x' y')
      (cellLaw (P*B) x x' * cellLaw (Q*C) y y') := by
  have a := h.left.bundle v.hi
  have b := h.right.bundle w.hi
  have d := h.degLaw (a.mul b)
  exact (h.frame v w).profile
    ((h.floor v.lo w.hi).sup (h.floor v.hi w.lo) d)
    ((h.exLeft.roof (h.left.insert_cyl v.hi b)).inf
      (h.exRight.roof (h.right.left a w.hi)) d)

end Coupled
end Sight
end OAI.NumberTheory.BSD.RADCOM.Split
