module

public import OAI.NumberTheory.BSD.C04.LocalEval.Midpoint
public import Mathlib.Analysis.Convex.Extreme
import OAI.NumberTheory.BSD.C04.LocalEval.Context
import OAI.NumberTheory.BSD.C03.Place.Prefix

/-!
# Extreme states satisfy the midpoint law

Use the repaired envelope for tensoring by the tail. By extremality
the envelope must agree with a scalar multiple of the original state.
The contextual estimate then gives a midpoint bound, sharp for defect zero.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD.LocalEval

/-! ## Scalar normalization -/

private theorem linear {f : ℝ → ℝ}
    (hn : ∀ x : ℝ, 0 ≤ f x)
    (ha : ∀ {x y}, 0 ≤ x → 0 ≤ y → f x + f y = f (x+y))
    {t : ℝ} (ht : 0 ≤ t) :
    f t = t * f 1 := by
  have hz : f 0 = 0 := by simpa using ha le_rfl le_rfl
  have hm {x y} (hx : 0 ≤ x) (h : x ≤ y) : f x ≤ f y :=
    (le_add_of_nonneg_right (hn (y-x))).trans_eq <| by
      rw [ha hx (sub_nonneg.mpr h), add_sub_cancel]
  have mul (n : ℕ) {x} (hx : 0 ≤ x) : f (n*x) = n * f x := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← ha (by positivity) hx, ih, add_mul, one_mul]
  have cast (n : ℕ) : f n = n * f 1 := by simpa only [mul_one] using mul n zero_le_one
  have bound (n : ℕ) : n * |f t - t * f 1| ≤ f 1 := by
    let m := ⌊n*t⌋₊
    have hp : (0 : ℝ) ≤ n*t := by positivity
    have ml : m ≤ n*t := Nat.floor_le hp
    have mu : n*t ≤ (m.succ : ℝ) := by
      rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le
    have fl := hm (by positivity) ml
    have fu := hm hp mu
    rw [cast m, mul n ht] at fl
    rw [cast m.succ, mul n ht, Nat.cast_succ] at fu
    rw [Nat.cast_succ] at mu
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul]
    exact abs_le.mpr
      ⟨by linarith only [fl, mul_le_mul_of_nonneg_right mu (hn 1)],
       by linarith only [fu, mul_le_mul_of_nonneg_right ml (hn 1)]⟩
  by_contra h
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n, hlt⟩ := exists_nat_gt (f 1 / |f t - t * f 1|)
  exact (bound n).not_gt ((div_lt_iff₀ hp).mp hlt)

/-! ## Envelope at an extreme point -/

open AC BarePlace
variable {P : AC} [P.Tensor] {v : P.BarePlace} [v.IsMonoidal]
  {A B C X Y : P.C.Obj} {w : P.C.Obj → ℝ}
  {t d : ℝ}

@[expose] public def states (v : P.BarePlace) : Set (P.C.Obj → ℝ) :=
  {w | v.StateLaw w}

private theorem proportion_R {m : P.C.Obj → ℝ}
    (hn : ∀ {A}, v.IsLocal A → 0 ≤ m A)
    (hs : ∀ {A B C}, v.IsLocal B → ∀ {f : A ⟶ₒ B} {g : B ⟶ₒ C},
      f.Short g → m A + m C = m B)
    (hb : ∀ {A}, v.IsLocal A → ∀ D : P.Bundle, m (A ⊗ₒ D.obj) = m A * D.rank)
    (t : ℝ) (D : P.Bundle) :
    m (v.R t D) = m (v.R 1 P.unit) * (max t 0 * D.rank) := by
  let S := Slice.mk v.IsLocal m
  let : S.Law := v.slice_law m hn hs
  have iso {A B} (h : v.IsLocal A) (e : A ≅ₒ B) : m A = m B := S.wt_iso h e
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, zero_mul, mul_zero]
    exact S.wt_zero ((v.killed_R ..).subsingleton ht)
  have shift {A} (h : v.IsLocal A) (t : ℝ) : m ((v.SH t).obj A) = m A :=
    (iso (h.shift t) (((v.shiftUnit t).app A).trans (Obj.braid ..))).trans <|
      (hb h _).trans (show m A * P.unit.rank = _ from by simp)
  have add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      m (v.R x P.unit) + m (v.R y P.unit) = m (v.R (x+y) P.unit) := by
    rw [← shift (v.isLocal_R y P.unit) (-x), add_comm]
    exact hs (v.isLocal_R ..) (v.earlier_short hx hy rfl P.unit.free)
  have eq := linear (f := fun x => m (v.R x P.unit)) (fun _ => hn (v.isLocal_R ..)) add ht
  have e : v.R t D ≅ₒ v.R t P.unit ⊗ₒ D.obj :=
    ((v.red t).mapIso D.obj.unitLeft.symm).trans (v.redLeft ..)
  rw [iso (v.isLocal_R ..) e, hb (v.isLocal_R ..), eq, max_eq_left ht]
  ring

open scoped Classical in
private def vary (v : P.BarePlace) (w m : P.C.Obj → ℝ) (c r t : ℝ) (A : P.C.Obj) : ℝ :=
  if v.IsLocal A then w A + t * ((m A - c * w A)/(r+1)) else w A

private theorem vary_nonneg {r c x y t : ℝ} (h0 : 0 ≤ c) (hr : c ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hle : y ≤ x*r) (ht : |t| ≤ 1) :
    0 ≤ x + t * ((y-c*x)/(r+1)) := by
  have h : |y-c*x| ≤ x*r := abs_sub_le_iff.mpr ⟨sub_le_self _ (mul_nonneg h0 hx) |>.trans hle,
    (sub_le_self _ hy).trans (by rw [mul_comm x]; exact mul_le_mul_of_nonneg_right hr hx)⟩
  have hp : 0 < r+1 := add_pos_of_nonneg_of_pos (h0.trans hr) one_pos
  have hd : |(y-c*x)/(r+1)| ≤ x := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hx)
  have hh : |t * ((y-c*x)/(r+1))| ≤ x := by
    rw [abs_mul]
    exact (mul_le_mul ht hd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact neg_le_iff_add_nonneg'.mp (abs_le.mp hh).1

private theorem proportion (he : w ∈ (states v).extremePoints ℝ) {m : P.C.Obj → ℝ}
    {r : ℝ}
    (hn : ∀ {A}, v.IsLocal A → 0 ≤ m A)
    (hle : ∀ {A}, v.IsLocal A → m A ≤ w A * r)
    (hs : ∀ {A B C}, v.IsLocal B → ∀ {f : A ⟶ₒ B} {g : B ⟶ₒ C},
      f.Short g → m A + m C = m B)
    (hb : ∀ {A}, v.IsLocal A → ∀ D : P.Bundle, m (A ⊗ₒ D.obj) = m A * D.rank)
    (ha : v.IsLocal A) :
    m A = m (v.R 1 P.unit) * w A := by
  have hw : v.StateLaw w := he.1
  let c := m (v.R 1 P.unit)
  have h0 : 0 ≤ c := hn (v.isLocal_R ..)
  have hr : c ≤ r := (hle (v.isLocal_R ..)).trans_eq (by rw [hw.R]; simp)
  have good (t) (ht : |t| ≤ 1) : v.StateLaw (vary v w m c r t) :=
    { nonneg := by
        intro A ha
        rw [vary, ite_eq_left ha]
        exact vary_nonneg h0 hr (hw.nonneg ha) (hn ha) (hle ha) ht
      short := by
        intro X Y Z hy f g h
        simp only [vary, ite_eq_left (hy.of_injective _ h.injective),
          ite_eq_left (hy.of_surjective _ h.surjective), ite_eq_left hy]
        rw [← hs hy h, ← hw.short hy h]
        ring
      bundle := by
        intro A ha D
        rw [vary, ite_eq_left (ha.tens _), vary, ite_eq_left ha, hb ha, hw.bundle ha]
        ring
      R := by
        intro s D
        rw [vary, ite_eq_left (v.isLocal_R ..), proportion_R hn hs hb, hw.R]
        dsimp only [c]
        rw [sub_self, zero_div, mul_zero, add_zero]
      other := by intro X hx; rw [vary, ite_eq_right hx, hw.other hx] }
  have eq : vary v w m c r 1 = w := by
    apply (mem_extremePoints_iff_left.mp he).2 _
      (good 1 (by simp)) _ (good (-1) (by simp))
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext X
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vary]
    split <;> ring
  have e := congrFun eq A
  have hpos : 0 < r+1 := add_pos_of_nonneg_of_pos (h0.trans hr) one_pos
  rw [vary, ite_eq_left ha, one_mul, add_eq_left, div_eq_zero_iff] at e
  exact sub_eq_zero.mp (e.resolve_right hpos.ne')

private theorem env_prop (he : w ∈ (states v).extremePoints ℝ) (hx : v.IsLocal X)
    (ha : v.IsLocal A) :
    envelope w X A = envelope w X (v.R 1 P.unit) * w A := by
  obtain ⟨_, hD, q, hq⟩ := P.exists_cover X
  have hw : v.StateLaw w := he.1
  exact proportion he (envelope_nonneg hw hx) (envelope_le hw (.mkObj P _ hD) q hq)
    (envelope_short hw hx) (envelope_bundle hw hx) ha

/-! ## Bundle covers -/

@[expose] public section
omit [P.Tensor] [v.IsMonoidal]

/-- Covered by a bundle of given rank. -/
def Covered (r : ℝ) (A : P.C.Obj) : Prop :=
  ∃ (D : P.Bundle) (q : D.obj ⟶ₒ A), D.rank = r ∧ Surjective q

theorem covered (A : P.C.Obj) : ∃ r, Covered r A := by
  obtain ⟨_, hD, q, hq⟩ := P.exists_cover A
  exact ⟨_, .mkObj P _ hD, q, rfl, hq⟩

namespace Covered
variable {r : ℝ}

theorem nonneg (h : Covered r A) : 0 ≤ r := by
  obtain ⟨D, _, rfl, _⟩ := h
  exact D.rank_nonneg

theorem quot (h : Covered r A) (q : A ⟶ₒ B) (hq : Surjective q) : Covered r B := by
  obtain ⟨D, p, e, hp⟩ := h
  exact ⟨D, q ∘ₒ p, e, hq.comp hp⟩

theorem interval (v : P.BarePlace) (t : ℝ) (D : P.Bundle) :
    Covered D.rank (v.R t D) := ⟨D, _, rfl, v.proj_surjective _ _⟩

theorem sub_short (h : Covered r B)
    {f : A ⟶ₒ B} {g : B ⟶ₒ C} (hs : f.Short g) (hc : C.vol = 0) : Covered r A := by
  obtain ⟨D,p,rfl,hp⟩ := h
  obtain ⟨_, J, _, j, q, hq, -, hj, -⟩ := Short.cover hs hp
  let E := Bundle.mkObj P J (D.free.of_injective j hj.injective)
  have e : D.obj.vol = J.vol := by rw [hj.vol, hc, add_zero]
  exact ⟨E, q, E.vol_obj.symm.trans (e.symm.trans D.vol_obj), hq.surjective⟩

theorem from_R (h : Covered r A) (ha : v.Killed t A) :
    ∃ (D : P.Bundle) (p : v.R t D ⟶ₒ A), D.rank = r ∧ Surjective p := by
  obtain ⟨D,q,e,hq⟩ := h
  refine ⟨D, ha.desc q, e, fun a => ?_⟩
  obtain ⟨x, rfl⟩ := hq a
  exact ⟨_, ha.desc_proj q x⟩

theorem wt_le (h : Covered r A) (ha : v.Killed t A) (hw : v.BaseLaw w) (ht : 0 ≤ t) :
    w A ≤ t*r := by
  obtain ⟨D,p,rfl,hp⟩ := h.from_R ha
  exact (hw.slice.wt_le_of_surjective (v.isLocal_R ..) p hp).trans_eq <|
    (hw.R ..).trans (by rw [max_eq_left ht])

theorem red (h : Covered r A) (v : P.BarePlace) (t : ℝ) :
    Covered r ((v.red t).obj A) := h.quot _ (v.proj_surjective t A)

theorem ideal (h : Covered r A) (v : P.BarePlace) (t : ℝ) :
    Covered r (v.ideal t A).sub :=
  h.sub_short (v.ideal t A).short (v.killed_red t A).vol

end Covered

theorem killed_half (ha : v.Killed t A) (ht : 0 ≤ t) :
    v.Killed (t/2) (v.ideal (t/2) A).sub :=
  (v.killed_ideal (div_nonneg ht zero_le_two) (div_nonneg ht zero_le_two) (add_halves t).symm A).mpr ha

theorem split (hx : v.IsLocal X) (hw : v.BaseLaw w) (d : ℝ) :
    w (v.ideal d X).sub + w ((v.red d).obj X) = w X :=
  hw.short hx (v.ideal d X).short

end

/-! ## Extreme bound -/

variable (he : w ∈ (states v).extremePoints ℝ)
include he

private theorem context_scaled (hx : v.Killed t X) (ht : 0 ≤ t)
    {f : A ⟶ₒ B} {g : B ⟶ₒ C} (hs : f.Short g) (hb : v.Killed (t/2) B) :
    w (v.ideal (t/2) X).sub * w A ≤
      t/2 * (cost w X B - cost w X C) := by
  have hw : v.StateLaw w := he.1
  let d := t/2
  let I := (v.ideal d X).sub
  have hd : 0 ≤ d := div_nonneg ht zero_le_two
  have hi : v.Killed d I := killed_half hx ht
  have ha := (hb.of_injective _ hs.injective).isLocal
  let c := envelope w I (v.R 1 P.unit)
  have h0 : w I ≤ c*d := by
    have h := cost_le_env (X := I) hw (v.isLocal_R d P.unit)
    rw [cost_R hw, env_prop he hi.isLocal (v.isLocal_R ..),
      ← hw.iso hi.projIso, hw.R d, max_eq_left hd, Bundle.rank_unit, mul_one, mul_one] at h
    exact h
  have h1 : c*w A ≤ cost w X B - cost w X C :=
    (env_prop he hi.isLocal ha).symm.trans_le (envelope_context hw hd hx.isLocal hs hb)
  calc
    _ ≤ c*d*w A := mul_le_mul_of_nonneg_right h0 (hw.nonneg ha)
    _ = d*(c*w A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hd

omit he [P.Tensor] [v.IsMonoidal] in
private theorem kernel_cover {r : ℝ} (hh : Covered r B) (hy : v.Killed t Y)
    (q : B ⟶ₒ Y) (hq : Surjective q) :
    q.ker.incl.Short q ∧ Covered r q.ker.sub := by
  have hs : q.ker.incl.Short q := ⟨q.ker.incl_injective, q.ker.range_incl, hq⟩
  exact ⟨hs, hh.sub_short hs hy.vol⟩

variable {r : ℝ}

private theorem upper_half (hx : v.Killed t X) (ht : 0 ≤ t)
    (hy : v.Killed (t/2) Y) (hr : Covered r Y) :
    t * cost w X Y ≤ (w X - v.midDefect w t X)*w Y + t*r*v.midDefect w t X := by
  have hw : v.StateLaw w := he.1
  obtain ⟨D,q,rfl,hq⟩ := hr.from_R hy
  have hs := (kernel_cover (.interval ..) hy q hq).1
  have h := context_scaled he hx ht hs (v.killed_R ..)
  have hk := eq_sub_of_add_eq (hw.short (v.isLocal_R ..) hs)
  rw [hk, hw.R, max_eq_left (div_nonneg ht zero_le_two), cost_R hw] at h
  rw [midDefect, ← split hx.isLocal hw.toBaseLaw (t/2)]
  linarith only [h]

private theorem upper (hx : v.Killed t X) (ht : 0 ≤ t)
    (hy : v.Killed t Y) (hr : Covered r Y) :
    t * cost w X Y ≤ (w X - v.midDefect w t X)*w Y + 2*t*r*v.midDefect w t X := by
  have hw : v.StateLaw w := he.1
  have hs : cost w X Y ≤ cost w X (v.ideal (t/2) Y).sub + cost w X ((v.red (t/2)).obj Y) :=
    cost_short hw hx.isLocal (v.ideal (t/2) Y).short
  apply (mul_le_mul_of_nonneg_left hs ht).trans
  rw [mul_add]
  apply (add_le_add (upper_half he hx ht (killed_half hy ht) (hr.ideal ..))
    (upper_half he hx ht (v.killed_red _ Y) (hr.red ..))).trans_eq
  rw [← split hy.isLocal hw.toBaseLaw (t/2)]
  ring

private theorem upper' (hx : v.Killed t X) (ht : 0 < t)
    (hy : v.Killed t Y) (hr : Covered r Y) :
    t * cost w X Y - w X * w Y ≤ 3*t*r*v.midDefect w t X := by
  have hw : v.StateLaw w := he.1
  have hd : 0 ≤ v.midDefect w t X := by
    have h := upper he hx ht.le (v.killed_R t P.unit) (Covered.interval ..)
    rw [cost_R hw, ← hw.iso hx.projIso, hw.R, max_eq_left ht.le, Bundle.rank_unit] at h
    exact nonneg_of_mul_nonneg_right (by linarith only [h]) ht
  linarith only [upper he hx ht.le hy hr, mul_nonneg hd (hw.nonneg hy.isLocal),
    mul_nonneg (mul_nonneg ht.le hr.nonneg) hd]

public theorem extreme_midLaw : v.MidLaw w := by
  have hw : v.StateLaw w := he.1
  refine ⟨hw, ?_⟩
  intro t ht X Y hx hy D q hq
  rw [hw.iso (X.braid Y)]
  have hr := Covered.interval v t D
  change |t * cost w X Y - _| ≤ _ * v.midDefect w t X
  refine abs_le.mpr ⟨?_, upper' he hx ht hy (hr.quot q hq)⟩
  obtain ⟨hs, hk⟩ := kernel_cover hr hy q hq
  have h := upper' he hx ht ((v.killed_R ..).sub _) hk
  have hs' := mul_le_mul_of_nonneg_left (cost_short hw hx.isLocal hs) ht.le
  rw [cost_R hw, ← hw.iso hx.projIso] at hs'
  rw [eq_sub_of_add_eq (hw.short (v.isLocal_R ..) hs), hw.R, max_eq_left ht.le] at h
  linarith only [hs', h]

end OAI.NumberTheory.BSD.LocalEval
