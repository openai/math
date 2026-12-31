module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Flow.ScaleAPI
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Good.SpecUnique
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify.Lens
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Flow and marking compatibility under degree scaling

We use two features of the resize by c on evaluated systems:

* It identifies displays and strips after adjusting heights.
  Thus flow contact transfers; play generators satisfy `Marking.Resizes`.
* It preserves joint Jensen, in the sense that `Resizes` is sufficient to transfer
  joint validity. Indeed variables in the rescaled test come from the old hull,
  and whole words lift similarly on the given open set.

Here modulo back-transport of evaluations (`BackEval`) plus shorter-range API
dependencies; see Sibling `Close`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify
open Arith
open scoped Ac

variable {R : Arith} {v : R.Place} {X : R.Bundle} {c : {x : ℝ // 0 < x}}

section Window

variable {w : (R.scale c).Place} {d : {x : ℝ // 0 < x}} {a b a' b' : ℝ}
  (h : v.Scales w d)

private theorem shadow_scale (A : R.Bundle) {L : Form A.gen} (hle : L ≤ A.form) :
    A.shadow L = (A.scale c).shadow (L.scale c) := by
  have eq := ((A.scale c).shadow_reframe (L.rep.scale c) (.refl _) (A.fromForm hle)
    (A.map_fromForm hle)).2
  erw [Form.reframe_refl (L.rep.scale c).form, Bundle.form_scale, Form.form_rep] at eq
  exact (A.range_fromForm hle).symm.trans eq.symm

set_option backward.isDefEq.respectTransparency.types false in
private theorem part_scale (hb : d * b = b') {x : v.Lat X} (hx : x ≤ v.scalarLat X b) :
    (h.lat x).part b' = (h.shiftIso hb X.obj).hom.push (x.part b) := by
  let A := X.shift v b
  let B := (X.scale c).shift w b'
  change B.shadow (x.form.scale c) = _root_.OAI.NumberTheory.Langlands.Mor.push _ (A.shadow _)
  have hle := Place.Lat.le_scalarLat_iff.mp hx
  have hle' : x.form.scale c ≤ (A.scale c).form :=
    (Form.scale_le_scale c _ _).mpr hle
  erw [shadow_scale (c := c) A hle, (A.scale c).push_shadow hle' B (.refl _) _
    (h.map_shift_hom hb X)]
  erw [Form.reframe_refl (x.form.scale c)]

private theorem grow_scale (ha : d * a = a') (hb : d * b = b')
    (X : R.Bundle) (W : Sb (v.reduce a b X.obj)) :
    h.lat (v.grow a b X W) = w.grow a' b' (X.scale c)
      ((h.reduceIso ha hb X.obj).hom.push W) := by
  have sc : h.lat (v.scalarLat X b) = w.scalarLat (X.scale c) b' := by
    subst b'
    exact h.lat_shift 0 b
  have hx := v.grow_upper a b X W
  refine (Place.Lat.part_inj ((h.lat.monotone hx).trans_eq sc) (w.grow_upper _ _ _ _)).mp ?_
  erw [part_scale h hb hx, Place.part_grow, Place.part_grow]
  erw [← (h.shiftIso hb X.obj).hom_epic.push_pull ((w.proj ..).pull _), ← Mor.seq_pull,
    h.proj_square ha hb, Mor.seq_pull, (h.reduceIso ha hb X.obj).hom_monic.pull_push]
  rfl

private theorem strip_scale [HaveCanSpec] [Full R] [Full (R.scale c)]
    (ha : d * a = a') (hb : d * b = b') (X : R.Bundle) (V : X.Cut) :
    h.lat (v.canSpec.strip a b X V) = w.canSpec.strip a' b' (X.scale c) V := by
  have eq : w.canSpec = v.canSpec.scale h :=
    Specialization.Good.unique inferInstance inferInstance
  erw [Specialization.strip, Specialization.strip, grow_scale h ha hb, eq,
    v.canSpec.scale_sp h ha hb]
  rfl

end Window

section Resize

variable {C : Ac} [Tensor C] [Rows C] {S T : LMS C} {r : ℝ} {A : Row C}
    (f : LMS.Resize (0 : S.Section) r T)

theorem resize_rank (x : S A) : rk (f x) = r * rk x := by
  rw [f.rk_eq, LMS.Section.zero_apply, LMS.rk_zero, sub_zero]

theorem resize_gap (x y : S A) : gap (f x) (f y) = r * gap x y := by
  rw [gap, ← f.map_inf, resize_rank, resize_rank, ← mul_sub]
  rfl

end Resize

variable [LMS.RevalueAPI.{0}] {p : Nat.Primes} {F : GField} {ι : F →+* Cp p}
  {a : Scope} {r : Request F}

section Screen

variable {hx : 0 < X.rank} {e : v.Eval} {e' : (v.scale c).Eval}
    (len : ∀ X, e'.len X = c * e.len X)

private def res (x : Screen e X hx) : Screen e' (X.scale c) hx :=
  ⟨(v.scales_scale c).resizeEval e e' len x.val⟩

private theorem res_rank (x : Screen e X hx) : rk (res len x) = c * rk x := by
  rw [Weight.rk_def, Weight.rk_def, mul_left_comm (c : ℝ)]
  exact congrArg ((X.row hx).dim * ·) (resize_rank _ x.val)

private theorem res_gap (x y : Screen e X hx) :
    gap (res len x) (res len y) = c * gap x y := by
  rw [Weight.gap_eq_mul, Weight.gap_eq_mul, mul_left_comm (c : ℝ)]
  exact congrArg ((X.row hx).dim * ·) (resize_gap _ x.val y.val)

private theorem res_pt (x : v.Lat X) :
    res len (showPt e hx x) = showPt e' hx ((v.scales_scale c).lat x) :=
  Weight.ext ((v.scales_scale c).resizeEval_pt e e' len (A := X.row hx) x)

private theorem display (s : Stream p v X) y t :
    res len (s.display e hx y ((Glass.scale c).d * t)) = (s.scale c).display e' hx y t := by
  have hd : (Glass.scale c).d * t = t/c := inv_mul_eq_div _ _
  rw [hd, Stream.display, res_pt, Stream.Y, grow_scale _ (mul_zero _)
    (mul_div_cancel₀ t c.2.ne')]
  rfl

include len in
private theorem meets_scale [HaveCanSpec] [Full R] [Full (R.scale c)]
    {s : Stream p v X} {q : Target F X} {q' : Target F (X.scale c)}
    (h : s.Meets e hx ι ((Glass.scale c).request r) q (deep _ (Glass.scale c).depth_pos a) 0)
    (hm : q'.mass = q.mass) (hl : ∀ k h u, q'.level k h u = q.level k h u) :
    (s.scale c).Meets e' hx ι r q' a 0 := by
  refine regrade _ c.2.le h (request_rate ..) rfl rfl (mul_zero _).symm ?_
    (res len) (res_rank len) (res_gap len) (display len s) ?_
  · change q'.mass = (c : ℝ) * ((c : ℝ)⁻¹) * q.mass
    rw [hm, mul_inv_cancel₀ c.2.ne', one_mul]
  · intro k h u t
    dsimp only [Target.schedule]
    have ht : c * ((Glass.scale c).d * t) = t := mul_inv_cancel_left₀ c.2.ne' _
    rw [res_pt, strip_scale _ (mul_zero _) ht, hl]

end Screen

section Flow

variable {B : Base} [B.Regular] [B.R.GroupingKit] {s : Spindle B.R} {d : Flow B s}
  {T : PlaceTower} {e : (B.prime p).Eval} {e' : ((B.scale c).prime p).Eval}

omit [LMS.RevalueAPI.{0}] in
private theorem back_allowed (len : ∀ X, e'.len X = c * e.len X) {w}
    (ha : Flow.Allowed (B.scale c) T w e' ι r) :
    Flow.Allowed B T w e ι ((Glass.scale c).request r) := by
  have hf := request_fit (Glass.scale c) ha.fits
  rw [show (Glass.scale c).a * w = w by exact one_mul _] at hf
  refine ⟨?_, hf, ha.uniform⟩
  obtain ⟨n, h, u, pick, hι⟩ := ha.match_path
  refine ⟨n, h, u, ?_, hι⟩
  by_contra nope
  let v := B.place (T.K n) (.finite u)
  let X := (v.scale c).window 0 1
  have pos : 0 < e'.len X := pick
  have loc : v.IsLocal X := ((v.scales_scale c).isLocal_iff X).mp ((v.scale c).isLocal_window ..)
  have z := (B.subsector_prime u.2).eval.len_eq_zero nope loc
  rw [len, z, mul_zero] at pos
  exact (lt_irrefl _ pos).elim

private theorem resize_mark :
    Marking.Resizes B c (d.marking T) ((d.scale c).marking T) := by
  intro p e e' len S U hu D y hy
  cases hy with
  | @play w F ι r cue a _ ok hx hc =>
    let cue₀ : Cue p := ⟨cue.y, fun z => (Glass.scale c).d * cue.t z⟩
    have hc₀ : cue₀.Good S U (deep _ (Glass.scale c).depth_pos a) :=
      ⟨hc.reg, hc.harm.const_mul _, fun hz => hc.thick hz, fun hz =>
        deep_mem _ (hc.height hz)⟩
    have hx₀ : 0 < (s.X w).rank := hx
    have h := d.visible (back_allowed len ok) hx₀ _ hu hc₀
    refine ⟨_, _, Marking.le_hull _ _ _ _ _ _ h, Row.Iso.refl _, fun z _ => ?_⟩
    rw [LMS.act_refl]
    exact congrArg Weight.val (display (v := B.prime p) (c := c) (hx := hx₀) len
      (d.stream w p ι _) (cue.y z) (cue.t z))

end Flow

@[expose] def BackEval : Prop :=
  ∀ (R : Arith) (v : R.Place) (c : {x : ℝ // 0 < x}) (e' : (v.scale c).Eval),
    ∃ e : v.Eval, ∀ X, e'.len X = c * e.len X

omit [LMS.RevalueAPI.{0}] in
theorem scaleAPI_of_back [HaveCanSpec] (kit : ∀ R, GroupingKit R) (back : BackEval) :
    Flow.ScaleAPI where
  good := by
    intro _ B _ _ s d T c _ _ _ gd
    let := kit B.R
    refine ⟨⟨?_⟩, resize_mark⟩
    intro p F w e' ι r ha hx a
    obtain ⟨e, len⟩ := back B.R (B.prime p) c e'
    refine meets_scale (v := B.prime p) len (gd.meets (back_allowed len ha) hx _) ?_ ?_
    · change r.mean = Request.mean _
      rw [request_mean]
      exact (one_mul _).symm
    · intro k h u
      dsimp only [Spindle.target]
      rw [request_level]; rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify
open Arith BLine

/-! The two row categories identify tautologically; convert through the
pullback in `resizeEval` once, at the level of single operations. -/

variable {R : Arith} {c : {x : ℝ // 0 < x}} {S : LMS R.B} {T : LMS (R.scale c).B}
  (f : LMS.Resize (0 : S.Section) c.1 (T.pull (R.scaleRow c)))
  {A B : Row (R.scale c).B}

private def old (A : Row (R.scale c).B) : Row R.B := A.bdl.unscale.row A.dim_pos

private def oldIso (i : A.Iso B) : (old A).Iso (old B) :=
  ⟨⟨i.hom, i.inv, i.hom_inv, i.inv_hom⟩, rfl⟩

private def send (A : Row (R.scale c).B) (x : S (old A)) : T A := f x

private theorem onto : Function.Surjective (send f A) := f.surjective

private theorem act (i : A.Iso B) (x : S (old A)) :
    send f B (S.act (oldIso i) x) = T.act i (send f A x) :=
  f.map_act _ x

private theorem bop (h : A.Same B) (x : S (old A)) (y : S (old B)) :
    send f h.sum (S.sum (Row.bdl_same ..) x y) = T.sum h (send f A x) (send f B y) := by
  have e := f.map_sum (Row.bdl_same ..) x y
  rw [LMS.pull_sum, scaleRow_sumIso] at e
  exact e.trans (T.act_refl (T.sum h (send f A x) (send f B y)))

private theorem tens (x : S (old A)) (y : S (old B)) :
    send f (A * B) (S.mul x y) = T.mul (send f A x) (send f B y) :=
  (f.map_mul x y).trans (T.act_refl (T.mul (send f A x) (send f B y)))

private theorem slide (x : S (old A)) (r) :
    send f A (shift x ((c : ℝ)⁻¹ * r)) = shift (send f A x) r := by
  have h := f.map_shift x ((c : ℝ)⁻¹ * r)
  rw [mul_inv_cancel_left₀ c.2.ne'] at h
  exact h

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {U : Set (BLine K)} {g : Rack.Gens S K} {g' : Rack.Gens T K}

private theorem words
    (lift : ∀ {A} {y}, y ∈ g' A → ∃ x ∈ g (old A), ∀ z, pt z ∈ U → send f A (x z) = y z)
    {p : BLine K} {y : K → T A} (hy : Jensen.Expr T (HarmAt p) g' y) :
    ∃ x, Jensen.Expr S (HarmAt p) g x ∧ ∀ z, pt z ∈ U → send f A (x z) = y z := by
  induction hy with
  | var h =>
    obtain ⟨x, hx, ex⟩ := lift h
    exact ⟨_, .var hx, ex⟩
  | const y =>
    obtain ⟨x, rfl⟩ := onto f y
    exact ⟨_, .const x, fun _ _ => rfl⟩
  | act i _ ih =>
    obtain ⟨x, hx, ex⟩ := ih
    exact ⟨_, .act (oldIso i) hx, fun z hz => by rw [act, ex z hz]⟩
  | sum h _ _ ih jk =>
    obtain ⟨x, hx, ex⟩ := ih
    obtain ⟨y, hy, ey⟩ := jk
    exact ⟨_, .sum (Row.bdl_same ..) hx hy, fun z hz => by rw [bop, ex z hz, ey z hz]⟩
  | mul _ _ ih jk =>
    obtain ⟨x, hx, ex⟩ := ih
    obtain ⟨y, hy, ey⟩ := jk
    exact ⟨_, .mul hx hy, fun z hz => by rw [tens, ex z hz, ey z hz]⟩
  | shift hh _ ih =>
    obtain ⟨x, hx, ex⟩ := ih
    exact ⟨_, .shift (hh.const_mul ((c : ℝ)⁻¹)) hx, fun z hz => by rw [slide, ex z hz]⟩

private theorem carry [IsAlgClosed K] [CompleteSpace K] (h : Jensen.On S U g) (hu : IsOpen U)
    (lift : ∀ {A} {y}, y ∈ g' A → ∃ x ∈ g (old A), ∀ z, pt z ∈ U → send f A (x z) = y z) :
    Jensen.On T U g' := by
  have near {p} (hp : p ∈ U) : ∀ᶠ z in p.cn, pt z ∈ U :=
    (tendsto_pt_cn p).eventually (hu.eventually_mem hp)
  constructor
  · intro A y hy
    obtain ⟨x, hx, ex⟩ := lift hy
    constructor
    · intro z hz
      have lip : LipschitzWith ⟨c, c.2.le⟩ (send f A) :=
        .of_dist_le_mul (fun x y => (f.dist_eq x y).le)
      refine (lip.continuous.continuousAt.comp ((h.reg hx).cont z hz)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_pt.continuousAt.eventually (hu.eventually_mem hz)]
        with z hz using (ex z hz).symm
    · intro p hp
      obtain ⟨M, hm⟩ := (h.reg hx).bounded p hp
      refine ⟨c * M, ?_⟩
      filter_upwards [near hp, hm] with z hz hm
      rw [← ex z hz]
      exact (f.dist_zero (x z)).trans_le (mul_le_mul_of_nonneg_left hm c.2.le)
  · intro A y hy
    obtain ⟨x, hx, ex⟩ := lift hy
    refine ((h.rank hx).const_mul c).congr (fun p hp => ?_)
    filter_upwards [near hp] with z hz
    rw [← ex z hz]
    exact (resize_rank f (x z)).symm
  · intro p hp A y hy t
    obtain ⟨x, hx, ex⟩ := words f lift hy
    obtain ⟨u, rfl⟩ := onto f t
    refine ((h.test hp hx u).const_mul c.2.le).congr ?_
    filter_upwards [near hp] with z hz
    rw [← ex z hz]
    exact (resize_gap f (x z) u).symm

theorem markAPI_of_back [Marking.HullAPI] (back : BackEval) : Marking.ScaleAPI where
  resize := by
    intro _ P c _ _ m n p hm hj e' S U hu
    obtain ⟨e, len⟩ := back P.R (P.prime p) c e'
    let f := ((P.prime p).scales_scale c).resizeEval e e' len
    apply carry f (Marking.HullAPI.jointAt hj e hu) hu.isOpen
    intro D y hy
    obtain ⟨A, x, hx, i, ex⟩ := hm len hu hy
    let io : A.Iso (old D) := oldIso i
    exact ⟨_, Rack.Word.act io hx, fun z hz => (act f i (x z)).trans (ex z hz)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify
