module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Rates
public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.BySteps
import OAI.NumberTheory.Langlands.Profile.Weight
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Group.Prod

/-!
# Charging an initial shape via a chain of relative rectangles

The chain has active profile g decreasing, coefficient profile f increasing.
Each primal jet contains all compatible rectangles, hence covers the shape.
On taking successive intersections the price increment can be charged to
a budget density. A book of densities for the parameterized chain gives
a final upper estimate with telescoping errors.
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open scoped unitInterval

variable {F : Frame G} {E : Profile G → ℝ≥0∞} {c : Profile G} {w : ℝ}
variable {R : Room E w} {h : Shape(G)}

private theorem covers_of_compatible (cc : Continuous c) (hh : ShapeBound c h) {X : R.Cut}
    (compat : ∀ (a b : Profile G), Continuous a → Continuous b → a ≤ c → b ≤ c →
      (∀ x y, h (x,y) ≤ scale x * a x + scale y * b y) → R.rect .x a b X) :
    R.Covers c h X := by
  have both (i : Axis) (a b : Profile G) (ca : Continuous a) (cb : Continuous b)
      (ac : a ≤ c) (bc : b ≤ c)
      (cov : ∀ x y, h (i.pair x y) ≤ scale x * a x + scale y * b y) :
      R.rect i a b X := by
    cases i
    · exact compat _ _ ca cb ac bc cov
    · exact R.flip.mp (compat _ _ cb ca bc ac fun x y => (cov y x).trans_eq (add_comm ..))
  have cap (i : Axis) (x y) : h (i.pair x y) ≤ scale y*c y := by
    cases i
    · exact hh.cap .y y x
    · exact hh.cap .x y x
  constructor
  · intro i
    exact both i 0 c continuous_const cc bot_le le_rfl (fun x y => by simpa using cap i x y)
  · intro i y t δ _ hδ
    have ch := hh.cont
    let K := insert (1 : TimeGroup G) (tsupport c)
    have k : IsCompact K := c.hasCompactSupport.isCompact.insert _
    let d (z x) := h (i.pair x z) - h (i.pair x y)
    let v z := sSup (d z '' K)
    have cv : Continuous v := k.continuous_sSup (by
      change Continuous (fun z : TimeGroup G × TimeGroup G => d z.1 z.2)
      unfold d
      fun_prop)
    have vy : v y ≤ 0 := by
      refine csSup_le ((insert_nonempty ..).image _) ?_
      rintro _ ⟨x,_,rfl⟩
      exact sub_nonpos.mpr le_rfl
    let u z := (v z + scale y*t - δ) / scale z
    let g z := min (c z) (max (u z) 0)
    have cu : Continuous u := by unfold u; fun_prop (disch := simp [scale_ne_zero])
    have cg : Continuous g := by unfold g; fun_prop
    have gn z : 0 ≤ g z := le_min (c.nonneg z) (le_max_right ..)
    let b : Profile G := ⟨g,c.isSignal.of_norm_le_norm cg.measurable (fun z => by
      rw [Real.norm_of_nonneg (gn z),Profile.norm_apply]
      exact min_le_left ..),gn⟩
    have bc : b ≤ c := fun _ => min_le_left ..
    refine ⟨b,bc,both i _ b ?_ cg (slice_le ch _ _ _ _) bc ?_,?_⟩
    · simp_rw [funext (slice_apply (c := c) ch i y t δ)]
      fun_prop (disch := simp [scale_ne_zero])
    · intro x z
      let a := slice c h i y t δ
      rcases lt_or_ge (a x) (c x) with ax|ax
      swap
      · exact (hh.cap i x z).trans ((mul_le_mul_of_nonneg_left ax (scale_pos x).le).trans
          (le_add_of_nonneg_right (mul_nonneg (scale_pos z).le (b.nonneg z))))
      rcases lt_or_ge (b z) (c z) with bz|bz
      swap
      · exact (cap i x z).trans ((mul_le_mul_of_nonneg_left bz (scale_pos z).le).trans
          (le_add_of_nonneg_left (mul_nonneg (scale_pos x).le (a.nonneg x))))
      have xk : x ∈ K := mem_insert_of_mem _ (subset_tsupport c ((a.nonneg x).trans_lt ax).ne')
      have p : h (i.pair x z) - h (i.pair x y) ≤ v z := by
        have cts : Continuous (d z) := by unfold d; fun_prop
        exact le_csSup (k.image cts).bddAbove (mem_image_of_mem _ xk)
      have aux (A C D S : ℝ) (s : 0 < S) (l : A < C)
          (eq : A = min C (max (D/S) 0)) : D ≤ S*A := by
        rw [mul_comm, ← div_le_iff₀ s]
        exact (le_max_left _ (0 : ℝ)).trans ((min_le_iff.mp eq.ge).resolve_left l.not_ge)
      have lo := aux _ _ _ _ (scale_pos x) ax (slice_apply ch ..)
      have hi := aux _ _ (v z + scale y*t - δ) _ (scale_pos z) bz rfl
      change _ ≤ scale x * a x + _
      linarith only [lo,hi,p]
    · have uy : u y < t := by unfold u; rw [div_lt_iff₀ (scale_pos y)]; linarith
      filter_upwards [((cu.comp continuous_fst).continuousAt.eventually_lt
        continuous_snd.continuousAt uy)] with z hz
      exact min_le_of_right_le (max_le_max hz.le le_rfl)

/-- A relative-chain upper estimate with error scale `Q`. -/
structure Trial (F : Frame G) (E : Profile G → ℝ≥0∞) (c : Profile G)
    (w : ℝ) (h : Shape(G)) (n : ℕ) (Q : ℝ) where
  δ : ℝ
  pos : 0 < δ
  g : I → Profile G
  f : I → Profile G
  fitsG (t) : Fits w (g t)
  fitsF (t) : Fits w (f t)
  boundG (t) : g t ≤ c
  boundF (t) : f t ≤ c
  down : Antitone g
  up : Monotone f
  start : f 0 = 0
  stop : g 1 = 0
  inner (t x r) : 0 < g t x → 0 < f t r →
    g t x + scale r * f t r + δ ≤ h (x, r*x) / scale x
  chargeG (t) : charge E w (g t) ≤ Q
  chargeF (t) : charge E w (f t) ≤ (∫ r, F.dir (f t) r ∂kappa G) + Q
  int (t) : Integrable (F.dir (f t)) (kappa G)
  book : I → TimeGroup G → TimeGroup G → ℝ
  step {t v : I} : t ≤ v → v.val - t.val ≤ δ →
    ∀ x r, scale x * (g t x - g v x) * F.dir (f t) r
      - n * g v x * (f v r - f t r) ≤ book v x r - book t x r
  refund (x r) : book 1 x r - book 0 x r ≤
    F.bill .y h (x,r*x) - n * volumeDensity h (x,r*x) + 3 * c x * c r

namespace Trial

variable {n : ℕ} {Q : ℝ} (T : Trial F E c w h n Q)

private theorem covers (cc : Continuous c) (hh : ShapeBound c h) (hc : c.mass < w)
    (R : Room E w) (t : I) :
    R.Covers c h (R.jet (T.g t) (T.f t)) := by
  apply covers_of_compatible cc hh
  intro a b ca cb ac bc cov
  apply R.compare (T.fitsG t) (T.fitsF t) ca cb
    ((Profile.mass_le_mass ac).trans_lt hc) ((Profile.mass_le_mass bc).trans_lt hc) T.pos
  intro x r ax fr
  have hi : T.g t x + scale r*T.f t r + T.δ ≤ a x + scale r*b (r*x) := by
    apply (T.inner t x r ((a.nonneg x).trans_lt ax) fr).trans
    rw [div_le_iff₀ (scale_pos x)]
    exact (cov ..).trans_eq (by rw [scale_mul]; ring)
  linarith

private def value (t : I) (X : R.Cut) : ℝ :=
  R.price n X - (T.g t).moment*charge E w (T.f t)
    - ((T.f t).mass + (T.g 0).moment - (T.g t).moment)*Q

private def Good (R : Room E w) (t : I) : Prop :=
  ∃ X, R.Covers c h X ∧ R.jet (T.g 0) (T.f t) ≤ X ∧
    X ≤ R.jet (T.g t) (T.f t) ∧
    Costs (joint G) (T.value t X) (fun z => T.book t z.1 z.2 - T.book 0 z.1 z.2)

private theorem scale_int (p : Profile G) :
    Integrable (fun x => scale x * p x) (kappa G) := by
  convert (p.weight 1).integrable using 1
  ext x
  simp [scale]

private theorem charge_step {t v : I} (l : t ≤ v) (tiny : v.val-t.val ≤ T.δ)
    (X Y : R.Cut)
    (s : R.price n Y + R.price n (R.jet (T.g v) (T.f t)) ≤
      R.price n X + R.price n (R.jet (T.g v) (T.f v))) :
    Costs (joint G) (T.value v Y - T.value t X)
      (fun z => T.book v z.1 z.2 - T.book t z.1 z.2) := by
  rw [R.jet_price (T.fitsG v) (T.fitsF t), R.jet_price (T.fitsG v) (T.fitsF v)] at s
  have a := mul_le_mul_of_nonneg_left (T.chargeG v)
    (sub_nonneg.mpr (Profile.mass_le_mass (T.up l)))
  have b := mul_le_mul_of_nonneg_left (T.chargeF t)
    (sub_nonneg.mpr (Profile.moment_le_moment (T.down l)))
  have e : T.value v Y - T.value t X ≤
      ((T.g t).moment - (T.g v).moment) * (∫ r, F.dir (T.f t) r ∂kappa G)
      + ((-n:ℝ)*(T.g v).mass) * ((T.f v).mass - (T.f t).mass) := by
    unfold value
    linarith only [a,b,s]
  have p := Costs.integral_prod ((scale_int (T.g t)).sub (scale_int (T.g v))) (T.int t)
  have q := Costs.integral_prod ((T.g v).integrable.const_mul (-n:ℝ))
    ((T.f v).integrable.sub (T.f t).integrable)
  rw [integral_sub' (scale_int (T.g t)) (scale_int (T.g v))] at p
  rw [integral_const_mul, integral_sub' (T.f v).integrable (T.f t).integrable] at q
  refine (p.add q).mono e (fun z => ?_)
  simp only [Pi.sub_apply, ← mul_sub, neg_mul, ← sub_eq_add_neg]
  exact T.step l tiny _ _

private theorem good_step (cc : Continuous c) (hh : ShapeBound c h) (hc : c.mass < w)
    {t v : I} (l : t ≤ v) (tiny : v.val-t.val ≤ T.δ) (ht : T.Good R t) : T.Good R v := by
  let J a b := R.jet (T.g a) (T.f b)
  have cross {a b d e} (h : a ≤ b) (k : d ≤ e) : J a d ⊔ J b e = J b d :=
    R.cross (T.fitsG _) (T.fitsG _) (T.fitsF _) (T.fitsF _) (T.down h) (T.up k)
  obtain ⟨X,cX,lo,hi,P⟩ := ht
  have ov : (0:I) ≤ v := v.property.1
  have eq : X ⊔ J v v = J v t :=
    le_antisymm ((sup_le_sup hi le_rfl).trans_eq (cross l l))
      ((cross ov l).symm.trans_le (sup_le_sup lo le_rfl))
  have s := R.submod n X (J v v)
  rw [eq] at s
  have cov := cX.sup (T.covers cc hh hc R v) hh.cont hh.cont
  rw [sup_idem] at cov
  refine ⟨X ⊓ J v v,cov,le_inf ?_ ?_,inf_le_right,?_⟩
  · exact (sup_eq_left.mp (cross (le_refl 0) l)).trans lo
  · exact sup_eq_right.mp (cross ov le_rfl)
  · refine (P.add (T.charge_step l tiny _ _ s)).mono (by linarith) ?_
    intro z
    linarith

private theorem good_one (cc : Continuous c) (hh : ShapeBound c h) (hc : c.mass < w)
    (R : Room E w) : T.Good R 1 := by
  have zero : T.Good R 0 := by
    refine ⟨_,T.covers cc hh hc R 0,le_rfl,le_rfl, Costs.zero.mono ?_ (fun _ => by simp)⟩
    unfold value
    rw [R.jet_price (T.fitsG _) (T.fitsF _), T.start]
    simp
  apply by_steps (fun a b => T.Good R a → T.Good R b) (fun _ => id)
    (fun _ _ _ p q => q ∘ p) _ zero
  intro r
  have ct : Continuous (fun p : I × I => p.2.val - p.1.val) := by fun_prop
  filter_upwards [(ct.tendsto (r,r)).eventually (ge_mem_nhds (show r.val-r.val < T.δ by
    simpa using T.pos))] with p tiny l
  exact T.good_step cc hh hc l.le tiny

include T in
/-- Triangle cheapness estimate at the target penalty. -/
theorem estimate (cc : Continuous c) (hh : ShapeBound c h) (hc : c.mass < w)
    (R : Room E w) (hq : 0 ≤ Q) {err : ℝ}
    (he : (c.mass+c.moment)*Q + 3*c.mass*c.mass ≤ err) :
    ∃ X, R.Covers c h X ∧ Costs (joint G) (R.price n X - err)
      (fun z => F.bill .y h z - n * volumeDensity h z) := by
  obtain ⟨X,hX,-,-,P⟩ := T.good_one cc hh hc R
  have v : R.price n X - err ≤ T.value 1 X + (-3)*c.mass*c.mass := by
    unfold value
    rw [T.stop,Profile.moment_zero]
    have e := add_le_add (Profile.mass_le_mass (T.boundF 1))
      (Profile.moment_le_moment (T.boundG 0))
    linarith only [he,mul_le_mul_of_nonneg_right e hq]
  have errP := Costs.integral_prod (c.integrable.const_mul (-3)) c.integrable
  rw [integral_const_mul] at errP
  have pay := (P.add errP).pull (measurePreserving_prod_div (kappa G) (kappa G))
  refine ⟨X,hX,pay.mono v (fun z => ?_)⟩
  have i := T.refund z.1 (z.2 / z.1)
  rw [div_mul_cancel, Prod.mk.eta] at i
  dsimp only
  linarith only [i]

end Trial
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
