module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveScreenCenterKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitudeHol

/-!
# Latitude averages and two integrations by parts

For the radiation pattern in the center convolution argument.
The latitude average continues smoothly through the pole: averaging
restores even parity in transverse radius, then Seeley desingularizes
the square root. Leads to oscillatory integral estimates entirely in
the zoom field (translations and temporal primitives instead of
frequency-local Hankel estimates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal use in a single solver; keep a uniform environment through
-- calculations using the same set of APIs.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

namespace Screen.Pulse.Center

open ZoomCalc

variable [Zoom]

abbrev strip : Set K := Set.Icc (-1) 1

def north : KS2 := ⟨unit 2, by simp [unit]⟩

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {X Y : Type} [Reps X Y]

variable [ArcTheory] [GenericTheory] [KCartDiff] [IntegrationTheory]
  [KAreaRender] [KAreaSym] [KAreaPolar] [KAnnulus] [KGeom] [KSee] [KSeeGeometry] [ElemTheory]
def merid (a : KS2) (v θ : K) :=
  Swing.act north a (KS2.longitude θ v)

def circle (a : KS2) (f : KS2 → B) (v : K) :=
  ∫ᶻ θ in 0..2 * K.pi, f (merid a v θ)

def lat (a : KS2) (f : KS2 → B) :=
  Seeley.extendZ (Seeley.inwardIcc (-1) 1) (circle a f)

theorem merid_dot (a : KS2) {v} (hv : v ∈ strip) (θ) :
    a.val ⬝ᵥ (merid a v θ).val = v := by
  rw [merid, Swing.dot_act]
  simp only [north, unit, single_dotProduct, one_mul, KS2.longitude_z _ (abs_le.mpr hv)]

theorem merid_north (a : KS2) (θ) : merid a 1 θ = a := by
  have e : (KS2.longitude θ 1).val = north.val := by
    rw [KS2.longitude_val _ _ (by simp)]
    ext i
    fin_cases i <;> simp [arr3, north, unit]
  apply Subtype.ext
  change Swing.send north a (KS2.longitude θ 1).val = _
  rw [e, Swing.send_self]

theorem merid_south (a : KS2) (θ) : merid a (-1) θ = -a := by
  have e : (KS2.longitude θ (-1)).val = -north.val := by
    rw [KS2.longitude_val _ _ (by simp)]
    ext i
    fin_cases i <;> simp [arr3, north, unit]
  apply Subtype.ext
  change Swing.send north a (KS2.longitude θ (-1)).val = -a.val
  rw [e, map_neg, Swing.send_self]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn.meridC (a : KS2) {v θ : X → K} {s}
    (h : LiftsOn v s) (g : LiftsOn θ s) :
    LiftsOn (fun x => merid a (v x) (θ x)) s :=
  (Swing.lifts_act north a).callC (g.longitude h)

theorem lifts_circle (a : KS2) {f : X → KS2 → B} (h : Lifts (Function.uncurry f)) :
    Lifts (fun x : X × K => circle a (f x.1) x.2) :=
  .intC (h.callC (.pair LiftsOn.id.fst.fst (.meridC a LiftsOn.id.fst.snd LiftsOn.id.snd)))

theorem strip_through : Seeley.ThroughSet (Seeley.inwardIcc (-1) 1) 4 strip :=
  throughSet_Icc (by norm_num) (by norm_num; exact Swing.two.low.mono (by norm_num))

theorem lat_eq (a : KS2) (f : KS2 → B) {v} (hv : v ∈ strip) :
    lat a f v = circle a f v :=
  strip_through.agree _ hv

theorem avg_lat (a : KS2) {f : KS2 → B} (h : Lifts f) :
    integralZ kArea2 f = integralZ (boxZ (-1) 1) (lat a f) := by
  rw [← Swing.avg north a h, kArea2_longitude (h.callC (Swing.lifts_act _ _))]
  refine integralZ_congr fun v hv => ?_
  rw [boxZ_set_k, Set.uIcc_of_le (by norm_num)] at hv
  exact (lat_eq _ _ hv).symm

theorem two_pi : ExactPrice 0 (2 * K.pi) := by
  simpa using Swing.two.mul ExactPrice.pi_const

/-! ## Longitude parity -/

private theorem shift {f : K → B} (h : Lifts f) (e : ∀ x, f (x + K.pi + K.pi) = f x) :
    (∫ᶻ θ in 0..2 * K.pi, f (θ + K.pi)) = integralZ (boxZ 0 (2 * K.pi)) f := by
  have k {g : K → B} (hg : Lifts g) :
      integralZ (boxZ 0 (2 * K.pi)) g = integralZ (boxZ 0 K.pi) g +
      ∫ᶻ θ in 0..K.pi, g (θ + K.pi) := by
    rw [boxZ_translate (hg.restrict _), zero_add, boxZ_add_k (hg.restrict _), two_mul]
  rw [k (h.callC (.add .id (.const _))), k h]
  simp only [e]
  exact add_comm ..

open Classical in
private def flip (r θ : K) := if 0 ≤ r then θ else θ + K.pi

private theorem lon_flip {v r} (hv : v ∈ strip) (hr : r^2 = 1-v^2) (θ) :
    (KS2.longitude (flip r θ) v).val = arr3 (r * θ.cos) (r * θ.sin) v := by
  rw [KS2.longitude_val _ _ (abs_le.mpr hv), ← hr, K.sqrt_sq_eq_abs, flip]
  split
  · rw [abs_of_nonneg (by assumption)]
  · next h =>
      rw [abs_of_neg (not_le.mp h), K.cos_add_pi, K.sin_add_pi, neg_mul_neg, neg_mul_neg]

private theorem eq_flip (a : KS2) {f : KS2 → B} (h : Lifts f)
    {v} (hv : v ∈ strip) (r : K) :
    (∫ᶻ θ in 0..2 * K.pi, f (merid a v (flip r θ))) = circle a f v := by
  unfold flip
  split
  · rfl
  · refine shift (f := fun θ => f (merid a v θ))
      (h.callC (.meridC a (.const _) .id)) (fun θ => ?_)
    refine congrArg f (congrArg (Swing.act north a) (Subtype.ext ?_))
    simp only [KS2.longitude_val _ _ (abs_le.mpr hv), K.cos_add_pi, K.sin_add_pi, neg_neg]

private theorem arc_circle (a : KS2) {f : KS2 → B} (h : Lifts f)
    (hf : ∀ x, Hol f (kBall 2 x))
    {v r : K → K} (av : Arc v) (ar : Arc r)
    (hv : ∀ u ∈ delta, v u ∈ strip) (hr : ∀ u ∈ delta, (r u)^2 = 1-(v u)^2)
    (cv : ∀ u ∈ delta, High 2 (v u - v 0)) (cr : ∀ u ∈ delta, High 2 (r u - r 0)) :
    Arc (fun u => circle a f (v u)) := by
  suffices Arc (fun u => ∫ᶻ θ in 0..2 * K.pi, f (merid a (v u) (flip (r u) θ))) from
    this.congr fun u hu => eq_flip a h (hv u hu) _
  refine arc_integralZ_finite ?_ ?_
  · intro θ _
    let x u := KS2.longitude (flip (r u) θ) (v u)
    have e u (hu : u ∈ delta) := lon_flip (hv _ hu) (hr _ hu) θ
    have ax : Arc x := by
      have p : Arc (fun u => arr3 (r u * θ.cos) (r u * θ.sin) (v u)) := by
        rw [arc_pi_iff]
        intro i
        fin_cases i
        · exact ar.mul (.const _)
        · exact ar.mul (.const _)
        · exact av
      exact KSph.arc_iff.mpr (p.congr fun u hu => (e u hu).symm)
    refine hf (Swing.act north a (x 0)) (Swing.arc_act _ _ ax)
      (fun u hu => Swing.mem_act _ _ ?_)
    change High 2 ((x u).val - (x 0).val)
    unfold x
    rw [e u hu, e 0 zero_mem_delta, high_pi_iff]
    intro i
    fin_cases i
    · simpa [arr3, ← sub_mul] using (cr u hu).mul_price (Price.cos θ)
    · simpa [arr3, ← sub_mul] using (cr u hu).mul_price (Price.sin θ)
    · exact cv u hu
  · intro u _
    refine h.callC (.meridC a (.const _) ?_)
    unfold flip
    split
    · exact .id
    · exact .add .id (.const _)

theorem strip_price {x} (hx : x ∈ strip) : Price 0 x :=
  Price.one.of_abs_le (by rw [abs_one]; exact abs_le.mpr hx)

private theorem strip_sq {x} (hx : x ∈ strip) : 0 ≤ 1-x^2 :=
  sub_nonneg.mpr (by simpa using sq_le_sq.mpr (show |x| ≤ |(1 : K)| by
    rw [abs_one]; exact abs_le.mpr hx))

private theorem sqrt_diff {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : High 4 (x-y)) : High 2 (x.sqrt - y.sqrt) := by
  have p := (h.of_abs_le (a := |x-y|) (abs_abs _).le).sqrt
  norm_num at p
  refine p.of_abs_le ?_
  rw [← sq_le_sq, K.sq_sqrt (abs_nonneg _)]
  rcases le_total x.sqrt y.sqrt with e|e
  · nlinarith only [K.sq_sqrt hx, K.sq_sqrt hy,
      mul_nonneg (K.sqrt_nonneg x) (sub_nonneg.mpr e), neg_le_abs (x-y)]
  · nlinarith only [K.sq_sqrt hx, K.sq_sqrt hy,
      mul_nonneg (K.sqrt_nonneg y) (sub_nonneg.mpr e), le_abs_self (x-y)]

private theorem strip_diff {x y} (hx : x ∈ strip) (hy : y ∈ strip) (h : High 4 (x-y)) :
    High 4 ((1-x^2) - (1-y^2)) := by
  rw [sub_sub_sub_cancel_left, show y^2 - x^2 = (y-x)*(x+y) by ring]
  simpa using h.sub_symm.mul_price ((strip_price hx).add (strip_price hy))

private theorem circle_interior (a : KS2) {f : KS2 → B} (h : Lifts f)
    (hf : ∀ x, Hol f (kBall 2 x)) {x} (hx : x ∈ strip)
    (lo : Low 4 (1-x^2)) : Hol (circle a f) (disc 4 x ∩ strip) := by
  intro v av m
  have hv u (hu : u ∈ delta) := (m hu).2
  have cv u (hu : u ∈ delta) : High 4 (v u - v 0) :=
    High.sub_trans (m hu).1 (High.sub_symm (m zero_mem_delta).1)
  have ar : Arc (fun u => K.sqrt (1-(v u)^2)) :=
    hol_sqrt lo (.sub (.const _) (av.pow 2)) (fun _ hu => strip_diff (m hu).2 hx (m hu).1)
  refine arc_circle a h hf av ar hv (fun _ hu => K.sq_sqrt (strip_sq (hv _ hu)))
    (fun _ hu => (cv _ hu).mono (by norm_num)) (fun u hu => ?_)
  exact sqrt_diff (strip_sq (hv _ hu)) (strip_sq (hv _ zero_mem_delta))
    (strip_diff (hv _ hu) (hv _ zero_mem_delta) (cv _ hu))

private theorem arc_pole (a : KS2) {f : KS2 → B} (h : Lifts f)
    (hf : ∀ x, Hol f (kBall 2 x)) {e : K} (he : |e| = 1) :
    Arc (fun u => circle a f (e * (1-mon 4 * u^2))) := by
  have pe : Price 0 e := Price.one.of_abs_le (by rw [he, abs_one])
  let d (u : K) := mon 4 * u^2
  let v (u : K) := e * (1 - d u)
  let r (u : K) := (mon 4).sqrt * u * K.sqrt (2 - d u)
  have ad : Arc d := .mul (.const _) (Arc.id.pow 2)
  have hi u (hu : u ∈ delta) : High 4 (d u) := by
    have us : High 0 (u^2) := by
      simpa [sq] using (show High 0 u from hu).mul (show High 0 u from hu)
    simpa [d] using (Price.mon 4).mul_high us
  have hi' u hu : High 0 (d u) := (hi u hu).mono (by norm_num)
  have le u (hu : u ∈ delta) : d u ≤ 2 := by
    have l := (hi' u hu).abs_lt Swing.two.low
    rw [abs_of_pos (by norm_num : (0 : K)<2)] at l
    exact (le_abs_self _).trans l.le
  have ar : Arc r :=
    .mul (.mul (.const _) .id)
      (hol_sqrt Swing.two.low (.sub (.const _) ad) (by
        intro u hu
        change High 0 (2 - d u - 2)
        simpa using (hi' u hu).neg))
  refine arc_circle (v := v) a h hf (.mul (.const _) (.sub (.const _) ad)) ar ?_ ?_ ?_ ?_
  · intro u hu
    have hn : 0 ≤ d u := mul_nonneg (mon_pos _).le (sq_nonneg _)
    apply abs_le.mp
    unfold v
    rw [abs_mul, he, one_mul]
    exact abs_le.mpr ⟨by linarith only [le u hu], by linarith only [hn]⟩
  · intro u hu
    have es : e^2 = 1 := by rw [← sq_abs, he, one_pow]
    unfold r v
    rw [mul_pow, K.sq_sqrt (sub_nonneg.mpr (le u hu)), mul_pow,
      K.sq_sqrt (mon_pos _).le, mul_pow, es]
    unfold d
    ring
  · intro u hu
    have e' := pe.mul_high (hi u hu)
    convert (e'.neg.mono (by norm_num : (2:ℝ) ≤ 0+4)) using 1
    unfold v d
    ring
  · intro u hu
    simpa [r, show (4 : ℝ)/2 = 2 by norm_num] using
      (((Price.mon 4).sqrt.mul_high (show High 0 u from hu)).mul_price
        (Swing.two.price.sub (hi' u hu).price).sqrt)

theorem hol_circle (a : KS2) {f : KS2 → B} (h : Lifts f)
    (hf : ∀ x, Hol f (kBall 2 x)) {x} (hx : x ∈ strip) :
    Hol (circle a f) (disc 4 x ∩ strip) := by
  by_cases hi : High 4 (1-x^2)
  swap
  · exact circle_interior _ h hf hx hi
  obtain ⟨e, he, ex⟩ : ∃ e : K, |e| = 1 ∧ 0 ≤ e*x := by
    rcases le_total 0 x with px|px
    · exact ⟨1, abs_one, by simpa⟩
    · exact ⟨-1, by simp, by simpa⟩
  have es : e^2 = 1 := by rw [← sq_abs, he, one_pow]
  have le y (hy : y ∈ strip) : e*y ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul, he, one_mul]; exact abs_le.mpr hy
  have hix : High 4 (1-e*x) := by
    apply hi.of_abs_le
    rw [abs_of_nonneg (sub_nonneg.mpr (le x hx)), abs_of_nonneg (strip_sq hx)]
    have eq : (e*x)^2 = x^2 := by rw [mul_pow, es, one_mul]
    nlinarith only [mul_nonneg ex (sub_nonneg.mpr (le x hx)), eq]
  let G z := circle a f (e * (1-z))
  have b := arc_seeZ (f := G) (mon_pos 4).le (arc_pole a h hf he)
  intro v av m
  have g : Arc (fun u => (1-e*v u) / mon 4) := by
    simp only [div_eq_mul_inv]
    exact .mul (.sub (.const _) (.mul (.const _) av)) (.const _)
  have c : Set.MapsTo (fun u => (1-e*v u) / mon 4) delta delta := by
    intro u hu
    have p : Price 0 e := Price.one.of_abs_le (by rw [he, abs_one])
    have j := p.mul_high (show High 4 (v u-x) from (m hu).1)
    rw [zero_add] at j
    have k : High 4 (1-e*v u) := by
      rw [show 1-e*v u = (1-e*x) - e * (v u-x) by ring]
      exact hix.sub j
    change High 0 _
    simpa using k.div (ExactPrice.mon 4).low
  refine (b.comp g c).congr fun u hu => ?_
  dsimp only
  rw [mul_div_cancel₀ _ (mon_pos _).ne', seeZ_of_nonneg _ (sub_nonneg.mpr (le _ (m hu).2))]
  unfold G
  rw [sub_sub_cancel, ← mul_assoc, ← sq, es, one_mul]

theorem price_circle (a : KS2) {f : KS2 → B} (h : Lifts f)
    {p} (hf : ∀ x, Price p (f x)) (v) : Price p (circle a f v) :=
  price_int0 (h.callC (.meridC a (.const _) .id))
    (by rw [sub_zero]; exact two_pi.price) (fun _ _ => hf _)

/-! ## Two integrations by parts -/

abbrev belt : Set (K × K) := Set.univ ×ˢ strip

structure Flag (p : ℝ) (f : K × K → B) : Prop where
  reg : RegularZ 4 f belt
  cost : ∀ z ∈ belt, Price p (f z)

def dt (f : K × K → B) := ddir (1, 0) f
def dv (f : K × K → B) := ddir (0, 1) f

def beat (f : K × K → B) (t r : K) := ∫ᶻ v in -1..1, f (t + r*v, v)
def edge (f : K × K → B) (t r : K) := f (t + r, 1) - f (t - r, -1)

def scan (a : KS2) (b : K → KS2 → B) (z : K × K) := lat a (b z.1) z.2

theorem flag_scan (a : KS2) {b : K → KS2 → B} (h : Lifts (Function.uncurry b))
    (ht : ∀ t x, Hol (fun u => b u x) (disc 4 t))
    (ha : ∀ t n, Hol (b t) (kBall 2 n))
    {p} (hc : ∀ t x, Price p (b t x)) : Flag p (scan a b) := by
  have l t : Lifts (b t) := h.callC (.pair (.const t) .id)
  constructor
  · refine strip_through.regularZ_param (f := fun t => circle a (b t))
      ((lifts_circle a h).restrict _) ?_
    intro t _ x hx
    refine hol_prod (fun u _ => hol_circle a (l u) (ha u) hx) ?_
    intro v _ u e m
    exact arc_integralZ_finite (fun θ _ => ht t (merid a v θ) e m)
      (fun _ _ => (l _).callC (.meridC a (.const _) .id))
  · rintro ⟨t,v⟩ ⟨_,hv⟩
    rw [scan, lat_eq _ _ hv]
    exact price_circle a (l _) (hc _) _

namespace Flag

variable {p : ℝ} {f : K × K → B}

theorem slice (h : Flag p f) (t) {x} (hx : x ∈ strip) :
    Hol (fun y => f (t,y)) (disc 4 x) :=
  (h.reg.hol (t,x) ⟨trivial,hx⟩).comp (.pair (.const _) .id) (by
    rw [kBall_prod]
    exact fun _ hy => ⟨mem_disc_self,hy⟩)

theorem bound (h : Flag p f) (t) {x} (hx : x ∈ strip) (v) (hv : v ∈ disc 4 x) :
    Price p (f (t,v)) :=
  (strip_through.through x hx).price_of (h.slice t hx)
    (fun _ hy => h.cost _ ⟨trivial,hy.2⟩) _ hv

theorem atZ (h : Flag p f) {z} (hz : z ∈ belt) : HolAt f z :=
  Hol.at_disc (h.reg.hol z hz) mem_disc_self

theorem diff (h : Flag p f) {v} (hv : Price 0 v) : Flag (p-4) (ddir v f) := by
  refine ⟨h.reg.difZ_self (.const _), fun z hz => ?_⟩
  have e := Hol.price_difZ_disc (h.reg.hol z hz) (p := p)
    (fun y hy => h.bound y.1 hz.2 y.2 (High.snd hy)) mem_disc_self hv
  rwa [add_zero] at e

theorem time (h : Flag p f) : Flag (p-4) (dt f) :=
  h.diff (.pair .one .zero)

theorem space (h : Flag p f) : Flag (p-4) (dv f) :=
  h.diff (.pair .zero .one)

theorem path (h : Flag p f) (t r : K) :
    LiftsOn (fun v => f (t+r*v,v)) (Set.uIcc (-1) 1) := by
  rw [Set.uIcc_of_le (by norm_num)]
  exact h.reg.liftsOn.comp (.pair (.add (.const _) (.mul (.const _) .id)) .id)
    (fun _ hv => ⟨trivial,hv⟩)

theorem price_beat (h : Flag p f) (t r : K) : Price p (beat f t r) := by
  refine price_int0 (h.path t r) (by norm_num; exact Swing.two.price) ?_
  rw [Set.uIcc_of_le (by norm_num)]
  exact fun _ hv => h.cost _ ⟨trivial,hv⟩

theorem price_edge (h : Flag p f) (t r : K) : Price p (edge f t r) :=
  (h.cost _ ⟨trivial,by norm_num [strip]⟩).sub
    (h.cost _ ⟨trivial,by norm_num [strip]⟩)

theorem ft (h : Flag p f) (t r : K) :
    r • beat (dt f) t r = edge f t r - beat (dv f) t r := by
  rw [eq_sub_iff_add_eq, beat, beat, ← integralZ_smul, ← integralZ_add,
    integralZ_eq_sub (h.path t r) (.add (.smul (.const _) (h.time.path t r)) (h.space.path t r))]
  · rw [edge, mul_one, mul_neg_one, sub_eq_add_neg t]
  rw [Set.uIoo_of_le (by norm_num)]
  intro v hv
  have d : HasDifZ (fun y => (t+r*y,y)) v 1 (r • ((1,0) : K × K) + (0,1)) := by
    simpa using ((HasDifZ.const t).add ((HasDifZ.const r).mul
      (HasDifZ.id (x := v) (v := 1)))).pair HasDifZ.id
  have a : HolAt f (t+r*v,v) := h.atZ ⟨trivial,hv.1.le,hv.2.le⟩
  have c := d.comp a
  rw [a.difZ_dir_add, a.difZ_dir_smul] at c
  exact c

theorem once (h : Flag p f) (t r : K) :
    Price (p-4) (r • beat (dt f) t r) := by
  rw [h.ft]
  exact ((h.price_edge t r).mono (by linarith)).sub (h.space.price_beat t r)

theorem twice (h : Flag p f) (t r : K) :
    Price (p-8) (r • (r • beat (dt (dt f)) t r - edge (dt f) t r)) := by
  rw [h.time.ft, sub_right_comm, sub_self, zero_sub, smul_neg]
  have e : beat (dv (dt f)) t r = beat (dt (dv f)) t r := by
    refine integralZ_congr fun v hv => ?_
    rw [boxZ_set_k, Set.uIcc_of_le (by norm_num)] at hv
    exact ddir_comm (h.atZ ⟨trivial,hv⟩) _ _
  rw [e]
  exact (h.space.once t r).neg.mono (by linarith)

end Flag

/-! ## Latitude warp in comparing retarded and radiation integrands -/

/-- `s` is a small ratio, source radius over observation radius. -/
def warp (s v : K) : K := v + s / 2 * (1 - v^2)

def slip (f : K × K → B) (s : K) (z : K × K) := f (z.1, warp s z.2) - f z

theorem warp_mem {s v} (hs : s ∈ Set.Icc (0:K) 1) (hv : v ∈ strip) :
    warp s v ∈ strip := by
  have hn : 0 ≤ 1-v^2 := strip_sq hv
  unfold warp
  constructor
  · exact hv.1.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg hs.1 (by norm_num)) hn))
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) hn, sq_nonneg (v-1)]

theorem warp_disc {s v} (hs : Price 0 s) (hv : Price 0 v) {w}
    (h : w ∈ disc 4 v) : warp s w ∈ disc 4 (warp s v) := by
  change High 4 (w-v) at h
  have hw : Price 0 w := by
    simpa using (h.price.mono (by norm_num : (0:ℝ) ≤ 4)).add hv
  have hp : Price 0 (s/2 * (w+v)) := by simpa using (hs.div Swing.two.low).mul (hw.add hv)
  change High 4 (warp s w - warp s v)
  rw [show warp s w - warp s v = (w-v)*(1-s/2*(w+v)) by unfold warp; ring]
  simpa using h.mul_price (Price.one.sub hp)

theorem Flag.slipping {p q} {f : K × K → B} (h : Flag p f)
    {s} (hs : s ∈ Set.Icc (0:K) 1) (hq : Price q s) :
    Flag (p + q - 4) (slip f s) := by
  let W (z : K × K) := (z.1, warp s z.2)
  have wm : Set.MapsTo W belt belt := fun _ hz => ⟨trivial, warp_mem hs hz.2⟩
  have wd {z} (hz : z ∈ belt) : Set.MapsTo W (kBall 4 z) (kBall 4 (W z)) := by
    rw [kBall_prod, kBall_prod]
    exact fun _ e => ⟨e.1, warp_disc (Price.one.of_le hs.1 hs.2) (strip_price hz.2) e.2⟩
  constructor
  · refine RegularZ.sub (f := fun z => f (W z)) ⟨h.reg.lifts.comp ?_ ?_, ?_⟩ h.reg
    · exact .pair LiftsOn.id.fst (LiftsOn.id.snd.add
        (.mul (.const _) (.sub (.const _) (LiftsOn.id.snd.pow _))))
    · rintro _ ⟨z,hz,e⟩; exact ⟨_,wm hz,wd hz e⟩
    · intro z hz
      exact (h.reg.hol _ (wm hz)).comp
        (.pair Hol.id.fst (Hol.id.snd.add
          (.mul (.const _) (.sub (.const _) (Hol.id.snd.pow _))))) (wd hz)
  · rintro ⟨t,v⟩ ⟨_,hv⟩
    rcases le_or_gt q 4 with le|lt
    · exact ((h.cost _ ⟨trivial,warp_mem hs hv⟩).sub (h.cost _ ⟨trivial,hv⟩)).mono (by linarith)
    have e : Price q (warp s v - v) := by
      unfold warp
      rw [add_sub_cancel_left]
      have pv : Price 0 (v^2) := by simpa using (strip_price hv).pow 2
      simpa using (hq.div Swing.two.low).mul (Price.one.sub pv)
    rw [add_sub_assoc]
    refine (h.slice t hv).price_sub_scaled (h.bound t hv) (e.high lt) mem_disc_self ?_
    intro u (hu : High 0 u)
    change High 4 (v + u • mon (-(q-4)) • (warp s v - v) - v)
    rw [add_sub_cancel_left]
    exact (hu.smul_price ((Price.mon _).smul e)).mono (by linarith)

def Runs (f g : K × K → B) : Prop :=
  ∀ v ∈ strip, ∀ t, HasDifZ (fun y => f (y,v)) t 1 (g (t,v))

theorem Runs.slipping {f g : K × K → B} (h : Runs f g) {s} (hs : s ∈ Set.Icc (0:K) 1) :
    Runs (slip f s) (slip g s) :=
  fun v hv t => (h _ (warp_mem hs hv) t).sub (h v hv t)

def RollsTo (b c : K → KS2 → B) : Prop :=
  Lifts (Function.uncurry b) ∧ Lifts (Function.uncurry c) ∧
    ∀ t n, HasDifZ (fun y => b y n) t 1 (c t n)

theorem RollsTo.runs {b c : K → KS2 → B} (h : RollsTo b c) (a : KS2) :
    Runs (scan a b) (scan a c) := by
  intro v hv t
  simp only [scan, lat_eq _ _ hv, circle]
  exact has_int (g := fun u θ => c u (merid a v θ))
    (h.1.callC (.pair LiftsOn.id.fst (.meridC a (.const _) LiftsOn.id.snd)))
    (h.2.1.callC (.pair LiftsOn.id.fst (.meridC a (.const _) LiftsOn.id.snd)))
    (fun _ _ => h.2.2 _ _) t

theorem Runs.eq {f g : K × K → B} (h : Runs f g) : Set.EqOn (dt f) g belt := by
  rintro ⟨t,v⟩ hz
  refine (hasDifZ_line_iff.mp ?_).difZ
  simpa using hasDifZ_line_iff.mpr (h v hz.2 t)

theorem Runs.shift {f g k : K × K → B} (h : Runs f g) (h' : Runs g k) :
    Runs (dt f) k := by
  intro v hv t
  have e : (fun y => dt f (y,v)) = fun y => g (y,v) :=
    funext fun _ => h.eq ⟨trivial,hv⟩
  rw [e]
  exact h' v hv t

theorem beat_congr {f g : K × K → B} (e : Set.EqOn f g belt) (t r) :
    beat f t r = beat g t r :=
  integralZ_congr fun _ hv => e ⟨trivial, by
    rwa [boxZ_set_k, Set.uIcc_of_le (by norm_num)] at hv⟩

theorem Flag.paraxial {p} {f g k : K × K → B} (h : Flag p f)
    (d : Runs f g) (d' : Runs g k) (t r) :
    Price (p-8) (r • (r • beat k t r - edge g t r)) := by
  have e : edge (dt f) t r = edge g t r :=
    congrArg₂ (· - ·) (d.eq ⟨trivial,by norm_num [strip]⟩)
      (d.eq ⟨trivial,by norm_num [strip]⟩)
  rw [← beat_congr (d.shift d').eq, ← e]
  exact h.twice t r

theorem Flag.paraxial_coarse {p} {f g k : K × K → B} (h : Flag p f)
    (d : Runs f g) (d' : Runs g k) (t r) :
    Price (p-8) (r • beat k t r) := by
  rw [← beat_congr (d.shift d').eq]
  exact (h.time.once t r).mono (by linarith)

theorem Flag.paraxial_slip {p q} {f g k : K × K → B} (h : Flag p f)
    (d : Runs f g) (d' : Runs g k) (t r) {s} (hs : s ∈ Set.Icc (0:K) 1)
    (hp : Price q s) :
    Price (p+q-12) (r^2 • beat (slip k s) t r) := by
  have e : edge (slip g s) t r = 0 := by simp [edge, slip, warp]
  have a := (h.slipping hs hp).paraxial (d.slipping hs) (d'.slipping hs) t r
  rw [e, sub_zero, smul_smul, ← sq] at a
  exact a.mono (by linarith)

/-! ## Plane integral -/

theorem lat_top (a : KS2) (f : KS2 → B) : lat a f 1 = (2*K.pi) • f a := by
  rw [lat_eq _ _ (by norm_num [strip])]
  simp only [circle, merid_north, integralZ_const, boxZ_mass_k, sub_zero]

theorem lat_bot (a : KS2) (f : KS2 → B) : lat a f (-1) = (2*K.pi) • f (-a) := by
  rw [lat_eq _ _ (by norm_num [strip])]
  simp only [circle, merid_south, integralZ_const, boxZ_mass_k, sub_zero]

def striped (a : KS2) (b : K → KS2 → B) (t r : K) :=
  ∫ᶻ n, b (t+r*(a.val ⬝ᵥ n.val)) n ∂kArea2

theorem striped_eq (a : KS2) {b : K → KS2 → B} (h : Lifts (Function.uncurry b)) (t r) :
    striped a b t r = beat (scan a b) t r := by
  unfold striped
  rw [avg_lat a (f := fun n => b (t+r*(a.val ⬝ᵥ n.val)) n) (h.callC (.pair
    (.add (.const _) (.mul (.const _) (.dotC (.const _) LiftsOn.id.ksph_val))) .id))]
  refine integralZ_congr fun v hv => ?_
  rw [boxZ_set_k, Set.uIcc_of_le (by norm_num)] at hv
  simp only [scan, lat_eq _ _ (show v ∈ strip from hv), circle, merid_dot a hv]

structure Flight (p : ℝ) (b₁ b₂ : K → KS2 → B) : Prop where
  last : RollsTo b₁ b₂
  start : ∃ b₀, RollsTo b₀ b₁ ∧ ∀ a, Flag p (scan a b₀)

theorem Flight.price_striped {p} {b₁ b₂ : K → KS2 → B} (h : Flight p b₁ b₂)
    (a : KS2) (t r) : Price (p-8) (r • striped a b₂ t r) := by
  rw [striped_eq a h.last.2.1]
  obtain ⟨_,d,f⟩ := h.start
  exact (f a).paraxial_coarse (d.runs a) (h.last.runs a) _ _

theorem Flight.wave {p} {b₁ b₂ : K → KS2 → B} (h : Flight p b₁ b₂)
    (a : KS2) (t r) :
    Price (p-8) (r • (r • striped a b₂ t r - (2*K.pi) •
      (b₁ (t+r) a - b₁ (t-r) (-a)))) := by
  rw [striped_eq a h.last.2.1]
  obtain ⟨_,d,f⟩ := h.start
  have e : edge (scan a b₁) t r = (2*K.pi) • (b₁ (t+r) a - b₁ (t-r) (-a)) := by
    simp only [edge, scan, lat_top, lat_bot, smul_sub]
  rw [← e]
  exact (f a).paraxial (d.runs a) (h.last.runs a) _ _

/-! ## Radial shells of a distant retarded field -/

theorem chain_k {g : K → K} {f : K → B} {x a b}
    (h : HasDifZ g x 1 a) (k : HasDifZ f (g x) 1 b) :
    HasDifZ (fun y => f (g y)) x 1 (a • b) := by
  have d : LimZ (puncturedZ (0:K)) (fun t => g (x + t • 1) - g x) 0 := by
    simpa only [sub_self] using h.limZ_value.sub (.const (g x))
  rw [hasDifZ_iff_limZ]
  refine (h.limZ.smul (k.limZ_slopeZ.comp d.tendsto)).congr
    (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [smul_eq_mul, ← smul_smul, smul_slopeZ]
  simp

theorem warp_int (s : K) {f : K → B} (h : Lifts f) :
    (∫ᶻ v in -1..1, (1-s*v) • f (warp s v)) = integralZ (boxZ (-1) 1) f := by
  have w : Lifts (warp s) :=
    .add .id (.mul (.const _) (.sub (.const _) (LiftsOn.id.pow _)))
  rw [integralZ_eq_sub
    (liftsOn_boxZ (f := fun _ => f) (.const (-1)) (w.restrict _) (h.callC LiftsOn.id.snd))
    (.smul (.sub (.const _) (.mul (.const _) .id)) ((h.callC w).restrict _))]
  · simp [warp]
    have e := boxZ_add_k (a := -1) (b := -1) (c := -1) (h.restrict _)
    exact add_eq_left.mp e
  · intro v _
    refine chain_k (g := warp s) ?_ (hasDifZ_primitive h (Set.subset_univ _) .univ)
    unfold warp
    convert HasDifZ.id.add ((HasDifZ.const (s/2)).mul ((HasDifZ.const 1).sub
      (HasDifZ.id.pow 2))) using 1; try rfl
    norm_num
    ring

theorem warp_dist (a : KS2) {s r : K} (hr : 0 ≤ r) (hs : r < s)
    {v} (hv : v ∈ strip) (θ) :
    krad (r • (merid a (warp (r/s) v) θ).val - s • a.val) = s - r*v := by
  let n := merid a (warp (r/s) v) θ
  have sp := lt_of_le_of_lt hr hs
  have nn : a.val ⬝ᵥ n.val = warp (r/s) v :=
    merid_dot a (warp_mem ⟨div_nonneg hr sp.le,(div_le_one sp).mpr hs.le⟩ hv) θ
  have pos : 0 ≤ s - r*v := by
    have e := mul_le_mul_of_nonneg_left hv.2 hr
    rw [mul_one] at e
    exact sub_nonneg.mpr (e.trans hs.le)
  change krad (r • n.val - s • a.val) = _
  rw [← sq_eq_sq₀ (krad_nonneg _) pos, krad_sq]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, n.property, a.property, dotProduct_comm n.val a.val, nn]
  unfold warp
  field_simp
  ring

def wake (s r : K) (a : KS2) (b : K → KS2 → B) (t : K) (n : KS2) : B :=
  let d := krad (r • n.val - s • a.val)
  s • d⁻¹ • b (t+s-d) n

theorem lifts_wake {s r : K} (hr : 0 ≤ r) (hs : r < s) (a : KS2)
    {b : K → KS2 → B} (h : Lifts (Function.uncurry b)) (t : K) :
    Lifts (wake s r a b t) := by
  have l : Lifts (fun n : KS2 => krad (r • n.val - s • a.val)) :=
    (lifts_krad _).callC (.sub (.smul (.const _) LiftsOn.id.ksph_val) (.const _))
  refine .smul (.const _) (.smul (l.inv ?_) (h.callC (.pair (.sub (.const _) l) .id)))
  intro n _ e
  have k := KSph.krad_smul_toSph (r • n.val - s • a.val)
  rw [e, zero_smul] at k
  have u := congrArg krad (sub_eq_zero.mp k.symm)
  simp only [krad_smul, KSph.krad_val, mul_one, abs_of_nonneg hr,
    abs_of_nonneg (hr.trans hs.le)] at u
  exact hs.ne u

theorem wake_sub {s r : K} (hr : 0 ≤ r) (hs : r < s) (a : KS2)
    {b : K → KS2 → B} (h : Lifts (Function.uncurry b)) (t : K) :
    integralZ kArea2 (wake s r a b t) - striped a b t r =
    beat (slip (scan a b) (r/s)) t r := by
  let g := wake s r a b t
  have l := lifts_wake hr hs a h t
  have cl : Lifts (circle a g) :=
    .intC (l.callC (.meridC a LiftsOn.id.fst LiftsOn.id.snd))
  have e : integralZ kArea2 g = integralZ (boxZ (-1) 1) (circle a g) := by
    rw [← Swing.avg north a l, kArea2_longitude (l.callC (Swing.lifts_act _ _))]
    rfl
  rw [e, ← warp_int (r/s) cl, striped_eq a h]
  unfold beat slip
  rw [integralZ_sub, sub_left_inj]
  refine integralZ_congr fun v hv => ?_
  rw [boxZ_set_k, Set.uIcc_of_le (by norm_num)] at hv
  have sp := lt_of_le_of_lt hr hs
  have hw := warp_mem (s := r/s) ⟨div_nonneg hr sp.le,(div_le_one sp).mpr hs.le⟩ hv
  dsimp only [scan]
  rw [lat_eq _ _ hw]
  unfold circle
  rw [← integralZ_smul]
  refine integralZ_congr fun θ _ => ?_
  have pos : 0 < s - r*v := by
    have j := mul_le_mul_of_nonneg_left hv.2 hr
    rw [mul_one] at j
    exact sub_pos.mpr (lt_of_le_of_lt j hs)
  dsimp only [g, wake]
  rw [warp_dist a hr hs hv θ, show t+s-(s-r*v) = t+r*v by ring,
    smul_smul, smul_smul]
  have c : (1-r/s*v)*s*(s-r*v)⁻¹ = 1 := by
    rw [← div_eq_mul_inv, div_eq_one_iff_eq pos.ne']
    field_simp
  rw [c, one_smul]

theorem Flight.wake_est {p} {b₁ b₂ : K → KS2 → B} (h : Flight p b₁ b₂)
    {s r : K} (hr : 0 ≤ r) (hs : r < s) (a : KS2) (t : K) :
    Price (p-12) (r • s • (integralZ kArea2 (wake s r a b₂ t) - striped a b₂ t r)) := by
  rcases hr.eq_or_lt with e|rp
  · rw [← e, zero_smul]; exact .zero
  rw [wake_sub hr hs a h.last.2.1, smul_smul]
  have sp := rp.trans hs
  have ratio : r/s ∈ Set.Icc (0:K) 1 := ⟨div_nonneg hr sp.le, (div_le_one sp).mpr hs.le⟩
  obtain ⟨q,hq⟩ := exists_exact (div_pos rp sp).ne'
  obtain ⟨_,d,f⟩ := h.start
  have e : r*s = (r/s)⁻¹ * r^2 := by field_simp
  rw [e, ← smul_smul]
  exact (hq.inv.price.smul
    ((f a).paraxial_slip (d.runs a) (h.last.runs a) t r ratio hq.price)).mono (by linarith)

/-! ## Integrating radial estimates -/

section LogPrice
omit [KCartDiff] [KAreaRender] [KAreaSym] [KAreaPolar] [KAnnulus] [KGeom] [KSee] [KSeeGeometry]
theorem price_change_k {p} {F f : K → K} (l : Lifts F)
    (d : ∀ x, HasDifZ F x 1 (f x)) {b} (hb : 0 ≤ b)
    (h : ∀ x ∈ Set.Icc 0 b, Price p (x * f x)) :
    Price p (F b - F 0) := by
  rcases hb.eq_or_lt with e|pos
  · rw [← e, sub_self]; exact .zero
  obtain ⟨w,hw⟩ := eventually_puncturedZ_zero_iff.mp ((d 0).limZ_value.high p)
  obtain ⟨v,hv⟩ := exists_low pos.ne'
  let a := mon (max w v + 1)
  have ha : 0 < a := mon_pos _
  have small : Price p (F a - F 0) := by
    have q : Price w a := (Price.mon _).mono (by linarith only [le_max_left w v])
    simpa using (hw a q ha.ne').price
  have ab : a < b := by
    have q : High v a := (Price.mon _).high (by linarith only [le_max_right w v])
    simpa only [abs_of_pos ha, abs_of_pos pos] using q.abs_lt hv
  let c := F b - F a
  let r := b.log - a.log
  have l' : LiftsOn (fun x => r • F x - c • K.log x) (Set.Icc a b) :=
    .sub (.smul (.const _) (l.restrict _)) (.smul (.const _)
      (LiftsOn.id.log (fun _ h => (lt_of_lt_of_le ha h.1).ne')))
  obtain ⟨x,hx,eq⟩ := mean_valueZ (f' := fun x => r • f x - c • (1/x)) ab l'
    (fun x hx => ((d x).const_smul r).sub ((hasDifZ_log (ha.trans hx.1).ne' _).const_smul c))
  have xp := ha.trans hx.1
  simp only [smul_eq_mul] at eq
  have e : (r * f x - c * (1/x)) * (b-a) = 0 := by
    rw [← eq]
    unfold r c
    ring
  rw [mul_eq_zero, or_iff_left (sub_ne_zero.mpr ab.ne'), sub_eq_zero, ← mul_div_assoc, mul_one,
    eq_div_iff xp.ne', mul_assoc, mul_comm (f x)] at e
  have hc : Price p c := by
    have hr : Price 0 r := (Price.log _).sub (.log _)
    rw [← e]
    simpa using hr.mul (h x ⟨xp.le,hx.2.le⟩)
  exact hc.sub_trans small

theorem price_int_area {p} {f : K → B} (l : Lifts f) {b} (hb : 0 ≤ b)
    (h : ∀ x ∈ Set.Icc 0 b, Price p (x • f x)) :
    Price p (integralZ (boxZ 0 b) f) := by
  let F x := integralZ (boxZ 0 x) f
  have l' : Lifts F :=
    liftsOn_boxZ (f := fun _ => f) (.const _) .id (l.comp LiftsOn.id.snd (fun _ _ => trivial))
  have d x : HasDifZ F x 1 (f x) := hasDifZ_primitive l (Set.subset_univ _) .univ
  rw [integralZ_eq_sub (l'.restrict _) (l.restrict _) (fun x _ => d x), Cart.price_iff]
  intro i
  let L := (LinearMap.proj i).comp (Cart.coord (A := B)).toLinearMap
  change Price p (L _)
  rw [map_sub]
  refine price_change_k (l'.linear L) (fun x => (d x).linear L) hb (fun x hx => ?_)
  have e : Price p (L (x • f x)) := Cart.price_iff.mp (h x hx) i
  rwa [map_smul] at e

end LogPrice
def shell (f : KV 4 → B) (r t : K) (n : KS2) := r^2 • f (ktx t (r • n.val))

def Flies (p : ℝ) (f : KV 4 → B) : Prop :=
  ∀ r : K, 0 ≤ r → ∃ b₁, Flight p b₁ (shell f r)

def hoops (g : KV 3 → B) (r : K) := r^2 • ∫ᶻ n, g (r • n.val) ∂kArea2

theorem lifts_hoops {g : KV 3 → B} (h : Lifts g) : Lifts (hoops g) :=
  (LiftsOn.id.pow _).smul (.intC (h.callC (LiftsOn.id.fst.smul LiftsOn.id.snd.ksph_val)))

theorem hoops_plane (f : KV 4 → B) (r t : K) (a : KS2) :
    hoops (fun y => f (plane t a y)) r = striped a (shell f r) t r := by
  simp only [hoops, striped, plane, dotProduct_smul, smul_eq_mul, shell, integralZ_smul]

theorem price_radon {p} {f : KV 4 → B} (l : Lifts f) (h : Flies p f)
    {M} (hm : 0 ≤ M) (t a) : Price (p-8) (radon M f t a) := by
  rw [← zero_add (p-8)]
  refine normRet_price.smul (price_int_area
    (lifts_hoops (l.callC (.planeC (.const t) (.const a) .id))) hm (fun r hr => ?_))
  obtain ⟨_,w⟩ := h r hr.1
  rw [hoops_plane]
  exact w.price_striped a t r

theorem hoops_far (f : KV 4 → B) (r t s : K) (a : KS2) :
    s • hoops (farG f t (s • a.val)) r =
      integralZ kArea2 (wake s r a (shell f r) (t-s)) := by
  rw [hoops, ← integralZ_smul, ← integralZ_smul]
  refine integralZ_congr fun n _ => ?_
  dsimp only [wake, farG, shell]
  rw [sub_add_cancel, smul_comm (r^2)]

theorem ret_tail {f : KV 4 → B} (l : Lifts f) {m} (hs : Stores m f)
    {p} (h : Flies p f)
    {U M} (hm : Beyond m M) (t : K) {s} (hs' : M < s) {q} (hq : Price q s)
    (hu : Beyond q U) (a : KS2) :
    Price (p-12)
      (s • (s • ret U f (ktx t (s • a.val)) - radon M f (t-s) a)) := by
  have e : krad (s • a.val) = s := by
    rw [krad_smul, KSph.krad_val, mul_one, abs_of_nonneg (hm.1.trans hs'.le)]
  have x := hm.out (y := s • a.val) (by rw [e]; exact hs'.le)
  have y : Price q (s • a.val) := by rwa [← price_krad_iff, e]
  let g := farG f t (s • a.val)
  let j y := f (plane (t-s) a y)
  have lg : Lifts g := by
    unfold g
    rw [← outer_far hs t x]
    exact lifts_outerK _ l _ _
  have lj : Lifts j := l.callC (.planeC (.const _) (.const _) .id)
  rw [ret_far l hs t x y hm hu]
  have est : Price (p-12) (∫ᶻ r in 0..M, s • (s • hoops g r - hoops j r)) := by
    refine price_int_area (.smul (.const _) (.sub (.smul (.const _) (lifts_hoops lg))
      (lifts_hoops lj))) hm.1 ?_
    intro r hr
    obtain ⟨_,w⟩ := h r hr.1
    unfold g j
    rw [hoops_far, hoops_plane]
    exact w.wake_est hr.1 (lt_of_le_of_lt hr.2 hs') a (t-s)
  have c := normRet_price.smul est
  rw [zero_add, integralZ_smul, integralZ_sub, integralZ_smul,
    smul_comm normRet, smul_sub normRet, smul_comm normRet] at c
  exact c

end Screen.Pulse.Center

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
