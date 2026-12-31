module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ToneBaseBulk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalStages
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMemToneTwin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Field control at a prospective ordinary cell

Reflecting proof (ADS §hcell).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Ultra WGeo Hart Reel

variable [Request] [Design] [Block] [Selection]

namespace ClothCalc

variable {p : Reel}

theorem unit_s (h : p.Reach) : |p.s| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow, ← h.circle]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem unit_c (h : p.Reach) : |p.c| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow, ← h.circle]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem cos_lt (h : p.Reach) : -1 < p.c := lt_of_lt_of_le (by norm_num) h.cosine

theorem price_s (h : p.Reach) : Price 0 p.s :=
  Price.one.of_abs_le (by simpa only [abs_one] using unit_s h)
theorem price_c (h : p.Reach) : Price 0 p.c :=
  Price.one.of_abs_le (by simpa only [abs_one] using unit_c h)

theorem mass_pos (h : p.Reach) : 0 < p.σ := lt_of_lt_of_le (by norm_num) h.mass.1

theorem mass_same (h : p.Reach) : p.σ ≐ₖ 1 := by
  have two : (2:K) ≲ₖ 1 := by simpa only [map_ofNat] using (KBound.real (b := Budget.base) 2)
  exact ⟨(KBound.of_le (mass_pos h).le h.mass.2).trans two,
    (KBound.of_le zero_le_one (show (1:K) ≤ 2*p.σ by linarith [h.mass.1])).trans
      (.mul_left two .rfl)⟩

@[expose] def climb (p : Reel) (n : KS2) : K := p.s * n.1 0 + p.c * n.1 2

theorem price_climb (h : p.Reach) {n m : KS2} {r}
    (d : Price r (n.1 - m.1)) : Price r (climb p n - climb p m) := by
  rw [climb,climb,add_sub_add_comm,← mul_sub,← mul_sub]
  simpa only [zero_add, Pi.sub_apply] using
    ((price_s h).mul (d.apply 0)).add ((price_c h).mul (d.apply 2))

variable [Book] [Loom] [Prime] [RimTheory]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [GenericTheory] [ElemTheory] [KmanTheory]

-- Uniform parameters on the rest of this internal namespace.

set_option linter.unusedSectionVars false

open Polar

theorem climb_eq (h : p.Reach) (n) :
    climb p n = (KS2.rotate p.frm n).1 2 := by
  change climb p n = p.frm.rotate 2 ⬝ᵥ n.1
  rw [row _ h.circle (cos_lt h)]
  simp [climb, dotProduct, Fin.sum_univ_succ]

theorem unit (h : p.Reach) (n) : |climb p n| ≤ 1 := by
  rw [climb_eq h]
  exact KSph.abs_le_one _ _

theorem bodyW (h : p.Reach) (n) : p.bodyW n = F (climb p n) :=
  congrFun (body _ h.circle (cos_lt h)) n

theorem price_sub (h : p.Reach) {n m : KS2} {r}
    (d : Price r (n.1 - m.1)) : Price r (p.bodyW n - p.bodyW m) := by
  rw [bodyW h, bodyW h]
  have pd := (Price.real (10000*p₀)).mul (price_climb h d).abs
  rw [zero_add] at pd
  exact pd.of_abs_le ((sub_le (unit h m) (unit h n)).trans (le_abs_self _))

theorem lifts_bodyW {P R : Type} [Reps P R] {U : Set P} {p : P → Reel} {n : P → KS2}
    (h : ∀ x ∈ U, (p x).Reach) (lp : LiftsOn p U) (ln : LiftsOn n U) :
    LiftsOn (fun x => (p x).bodyW (n x)) U := by
  have l := (lifts_iff.mp lp).snd
  have j : LiftsOn (fun x => climb (p x) (n x)) U :=
    (l.fst.mul (ln.ksph_val.apply 0)).add (l.snd.fst.mul (ln.ksph_val.apply 2))
  exact (Polar.lifts.comp j (fun x hx => abs_le.mp (unit (h x hx) _))).congr
    (fun x hx => (bodyW (h x hx) _).symm)

theorem even (h : p.Reach) : EvenZ p.r p.bodyW where
  even n := by
    have e : climb p (-n) = -climb p n := by
      change p.s * -_ + p.c * -_ = -(_ + _)
      ring
    rw [bodyW h, bodyW h, e, rim.even (unit h n)]
  reg := by
    refine ⟨lifts_bodyW (fun _ _ => h) (.const p) .id, ?_⟩
    intro n _ m a d
    have c : Arc (fun t => climb p (m t)) :=
      ((Arc.const _).mul (a.ksph_val.apply 0)).add ((Arc.const _).mul (a.ksph_val.apply 2))
    refine ((Polar.hol (unit h n) (low_h _)).arc c (fun t ht => ?_)).congr
      (fun t _ => (bodyW h _).symm)
    exact mem_disc.mpr ((price_climb h
      (mem_disc.mp (KSph.mem_kBall_iff.mp (d ht))).price).high
      (lt_of_lt_of_le (sub_lt_self _ Polar.a₀_pos) h.r_lo))

@[expose] def lng (p : Reel) (n : KS2) : K :=
  p.s * (-(Polar.D 1 (climb p n)) * n.1 1)

theorem dlng (h : p.Reach) (φ d z) :
    HasDifZ (fun x => p.bodyW (KS2.longitude (x+d) z)) φ 1
      (lng p (KS2.longitude (φ+d) z)) := by
  let c x := climb p (KS2.longitude (x+d) z)
  have a : HasDifZ c φ 1 (-(p.s * (KS2.longitude (φ+d) z).1 1)) := by
    simp [c, climb, KS2.longitude_val']
    have k := ((HasDifZ.const p.s).mul ((HasDifZ.const (K.sqrt (1-z^2))).mul
      (((HasDifZ.id (x := φ) (v := (1:K))).add (.const d)).cos))).add
        (HasDifZ.const (p.c * min 1 (max (-1) z)))
    simpa only [mul_zero,zero_mul,add_zero,zero_add,mul_one,mul_neg] using k
  simp only [bodyW h, lng]
  have eq (s b n : K) : s * (-b * n) = b * -(s*n) := by ring
  rw [eq]
  exact Polar.chain (f := c) (unit h _) a

theorem dp (h : p.Reach) (n) : Price 0 (Polar.D 1 (climb p n)) :=
  (Price.real _).of_abs_le ((rim.slope (unit h n)).trans (le_abs_self _))

theorem coord (n : KS2) (i) : Price 0 (n.1 i) :=
  Price.one.of_abs_le ((KSph.abs_le_one n i).trans (le_abs_self _))

theorem lng_price (h : p.Reach) (n) : Price 0 (lng p n) := by
  simpa only [lng,zero_add] using (price_s h).mul ((dp h n).neg.mul (coord n 1))

theorem lng_price_sub (h : p.Reach) {n m : KS2} {r q}
    (d : Price r (n.1 - m.1)) (s : Price q p.s) :
    Price (q+(r-(1-a₀))) (lng p n - lng p m) := by
  rw [lng, lng, ← mul_sub]
  apply s.mul
  have j := Polar.priceD_sub (unit h m) (unit h n) (price_climb h d)
  have id (a b x y : K) : -a*x - -b*y = -(a-b)*x + -b*(x-y) := by ring
  rw [id]
  apply Price.add
  · simpa only [add_zero] using j.neg.mul (coord n 1)
  · exact ((dp h m).neg.mul (d.apply 1)).mono
      (by rw [zero_add]; exact sub_le_self _ Polar.tick_nonneg)

theorem lip (h : p.Reach) (x y : K) :
    E p.s x - E p.s y ≲ₖ p.size * (x-y) := by
  have i := Polar.sub_le (Polar.unitZ (unit_s h) y) (Polar.unitZ (unit_s h) x)
  apply (KBound.of_abs_le (i.trans (le_abs_self _))).trans
  refine .mul_left (KBound.real _) (KBound.of_abs_le ?_)
  rw [abs_abs, Polar.Z, Polar.Z, ← mul_sub, abs_mul, abs_mul]
  exact mul_le_mul ((le_h p.s).trans (le_abs_self p.size)) (K.abs_cos_sub_cos_le ..)
    (abs_nonneg _) (abs_nonneg _)

theorem fog_climb {p : K → Reel} (hs : Fog haze 3 (p 0).size (fun t => (p t).s))
    (hc : Fog haze 3 1 (fun t => (p t).c)) {n : KS2} (hz : n.1 2 ≲ₖ[haze] plume) :
    Fog haze 3 (Polar.h (climb (p 0) n)) (fun t => climb (p t) n) := by
  set y := climb (p 0) n
  let L := Polar.h y
  have ly : y ≲ₖ[haze] L := .of_abs_le ((le_h y).trans (le_abs_self _))
  have lp : plume ≲ₖ[haze] L :=
    .of_le plume_pos.le (le_add_of_nonneg_left (abs_nonneg y))
  apply Fog.add _ (hc.mul_left (.constK (hz.trans lp)))
  refine (hs.mul (.constK (.rfl (x := n.1 0)))).mono ?_
  have lx := ly.sub (hc.zero_val.mul_left (hz.trans lp))
  rw [show y = _ from @Eq.refl K ((p 0).s * n.1 0 + (p 0).c * n.1 2), add_sub_cancel_right] at lx
  rw [Reel.size, add_mul]
  refine KBound.add ?_ (lp.mul_right (.of_abs_le ((KSph.abs_le_one n 0).trans (le_abs_self _))))
  exact (KBound.of_abs_le (by simp only [abs_mul, abs_abs]; exact le_rfl)).trans lx

end ClothCalc

namespace FrameCalc

open ClothCalc
open scoped Matrix

variable {p : Reel}

@[expose] def half (p : Reel) : K := (1+p.c)/2
@[expose] def u (p : Reel) : K := (half p).sqrt
@[expose] def v (p : Reel) : K := -p.s / (2*u p)

theorem half_pos (h : p.Reach) : 0 < half p := by
  rw [half]; linarith [h.cosine]

theorem half_price (h : p.Reach) : ExactPrice 0 (half p) := by
  refine ⟨Price.one.of_abs_le ?_, ?_⟩
  · rw [abs_of_pos (half_pos h), half, abs_one]
    linarith [(abs_le.mp (unit_c h)).2]
  · have k := (ExactPrice.real (by norm_num : (1:ℝ)/4 ≠ 0)).low
    rw [map_div₀,map_one,map_ofNat] at k
    apply k.of_abs_le
    rw [abs_of_pos (half_pos h), half, abs_of_pos (by norm_num)]
    linarith [h.cosine]

theorem u_sq (h : p.Reach) : u p ^2 = (1+p.c)/2 :=
  K.sq_sqrt (half_pos h).le

omit [Selection] in
theorem two : ExactPrice 0 (2:K) := by
  simpa only [map_ofNat] using (ExactPrice.real (by norm_num : (2:ℝ) ≠ 0))

theorem den (h : p.Reach) : ExactPrice 0 (2*u p) := by
  simpa [u] using two.mul ((half_price h).sqrt (half_pos h).le)

theorem frm_val (h : p.Reach) : p.frm.1 = packQ (arr3 0 (v p) 0) (u p) := by
  have a : v p ^ 2 = (1-p.c)/2 := by
    rw [v, div_pow, div_eq_iff (pow_ne_zero _ (den h).low.ne_zero), mul_pow, u_sq h]
    linear_combination h.circle
  set q := packQ (arr3 0 (v p) 0) (u p)
  have hp : q ⬝ᵥ q = 1 := by
    simp [q, packQ, dotProduct, Fin.sum_univ_four, ← sq, a, u_sq h]
    ring
  exact congrArg Subtype.val (KSph.toSph_val_self (n := 3) ⟨q,hp⟩)

theorem frm_pole (h : p.Reach) (hs : p.s = 0) : p.c = 1 ∧ p.frm = 1 := by
  have t := h.circle
  rw [hs, zero_pow (by decide), zero_add, sq_eq_one_iff] at t
  have a := t.resolve_right (cos_lt h).ne'
  refine ⟨a, Subtype.ext ?_⟩
  rw [frm_val h, KS3.val_one]
  norm_num [v,u,half,a,hs]
  rfl

theorem matrix (h : p.Reach) : p.frm.rotate =
    Matrix.of (arr3 (arr3 p.c 0 (-p.s)) (arr3 0 1 0) (arr3 p.s 0 p.c)) :=
  frame_matrix h.circle (neg_lt_iff_pos_add'.mp (cos_lt h))

theorem lifts_frm {P R : Type} [Reps P R] {p : P → Reel} {S : Set P}
    (h : ∀ x ∈ S, (p x).Reach) (l : LiftsOn p S) :
    LiftsOn (fun x => (p x).frm) S := by
  have sc := (lifts_iff.mp l).snd
  have a : LiftsOn (fun x => u (p x)) S :=
    (((LiftsOn.const 1).add sc.snd.fst).div (.const _) (fun _ _ => by norm_num)).sqrt
  have b : LiftsOn (fun x => v (p x)) S :=
    sc.fst.neg.div ((LiftsOn.const 2).mul a) (fun x hx => (den (h x hx)).low.ne_zero)
  rw [liftsOn_ksph_iff]
  refine LiftsOn.congr ?_ (fun x hx => (frm_val (h x hx)).symm)
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact .const _
  · exact b
  · exact .const _
  · exact a

theorem arc_frm [ArcTheory] [ElemTheory] {p : K → Reel} (h : ∀ t ∈ delta, (p t).Reach)
    (s : Arc (fun t => (p t).s)) (c : Arc (fun t => (p t).c)) :
    Arc (fun t => (p t).frm) := by
  have d : ∀ t ∈ delta, ExactPrice 0 (half (p t)) := fun t ht => half_price (h t ht)
  have e : ∀ t ∈ delta, ExactPrice 0 (2*u (p t)) := fun t ht => den (h t ht)
  have ah : Arc (fun t => half (p t)) :=
    ((Arc.const 1).add c).div (.const 2) (fun _ _ => two.price) two.low
  have au : Arc (fun t => u (p t)) :=
    ah.sqrt (d 0 zero_mem_delta).low
      (fun t ht => (d t ht).price.sub (d 0 zero_mem_delta).price)
  have av : Arc (fun t => v (p t)) :=
    s.neg.div ((Arc.const 2).mul au) (fun t ht => (e t ht).price) (e 0 zero_mem_delta).low
  change Arc (fun t => (p t).frm.1)
  refine Arc.congr ?_ (fun t ht => (frm_val (h t ht)).symm)
  intro i
  fin_cases i
  · exact .const _
  · exact av
  · exact .const _
  · exact au

end FrameCalc

namespace ClothCalc

variable [Book] [Loom] [Prime] [RimTheory]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [GenericTheory] [ElemTheory] [KmanTheory]

set_option linter.unusedSectionVars false

open Polar

variable {p : Reel}

private theorem lon (φ z) : Pack.lon 1 φ z = KS2.longitude φ z := by
  have r := Reads.one (A := KS3)
  have w := Reads.rep (KS2.longitude φ z)
  exact (r.ks2_rotate w).eq w (.of_forall (S2.rotate_one _))

theorem size_pos (p : Reel) : 0 < p.size := Polar.h_pos _

theorem size_bound (h : p.Reach) : p.size ≲ₖ 1 :=
  (kCeil (unit_s h)).abs.add
    ((plume_price.price.tinyu (by price [])).bound)

theorem size_price (p : Reel) : ExactPrice p.inclination p.size := by
  obtain ⟨_,q⟩ := exists_exact (size_pos p).ne'
  rw [inclination, exactPrice_iff_valZ.mp q, EReal.toReal_coe]
  exact q

theorem sine_price (p : Reel) : Price p.inclination p.s :=
  (size_price p).price.of_abs_le ((le_h p.s).trans (le_abs_self _))

private theorem dp0 (h : p.Reach) (φ) :
    HasDifZ (fun x => p.bodyW (KS2.longitude x 0)) φ 1 (lng p (KS2.longitude φ 0)) := by
  simpa only [add_zero] using dlng h φ 0 0

private theorem meridian {δ z : K} {q} (q0 : 0 < q) (d : Price q δ) (pz : Price q z) (φ) :
    Price q ((KS2.longitude (φ+δ) z).1 - (KS2.longitude φ 0).1) :=
  KS2.price_longitude_sub (pz.high q0) .zero (by simpa using d) (by simpa using pz)

theorem edge (h : p.Reach) : p.meter.Edge p.bodyW where
  price n := Polar.price (KS2.rotate _ n)
  equator ψ := by
    simp only [lon, (dp0 h ψ).difZ]
    exact lng_price h _
  shift {n} en {δ z} d := by
    have ne : n = a₁ := by simpa [meter,Meter.a,Meter.m] using en
    subst n
    have m := meridian (show 0 < p.r - 4*a₁ from sub_pos.mpr
      (lt_of_lt_of_le (by price []) h.r_lo)) d.fst d.snd
    simp only [lon]
    have le : 4*a₁ ≤ a₁*c 12 := by price []
    constructor
    · exact fun ψ => (price_sub h (m ψ)).mono (sub_le_sub_left le _)
    · intro ψ
      rw [((dlng h ψ δ z).sub (dp0 h ψ)).difZ]
      apply (lng_price_sub h (m ψ) (sine_price p)).mono
      have : p.meter.L ≤ p.r + p.inclination - (1-a₀) := min_le_right _ _
      linarith

theorem axial (h : p.Reach) :
    p.light p.bodyW = fun φ => E p.s φ / p.σ := by
  funext φ
  simp [light,bodyW h,climb,KS2.longitude_val φ 0 (by simp),E]

theorem cloth (h : p.Reach) : p.Cloth p.bodyW where
  even := even h
  edge := edge h
  rim ψ _ _ d pz :=
    (price_sub h (meridian (by norm_num) d pz ψ)).mono (by norm_num)
  lip x y := by
    rw [axial h, ← sub_div]
    exact ((lip h x y).divu (mass_same h).2).up
  light := by
    rw [axial h]
    simp only [div_eq_mul_inv]
    have r := ribbonE (unit_s h)
    refine ⟨⟨r.periodic.mul (.const _), r.lifts.mul (.const _),
      fun x => (r.hol x).mul (.const _)⟩, fun ψ => ?_, fun ψ => ?_⟩
    · rw [E,K.cos_add_pi,mul_neg,← Polar.Z,rim.even (unitZ (unit_s h) ψ)]
      rfl
    · have v := valE (unit_s h) ψ
      exact (((KBound.of_abs_le (v.trans (le_abs_self _))).trans
        (KBound.real _)).mul_left (mass_same h).invu.1).up

theorem thread {P R : Type} [Reps P R] {p : P → Reel} {U : Set P}
    (h : ∀ x ∈ U, (p x).Reach) (l : LiftsOn p U) :
    Thread p (fun x => (p x).bodyW) U where
  reel := l
  field := lifts_bodyW (fun x hx => h x.1 hx.1)
    (l.comp LiftsOn.id.fst (fun _ hx => hx.1)) LiftsOn.id.snd
  reach := h
  cloth x hx := cloth (h x hx)

theorem axial_slope (h : p.Reach) (φ) :
    difZ (p.light p.bodyW) φ 1 = difZ (E p.s) φ 1 / p.σ := by
  rw [axial h]
  simp only [div_eq_mul_inv]
  have hz : HolAt (E p.s) φ := ⟨_, (ribbonE (unit_s h)).hol φ⟩
  simpa only [mul_zero,add_zero] using ((hz.hasDifZ 1).mul (.const p.σ⁻¹)).difZ

variable {q : K → Reel}

theorem down {m n : ℕ} (h : Sweep n q) (l : m ≤ n) : Sweep m q :=
  ⟨h.reach,h.ell,h.ts,h.j.down l,h.w.down l,h.s.down l,h.c.down l,h.σ.down l,h.z.down l⟩

theorem hue_fog (h : Sweep 3 q) (φ) :
    Fog haze 3 1 (fun t => (q t).light (q t).bodyW φ) := by
  have h0 := h.reach 0 zero_mem_delta
  have e : Fog haze 3 1 (fun t => E (q t).s φ) := by
    have g := fogE (fun t ht => unit_s (h.reach t ht)) h.s φ
    have c : F 0 ≲ₖ[haze] 1 := (KBound.of_abs_le
      ((rim.value (z := 0) (by norm_num)).trans (le_abs_self _))).trans (.real _)
    simpa only [sub_add_cancel] using ((g.mono (size_bound h0).up).add (.constK c))
  exact (e.divu h.σ (mass_same h0).2.up).congr
    (fun t ht => (congrFun (axial (h.reach t ht)) φ).symm)

theorem slope_fog (h : Sweep 3 q) (φ) :
    Fog haze 3 (q 0).size (fun t => difZ ((q t).light (q t).bodyW) φ 1) := by
  have s := fogSlope (fun t ht => unit_s (h.reach t ht)) h.s φ
  exact (s.divu h.σ (mass_same (h.reach 0 zero_mem_delta)).2.up).congr
    (fun t ht => (axial_slope (h.reach t ht) φ).symm)

theorem loop (h : Sweep 3 q) : Loop q (fun t => (q t).bodyW) where
  toSweep := down h (by decide)
  cloth t ht := cloth (h.reach t ht)
  band ψ z hz := by
    have h0 := h.reach 0 zero_mem_delta
    have tiny : z ≺ₖ plume :=
      (high_iff_kstrict.mp (hz.high (lt_of_lt_of_le (by price [])
        (sub_le_sub_right h0.r_lo (4*a₁))))).down
    have p : plume ≺ₖ 1 := plume_price.price.tinyu (by price [])
    let n := KS2.longitude ψ z
    have nz : n.1 2 ≲ₖ[haze] plume := by
      have one := (tiny.trans_bound p.bound).lt.le
      rw [abs_one] at one
      dsimp [n]
      rw [KS2.longitude_val ψ z one]
      exact tiny.bound.up
    exact (arcD (unit h0 n) (fog_climb h.s h.c nz) 0).congr
      (fun t ht => (bodyW (h.reach t ht) n).symm)

theorem arc_bodyW (h : Sweep 3 q) (n : KS2) :
    Delay 2 (fun t => (q t).bodyW n) := by
  have h0 := h.reach 0 zero_mem_delta
  let g t := climb (q t) n
  have a : Arc g := (h.s.arc.mul (.const _)).add (h.c.arc.mul (.const _))
  have b t ht : Price 0 (g t) := (kCeil (unit (h.reach t ht) n)).priceu
  have d t (ht : t ∈ delta) : g (mon 2*t) ∈ disc (1-a₀) (g 0) := by
    have p := (Delay.zero_iff.mpr a).price le_rfl b (by norm_num : (0:ℝ) ≤ 2) ht
    rw [zero_add] at p
    exact mem_disc.mpr (p.high (by price []))
  exact ((Polar.hol (unit h0 n) (low_h _)).arc
    (Delay.of_arc a (by norm_num)).arc (fun t ht => d t ht)).congr
      (fun t ht => (bodyW (h.reach _ (Delay.mem (by norm_num) ht)) n).symm)

/-! ## On smaller discs

Arbitrary analytic parameter paths through the region automatically
satisfy sweep estimates, after a modest shrink. -/

theorem j_bound (h : p.Reach) : p.j ≲ₖ[haze] (K.sqrt p.Λ)⁻¹ := by
  have d := h.imbal.mul_left (KBound.refl ((K.sqrt p.Λ)⁻¹))
  rwa [mul_inv_cancel_right₀ h.root_large.nz] at d

theorem z_bound (h : p.Reach) : p.z ≲ₖ 1 :=
  (KBound.of_abs_le (h.tune.trans (le_abs_self _))).trans Selection.small.bound

theorem sweep_const (h : p.Reach) : Sweep 3 (fun _ => p) where
  reach _ _ := h
  ell _ _ := rfl
  ts _ _ := rfl
  j := .constK (j_bound h)
  w := .constK h.tube
  s := .constK (.of_abs_le ((le_h p.s).trans (le_abs_self _)))
  c := .constK (kCeil (unit_c h))
  σ := .constK (mass_same h).1.up
  z := .constK (z_bound h).up

theorem fog_tiny {b : Budget} {n} {M : K} {f : K → K} {r s} (a : Arc f)
    (v : f 0 ≲ₖ[b] M) (d : ∀ t ∈ delta, Price r (f t - f 0))
    (m : Low s M) (lt : s < r) : Fog b n M f := by
  have e := a.sub (.const (f 0))
  have j x (h : Price r x) : x ≲ₖ[b] M :=
    ((high_iff_kstrict.mp (h.high lt)).trans_bound
      (low_iff_kbound.mp m)).down.bound.up
  have k : Fog b n M (fun t => f t - f 0) :=
    fog_scalar_iff.mpr ⟨e,fun t ht => j _ (d t ht),fun i _ => j _ (e.price_coeffZ d i)⟩
  simpa only [sub_add_cancel] using k.add (.constK v)

theorem fog_shrink {b : Budget} {n} {M : K} {f : K → K}
    (a : Arc f) (v : f 0 ≲ₖ[b] M) (m : Low 1 M)
    (d : ∀ t ∈ delta, Price (-1) (f t)) :
    Fog b n M (fun t => f (mon 5*t)) :=
  fog_tiny (Delay.of_arc a (by norm_num)).arc (by simpa only [mul_zero])
    (r := -1+5) (fun t ht => by simpa only [zero_add,mul_zero] using
      (Delay.zero_iff.mpr a).price le_rfl d (by norm_num : (0:ℝ) ≤ 5) ht) m (by norm_num)

theorem sweep_shrink (h : ∀ t ∈ delta, (q t).Reach)
    (he : ∀ t ∈ delta, (q t).ell = (q 0).ell) (hs : ∀ t ∈ delta, (q t).ts = (q 0).ts)
    (a : Arc q) : Sweep 3 (fun t => q (mon 5*t)) := by
  have m := fun t (ht : t ∈ delta) => Delay.mem (by norm_num : (0:ℝ) ≤ 5) ht
  have b := Reel.arc_iff.mp a
  have h0 := h 0 zero_mem_delta
  have v := sweep_const h0
  have l : Low 1 (1:K) := (ExactPrice.one).low.mono zero_le_one
  have n : (-1:ℝ) ≤ 0 := by norm_num
  refine ⟨fun t ht => h _ (m t ht),fun t ht => by rw [mul_zero,he _ (m t ht)],
    fun t ht => by rw [mul_zero,hs _ (m t ht)], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_zero]
    have p : Price 0 (q 0).Λ := (Price.log _).neg
    exact fog_shrink b.fst.snd.snd.fst v.j.zero_val
      ((p.sqrt.inv h0.root_large.nz).mono (by norm_num))
      (fun t ht => (haze_price (h t ht).j_small.bound).mono n)
  · rw [mul_zero]
    have k : Low 0 (q 0).k := by
      rw [low_iff_kbound, mon_zero]
      exact h0.k_large.bound.mono haze_le_thin
    exact fog_shrink b.fst.snd.snd.snd v.w.zero_val (k.mono zero_le_one)
      (fun t ht => (h t ht).right.mono (by price []))
  · rw [mul_zero]
    exact fog_shrink b.snd.fst v.s.zero_val ((low_h _).mono (by price []))
      (fun t ht => (price_s (h t ht)).mono n)
  · exact fog_shrink b.snd.snd.fst v.c.zero_val l (fun t ht => (price_c (h t ht)).mono n)
  · exact fog_shrink b.snd.snd.snd.fst v.σ.zero_val l
      (fun t ht => (mass_same (h t ht)).1.priceu.mono n)
  · exact fog_shrink b.snd.snd.snd.snd v.z.zero_val l
      (fun t ht => (z_bound (h t ht)).priceu.mono n)

theorem mono_delay {r s} (a : Delay r q) (l : r ≤ s) : Delay s q :=
  Delay.mono (f := fun t => Reel.tuple (q t)) a l

end ClothCalc

/-! ## Leading cusp torque

Near the equator of the candidate cell, integrate the external
field torque against its longitude marginal. The rotation about
minus the body y-axis differentiates polar height there by c cos φ.
We retain the factor c explicitly (important even when c is tiny).
Here we analyze the coefficient `pluck` of this factor.
-/

namespace Tine

variable [Book] [Loom] [Prime] [RimTheory]
variable [Limit] [Hart.Theory] [Stages]

open Polar ClothCalc

@[expose] def P := Pstar * (2/K.pi)

@[expose] def test (p : Reel) (φ : K) := K.cos φ * Polar.D 1 (Polar.Z p.s φ)

/-- The principal mass per longitude. -/
@[expose] def mat (p : Reel) (φ : K) :=
  ∑ i ∈ Finset.univ.erase 0, ∑ j, (p.base (p.light p.bodyW)).m i j φ

@[expose] def pluck (p : Reel) :=
  ∫ᶻ φ, test p φ * (mat p φ / p.σ) ∂circleZ

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [GenericTheory] [ElemTheory] [KmanTheory]

set_option linter.unusedSectionVars false

theorem Ppos : 0 < P := mul_pos Polar.star.1 (div_pos (by norm_num) K.pi_pos)

theorem Psame : P ≐ₖ 1 :=
  Polar.star.2.mulu ((kUnit 2).divu (.real Real.pi_ne_zero))

theorem Psmall : P ≤ 1e-10 := by
  have v : (2:K) ≤ K.pi := by
    simpa only [map_ofNat,K.pi] using K.real_strictMono.monotone Real.two_le_pi
  refine (mul_le_of_le_one_right Polar.star.1.le ((div_le_one K.pi_pos).mpr v)).trans
    (Polar.bound.trans ?_)
  have i : 100000*p₀ ≤ 1e-10 := by unfold p₀; price []
  have j := K.real_strictMono.monotone i
  norm_num [map_ofNat,one_div] at j ⊢
  exact j

variable {p : Reel} {q : K → Reel}

theorem lifts_test (h : p.Reach) {S : Set K} : LiftsOn (test p) S :=
  LiftsOn.id.cos.mul ((liftsD 1).comp ((LiftsOn.const _).mul LiftsOn.id.cos)
    (fun _ _ => abs_le.mp (unitZ (unit_s h) _)))

theorem lifts_mat (h : p.Reach) {S : Set K} : LiftsOn (mat p) S := by
  have b := Stages.base h (cloth h).light
  exact .sum (fun i _ => .sum (fun j _ => ((b.band i).m j).lifts.mono (Set.subset_univ S)))

theorem test_fog (h : Sweep 3 q) (φ) : Fog haze 3 1 (fun t => test (q t) φ) :=
  (Fog.constK (kCeil (K.abs_cos_le_one φ))).mul_left
    (fogD1 (fun t ht => unitZ (unit_s (h.reach t ht)) φ) (fogZ (f := fun t => (q t).s) h.s φ) le_rfl)

theorem mat_fog (h : Sweep 3 q) (φ) :
    Fog haze 3 (q 0).k⁻¹ (fun t => mat (q t) φ / (q t).σ - 1) := by
  have b := Stages.base_fog h (fun t ht => (cloth (h.reach t ht)).light) (hue_fog h)
  have g : Fog haze 3 (q 0).k⁻¹ (fun t => mat (q t) φ - (q t).σ) := b.mass φ
  exact (g.divu h.σ (mass_same (h.reach 0 zero_mem_delta)).2.up).congr
    (fun t ht => by simp only [sub_div, div_self (mass_pos (h.reach t ht)).ne'])

private def bare (p : Reel) := integralZ circleZ (test p)

private theorem bare_fog (h : Sweep 3 q) : Fog haze 3 1 (fun t => bare (q t)) := by
  simpa only [bare,circleZ_mass,one_mul] using
    (fog_integralZ (μ := circleZ) (fun φ _ => test_fog h φ)
      (fun t ht => lifts_test (h.reach t ht)))

private theorem correction (h : Sweep 3 q) :
    Fog haze 3 (q 0).k⁻¹ (fun t => pluck (q t) - bare (q t)) := by
  simp only [pluck,bare,← integralZ_sub]
  let f (p : Reel) φ := test p φ * (mat p φ / p.σ - 1)
  have l t (ht : t ∈ delta) : LiftsOn (f (q t)) circleZ.set := by
    have hp := h.reach t ht
    exact (lifts_test hp).mul (((lifts_mat hp).div (.const _) (fun _ _ =>
      (mass_pos hp).ne')).sub (.const _))
  have a φ : Fog haze 3 (q 0).k⁻¹ (fun t => f (q t) φ) :=
    (test_fog h φ).mul_left (mat_fog h φ)
  simpa only [circleZ_mass,one_mul,f,mul_sub,mul_one] using
    fog_integralZ (fun φ _ => a φ) l

theorem pluck_fog (h : Sweep 3 q) : Fog haze 3 1 (fun t => pluck (q t)) := by
  have k := (h.reach 0 zero_mem_delta).k_large.bound.invu
  simpa only [sub_add_cancel] using ((correction h).mono k).add (bare_fog h)

private theorem bare_price (h : p.Reach) (spos : 0 < p.s) (s : p.s ≐ₖ 1) :
    Price (1/10) (bare p + P) := by
  rw [bare, P, ← Polar.avg_abs_cos, ← integralZ_const_mul, ← integralZ_add]
  refine price_circleZ ((lifts_test h).add ((LiftsOn.const _).mul LiftsOn.id.cos.abs)) ?_
  intro φ _
  have d := wedgeD (unitZ (unit_s h) φ)
  let v := Polar.D 1 (Z p.s φ)
  change Price (1/10) (v * (p.s * K.cos φ) + _) at d
  change Price (1/10) (K.cos φ * v + _)
  rw [show |Z p.s φ| = p.s * |K.cos φ| by rw [Polar.Z,abs_mul,abs_of_pos spos],
    show v * (p.s * K.cos φ) + Pstar * (p.s * |K.cos φ|) =
      p.s * (K.cos φ * v + Pstar * |K.cos φ|) by ring] at d
  have k := s.invu.1.priceu.mul d
  rwa [zero_add, inv_mul_cancel_left₀ spos.ne'] at k

/-- On inclined membranes: longitude torque coefficient ≈ minus
the wedge coefficient, also to first order. -/
theorem pluck_near (h : Sweep 3 q)
    (spos : ∀ t ∈ delta, 0 < (q t).s) (s : ∀ t ∈ delta, (q t).s ≐ₖ 1) :
    Speck (fun t => pluck (q t) + P) := by
  have a : Speck (fun t => bare (q t) + P) :=
    .of_price (.of_arc ((bare_fog h).arc.add (.const P))) (by unfold flare; price [])
      (fun t ht => let j := patch_subset ht; bare_price (h.reach t j) (spos t j) (s t j))
  have k := (h.reach 0 zero_mem_delta).k_large.inv_rev one_ne_zero
  rw [inv_one] at k
  exact ((Speck.of_fog (correction h) k).add a).congr (fun _ _ => by
    simp only [← add_assoc, sub_add_cancel])

end Tine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone
