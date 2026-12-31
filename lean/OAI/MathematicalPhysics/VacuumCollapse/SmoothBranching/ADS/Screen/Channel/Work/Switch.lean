module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Transfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Work.Laboratory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI

/-!
# Switching between bulk and column

Both directions on middle boxes use the two polar null coordinates.
In restriction the chart displacement corresponding to a column
displacement is affine, and the frequency rule follows by projecting
allowed frequencies to column frequencies. In transition (at a
narrower strip) displacement goes from chart to column, and the
now-missing longitudinal frequency is cheap because of the narrow
width.

See ADS qecho, qpre.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Work.Switch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/- Uniform implementation sections with full contract context. -/

set_option linter.unusedSectionVars false

section

open ZoomCalc Wave Echo
open Echo.Rays (Dir Vec)
open scoped Matrix

variable [Request] [Design] [Block] [Loom]
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [KmanTheory]
  [Box.LocalTheory] [Box.ChartTheory] [Rays.Theory] [TorusTheory] [Box.StainTheory]

variable {P : Plan} {σ : Dir} {R : Reach} {x y a : K} {r : ℝ}
variable {n : KS2} {l : Phase} {u η : Box.Patch}
variable {f g : Channel.Field K}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {F : Channel.Field A}

local notation "road" => Set.Icc 0 (K.pi/2)
local notation "wall" => K.pi / 2

attribute [local instance] domains strides halos footprint regularity through

attribute [local instance] ground algebra families
variable [PhasePaletteTheory]

open scoped KArith Ultra.Auction

open Echo.Rays Wave.Lab

variable {k : ℝ} {τ : K}

/-! ## Geometry of restriction -/

lemma polarLift : Lifts (Function.uncurry KS3.polar) :=
  ⟨fun z => S3.polar z.1 z.2, fun _ _ _ hz => hz.fst.polar hz.snd⟩

lemma polarArc {x : K → K} {n : K → KS2} (hx : Arc x) (hp : ∀ t ∈ delta, Price 0 (x t)) (hn : Arc n) :
    Arc (fun t => KS3.polar (x t) (n t)) := by
  have hv : Arc (fun t => (n t).1) := hn
  have p t ht := (hp t ht).sub (hp _ zero_mem_delta)
  have v := (hx.sin p).smul hv
  change Arc (fun t => (KS3.polar (x t) (n t)).1)
  simp only [KS3.val_polar]
  intro i; fin_cases i
  · exact v.apply 0
  · exact v.apply 1
  · exact v.apply 2
  · exact hx.cos p

lemma polarBall (hd : High r (y-x)) {m : KS2} (ha : High r (K.sin x • (m.1-n.1))) :
    KS3.polar y m ∈ kBall r (KS3.polar x n) := by
  have c := hd.of_abs_le (K.abs_cos_sub_cos_le _ _)
  have h := hd.of_abs_le (K.abs_sin_sub_sin_le _ _)
  have v : High r (K.sin y • m.1 - K.sin x • n.1) := by
    rw [smul_sub] at ha
    apply High.sub_trans _ ha
    rw [←sub_smul]
    zprice [h, exactPrice_ksph_val m]
  change High r ((KS3.polar y m).1-(KS3.polar x n).1)
  rw [KS3.val_polar, KS3.val_polar, high_pi_iff]
  intro i; fin_cases i
  · exact v.apply 0
  · exact v.apply 1
  · exact v.apply 2
  · exact c

/-- Point on a shifted leg. -/
def pt (σ : Dir) (τ x : K) (n : KS2) : KESU := (σ.val*x+τ, KS3.polar x n)

lemma ptStereo : KESU.stereo (pt σ τ x n) =
    ktx (σ.val*x+τ) ((K.sin x/(1+K.cos x)) • n.1) := by
  have e : KSph.denom true (KS3.polar x n) = 1+K.cos x := by
    change 1+1*KS3.z _ = _
    rw [KS3.z_polar, one_mul]
  have vtx (t : K) (v : Vec) : vecT t v = ktx t v := by funext i; fin_cases i <;> rfl
  change vecT (σ.val*x+τ) (KSph.stereo true (KS3.polar x n)) = _
  rw [vtx]
  apply congrArg (ktx _)
  funext i
  rw [KSph.stereo, e]
  have v : (KS3.polar x n).val i.castSucc = K.sin x * n.1 i := by
    rw [KS3.val_polar]
    fin_cases i <;> rfl
  rw [v, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm (K.sin x) (_⁻¹), mul_assoc]

lemma chiPt (hx : x ∈ road) : χ (pt σ τ x n) = x := chiAxis σ n hx

lemma half (hx : x ∈ road) : pt σ τ x n ∈ KESU.half :=
  (KS3.z_nonneg_iff _).mpr ((chiAxis σ n hx).le.trans hx.2)

lemma halfAxis (hx : x ∈ road) : axis σ x n ∈ KESU.half :=
  (KS3.z_nonneg_iff _).mpr ((chiAxis σ n hx).le.trans hx.2)

lemma ang (hx : x ∈ road) (pos : 0 < x) :
    Rays.n (pt σ τ x n) = n.1 :=
  n_polar _ _ _ pos (hx.2.trans_lt (by karith [K.pi_pos]))

lemma angAxis (hx : x ∈ road) (pos : 0 < x) : Rays.n (axis σ x n) = n.1 :=
  n_polar _ _ _ pos (hx.2.trans_lt (by karith [K.pi_pos]))

lemma sinValue (hx : x ∈ road) (j : ℝ) :
    High j (K.sin x) ↔ High j x := by
  have hp (p) : Price p (K.sin x) ↔ Price p x :=
    ⟨Price.of_sin (by rw [abs_of_nonneg hx.1]; exact hx.2), Price.sin_of⟩
  simp only [High, hp]

lemma sinRel (hx : x ∈ road) {y : K} (hy : y ≠ 0) :
    High 0 (K.sin x/y) ↔ High 0 (x/y) := by
  obtain ⟨_, hp⟩ := exists_exact hy
  rw [hp.div_high_zero_iff, hp.div_high_zero_iff, sinValue hx]

attribute [local price_def] Center Edge Core

lemma core (G : Good P) (hx : x ∈ road) :
    Core P.s.L (axis σ x n) ↔ Center P x := by
  have a : Rays.s (axis σ x n) = K.sin x := congrArg _ (chiAxis _ _ hx)
  have W := width G
  rw [Center, ←sinRel hx (W.ne _)]
  constructor
  · intro h
    have e := h.exact_co_rel W σ
    rw [coAxis _ _ hx] at e
    zprice [e, a, h]
  · intro h
    by_contra he
    have e := polar_co_rel he W σ
    rw [coAxis _ _ hx, a] at e
    zprice [h, e, W.ne 0, a, s_ne he]

lemma rim (G : Good P) (hx : x ∈ road) :
    Rim P.s.L P.p (axis σ x n) ↔ Edge P x := by
  obtain ⟨_, hp⟩ := (width G).exactAt 0
  rw [rim_iff_co (width G) G.pos σ, coAxis _ _ hx, Edge, hp.div_price_iff, hp.div_price_iff,
    price_z_iff, chiAxis _ _ hx]
  exact ⟨Price.sub_symm, Price.sub_symm⟩

lemma nonCore (G : Good P) (hx : x ∈ middle P) : ¬ Core P.s.L (axis σ x n) :=
  (core G hx.1).not.mpr hx.2.1

lemma nonRim (G : Good P) (hx : x ∈ middle P) : ¬ Rim P.s.L P.p (axis σ x n) :=
  (rim G hx.1).not.mpr hx.2.2

section
variable (v : P.Valid k)
include v

lemma tiny (ht : Price (2*k) τ) (s : K) : High P.p (τ/P.s.L s) := by
  zprice [ht, v.strip.floor s, tierMargin v]

lemma adj (ht : Price (2*k) τ) :
    Adj P.s.L P.p (axis σ x n) (pt σ τ x n) := by
  constructor
  · intro _
    refine ⟨?_, ?_⟩
    · simpa only [pt, axis, add_sub_cancel_left] using (tiny v ht (σ.val*x)).price
    · rw [show (pt σ τ x n).2 = (axis σ x n).2 from rfl, sub_self, smul_zero]; exact .zero
  · intro _
    refine ⟨fun s => ?_, ?_⟩
    · rw [show co (pt σ τ x n) s - co (axis σ x n) s = τ from ?_]
      · exact (tiny v ht _).price
      · unfold co; change _ - s.val * χ (axis σ x n) - _ = _
        rw [sub_sub_sub_cancel_right]; exact add_sub_cancel_left ..
    · rw [show Rays.n (pt σ τ x n) = Rays.n (axis σ x n) from rfl, sub_self]; exact .zero

variable (G : Good P)
include G

lemma noHit (hx : x ∈ road) (hm : x ∉ middle P) {i} :
    ¬Hit P (axis σ x n) i := by
  intro h
  apply hm
  exact ⟨hx, (core G hx).not.mp (h.not_core v),
    (rim G hx).not.mp (h.radial_not_rim v G.present (radialAxis G σ n hx))⟩

lemma noHitPt (hx : x ∈ road) (hm : x ∉ middle P) (ht : Price (2*k) τ) {i} :
    ¬Hit P (pt σ τ x n) i :=
  fun h => noHit v G hx hm (h.adj v ((adj v ht).symm v.width G.pos))
end

lemma coreSize (v : P.Valid k) {z} (hc : Core P.s.L z) :
    P.coreWidth z ≠ 0 ∧ Low (2*k) (P.coreWidth z) ∧
    Price 0 (mon P.p * Rays.s z / P.coreWidth z) := by
  have l := v.strip.floor z.1
  have ne := v.width.ne z.1
  have tier := tierMargin v
  unfold Plan.coreWidth
  cases h : P.heat with
  | none =>
    dsimp only [Box.spanAt]; zprice [l, ne, tier, hc]
  | some j =>
    have big : 15 + P.p < k := by zprice [v.tier.2, v.lower]
    have bound := v.heat j h
    dsimp only
    split <;> rename_i e <;> zprice [e, l, ne, big, bound, tier]

lemma sinPrice (hx : x ∈ road) (hp : Price r (K.sin x)) : Price r x :=
  Price.of_sin (by rw [abs_of_nonneg hx.1]; exact hx.2) hp

section
open scoped ZoomCalc.KGrow
variable (v : P.Valid k) (G : Good P) (ht : Price (2*k) τ) (le : 2*k ≤ r)
variable (hx : x ∈ road) {m : KS2} (ha : m ∈ kBall P.p n)
    (hy : y ∈ window x ((halo P r).rad x)) (hd : y ∈ road)
include v G ht le hx ha hy hd

lemma nearCore (c : Center P x) : pt σ τ y m ∈ P.coreDisc (axis σ x n) := by
  let z := axis σ x n
  have hc : Core P.s.L z := (core G hx).mpr c
  have e : Rays.s z = K.sin x := congrArg _ (chiAxis _ _ hx)
  have rel : High 0 (x/P.s.L z.1) :=
    (sinRel hx (v.width.ne z.1)).mp (by rw [←e]; exact hc)
  rw [c.halo_rad] at hy
  refine ⟨half hd, ?_, ?_⟩
  · have d : High P.p ((y-x)/P.s.L z.1) := by
      obtain ⟨t, h, rfl⟩ := hy
      rw [add_sub_cancel_left]
      zprice [h, rel, v.strip.floor z.1, tierMargin v, le]
    rw [show (pt σ τ y m).1-(axis σ x n).1 = σ.val*(y-x)+τ from by dsimp [pt, axis]; karith,
      add_div, mul_div_assoc]
    exact High.add (by change High _ (_* ((y-x)/P.s.L z.1)); zprice [σ.price_val, d]) (tiny v ht _)
  · obtain ⟨ne, lo, h⟩ := coreSize v hc
    obtain ⟨q, hq⟩ := exists_exact ne
    have p : Price (q-P.p) (K.sin x) := by zprice [h, hq, e]
    have d : High q (y-x) := by
      obtain ⟨t, g, rfl⟩ := hy; rw [add_sub_cancel_left]
      zprice [sinPrice hx p, g, hq, lo, le]
    change High P.p (m.1-n.1) at ha
    have angle : High q (K.sin x • (m.1-n.1)) := by zprice [ha, p]
    have dz : High q ((pt σ τ y m).2.1-z.2.1) := polarBall d angle
    change High 0 ((P.coreWidth z)⁻¹ • ((pt σ τ y m).2.1-z.2.1))
    zprice [dz, hq]

lemma nearRim (e : Edge P x) : pt σ τ y m ∈ P.rimDisc (axis σ x n) := by
  let z := axis σ x n
  have hz : Rim P.s.L P.p z := (rim G hx).mpr e
  have hxz := chiAxis σ n hx
  change χ z = x at hxz
  have hm : ¬ ∃ i, Hit P z i := fun ⟨_, h⟩ => noHit v G hx e.not_middle h
  obtain ⟨q, hq⟩ := v.width.exactAt (Rays.mid z)
  have low := v.strip.floor (Rays.mid z)
  have p := (hz.price_χ hq).sub_symm
  rw [hxz] at p
  have d : High (P.p+q) (y-x) := by
    rw [hedge G _ e] at hy
    obtain ⟨t, g, rfl⟩ := hy; rw [add_sub_cancel_left]
    zprice [p, g, low, hq, le, tierMargin v]
  have px : 0 < x := zero_lt_one.trans (right G.one_middle e)
  have d0 : High 0 (y-x) := by zprice [d, hq, G.pos, v.width.price (Rays.mid z)]
  have py : 0 < y := by kgrow [d0, right G.one_middle e]
  have width : P.rimWidth z = P.p := ite_eq_right hm
  change pt σ τ y m ∈ P.rimDisc z
  refine ⟨half hd, ?_, ?_, ?_⟩
  · rw [width, show (pt σ τ y m).1-z.1 = σ.val*(y-x)+τ from by dsimp [pt, z, axis]; karith]
    zprice [σ.price_val, d, hq, ht, low, tierMargin v]
  · rw [width, ang hd py, show Rays.n z = _ from angAxis hx px]
    exact ha
  · have depth : P.rimDepth z = KESU.z z + mon 1.2 * P.s.L (Rays.mid z) := ite_eq_right hm
    have zl : 0 ≤ KESU.z z := halfAxis hx
    have lp := v.width.pos (Rays.mid z)
    obtain ⟨s, hs⟩ := exists_exact (show P.rimDepth z ≠ 0 by rw [depth]; zprice +sign [zl, lp])
    have sp : Price s (KESU.z z) := by zprice +sign [hs, depth, zl, lp]
    have xsp := price_z_iff.mp sp
    rw [hxz] at xsp
    have sr : s ≤ r := by zprice +sign [hs, depth, zl, lp, hq, low, le, v.lower]
    have d : High s (y-x) := by
      rw [hedge G _ e] at hy
      obtain ⟨t, g, rfl⟩ := hy; rw [add_sub_cancel_left]
      zprice [sr, g, xsp]
    rw [chiPt hd, hxz]
    zprice [d, hs]

end

variable {ν : Phase} {U : TField K}

/-- Restriction with fixed offset, in stamp coordinates. -/
def image (U : TField K) (ν : Phase) (σ : Dir) (τ : K) : Channel.Field K :=
  fun θ x n => U (θ + (σ.val*x+τ) • ν) (KESU.stereo (pt σ τ x n))

/-! ## Regularity and quiet endpoints -/

abbrev Base := K × Phase × K × KS2

def base : Set Base := Set.univ ×ˢ belt road

def clock (σ : Dir) (z : Base) := σ.val * z.2.2.1 + z.1

lemma tightClock (σ : Dir) : TightZ (clock σ) base where
  lifts := ((LiftsOn.const _).mul LiftsOn.id.snd.snd.fst).add LiftsOn.id.fst
  hol := ((Hol.const _).mul Hol.id.snd.snd.fst).add Hol.id.fst
  mapsTo_thick := by
    intro r _ z _ z' h
    rw [kBall_prod, kBall_prod, kBall_prod] at h
    have a : High r (z'.1-z.1) := h.1
    have b : High r (z'.2.2.1-z.2.2.1) := h.2.2.1
    change High r (clock σ z'-clock σ z)
    rw [clock, clock, add_sub_add_comm, ←mul_sub]
    zprice [a, b, σ.price_val]

lemma priceRoad (h : x ∈ road) : Price 0 x := wallPrice.price.of_le h.1 h.2

lemma priceBase {z} (h : z ∈ kThick 0 base) : Price 0 z.2.2.1 := by
  obtain ⟨w, hw, d⟩ := h
  rw [kBall_prod, kBall_prod, kBall_prod] at d
  zprice [priceRoad hw.2, show High 0 (z.2.2.1-w.2.2.1) from d.2.2.1]

lemma tightPt (σ : Dir) : TightZ (fun z => pt σ z.1 z.2.2.1 z.2.2.2) base := by
  apply (tightClock σ).pair (f' := fun z => KS3.polar z.2.2.1 z.2.2.2)
  refine ⟨polarLift.comp LiftsOn.id.snd.snd (fun _ _ => trivial),
    fun _ az dz => polarArc az.snd.snd.fst (fun _ ht => priceBase (dz ht)) az.snd.snd.snd, ?_⟩
  intro r _ z _ z' h
  rw [kBall_prod, kBall_prod, kBall_prod] at h
  have a : High r (z'.2.2.2.1 - z.2.2.2.1) := h.2.2.2
  exact polarBall h.2.2.1 (by zprice [a, Price.sin z.2.2.1])

lemma tightPhase (σ : Dir) (hn : Price 0 ν) :
    TightZ (fun z : Base => z.2.1 + clock σ z • ν) base where
  lifts := LiftsOn.id.snd.fst.add ((tightClock σ).lifts.smul (.const ν))
  hol := by
    intro z az dz
    apply Phase.arc_iff.mpr
    intro i
    have h := ((tightClock σ).hol az dz).smul (.const (ν i))
    exact (Phase.arc_iff.mp az.snd.fst i).add h
  mapsTo_thick := by
    intro r hr z hz z' h
    have c : High r (clock σ z'-clock σ z) := (tightClock σ).mapsTo_thick hr z hz h
    rw [kBall_prod, kBall_prod] at h
    change High r (_-_)
    rw [add_sub_add_comm, ←sub_smul]
    exact High.add h.2.1 (by zprice [c, hn])

structure Trip (P : Plan) (k : ℝ) (σ : Dir) (U : TField K) (ν : Phase) : Prop where
  v : P.Valid k
  good : Good P
  bulk : P.Bulk k U
  cost : Price 0 ν

namespace Trip
variable (T : Trip P k σ U ν)
include T

lemma width : Wide P (2*k) := T.good.wide T.v le_rfl

lemma pos : 0 < 2*k := rpos T.width

lemma reg :
    RegularZ (2*k) (fun z : Base => (image U ν σ z.1).flat z.2) base := by
  have pt := tightZ_kesu_stereo.comp (tightPt σ) (fun _ h => half h.2)
  have i := T.bulk.regularZ.pre ((tightPhase σ T.cost).pair pt) T.pos.le
    (fun _ h => ⟨trivial, KESU.mapsTo_stereo (half h.2)⟩)
  exact i

lemma regImage (τ) : RegularZ (2*k) (image U ν σ τ).flat (belt road) := by
  have i := T.reg.pre ((TightZ.const τ).pair (TightZ.id (s := belt road))) T.pos.le
    (fun _ h => ⟨trivial, h⟩)
  exact i

lemma neutralInput (ht : Price (2*k) τ) (hx : x ∈ road) (hm : x ∉ middle P) θ φ n :
    U θ (KESU.stereo (pt σ τ x n)) = U φ (KESU.stereo (pt σ τ x n)) := by
  apply T.bulk.depends T.v (KESU.mapsTo_stereo (half hx))
  rw [KESU.unstereo_stereo _ (KESU.low_denom (half hx)).ne_zero]
  exact fun _ h => False.elim (noHitPt T.v T.good hx hm ht h)

lemma endHol (ht : Price (2*k) τ) (hx : x ∈ road) (hm : x ∉ middle P) θ n :
    Hol (Function.uncurry (image U ν σ τ θ))
      ((window x ((halo P (2*k)).rad x) ∩ road) ×ˢ kBall P.p n) := by
  intro z az dz
  have polar := polarArc az.fst (fun _ h => priceRoad (dz h).1.2) az.snd
  have path : Arc (fun t => pt σ τ (z t).1 (z t).2) :=
    (((Arc.const _).mul az.fst).add (.const _)).pair polar
  have cp : Arc (fun t => U θ (KESU.stereo (pt σ τ (z t).1 (z t).2))) := by
    have d : axis σ x n ∈ KESU.half := halfAxis hx
    rcases T.width.ready.ends _ (sub_halo hx) hm with c|e
    · have a := T.bulk.core T.v d ((core T.good hx).mpr c) θ path
        (fun _ h => nearCore T.v T.good ht le_rfl hx (dz h).2 (dz h).1.1 (dz h).1.2 c)
      exact a
    · have a := T.bulk.rim T.v d ((rim T.good hx).mpr e) θ path
        (fun _ h => nearRim T.v T.good ht le_rfl hx (dz h).2 (dz h).1.1 (dz h).1.2 e)
      exact a
  have stay := T.width.ready.window_radius (sub_halo hx) hm
  exact cp.congr (fun t h =>
    T.neutralInput ht (dz h).1.2 (stay (dz h).1.1).2 _ _ _)

end Trip

/-! ## Removing a phase shift -/

def coeff (f : Phase → K) (l : Phase) := Phase.coeff (fun θ => (f θ : KC)) l

structure Spin (f : Phase → K) : Prop where
  lift : Lifts f
  per : Phase.Per f
  order : Phase.Order 2 f
  price (l' : Phase) : l'.Label → Phase.Signal f l' → Price 0 l'

lemma Spin.turn {f : Phase → K} (s : Spin f) (hl : l.Label) (c : Phase) :
    coeff (fun θ => f (θ+c)) l = l.wave c * coeff f l :=
  Phase.coeff_translate s.lift.ofK (fun θ k hk => congrArg _ (s.per θ k hk)) hl c

lemma remove {f : Box.Patch → Phase → K} (sf : ∀ u ∈ Box.tile _, Spin (f u))
    {t : Box.Patch → K} {c : Phase} (qt : Box.Quiet t)
    (diff : ∀ u ∈ Box.tile _, ∀ v ∈ Box.tile _, Price 0 (t u-t v))
    (hn : Price 0 ν) (hl : l.Label)
    (hw : Box.WF (fun u => coeff (fun θ => f u (θ+(t u • ν+c))) l) η) :
    Box.WF (fun u => coeff (f u) l) η := by
  have w := hw.congr (fun u hu => (sf u hu).turn hl (t u • ν+c))
  obtain ⟨u, hu, n⟩ := w.exists_ne
  have s := sf u hu
  have signal := Phase.signal_k.mpr (right_ne_zero_of_mul n)
  have ord := Phase.atMost_of_signal s.lift s.per s.order l hl signal
  have p : Price (-0) l := by rw [neg_zero]; exact s.price l hl signal
  refine w.of_quiet_mul ⟨?_, ?_⟩
  · have k := Phase.lifts_wave.comp ((LiftsOn.const l).pair ((qt.lifts.smul (.const ν)).add (.const c)))
      (fun _ _ => trivial)
    exact k
  · intro z az dz
    apply ord.arc_wave p
    · apply Phase.arc_iff.mpr
      intro i
      have g := ((qt.hol az dz).smul (.const (ν i))).add (.const (c i))
      exact g
    · intro v hv
      rw [add_sub_add_right_eq_sub, ←sub_smul]
      zprice [hn, diff _ (dz hv) _ (dz zero_mem_delta)]

lemma Trip.spin (T : Trip P k σ U ν) {x} (hx : x ∈ kTube) :
    Spin (fun θ => U θ x) where
  lift := by
    have h := T.bulk.regularZ.liftsOn.comp (LiftsOn.id.pair (U := Set.univ) (.const x))
      (fun _ _ => ⟨trivial, hx⟩)
    exact h
  per := T.bulk.perT.phase x hx
  order := T.bulk.order x hx
  price _ hl h := Phase.price_iff.mpr fun i => (T.bulk.short T.v hx hl h i).price

lemma midSpin (G : Good P) (hf : Mid P σ f) (hx : x ∈ middle P) (n) :
    Spin (fun θ => f θ x n) where
  lift := phaseLifts hf.tint hx n
  per := hf.per x hx n
  order := hf.order x hx n
  price _ hl h := by
    obtain ⟨_, s⟩ := detect hf.tint G.ready_bare hx hl (Phase.signal_k.mp h)
    exact Phase.price_iff.mpr (fun i => (s.short G hx i).price)

/-! ## Embedding a tangent tile -/

lemma pairVec (v w : Vec) : pairZ v w = v ⬝ᵥ w := by
  simp only [pairZ_pi, pairZ_k, dotProduct]

lemma pairCheap (h : ∀ u ∈ Box.tile _, Price 0 (pairZ η u)) : Price 0 η := by
  by_cases e : η = 0
  · rw [e]; exact .zero
  obtain ⟨p, hp⟩ := exists_exact e
  have lo := low_pairZ_self.mpr hp.low
  specialize h (mon (-p) • η) (Box.mem_tile.mpr (by zprice [hp]))
  rw [pairZ_smul_right] at h
  zprice [hp, lo, h]

/-- Two null-coordinate offsets, plus rotation (removing redundancy). -/
def pack (n : KS2) (p m : K) (w : Vec) : Box.Patch :=
  (p, (m-n.1 ⬝ᵥ w) • n.1 + w)

lemma packPrice (n : KS2) {p m : K} {w : Vec} (hp : Price 0 p) (hm : Price 0 m) (hw : Price 0 w) :
    pack n p m w ∈ Box.tile _ :=
  Box.mem_tile.mpr (by unfold pack; zprice [hp, hm, hw, exactPrice_ksph_val n])

lemma packAdd (n : KS2) (p m q h : K) (v w : Vec) :
    pack n p m v + pack n q h w = pack n (p+q) (m+h) (v+w) := by
  rw [pack, pack, pack, dotProduct_add, add_sub_add_comm, add_smul,
    add_add_add_comm (_ • _) (_ • _)]
  rfl

lemma packMul (n : KS2) (p m c : K) (v : Vec) :
    c • pack n p m v = pack n (c*p) (c*m) (c • v) := by
  simp [pack, dotProduct_smul, smul_smul, mul_sub]

def along (n : KS2) (σ : Dir) : Box.Patch →ₗ[K] Box.Patch where
  toFun u := match σ with
    | .plus => pack n 0 u.1 u.2
    | .minus => pack n u.1 0 u.2
  map_add' u v := by cases σ <;> simp only [packAdd, add_zero] <;> rfl
  map_smul' c u := by cases σ <;> simp only [RingHom.id_apply, packMul, mul_zero] <;> rfl

lemma alongTile (n : KS2) (σ : Dir) : Set.MapsTo (along n σ) (Box.tile _) (Box.tile _) := by
  intro u hu
  cases σ
  · exact packPrice _ .zero hu.1 hu.2
  · exact packPrice _ hu.1 .zero hu.2

lemma pairPack (n : KS2) (p m : K) (v : Vec) :
    pairZ η (pack n p m v) =
      η.1*p + (η.2 ⬝ᵥ n.1)*m + (η.2 - (η.2 ⬝ᵥ n.1) • n.1) ⬝ᵥ v := by
  simp only [pack, pairZ_prod, pairVec, pairZ_k, dotProduct_add, dotProduct_smul,
    sub_dotProduct, smul_dotProduct, smul_eq_mul]
  karith

lemma alongPair {z : KESU} (hc : ¬ Core P.s.L z) (hr : ¬ Rim P.s.L P.p z)
    (hn : Rays.n z = n.1) :
    pairZ η (along n σ u) =
      pairZ (arrows P.p σ (Box.dual P.s.L P.p z η)) u := by
  rw [Box.dual]
  simp only [ite_eq_right hc, ite_eq_right hr, hn, arrows, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply]
  cases σ
  · rw [show along n .plus u = pack n 0 u.1 u.2 from rfl, pairPack, pairZ_prod]
    simp [pairVec, smul_smul, (mon_pos _).ne']
  · rw [show along n .minus u = pack n u.1 0 u.2 from rfl, pairPack, pairZ_prod]
    simp [pairVec, smul_smul, (mon_pos _).ne']

def span (P : Plan) (z : KESU) (s : Dir) := Box.spanAt P.s.L P.p (co z s)

def offset (P : Plan) (z : KESU) (n : KS2) (τ : K) :=
  pack n (τ/span P z .plus) (τ/span P z .minus) 0

lemma offsetTile (v : P.Valid k) (z) (n) (ht : Price (2*k) τ) :
    offset P z n τ ∈ Box.tile _ :=
  have h (s : Dir) : Price 0 (τ/span P z s) := by
    unfold span Box.spanAt; zprice [ht, tierMargin v, v.strip.floor (co z s)]
  packPrice _ (h _) (h _) .zero

lemma mapOffset (W : Width P.s.L) {z : KESU} (hn : Rays.n z = n.1)
    (p m : K) (w : Vec) :
    Box.polarMap P.s.L P.p z (offset P z n τ + pack n p m w) =
    Box.fromCo (co z .plus + (τ + span P z .plus*p))
      (co z .minus + (τ + span P z .minus*m)) (Box.moveN n.1 (mon P.p • w)) := by
  have ne (s) : Box.spanAt P.s.L P.p (co z s) ≠ 0 :=
    mul_ne_zero (mon_pos _).ne' (W.ne _)
  rw [offset, packAdd, zero_add]
  simp only [Box.polarMap, pack, span, hn, dotProduct_add, dotProduct_smul, n.2, smul_eq_mul, mul_one,
    sub_add_cancel, mul_add, mul_div_cancel₀ _ (ne _), smul_add, smul_smul, Box.moveN_add]

lemma coOpp (hx : x ∈ road) : co (axis σ x n) (-σ) = 2 * σ.val * x := by
  rw [co, chiAxis _ _ hx, Dir.val_neg, axis]
  dsimp
  karith

lemma embed (G : Good P) (hx : x ∈ middle P) (σ : Dir) (n : KS2) :
    Box.chart P.s.L P.p (axis σ x n) (offset P (axis σ x n) n τ + along n σ u) =
    pt σ τ (tangent P σ x n u).1 (tangent P σ x n u).2 := by
  rw [Box.chart_polar (nonCore G hx) (nonRim G hx)]
  have hn := angAxis (σ := σ) (n := n) hx.1 (xpos hx)
  have e := coOpp (σ := σ) (n := n) hx.1
  cases σ
  · rw [show along n .plus u = pack n 0 u.1 u.2 from rfl, mapOffset (width G) hn]
    rw [Dir.neg_plus] at e
    simp only [mul_zero, span, e, coAxis _ _ hx.1, Box.fromCo, tangent, pt, stride, Dir.val_plus]
    refine Prod.ext ?_ (congrArg (fun r => KS3.polar r _) ?_)
    · dsimp; karith
    · karith
  · rw [show along n .minus u = pack n u.1 0 u.2 from rfl, mapOffset (width G) hn]
    rw [Dir.neg_minus] at e
    simp only [mul_zero, span, e, coAxis _ _ hx.1, Box.fromCo, tangent, pt, stride, Dir.val_minus]
    refine Prod.ext ?_ (congrArg (fun r => KS3.polar r _) ?_)
    · dsimp; karith
    · karith

namespace Trip

variable (T : Trip P k σ U ν)
include T

lemma chartLift {z : KESU} (hz : z ∈ KESU.half) (nr : ¬Rim P.s.L P.p z) (l : Phase) :
    LiftsOn (fun u => coeff (fun θ => U θ (KESU.stereo (Box.chart P.s.L P.p z u))) l) (Box.tile _) := by
  have W := T.v.width
  have p := T.good.pos
  have h u (hu : u ∈ Box.tile _) : Box.chart P.s.L P.p z u ∈ KESU.half :=
    ((Box.adj_chart W p hu).z_nonneg_iff W p nr).mp hz
  have sub : Box.tile Box.Patch ⊆ disc (-P.p) 0 := fun _ hu => by zprice [p, Box.mem_tile.mp hu]
  have lc := tightZ_kesu_stereo.lifts.comp ((Box.chart_lens W p z).lifts.mono sub)
    (fun _ hu => subset_kThick (h _ hu))
  let f u θ := (U θ (KESU.stereo (Box.chart P.s.L P.p z u)) : KC)
  have i := LiftsOn.id (U := Box.tile Box.Patch ×ˢ (Set.univ : Set Phase))
  have lift := T.bulk.regularZ.liftsOn.comp (i.snd.pair (lc.comp i.fst (fun _ h => h.1)))
    (fun _ hu => ⟨trivial, KESU.mapsTo_stereo (h _ hu.1)⟩)
  have a := Phase.liftsOn_coeff (f := f) lift.ofK (.const l)
  exact a

lemma wave (ht : Price (2*k) τ) (b : SiteBox P σ) (hl : l.Label)
    (hw : Box.WF (b.coeff (image U ν σ τ) l) η) :
    Tangential P σ b.x b.n l η := by
  let g z θ := U θ (KESU.stereo z)
  let f u := g (pt σ τ (b.pt u).1 (b.pt u).2)
  let t u := σ.val*(b.pt u).1 + τ
  have qt : Box.Quiet t :=
    ⟨((LiftsOn.const _).mul (b.pt_lifts.fst.mono (Set.subset_univ _))).add (.const _),
     ((Hol.const _).mul (b.point_hol T.good).fst).add (.const _)⟩
  have road' u (hu : u ∈ Box.tile _) := (b.pt_mono T.good hu).1
  have cheap u (hu : u ∈ Box.tile _) : Price 0 (t u) := by
    unfold t; zprice [ht, priceRoad (road' u hu), T.pos, σ.price_val]
  have sf u (hu : u ∈ Box.tile _) : Spin (f u) :=
    T.spin (KESU.mapsTo_stereo (half (road' u hu)))
  have w := remove (c := 0) sf qt (fun _ hu _ hv => (cheap _ hu).sub (cheap _ hv)) T.cost hl
    (hw.congr (fun _ _ => by rw [add_zero]; rfl))
  let z := axis σ b.x b.n
  have hz : z ∈ KESU.half := halfAxis b.hx.1
  have nc : ¬ Core P.s.L z := nonCore T.good b.hx
  have nr : ¬ Rim P.s.L P.p z := nonRim T.good b.hx
  let v u := coeff (g (Box.chart P.s.L P.p z u)) l
  have w' : Box.WF (fun u => v (offset P z b.n τ + along b.n σ u)) η :=
    w.congr (fun u _ => (congrArg (fun z => coeff (g z) l)
      (embed T.good b.hx (u := u) (τ := τ) σ b.n)).symm)
  obtain ⟨ξ, wξ, e⟩ := w'.of_affine (T.chartLift hz nr l) (alongTile _ _) (offsetTile T.v _ _ ht)
  have a := (T.bulk.scalar.paint l hl).allow z hz nc ξ ((Box.saw_not_rim nr).mpr wξ)
  refine ⟨_, a, pairCheap (fun u hu => ?_)⟩
  rw [pairZ_sub_left, ←alongPair nc nr (angAxis b.hx.1 (xpos b.hx))]
  exact e u hu

lemma cool (ht : Price (2*k) τ) : Cool P σ (2*k) (image U ν σ τ) := by
  have reg := T.regImage τ
  refine coolMake T.width ?_ reg (fun x hx hm θ n z az dz => by
    have e := T.endHol ht hx hm θ n (az.pair (.const n)) (fun _ h => ⟨dz h, mem_kBall⟩)
    exact e)
  apply Tint.color
  refine {
    lifts := reg.liftsOn
    per := fun _ hx _ => (T.spin (KESU.mapsTo_stereo (half hx))).per.translate _
    order := fun _ hx _ => (T.spin (KESU.mapsTo_stereo (half hx))).order.translate _
    neutral := fun _ hx hm _ _ => T.neutralInput ht hx hm _ _
    angle := ?_
    radial := ?_
    wf := wfVia (fun b _ hl _ => T.wave ht b hl)}
  · intro x hx hm θ n z az dz
    have e := T.endHol ht hx hm θ n ((Arc.const x).pair az) (fun _ h => ⟨⟨self_mem_window .., hx⟩, dz h⟩)
    exact e
  · intro x _ _ θ n
    rw [show (segment _ _).rad x = 0 from rfl]
    simp only [zero_mul, add_zero]
    exact .const _

lemma vary (hx : x ∈ (halo P (2*k)).dom) θ n :
    Arc (fun t => image U ν σ (mon (2*k)*t) θ x n) := by
  obtain ⟨a, ha, hd⟩ := hx
  have d := T.reg.hol (0, θ, a, n) ⟨trivial, ha⟩
  rw [kBall_prod, kBall_prod, kBall_prod] at d
  have ball t (h : t ∈ delta) : mon (2*k)*t ∈ kBall (2*k) 0 := by
    change High _ (_ - 0); zprice [h]
  have v := d (((Arc.const (mon (2*k))).mul Arc.id).pair (.const (θ, x, n)))
    (fun _ h => ⟨ball _ h, mem_kBall, hd, mem_kBall⟩)
  exact v

lemma alongFront (hf : Cool P σ r f) (le : 2*k ≤ r) {w} (large : 2*k < w)
    (hp : Cost w road (fun θ x n => f θ x n - σ.val*x)) :
    Cool P σ r (fun θ x n =>
      stamp ν U θ (ktx (f θ x n) ((K.sin x/(1+K.cos x)) • n.1))) := by
  let c := mon (2*k)
  have wide := T.width.mono le
  have R := wide.ready
  have sub := subreach_halo (P := P) le
  have loc t (ht : t ∈ delta) := (T.cool (τ := c*t) (by unfold c; zprice [ht])).mono sub
  obtain ⟨p, price⟩ := T.bulk.exists_price
  have bound t (ht : t ∈ delta) : Cost p (halo P r).dom (image U ν σ (c*t)) :=
    costHalo (loc t ht) wide (fun _ _ hx _ => price _ _ (KESU.mapsTo_stereo (half hx)))
  have tiny := (Color.const σ R c⁻¹).mul
    (hf.sub ((Color.const σ R σ.val).mul (Color.radius σ R) R) R) R
  have cost := costHalo (p := w-2*k) tiny wide (fun θ x hx n => by
    have h : Price w (f θ x n-σ.val*x) := hp θ x hx n
    beta_reduce; unfold c; zprice [h])
  have m := substitute R loc (fun _ _ hx _ => T.vary (sub.sub hx) _ _) bound
    tiny cost (sub_pos.mpr large)
  refine m.congr R (fun θ x _ n => ?_)
  have ne : c ≠ 0 := (mon_pos _).ne'
  rw [mul_inv_cancel_left₀ ne, image, ptStereo, add_sub_cancel]
  rfl

end Trip

lemma restrict {U : TField A} {w}
    (b : P.Bulk k U) (v : P.Valid k) (G : Good P)
    (hn : Price 0 ν) (hf : Cool P σ r f) (le : 2*k ≤ r) (large : 2*k < w)
    (hp : Cost w road (fun θ x n => f θ x n - σ.val*x)) :
    Cool P σ r (fun θ x n =>
      stamp ν U θ (ktx (f θ x n) ((K.sin x/(1+K.cos x)) • n.1))) := by
  intro i
  have t := Trip.mk (σ := σ) v G (b i).toBulk hn
  have g := t.alongFront hf le large hp
  exact g.tint

/-! ## Transition to a narrower scale -/

structure Jump (P Q : Plan) (σ : Dir) where
  k : ℝ
  k' : ℝ
  old : P.Valid k
  new : Q.Valid k'
  finer : Q.Refines P
  good : Good P
  b : SiteBox P σ
  z : KESU
  t : K
  off : K
  sin : K.sin t = 0
  price : Price (2*k) off
  eq : z = KESU.shift t (pt σ off b.x b.n)
  thin : Price (2*k) (Q.s.L (co z σ))

variable {Q : Plan}

namespace Jump
variable (J : Jump P Q σ)

def root := axis σ J.b.x J.b.n
def mark := pt σ J.off J.b.x J.b.n

lemma adjacent : Adj P.s.L P.p J.root J.mark := adj J.old J.price

lemma ang : Rays.n J.z = J.b.n.1 := by
  rw [J.eq]
  exact Switch.ang (σ := σ) (τ := J.off) J.b.hx.1 (xpos J.b.hx)

lemma chi : χ J.z = J.b.x := by rw [J.eq]; exact chiPt (σ := σ) (τ := J.off) J.b.hx.1

lemma nc : ¬Core P.s.L J.z := by
  rw [J.eq, core_shift J.old.width J.sin]
  exact (J.adjacent.core_iff J.old.width J.good.pos).not.mp (nonCore J.good J.b.hx)

lemma nr : ¬Rim P.s.L P.p J.z := by
  rw [J.eq, rim_shift J.old.width J.sin]
  exact (J.adjacent.rim_iff J.old.width J.good.pos).not.mp (nonRim J.good J.b.hx)

lemma nc' : ¬Core Q.s.L J.z := mt (J.finer.finer J.old J.new).core J.nc

lemma nr' : ¬Rim Q.s.L Q.p J.z := mt (J.finer.finer J.old J.new).rim J.nr

def α (s : Dir) := Q.s.L (co J.z s) / P.s.L (co J.z s)

def β (s : Dir) := Q.s.L (co J.z s) / P.s.L (co J.root (-σ))

lemma pa (s) : Price 0 (J.α s) := J.finer.strip _

lemma paσ : Price P.p (J.α σ) := (tiny J.old J.thin _).price
lemma pbσ : Price P.p (J.β σ) := (tiny J.old J.thin _).price

lemma drift : Price P.p (J.β (-σ)-J.α (-σ)) := by
  let x := co J.root (-σ)
  let y := co J.z (-σ)
  have h : Price P.p ((P.s.L y-P.s.L x)/P.s.L x) := by
    unfold y
    rw [J.eq, co_shift, J.old.width.add_of_sin_zero _ J.sin]
    exact J.adjacent.price_width J.old.width _
  have a := J.pa (-σ)
  change Price P.p (Q.s.L y/P.s.L x - J.α (-σ))
  have e : J.α (-σ)*((P.s.L y-P.s.L x)/P.s.L x) =
      Q.s.L y/P.s.L x - J.α (-σ) := by
    change (Q.s.L y/P.s.L y)*_ = _
    rw [sub_div, mul_sub, div_self (J.old.width.ne _), mul_one, ←mul_div_assoc,
      div_mul_cancel₀ _ (J.old.width.ne _)]
    rfl
  rw [←e]
  zprice [h, a]

lemma pb : Price 0 (J.β (-σ)) := by zprice [J.pa (-σ), J.drift, J.good.pos]

/-- Linear null offset on the new tile. -/
def h : Dir → Box.Patch →ₗ[K] K
  | .plus => LinearMap.fst _ _ _
  | .minus => ((pairZLinear J.b.n.1).comp (LinearMap.snd _ _ _))

lemma hp : J.h .plus u = u.1 := rfl
lemma hm : J.h .minus u = Rays.n J.z ⬝ᵥ u.2 := by
  rw [J.ang, ←pairVec]; rfl

lemma cheap (s : Dir) (hu : u ∈ Box.tile _) : Price 0 (J.h s u) := by
  cases s
  · exact hu.1
  · rw [J.hm, J.ang]
    zprice [Box.mem_tile.mp hu, exactPrice_ksph_val J.b.n]

def drop : Box.Patch →ₗ[K] Box.Patch :=
  ((J.β (-σ)) • J.h (-σ) - (J.β σ) • J.h σ).prod (LinearMap.snd _ _ _)

lemma drop1 : (J.drop u).1 = J.β (-σ)*J.h (-σ) u - J.β σ*J.h σ u := rfl

lemma maps : Set.MapsTo J.drop (Box.tile _) (Box.tile _) := by
  intro u hu
  refine ⟨?_, hu.2⟩
  rw [J.drop1]
  zprice [J.pb, J.pbσ, J.cheap σ hu, J.cheap (-σ) hu, J.good.pos]

def chart := Box.chart Q.s.L Q.p J.z

include J
lemma big (hu : u ∈ Box.tile _) : u ∈ disc (-Q.p) 0 := by zprice [Box.mem_tile.mp hu, J.new.pos]

lemma polar : J.chart = Box.polarMap Q.s.L Q.p J.z := Box.chart_polar J.nc' J.nr'

lemma co_eq (hu : u ∈ Box.tile _) (s) :
    co (J.chart u) s = co J.z s + span Q J.z s * J.h s u := by
  rw [J.polar]
  cases s
  · exact Box.co_plus_polarMap J.new.width J.new.pos J.nc' (J.big hu)
  · rw [J.hm]; exact Box.co_minus_polarMap J.new.width J.new.pos J.nc' (J.big hu)

lemma param_eq (hu : u ∈ Box.tile _) : param Q σ J.z (J.chart u) = J.h σ u := by
  rw [param, J.co_eq hu, add_sub_cancel_left, span, mul_div_cancel_left₀]
  exact mul_ne_zero (mon_pos _).ne' (J.new.width.ne _)

lemma rad (hu : u ∈ Box.tile _) : χ (J.chart u) = (J.b.pt (J.drop u)).1 := by
  have r (w : KESU) : χ w = σ.val/2 * (co w (-σ) - co w σ) := by
    cases σ <;> simp only [co, Dir.neg_plus, Dir.neg_minus, Dir.val_plus, Dir.val_minus] <;> karith
  have ratio (s) : span Q J.z s = span P J.root (-σ)*J.β s := by
    rw [span, span, Box.spanAt, Box.spanAt, J.finer.tier, mul_assoc, β,
      mul_div_cancel₀ _ (J.old.width.ne _)]
  change χ (J.chart u) = J.b.x + stride P σ J.b.x * (J.drop u).1
  have step : stride P σ J.b.x = σ.val/2 * span P J.root (-σ) := by
    rw [span, root, coOpp J.b.hx.1]; rfl
  rw [r, J.co_eq hu, J.co_eq hu, ratio, ratio, step, J.drop1]
  karith [r J.z, J.chi]

lemma dir (hu : u ∈ Box.tile _) : nDir (J.chart u) = (J.b.pt (J.drop u)).2 := by
  rw [J.polar, nDir, Box.n_polarMap J.new.width J.new.pos J.nc' (J.big hu), KSph.toSph_val_self, J.ang,
    J.finer.tier]
  rfl

lemma pairRead (v : View) :
    pairZ (Box.readout Q.s.L Q.p J.z v) u =
      mon P.p * ((-v.2.1 σ * J.h σ u - v.2.1 (-σ) * J.h (-σ) u) + pairZ v.2.2 u.2) := by
  rw [Box.readout, ite_eq_right J.nc', ite_eq_right J.nr', pairZ_smul_left, J.finer.tier, pairZ_prod]
  cases σ
  · simp only [Dir.neg_plus, J.hp, J.hm, pairZ_k, pairVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    karith
  · simp only [Dir.neg_minus, J.hp, J.hm, pairZ_k, pairVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    karith

def viewP := view P.s.L P.p J.z
def viewQ := view Q.s.L Q.p J.z

lemma wScale (ξ : Cov) (s) :
    (J.viewQ ξ).2.1 s = J.α s * (J.viewP ξ).2.1 s := by
  rw [viewQ, viewP, view_polar J.nc' J.nr', view_polar J.nc J.nr]
  dsimp only
  rw [α, ←mul_assoc, div_mul_cancel₀ _ (J.old.width.ne _)]

lemma jScale (ξ : Cov) : (J.viewQ ξ).2.2 = (J.viewP ξ).2.2 := by
  rw [viewQ, viewP, view_polar J.nc' J.nr', view_polar J.nc J.nr]

lemma pairArrow (v : View) :
    pairZ (arrows P.p σ v) (J.drop u) =
      mon P.p * (-v.2.1 (-σ) * (J.drop u).1 + pairZ v.2.2 u.2) := by
  rw [arrows, pairZ_smul_left, pairZ_prod, pairZ_k]; rfl

lemma residue (ξ : Cov) :
    pairZ (arrows P.p σ (J.viewP ξ)) (J.drop u) -
        pairZ (Box.readout Q.s.L Q.p J.z (J.viewQ ξ)) u =
      mon P.p * (
        (J.α σ * (J.viewP ξ).2.1 σ + J.β σ * (J.viewP ξ).2.1 (-σ)) * J.h σ u -
        (J.β (-σ)-J.α (-σ)) * (J.viewP ξ).2.1 (-σ) * J.h (-σ) u) := by
  rw [J.pairRead, J.pairArrow, J.wScale, J.wScale, J.jScale, J.drop1]
  karith

lemma residueCheap (hu : u ∈ Box.tile _) {ξ} (r : Price (-2*P.p) (J.viewP ξ)) :
    Price 0 (pairZ (arrows P.p σ (J.viewP ξ)) (J.drop u) -
        pairZ (Box.readout Q.s.L Q.p J.z (J.viewQ ξ)) u) := by
  rw [J.residue]
  zprice [r, J.paσ, J.pbσ, J.drift, J.cheap σ hu, J.cheap (-σ) hu]

lemma arrowP {v v' : View} (h : Price (-P.p) (v-v')) :
    Price 0 (arrows P.p σ v - arrows P.p σ v') := by
  have e : arrows P.p σ v - arrows P.p σ v' = arrows P.p σ (v-v') := by
    simp [arrows, ←smul_sub]
    karith
  rw [e, arrows]
  zprice [h]

lemma witness {ζ} (t : Tangential P σ J.b.x J.b.n l ζ) :
    ∃ ξ, Tan J.z ξ ∧ Allow P J.z l (J.viewP ξ) ∧ Price 0 (ζ - arrows P.p σ (J.viewP ξ)) := by
  obtain ⟨v, a, e⟩ := t
  have az : Allow P J.z l v := by
    rw [J.eq]; exact (a.adj J.old J.adjacent).shift J.old J.sin
  obtain ⟨ι, S, r, ξ, h, label, low⟩ := az
  exact ⟨∑ i ∈ S, ξ i, Tan.sum (fun i hi => (h i hi).null.tan),
    ⟨ι, S, r, ξ, h, label, by rw [viewP, sub_self]; exact .zero⟩, e.sub_trans (J.arrowP low)⟩

lemma allow {ζ} (t : Tangential P σ J.b.x J.b.n l ζ)
    (h : ∀ u ∈ Box.tile _, Price 0 (pairZ η u - pairZ ζ (J.drop u))) :
    Allow Q J.z l (Box.dual Q.s.L Q.p J.z η) := by
  obtain ⟨ξ, ht, a, d⟩ := J.witness t
  have r := a.rate J.old
  have e : Price 0 (η - Box.pull Q.s.L Q.p J.z ξ) := by
    refine pairCheap (fun u hu => ?_)
    rw [Box.pull]; simp only [ite_eq_right J.nr', pairZ_sub_left]
    refine (h u hu).sub_trans (Price.sub_trans ?_ (J.residueCheap hu r))
    rw [←pairZ_sub_left]
    simpa only [add_zero] using d.pairZ (Box.mem_tile.mp (J.maps hu))
  have a' := a.refine ht J.old J.new J.finer (fun rim => (J.nr rim).elim)
  have ed := Box.price_dual J.new.width J.new.pos J.z e
  rw [Box.dual_sub, Box.dual_pull J.new.width J.new.pos ht, zero_sub] at ed
  exact a'.offset ed

lemma timeQuiet : Box.Quiet (fun u => -(J.chart u).1) := by
  have a := Box.chart_lens J.new.width J.new.pos J.z
  have sub : Box.tile _ ⊆ disc (-Q.p) (0 : Box.Patch) := fun _ hu => J.big hu
  exact ⟨(a.lifts.mono sub).fst.neg, (a.hol.mono sub).fst.neg⟩

lemma adjQ (hu : u ∈ Box.tile _) : Adj Q.s.L Q.p J.z (J.chart u) :=
  Box.adj_chart J.new.width J.new.pos hu

lemma timeCheap (u) (hu : u ∈ Box.tile _) (v) (hv : v ∈ Box.tile _) :
    Price 0 (-(J.chart u).1 - -(J.chart v).1) := by
  have d (u) hu : Price 0 ((J.chart u).1-J.z.1) :=
    ((J.adjQ hu).price_time J.new.width (fun _ => J.new.width.price _)).mono
      (by karith [J.new.pos])
  rw [neg_sub_neg]
  exact (d v hv).sub_trans (d u hu).sub_symm

variable {f : K → Channel.Field K} (mid : ∀ a, Price 0 a → Mid P σ (f a))

def sample (f : K → Channel.Field K) (u : Box.Patch × K) (θ : Phase) :=
  f u.2 θ (J.b.pt (J.drop u.1)).1 (J.b.pt (J.drop u.1)).2

lemma siteMid (hu : u ∈ Box.tile _) :
    (J.b.pt (J.drop u)).1 ∈ middle P :=
  J.b.pt_mono J.good (J.maps hu)

include mid

lemma sampleSpin (hu : u ∈ Box.tile _) (ha : Price 0 a) :
    Spin (J.sample f (u, a)) :=
  midSpin J.good (mid a ha) (J.siteMid hu) _

lemma sampleHol
    (hol : ∀ θ, ∀ x ∈ middle P, ∀ n, Hol (fun a => f a θ x n) (Box.tile K))
    (hu : u ∈ Box.tile _) :
    Hol (fun a => coeff (J.sample f (u, a)) l) (Box.tile K) := by
  intro z az dz
  let g t θ := (J.sample f (u, z t) θ : KC)
  have ar := Phase.arc_coeff (f := g)
    (fun _ ht => (J.sampleSpin mid hu (dz ht)).lift.ofK)
    (fun θ => (hol θ _ (J.siteMid hu) (J.b.pt (J.drop u)).2 az dz).ofK) l
  exact ar

omit mid in
lemma sampleLift (lift : LiftsOn (fun z => (f z.1).flat z.2) (Box.tile K ×ˢ belt (middle P))) :
    LiftsOn (fun z => coeff (J.sample f z) l) (Box.tile _) := by
  have i := LiftsOn.id (U := Box.tile (Box.Patch × K) ×ˢ (Set.univ : Set Phase))
  have pt := J.b.pt_lifts.comp (i.fst.fst.linear J.drop) (fun _ _ => trivial)
  have k := lift.comp (i.fst.snd.pair (i.snd.pair pt)) (fun _ h => ⟨h.1.2, J.siteMid h.1.1⟩)
  have d := Phase.liftsOn_coeff (f := fun z θ => (J.sample f z θ : KC)) k.ofK (.const l)
  exact d

lemma fromSample (hl : l.Label) (ha : Price 0 a)
    (w : Box.WF (fun u => coeff (J.sample f (u, a)) l) η) :
    Allow Q J.z l (Box.dual Q.s.L Q.p J.z η) := by
  have w' : Box.WF (fun u => J.b.coeff (f a) l (0+J.drop u)) η :=
    w.congr (fun _ _ => by rw [zero_add]; rfl)
  have tint := (mid a ha).tint
  obtain ⟨_, t, e⟩ := w'.of_affine (J.b.coeff_lifts tint J.good.ready_bare l) J.maps
    (Box.mem_tile.mpr .zero)
  exact J.allow (J.b.wave tint hl t) e

lemma transition {c : Phase} {g : Phase → KESU → K}
    (lift : LiftsOn (fun z => (f z.1).flat z.2) (Box.tile K ×ˢ belt (middle P)))
    (hol : ∀ θ, ∀ x ∈ middle P, ∀ n, Hol (fun a => f a θ x n) (Box.tile K))
    (hn : Price 0 ν)
    (eq : ∀ z, Adj Q.s.L Q.p J.z z → ∀ θ,
      g θ z = f (param Q σ J.z z) (θ - z.1 • ν + c) (χ z) (nDir z))
    (hl : l.Label) (hw : Box.Saw Q.s.L Q.p J.z (fun z => coeff (fun θ => g θ z) l) η) :
    Allow Q J.z l (Box.dual Q.s.L Q.p J.z η) := by
  rw [Box.saw_not_rim J.nr'] at hw
  let s u := J.sample f (u, J.h σ u)
  have e (u) (hu : u ∈ Box.tile _) :
      (fun θ => g θ (J.chart u)) = (fun θ => s u (θ+(-(J.chart u).1 • ν+c))) := by
    funext θ
    rw [eq _ (J.adjQ hu), J.param_eq hu, J.rad hu, J.dir hu,
      neg_smul, ←add_assoc, ←sub_eq_add_neg]; rfl
  have w := remove (f := s) (c := c) (fun _ hu => J.sampleSpin mid hu (J.cheap _ hu))
    J.timeQuiet J.timeCheap hn hl (hw.congr (fun u hu => congrArg (coeff · l) (e u hu)))
  obtain ⟨_, ha, wa⟩ := Box.WF.of_eval (g := J.h σ)
    w (J.sampleLift lift) (fun _ => J.sampleHol mid hol)
    ⟨LiftsOn.id.linear _, Hol.id.linear _⟩ (fun _ hu => J.cheap _ hu)
  exact J.fromSample mid hl ha wa

end Jump

theorem makeTransfer : Transfer where
  restrict := restrict
  transition := by
    intro P Q k k' σ z j f ν c g v v' finer good hx hj ht thin mid lift hol hn eq l η hl hw
    let n := KSph.toSph (KS3.xyz z.2)
    let t := K.pi*j
    have e : z = KESU.shift t (pt σ (co z σ-t) (χ z) n) :=
      Prod.ext (show z.1 = σ.val * χ z + (co z σ - t) + t by rw [co]; karith)
        (KS3.polar_chi z.2).symm
    have s : K.sin t = 0 := by unfold t; rw [mul_comm, K.sin_int_mul_pi hj]
    let jump : Jump P Q σ := ⟨k, k', v, v', finer, good, ⟨_, n, hx⟩, z, t, _, s, ht, e, thin⟩
    exact jump.transition mid lift hol hn eq hl hw

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Channel.Work.Switch.makeTransfer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Work.Switch
