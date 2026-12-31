module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Toll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools

/-!
# Optical geometry at the pilot Hamiltonian

The elementary optics and geometric costs we will use in the ray normalization.
In particular:

* Transport the Cartesian optical calculation through the annulus chart; a
  holomorphic branch on controlled discs about nonzero spatial momenta.
* Differentiate its defining null equation for the characteristics.
* Locate the lifted gliders on that branch, in an invariant section of momenta
  (normalized by the axial component).

See `Geometry` for the interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour.Ready

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open T.Glide
open Silo.Warden
open scoped Matrix
open Matrix (mulVec)

section
open scoped Toll

variable [Zoom]

private lemma posLow {x : K} {r : ℝ} (h : Pos r x) : Low r x := by
  simpa using h.inv.inv (inv_ne_zero h.pos.ne')

variable [Request] [Design] [Forecast]
variable {s : Tour} {q : X4} {z : Point}

theorem onDisc (hq : s.Near q) {y : X4} (hy : High s.cost1 (y-q)) : s.Near y := by
  obtain ⟨i, h⟩ := hq
  exact ⟨i, (hy.apply 2).sub_trans h⟩

private theorem evt (hq : s.Near q) : ∀ᶠ y in nhdsZ q, s.Near y :=
  Filter.mem_of_superset (disc_mem_nhdsZ s.cost1) fun _ hy => onDisc hq hy

variable (h : s.Ready)
include h

theorem regular : s.b.Regular s.geo := h.scene.regular

theorem flank (hq : s.Near q) : s.b.Near (q 2) := by
  obtain ⟨i, hi⟩ := hq
  have e := hi.abs_lt ((posLow h.regular.quiet).mono (by rtoll s))
  rw [abs_of_pos h.regular.quiet.pos] at e
  exact lt_of_le_of_lt (abs_sub_le _ (s.p i) _)
    (lt_trans (add_lt_add e (h.quiet i)) (by
      linarith only [h.regular.quiet_small, h.regular.quiet.pos]))

theorem band (hq : s.Near q) : q ∈ s.b.band :=
  h.regular.near_wide (h.flank hq)

private abbrev C (s : Tour) (x : X4) := s.b.gCart (s.b.chart x)
private abbrev D (s : Tour) := T.Glide.jac s.b.chart

private abbrev α (s : Tour) := s.b.len ^ 2

private theorem apos : 0 < α s := pow_pos h.regular.len.pos _

private theorem dUnit (hq : s.Near q) : IsUnit (D s q).det :=
  isUnit_iff_ne_zero.mpr (h.regular.chart_det (h.band hq))

section
variable [ArcTheory]

private theorem cRate : Rate (s.geo + s.geo) s.b.band (C s) :=
  h.regular.cart_reg.comp_shift h.regular.chart_reg
    (fun _ => h.regular.toCharted.into) h.regular.width h.regular.width

private theorem health [LowTheory] (hq : s.Near q) : Healthy (C s q) := by
  have hb := h.band hq
  obtain ⟨i, hi⟩ := hq
  let y := q - Pi.single 2 (q 2 - s.p i)
  have hy : High s.cost1 (y-q) := by
    rw [show y-q = -Pi.single 2 (q 2 - s.p i) from sub_sub_cancel_left ..]
    apply High.neg
    obtain ⟨r,hr,hi⟩ := hi
    refine ⟨r,hr,?_⟩
    intro j
    rw [Pi.single_apply]
    split
    · exact hi
    · exact Price.zero
  refine (h.healthy i y (by simp [y])).transfer
    (h.regular.cart_symm (h.regular.toCharted.into hb)) ?_
  exact (h.cRate.high_diff hb hy (by rtoll s)).sub_symm.mono (by rtoll s)

end

private theorem row (hq : s.Near q) : D s q 0 = Pi.single 0 1 := by
  funext j
  change difZ _ q (Pi.single j 1) = _
  rw [Pi.single_comm]
  apply HasDifZ.difZ
  exact (HasDifZ.id.apply 0).congr
    ((evt hq).mono fun _ hy => (h.regular.time (h.band hy)).symm)

private theorem col (hq : s.Near q) : (D s q)ᵀ 0 = Pi.single 0 1 := by
  funext j
  change D s q j 0 = _
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [h.row hq]
  rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
  change difZ (fun y => s.b.chart y i.succ) q (Pi.single 0 1) = 0
  apply HasDifZ.difZ
  refine (HasDifZ.const (x:=q) (v:=Pi.single 0 1)
    ((AxK.rot 0 (s.b.chart q)) i.succ)).congr_line (Filter.Eventually.of_forall fun t => ?_)
  rw [show q + t • Pi.single 0 1 = slide t 0 q by
      apply congrArg (q + ·)
      funext j
      fin_cases j <;> simp,
    h.regular.chart_slide (h.band hq), AxK.shiftT, ktx_succ]
  rfl

omit h in
private theorem gFormula (s : Tour) (q) :
    s.b.g q = (α s)⁻¹ • ((D s q)ᵀ * C s q * D s q) := rfl

private theorem gSymm (hq : s.Near q) : (s.b.g q).IsSymm := by
  rw [gFormula]
  apply Matrix.IsSymm.smul
  have e : (C s q).IsSymm :=
    h.regular.cart_symm (h.regular.toCharted.into (h.band hq))
  unfold Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, e.eq, Matrix.transpose_transpose,
    mul_assoc]

private theorem gUnit (hq : s.Near q) : IsUnit (s.b.g q).det := by
  rw [gFormula, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have e : IsUnit (C s q).det := isUnit_iff_ne_zero.mpr
    (h.regular.cart_det (h.regular.toCharted.into (h.band hq))).ne
  exact (((isUnit_iff_ne_zero.mpr h.apos.ne').inv).pow _).mul
    (((h.dUnit hq).mul e).mul (h.dUnit hq))

private theorem mulWind (hq : s.Near z.1) : s.b.g z.1 *ᵥ wind s.b z = down s.b z := by
  rw [wind, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (h.gUnit hq), Matrix.one_mulVec]

private def E (s : Tour) (q : X4) : KMat 4 4 :=
  (α s)⁻¹ • (C s q * D s q * (s.b.g q)⁻¹)

private def ct (s : Tour) (z : Point) : KV 3 := ksp (E s z.1 *ᵥ ktx 0 z.2)

private theorem rightD (hq : s.Near q) : (D s q)ᵀ * E s q = 1 := by
  rw [E, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← smul_mul_assoc, ← gFormula,
    Matrix.mul_nonsing_inv _ (h.gUnit hq)]

private theorem leftD (hq : s.Near q) : E s q * (D s q)ᵀ = 1 :=
  mul_eq_one_comm.mp (h.rightD hq)

private theorem opt (hq : s.Near z.1) :
    pil s.b z = OpticK.root (C s z.1) (ct s z) := by
  have e : (D s z.1)⁻¹ᵀ = E s z.1 := by
    rw [Matrix.transpose_nonsing_inv]
    exact Matrix.inv_eq_right_inv (h.rightD hq)
  rw [ct, ← e]
  rfl

private theorem i0 (hq : s.Near z.1) :
    (D s z.1)ᵀ *ᵥ ktx 0 (ct s z) = ktx 0 z.2 := by
  have e : (D s z.1)ᵀ *ᵥ E s z.1 *ᵥ ktx 0 z.2 = ktx 0 z.2 := by
    rw [Matrix.mulVec_mulVec, h.rightD hq, Matrix.one_mulVec]
  have a := congrFun e 0
  change (D s z.1)ᵀ 0 ⬝ᵥ _ = 0 at a
  rw [h.col hq, single_dotProduct, one_mul] at a
  rw (occs := .pos [1]) [← a]
  rwa [ct, ktx_ksp]

private theorem ctNe (hq : s.Near z.1) (hz : z.2 ≠ 0) : ct s z ≠ 0 := by
  intro e
  have w := h.i0 hq
  rw [e, ktx_zero_zero, Matrix.mulVec_zero] at w
  apply hz
  rw [← ksp_ktx 0 z.2, ← w]
  rfl

omit h [Request] [Design] [Forecast] in
private theorem tick (a : K) (p : KV 3) :
    ktx a p = ktx 0 p + a • Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private abbrev bar (s : Tour) (z : Point) := ktx (-pil s.b z) (ct s z)

private theorem downEq (hq : s.Near z.1) :
    (D s z.1)ᵀ *ᵥ bar s z = down s.b z := by
  rw [bar, tick, Matrix.mulVec_add, h.i0 hq, Matrix.mulVec_smul, Matrix.mulVec_single_one,
    show (D s z.1)ᵀ.col 0 = Pi.single 0 1 from h.row hq, ← tick]
  rfl

private abbrev up (s : Tour) (z : Point) := (C s z.1)⁻¹ *ᵥ bar s z

private theorem windEq (hq : s.Near z.1) :
    D s z.1 *ᵥ wind s.b z = α s • up s z := by
  have e : E s z.1 *ᵥ down s.b z = bar s z := by
    rw [← h.downEq hq, Matrix.mulVec_mulVec, h.leftD hq, Matrix.one_mulVec]
  rw [up, ← e, E, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_inv_smul₀ h.apos.ne']
  have c : IsUnit (C s z.1).det := isUnit_iff_ne_zero.mpr
    (h.regular.cart_det (h.regular.toCharted.into (h.band hq))).ne
  rw [Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul _ c,
    one_mul, ← Matrix.mulVec_mulVec]
  rfl

private theorem windTime (hq : s.Near z.1) :
    wind s.b z 0 = α s * up s z 0 := by
  have a := congrFun (h.windEq hq) 0
  change (D s z.1) 0 ⬝ᵥ _ = _ at a
  rwa [h.row hq, single_dotProduct, one_mul] at a

omit h [Request] [Design] [Forecast] in
private theorem swap {g : KMat 4 4} (e : g.IsSymm) (p q) :
    p ⬝ᵥ g *ᵥ q = (g *ᵥ p) ⬝ᵥ q :=
  calc
    _ = p ⬝ᵥ gᵀ *ᵥ q := by rw [e.eq]
    _ = _ := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

section
variable [ArcTheory] [LowTheory]

private theorem nul (hq : s.Near z.1) :
    down s.b z ⬝ᵥ wind s.b z = 0 := by
  rw [← h.downEq hq, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    h.windEq hq, smul_dotProduct, dotProduct_comm, up, bar, h.opt hq,
    ← quadForm, (h.health hq).root_quad (ct s z), smul_zero]

private theorem forward (hq : s.Near z.1) (hz : z.2 ≠ 0) :
    0 < wind s.b z 0 := by
  rw [h.windTime hq, up, bar, h.opt hq]
  exact mul_pos h.apos ((h.health hq).root_transverse (h.ctNe hq hz))

private theorem uniq (hq : s.Near z.1) (hz : z.2 ≠ 0) (p : X4) (hp : ksp p = z.2)
    (n : p ⬝ᵥ (s.b.g z.1)⁻¹ *ᵥ p = 0) (fwd : 0 < ((s.b.g z.1)⁻¹ *ᵥ p) 0) :
    p = down s.b z := by
  have e : (p - down s.b z) ⬝ᵥ ((s.b.g z.1)⁻¹ *ᵥ p + wind s.b z) = 0 := by
    rw [sub_dotProduct, dotProduct_add, dotProduct_add, n, h.nul hq, zero_add, add_zero,
      swap ((h.gSymm hq).inv) (down s.b z) p, dotProduct_comm p]
    exact sub_self _
  have l : p - down s.b z = (p 0 - down s.b z 0) • Pi.single 0 1 := by
    calc
      _ = ktx (p 0) z.2 - down s.b z := by rw [show ktx (p 0) z.2 = p by rw [← hp, ktx_ksp]]
      _ = _ := by
        rw [down, ktx_zero, ← ktx_sub, sub_self, tick, ktx_zero_zero, zero_add]
  rw [l, smul_dotProduct, single_dotProduct, one_mul, Pi.add_apply, smul_eq_mul] at e
  have r := (mul_eq_zero.mp e).resolve_right (add_pos fwd (h.forward hq hz)).ne'
  exact sub_eq_zero.mp (by rw [l, r, zero_smul])

private theorem conic (hq : s.Near z.1) (a : K) (ha : 0 < a) :
    pil s.b (z.1,a • z.2) = a * pil s.b z := by
  rw [h.opt hq, h.opt (z := (z.1,a • z.2)) hq, ← (h.health hq).root_smul ha.le]
  congr 1
  change ksp (E s z.1 *ᵥ ktx 0 (a • z.2)) = _
  rw [← mul_zero a, ktx_smul, Matrix.mulVec_smul]
  rfl

private theorem windConic (hq : s.Near z.1) (a : K) (ha : 0 < a) :
    wind s.b (z.1,a • z.2) = a • wind s.b z := by
  unfold wind down
  rw [h.conic hq a ha, ← mul_neg]
  change (s.b.g z.1)⁻¹ *ᵥ ktx _ (a • z.2) = _
  rw [ktx_smul, Matrix.mulVec_smul]

end

private theorem period (hq : s.Near q) (v : X4) (v2 : v 2 = 0) (v3 : Turn (v 3)) :
    s.Near (q+v) ∧ s.b.g (q+v) = s.b.g q ∧ s.b.vel (q+v) = s.b.vel q := by
  refine ⟨?_, ?_⟩
  · simpa only [Near, Pi.add_apply, v2, add_zero] using hq
  let u : X4 := ![0,0,0,v 3]
  have d : Deck u := ⟨rfl, show Turn 0 by rw [Turn, zero_div]; exact IntK.zero, rfl, v3⟩
  have hu : q+u ∈ s.b.band := by
    change s.b.Wide ((q+u) 2)
    rw [Pi.add_apply, d.2.2.1, add_zero]
    exact h.band hq
  rw [show q+v = slide (v 0) (v 1) (q+u) by
      rw [slide, add_assoc]
      apply congrArg (q + ·)
      funext i
      fin_cases i <;> simp [u,v2],
    h.regular.g_slide hu, h.regular.g_deck (h.band hq) d]
  refine ⟨rfl, Eq.trans ?_ (h.regular.vel_deck (h.band hq) d)⟩
  simp [Spine.vel, slide]

private theorem periodOpt [ArcTheory] [LowTheory] (hq : s.Near z.1) (hz : z.2 ≠ 0)
    (v : X4) (v2 : v 2 = 0) (v3 : Turn (v 3)) :
    pil s.b (z.1+v,z.2) = pil s.b z := by
  obtain ⟨hy, e, _⟩ := h.period hq v v2 v3
  let y : Point := (z.1+v,z.2)
  have a : down s.b y = down s.b z := by
    apply h.uniq hq hz _ (ksp_ktx ..)
    · rw [← e]
      exact h.nul (z:=y) hy
    · rw [← e]
      exact h.forward (z:=y) hy hz
  exact neg_injective (congrFun a 0)

/-! ## Momentum costs, holomorphy, lifts -/

omit h in
private abbrev area (s : Tour) := {q | s.Near q}

section
variable [ArcTheory] [TransferTheory] [FilterTheory]

private theorem dRate : Rate s.geo (area s) (D s) :=
  (h.regular.chart_reg.restrict (fun _ => h.band)).jac
    ⟨s.cost1, fun _ hq _ hy => onDisc hq hy⟩

private abbrev ε (s : Tour) := 8 * s.geo

private theorem eRate : Rate (ε s) (area s) (E s) := by
  have p : Price (-(2 * s.geo)) (α s)⁻¹ := by
    rw [α, ← inv_pow, two_mul, neg_add, sq]
    exact h.regular.len.inv.mul h.regular.len.inv
  apply Rate.mono
  · apply (Rate.const p).smul
    · exact ((h.cRate.restrict fun _ => h.band).matMul h.dRate (by rtoll s) (by rtoll s)).matMul
        (h.regular.g_inv_reg.restrict fun _ => h.band) (by rtoll s) (by rtoll s)
    all_goals rtoll s
  all_goals rtoll s

variable {u r : ℝ}

private theorem ctPrice (hq : s.Near z.1) (hp : Price r z.2) :
    Price (-ε s + r) (ct s z) :=
  ((h.eRate.price hq).mulVec (Price.zero.ktx hp)).ksp

private theorem ctBack (hq : s.Near z.1) (hp : Price u (ct s z)) :
    Price (-s.geo + u) z.2 := by
  have a := (h.dRate.transpose.price hq).mulVec (Price.zero.ktx hp)
  rw [h.i0 hq] at a
  exact (price_ktx.mp a).2

private theorem ctExact (hq : s.Near z.1) (hu : ExactPrice u (ct s z))
    (r1 : s.cost1 ≤ r) (r2 : u + s.cost1 ≤ r)
    {y : Point} (hy : High r (y-z)) : ExactPrice u (ct s y) := by
  have a : Price r (y.1-z.1) := hy.price.fst
  have b : Price r (y.2-z.2) := hy.price.snd
  have e : High u (E s y.1 *ᵥ ktx 0 y.2 - E s z.1 *ᵥ ktx 0 z.2) := by
    apply High.sub_trans (b:=E s y.1 *ᵥ ktx 0 z.2)
    · rw [← Matrix.mulVec_sub, ← ktx_sub, sub_self]
      exact ((h.eRate.price (onDisc hq ((hy.mono r1).fst))).mulVec
        (Price.zero.ktx b)).high (by rtoll s [r2])
    · rw [← Matrix.sub_mulVec]
      exact ((h.eRate.price_diff hq a (by rtoll s [r1])).mulVec
        (Price.zero.ktx (h.ctBack hq hu.price))).high (by rtoll s [r1])
  rw [← add_sub_cancel (ct s z) (ct s y)]
  exact hu.add e.ksp

variable [LowTheory]

omit [TransferTheory] [FilterTheory] in
private theorem rootScale (hq : s.Near z.1) (u : ℝ) :
    pil s.b z = (mon (-u))⁻¹ *
      OpticK.root (C s z.1) (mon (-u) • ct s z) := by
  rw [h.opt hq, (h.health hq).root_smul (mon_pos _).le,
    inv_mul_cancel_left₀ (mon_pos _).ne']

omit [TransferTheory] [FilterTheory] in
private theorem rootCosts (hq : s.Near z.1) (hu : ExactPrice u (ct s z)) :
    ExactPrice u (pil s.b z) ∧ ExactPrice u (up s z 0) := by
  have b : ExactPrice 0 (mon (-u) • ct s z) := by
    simpa only [neg_add_cancel] using (ExactPrice.mon (-u)).smul hu
  have w := h.health hq
  rw [up, bar, h.rootScale hq u]
  refine ⟨?_, ?_⟩
  · simpa only [neg_neg, add_zero] using
      (ExactPrice.mon (-u)).inv.mul (w.root_exact b)
  · have e := (ExactPrice.mon (-u)).inv.mul (w.root_transverse_exact b)
    rw [neg_neg, add_zero] at e
    rw (occs := .pos [2]) [← inv_smul_smul₀ (mon_pos (-u)).ne' (ct s z)]
    rw [← mul_neg, ktx_smul, Matrix.mulVec_smul]
    exact e

private theorem costs (hq : s.Near z.1) (hz : z.2 ≠ 0) (hp : Price r z.2) :
    Price (r - s.cost1) (pil s.b z) ∧ Price (r - s.cost1) (wind s.b z) := by
  obtain ⟨u,b⟩ := exists_exact (h.ctNe hq hz)
  have e := (h.ctPrice hq hp).le b.low
  have w : Price (-ε s + r) (pil s.b z) := (h.rootCosts hq b).1.price.mono e
  exact ⟨w.mono (by rtoll s),
    ((h.regular.g_inv_reg.price (h.band hq)).mulVec
      (w.neg.ktx (hp.mono (by rtoll s)))).mono (by rtoll s)⟩

private theorem windLow (hq : s.Near z.1) (hl : Low r z.2) :
    Low (r + s.cost1) (wind s.b z 0) := by
  obtain ⟨u,b⟩ := exists_exact (h.ctNe hq hl.ne_zero)
  have e := (h.ctBack hq b.price).le hl
  have l := posLow h.regular.len
  rw [h.windTime hq, α, sq]
  exact ((l.mul l).mul (h.rootCosts hq b).2.low).mono (by rtoll s [e])

private theorem holRoot (hq : s.Near z.1) (hu : ExactPrice u (ct s z))
    (r1 : s.cost1 ≤ r) (r2 : u + s.cost1 ≤ r) :
    Hol (pil s.b) (disc r z) := by
  intro f hf hd
  have d t (ht : t ∈ delta) : High s.cost1 ((f t).1 - z.1) :=
    ((show High r (f t - z) from hd ht).mono r1).fst
  have c := h.cRate.hol _ (h.band hq) hf.fst
    (fun t ht => (d t ht).mono (by rtoll s))
  have e := h.eRate.hol _ hq hf.fst (fun t ht => (d t ht).mono (by rtoll s))
  have b : Arc (fun t => ct s (f t)) :=
    (e.bilinear ((Arc.const 0).ktx hf.snd) (Matrix.mulVecBilin K K)).ksp
  have w := c.opticRoot ((Arc.const (mon (-u))).smul b)
    (fun t ht => h.health (onDisc hq (d t ht)))
    (fun t ht => by
      simpa only [neg_add_cancel] using
        (ExactPrice.mon (-u)).smul (h.ctExact hq hu r1 r2 (hd ht)))
  exact ((Arc.const (mon (-u))⁻¹).mul w).congr
    (fun t ht => (h.rootScale (onDisc hq (d t ht)) u).symm)

private theorem holWind (hq : s.Near z.1) (hu : ExactPrice u (ct s z))
    (r1 : s.cost1 ≤ r) (r2 : u + s.cost1 ≤ r) :
    Hol (wind s.b) (disc r z) := by
  intro f hf hd
  have w := h.regular.g_inv_reg.hol _ (h.band hq) hf.fst
    (fun t ht => ((show High r (f t - z) from hd ht).mono (by rtoll s [r1])).fst)
  exact w.bilinear ((h.holRoot hq hu r1 r2 hf hd).neg.ktx hf.snd) (Matrix.mulVecBilin K K)

private theorem localHol (hq : s.Near z.1) (hz : z.2 ≠ 0) :
    HolAt (pil s.b) z ∧ HolAt (wind s.b) z := by
  obtain ⟨u, hu⟩ := exists_exact (h.ctNe hq hz)
  exact ⟨⟨_, h.holRoot hq hu (le_max_left ..) (le_max_right ..)⟩,
    ⟨_, h.holWind hq hu (le_max_left ..) (le_max_right ..)⟩⟩

private theorem paidHol (hq : s.Near z.1) (hz : Low s.cost2 z.2) :
    Hol (pil s.b) (disc s.cost3 z) ∧ Hol (wind s.b) (disc s.cost3 z) := by
  obtain ⟨u, hu⟩ := exists_exact (h.ctNe hq hz.ne_zero)
  have b := (h.ctBack hq hu.price).le hz
  have r1 : s.cost1 ≤ s.cost3 := by rtoll s
  have r2 : u + s.cost1 ≤ s.cost3 := by rtoll s [b]
  exact ⟨h.holRoot hq hu r1 r2, h.holWind hq hu r1 r2⟩

private theorem liftsPil : LiftsOn (pil s.b) {z | s.Near z.1 ∧ z.2 ≠ 0} := by
  obtain ⟨c,hc⟩ := h.cRate.lifts
  obtain ⟨e,he⟩ := h.eRate.lifts
  refine ⟨fun z => OpticK.rootR (c z.1) (sp (e z.1 *ᵥ tx 0 z.2)), ?_⟩
  intro z hz x hx
  rw [h.opt hz.1]
  exact (h.health hz.1).reads_root (hc (h.band hz.1) hx.fst)
    (((he hz.1 hx.fst).mulVec (Reads.zero.ktx hx.snd)).ksp)

private theorem liftsWind : LiftsOn (wind s.b) {z | s.Near z.1 ∧ z.2 ≠ 0} := by
  obtain ⟨p,hp⟩ := h.liftsPil
  obtain ⟨g,hg⟩ := h.regular.g_inv_reg.lifts
  exact ⟨fun z => g z.1 *ᵥ tx (-p z) z.2, fun z hz _ hx =>
    (hg (h.band hz.1) hx.fst).mulVec ((hp hz hx).neg.ktx hx.snd)⟩

/-! ## Characteristics -/

private def txMap : K × KV 3 →ₗ[K] X4 where
  toFun x := ktx x.1 x.2
  map_add' _ _ := ktx_add ..
  map_smul' _ _ := ktx_smul ..

private theorem differential (hq : s.Near z.1) (hz : z.2 ≠ 0) (v : Point) :
    -(wind s.b z 0 * difZ (pil s.b) z v) + v.2 ⬝ᵥ ksp (wind s.b z) =
      T.Glide.pair (difZ s.b.g z.1 v.1) (wind s.b z) (wind s.b z) / 2 := by
  let w := wind s.b z
  let dw := difZ (wind s.b) z v
  let dp := ktx (-difZ (pil s.b) z v) v.2
  let dg := difZ s.b.g z.1 v.1
  have ev : ∀ᶠ y in nhdsZ z, s.Near y.1 :=
    Filter.mem_of_superset (disc_mem_nhdsZ s.cost1)
      fun y hy => onDisc hq (show High _ (y-z) from hy).fst
  obtain ⟨hp,hw⟩ := h.localHol hq hz
  have d : HasDifZ (down s.b) z v dp :=
    ((hp.hasDifZ v).neg.pair (HasDifZ.id (v:=v) (x:=z)).snd).linear txMap
  have g : HasDifZ (fun y => s.b.g y.1) z v dg :=
    (HasDifZ.id (v:=v) (x:=z)).fst.comp (h.regular.g_reg.atZ (h.band hq))
  have n : dp ⬝ᵥ w + down s.b z ⬝ᵥ dw = 0 :=
    (d.bilinear (hw.hasDifZ v) (dotProductBilin K K)).uniq
      ((HasDifZ.const 0).congr (ev.mono fun y hy => (h.nul hy).symm))
  have eq : dp = dg *ᵥ w + s.b.g z.1 *ᵥ dw :=
    d.uniq ((g.bilinear (hw.hasDifZ v) (Matrix.mulVecBilin K K)).congr
      (ev.mono fun _ hy => h.mulWind hy))
  rw [mul_comm, ← neg_mul, ← ktx_dotProduct, ktx_ksp]
  change dp ⬝ᵥ w = (w ⬝ᵥ dg *ᵥ w) / 2
  have l : dp ⬝ᵥ w = w ⬝ᵥ dg *ᵥ w + down s.b z ⬝ᵥ dw := by
    rw [eq, dotProduct_comm, dotProduct_add, swap (h.gSymm hq), ← h.mulWind hq]
  rw [eq_div_iff (by exact two_ne_zero), mul_two]
  nth_rw 1 [l]
  rw [add_assoc, add_comm _ (dp ⬝ᵥ w), n, add_zero]

private theorem charac (hq : s.Near z.1) (hz : z.2 ≠ 0) :
    (wind s.b z 0) • Plate.charVec (pil s.b) z =
      (wind s.b z, force s.b z.1 (wind s.b z)) := by
  apply Prod.ext
  · change _ • ktx 1 (Plate.dp _ _) = wind s.b z
    rw [← ktx_smul, mul_one]
    apply ktx_ext
    · rfl
    rw [ksp_ktx]
    funext i
    have d := h.differential hq hz (0,Pi.single i 1)
    simp only [difZ_dir_zero, single_dotProduct, one_mul, T.Glide.pair,
      Matrix.zero_mulVec, dotProduct_zero, zero_div, neg_add_eq_zero] at d
    exact d
  · funext i
    change _ * (-(Plate.dx _ _ i)) = _
    rw [mul_neg]
    have d := h.differential hq hz (Pi.single i.succ 1,0)
    simp only [zero_dotProduct, add_zero] at d
    exact d

private theorem optical (hq : s.Near z.1) (hz : z.2 ≠ 0) : s.Optical z where
  mul := h.mulWind hq
  null := h.nul hq
  pos := h.forward hq hz
  unique := h.uniq hq hz
  conic := h.conic hq
  wind_conic := h.windConic hq
  periodic := h.periodOpt hq hz
  char := h.charac hq hz
  holAt := (h.localHol hq hz).1
  hol p := (h.paidHol hq p).1
  wind_hol p := (h.paidHol hq p).2
  price p := (h.costs hq hz p).1
  wind_price p := (h.costs hq hz p).2
  wind_low := h.windLow hq

end

/-! ## The glider section -/

private abbrev l (s : Tour) (q : X4) := s.b.g q *ᵥ s.b.vel q

private theorem cuPos (hq : s.Near q) : 0 < s.b.cu (q 2) :=
  div_pos h.regular.vz.pos
    (lt_trans (by exact one_half_pos) (h.regular.ℓ_pos (h.band hq)).1)

private theorem cuInv (hq : s.Near q) : s.b.cu (q 2) * l s q 1 = 1 := by
  have a := (h.regular.momenta (h.band hq)).2
  have d : s.b.dirU (q 2) = Pi.single 1 (s.b.cu (q 2)) := by
    funext i
    fin_cases i <;> simp [Spine.dirU]
  rwa [T.Glide.pair, swap (h.gSymm hq), d, dotProduct_comm, single_dotProduct] at a

private theorem cuEq (hq : s.Near q) : (l s q 1)⁻¹ = s.b.cu (q 2) :=
  inv_eq_of_mul_eq_one_left (h.cuInv hq)

private theorem lLow (hq : s.Near q) : Low s.geo (l s q 1) := by
  have p : Price (-s.geo) (s.b.cu (q 2)) :=
    (h.scene.flown.flights (h.flank hq)).cu_price
  simpa only [← h.cuEq hq, neg_neg, inv_inv] using p.inv (h.cuPos hq).ne'

private theorem axial (hq : s.Near q) : gl s.b q 0 = 1 :=
  show (l s q 1)⁻¹ * l s q 1 = 1 from inv_mul_cancel₀ (h.lLow hq).ne_zero

private theorem forceZero (hq : s.Near q) (v) : force s.b q v 0 = 0 := by
  have a : difZ s.b.g q (Pi.single 1 1) = 0 := by
    refine ((HasDifZ.const (x:=q) (v:=Pi.single 1 1) (s.b.g q)).congr_line
      (g:=s.b.g) (Filter.Eventually.of_forall fun t => ?_)).difZ
    rw [show q + t • Pi.single 1 1 = slide 0 t q by
        apply congrArg (q + ·)
        funext i
        fin_cases i <;> simp,
      h.regular.g_slide (h.band hq)]
  unfold force T.Glide.pair
  rw [Fin.succ_zero_eq_one, a, Matrix.zero_mulVec, dotProduct_zero, zero_div]

variable [ArcTheory]

private theorem vRate : Rate s.geo (area s) s.b.vel := by
  have a : ShiftRate 0 (area s) (fun x => (x 2, x 3)) :=
    ((ShiftRate.id le_rfl).apply 2).pair ((ShiftRate.id le_rfl).apply 3)
  exact (h.regular.k_reg.comp_shift a (fun _ hq => h.band hq) le_rfl
    h.regular.width).mono (by rtoll s)

private theorem glRate : Rate s.cost1 (area s) (gl s.b) := by
  have a : Rate (s.geo + s.geo) (area s) (l s) :=
    (h.regular.g_reg.restrict (fun _ => h.band)).mulVec h.vRate
      h.regular.width h.regular.width
  have i := (a.apply 1).inv (fun _ => h.lLow) (by rtoll s) h.regular.width
  have b : Rate (s.geo + s.geo) (area s) (fun x => ksp (l s x)) :=
    .pi fun i => a.apply i.succ
  exact (i.smul b (by rtoll s) (by rtoll s)).mono (by rtoll s)

private abbrev accel (s : Tour) (q : X4) : X4 :=
  fun i => T.Glide.pair (difZ s.b.g q (Pi.single i 1)) (s.b.vel q) (s.b.vel q) / 2

private theorem dLow (hq : s.Near q) :
    HasDifZ (l s) q (s.b.vel q) (accel s q) := by
  have ev := eq_neg_of_add_eq_zero_left (h.regular.geo (h.band hq))
  have e : difZ s.b.g q (s.b.vel q) *ᵥ s.b.vel q +
      s.b.g q *ᵥ difZ s.b.vel q (s.b.vel q) = accel s q := by
    rw [ev, connection, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (h.gUnit hq), Matrix.one_mulVec, ← sub_eq_add_neg,
      sub_sub_cancel]
  rw [← e]
  exact ((h.regular.g_reg.atZ (h.band hq)).hasDifZ (s.b.vel q)).bilinear
    ((h.vRate.atZ hq).hasDifZ (s.b.vel q)) (Matrix.mulVecBilin K K)

private def spMap : X4 →ₗ[K] KV 3 where
  toFun x := ksp x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dGl (hq : s.Near q) :
    HasDifZ (gl s.b) q (s.b.vel q) ((l s q 1)⁻¹ • force s.b q (s.b.vel q)) := by
  have a := ((h.dLow hq).apply 1).inv (h.lLow hq).ne_zero
  rw [show accel s q 1 = 0 from h.forceZero hq _, neg_zero, zero_div] at a
  have b := a.smul ((h.dLow hq).linear spMap)
  rw [zero_smul, zero_add] at b
  exact b

variable [LowTheory]

private theorem windGl (hq : s.Near q) :
    wind s.b (q, gl s.b q) = s.b.cu (q 2) • s.b.vel q := by
  let z : Point := (q,gl s.b q)
  have hz : z.2 ≠ 0 := fun he => by
    have a : z.2 0 = 1 := h.axial hq
    rw [he, Pi.zero_apply] at a
    exact zero_ne_one a
  have v : (s.b.g q)⁻¹ *ᵥ s.b.cu (q 2) • l s q = s.b.cu (q 2) • s.b.vel q := by
    rw [Matrix.mulVec_smul, l, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (h.gUnit hq),
      Matrix.one_mulVec]
  suffices e : s.b.cu (q 2) • l s q = down s.b z from
    (congrArg ((s.b.g q)⁻¹ *ᵥ ·) e.symm).trans v
  apply h.uniq (z:=z) hq hz
  · rw [← h.cuEq hq]
    rfl
  · change _ ⬝ᵥ (s.b.g q)⁻¹ *ᵥ _ = _
    rw [v, smul_dotProduct, dotProduct_smul, dotProduct_comm, l,
      ← T.Glide.pair, h.regular.null (h.band hq), smul_zero, smul_zero]
  · change 0 < ((s.b.g q)⁻¹ *ᵥ _) 0
    rw [v]
    exact mul_pos (h.cuPos hq) (h.regular.vel_t (h.band hq)).pos

private theorem heading (hq : s.Near q) : s.Heading q where
  band := h.band hq
  hol := h.glRate.hol _ hq
  axial := h.axial hq
  price := h.glRate.price hq
  periodic v v2 v3 := by
    obtain ⟨_,a,b⟩ := h.period hq v v2 v3
    unfold gl
    rw [a,b]
  wind_eq := h.windGl hq
  geo := by
    rw [h.windGl hq, ((h.dGl hq).dir_smul _).difZ, h.cuEq hq]
    funext i
    rw [Pi.smul_apply, Pi.smul_apply]
    unfold force T.Glide.pair
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← mul_div_assoc, ← mul_div_assoc]
  force_zero := h.forceZero hq
  nonsing := (h.gUnit hq).ne_zero
  symm := h.gSymm hq

end

theorem supplyGeometry [ArcTheory] [TransferTheory] [FilterTheory] [LowTheory] :
    GeometryTheory where
  local_optics _ h :=
    ⟨fun hq => h.optical hq, fun hq => h.heading hq, h.liftsPil, h.liftsWind, h.glRate.lifts⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Ray.Tour.Ready.supplyGeometry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour.Ready
