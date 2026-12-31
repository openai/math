module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.CoverPlus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Path
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.Stair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Outlook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Tracks.Footprints
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Cash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCrest
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Splitting on a two-tier cover

In applying the divergence splitting lemma at a rank of actuators we
sometimes have a **two-tier** system for treating overlaps. We can
split among larger regions, then separately split again within each.
This lets us use different groupings at different locations; the
individual pens can then recur in many of these regions.

For the relay layers we check the traversal cost of paths (there are
paths through an especially high-curvature core), given a criterion
on the nominal metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Ultra ZoomCalc Pass Passport.Cover Pass.Cover

variable [Zoom]

namespace Two

variable {I J : Type}

/-- Same problem on another intermediate or final patch. -/
def onSet (P : Problem I) (S : Set Z) (T : J → Set Z) : Problem J :=
  ⟨P.b,P.lattice,P.nom,S,P.waste,T⟩

variable (P : Problem I)

theorem healthy (h : P.Healthy) (S : Set Z) (T : J → Set Z) :
    (onSet P S T).Healthy := ⟨h.pos,h.f,h.mz,h.symm,h.det,h.uniform,h.price,h.inv,h.per⟩

theorem fit {S} {T : J → Set Z} {f r p U} :
    (onSet P S T).Fit f r p U ↔ P.Fit f r p U :=
  ⟨fun h => ⟨h.symm,h.uniform,h.price,h.per,h.support⟩,
   fun h => ⟨h.symm,h.uniform,h.price,h.per,h.support⟩⟩

/-! ## Combining partitions

We need weights in [0,1] globally, not just on demand. To discount
excess overlap off demand we use a smooth function. -/

variable [Fintype J]

private theorem discount (q : K) (h : Price 0 q) :
    ExactPrice 0 (1 + q^2) := by
  have p : Price 0 (q ^ 2) := by simpa only [sq, add_zero] using h.mul h
  refine ⟨Price.one.add p, ExactPrice.one.low.of_abs_le ?_⟩
  rw [abs_one]
  exact (le_add_of_nonneg_right (sq_nonneg q)).trans (le_abs_self _)

private theorem rebate {s q : K} (h : 0 ≤ s) (k : s ≤ q) :
    2*s/(1+q^2) ∈ Set.Icc 0 1 := by
  constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr
    linarith only [k,sq_nonneg (1-q)]

theorem overlay [ArcTheory] [Fintype I] {rooms : J → Set Z}
    (h : ∃ σ, (onSet P P.demand rooms).Partition σ)
    (k : ∀ j, ∃ τ, (onSet P (rooms j) P.thru).Partition τ) :
    ∃ υ, P.Partition υ := by
  obtain ⟨σ,hσ⟩ := h
  choose τ hτ using k
  let q (z) := ∑ j, σ j z
  let s (i z) := ∑ j, σ j z * τ j i z
  have vol (z) : Price 0 (q z) := by
    refine Price.sum (fun j _ => Price.one.of_abs_le ?_)
    rw [abs_of_nonneg (hσ.range j z).1,abs_one]
    exact (hσ.range j z).2
  refine ⟨fun i z => 2 * s i z / (1 + q z ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have u : UniformZ (1e9 * P.b) q := UniformZ.sum' (fun j _ => hσ.uniform j)
    have v : UniformZ (1e9 * P.b) (s i) :=
      UniformZ.sum' (fun j _ => (hσ.uniform j).mul' ((hτ j).uniform i))
    exact ((UniformZ.const _).mul' v).div ((UniformZ.const _).add' (u.pow 2))
      (fun z => discount _ (vol z))
  · intro i _ _ _ _ ha x
    unfold s q
    simp only [fun j => hσ.per j ha x, fun j => (hτ j).per i ha x]
  · exact fun i z => rebate
      (Finset.sum_nonneg fun j _ => mul_nonneg (hσ.range j z).1 ((hτ j).range i z).1)
      (Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_right (hσ.range j z).1 ((hτ j).range i z).2)
  · intro z hz
    have hq : q z = 1 := hσ.sum z hz
    have hs : ∑ i, s i z = q z := by
      unfold s
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      by_cases e : σ j z = 0
      · rw [e,zero_mul]
      rw [(hτ j).sum z (hσ.support j z e),mul_one]
    rw [← Finset.sum_div, ← Finset.mul_sum, hs, hq]
    norm_num
  · intro i z
    contrapose!
    intro hz
    have : s i z = 0 := Finset.sum_eq_zero fun j _ => by
      rw [show τ j i z = 0 from by_contradiction fun e => hz ((hτ j).support i z e),mul_zero]
    rw [this,mul_zero,zero_div]

/-! ## Combining the splits -/

theorem fit_sum {f : J → Z → Rotate.RM} {r p q U}
    (h : ∀ j, P.Fit (f j) r p U) (he : q ≤ p) :
    P.Fit (∑ j, f j) r q U where
  symm z := by
    rw [Finset.sum_apply,Matrix.IsSymm,Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ => (h j).symm z
  uniform := by
    rw [show ∑ j, f j = fun z => ∑ j, f j z from funext fun z => Finset.sum_apply z _ _]
    exact UniformZ.sum' fun j _ => (h j).uniform
  price := (Price.sum (fun j _ => (h j).price)).mono he
  per := by
    intro _ _ _ _ k x
    rw [Finset.sum_apply,Finset.sum_apply,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (h j).per k x
  support z := by
    contrapose!
    intro hz
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => by_contradiction fun e => hz ((h j).support z e)

variable [Cal.ZoomTheory]

theorem div_sum {f : J → Z → Rotate.RM} {r} (h : ∀ j, UniformZ r (f j)) (z : Z) :
    div P.nom (∑ j, f j) z = ∑ j, div P.nom (f j) z := by
  have e : freeze (∑ j, f j) z.1 = fun x => ∑ j, freeze (f j) z.1 x := by
    funext x
    unfold freeze
    rw [Finset.sum_apply]
  rw [div,e]
  exact (EE.Spot.divDen_linear _).sum fun j _ => Cal.niceM_zoom.mpr ((h j).fix_fst _ |>.holAt _)

variable [Fintype I] [ArcTheory] [CoverTheory] [CoverPlusTheory]

/-- Split among rooms, split each room again among actuators, then
sum for each actuator. -/
theorem combine {rooms : J → Set Z}
    (hp : P.Healthy)
    (h : ∃ b a m, (onSet P P.demand rooms).Transit b a m)
    (k : ∀ j, ∃ b a m, (onSet P (rooms j) P.thru).Transit b a m) :
    P.Coverage := by
  obtain ⟨_,_,_,h⟩ := h
  choose _ _ _ k using k
  constructor
  · exact overlay P (CoverTheory.coverage (healthy P hp ..) h).cover
      (fun j => (CoverTheory.coverage (healthy P hp ..) (k j)).cover)
  · intro S r r' p hr hr' hs
    have : 0 < r := (mul_pos (by norm_num) hp.pos).trans_le hr
    obtain ⟨s,h₀,h₁⟩ := exists_between (lt_min hr' (lt_add_of_pos_right r this))
    obtain ⟨hs',hsr⟩ := lt_min_iff.mp h₁
    have fee (q : ℝ) : q - 1e9 * r ≤ q - 1e8 * r - 1e8 * s := by
      linarith only [this, hsr]

    obtain ⟨T,u,t,d⟩ :=
      CoverPlusTheory.split (healthy P hp ..) h hr h₀ ((fit P).mpr hs)
    choose U v w e using fun j =>
      CoverPlusTheory.split (healthy P hp ..) (k j) (hr.trans h₀.le) hs'
        ((fit P).mpr ((fit P).mp (u j)))
    refine ⟨fun i => ∑ j, U j i,
      fun i => fit_sum P (fun j => (fit P).mp (v j i)) (fee p), ?_, ?_⟩
    · rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun j _ => w j).trans t
    · intro i z hz q hq
      rw [div_sum P (fun j => (v j i).uniform)]
      exact Price.sum fun j _ => (e j i z hz _ (d j z hz q hq)).mono (fee q)

end Two

/-! ## Traversal estimates

The traversal is by differentiable paths of bounded weighted cost.
We have trails at a fixed cost, with slowdown near a hot circle;
we combine the path smoothing for those trails with estimates
designed for this slowdown.
-/

open Relay.Jetty

namespace Trek

/-- Combined burden & velocity bound for paths in the final geometry.

Near a high-curvature ring the path is slowed by a fourth root
factor. We charge the burden at points perturbed even in the
spectator coordinate.
-/
def Speed (g : Z → Rotate.RM) (b : ℝ) (h : K) : Prop :=
  ∃ C : ℝ, ∀ v x, ∀ y ∈ disc (1e5 * b) ((v,x) : Z), ∀ u : K,
    u ≤ 100 * K.real 1e5 →
    (|AxK.srad x - 3| + |x 3| ≤ 1.9 * K.sqrt h →
      u ≤ 100 * K.real 1e5 * K.sqrt (K.sqrt h)) →
    u * burden g y ^ 10 ≤ K.real C

/-- Orbit steps. -/
def echo (L : Credit.Lattice) (x y : Z) : Prop :=
  ∃ t θ, L.Jump x.1 y.1 t θ ∧ y.2 = (Rotate.Iso.az t θ).pos x.2

variable {I : Type} {P : Problem I}

theorem per {f} (k : Marker (echo P.lattice) f) : P.Per f :=
  fun _ _ _ _ h _ => k.fixed ⟨_,_,h,rfl⟩

variable [GenericTheory] [Canals.PathTheory]

/-- Convert badge openings into traversal data for the splitter. -/
theorem transit (hp : 0 < P.b) {h : K} (hh : 0 < h) (speed : Speed P.nom P.b h)
    {lamp : Z → K} (k : Marker (echo P.lattice) lamp)
    (waste : ∀ z, lamp z ≠ 0 → z ∈ P.waste)
    {badge apron}
    (o : Openings (echo P.lattice) P.b h {x | 0.8 ≤ lamp x}
      P.demand P.thru badge apron) :
    P.Transit badge apron lamp where
  liftsBadge i := (o.badge i).lifts
  liftsApron i := (o.apron i).lifts
  liftsLamp := k.lifts
  perBadge i := per (o.badge i)
  perApron i := per (o.apron i)
  perLamp := per k
  waste := waste
  thru := o.thru
  pair := o.pair
  cover z hz :=
    let ⟨_,hi⟩ := o.cover z hz
    ⟨_,fun y hy => hi y (disc_anti (by linarith only [hp]) hy)⟩
  paths := by
    obtain ⟨C,speed⟩ := speed
    refine ⟨C, ?_⟩
    intro x hx i j hij both
    obtain ⟨hi,hj⟩ := both x mem_disc_self
    obtain ⟨z,hz,t⟩ := o.paths i j x hij hx hi hj
    obtain ⟨f,u,f0,f1,lf,lu,d⟩ := Canals.trail_path t hh (mon_pos (P.b+1))
    have gap : P.b ≤ 1e5 * P.b := by linarith only [hp]
    refine ⟨f,u,f0,lf.mono (Set.subset_univ _),lu.mono (Set.subset_univ _),
      fun t _ => (d t).1, ?_, ?_⟩
    · intro s _ y hy
      obtain ⟨-,hu,hhot,w,hw,dist⟩ := d s
      have near : ((x.1,f s) : Z) ∈ disc P.b (x.1,w) := by
        rw [disc_prod]
        refine ⟨mem_disc_self,mem_disc.mpr (Cart.high_size.mp ?_)⟩
        exact ((ExactPrice.mon _).price.high (lt_add_one P.b)).of_abs_le
          ((abs_of_nonneg (Cart.size_nonneg _)).trans_le (dist.trans (le_abs_self _)))
      obtain ⟨a,b⟩ := hw y (disc_subset near (disc_anti gap hy))
      exact ⟨a,b,speed x.1 _ y hy _ hu hhot⟩
    · rw [f1]
      exact fun y hy => hz y (disc_anti gap hy)

variable [Fintype I] [Cal.ZoomTheory] [ArcTheory] [CoverTheory] [CoverPlusTheory]

/-- Two-tier badge system for a cover. -/
theorem coverage (hp : P.Healthy) {h : K} (hh : 0 < h) (speed : Speed P.nom P.b h)
    {lamp : Z → K} (k : Marker (echo P.lattice) lamp)
    (waste : ∀ z, lamp z ≠ 0 → z ∈ P.waste)
    (trellis : Trellis (echo P.lattice) P.b h {x | 0.8 ≤ lamp x} P.demand P.thru) :
    P.Coverage := by
  obtain ⟨s,d,⟨_,_,o⟩,u⟩ := trellis
  refine Two.combine P (rooms := d) hp
    ⟨_,_,lamp,transit (P := Two.onSet P _ d) hp.pos hh speed k waste o⟩ ?_
  intro i
  obtain ⟨_,_,v⟩ := u i
  exact ⟨_,_,lamp,transit (P := Two.onSet P (d i) _) hp.pos hh speed k waste v⟩

end Trek
end

/-! ## Cost estimate

Burden estimate along paths. The slowdown near the hot ring absorbs
even large second derivatives of the metric there. Elsewhere we
have standard bounds. Even when these facts would cost no *price*,
we use uniform standard bounds and an explicit scale criterion for
slowing down by the fourth-root factor.
-/

section
namespace Trek
open scoped KArith

open Ultra ZoomCalc T T.Bridge Pass.Cover ZoomCalc.BigZ ZoomCalc.Cart EE.Spot

variable [Zoom]

/-! ### First two orders -/

private abbrev dir (i : Fin 4) : K4 := Pi.single i 1

section
variable [ArcTheory]

private theorem entry {f : Cloth K} {x} (h : HolAt f x) (n v i j) :
    iterZ n (fun y => f y i j) x v = iterZ n f x v i j :=
  h.iterZ_linear (Matrix.entryLinearMap K K i j) n v

-- Cf. similar vehicle at first and second order.

private theorem dm_iter {f : Cloth K} {x} (h : HolAt f x) (i) :
    dm f x i = iterZ 1 f x (fun _ => dir i) := by
  ext a b
  rw [← entry h,iterZ_succ]
  simp only [iterZ_zero]
  rfl

private theorem ddm_iter {f : Cloth K} {x} (h : HolAt f x) (i j) :
    ddm f x i j = iterZ 2 f x ![dir i,dir j] := by
  ext a b
  rw [← entry h,iterZ_succ]
  simp only [iterZ_one]
  rfl

variable [GenericTheory]

omit [ArcTheory] in
private theorem dir_small (i : Fin 4) : size (dir i) ≤ 1 := by
  rw [dir, size_single, size_k, abs_one]

private theorem drift_slice {g : K → Cloth K} {V : Cloth K} {v x ε}
    (hg : HolAt (g v) x) (hv : HolAt V x)
    (h : Drift V g ε) {n : ℕ} (hn : n ≤ 6) {q}
    (hb : Bound n V x q) :
    Bound n (g v) x (ε + q) := by
  intro u hu
  let a := iterZ n (g v) x u
  let b := iterZ n V x u
  have hd : size (a-b) ≤ ε := by
    rw [show a-b = _ from (hg.iterZ_sub hv n u).symm]
    rw [iterZ_change (P := fun z => (v,z)) (w := fun i => ((0:K),u i))
      (fun _ _ _ => Prod.ext (by simp) rfl) (fun z => g z.1 z.2 - V z.2)]
    exact size_matrixK_le_iff.mpr (h n hn _ _ (fun _ => by simp)
      (fun i j => (abs_apply_le_size _ _).trans (hu i)))
  change size a ≤ _
  rw [← sub_add_cancel a b]
  exact (size_add_le ..).trans (add_le_add hd (hb u hu))

private def fee (C : ℝ) : ℝ := 100000000 + 10 * C

/-- Cost at the point. -/
private theorem cost {g : K → Cloth K} {V : Cloth K} {v x ε}
    (hg : HolAt (g v) x) (hv : HolAt V x)
    (h : Drift V g ε) (he : ε ≤ 1) (w : Wholesome 1e-7 (g v x))
    {C : ℝ} (hc : 1 ≤ K.real C) (one : Bound 1 V x (K.real C))
    {q r} (two : Bound 2 V x q) (hr : 1 ≤ r) (hq : q ≤ K.real C * r) :
    burden (Function.uncurry g) (v,x) ≤ K.real (fee C) * r := by
  have g₀ := size_matrixK_le_iff.mpr w.size
  have g₀' := size_matrixK_le_iff.mpr w.inv_size
  have g₁ : size (dm (g v) x) ≤ ε + K.real C :=
    size_pi_le_iff.mpr fun i => by
      rw [dm_iter hg]
      exact drift_slice hg hv h (by decide) one _ (fun _ => dir_small _)
  have g₂ : size (ddm (g v) x) ≤ ε + q :=
    size_pi_le_iff.mpr fun i => size_pi_le_iff.mpr fun j => by
      rw [ddm_iter hg]
      apply drift_slice hg hv h (by decide) two
      intro k
      fin_cases k <;> exact dir_small _
  have m := le_mul_of_one_le_right (zero_le_one.trans hc) hr
  change 1 + size (g v x) + size (g v x)⁻¹ + size (dm (g v) x) + size (ddm (g v) x) ≤ _
  rw [fee,map_add,map_mul,map_ofNat,map_ofNat]
  karith [g₀,g₀',g₁,g₂,hc,hq,hr,m,he]

end

/-! ### Near and far -/

section
variable {m : Magnitude} {w : ℝ} (hm : m.Valid w)
include hm

private theorem root (t : ℝ) :
    K.sqrt (m.pow t) = m.pow (t/2) := by
  nth_rw 1 [← add_halves t]
  rw [hm.add,← sq, K.sqrt_sq (hm.pos _).le]

private theorem power (t : ℝ) (n : ℕ) :
    m.pow t ^ n = m.pow (n*t) := by
  induction n with
  | zero => simp [hm.zero]
  | succ n ih => rw [pow_succ,ih, Nat.cast_succ, add_mul, one_mul, hm.add]

end

variable [Request] [Design] [Block]

private theorem ring_radius {m : Magnitude} {w} (hm : m.Valid w) :
    |m.rad - 3| + 0.000001 * m.s ≤ K.sqrt m.h := by
  have hs : m.s ≤ K.sqrt m.h := by
    rw [Magnitude.h,root hm]
    exact hm.anti.antitone (show hVal/2 ≤ sVal by eprice [])
  rw [Magnitude.rad, ridgeR, map_div₀, map_one,map_ofNat]
  rw [add_sub_cancel_left, abs_of_pos (mul_pos (hm.pos sVal) (by norm_num))]
  karith [hs,show 0 < m.s from hm.pos _]

variable [AxK.Theory]

/-- If charged inside the high-curvature ring, pay from slowed velocity. -/
private theorem inside {m : Magnitude} {w} (hm : m.Valid w) {x y : K4}
    (h : ¬ Far m y) (hd : High (w * (hVal/2)) (x-y)) :
    |AxK.srad x - 3| + |x 3| ≤ 1.9 * K.sqrt m.h := by
  have small {z : K} (hz : High (w * (hVal/2)) z) : |4*z| ≤ K.sqrt m.h := by
    have e := (Price.ofNat 4).mul_high hz
    rw [zero_add] at e
    rw [Magnitude.h,root hm]
    exact (e.abs_lt (hm.exactPrice _).low).le.trans (abs_of_pos (hm.pos _)).le
  have a := small (high_pi_iff.mp hd 3)
  change |4*(x 3 - y 3)| ≤ _ at a
  obtain ⟨q,hq,k⟩ := hd
  have b := small ((AxK.price_srad_sub k).high hq)
  rw [abs_mul, abs_of_pos (by norm_num : (0:K)<4)] at a b
  unfold Far at h
  karith [a,b,lt_of_not_ge h,ring_radius hm,K.sqrt_nonneg m.h,
    abs_sub_le (AxK.srad x) (AxK.srad y) 3, abs_sub_le (AxK.srad y) m.rad 3,
    abs_sub_abs_le_abs_sub (x 3) (y 3)]

variable [ArcTheory] [GenericTheory]

/-- The slowdown suffices where the metric may have especially
large second derivatives. Elsewhere use standard bounds. -/
theorem affordable {m : Magnitude} {w C ε b} {V : Cloth K} {g : K → Cloth K}
    (hm : m.Valid w) (hc : 1 ≤ C)
    (span : Span m C V)
    (venue : ∀ x, HolAt V x)
    (nom : ∀ v x, HolAt (g v) x)
    (drift : Drift V g ε) (he : ε ≤ 1)
    (sound : ∀ v x, Wholesome 1e-7 (g v x))
    (width : w * (hVal/2) ≤ 1e5*b) :
    Speed (Function.uncurry g) b m.h := by
  refine ⟨100 * 1e5 * fee C ^ 10, ?_⟩
  intro v x
  rintro ⟨v',y⟩ d u hu hot
  let b' := burden (Function.uncurry g) (v',y)
  have hn : 0 ≤ b' := by
    unfold b' burden
    repeat' apply add_nonneg
    all_goals first | exact zero_le_one | apply size_nonneg
  let f := K.real (fee C)
  let k : K := 100 * K.real 1e5
  have hk : 0 ≤ k := mul_nonneg (by norm_num)
    (by rw [← map_zero K.real]; exact K.real_strictMono.monotone (by norm_num))
  have c₁ : (1:K) ≤ K.real C := by simpa only [map_one] using K.real_strictMono.monotone hc
  rw [map_mul,map_mul,map_ofNat,map_pow]
  change u * b'^10 ≤ k * f^10
  by_cases far : Far m y
  · have h : b' ≤ f := by
      simpa only [mul_one] using cost (nom v' y) (venue y) drift he (sound v' y) c₁
        (span.one y) (span.two_far far) le_rfl (by rw [mul_one])
    exact mul_le_mul hu (pow_le_pow_left₀ hn h 10) (pow_nonneg hn _) hk

  let r := m.pow (-(s 350 : ℝ))
  have hr : 1 ≤ r := hm.zero.ge.trans (hm.anti.antitone (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have h : b' ≤ f * r :=
    cost (nom v' y) (venue y) drift he (sound v' y) c₁ (span.one y) (span.two y) hr
      (le_mul_of_one_le_left (hm.pos _).le c₁)
  let a := K.sqrt (K.sqrt m.h)
  have tiny : a * r^10 ≤ 1 := by
    unfold a r
    rw [Magnitude.h,root hm,root hm,power hm,← hm.add,← hm.zero]
    apply hm.anti.antitone
    norm_num
    eprice []
  rw [disc_prod] at d
  calc
    _ ≤ k * a * (f*r)^10 :=
      mul_le_mul (hot (inside hm far ((mem_disc.mp d.2).sub_symm.mono width)))
        (pow_le_pow_left₀ hn h 10) (pow_nonneg hn _) (mul_nonneg hk (K.sqrt_nonneg _))
    _ = k * f^10 * (a * r^10) := by ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hk ((by decide : Even 10).pow_nonneg f)) tiny

end Trek
end

/-!
# Licensing the opening of an activation rank

To open a rank of actuators we have a demand for coverage: an actual
cover, and a criterion for splitting demands among the cover members
with divergence also splitting (ADS breact). The coverage geometries
can be very different depending on the rank; here we go between the
act-level coverage statement and individual sector criteria.

For low ranks the emerging reach is covered by short chords. Travel
in an overlap can be at low speed and low total cost.

At later ranks in the main arena we use the two-tiered system for
coverage by the relay pens.
-/

open Ultra ZoomCalc Tracks D.Geo Pass Passport.Cover Pass.Cover Relay Relay.Jetty

/-- Heights and arena scan parameters.
Corresponding door problem `Gate.door`, in a single brochure. -/
structure Gate where
  j : Year.Rank
  h : ℝ
  H : ℝ
  p : ℝ
  P : ℝ
  θ : ℝ
  φ : ℝ
  start : 0.07 < h
  rise : h < H
  stop : H < 0.95
  base : 0.06 < p
  limit : p < P
  gap : P < h
  scan : 0.03 < θ
  sweep : θ < φ
  end_ : φ < 0.95

namespace Gate

variable (q : Gate)

abbrev step := (q.j.val : ℤ)
abbrev prior := q.step - 1

theorem prior_steps : q.prior ∈ Tracks.steps :=
  ⟨by unfold prior step; omega,
   (sub_le_self q.step (by decide)).trans (rank_step q.j).2⟩

theorem pos : 0 < q.h := lt_trans (by norm_num) q.start

theorem room : q.H < 1 := lt_trans q.stop (by norm_num)

theorem prev : q.P < q.H := lt_trans q.gap q.rise

variable [Request] [Design] [Forecast] [Zoom] [Block] [Press] [T.Disk.Engine]
variable (b : Brochure)

abbrev Wings := ((all b .full).filter fun a => a.rank = q.j) × Bool

theorem wings (i : q.Wings b) :
    i.1.val ∈ all b .full ∧ i.1.val.rank = q.j := Finset.mem_filter.mp i.1.property

variable [Widget] [Loom]

abbrev priorScore (x : Z) := score b false q.prior x.1 x.2

/-- The door problem, defeq to `Act.Scene.door` for the troupe. -/
def door : Problem (q.Wings b) where
  b := b.slip.year.B0
  lattice := lattice b
  nom := Function.uncurry b.nom
  demand := {x | (b.hall.Scan b.slip.X (K.real q.θ) x.2 ∧ Tracks.Across b false q.step q.H x.1 x.2) ∧
    ¬ AtLeast (q.priorScore b x) q.P}
  waste := {x | AtLeast (q.priorScore b x) q.p ∨ ¬ b.hall.Scan b.slip.X (K.real q.φ) x.2}
  thru i := {x | Span ((b.stave .full i.1 x.1).wing i.2)
    {y | Tracks.Across b false q.step q.h x.1 y} x.2}

theorem campaign [Head] [Pen.Press] (cov : ∀ g : Gate, (g.door b).Coverage)
    (z plan) : (troupe b z plan).Open :=
  fun j h H p P θ φ a c d e f g r s t =>
    cov ⟨j,h,H,p,P,θ,φ,a,c,d,e,f,g,r,s,t⟩

abbrev orbit := Trek.echo (lattice b)

/-- A waste lamp. At negative level or high prior score it's
strong. -/
def lamp (x : Z) : K :=
  max (max 0 (1 - b.hall.level x.2 * (Hall.front b.slip.X (K.real q.φ))⁻¹))
    (q.priorScore b x - 1)

structure Check : Prop where
  land : Land b b b.slip.year.B0 Set.univ
  healthy (g : Gate) : (g.door b).Healthy
  level : Marker (orbit b) (fun x => b.hall.level x.2)
  x_pos : 0 < b.slip.X

omit [Block] [Press] [T.Disk.Engine] [Widget] [Loom] in
theorem front_pos (hx : 0 < b.slip.X) {r : ℝ} (hr : 0.03 < r) :
    0 < Hall.front b.slip.X (K.real r) := by
  have : 0 < K.real r :=
    (map_zero K.real).symm.trans_lt (K.real_strictMono (lt_trans (by norm_num) hr))
  unfold Hall.front Hall.collar
  positivity

variable {b}

theorem durable (c : Check b) :
    Durable (orbit b) b.slip.year.B0 (q.priorScore b) := by
  have h := c.land.terrain Set.Subset.rfl le_rfl false
  exact
  { lifts := h.lifts _ q.prior_steps
    fixed := by
      rintro ⟨v,x⟩ ⟨w,y⟩ ⟨t,z,j,e⟩
      change y = (Rotate.Iso.az t z).pos x at e
      rw [← Act.shift_pos] at e
      subst y
      exact h.period q.prior_steps j x
    stable := fun ht => h.stable q.prior_steps
      (Set.Icc_subset_Icc (by norm_num) (by norm_num) ht) trivial trivial }

theorem marker (c : Check b) : Marker (orbit b) (q.lamp b) where
  lifts :=
    ((LiftsOn.const _).max ((LiftsOn.const _).sub (c.level.lifts.mul (.const _)))).max
      ((q.durable c).lifts.sub (.const _))
  fixed := by
    intro x y h
    unfold lamp
    rw [show b.hall.level y.2 = _ from c.level.fixed h,(q.durable c).fixed h]

theorem waste (c : Check b) (x : Z) :
    q.lamp b x ≠ 0 → x ∈ (q.door b).waste := by
  intro hn
  by_cases hi : 1 ≤ q.priorScore b x
  · left
    exact AtLeast.of_le ((K.real_strictMono.monotone
      (q.limit.trans (q.prev.trans q.room)).le).trans ((map_one _).le.trans hi))
  · right; intro hx
    apply hn
    unfold lamp
    rw [max_eq_left, max_eq_left]
    · apply sub_nonpos.mpr
      rw [← div_eq_mul_inv]
      exact (one_le_div (front_pos _ c.x_pos (q.scan.trans q.sweep))).mpr hx.1
    · exact le_max_of_le_left (sub_nonpos.mpr (not_le.mp hi).le)

theorem stop_lamp (c : Check b) {x : Z}
    (k : b.hall.level x.2 < 0 ∨ 2 ≤ q.priorScore b x) : 0.8 ≤ q.lamp b x := by
  refine (show (0.8:K) ≤ 1 by norm_num).trans ?_
  rcases k with h|h
  · apply le_max_of_le_left; apply le_max_of_le_right
    rw [sub_eq_add_neg,le_add_iff_nonneg_right,neg_nonneg]
    exact (mul_nonpos_of_nonpos_of_nonneg h.le
      (inv_nonneg.mpr (front_pos _ c.x_pos (q.scan.trans q.sweep)).le))
  · exact le_max_of_le_right (le_sub_iff_add_le.mpr (by rwa [one_add_one_eq_two]))

/-! ## Relay ranks -/

theorem relay [CoverTheory] [CoverPlusTheory] [Cal.ZoomTheory] [ArcTheory]
    [GenericTheory] [Canals.PathTheory]
    (c : Check b) (hj : 3 ≤ q.j.val) (hl : b.hall.lane = .main)
    (hp : ∀ x y, orbit b x y → echo b x y)
    (hh : 0 < b.hall.h) (speed : Trek.Speed (Function.uncurry b.nom) b.slip.year.B0 b.hall.h)
    (badge : Badge b q.j) : (q.door b).Coverage := by
  refine Trek.coverage (c.healthy q) hh speed (q.marker c) (q.waste c) ?_
  refine badge _ hp (q.durable c) q.h q.H q.pos q.rise q.room
    (fun i => (i.1.val.color,i.2)) ?_ _ _ _ ?_ ?_ ?_
  · rintro ⟨a,e⟩ ha
    have hm : (⟨q.j,a⟩ : Year.Cell) ∈ all b .full :=
      (mem_cells_relay (sector_relay.mpr ⟨hj,hl⟩)).mpr ha
    exact ⟨(⟨_, Finset.mem_filter.mpr ⟨hm,rfl⟩⟩,e),rfl⟩
  · exact fun x hx => ⟨hx.1.2, fun h => hx.2 (AtLeast.weaken h q.prev.le)⟩
  · rintro ⟨⟨a,ha⟩,e⟩ x - h
    have hr := (Finset.mem_filter.mp ha).2
    have hs : sector b.hall.lane a = .relay :=
      sector_relay.mpr ⟨hr.symm ▸ hj,hl⟩
    change Span ((b.stave _ a _).wing e) _ _
    simp only [Brochure.stave,Ticket.stave,hs]
    rw [show a = ⟨q.j,a.color⟩ from Year.Cell.ext hr rfl]
    exact h
  · exact fun _ h => q.stop_lamp c (.inr h)

/-! ## Inner ranks -/

omit [Block] [Press] [T.Disk.Engine] [Widget] [Loom] in
private theorem mark {f} (m : Crest.ToricMark f) : Marker (orbit b) (fun x => f x.2) where
  lifts := LiftsOn.id.snd.post m.lifts
  fixed := by
    rintro x y ⟨t,z,-,e⟩
    rw [e,az_pos,m.time,m.rot]

variable (hj : q.j.val < 3)
include hj

omit [Block] [Press] [T.Disk.Engine] in
private theorem early (r v x) :
    Tracks.Across b false q.step r v x ↔ chordTest b false q.step r x := by
  rw [Tracks.Across,Tracks.base b (show q.step < 3 by exact_mod_cast hj)]
  rfl

omit [Block] [Press] [T.Disk.Engine] in
private theorem past (r x) :
    AtLeast (q.priorScore b x) r ↔ chordTest b false q.prior r x.2 := by
  rw [priorScore, Tracks.base b
    ((sub_le_self q.step (by decide)).trans_lt (by exact_mod_cast hj))]
  rfl

theorem inner [CoverTheory]
    (c : Check b)
    {eligible}
    (crest : Crest b.hall.ann b.slip (chord b) (D.Geo.cells b.hall.lane) eligible)
    (adm : ∀ a e, eligible a e ((Widget.staveK b.print.hall b.print.year false a).wing e))
    (light : ∀ a ∈ all b .full, ∀ v e p, let w := (b.stave .full a v).wing e
      0 < w.canvas p → w.chart.light p = 1)
    (speed : ∀ u : K4, Price (b.slip.dialPrices.W / 3) u →
      ∀ z, Cart.size u * burden (Function.uncurry b.nom) z ^ 10 ≤ K.real 1) :
    (q.door b).Coverage := by
  obtain ⟨badge,apron,s⟩ := crest.seals (j := q.step) (Int.natCast_nonneg _)
    (by unfold step; omega) q.pos q.rise (q.room.le.trans (by norm_num))

  have atCell {a : Year.Cell} (h : a.rank = q.j) :
      sector b.hall.lane a = .inner := sector_inner.mpr (h.symm ▸ hj)
  let f (i : q.Wings b) := (i.1.val,i.2)
  have useCell (i) : (f i).1 ∈ D.Geo.cells b.hall.lane ∧ ((f i).1.rank.val : ℤ) = q.step := by
    have ⟨ha,hr⟩ := q.wings b i
    exact ⟨((mem_cells_inner (atCell hr)).mp ha).1,congrArg (fun j => (j.val : ℤ)) hr⟩
  have seals (i) := s.each _ (useCell i)
  have hb := b.slip.year.B0_pos
  have hi : (0.8:K) ≤ 1 := by norm_num
  have hn : (0:K) < 0.5 := by norm_num

  refine CoverTheory.coverage (b := fun i x => badge (f i) x.2)
    (a := fun i x => apron (f i) x.2) (m := q.lamp b) (c.healthy q)
    ⟨?_,?_,(q.marker c).lifts, ?_, ?_,Trek.per (q.marker c),q.waste c, ?_,?_,?_,?_⟩
  · exact fun i => (mark (b := b) (seals i).toric_badge).lifts
  · exact fun i => (mark (b := b) (seals i).toric_apron).lifts
  · exact fun i => Trek.per (mark (seals i).toric_badge)
  · exact fun i => Trek.per (mark (seals i).toric_apron)
  · intro i x ha
    have ⟨hm,hr⟩ := q.wings b i
    have ok : eligible i.1 i.2 ((b.stave .full i.1 x.1).wing i.2) := by
      simp only [Brochure.stave,Ticket.stave,atCell hr]
      exact adm i.1 i.2
    obtain ⟨l,t,h₀,h₁,h₂,-,h⟩ := (seals i).through ok (hn.trans_le ha)
    refine ⟨(l,t),h₀,?_,?_,?_⟩
    · exact le_trans (by norm_num) h₁.ge
    · exact le_trans (by norm_num) h₂.ge
    · intro u hu
      apply (q.early hj ..).mpr
      apply h
      exact zero_lt_one.trans_le (light _ hm _ _ _ (lt_of_lt_of_le (by norm_num) hu)).ge

  · exact fun i _ hx => hi.trans ((seals i).on (hn.trans_le hx) _ mem_disc_self).ge

  · intro x hx
    obtain ⟨⟨a,e⟩,⟨ha,hr⟩,g⟩ := s.cover ((q.early hj ..).mp hx.1.2)
      ((front_pos _ c.x_pos q.scan).le.trans hx.1.1.1)
      (fun h => hx.2 (((q.past hj ..).mpr h).weaken q.prev.le))
    have h : a.rank = q.j := Fin.ext (Int.ofNat_inj.mp hr)
    have hm : a ∈ all b .full :=
      (mem_cells_inner (atCell h)).mpr ⟨ha,fun e => by cases e⟩
    refine ⟨(⟨a,Finset.mem_filter.mpr ⟨hm,h⟩⟩,e), ?_⟩
    intro y hy
    rw [disc_prod] at hy
    exact hi.trans (g _ (disc_anti (le_mul_of_one_le_left hb.le (by norm_num)) hy.2)).ge

  · refine ⟨1, ?_⟩
    intro x _ i j _ g
    obtain ⟨a,d⟩ := g x mem_disc_self
    obtain ⟨γ,u,h,h₀,h₁,h₂⟩ :=
      s.transit (useCell i) (useCell j) (hn.trans_le a) (hn.trans_le d)
    have gap : b.slip.year.B0 ≤ 1e5 * b.slip.year.B0 := by linarith only [hb]
    refine ⟨γ,u,h₀,h.lifts,h.lifts_speed,fun _ ht => h.hasDif _ (Set.Ioo_subset_Icc_self ht),?_,?_⟩
    · intro t ht y hy
      rw [disc_prod] at hy
      obtain ⟨r,t'⟩ := h₁ t ht _ (disc_anti gap hy.2)
      exact ⟨hi.trans r.ge,hi.trans t'.ge,speed _ (h.speed _ ht) y⟩
    · intro y hy
      rw [disc_prod] at hy
      refine q.stop_lamp c ((h₂ _ (disc_anti gap hy.2)).imp_right fun ha => ?_)
      have p := (q.past hj _ y).mpr ha 2 (by norm_num)
      rwa [map_ofNat] at p

end Gate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
