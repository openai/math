module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg.Pier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearGeometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Comparing to the wall slab

Final comparisons for lifting (ADS)
and completion of Shuttle. Size convention: multiply compact metric
variation by N, residual by 1/N³, on passage to short variables.

Compare on little affine charts (short coordinate size). Having
scaled and pulled to a common chart by affine maps, both the wall
model and the actual problem have the same raw jet recipes.

The price analysis needs to be uniform even though the short depth ζ
can be mildly large. We spend a tiny factor ("ticket") to absorb
potential losses; this also gives a common crude price normalization
on both problems within the chart calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Lab Ext Kin
open Echo.Rays (Dir)
open scoped Matrix FastAdd

-- Use assembly lists for internal theorems

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom]
variable [Tidy] [Solo] [Kiosk.Feedback]

variable [BoxTheory] [ArcTheory] [KmanTheory] [ElemTheory] [IntegrationTheory]
  [GenericTheory] [TimeTheory] [Channel.Theory] [ParcelTheory]
  [WidthTheory] [Kin.BridgeTheory] [Portal] [HearTheory] [PayloadTheory]
  [DetuneTheory] [LinearTheory] [SW.Theory]
variable [TorusTheory] [BraceTheory]

namespace Pier
open scoped KArith

variable {R : Radio} {T : BandSpec}

/-! ## Priced rooms -/

local notation "V" => KV 4

abbrev gain : ℝ := s 454
def ticket := mon trimCost

lemma ticket_price : ExactPrice trimCost ticket := .mon _
lemma cheap : Price 0 ticket := ticket_price.price.mono (by price [])
lemma tick : ticket ≠ 0 := ticket_price.ne_zero

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def onChart (x : V) (n c : K) (f : V → A) :=
  fun δ => c • f (x + n⁻¹ • δ)

lemma hol_affine (x : V) (n : K) (δ) : HolAt (fun y => x + n⁻¹ • y) δ :=
  (.const _ : HolAt (fun _ => x) δ).add ((HolAt.const _).smul HolAt.id)

lemma stop (x : V) (n c : K) (f : V → A) : onChart x n c f 0 = c • f x := by
  simp [onChart]

variable {x : V} {f : V → A}

lemma move {n δ} (h : HolAt f (x + n⁻¹ • δ)) (c i) :
    D i (onChart x n c f) δ = onChart x n (c * n⁻¹) (D i f) δ := by
  have a := hol_affine x n δ
  unfold onChart
  rw [D, (h.comp (f := fun y => x + n⁻¹ • y) a).difZ_const_smul,
      h.difZ_comp (f := fun y => x + n⁻¹ • y) a,
      (HolAt.const x).difZ_add ((HolAt.const _).smul HolAt.id), difZ_const,
      HolAt.id.difZ_const_smul, difZ_id, zero_add, h.difZ_dir_smul, smul_smul]
  rfl

lemma first (h : HolAt f x) (n c i) :
    D i (onChart x n c f) 0 = c • n⁻¹ • D i f x := by
  rw [move (by simpa), stop, mul_smul]

lemma second (h : HolAt f x) (n c i j) :
    D i (D j (onChart x n c f)) 0 = c • (n⁻¹) ^ 2 • D i (D j f) x := by
  have a := (hol_affine x n 0).contAtZ.tendsto.eventually
    (show HolAt f (x + n⁻¹ • 0) by simpa).eventually
  rw [D_congr (a.mono fun _ p => move p c j), first (D_hol h j), pow_two, mul_smul, mul_smul]

lemma raw_hol {n c : K} (a : n ≠ 0) (b : c ≠ 0)
    (h : Hol (onChart x n c f) (disc 0 0)) : HolAt f x := by
  have hc : HolAt (onChart x n c f) (n • (x - x)) := by
    rw [sub_self, smul_zero]; exact ⟨_, h⟩
  have hi : HolAt (fun y => n • (y - x)) x :=
    (HolAt.const _).smul (HolAt.id.sub (.const _))
  have e := (HolAt.const c⁻¹).smul (hc.comp (f := fun y => n • (y - x)) hi)
  simpa only [onChart, inv_smul_smul₀ b, inv_smul_smul₀ a, add_sub_cancel] using e

/-- Price agreement holomorphically, including price 0 on values themselves. -/
structure Blend (f g : V → A) : Prop where
  f_hol : Hol f (disc 0 0)
  g_hol : Hol g (disc 0 0)
  pair (δ) : δ ∈ disc 0 0 → PA gain (f δ) (g δ)

lemma Blend.dif {g} (h : Blend f g) (i) : Blend (D i f) (D i g) := by
  have a : Lens 0 0 0 f := ⟨h.f_hol, fun δ d => (h.pair δ d).left⟩
  have b : Lens 0 0 0 g := ⟨h.g_hol, fun δ d => (h.pair δ d).right⟩
  have c : Lens 0 gain 0 (f - g) := ⟨a.hol.sub b.hol, fun δ d => (h.pair δ d).diff⟩
  refine ⟨(a.D i).hol, (b.D i).hol, fun δ d => PA.mkRight (by price [])
    (((b.D i).bound δ d).mono (by simp)) ?_⟩
  have u : HolAt f δ := ⟨0, (disc_eq d).symm ▸ a.hol⟩
  have v : HolAt g δ := ⟨0, (disc_eq d).symm ▸ b.hol⟩
  rw [← D_sub u v i]
  exact ((c.D i).bound δ d).mono (by simp)

lemma Blend.zero {g} (h : Blend f g) : PA gain (f 0) (g 0) := h.pair _ mem_disc_self
end

/-- Local comparison data. Chart scaling n on coordinates;
q is the conversion factor for the field f. -/
structure Room where
  x : V
  z : V → K
  g : V → M
  f : V → M
  n : K
  q : K
  hn : n ≠ 0
  hq : q ≠ 0

open WAction

namespace Room
variable (r : Room)

def ZZ := onChart r.x r.n (ticket * r.n) r.z
def G := onChart r.x r.n 1 r.g
def F := onChart r.x r.n (ticket * r.q) r.f

def bulk := r.q • WAction.dS r.z (EE.Spot.vol r.g) r.g r.f r.x
def checkDiv := r.q • WAction.divB r.z r.g r.f r.x

structure Clear : Prop where
  hz : HolAt r.z r.x
  hg : HolAt r.g r.x
  hf : HolAt r.f r.x

lemma clear (z : Hol r.ZZ (disc 0 0)) (g : Hol r.G (disc 0 0)) (f : Hol r.F (disc 0 0)) :
    r.Clear :=
  ⟨raw_hol r.hn (mul_ne_zero tick r.hn) z, raw_hol r.hn one_ne_zero g,
    raw_hol r.hn (mul_ne_zero tick r.hq) f⟩

lemma base : r.G 0 = r.g r.x := by rw [G, stop, one_smul]

namespace Clear

variable {r} (h : r.Clear)
include h

lemma grad_chart : grad r.ZZ 0 = ticket • grad r.z r.x := by
  funext i
  rw [grad, ZZ, first h.hz, mul_smul, smul_inv_smul₀ r.hn]
  rfl

lemma hess_chart : hess r.ZZ 0 = (ticket * r.n⁻¹) • hess r.z r.x := by
  ext i j
  simp only [hess, ZZ, Matrix.smul_apply, Matrix.of_apply]
  rw [second h.hz, pow_two, mul_smul, mul_smul, smul_inv_smul₀ r.hn, mul_smul]

lemma zslope {m : V → M} (a : HolAt m r.x) (c i) :
    r.ZZ 0 • D i (onChart r.x r.n c m) 0 =
      (ticket * r.z r.x * c) • D i m r.x := by
  rw [ZZ, stop, smul_eq_mul, first a, smul_smul, smul_smul]
  congr 1
  field_simp [r.hn]

lemma div_calc :
    ticket ^ 2 • r.checkDiv =
      div (r.G 0) (r.G 0)⁻¹ (fun i => r.ZZ 0 • D i r.G 0) (grad r.ZZ 0)
        (r.F 0) (fun i => r.ZZ 0 • D i r.F 0) := by
  rw [checkDiv, smul_smul, pow_two, mul_assoc, div_scale _ h.hg h.hf,
      h.grad_chart, r.base]
  simp only [G, F, stop, h.zslope h.hg, h.zslope h.hf, mul_one]

lemma jet {m : V → M} (a : HolAt m r.x) (c : K) :
    stretch ticket (c • weighted r.z m r.x) =
      weighted r.ZZ (onChart r.x r.n c m) 0 := by
  have e : raw (onChart r.x r.n c m) 0 = c • stretch r.n⁻¹ (raw m r.x) :=
    Prod.ext (stop ..) (Prod.ext (funext (first a r.n c))
      (funext fun i => funext (second a r.n c i)))
  let v := (ticket * r.n)⁻¹
  have z : r.z r.x = v * r.ZZ 0 := by
    rw [ZZ, stop, smul_eq_mul]
    exact (inv_mul_cancel_left₀ (mul_ne_zero tick r.hn) _).symm
  have t : ticket * v = r.n⁻¹ := by rw [show v = _ from mul_inv _ _, mul_inv_cancel_left₀ tick]
  rw [weighted, z, (stretch_linear _).map_smul, stretch_weight,
      weighted, e, (Raw.weight_linear ..).map_smul, h.grad_chart, h.hess_chart, t,
      pow_two, mul_assoc, t]

end Clear
end Room

/-- Comparable after scaling in the comparison charts. -/
structure Compare (r m : Room) : Prop where
  z : Blend r.ZZ m.ZZ
  g : Blend r.G m.G
  f : Blend r.F m.F
  low : Low 0 (m.g m.x).det

namespace Compare
variable {r m : Room} (a : Compare r m)
include a

lemma left : r.Clear := r.clear a.z.f_hol a.g.f_hol a.f.f_hol
lemma right : m.Clear := m.clear a.z.g_hol a.g.g_hol a.f.g_hol

lemma checkDiv : Price (s 453) (r.checkDiv - m.checkDiv) := by
  have e : PA gain (ticket ^ 2 • r.checkDiv) (ticket ^ 2 • m.checkDiv) := by
    rw [a.left.div_calc, a.right.div_calc]
    have d := a.low
    rw [← m.base] at d
    exact a.g.zero.div (a.g.zero.inverse (by price []) d)
      (fun i => a.z.zero.smul (a.g.dif i).zero)
      (PA.vec fun i => (a.z.dif i).zero)
      a.f.zero (fun i => a.z.zero.smul (a.f.dif i).zero)
  have p := e.diff
  rw [← smul_sub] at p
  zprice [p, ticket_price]

lemma weight {f g : V → M} (hf : HolAt f r.x) (hg : HolAt g m.x) {c d}
    (e : Blend (onChart r.x r.n c f) (onChart m.x m.n d g)) :
    Near gain ticket (c • weighted r.z f r.x) (d • weighted m.z g m.x) := by
  rw [Near.guard, a.left.jet hf, a.right.jet hg]
  exact (PA.guard gain).weight (q := 0) a.z.zero
    (fun i => (a.z.dif i).zero) (fun i j => ((a.z.dif j).dif i).zero)
    ⟨e.zero.entry, fun i => (e.dif i).zero.entry,
      fun i j => ((e.dif j).dif i).zero.entry⟩

lemma bulk : Price (s 453) (r.bulk - m.bulk) := by
  have near : Near gain ticket (weighted r.z r.g r.x) (weighted m.z m.g m.x) := by
    simpa only [one_smul] using a.weight a.left.hg a.right.hg a.g
  have b := beside (by price []) near a.low
  have v := (b.bound cheap (a.weight a.left.hf a.right.hf a.f)).diff
  rw [(linear _).map_smul, (linear _).map_smul, mul_smul, mul_smul, ← smul_sub, ← smul_sub] at v
  unfold Room.bulk WAction.dS WAction.dT
  rw [scene_eq _ a.left.hg, scene_eq _ a.right.hg, wjet_def _ a.left.hf, wjet_def _ a.right.hf]
  zprice [v, ticket_price]

end Compare

/-! ## Geometry on the comparison chart -/

lemma dotcheap {x y : KV 3} {a b} (h : Price a x) (g : Price b y) :
    Price (a + b) (x ⬝ᵥ y) := Price.sum (fun i _ => (h.apply i).mul (g.apply i))

def deep (n : KS2) : V →ₗ[K] K where
  toFun := Slab.depth n
  map_add' x y := by simp [Slab.depth, ksp_add]; karith
  map_smul' x y := by simp [Slab.depth, ksp_smul]

lemma deep_high (n : KS2) {δ : V} (d : δ ∈ disc 0 0) :
    High 0 (deep n δ) := by
  have h : High 0 δ := by simpa [mem_disc] using d
  obtain ⟨q, a, b⟩ := h.ksp
  exact (dotcheap (KSph.exactPrice_val n).price b).neg.high (by simpa)

lemma kZ_change (u v : V) :
    kZ u - kZ v =
      -((1 + kZ u) * (1 + kZ v) * ((ksp u + ksp v) ⬝ᵥ (ksp u - ksp v)) / 2) := by
  simp only [kZ, KSph.factor, add_sub_cancel, add_dotProduct, dotProduct_sub]
  have q (x : KV 3) : 1 + x ⬝ᵥ x ≠ 0 := by
    rw [← krad_sq]
    zprice +sign []
  field_simp [q]
  rw [show space u = ksp u from rfl, show space v = ksp v from rfl]
  karith [dotProduct_comm (ksp u) (ksp v)]

namespace Window

variable (k : Window R T)

def v := Slab.point k.τ k.ζ k.n

lemma depth_v : Slab.depth k.n k.v = k.ζ := by
  rw [Slab.depth, v, Slab.point, ksp_ktx, dotProduct_smul, k.n.property]; simp

lemma radius' : ExactPrice 0 (rhoAt k.u) := k.radius

def y (δ : V) := k.u + T.N⁻¹ • δ

variable {δ : V} (d : δ ∈ disc 0 0)
include d

lemma small : High T.r (k.y δ - k.u) := by
  rw [y, add_sub_cancel_left]; zprice [pN T, d]

lemma t_small : High T.r (k.y δ 0 - k.t) :=
  high_pi_iff.mp (k.small d) 0

lemma y_zone :
    Zone (T.short .wall (angleAt (k.y δ))) := by
  apply k.here.near
  rw [mem_disc, ← k.depth, BandSpec.short, BandSpec.short, ← mul_sub,
      Pulse.depth, Pulse.depth, sub_sub_sub_cancel_left, ← k.angle]
  zprice [pN T, k.small d, val_angleAt_sub (k.y δ) k.u]

/-- Also move the actual short coordinates. -/
def hop (d : δ ∈ disc 0 0) : Window R T :=
  ⟨k.y δ 0, _, dirAt (k.y δ), k.θ, k.y_zone d, k.ht, k.hs⟩

lemma hop_u : (k.hop d).u = k.y δ := by
  simp only [hop, u, x, lat_short, pt_at]

lemma hop_time (a : k.shortTime) : (k.hop d).localTime := by
  have e : |k.y δ 0 - k.t| ≤ 1 := by zprice +sign [k.t_small d, k.ht.high]
  exact (abs_sub_le _ k.t _).trans ((add_le_add e a).trans (by karith))

omit d in
lemma space_near : Price (s 459) (ksp k.u - k.n.val) := by
  rw [u, pt, ksp_ktx, show _ • _ - _ = ((Pulse.rho k.x - 2) / 2) • k.n.val by
    rw [sub_div, div_self two_ne_zero, sub_smul, one_smul]]
  zprice [show Price _ (Pulse.rho k.x - 2) from k.here.radius' k.ht,
    KSph.exactPrice_val k.n, k.ht.high]

omit d in
lemma z_small : Price (s 459) (kZ k.u) := by
  zprice [k.limit, k.twin, pN T, k.ht.high]

lemma z_step : Price (s 459) (T.N * (kZ (k.y δ) - kZ k.u) - deep k.n δ) := by
  have p : Price 0 (ksp δ) := (show Price 0 δ by zprice [d]).ksp
  have e : ksp (k.y δ) - ksp k.u = T.N⁻¹ • ksp δ := by
    rw [y, ksp_add, ksp_smul, add_sub_cancel_left]
  let w := (1 + kZ (k.y δ)) * (1 + kZ k.u)
  have z := k.z_small
  have z' := k.hop_u d ▸ (k.hop d).z_small
  have zw : Price (s 459) (w - 1) := by
    rw [show w - 1 = kZ (k.y δ) + (1 + kZ (k.y δ)) * kZ k.u by dsimp [w]; karith]
    zprice [z, z']
  have n := dotcheap (KSph.exactPrice_val k.n).price p
  have a := dotcheap k.space_near p
  have b : Price (s 459) (ksp (k.y δ) - k.n.val) := by
    refine Price.sub_trans ?_ k.space_near
    rw [e]
    zprice [p, pN T, k.ht.high]
  have b' := dotcheap b p
  rw [kZ_change, e, dotProduct_smul, smul_eq_mul]
  change Price _ (T.N * (-(w * (_ * _) / _)) - -(k.n.val ⬝ᵥ ksp δ))
  rw [show _ - -(k.n.val ⬝ᵥ ksp δ) =
      - (w * ((ksp (k.y δ) - k.n.val) ⬝ᵥ ksp δ + (ksp k.u - k.n.val) ⬝ᵥ ksp δ)) / 2 -
        (w - 1) * (k.n.val ⬝ᵥ ksp δ) from ?_]
  · zprice [zw, a, b', n]
  · rw [add_dotProduct, sub_dotProduct, sub_dotProduct]
    field_simp [nz T]
    karith

omit d in
lemma go (δ : V) : Slab.depth k.n (k.v + δ) = k.ζ + deep k.n δ :=
  (map_add (deep k.n) k.v δ).trans (congrArg (· + deep k.n δ) k.depth_v)

lemma go_zone : Zone (Slab.depth k.n (k.v + δ)) := by
  rw [go]; exact k.here.near (by rw [mem_disc, add_sub_cancel_left]; exact deep_high k.n d)

lemma z_hop : Price (s 459) (T.N * kZ (k.y δ) - Slab.depth k.n (k.v + δ)) := by
  rw [go]
  convert (k.z_step d).sub k.twin using 1
  karith

lemma ζ_hop : Price (s 459) ((k.hop d).ζ - Slab.depth k.n (k.v + δ)) := by
  have z := (k.hop d).twin
  rw [k.hop_u d] at z
  exact z.sub_trans (k.z_hop d)

/-- Vary angular data by the hop. Pay four powers (plain width in
unit valuation, not relative to short radius). -/
lemma vary {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {v} {f : KS2 → A} (h : Hol f (kBall 4 k.n)) (p : ∀ n, Price v (f n)) :
    Price (v + T.r - 4) (f (k.hop d).n - f k.n) := by
  have b : Hol (fun u => f (dirAt u)) (disc 4 k.u) := by
    refine h.comp ((hol_dirAt 0).mono ?_) ?_
    · intro u hu; change ExactPrice 0 (rhoAt u)
      zprice [hu, val_rhoAt_sub u k.u, k.radius']
    · intro u hu
      rw [KSph.mem_kBall_iff, ← k.dir]
      zprice [hu, val_dirAt_sub u k.u, k.radius']
  have c := b.price_sub_disc (fun _ _ => p _) ((k.small d).mono (by price [k.ht.high]))
    mem_disc_self (k.small d).price
  rw [k.dir] at c; exact c

omit d in
lemma far : k.x ∈ far R.stage.P := by
  rw [mem_far]
  have d : Price (T.r - trimCost) (k.x - wallAngle) := k.here.dist T
  refine ⟨.inl ?_, .inr ?_⟩
  · zprice +sign [d, k.ht.high, wallAngle_pos, exactPrice_wallAngle, exact_burn]
  · zprice [d, k.ht.high]

variable [GlyphTheory]

omit d in
lemma cut_hol : Hol (cut R) (kBall 4 k.n) := by
  rw [show cut R = _ from funext (cut_event k.hs 0)]
  have a := (k.hs.glyph .plus).hol_far k.hs.good 0 .zero 0 _ far_wall k.n
  have pull : Hol (fun n => ((0 : K), (0 : Phase), wallAngle, n)) (kBall 4 k.n) :=
    (Hol.const 0).pair ((Hol.const 0).pair ((Hol.const wallAngle).pair Hol.id))
  have p := a.comp pull
    (fun _ n => ⟨mem_kBall, mem_kBall,
      mem_relBall.mpr (by
        change High _ ((wallAngle - wallAngle) / _)
        rw [sub_self, zero_div]
        exact .zero),
      kBall_anti (by price [k.hs.good.tier.2]) n⟩)
  exact p

lemma τ_hop : Price (s 459) ((k.hop d).τ - (k.v + δ) 0) := by
  have a := k.vary d (k.cut_hol.sub (.const _)) (small_cut k.hs)
  rw [sub_sub_sub_cancel_right] at a
  change Price _ (T.N * (k.y δ 0 - cut R (k.hop d).n) -
    (T.N * (k.t - cut R k.n) + δ 0))
  rw [y, Pi.add_apply, show k.u 0 = k.t from rfl, Pi.smul_apply, smul_eq_mul]
  convert (show Price (s 459) (-T.N * (cut R (k.hop d).n - cut R k.n)) by zprice [a, pN T]) using 1
  field_simp [nz T]
  karith

end Window

/-- Comparison of actual and short fields at the window centers. -/
structure Script (R : Radio) (T : BandSpec) (m : LabTen) (q : K) (f : Slab.Field) : Prop
    extends SetUp R T where
  parcel : Parcel R.stage T m
  close : Close R.stage T .wall f
  price (τ ζ n) (d : ζ ∈ Slab.half) : Price spend (f τ ζ n)
  read (k : Window R T) (a : k.localTime) :
    Price gain (q • k.lab m - k.slab f)

variable [GlyphTheory]

lemma lens_eta : Low 0 (keta 4).det := by
  have e : (keta 4).det ^ 2 = 1 := by rw [pow_two, ← Matrix.det_mul, keta_mul_self, Matrix.det_one]
  zprice [e]

namespace Window

variable (k : Window R T)
variable {m : LabTen} {q : K} {f : Slab.Field}

def outer (m : LabTen) (n : q ≠ 0) : Room where
  x := k.u
  z := kZ
  g := stamp R.stage.ν R.g k.θ
  f := stamp R.stage.ν m k.θ
  n := T.N
  q := q
  hn := nz T
  hq := n

def inner (f : Slab.Field) : Room where
  x := k.v
  z := Slab.depth k.n
  g _ := keta 4
  f := Slab.restrict k.n f
  n := 1
  q := 1
  hn := one_ne_zero
  hq := one_ne_zero

lemma stereo :
    Price gain (g k.x - keta 4) := by
  rw [show _ - keta 4 = diag 0 ((a k.x + 1) * K.cos k.x) from ?_]
  · refine price_diag .zero ?_
    have c := k.z_small; rw [k.z] at c
    zprice [price_a k.x, c]
  · rw [g, diag, keta, Matrix.diagonal_sub, diag]
    congr 1
    funext i
    cases i using Fin.cases <;> simp
    unfold a
    karith

lemma metric (B : SetUp R T) :
    PA gain (k.lab R.g) (keta 4) := by
  have m : Price gain (k.lab R.g - k.lab R.reg) := by
    have a := B.test.payload.light k.θ k.t k.x k.n k.far
    rw [Stage.stain, bodyR] at a
    change Price gain (R.stage.on R.g k.θ k.t k.x k.n - R.stage.on R.reg k.θ k.t k.x k.n)
    zprice [a, show ExactPrice 0 (Pulse.rho k.x) from k.here.radius k.ht]
  have n := B.test.payload.close k.θ k.t k.x k.n (B.hs.good.far_sub k.far)
  rw [bg _ _ k.sector] at n
  refine PA.mkRight (by price []) ?_
    (m.sub_trans ((n.mono (by price [])).sub_trans k.stereo))
  zprice [price_g k.x, k.stereo]

lemma cheap_rho : Low (T.r - R.stage.w) (rhoAt k.u) := by
  zprice [k.radius', k.ht.high, k.hs.good.width.2]

lemma regular (p : Parcel R.stage T m) :
    Hol (stamp R.stage.ν m k.θ) (disc T.r k.u) :=
  (p.hol_stamp k.hs k.ht k.θ _ k.sea le_rfl k.cheap_rho).comp
    (f := fun y : V => (k.θ, y))
    ((Hol.const k.θ).pair Hol.id) (fun _ hy => mem_kBall_prod.mpr ⟨mem_kBall, hy⟩)

lemma regularG (a : 0 ≤ k.ζ) (B : SetUp R T) :
    Hol (stamp R.stage.ν R.g k.θ) (disc T.r k.u) := by
  have le : 2 * R.range.k ≤ T.r := by change 2 * R.k ≤ _; price [B.ok.ceiling, k.ht.high]
  have p : Price (R.range.w - T.r) (rhoDisk k.u)⁻¹ := by
    change Price (R.stage.w - T.r) (rhoAt k.u)⁻¹
    zprice [k.cheap_rho]
  exact Broad.stamp_hol B.hs.rate (HearWork.germ B.test.valid B.test.full
    (HearWork.field_thru _ _ (HearWork.field_ftn.symm ▸ k.shell a)) le p _)

lemma chart {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {v : V → A} (p : Hol v (disc T.r k.u)) (c) :
    Hol (onChart k.u T.N c v) (disc 0 0) :=
  (Hol.const _).smul (p.comp (f := k.y)
    ((Hol.const _).add ((Hol.const _).smul Hol.id)) (fun _ d => k.small d))

end Window

lemma hol_deep (n) (u : V) :
    Hol (Slab.depth n) (disc 0 u) := Hol.id.linear (deep n)

lemma restricted {f} (a : Close R.stage T .wall f) (t : T.OK)
    (n) (u : V) (e : Slab.depth n u ∈ Slab.half) :
    Hol (Slab.restrict n f) (disc 0 u) := by
  refine (joint a t e (u 0) n).comp (f := fun v : V => (v 0, Slab.depth n v, n))
    (?_ : Hol _ (disc 0 u)) (fun v d => ⟨high_pi_iff.mp (mem_disc.mp d) 0, ?_, mem_kBall⟩)
  · exact (Hol.id.linear (LinearMap.proj 0 : V →ₗ[K] K)).pair ((hol_deep n u).pair (.const n))
  · change High _ (deep n v - deep n u)
    rw [← map_sub]
    exact deep_high _ (by zprice [d])

lemma unit_chart {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {v : V → A} {x} (p : Hol v (disc 0 x)) (c) :
    Hol (onChart x 1 c v) (disc 0 0) := by
  unfold onChart
  simp only [inv_one, one_smul]
  exact (Hol.const _).smul (p.comp ((Hol.const x).add Hol.id)
    (fun _ d => add_mem_disc (by zprice [d])))

namespace Window

variable (k : Window R T)
variable {m : LabTen} {q : K} {f : Slab.Field}

lemma geom (n : q ≠ 0) (a : 0 ≤ k.ζ) :
    Blend (k.outer m n).ZZ (k.inner f).ZZ := by
  refine ⟨k.chart ((lens_z (k.shell a)).hol.mono (disc_anti (r₀ k.ht))) _,
    unit_chart (hol_deep k.n k.v) _, fun δ d => ?_⟩
  change PA _ ((ticket * T.N) * kZ (k.y δ))
    ((ticket * 1) * Slab.depth k.n (k.v + (1 : K)⁻¹ • δ))
  rw [mul_one, inv_one, one_smul, mul_assoc]
  refine PA.mkRight (by price []) ?_ ?_
  · zprice [ticket_price, (k.go_zone d).bound]
  · rw [← mul_sub]
    zprice [ticket_price, k.z_hop d]

lemma bg (B : SetUp R T) (n : q ≠ 0) (a : 0 ≤ k.ζ) :
    Blend (k.outer m n).G (k.inner f).G := by
  refine ⟨k.chart (k.regularG a B) _, unit_chart (Hol.const _) _, fun δ d => ?_⟩
  change PA _ ((1 : K) • stamp R.stage.ν R.g k.θ (k.y δ)) ((1 : K) • keta 4)
  rw [one_smul, one_smul, ← k.hop_u d]
  exact (k.hop d).metric B

lemma restricted_hol (a : Close R.stage T .wall f) :
    Hol (Slab.restrict k.n f) (disc 0 k.v) :=
  restricted a k.ht _ _ (k.depth_v ▸ k.half)

variable (s : Script R T m q f)
include s

/-- Pay for angular variation and short-coordinate change. -/
lemma echo {δ} (d : δ ∈ disc 0 0) :
    Price gain ((k.hop d).slab f - Slab.restrict k.n f (k.v + δ)) := by
  let r := k.hop d
  let v := k.v + δ
  let y := Slab.depth k.n v
  have i :
      Price (spend + T.r - 4) (r.slab f - f r.τ r.ζ k.n) := by
    refine k.vary d (f := f r.τ r.ζ) ?_ (fun _ => s.price _ _ _ r.half)
    have h := joint s.close k.ht r.half r.τ k.n
    exact h.comp ((Hol.const r.τ).pair ((Hol.const r.ζ).pair Hol.id))
      fun _ e => ⟨mem_disc_self, mem_disc_self,
        kBall_anti (by change R.stage.P.p ≤ 4; price [k.hs.good.tier.2]) e⟩
  refine (i.mono (by price [k.ht.high])).sub_trans ?_
  change Price gain (_ - f (v 0) y k.n)
  have a := hol s.close (k.go_zone d).half (v 0) k.n
  have b : Hol (fun u => f u r.ζ k.n) (disc 0 (v 0)) :=
    ((s.close.string _ r.half k.n).band.hol _).mono (disc_anti (sub_nonpos.mpr k.ht.freq))
  have τ := k.τ_hop d
  have ζ := k.ζ_hop d
  exact ((b.price_sub_disc (fun _ _ => s.price _ _ _ r.half)
    (τ.high (by price [])) mem_disc_self τ).mono (by price [])).sub_trans
      ((a.price_sub_disc (fun _ e => s.price _ _ _ (half_near (k.go_zone d).half e))
        (ζ.high (by price [])) mem_disc_self ζ).mono (by price []))

lemma compare (n : q ≠ 0) (t : k.shortTime) (a : 0 ≤ k.ζ) :
    Compare (k.outer m n) (k.inner f) := by
  refine ⟨k.geom n a, k.bg s.toSetUp n a, ⟨k.chart (k.regular s.parcel) _,
    unit_chart (k.restricted_hol s.close) _, fun δ d => ?_⟩, lens_eta⟩
  change PA _ ((ticket * q) • stamp R.stage.ν m k.θ (k.y δ))
    ((ticket * 1) • Slab.restrict k.n f (k.v + (1 : K)⁻¹ • δ))
  rw [mul_one, inv_one, one_smul, mul_smul, ← k.hop_u d]
  refine PA.mkRight (by price []) ((ticket_price.price.smul (s.price _ _ _
    (k.go_zone d).half)).mono (by price [])) ?_
  rw [← smul_sub]
  exact (cheap.smul ((s.read _ (k.hop_time d t)).sub_trans (k.echo s d))).mono (by simp)

end Window

/-! ## Soundings -/

lemma bottom (τ ζ n) :
    Slab.depth n (Slab.point τ ζ n) = ζ := by
  rw [Slab.depth, Slab.point, ksp_ktx, dotProduct_smul, n.property]; simp

lemma slab_point_arc (τ n) : Arc (fun ζ => Slab.point τ ζ n) :=
  (Arc.const _).ktx (Arc.id.neg.smul (.const _))

lemma slab_point_disc {ζ} (d : ζ ∈ delta) (τ n) :
    Slab.point τ ζ n ∈ disc 0 (Slab.point τ 0 n) := by
  rw [Slab.point, Slab.point, mem_disc, ← ktx_sub, sub_self]
  exact High.ktx .zero (by zprice [d, KSph.exactPrice_val n])

variable {p : Burden} {f : Slab.Field}

def normal (n : KS2) : V :=
  (keta 4)⁻¹ *ᵥ fun i => deep n (dir i)

namespace Source
variable (c : Source R T p f) (B : SetUp R T)
include c B

lemma formula {τ ζ n} (h : ζ ∈ Slab.half) (i) :
    Slab.defect f τ ζ n i =
      (∑ j, ζ * D j (Slab.restrict n f) (Slab.point τ ζ n) j i) +
      EE.pair (keta 4) (f τ ζ n) * normal n i := by
  let x := Slab.point τ ζ n
  have e : HolAt (Slab.restrict n f) x :=
    ⟨_, restricted c.close B.ht _ _ (by rw [bottom]; exact h)⟩
  have dg (j) : D j (fun _ => keta 4) x = 0 := difZ_const ..
  have dz : grad (Slab.depth n) x = fun i => deep n (dir i) := by
    funext i
    exact (HolAt.id.difZ_linear (deep n) (dir i)).trans (by rw [difZ_id])
  have f0 : Slab.restrict n f x = f τ ζ n := by rw [Slab.restrict, bottom]; rfl
  have m : Slab.depth n x = ζ := bottom ..
  have t := div_scale (Slab.depth n) (HolAt.const (keta 4)) e 1 1
  simp only [one_mul, mul_one, one_smul, dg, smul_zero, dz, m, f0] at t
  rw [Slab.defect, t]
  simp [div, EE.divDen, EE.christ, normal, x]

lemma defect_arc (τ n) :
    Arc (fun ζ => Slab.defect f τ ζ n) := by
  have h := restricted c.close B.ht n (Slab.point τ 0 n)
    (by rw [bottom]; exact .inl le_rfl)
  have a (j) : Arc (fun ζ => D j (Slab.restrict n f) (Slab.point τ ζ n)) :=
    h.hol_difZ_const (.disc _ _) (dir j) (slab_point_arc τ n)
      (fun _ d => slab_point_disc d τ n)
  have b : Arc (fun ζ => EE.pair (keta 4) (f τ ζ n)) :=
    .sum (fun i _ => .sum (fun j _ => (Arc.const _).mul (arc c.close τ n i j)))
  intro i
  exact ((Arc.sum (fun j _ => Arc.id.mul (a j j i))).add
    (b.mul (Arc.const (normal n i)))).congr
      (fun _ d => (c.formula B (.inr d) i).symm)

lemma silent {τ ζ n} (d : ζ ∈ Slab.half)
    (l : ¬ (Zone ζ ∧ Price (-trimCost) τ)) :
    Slab.defect f τ ζ n = 0 := by
  have z : f τ ζ n = 0 := by by_contra v; exact l (active c.close B.ht d v)
  let x := Slab.point τ ζ n
  have e : Filter.EventuallyEq (nhdsZ x) (Slab.restrict n f) (fun _ => 0) := by
    refine ⟨0, fun y hy => ?_⟩
    have u : Slab.depth n y ∈ disc 0 ζ := by
      rw [mem_disc, ← bottom τ ζ n]
      change High _ (deep n y - deep n x)
      rw [← map_sub]; exact deep_high _ (by zprice [hy])
    have v : High 0 (y 0 - τ) := high_pi_iff.mp (mem_disc.mp hy) 0
    by_contra nz
    obtain ⟨h, j⟩ := active c.close B.ht (half_near d u)
      (show f (y 0) (Slab.depth n y) n ≠ 0 from nz)
    exact l ⟨h.near (by zprice [u]), by zprice [v, j]⟩
  have a (j) : D j (Slab.restrict n f) (Slab.point τ ζ n) = 0 :=
    (D_congr e j).trans (difZ_const ..)
  ext i
  simp [c.formula B d, z, a, EE.pair]

lemma writes : Script R T p.1 (T.N ^ 3)⁻¹ f where
  toSetUp := B
  parcel := c.box.parcel
  close := c.close
  price τ ζ n d := (c.bound B τ ζ n d).mono (by price [])
  read k a := by rw [c.read k a, sub_self]; exact .zero

lemma small (k : Window R T) (a : k.shortTime) (d : 0 ≤ k.ζ) :
    Price (paid + gem) ((1 + k.ζ) • Slab.defect f k.τ k.ζ k.n) := by
  have e : Price (s 453) ((T.N ^ 3)⁻¹ • k.lab (wardLab R p.1) - Slab.defect f k.τ k.ζ k.n) := by
    have t := (k.compare (c.writes B) (inv_ne_zero (pow_ne_zero _ (nz T))) a d).checkDiv
    simp only [Room.checkDiv, Window.outer, Window.inner, one_smul] at t
    rw [Window.lab, wardLab, Lab.divB, stamped₂, stamp_unstamp]
    exact t
  have i : Price (paid + gem) ((T.weight k.u / T.fee k.u) • k.lab (wardLab R p.1)) :=
    c.div _ _ (k.shell d)
  zprice [i, e, k.credit_eq, k.credit_span, pN T, k.weight, k.fee]

lemma need : Slab.Need R.P.p T paid f where
  toSheet := (c.profile B).sheet
  price := c.price B
  small τ ζ n d := by
    refine half_price (((Arc.const _).add .id).smul (c.defect_arc B τ n))
      (fun u a => ?_) ζ d
    by_cases v : Zone u ∧ Price (-trimCost) τ
    · obtain ⟨k, t, rfl, rfl, rfl, _⟩ := on_time B.hs B.ht v.2 v.1 n 0
      exact c.small B k t a
    · rw [c.silent B (.inl a) v, smul_zero]; exact .zero

end Source

lemma soundings : Soundings := fun B c => c.need B

/-! ## Returning the equation -/

lemma vol_eta : EE.Spot.vol (fun _ : V => keta 4) = 1 := by
  have e : |(keta 4).det| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, pow_two, ← Matrix.det_mul, keta_mul_self, Matrix.det_one, one_pow]
  funext x
  change K.sqrt |(keta 4).det| = 1
  rw [e, K.sqrt_one]

namespace Run

variable {h : Slab.Field} {X : K} (b : Run R T p f h X)

def field (R : Radio) (T : BandSpec) (h : Slab.Field) :=
  (boat R T h).1

def report (R : Radio) (T : BandSpec) (h : Slab.Field) :=
  reply R (field R T h)

include b

lemma box : Boxed R.stage T (R.bare (boat R T h)) :=
  b.service.boxed_bare (b.boxed b.toSetUp) b.fixed.tangent

lemma res :
    Lab.dS R.stage.ν R.g (field R T h) =
      fun θ u => kZ u ^ 4 • report R T h θ u :=
  (b.stock.res b.ht (b.boxed b.toSetUp).parcel.batch b.box.neat.smooth).1

lemma writes : Script R T (field R T h) T.N h where
  toSetUp := b.toSetUp
  parcel := (b.boxed b.toSetUp).parcel
  close := b.close
  price := b.price
  read k a := by
    rw [field, b.read b.toSetUp k a]
    exact (cox_close b.toSetUp (b.price _ _ _ k.half) k.n).mono (by price [])

lemma compare (k : Window R T) (a : k.shortTime) (d : 0 < k.ζ) :
    Price (s 453)
      ((T.N * kZ k.u) ^ 4 • (T.N ^ 3)⁻¹ • k.lab (report R T h) -
        k.ζ ^ 4 • k.slab (Slab.density h)) := by
  have e := (k.compare b.writes (nz T) a d.le).bulk
  have r := congrArg k.lab b.res
  rw [Window.lab, Lab.dS, stamped₂, stamp_unstamp] at r
  change _ = kZ k.u ^ 4 • k.lab (report R T h) at r
  simp only [Room.bulk, Window.outer, Window.inner, r, vol_eta, one_smul, smul_smul] at e
  rw [Window.slab, Slab.density, smul_inv_smul₀ (pow_ne_zero 4 d.ne'), smul_smul,
      show (T.N * kZ k.u) ^ 4 * (T.N ^ 3)⁻¹ = T.N * kZ k.u ^ 4 by field_simp [nz T]]
  exact e

/-- Residual price by direct comparison not too close to the wall. -/
lemma at_test (k : Window R T) (a : k.shortTime)
    (hζ : k.ζ ∈ Set.Ioc 0 (2 * X)) (lo : Low 1 k.ζ) :
    Price finish
      ((1 + k.ζ) ^ 2 • (T.N ^ 3)⁻¹ • (k.lab (report R T h) - k.lab p.1)) := by
  let m := k.slab (Slab.density h)
  let y := (T.N ^ 3)⁻¹ • k.lab (report R T h)
  have err : Price (paid + eps) ((1 + k.ζ) ^ 2 • (m - k.slab f)) :=
    b.error _ _ _ hζ
  have tar : Price paid (k.slab f) := b.target_price _ _ _ k.half
  have pm : Price paid m := by zprice [err, tar, k.credit_eq, k.credit_span]
  let z := T.N * kZ k.u
  have twin : Price (s 459) (k.ζ - z) := k.twin
  have delta : Price (s 453) (k.ζ ^ 4 • m - z ^ 4 • m) := by
    rw [← sub_smul, show k.ζ ^ 4 - z ^ 4 = (k.ζ - z) * (k.ζ + z) * (k.ζ ^ 2 + z ^ 2) by karith]
    zprice [k.limit, twin, pm]
  have c : Price (s 453) (z ^ 4 • (y - m)) := by
    rw [smul_sub]; exact (b.compare k a hζ.1).sub_trans delta
  have lo' : Low 1 z := by zprice [twin, lo]
  rw [smul_sub, b.target_read k (k.short_local a), smul_sub]
  rw [smul_sub] at err
  refine Price.sub_trans ?_ (err.mono (by price []))
  rw [← smul_sub]
  change Price _ (_ • (y - m))
  zprice [c, lo', k.credit_eq, k.credit_span]

lemma tip_arc {m : LabTen} (a : Parcel R.stage T m) (θ t n) :
    Arc (fun z => R.stage.on m θ t (lat T z) n) := by
  let k : Window R T := ⟨t, 0, n, θ, zone .zero, b.ht, b.hs⟩
  have h : Arc (lat T) := by
    unfold lat; simp only [div_eq_mul_inv]
    exact (Arc.const _).sub (Arc.id.mul (.const _))
  have r := hol_rho h (fun _ d => (zone d).sector b.ht)
  have u : Arc (fun z => pt t (lat T z) n) := by
    unfold pt; simp only [div_eq_mul_inv]
    exact (Arc.const _).ktx ((r.mul (.const _)).smul (.const _))
  refine k.regular a u (fun z d => ?_)
  change High _ (_ - pt t (lat T 0) n)
  rw [pt, pt, ← ktx_sub, sub_self, ← sub_smul, ← sub_div]
  have s : High T.r (lat T z - lat T 0) := by
    rw [lat, lat, sub_sub_sub_cancel_left, zero_div]
    zprice [d, pN T]
  exact High.ktx .zero (by
    zprice [s, val_rho_sub ((zone d).sector b.ht)
      ((zone (ζ := 0) .zero).sector b.ht), KSph.exactPrice_val n])

/-- Include even wall itself, using holomorphic depth test. -/
lemma hit (k : Window R T) (a : k.shortTime) (d : k.ζ ∈ Set.Icc 0 (2 * X)) :
    Price finish (T.weight k.u • (k.lab (report R T h) - k.lab p.1)) := by
  suffices e : Price finish
      ((1 + k.ζ) ^ 2 • (T.N ^ 3)⁻¹ • (k.lab (report R T h) - k.lab p.1)) by
    zprice [e, k.weight, pN T, k.credit_eq]
  by_cases v : Low 1 k.ζ
  · exact b.at_test k a ⟨lt_of_le_of_ne d.1 v.ne_zero.symm, d.2⟩ v
  have e : Arc (fun z =>
      (1 + z) ^ 2 • (T.N ^ 3)⁻¹ •
        (R.stage.on (report R T h) k.θ k.t (lat T z) k.n -
          R.stage.on p.1 k.θ k.t (lat T z) k.n)) :=
    (((Arc.const _).add .id).pow _).smul ((Arc.const _).smul
      ((b.tip_arc b.box.parcel k.θ k.t k.n).sub (b.tip_arc b.target.parcel k.θ k.t k.n)))
  refine test_pos e zero_lt_one ?_ k.ζ (by zprice [v])
  intro _ r l z hz zp
  exact b.at_test {k with ζ := z, here := zone (hz.price.high r)}
    a ⟨zp, by change z ≤ _; zprice +sign [hz, r, b.spool.one]⟩ (hz.low.mono l)

lemma gets (u) (hu : u ∈ shell gate 1) (l : range T .wall u ≤ 2 * X) :
    Gets R T finish u (boat R T h) p := by
  intro θ
  have c := main_iff.mpr hu
  obtain ⟨j, i, t⟩ := Gate.exists_turn _ (u 0 - wallAngle) K.pi_pos
  let φ := θ - u 0 • R.stage.ν
  let k : Window R T :=
    ⟨u 0 - K.pi * j, range T .wall u, dirAt u, R.stage.turnPhase φ j,
      ⟨.inl (c.short _ _), b.spool.near c l⟩, b.ht, b.hs⟩
  have a : k.shortTime := by
    change |u 0 - K.pi * j - wallAngle| ≤ 2
    rw [sub_right_comm]
    exact t.trans (by karith [pi_bounds])
  have x : k.x = angleAt u := lat_short ..
  have w : T.weight u = T.weight k.u := by
    change _ = T.weight (pt k.t k.x (dirAt u))
    calc
      _ = T.weight (pt (u 0) k.x (dirAt u)) := by rw [x, pt_at]
      _ = _ := rfl
  have shift {m} (v : Boxed R.stage T m) : m.1 θ u = k.lab m.1 := by
    have h := Stage.on_shift (S := R.stage) v.neat.smooth.toPerT v.neat.deck
      φ (u 0) (angleAt u) (dirAt u) (fun _ => c.shell ..) i
    rw [Stage.on, pt_at, stamp, show φ = _ from rfl, sub_add_cancel, ← x] at h
    exact h
  change Price _ (_ • ((R.bare _).1 θ u - _))
  rw [w, shift b.box, shift b.target]
  exact b.hit k a ⟨c.short T .wall, l⟩

end Run

theorem afloat : Afloat := fun b => b.gets

end Pier

/-! ## Shuttle assembly -/

variable [GlyphTheory] [Cal.ZoomTheory] [Collar.Theory] [CollarTheory]
  [TidyTheory] [Channel.Transfer] [Turbo] [WallTheory]

theorem makeShuttle : Shuttle :=
  of_post (fun b => b.harmony)
    (finalize center_solver (Pier.wall_solver Pier.ballast Pier.soundings Pier.afloat))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Pulse.Leg.makeShuttle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg
