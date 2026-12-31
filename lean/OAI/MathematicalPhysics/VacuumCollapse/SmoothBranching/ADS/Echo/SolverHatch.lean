module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverFan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverHelm

/-!
# Secular Einstein solutions via Cartan recovery

This finishes the construction of secular solutions to the linearized
equation with periodic source. The Cartan curvature-flux two-form has
a primitive: first on the slope, then (with correction) on the intercept.
We apply the radial lemma of WCart, integrating along rays near the wall.

Our construction has a useful property: if the slope solution metric
has zero Weyl curvature then this slope is actually zero (by our
choice of primitive).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab
open Matrix WCart Gauge Cal
open Hyp (M5)

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R] {F : Family X} {p : ℝ}

/-! ## Secular primitive of the curvature -/

namespace Hatch

open Ext.EE.Spot

def tick (i : Fin 4) : K := if i = 0 then 1 else 0

/-- Remainder to be solved after getting slope primitive v. -/
def left (f g : KV 4 → Form2 K) (v : KV 4 → Form1 K) (x : KV 4) : Form2 K :=
  of fun i j => intercept f g x i j - (tick i • v x j - tick j • v x i)

section
omit [Loom]
variable {s : Strip} {f g : KV 4 → Form2 K} {u v : KV 4 → Form1 K}

theorem eval2_slice (m n : Form2 K) (c : K) (w z : KV 4) :
    eval2 (m - c • n) w z = eval2 m w z - c • eval2 n w z := by
  simp only [eval2, Matrix.sub_apply, Matrix.smul_apply, smul_sub, smul_comm _ c,
    Finset.sum_sub_distrib, Finset.smul_sum]

variable [ZoomTheory]

theorem left_closed (a : Closed₂ f) (b : Closed₂ g) (c : Primitive₂ s g v)
    (hf : ∀ x ∈ kTube, nice2 f x) (hg : ∀ x ∈ kTube, nice2 g x)
    (hv : ∀ x ∈ kTube, nice1 v x) :
    Closed₂ (left f g v) where
  skew x hx := by
    obtain ⟨f₁,f₂⟩ := a.skew x hx
    obtain ⟨g₁,g₂⟩ := b.skew x hx
    constructor <;> intro i j <;>
      simp only [left, intercept, of_apply, Matrix.sub_apply, Matrix.smul_apply]
    · rw [Skew, transpose_sub, transpose_sub, transpose_sub, transpose_smul,
        transpose_smul, transpose_smul, f₁, g₁, c.skew x hx, c.skew x hx,
        smul_neg, smul_neg, smul_neg]; abel
    · rw [f₂ i j, g₂ i j, smul_neg]; abel
  wall x hx w z hw hz := by
    have e : left f g v x = f x - x 0 • g x := by
      ext; simp [left, intercept, c.wall x hx]
    rw [e, eval2_slice, a.wall x hx w z hw hz, b.wall x hx w z hw hz, smul_zero, sub_self]
  closed x hx i j k := by
    specialize hf x hx; specialize hg x hx; specialize hv x hx
    let d (u : KV 4 → Form2 K) i j k := d0 (fun y => u y j k) x i
    let l i j := d0 (fun y => v y j) x i
    have e i j k : d (left f g v) i j k =
        d f i j k - (tick i • (l j k - l k j) + x 0 • d g i j k) -
          (tick j • l i k - tick k • l i j) := by
      have ng := (hg j k).smul (nice_proj 0)
      have n i j := (hv j).smul (nice_const (tick i))
      simp only [d, d0, left, intercept, of_apply, Matrix.sub_apply, Matrix.smul_apply]
      rw [dm_sub ((hf j k).sub ng) ((n j k).sub (n k j)), dm_sub (hf j k) ng, dm_sub (n j k) (n k j),
        dm_const_smul _ (hv k), dm_const_smul _ (hv j), Pi.sub_apply, Pi.sub_apply,
        dm_smul (nice_proj _) (hg j k), D_proj, ← c.eqn x hx]
      rfl
    change d _ i j k + d _ j k i + d _ k i j = 0
    rw [e, e, e]
    suffices (d f i j k + d f j k i + d f k i j) -
        x 0 • (d g i j k + d g j k i + d g k i j) = 0 by
      refine Eq.trans ?_ this
      simp only [smul_add, smul_sub]
      abel
    unfold d
    rw [a.closed x hx, b.closed x hx, smul_zero, sub_self]

theorem left_primitive (a : Primitive₂ s (left f g v) u) (b : Primitive₂ s g v)
    (hu : ∀ x ∈ kTube, nice1 u x) (hv : ∀ x ∈ kTube, nice1 v x) :
    Primitive₂ s f (growth u v) where
  skew x hx i := by
    rw [Skew, growth, Pi.add_apply, Pi.smul_apply, transpose_add, transpose_smul,
      a.skew x hx, b.skew x hx, smul_neg, neg_add]
  wall x hx := by rw [growth, a.wall x hx, b.wall x hx, smul_zero, add_zero]
  radial x hx h := by
    have e := a.radial x hx h; have l := b.radial x hx h
    unfold Radial eval1 at e l ⊢
    simp only [growth, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm _ (x 0),
      Finset.sum_add_distrib, ← Finset.smul_sum, e, l, smul_zero, add_zero]
  eqn x hx := by
    specialize hu x hx; specialize hv x hx
    ext i j : 1
    calc
      _ = d1 u x i j + x 0 • d1 v x i j + (tick i • v x j - tick j • v x i) := by
        simp only [d1, d0, growth, of_apply, Pi.add_apply, Pi.smul_apply]
        rw [dm_add (hu j) ((hv j).smul (nice_proj _)),
          dm_add (hu i) ((hv i).smul (nice_proj _)), Pi.add_apply, Pi.add_apply,
          dm_smul (nice_proj _) (hv j), dm_smul (nice_proj _) (hv i), D_proj, D_proj, smul_sub]
        unfold tick; abel
      _ = _ := by
        rw [a.eqn x hx, b.eqn x hx, left, of_apply, intercept, Matrix.sub_apply, Matrix.smul_apply]
        abel

end

variable [GaugeTheory]

def nest (s : Strip) (f g : KV 4 → Form2 K) : KV 4 → Form1 K :=
  growth (gauge₂ s (left f g (gauge₂ s g))) (gauge₂ s g)

theorem nest_works [PhasePaletteTheory] [ZoomTheory]
    {f g : X → TField (Form2 K)} (d : F.Valid) (h : F.Secular p f g)
    (i : ∀ a ∈ F.dom, ∀ θ, Closed₂ (f a θ)) (j : ∀ a ∈ F.dom, ∀ θ, Closed₂ (g a θ)) :
    F.Secular (p - 2000 * F.k) (fun a θ => nest (F.strip a) (f a θ) (g a θ))
      (fun a θ => gauge₂ (F.strip a) (g a θ)) ∧
    ∀ a ∈ F.dom, ∀ θ,
      Primitive₂ (F.strip a) (f a θ) (nest (F.strip a) (f a θ) (g a θ)) ∧
      Primitive₂ (F.strip a) (g a θ) (gauge₂ (F.strip a) (g a θ)) := by
  obtain ⟨b, e⟩ := gauge₂_works d h.slope j
  have k := echo_cost d.lower
  have t l : Price 0 (tick l) := by unfold tick; split; exact Price.one; exact Price.zero
  have m : F.Bulk (p - 1000 * F.k)
      (fun a θ => left (f a θ) (g a θ) (gauge₂ (F.strip a) (g a θ))) :=
    .matrix fun l r => ((h.start.entry l r).mono (by linarith only [k])).sub
      (((Family.Bulk.const d (t l)).lsmul (b.apply r) d).sub
        ((Family.Bulk.const d (t r)).lsmul (b.apply l) d))
  have n a ha θ x hx l := niceM_zoom.mpr ((b.apply l).hol (a := a) ha θ (x := x) hx)
  obtain ⟨c, s⟩ := gauge₂_works d m (fun a ha θ => left_closed
    (i a ha θ) (j a ha θ) (e a ha θ)
    (fun _ hx l r => niceM_zoom.mpr ((h.entry l r).hol ha θ hx))
    (fun _ hx l r => niceM_zoom.mpr ((h.slope.entry l r).hol ha θ hx))
    (n a ha θ))
  rw [show p - 2000 * F.k = p - 1000 * F.k - 1000 * F.k by ring]
  exact ⟨c.growth (b.mono (by linarith only [k])), fun a ha θ =>
    ⟨left_primitive (s a ha θ) (e a ha θ)
      (fun _ hx l => niceM_zoom.mpr ((c.apply l).hol ha θ hx)) (n a ha θ), e a ha θ⟩⟩

end Hatch

/-! ## Cartan estimates -/

namespace Family

open Collar (M4)

variable [PhasePaletteTheory] [PaletteTheory] [KmanTheory] [ElemTheory]

theorem Valid.ambientN (d : F.Valid) :
    F.Bulk 0 (fun _ _ x => Hyp.eta *ᵥ Hyp.n x) :=
  d.eta.mulVec d.n d

theorem Valid.ambientU (d : F.Valid) :
    F.Bulk 0 (fun _ _ x => (Hyp.eta : M5 K) * Hyp.dn x * (FG.base K x)⁻¹) :=
  (d.eta.lmat d.dn d).lmat d.base_inv d

namespace Secular

theorem pitch {u v : X → TField (M5 K)} (h : F.Secular p u v) (d : F.Valid) :
    F.Secular p (fun a θ x => WCart.pitch x (u a θ x)) (fun a θ x => WCart.pitch x (v a θ x)) :=
  d.dn.tr.lmv (h.rmv d.n d) d

theorem seed {u v : X → TField (Form1 K)} (h : F.Secular p u v) (d : F.Valid) :
    F.Secular p (fun a θ => WCart.seed (u a θ)) (fun a θ => WCart.seed (v a θ)) :=
  matrix fun i j => (((h.apply i).pitch d).apply j).add (((h.apply j).pitch d).apply i)

variable {f g : X → LabTen}

omit [PaletteTheory] [KmanTheory] [ElemTheory] in
theorem sandwich {u v : X → TField (Matrix (Fin 5) (Fin 4) K)} (h : F.Secular p f g)
    (m : F.Bulk 0 v) (n : F.Bulk 0 u) (d : F.Valid) :
    F.Secular p (fun a θ x => v a θ x * f a θ x * (u a θ x)ᵀ)
      (fun a θ x => v a θ x * g a θ x * (u a θ x)ᵀ) :=
  matrix fun i j => sum (s := Finset.univ) fun k _ =>
    (sum (s := Finset.univ) (fun l _ => (m.entry i l).lm (h.entry l k) d)).rm (n.entry j k) d

theorem push (h : F.Secular p f g) (d : F.Valid) :
    F.Secular p (fun a θ x => WCart.push x (f a θ x)) (fun a θ x => WCart.push x (g a θ x)) := by
  have u := d.ambientU
  have v := ((d.z.scale d (small_ratio (by norm_num : (1 : K) ≤ 2))).lsmul u d).sub
    (d.ambientN.louter d.vsharp d)
  have b := h.sandwich v u d
  exact b.sub b.transp

variable {u v : X → TField (R4 K)}

theorem flux (h : F.Secular p f g) (w : F.Secular p u v) (d : F.Valid) :
    F.Secular p (fun a θ => WCart.flux (f a θ) (u a θ))
      (fun a θ => WCart.flux (g a θ) (v a θ)) := by
  have s : F.Secular p (fun a θ x => sch x (f a θ x)) (fun a θ x => sch x (g a θ x)) := by
    simp only [sch, div_eq_mul_inv]
    exact (d.halves.ls h d).sub (((sum fun i _ => sum fun j _ =>
      (d.base_inv.entry i j).lm (h.entry i j) d).rm
      (Bulk.const d (small_ratio (by norm_num))) d).rs d.base d)
  have t i j k l := (d.base.entry i k).lm (s.entry j l) d
  let A := d.coframe.entry
  refine matrix fun k l => push (.matrix fun i j => add ?_
    (d.z.ls ((((t i j k l).sub (t j i k l)).sub (t i j l k)).add (t j i l k)) d)) d
  simp only [WCart.disk, WCart.pull, Matrix.map_apply, Algebra.algebraMap_self, RingHom.id_apply]
  exact sum fun a _ => sum fun b _ => sum fun c _ => sum fun e _ =>
    ((((A a i).lmul (A b j) d).lmul (A c k) d).lmul (A e l) d).lm
      ((((w.apply a).apply b).apply c).apply e) d

end Secular
end Family

namespace Family.Secular

variable [PhasePaletteTheory] {a : X}

theorem weyl {u v : X → TField (R4 K)} (h : F.Secular p u v) (ha : a ∈ F.dom) (θ)
    (e : ∀ x ∈ kTube, IsW (u a θ x)) (x) (hx : x ∈ kTube) :
    IsW (v a θ x) := by
  have r i j k l := (((h.apply i).apply j).apply k).apply l
  constructor
  · exact fun i j k l => eq_neg_of_add_eq_zero_left
      (((r i j k l).add (r j i k l)).fixed_slope ha θ x hx (fun y hy => by
        rw [(e y hy).skew₁, neg_add_cancel]))
  · exact fun i j k l => eq_neg_of_add_eq_zero_left
      (((r i j k l).add (r i j l k)).fixed_slope ha θ x hx (fun y hy => by
        rw [(e y hy).skew₂, neg_add_cancel]))
  · exact fun i j k l => sub_eq_zero.mp
      (((r i j k l).sub (r k l i j)).fixed_slope ha θ x hx
        (fun y hy => sub_eq_zero.mpr ((e y hy).swap ..)))
  · exact fun i j k l => (((r i j k l).add (r i k l j)).add (r i l j k)).fixed_slope
      ha θ x hx (fun y hy => (e y hy).cyclic ..)
  · exact fun j l => ((r 0 j 0 l).neg.add (sum fun (i : Fin 3) _ => r i.succ j i.succ l)).fixed_slope
      ha θ x hx (fun y hy => (e y hy).trace ..)

variable {u v : X → TField (Form2 K)}

theorem closed [PaletteTheory] [ArcTheory] (h : F.Secular p u v) (d : F.Valid)
    (ha : a ∈ F.dom) (θ) (e : ∀ x ∈ kTube, Closed (u a θ) x) (x) (hx : x ∈ kTube) :
    Closed (v a θ) x := by
  intro i j k
  ext b c
  have r i j k := ((h.entry j k).entry b c).D d i
  exact (((r i j k).add (r j k i)).add (r k i j)).fixed_slope ha θ x hx (fun y hy =>
    congrArg (fun m => m b c) (e y hy i j k))

omit [PhasePaletteTheory] in
theorem trace (h : F.Secular p u v) (ha : a ∈ F.dom) (θ)
    (e : ∀ x, kZ x = 0 → TraceZero (Collar.tail x) (u a θ x))
    (x) (hx : kZ x = 0) :
    TraceZero (Collar.tail x) (v a θ x) := by
  let y := ktx (x 0 + 2 * K.pi) (space x)
  have t : Collar.tail y = Collar.tail x := Collar.tail_put ..
  have hy : kZ y = 0 := by change Collar.factor (Collar.tail y) - 1 = _; rw [t]; exact hx
  have b := e y hy
  rw [t] at b
  intro l r hl hr
  have z := Hatch.eval2_slice (u a θ y) (v a θ x) (2*K.pi) l r
  rw [b l r hl hr, h.step ha θ ((kTube_iff _).mpr hx.ge),
    add_sub_cancel_right, e x hx l r hl hr] at z
  exact (smul_eq_zero.mp (sub_eq_zero.mp z.symm).symm).resolve_left (mul_ne_zero (by norm_num) K.pi_pos.ne')

end Family.Secular

/-! ## Radial argument -/

open Filter Set

namespace Hatch
open Collar

def ray (t : K) (w : KV 3) (r : K) := put t (r • w)

structure Path (s : Strip) (t : K) (w : KV 3) (r : K) : Prop where
  unit : w ⬝ᵥ w = 1
  pos : 0 < r
  le : r ≤ 1
  collar : s.Collar (ray t w r)

namespace Path

variable {P : Plan} {k : ℝ} {t r : K} {w : KV 3}

theorem get (j : P.Valid k) {x} (hx : x ∈ kTube) (hc : P.s.Collar x) :
    ∃ t w r, Path P.s t w r ∧ ray t w r = x := by
  let v := tail x
  have nv : v ≠ 0 := by
    intro h
    have e := j.strip.fringe_axis (x 0)
    rw [← h, show ktx (x 0) v = x from put_tail _, hc.fringe_eq_one] at e
    exact one_ne_zero e
  let r := krad v
  have hsq : r^2 = v ⬝ᵥ v := krad_sq _
  have hr := (krad_nonneg v).lt_of_ne' (show r ≠ 0 from fun h =>
    nv (dotProduct_self_eq_zero.mp (by rw [← hsq, h, sq, mul_zero])))
  have e : ray (x 0) (r⁻¹ • v) r = x := by
    rw [ray, smul_inv_smul₀ hr.ne']; exact put_tail _
  refine ⟨_, _, _, ⟨?_, hr, ?_, by rwa [e]⟩, e⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_smul, ← sq, inv_pow, ← hsq]
    exact inv_mul_cancel₀ (pow_ne_zero _ hr.ne')
  · change r ≤ 1
    have : r^2 ≤ 1 := hsq.trans_le hx
    nlinarith only [this]

variable (h : Path P.s t w r)
include h

theorem z_eq (b) : kZ (ray t w b) = 2 / (1+b*b) - 1 := by
  change Collar.factor (tail (ray t w b)) - 1 = _
  rw [ray, tail_put, Collar.factor, smul_dotProduct, dotProduct_smul, h.unit,
    smul_eq_mul, smul_eq_mul, mul_one]

theorem maps : MapsTo (ray t w) (Icc r 1) kTube := by
  intro b hb
  have bp := h.pos.trans_le hb.1
  rw [kTube_iff, h.z_eq, sub_nonneg, le_div_iff₀ (by positivity)]
  linarith only [mul_self_le_mul_self bp.le hb.2]

theorem interior [KmanTheory] [ZoomTheory] [Collar.Theory] (j : P.Valid k)
    {b} (hb : b ∈ Ioo r 1) :
    ∀ᶠ y in hood (ray t w b), y ∈ kTube ∧ P.s.Collar y := by
  have bp := h.pos.trans hb.1
  have hp : 0 < kZ (ray t w b) := by
    rw [h.z_eq, sub_pos, lt_div_iff₀ (by positivity)]
    linarith only [mul_self_lt_mul_self bp.le hb.2]
  have hc : P.s.Collar (ray t w b) := by
    obtain ⟨q, u, v⟩ := h.collar
    refine ⟨_, u, v.of_le (div_nonneg hp.le (j.strip.pos _).le)
      (div_le_div_of_nonneg_right ?_ (j.strip.pos _).le)⟩
    have := h.pos
    rw [h.z_eq, h.z_eq, sub_le_sub_iff_right]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by gcongr; exact hb.1.le; exact hb.1.le)
  refine Eventually.and ?_ (j.collar_near ((kTube_iff _).mpr hp.le) hc)
  rw [← FG.side_of_pos hp]
  exact Fan.in_tube

theorem wall : kZ (ray t w 1) = 0 := by rw [h.z_eq]; norm_num

theorem vanishes [KmanTheory] [ZoomTheory] [Collar.Theory] [IntegrationTheory] [ArcTheory]
    (j : P.Valid k) {f : K → K} (s : SmoothZ f (Icc r 1)) (e : f 1 = 0)
    (d : ∀ b, 0 < b → b < 1 → (∀ᶠ y in hood (ray t w b), y ∈ kTube ∧ P.s.Collar y) →
      dot f b = 0) :
    f r = 0 := by
  rw [← e]
  symm
  apply eq_of_hasDifZ_zero
  · rw [uIcc_of_le h.le]; exact s.liftsOn
  · rw [uIoo_of_le h.le]
    intro b hb
    rw [← d b (h.pos.trans hb.1) hb.2 (h.interior j hb), dot_zoom]
    obtain ⟨_, g⟩ := s
    exact HolAt.hasDifZ ⟨_, g.hol _ ⟨hb.1.le,hb.2.le⟩⟩ _

end Path

omit [Loom] in
theorem smooth_ray (t w) {s : Set K} : SmoothZ (ray t w) s := by
  apply SmoothZ.pi
  intro i
  cases i using Fin.cases
  · exact SmoothZ.const _
  · simp only [ray, put_succ]
    exact SmoothZ.id'.smul (SmoothZ.const _)

omit [Loom] in
theorem smooth_hol {A T : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A T] {u : KV 4 → A} (h : SmoothZ u kTube) {x} (hx : x ∈ kTube) :
    HolAt u x := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.hol x hx⟩

variable [KmanTheory] [ZoomTheory] [Hyp.ZoomAPI] [FluxTheory]
variable [Collar.Theory] [GenericTheory] [IntegrationTheory] [ArcTheory]

theorem radial {P : Plan} {k} (j : P.Valid k) (n : SmoothZ Hyp.n kTube)
    {f v} (e : Primitive₂ P.s f v) (s : SmoothZ v kTube)
    (g : ∀ x ∈ kTube, Horizontal x (f x)) (x) (hx : x ∈ kTube) (hc : P.s.Collar x) :
    FG.RadialVar (seed v) x := by
  obtain ⟨t,w,r,h,rfl⟩ := Path.get j hx hc
  apply seed_radial h.pos h.unit (e.radial _ hx hc)
  intro u
  apply h.vanishes j
  · have m := KModel.compactZ_Icc r 1
    have a := s.comp (smooth_ray t w) m h.maps
    have b := n.comp (smooth_ray t w) m h.maps
    have d : SmoothZ (fun p => eval1 (v (ray t w p)) (ray (u 0) (tail u) p)) (Icc r 1) :=
      SmoothZ.sum fun i _ => ((smooth_ray _ _).apply i).smul (a.apply i)
    unfold skewConst
    simp only [mulVec, dotProduct, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact SmoothZ.sum fun i _ => (SmoothZ.const _).mul
      (SmoothZ.sum fun l _ => (d.entry i l).mul (b.apply l))
  · rw [skewConst]
    rw [← ray, e.wall _ h.wall]; simp [eval1]
  · intro b bp bl hb
    have hy := (hood_self hb).1
    exact skewConst_deriv bp bl h.unit
      (fun i => niceM_zoom.mpr ((smooth_hol s hy).apply i)) (e.skew _ hy)
      (by rw [← ray, e.eqn _ hy]; exact g _ hy)
      (hb.mono fun y hy => e.radial y hy.1 hy.2) u

end Hatch

/-! ## Hatch -/

open FG

/-- The linearized solution conditions we want for our seed metrics. -/
structure Seeded (s : Strip) (f h : Disk K K) : Prop where
  symm : ∀ x ∈ kTube, (h x).IsSymm
  radial : ∀ x ∈ kTube, s.Collar x → RadialVar h x
  wall : ∀ x, kZ x = 0 → h x = 0
  forced : ∀ x ∈ kTube, lin h x = kZ x ^ 4 • f x

def FlatSeed (h : Disk K K) : Prop :=
  ∀ x, 0 < kZ x → curvature h x = 0

namespace Hatch

variable [ZoomTheory] [Hyp.ZoomAPI] [FluxTheory]

omit [Loom] in
theorem closed {H W} (e : Fan.Feathers H W) : Closed₂ (flux H W) :=
  ⟨fun x hx => (fluxAt_valid x _ (e.weyl x hx)).1, e.closed, e.trace⟩

variable [KmanTheory] [Collar.Theory] [GenericTheory] [IntegrationTheory] [ArcTheory] [FG.Theory]

theorem birth {P : Plan} {k} (j : P.Valid k) (n : SmoothZ Hyp.n kTube)
    {f W v} (e : Primitive₂ P.s (flux (asTensor f) W) v)
    (sv : SmoothZ v kTube) (sf : SmoothZ (asTensor f) kTube) (sw : SmoothZ W kTube)
    (i : ∀ x ∈ kTube, (f x).IsSymm) (w : Fan.Feathers (asTensor f) W) :
    Seeded P.s f (seed v) ∧
    ∀ x ∈ kTube, curvature (seed v) x = kZ x • WCart.disk x (W x) := by
  have hs x hx : SymSide (asTensor f) x :=
    ⟨niceM_zoom.mpr (smooth_hol sf hx), Fan.in_tube.mono fun y hy =>
      (Ext.EE.raise_isSymm (metric_bg y).isMetric.isSymm (i y hy)).smul _⟩
  have law x hx := seed_solves (a := v) ((kTube_iff x).mp hx)
    (fun l => niceM_zoom.mpr ((smooth_hol sv hx).apply l)) (hs x hx)
    (W := W) (fun l b c d => ((((smooth_hol sw hx).apply l).apply b).apply c).apply d)
    (Fan.in_tube.mono e.skew) (Fan.in_tube.mono w.weyl) (Fan.in_tube.mono e.eqn)
  refine ⟨⟨fun x _ => seed_symm v x, radial j n e sv
      (fun x hx => (fluxAt_valid x _ (w.weyl x hx)).2.1),
      fun x hx => by rw [seed, e.wall x hx, seedAt_zero],
      fun x hx => lin_forcing (seed_symm v x) (law x hx).1⟩,
    fun x hx => (law x hx).2⟩

end Hatch

omit [Loom] in
theorem FlatSeed.weyl [ZoomTheory] [Hyp.ZoomAPI] [Hyp.API] [Collar.Theory]
    {h} (e : FlatSeed h) {W : KV 4 → R4 K} (n : ∀ x ∈ kTube, niceR W x)
    (g : ∀ x ∈ kTube, curvature h x = kZ x • WCart.disk x (W x)) :
    EqOn W 0 kTube := by
  have v x (hp : 0 < kZ x) : W x = 0 := by
    have d := (smul_eq_zero.mp ((g x ((kTube_iff _).mpr hp.le)).symm.trans (e x hp))).resolve_left
      hp.ne'
    rw [← frameR_disk x (W x), d, frameR, pull_zero]
  intro x hx
  funext i j k l
  exact side_eq (n x hx i j k l) (nice_const 0) ((kTube_iff x).mp hx)
    (side_pos.mono (fun y hy => by dsimp only; rw [v y hy]; rfl))

structure Hatched (s : Strip) (f u v : Disk K K) : Prop where
  seeded : Seeded s f u
  homogeneous : Seeded s 0 v
  selected : FlatSeed v → v = 0

set_option genSizeOf false in
set_option genInjectivity false in
class HatchTheory where
  hatch : Strip → Disk K K → Disk K K
  wing : Strip → Disk K K → Disk K K
  hatches {X R : Type} [Reps X R] {F : Family X} {p} {f : X → LabTen} :
    F.Valid → F.Bulk p f → (∀ a ∈ F.dom, ∀ θ, Licensed (f a θ)) →
    F.Secular (p - 3008 * F.k) (fun a θ => hatch (F.strip a) (f a θ))
      (fun a θ => wing (F.strip a) (f a θ)) ∧
    ∀ a ∈ F.dom, ∀ θ, Hatched (F.strip a) (f a θ)
      (hatch (F.strip a) (f a θ)) (wing (F.strip a) (f a θ))

export HatchTheory (hatch wing hatches)

namespace Hatch

open Family Fan

variable [GaugeTheory]

theorem selected [ZoomTheory] [Hyp.ZoomAPI] [Hyp.API] [Collar.Theory]
    {s : Strip} {W} (n : SmoothZ W kTube) :
    let h := seed (gauge₂ s (flux (asTensor 0) W))
    (∀ x ∈ kTube, curvature h x = kZ x • WCart.disk x (W x)) →
    FlatSeed h → h = 0 := by
  dsimp only
  intro g e
  have w := e.weyl (fun _ hx i j k l => ((((smooth_hol n hx).apply i).apply j).apply k).apply l) g
  have b : EqOn (flux (asTensor 0) W) 0 kTube := by
    intro x hx
    rw [flux, asTensor_zero, w hx]
    exact fluxAt_zero x
  rw [gauge₂_congr s b, gauge₂_zero]
  funext x
  exact seedAt_zero x

end Hatch

open Hatch Family Fan

@[instance_reducible] def makeHatch [KmanTheory] [ZoomTheory] [Collar.Theory]
    [FG.Theory] [WAction.Theory] [GenericTheory] [IntegrationTheory]
    [Hyp.API] [Hyp.ZoomAPI] [FluxTheory] [ArcTheory] [ElemTheory] [DiracTheory]
    [WeldTheory] [PhasePaletteTheory] [PaletteTheory] [ScalarTheory]
    [GaugeTheory] [TractorTheory] : HatchTheory where
  hatch s f := seed (nest s (flux (asTensor f) (feathers s f false))
    (flux (asTensor 0) (feathers s f true)))
  wing s f := seed (gauge₂ s (flux (asTensor 0) (feathers s f true)))
  hatches {X R} _ {F p f} d h i := by
    obtain ⟨w, e⟩ := feathered d h i
    have l := (h.stationary.asTensor d).mono (show p - 1008 * F.k ≤ p by
      linarith only [echo_cost d.lower])
    have b := l.flux w d
    have r a (ha : a ∈ F.dom) θ : Feathers (asTensor 0) (feathers (F.strip a) (f a θ) true) :=
      ⟨w.weyl ha θ (e a ha θ).weyl,
        b.closed d ha θ (e a ha θ).closed,
        b.trace ha θ (e a ha θ).trace⟩
    obtain ⟨m,q⟩ := nest_works d b (fun a ha θ => Hatch.closed (e a ha θ))
      (fun a ha θ => Hatch.closed (r a ha θ))
    rw [show p - 3008 * F.k = p - 1008 * F.k - 2000 * F.k by ring]
    refine ⟨m.seed d, ?_⟩
    intro a ha θ
    have j := d.plan a ha
    have n := (d.n.stationary.fixed ha θ).smoothZ
    obtain ⟨u,v⟩ := q a ha θ
    have whole := (birth j n u (m.fixed ha θ).smoothZ (l.fixed ha θ).smoothZ
      (w.fixed ha θ).smoothZ (fun x hx => (i a ha θ x hx).1) (e a ha θ)).1
    have z := (w.slope.stationary.fixed ha θ).smoothZ
    have slope := birth j n v (m.slope.stationary.fixed ha θ).smoothZ
      (l.slope.stationary.fixed ha θ).smoothZ z (fun _ _ => Matrix.isSymm_zero) (r a ha θ)
    exact ⟨whole, slope.1, selected z slope.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.makeHatch

/-! ## Recovering a pure gauge

The converse Cartan primitive is used when the curvature vanishes.
We obtain palette estimates and an exact gauge recovery. We impose
no sector conditions here.
-/

namespace Seeded

open Ext

variable {s : Strip} {P : Plan} {k : ℝ} {f h : Disk K K} {x : KV 4}

omit [Loom] in
theorem boundary (e : Seeded s f h) (t) {w} (hw : w ⬝ᵥ w = 1) :
    FG.wall h t w = 0 := by
  simp [FG.wall, FG.gamma, FG.pack, pt_zero, e.wall _ (z_put hw)]

omit [Loom] in
theorem side (e : Seeded s f h) (n : SmoothZ h kTube) (hx : x ∈ kTube) :
    SymSide h x :=
  ⟨niceM_zoom.mpr (smooth_hol n hx), in_tube.mono e.symm⟩

variable [ZoomTheory] [Collar.Theory]

theorem normal [KmanTheory] (e : Seeded P.s f h) (n : SmoothZ h kTube) (j : P.Valid k)
    (t) {w} (hw : w ⬝ᵥ w = 1) :
    RadialVar3 h t w := by
  have hx := (kTube_iff (Collar.put t w)).mpr (z_put hw).ge
  exact radialVar3_side hw (e.side n hx).nice
    ((in_tube.and ((j.collar_near hx (P.s.collar_of_kZ_zero (z_put hw))).filter_mono
      side_le)).mono (fun y hy => e.radial y hy.1 hy.2))

variable [FG.Theory] [Hyp.ZoomAPI]

omit [Loom] in
theorem vacuum (e : Seeded s 0 h) (hx : x ∈ kTube) : WAction.dN kZ kBg h x = 0 :=
  (lin_zero_iff (e.symm x hx)).mp ((e.forced x hx).trans (smul_zero _))

omit [Loom] in
theorem bet (e : Seeded s 0 h) (hx : x ∈ kTube) :
    WAction.dB kZ kBg h x = kZ x ^ 4 • (0 : Disk K K) x := by
  have b := e.forced x hx
  rw [lin_of_dB (e.symm x hx), Pi.zero_apply, smul_zero] at b
  rw [Pi.zero_apply, smul_zero, ← (metric_bg x).isMetric.lower_raise (WAction.dB kZ kBg h x),
    (smul_eq_zero.mp b).resolve_left (mul_ne_zero (by norm_num) (baseVol_ne x)), EE.raise_zero]

variable [KmanTheory]

theorem order (e : Seeded P.s 0 h) (n : SmoothZ h kTube) (j : P.Valid k) (hx : x ∈ kTube) :
    OrderM 3 h x := by
  have q t w hw := (quiet_solution hw
    (e.side n ((kTube_iff (Collar.put t w)).mpr (z_put hw).ge))
    (niceM.const 0) (in_tube.mono fun _ => e.bet)
    (Here.of_forall (fun t _ => e.normal n j t))
    (Here.of_forall (fun t _ => e.boundary t))).1
  rw [← Collar.put_tail x]
  exact (Here.of_forall q).order_quiet (by rw [Collar.put_tail]; exact (e.side n hx).nice)

variable [Hyp.API] [FluxTheory]

theorem closed (e : Seeded P.s 0 h) (n : SmoothZ h kTube) (j : P.Valid k) (f : FlatSeed h) :
    Closed₁ (form h) := by
  have o x hx := extract_nice (e.order n j (x := x) hx)
  have v := f.weyl (fun x hx => (o x hx).2.1) (fun x hx => (o x hx).2.2)
  refine ⟨fun _ _ => skew1_form _ _, ?_, fun x hz =>
    (form_nice (e.order n j ((kTube_iff x).mpr hz.ge))).2 hz⟩
  intro x hx
  rw [form_identity ((kTube_iff x).mp hx) (e.order n j hx) (e.side n hx)
      ⟨niceM.const 0, Eventually.of_forall fun _ => Matrix.isSymm_zero⟩
      (in_tube.mono fun _ => e.bet),
    flux, v hx]
  exact fluxAt_zero _

variable {b : KV 4 → M5 K}

omit [Hyp.API] in
theorem generates (e : Seeded P.s 0 h) (n : SmoothZ h kTube) (j : P.Valid k)
    (g : Primitive₁ (form h) b) (w : SmoothZ b kTube) (hx : x ∈ kTube) :
    kZ x ^ 2 • EE.Spot.lieCov (generator b) (WAction.phys kZ kBg) x = h x := by
  by_cases hz : kZ x = 0
  · rw [hz, sq, zero_mul, zero_smul, e.wall x hz]
  rw [shift_phys (metric_bg x).nice
    ((dotProduct_comm _ _).trans (generator_rate (g.skew x hx))) hz]
  exact gauge_generator ((kTube_iff x).mp hx)
    (niceM_zoom.mpr (smooth_hol w hx)) (in_tube.mono g.skew)
    (e.order n j hx) (e.side n hx) (g.eqn x hx)

omit [Hyp.API] [FG.Theory] in
theorem vanishes [IntegrationTheory] [GenericTheory] [ArcTheory]
    (e : Seeded P.s 0 h) (n : SmoothZ h kTube) (j : P.Valid k)
    (g : Primitive₁ (form h) b) (w : SmoothZ b kTube) (hx : x ∈ kTube) (hc : P.s.Collar x) :
    generator b x = 0 := by
  suffices b x *ᵥ (algebraMap K K ∘ Hyp.n x) = 0 by rw [generator, pitch, this]; simp
  obtain ⟨t,u,r,p,rfl⟩ := Hatch.Path.get j hx hc
  funext i
  change gaugeConst b t u r i r = 0
  apply p.vanishes j (f := gaugeConst b t u r i)
  · have m := w.comp (smooth_ray t u) (KModel.compactZ_Icc r 1) p.maps
    unfold gaugeConst mulVec dotProduct
    exact SmoothZ.sum fun k _ => (m.entry i k).mul (SmoothZ.const _)
  · rw [gaugeConst, ← Hatch.ray, g.wall _ p.wall, zero_mulVec]; rfl
  · intro c cp cl h
    have y := (hood_self h).1
    exact gaugeConst_deriv cp cl p.unit (niceM_zoom.mpr (smooth_hol w y))
      (e.side n y) (g.eqn _ y) (h.mono fun z hz => e.radial z hz.1 hz.2) r i

end Seeded

namespace Family.Bulk

open Ext

variable [PhasePaletteTheory] [PaletteTheory] [KmanTheory] [ElemTheory]

theorem generator {u : X → TField (M5 K)} (h : F.Bulk p u) (d : F.Valid) :
    F.Bulk p (fun a θ => WCart.generator (u a θ)) :=
  d.base_inv.mulVec (((zero.growth h).pitch d).slope) d

variable {u : X → LabTen}

omit [ElemTheory] in
theorem nabla (h : F.Bulk p u) (d : F.Valid) (i j k) :
    F.Bulk (p - 2 * F.k) (fun a θ x => EE.Spot.nabla (base K) (u a θ) x i j k) := by
  have m r s l := (d.base.entry s l).kDderiv d r
  have g i j k : F.Bulk (0 - 2 * F.k) (fun _ _ x => EE.Spot.christ (base K) x i j k) :=
    d.bulk_half.lmul (sum (fun l _ => (d.base_inv.entry i l).lmul
      (((m j k l).add (m k j l)).sub (m l j k)) d)) d
  exact ((h.entry j k).kDderiv d i).sub
    (sum fun a _ => ((((g a i j).mul (h.entry a k) d).add
      ((g a i k).mul (h.entry j a) d))).mono (by linarith only))

theorem form_alpha (h : F.Bulk p (fun a θ => alpha (u a θ))) (d : F.Valid) :
    F.Bulk (p - 2 * F.k) (fun a θ => WCart.form (u a θ)) := by
  have a := h.mono (show p - 2 * F.k ≤ p by linarith only [echo_cost d.lower])
  have v := a.rmv d.vsharp d
  refine pi fun i => ?_
  have b j k := ((d.z.lmul (h.nabla d k i j) d).add
    ((d.v.apply k).lmul (a.entry i j) d)).sub ((d.base.entry k i).lmul (v.apply j) d)
  have t : F.Bulk (p - 2 * F.k) (fun a θ x => beta (u a θ) x i) :=
    matrix fun j k => (b j k).sub (b k j)
  have g := d.ambientN.louter (d.ambientU.mulVec (a.row i) d) d
  exact (g.sub g.tr).add (((zero.growth t).push d).slope)

variable [ZoomTheory] [Hyp.ZoomAPI] [Collar.Theory] [FG.Theory]

theorem form (h : F.Bulk p u) (d : F.Valid)
    (e : ∀ a ∈ F.dom, ∀ θ, Seeded (F.strip a) 0 (u a θ)) :
    F.Bulk (p - 6 * F.k) (fun a θ => WCart.form (u a θ)) := by
  rw [show p - 6 * F.k = p - 2 * (2:ℕ) * F.k - 2 * F.k by push_cast; ring]
  refine form_alpha (d.halves.lsmul (matrix (fun i j => (h.entry i j).strip d ?_)) d) d
  intro a ha θ t w n hn
  exact ((e a ha θ).order (h.stationary.fixed ha θ).smoothZ (d.plan a ha)
    ((kTube_iff (Collar.put t w.1)).mpr (z_put w.2).ge) i j).vanish w.2 n (by omega)

variable [GaugeTheory] [Hyp.API] [FluxTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]

/-- Recovery of a flat homogeneous family by gauge variations. -/
theorem pure (h : F.Bulk p u) (d : F.Valid)
    (e : ∀ a ∈ F.dom, ∀ θ, Seeded (F.strip a) 0 (u a θ))
    (q : ∀ a ∈ F.dom, ∀ θ, FlatSeed (u a θ)) :
    ∃ Y, F.Bulk (p - 1006 * F.k) Y ∧ ∀ a ∈ F.dom,
      Halt (F.strip a) (Y a) ∧ SameT (Lab.shift 0 (bgT 0) (Y a)) (u a) := by
  have j a ha := d.plan a ha
  have n a ha θ := (h.stationary.fixed (a := a) ha θ).smoothZ
  obtain ⟨b, g⟩ := gauge₁_works d (h.form d e) (fun a ha θ =>
    (e a ha θ).closed (n a ha θ) (j a ha) (q a ha θ))
  rw [show p - 1006 * F.k = p - 6 * F.k - 1000 * F.k by ring]
  refine ⟨_, b.generator d, ?_⟩
  intro a ha
  have w θ := (b.stationary.fixed ha θ).smoothZ
  refine ⟨fun θ _ => (e a ha θ).vanishes (n a ha θ) (j a ha) (g a ha θ) (w θ), ?_⟩
  intro θ x hx
  simpa [shift_sample, sample, bg_plain] using
    (e a ha θ).generates (n a ha θ) (j a ha) (g a ha θ) (w θ) hx

end Family.Bulk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
