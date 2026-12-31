module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Spark.Clearance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Charges
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs.BinderPassportKeeperMeasure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Finishing clearance for the exterior relay

* Isotropic poses.
* Echoes.
* Speed clearance and admission of a pair.
* Provider `socket` for `Spark.Theory`.
-/

/-!
# Isotropic poses

For `Entry` we look at inexpensive probes (`Cheap`: isotropic
width set by geometry and bandwidths). We can lift any such pose
through any chosen point of a marker: solve for the label coordinates
in the clear shooting chart. See `Escort.lift`.

We check we can use these probes through all the pose tests:
basically the `Along` criterion moving only a little in
coordinates and with a straight route, and pricing movement of
geometry fields. No need for a comparable cheap width on whole
staves.

See the `Entry.soft_` and `Paired.soft_` results; `Bill` may also
be useful for the pricing itself.

The next part concerns another automatic luxury, exact echoes;
see `Entry.echo`, `Paired.echo`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Spark

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

section
open ZoomCalc DSL Stave Wing Silo
open scoped Matrix Filter
variable [Zoom]

section

/-! ## Movement arithmetic -/

variable {p q : ℝ}

section
variable {X Y : Type} [AddCommGroup X] [Prices X] [AddCommGroup Y] [Prices Y]

theorem Moves.mono {f : K → X} (hf : Moves p f) (h : q ≤ p) : Moves q f :=
  fun t ht => (hf t ht).mono h

theorem Moves.pair {f : K → X} {g : K → Y} (hf : Moves p f) (hg : Moves p g) :
    Moves p (fun t => (f t, g t)) :=
  fun t ht => (hf t ht).pair (hg t ht)

theorem Moves.fst {f : K → X × Y} (hf : Moves p f) : Moves p (fun t => (f t).1) :=
  fun t ht => (hf t ht).fst

theorem Moves.compare [PriceGroup X] {f : K → X} (hf : Moves p f)
    {t u} (ht : t ∈ delta) (hu : u ∈ delta) : High p (f t - f u) := by
  simpa only [sub_sub_sub_cancel_right] using (hf t ht).sub (hf u hu)

theorem Moves.center [PriceGroup X] {f : K → X} {c}
    (hf : ∀ t ∈ delta, High p (f t - c)) : Moves p f := by
  intro t ht
  simpa only [sub_sub_sub_cancel_right] using (hf t ht).sub (hf 0 zero_mem_delta)

theorem Moves.change [PriceGroup X] {f g : K → X} (hf : Moves p f)
    (hg : ∀ t ∈ delta, High p (g t - f t)) : Moves p g :=
  Moves.center (c := f 0) fun t ht =>
    sub_add_sub_cancel _ (f t) _ ▸ (hg t ht).add (hf t ht)

end

section
variable {X Y : Type} [AddCommGroup X] [Prices X] [Arcs X]
  [AddCommGroup Y] [Prices Y] [Arcs Y]

theorem Soft.mono {f : K → X} (hf : Soft p f) (h : q ≤ p) : Soft q f :=
  ⟨hf.1, hf.2.mono h⟩

theorem Soft.pair {f : K → X} {g : K → Y} (hf : Soft p f) (hg : Soft p g) :
    Soft p (fun t => (f t, g t)) :=
  ⟨hf.1.pair hg.1, hf.2.pair hg.2⟩

theorem Soft.fst {f : K → X × Y} (hf : Soft p f) : Soft p (fun t => (f t).1) :=
  ⟨hf.1.fst, hf.2.fst⟩

theorem Soft.arc {f : K → X} (hf : Soft p f)
    {Z : Type} [Arcs Z] {g : X → Z} (h : Hol g (disc q (f 0))) (le : q ≤ p) :
    Arc (fun t => g (f t)) :=
  h hf.1 fun _ ht => (hf.2 _ ht).mono le

variable [Module K X] [Cart X] [Module K Y] [Cart Y]

theorem Soft.const (c : X) : Soft p (fun _ => c) :=
  ⟨.const _, fun _ _ => sub_self c ▸ High.zero⟩

theorem Soft.fair [ArcTheory] {f : K → X} (hf : Soft p f)
    {g : X → Y} (h : FairZ q (f 0) g) (le : q ≤ p) :
    Soft (p-2*q) (fun t => g (f t)) :=
  ⟨hf.arc h.hol le, fun _ ht => h.high_sub ((hf.2 _ ht).mono le) (hf.2 _ ht)⟩

/-! ## Local inversion -/

variable [ArcTheory] {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]

/-- Lift a soft probe at a regular implicit point. Width fees
charge both the direct map and the inverse derivative.
The movement cost here is quite conservative. Normalize such
that the target at the base contact is zero to use `FairZ`.

The proof is by a contraction with gains. Gains needn't be uniform
over the parameter delta: if all budgets can go down to zero, we
use the further softness at each point from `High` marginals. -/
theorem Soft.invert {v : K → E} (hv : Soft p v) {y : K → Y} (hy : Soft p y)
    {t₀} (ht₀ : t₀ ∈ delta) {x₀ : X} {g : E × X → Y}
    (hg : FairZ q (v t₀, x₀) g) (contact : g (v t₀, x₀) = y t₀)
    (L : Y →ₗ[K] X) (hinj : Function.Injective L)
    (left : ∀ u, L (difZ g (v t₀, x₀) (0, u)) = u)
    (fee : ∀ {r b}, Price r b → Price (r-10*q) (L b)) (le : 100*q ≤ p) :
    ∃ x, Soft (p-20*q) x ∧ x t₀ = x₀ ∧ ∀ t ∈ delta, g (v t, x t) = y t := by
  let N t z := z - L (g (v t, z) - y t)

  have qp : q ≤ p-20*q := by rarith [hg.nonneg, le]
  have dv t (ht : t ∈ delta) := (hv.2.compare ht ht₀).mono
    (show q ≤ p by rarith [hg.nonneg, le])
  have basin (t) (ht : t ∈ delta) :
      ∃ r, p-20*q ≤ r ∧ BasinZ (N t) (disc r x₀) := by
    obtain ⟨s, sp, d⟩ := (hv.pair hy).2.compare ht ht₀
    let r := p - 20*q + (s-p)/2
    have rp : p-20*q ≤ r := by unfold r; rarith [sp]
    refine ⟨r, rp, BasinZ.of_hol ?_ ?_ (show r < s-20*q by unfold r; rarith [sp])⟩
    · have h : Hol (fun z => g (v t, z)) (disc r x₀) :=
        hg.hol.comp (.pair (.const _) .id) fun _ hz =>
          (dv t ht).pair ((mem_disc.mp hz).mono (qp.trans rp))
      exact Hol.id.sub ((h.sub (.const _)).linear L)
    intro z hz
    -- Contribution from (v, y) displacement.
    have dx := mem_disc.mp hz
    have d₁ : Price (s-2*q) (g (v t, z) - g (v t₀, z)) := by
      have h : (v t₀, z) ∈ disc q (v t₀, x₀) :=
        (mem_disc.mp mem_disc_self).pair (dx.mono (qp.trans rp))
      apply (hg.center h).price_sub ((dv t ht).pair (mem_disc.mp mem_disc_self))
      exact d.fst.pair (sub_self z ▸ Price.zero)
    -- Contribution from Taylor error of x.
    have xd := (High.zero : High r (0:E)).pair dx
    have d₂ := hg.taylor (xd.mono (qp.trans rp)) xd.price
    rw [Prod.mk_add_mk, add_zero, add_sub_cancel, contact] at d₂
    have b : Price (s-2*q)
        (g (v t, z)-y t-difZ g (v t₀, x₀) (0, z-x₀)) := by
      rw [← sub_add_sub_cancel (g (v t, z)) (g (v t₀, z)) (y t), add_sub_assoc]
      have e := d.snd.mono (show s-2*q ≤ s by rarith [hg.nonneg])
      have d₂ := d₂.mono (show s-2*q ≤ 2*r-3*q by unfold r; rarith [hg.nonneg, le])
      apply d₁.add
      rw [← sub_sub_sub_cancel_right (g (v t₀, z)) (y t) (y t₀), sub_right_comm]
      exact d₂.sub e
    have c := fee b
    rw [map_sub, left] at c
    have c := c.neg.mono (show s-20*q ≤ _ by rarith [hg.nonneg])
    rw [neg_sub, sub_right_comm] at c
    exact c

  choose! r rp h using basin
  let a (t) := fixedZ (N t) (disc (r t) x₀)
  refine ⟨a, ⟨?_, ?_⟩, ?_, ?_⟩
  · apply arc_fixedZ h ⟨_, .const x₀, fun _ _ => mem_disc_self⟩
    intro x hx hx'
    have k := hg.hol (hv.1.pair hx)
      fun t ht => (dv t ht).pair ((mem_disc.mp (hx' t ht)).mono (qp.trans (rp t ht)))
    exact hx.sub ((k.sub hy.1).linear L)
  · exact Moves.center fun t ht => (mem_disc.mp (h t ht).mem).mono (rp t ht)
  · exact (h _ ht₀).eq mem_disc_self <| by unfold N; rw [contact, sub_self, map_zero, sub_zero]
  · intro t ht
    have e : N t (a t) = a t := (h t ht).fixed
    exact sub_eq_zero.mp (hinj ((sub_eq_self.mp e).trans (map_zero L).symm))

end

/-! ## Lifting -/

variable {ρ : Type} [Finite ρ]
local notation "V" => (ρ → K)
variable [ArcTheory] {h : ℝ} {r : Gear} {s : Bool} {f : (ρ → K) → Half K}

def mapPos (f : V → Half K) (z : V × Coord K) := (f z.1).win.pos z.2
def Here (s : Bool) (f : V → Half K) (z : V × Coord K) :=
  Bright ((f z.1).haze s z.2)

namespace Escort
variable (E : Escort h r s f) {c z : (ρ → K) × Coord K}
include E

theorem here (hc : Here s f c) (hz : z ∈ disc h c) : Here s f z := by
  apply bright_change hc
  have d := (E.haze.hol c).high_sub_disc (p := 0) (fun x _ =>
      let i := (E.trim x.1).haze.bound x.2; Price.one.of_le i.1 i.2)
    hz mem_disc_self (mem_disc.mp hz)
  rwa [zero_add, sub_self] at d

omit [ArcTheory] [Finite ρ] in
theorem filled (hc : Here s f c) : (f c.1).shot.Filled c.2 :=
  ⟨9/10, by rarith, by rw [map_div₀, map_ofNat, map_ofNat]; exact (E.trim _).ink hc⟩

/-- Cheap width of the position coordinates includes all lifts
through bright haze. -/
theorem pos_rate (hc : Here s f c) {u} (hu : Price 0 u) :
    Price (-h) (difZ (mapPos f) c u) := by
  have k := (E.shot.rates (E.filled hc)).hit (μ := 0) .zero ((Price.zero (A := K)).pair hu)
  rw [Lens.difZ_right] at k
  have eq : (fun z => (f z.1).shot.hit 0 z.2) =ᶠ[nhdsZ c] mapPos f :=
    Filter.eventually_of_mem (disc_mem_nhdsZ h) fun _ hz =>
      ((E.shot.meets _).center (E.filled (E.here hc hz))).zero
  rw [← difZ_congr eq]
  exact k

omit [ArcTheory] [Finite ρ] in
theorem pos_hol : Hol (mapPos f) (disc h c) :=
  E.window.pos.hol _

theorem pos_fair (hc : Here s f c) :
    FairZ h c (fun z => mapPos f z - mapPos f c) :=
  ⟨E.shot.nonneg, E.pos_hol.sub (.const _), fun _ hz =>
    (E.pos_hol.price_sub_of_difZ (fun _ hz _ hu => E.pos_rate (E.here hc hz) hu)
      hz mem_disc_self (mem_disc.mp hz).price).mono (by rarith [E.shot.nonneg])⟩

/-- An isotropic arc through haze lifts through the chosen point, and
has label softness nearly as good. -/
theorem lift {v : K → V} (hv : Soft p v) {y : K → K4} (hy : Soft p y)
    (le : 100*h ≤ p) {t} (ht : t ∈ delta) {a} (here : Here s f (v t, a))
    (hit : (f (v t)).win.pos a = y t) :
    ∃ b : Label, Soft (p-20*h) b ∧ b t = a ∧
      (∀ u ∈ delta, (f (v u)).win.pos (b u) = y u) ∧
      (∀ u ∈ delta, Here s f (v u, b u)) := by
  let c := (v t, a)
  let k := mapPos f c
  let s₀ := (f (v t)).shot
  let M := s₀.core a
  have low : Low h M.det := ((E.shot.meets _).center (E.filled here)).core_low
  have unit := isUnit_iff_ne_zero.mpr low.ne_zero

  -- Invert in column coordinates.
  let L := Lens.unpackEquiv.toLinearMap.comp (M⁻¹).mulVecLin
  have inj : Function.Injective L := by
    intro x y e
    have d : M⁻¹ *ᵥ x = M⁻¹ *ᵥ y := Lens.unpackEquiv.injective e
    have m := congrArg M.mulVec d
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ unit,
      Matrix.one_mulVec] using m
  have pos (u) : difZ (mapPos f) c (0, u) = difZ s₀.chart.pos a u :=
    Lens.difZ_right (mapPos f) (v t) a u
  have hy' : Soft p (fun r => y r-k) :=
    ⟨hy.1.sub (.const _), fun u hu => by rw [sub_sub_sub_cancel_right]; exact hy.2 u hu⟩
  have left : ∀ u, L (difZ (fun z => mapPos f z - k) c (0, u)) = u := by
    intro u
    have hh : HolAt (mapPos f) c := E.pos_hol.at_disc mem_disc_self
    have hs : HolAt s₀.chart.pos a :=
      hh.comp (f := fun z => (v t, z)) (.pair (.const _) .id)
    rw [hh.difZ_sub (.const _), difZ_const, sub_zero, pos, Lens.Shot.dif_pos hs]
    change Lens.unpack (M⁻¹ *ᵥ M *ᵥ Lens.pack u) = u
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ unit, Matrix.one_mulVec,
      Lens.unpack_pack]
  have fee : ∀ {r b}, Price r b → Price (r-10*h) (L b) := by
    intro r b hb
    have pm : Price (-h) M := by
      intro i j
      have d := E.pos_rate here (Price.zero.pair (Lens.unit_price j))
      rw [pos] at d
      exact d i
    have e := pm.matrix_invZ low
    rw [Fintype.card_fin, Nat.cast_ofNat] at e
    exact (Lens.unpack_price (e.mulVec hb)).mono (by rarith [E.shot.nonneg])
  obtain ⟨b, bs, bt, e⟩ := hv.invert hy' ht (E.pos_fair here)
    (congrArg (· - k) hit) L inj left fee le
  refine ⟨b, bs, bt, fun u hu => sub_left_inj.mp (e u hu), fun u hu => E.here here ?_⟩
  rw [← bt]
  exact ((hv.2.compare hu ht).mono (by rarith [E.shot.nonneg, le])).pair
    ((bs.2.compare hu ht).mono (by rarith [E.shot.nonneg, le]))

end Escort

/-! ## Markers and mesh -/

omit [ArcTheory] in
theorem Moves.steady {u : K → K} (m : Moves p u) (low : Low p (u 0)) : Lens.Steady u := by
  intro t ht
  have k := (m t ht).div low
  rwa [sub_self, sub_div, div_self low.ne_zero] at k

/-- Holomorphic dependence of slice label derivatives of joint fields. -/
theorem slice {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {u : V → Launch K → A} {c : V × Launch K}
    (hu : Hol (Function.uncurry u) (disc h c)) (d) :
    Hol (fun z => difZ (u z.1) z.2 d) (disc h c) :=
  (hu.hol_difZ_const (.disc ..) (0, d)).congr fun _ _ => Lens.difZ_right ..

namespace Escort
variable (E : Escort h r s f)
include E

theorem light_shift {c z : V × Coord K}
    (hc : Bright ((f c.1).light c.2)) (hz : z ∈ disc h c) :
    Bright ((f z.1).light z.2) := by
  apply bright_change hc
  have d := (E.light.hol c).high_sub_disc (p := 0) (fun x _ =>
      let i := (E.trim x.1).light.bound x.2; Price.one.of_le i.1 i.2)
    hz mem_disc_self (mem_disc.mp hz)
  rwa [zero_add, sub_self] at d

theorem mesh_hol (c : V × Launch K) :
    Hol (fun z => (f z.1).shot.mesh z.2) (disc h c) :=
  hol_matrix_iffZ.mpr fun i _ =>
    (slice (u := fun v => (f v).knit) (E.knit.hol _) _).apply i

theorem mesh_steady {v : K → V} (hv : Soft p v) {a : Label} (ha : Soft p a)
    (lit : Bright ((f (v 0)).light (a 0))) (le : 10*h ≤ p) :
    Lens.Steady (fun t => ((f (v t)).shot.mesh (a t).1).det) := by
  refine Moves.steady ?_ (E.mesh_det lit)
  have hp : ∀ z ∈ disc h (v 0, (a 0).1),
      Price (3*(-r.stitch-h)) ((f z.1).shot.mesh z.2).det := by
    intro z hz
    have b : Bright ((f z.1).light (z.2, (a 0).2)) :=
      E.light_shift (c := (v 0, a 0)) (z := (z.1, z.2, (a 0).2)) lit
        ((mem_disc.mp hz).fst.pair ((mem_disc.mp hz).snd.pair (mem_disc.mp mem_disc_self)))
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using (E.mesh b).detZ
  intro t ht
  have d := (hv.pair ha.fst).2 t ht
  exact ((E.mesh_hol _).detZ.high_sub_disc hp (d.mono (by rarith [le, E.shot.nonneg]))
    mem_disc_self d).mono (by rarith [le, E.shot.nonneg])

theorem hazy {v : K → V} (hv : Soft p v) {a : Label} (ha : Soft p a)
    (here : Here s f (v 0, a 0)) (le : 10*h ≤ p)
    (along : Lens.Shot.Along r (fun t => (f (v t)).shot) a) :
    Hazy r (fun t => f (v t)) s a := by
  have hp : h ≤ p := by rarith [le, E.shot.nonneg]
  have k := hv.pair ha
  have l := hv.pair ha.fst
  exact {
    toAlong := along
    plus := k.arc (E.shot.plus.hol _) hp
    minus := k.arc (E.shot.minus.hol _) hp
    shine := l.arc (E.shine.hol _) hp
    canvas := k.arc (E.canvas.hol _) hp
    hinge := k.arc (E.hinge.hol _) hp
    mesh := fun _ => l.arc (E.mesh_hol _) hp
    meshDet := fun lit => E.mesh_steady hv ha lit le
    fine := fun _ d => l.arc (slice (u := fun v => (f v).fine) (E.fine.hol _) d) hp
    fires := fun u hu => E.here here ((k.2 u hu).mono hp)
    haze := k.arc (E.haze.hol _) hp
    light := k.arc (E.light.hol _) hp
    mark := k.arc (E.mark.hol _) hp }

end Escort

/-! ## Straight prefix -/

omit [ArcTheory] in
theorem part_mem {j : K} (hj : j ∈ Set.Icc 0 1) (x : K) : j*x ∈ Set.uIcc 0 x := by
  rw [Set.mem_uIcc]
  exact (le_total 0 x).imp
    (fun hx => ⟨mul_nonneg hj.1 hx, mul_le_of_le_one_left hx hj.2⟩)
    (fun hx => ⟨(one_mul _).symm.trans_le (mul_le_mul_of_nonpos_right hj.2 hx),
      mul_nonpos_of_nonneg_of_nonpos hj.1 hx⟩)

omit [ArcTheory] in
theorem route {a : Label} (ha : Arc (fun t => (a t).2)) :
    Lens.Route a (fun t j => j*(a t).2) (fun t _ => (a t).2) where
  start _ := zero_mul _
  finish _ := one_mul _
  into _ _ hj := part_mem hj _
  lifts _ := .mul .id (.const _)
  lifts_ds _ := .const _
  deriv {t j} _ _ := by
    simpa using (HasDifZ.id (x := j) (v := 1)).mul (.const (a t).2)
  weight _ := ha

omit [ArcTheory] in
theorem Soft.part {a : Label} (ha : Soft p a) {j : K} (hj : j ∈ Set.Icc 0 1) :
    Soft p (fun t => ((a t).1, j*(a t).2)) := by
  refine ⟨ha.1.fst.pair (.mul (.const _) ha.1.snd), fun t ht => (ha.2 t ht).fst.pair ?_⟩
  have d := (Price.one.of_le hj.1 hj.2).mul_high (ha.2 t ht).snd
  rwa [Prod.snd_sub, mul_sub, zero_add] at d

end

open Lens hiding Theory

section

/-! ## Isotropic poses through the margin -/

variable {ρ : Type}
local notation "V" => (ρ → K)
variable {p q r w : ℝ}

theorem Soft.offset {X : Type} [AddCommGroup X] [Prices X] [Arcs X] [PriceGroup X]
    {x : K → X} (hx : Soft p x) (le : q ≤ p) {d} (hd : High q d)
    {t} (ht : t ∈ delta) : High q (x t + d - x 0) := by
  rw [add_sub_right_comm]
  exact ((hx.2 _ ht).mono le).add hd

private theorem Soft.patch {X Y Z : Type}
    [AddCommGroup X] [Prices X] [Arcs X]
    [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y] [Arcs Z]
    {x : K → X} (hx : Soft p x) {y : K → Y} (hy : Soft p y)
    {f : K × X × Y → Z} (hf : Hol f (disc q (0, x 0, y 0))) (le : q ≤ p)
    {d μ} (hd : High q d) (hm : High q μ) :
    Arc (fun t => f (μ, x t, y t+d)) := by
  have hm' : High q (μ-0) := (sub_zero μ).symm ▸ hm
  exact hf (.pair (.const _) (hx.1.pair (hy.1.add (.const _)))) fun t ht =>
    hm'.pair (((hx.2 t ht).mono le).pair (hy.offset le hd ht))

variable [ArcTheory]

theorem Soft.gain {X Y : Type}
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    {f : X → Y} {x : K → X}
    (hx : Soft p x) (h : FairZ q (x 0) f)
    (r₀ : 0 ≤ r) (le : 2*q + r ≤ p) : Moves r (fun t => f (x t)) :=
  (hx.fair h (by rarith [le, r₀, h.nonneg])).2.mono (by rarith [le])

private theorem Soft.root_move {X : Type}
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {x : K → X} (hx : Soft p x) {f : X → M2} (hf : FairZ q (x 0) f)
    (low : Low q (f (x 0)).det) (le : 4*q ≤ p)
    {t} (ht : t ∈ delta) : Price 0 ((f (x 0))⁻¹ * f (x t)) := by
  have a := hx.gain hf (r := 2*q) (by rarith [hf.nonneg]) (by rarith [le])
  have b := (hf.price.matrix_invZ low).mul (a t ht).price
  rw [mul_sub, Matrix.nonsing_inv_mul _ low.ne_zero.isUnit, Fintype.card_fin,
    Nat.cast_ofNat] at b
  have d := b.mono (show 0 ≤ _ by rarith)
  simpa only [sub_add_cancel] using d.add Price.one

variable [Finite ρ] [Lens.ChargesTheory]
variable {v : K → (ρ → K)} {x : K → K4} {a : Label}

private theorem soft_follows {h : ℝ} {g : Gear} {f : V → Shot K}
    (hf : Shot.Quality h g f) (hv : Soft p v) (ha : Soft p a)
    (fill : (f (v 0)).Filled (a 0)) (le : 10^42*h ≤ p) :
    Shot.Follows g (fun t => f (v t)) a := by
  have hn := hf.nonneg
  have hp : h ≤ p := by rarith [le, hn]
  have hb : h ≤ g.pitch/3 := by rarith [hn, hf.room, hf.valid.lt_pitch]
  have ch := hf.charges fill
  have y := (Soft.const (0:K)).pair (hv.pair ha)
  have det := ch.screen.det
  rw [Fintype.card_fin, Nat.cast_ofNat] at det
  have r₀ : 0 ≤ 10^40*h := by rarith [hn]
  exact {
    hit hd hm := (hv.patch ha (hf.hol_hit fill) hp (hd.mono hb) (hm.mono hb)).sub
      (y.arc (hf.hol_hit fill) hp)
    g hd hm := hv.patch ha (hf.hol_g fill) hp (hd.mono hb) (hm.mono hb)
    det := (y.gain det r₀ (by rarith [le, hn])).steady ch.screen_low
    diagonal := (y.gain (ch.screen.entry 0 0) r₀ (by rarith [le, hn])).steady ch.diag_low }

private theorem soft_along {h : ℝ} {g : Gear} {f : V → Shot K}
    (hf : Shot.Quality h g f) (hv : Soft p v) (ha : Soft p a)
    (ink : ∀ t ∈ delta, 9/10 ≤ (f (v t)).ink (a t)) (le : g.cap + 10^42*h ≤ p) :
    Shot.Along g (fun t => f (v t)) a := by
  have hn := hf.nonneg
  have hp' : 10^42*h ≤ p := by rarith [le, hf.valid.cap_nonneg]
  have hp : h ≤ p := by rarith [hp', hn]
  have hb : h ≤ g.pitch/3 := by rarith [hn, hf.room, hf.valid.lt_pitch]
  have i := ink 0 zero_mem_delta
  have m := hf.meets (v 0)
  have c := m.center (full i)
  have ch := hf.charges (full i)
  have x := hv.pair ha
  have y := (Soft.const (0:K)).pair x
  have z := hv.pair ha.fst
  have det := ch.core.det
  rw [Fintype.card_fin, Nat.cast_ofNat] at det
  have rle : 2*(10^40*h) + h ≤ p := by rarith [hp', hn]
  exact {
    tau _ := hf.tau _ _
    port _ := hf.port _ _
    ink := fun ht => ink _ ht
    route := ⟨_, _, route ha.1.snd, fun j hj =>
      soft_follows hf hv (ha.part hj)
        (full (i.trans (m.aperture.stretch _ (part_mem hj _)))) hp'⟩
    tile hd := (hf.tile.hol (v 0, (a 0).1) (hv.1.pair (ha.1.fst.add (.const _))) fun t ht =>
      ((hv.2 t ht).mono hp).pair (ha.fst.offset hp (hd.mono hb) ht)).sub
        (z.arc (hf.tile.hol _) hp)
    u hd hm := (hv.patch ha.fst (hf.hol_u _ _) hp (hd.mono hb) (hm.mono hb)).sub
      (((Soft.const (0:K)).pair z).arc (hf.hol_u _ _) hp)
    q := z.arc (hf.q.hol _) hp
    p := z.arc (hf.p.hol _) hp
    angle ht := (y.gain ch.angle le_rfl (by rarith [hp', hn]) _ ht).price
    root_change := fun ht => y.root_move ch.root ch.root_det_low (by rarith [hp', hn]) ht
    opt := (y.gain (ch.opt.apply 0) hn rle).steady c.opt_low
    core := (x.gain det hn (by rarith [hp', hn])).steady c.core_low
    charge := (x.gain ch.charge hn rle).steady c.charge_low
    rate := (x.gain ch.rate hn rle).steady c.rate_low
    ratio_steady := (x.gain ch.ratio (by rarith [hn]) (by rarith [hp', hn])).steady ch.ratio_low
    ratio ht := x.gain ch.ratio hf.valid.cap_nonneg (by rarith [le, hn]) _ ht }

/-! ## Charging wing fields -/

variable {c d : Cell ρ} {e : Bool}

/-- Common fee on a haze encounter. In particular for `norm`
and `separation`, which are used when other stencil markers are
also bright. -/
structure Bill (h : ℝ) (f : V → Shot K) (z : V × Coord K) : Prop where
  head : FairZ (10^43*h) z (fun u => (f u.1).head 0 u.2)
  dir : Bright ((f z.1).chart.light z.2) → FairZ (10^43*h) z (fun u => (f u.1).dir u.2)
  grad : FairZ (10^43*h) z (fun u => (f u.1).gradient u.2)
  g : FairZ (10^43*h) z (fun u => (f u.1).g ((f u.1).chart.pos u.2))
  norm : FairZ (10^43*h) z (fun u => (f u.1).norm u.2)
  sep : FairZ (10^43*h) z (fun u => (f u.1).separation u.2)
  rate : FairZ (10^43*h) z (fun u => (f u.1).rate u.2)
  tilt : FairZ (10^43*h) z (fun u => (f u.1).tilt u.2)
  gain : FairZ (10^43*h) z (fun u => (f u.1).gain u.2)

theorem Entry.bill (hc : Entry c) {z} (hz : Here c.short (c.half e) z) :
    Bill c.h (c.shot e) z := by
  let f := c.shot e
  have h := hc.nonneg
  have q := hc.shots e
  have E := hc.escort e
  have zfill := E.filled hz
  have many u (hu : u ∈ disc c.h z) : (f u.1).Filled u.2 :=
    E.filled (E.here hz hu)

  have hd (j : Fin 4) : FairZ c.h z (fun u => difZ (f u.1).tile u.2.1 (unit j).1) := by
    refine ⟨h, ?_, ?_⟩
    · have s := slice (u := fun v => (f v).tile) (q.tile.hol (z.1, z.2.1)) (unit j).1
      intro u hu m
      exact @s (fun t => ((u t).1, (u t).2.1)) (hu.fst.pair hu.snd.fst) fun t ht =>
        (mem_disc.mp (m ht)).fst.pair (mem_disc.mp (m ht)).snd.fst
    intro u hu
    have d := (q.rates (many u hu)).tile (Price.zero.pair (Lens.unit_price j).fst)
    rw [Lens.difZ_right] at d
    exact d

  have metric (v) : (f v).g = c.nom v := hc.metric ..
  have emb {p} : Set.MapsTo (fun u => ((0:K), u)) (disc p z) (disc p ((0:K), z)) :=
    fun _ hu => (mem_disc.mp mem_disc_self).pair (mem_disc.mp hu)
  have g : FairZ c.h z (fun u => (f u.1).g ((f u.1).chart.pos u.2)) := by
    refine ⟨h, ?_, fun _ _ => by rw [metric]; exact hc.price _ _⟩
    exact ((q.hol_g zfill).comp (.pair (.const _) .id) emb).congr fun _ hu =>
      congrArg _ ((hc.meets _ _).center (many _ hu)).zero
  have gi := g.matrix_inv (q := c.h) (by rw [metric]; exact hc.det _ _)
  rw [Fintype.card_fin, Nat.cast_ofNat] at gi

  have b := q.charges zfill
  have ic := b.core.matrix_inv b.core_low
  rw [Fintype.card_fin, Nat.cast_ofNat] at ic
  have grad := ic.transpose.mulVec
    (show FairZ c.h z (fun u j => difZ (f u.1).tile u.2.1 (unit j).1) from .pi h hd)
  have head := b.head.pull (.pair (.const _) .id) emb
  have le : 10^40*c.h ≤ 10^43*c.h := by rarith [h]
  exact {
    head := head.mono le
    dir l := (((head.apply 0).inv ((E.weights z.1).time l)).smul head).mono (by rarith [h])
    grad := grad.mono (by rarith [h])
    norm := (grad.dot (gi.mulVec grad)).mono (by rarith [h])
    g := g.mono (by rarith [h])
    sep := b.separation.mono le
    rate := b.rate.mono le
    tilt := b.tilt.mono le
    gain := b.gain.mono le }

/-! ## Automatic pose criteria -/

theorem Entry.soft_quiet (hc : Entry c) (le : 10^49*c.h ≤ p) (hv : Soft p v)
    (ha : Place c.gear c.short ((c.pull v).half e) x (softStamp c.h p e) a) :
    Quiet (p - 10^46*c.h) ((c.pull v).half e) a := by
  have h := hc.nonneg
  have hx := Soft.pair (hv.mono (by rarith [h])) (show Soft (p - 10^44*c.h) a from ha.stamp)
  have z := zero_mem_delta
  have b := hc.bill (e := e) (z := (v 0, a 0)) (ha.hazy.fires 0 z)
  have r : 0 ≤ p - 10^46*c.h := by rarith [h, le]
  have q : 2*(10^43*c.h) + (p - 10^46*c.h) ≤ p - 10^44*c.h := by rarith [h]
  exact {
    head := hx.gain b.head r q
    dir l := hx.gain (b.dir (l 0 z)) r q
    rate := hx.gain b.rate r q
    gradient := hx.gain b.grad r q }

theorem Entry.soft_charged (hc : Entry c) (hw : 0 ≤ w) (cheap : Cheap w p c)
    (hv : Soft p v) (hx : Soft p x) :
    Charged w false (c.pull v) x (softStamp c.h p) := by
  have h := hc.nonneg
  have lower : 100*w + 10^49*c.h ≤ p := by rarith [cheap.lower, hc.valid.cap_nonneg]
  have h₁ : c.h ≤ p := by rarith [h, hw, lower]
  refine ⟨hx.1, nofun, ?_, ?_, ?_⟩
  · have fair : FairZ c.h (v 0, x 0) (Function.uncurry c.nom) :=
      ⟨h, hc.nom.hol _, fun _ _ => hc.price _ _⟩
    have fd := fair.det
    rw [Fintype.card_fin, Nat.cast_ofNat] at fd
    have m := (hv.pair hx).gain fd h (by rarith [h, hw, lower])
    exact ⟨(hv.pair hx).arc fair.hol h₁, (m.steady (hc.det _ _)).firm⟩
  · intro e y arc high _ t ht b here eqn
    have hy : Soft p y := ⟨arc, hx.2.change fun t ht => (high t ht).mono cheap.upper⟩
    have E := hc.escort e
    obtain ⟨a, sa, rfl, pos, all⟩ :=
      E.lift hv hy (by rarith [h, hw, lower]) ht here eqn
    have sv := hv.mono (show p-20*c.h ≤ p by rarith [h])
    have along := soft_along (hc.shots e) sv sa
      (fun t ht => (E.trim _).ink (all t ht)) (by rarith [h, hw, cheap.lower])
    exact ⟨a, rfl, ⟨pos, E.hazy sv sa (all 0 zero_mem_delta) (by rarith [h, hw, lower]) along,
      sa.mono (by rarith [h])⟩, nofun⟩
  · intro e a ha
    have E := hc.escort e
    have y := hv.mono (show p-10^44*c.h ≤ p by rarith [h])
    have yy := y.pair ha.stamp
    have z := zero_mem_delta
    have here : Here c.short (c.half e) (v 0, a 0) := ha.hazy.fires 0 z
    have b := hc.bill here
    have wt := E.weights (v 0)
    have ct := (hc.meets _ _).center (E.filled here)
    have q : 2*(10^43*c.h) + (c.h+w) ≤ p-10^44*c.h := by rarith [h, hw, lower]
    have r := add_nonneg h hw
    exact {
      norm m := .of_low le_rfl (wt.norm (m 0 z)) ((yy.gain b.norm r q).mono (by rarith [hw]))
      time l := .of_low hw (wt.time (l 0 z)) (yy.gain (b.head.apply 0) r q)
      rate _ _ := .of_low hw ct.rate_low (yy.gain b.rate r q)
      tilt _ _ := (yy.gain b.tilt r q).mono (by rarith [h])
      gain _ _ := (yy.gain b.gain r q).mono (by rarith [h]) }

omit [ArcTheory] [Lens.ChargesTheory] in
section
variable {X Y : Type} [AddCommGroup X] [Prices X] [Arcs X] [Arcs Y] [Prices Y]
variable {x : X} {f : X → Y}

private theorem on_fst (y : X) (h : FairZ p x f) :
    FairZ p (x, y) (fun u => f u.1) :=
  h.pull Hol.id.fst fun _ hu => (mem_disc.mp hu).fst

private theorem on_snd (y : X) (h : FairZ p x f) :
    FairZ p (y, x) (fun u => f u.2) :=
  h.pull Hol.id.snd fun _ hu => (mem_disc.mp hu).snd

end

theorem Paired.soft_synced {i B} (pair : Paired c d i B) (hc : Entry c) (hd : Entry d)
    (hw : 0 ≤ w) (cc : Cheap w p c) (cd : Cheap w p d) (hv : Soft p v) :
    Synced w (c.pull v) (d.pull v) i (B.pull v) x (softStamp c.h p) (softStamp d.h p) := by
  intro e a b ha hb
  have h := hc.nonneg
  have k := hd.nonneg
  have lower : 100*w + 10^48*(c.h+d.h) ≤ p := by
    rarith [h, k, cc.lower, cd.lower, hc.valid.cap_nonneg, hd.valid.cap_nonneg]
  let q := w + 10^44*(c.h+d.h)
  have sa : Soft q a := Soft.mono ha.stamp (by unfold q; rarith [h, k, hw, lower])
  have sb : Soft q b := Soft.mono hb.stamp (by unfold q; rarith [h, k, hw, lower])
  have sv : Soft q v := hv.mono (by unfold q; rarith [h, k, hw, lower])
  have sy := sv.pair sa
  have sz := sv.pair sb
  let y := (v 0, a 0)
  let z := (v 0, b 0)
  have t := zero_mem_delta
  have A := hc.bill (e := e) (z := y) (ha.hazy.fires 0 t)
  have D := hd.bill (e := i) (z := z) (hb.hazy.fires 0 t)
  have eq := (ha.pos 0 t).trans (hb.pos 0 t).symm
  have tile := (sv.pair sa.fst).arc ((hc.shots e).tile.hol _) (by unfold q; rarith [h, k, hw])
  have theta : Arc (fun t => (c.shot e (v t)).theta (a t).1) := by
    unfold Shot.theta
    simp only [div_eq_mul_inv]
    exact tile.mul ((Arc.const (c.shot e (v 0)).tau⁻¹).congr fun _ _ =>
      congrArg Inv.inv ((hc.shots e).tau _ _))
  have r : 0 ≤ c.h+d.h+w := by rarith [h, k, hw]
  exact {
    ring b' l j := .of_low hw ((pair.strong b' e _).ring (l 0 t) (j 0 t) eq) <|
      (sy.pair sz).gain
        ((on_fst z (A.dir (l 0 t))).dot ((on_fst z A.g).mulVec (on_snd y (D.dir (j 0 t))))) r
          (by unfold q; rarith [h, k])
    chime b' m j := .of_low hw ((pair.strong b' e _).chime (m 0 t) (j 0 t) eq) <|
      (sy.pair sz).gain ((on_fst z A.grad).dot (on_snd y (D.dir (j 0 t)))) r
        (by unfold q; rarith [h, k])
    sep b' l j := .of_low hw ((pair.weak b' e _).sep (l 0 t) (j 0 t) eq) <|
      sy.gain A.sep r (by unfold q; rarith [h, k])
    phase b' _ := Arc.sub (.mul (.const _) theta)
      ((sv.pair sb.fst).arc ((pair.roll b').hol _) (by unfold q; rarith [h, k, hw])) }

end

/-!
# Echoes

The echo criterion takes returns with an exact matching of shots;
lifted paths can be constant in effect even if the labels aren't
moving regularly. We turn these into pose tests. The corridor of
agreement from `Lens.Charges` gives the thickened probes in the
motion criterion. Crucially at displaced hits we're asking for a
path of hits precisely fixed, so when testing poses with an
earlier wing we can lift echoes at that wing too.

See also `Spark.Criteria` (especially: when carrying a harmonic,
there's a slip test on the echo return stamps themselves, as well
as the usual clearance test).
-/

namespace Fixed

theorem certain {f : K → K} (h : Fixed f) {w : ℝ} (nz : f 0 ≠ 0) : Certain w f :=
  (Certain.const w nz).congr fun _ ht => (h _ ht).symm

theorem steady {f : K → K} (h : Fixed f) (nz : f 0 ≠ 0) : Lens.Steady f := by
  intro t ht
  rw [h t ht, div_self nz, sub_self]
  exact .zero

variable {X Y : Type} {f : K → X}

theorem map (h : Fixed f) (g : X → Y) : Fixed (fun t => g (f t)) :=
  fun _ ht => congrArg _ (h _ ht)

theorem arc [Arcs X] (h : Fixed f) : Arc f :=
  (Arc.const (f 0)).congr fun _ ht => (h _ ht).symm

theorem moves [AddCommGroup X] [Prices X] [PriceGroup X] (h : Fixed f) {p} : Moves p f := by
  intro t ht
  rw [h t ht, sub_self]
  exact .zero

theorem pair {g : K → Y} (h : Fixed f) (k : Fixed g) : Fixed (fun t => (f t, g t)) :=
  fun t ht => Prod.ext (h t ht) (k t ht)

end Fixed

/-! ## The thickened probes -/

private theorem thick [Lens.ChargesTheory] {h : ℝ} {r : Gear} {f : K → Shot K} {a : Label}
    (hf : ∀ t ∈ delta, Shot.Solo h r (f t))
    (hlocal : ∀ t ∈ delta, Shot.Local 1 0 (f 0) (f t) (a 0) (a t)) :
    Shot.Along r f a := by
  have q := hf 0 zero_mem_delta
  have ink := (hlocal 0 zero_mem_delta).first
  have c := (q.meets 0).center (full ink)
  have ch := q.charges (v := 0) (full ink)
  have ht₂ : Fixed (fun t => (a t).2) := fun _ ht => (hlocal _ ht).snd.symm
  have e := fun t ht => (hlocal t ht).clear q (hf t ht)
  refine {
    tau := fun ht => (hlocal _ ht).tau.symm
    port := fun ht => (hlocal _ ht).port.symm
    ink := fun ht => (hlocal _ ht).second
    route := ⟨_, _, route (a := a) ht₂.arc, ?_⟩
    tile hd := Fixed.arc fun t ht => ((e t ht).tile hd).symm
    u hd hm := Fixed.arc fun t ht => ((e t ht).u hd hm).symm
    q := Fixed.arc fun t ht => (hlocal t ht).q.symm
    p := Fixed.arc fun t ht => (hlocal t ht).p.symm
    angle ht := by rw [← (e _ ht).angle, sub_self]; exact .zero
    root_change ht := by
      rw [← (e _ ht).screen, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ch.root_det_low.ne_zero)]
      exact .one
    opt := Fixed.steady (fun t ht => congrFun (e t ht).opt.symm _) c.opt_low.ne_zero
    core := Fixed.steady (fun t ht => congrArg _ (e t ht).core.symm) c.core_low.ne_zero
    charge := Fixed.steady (fun t ht => (e t ht).charge.symm) c.charge_pos.ne'
    rate := Fixed.steady (fun t ht => (e t ht).rate.symm) c.rate_pos.ne'
    ratio_steady := Fixed.steady (fun t ht => (e t ht).ratio.symm) ch.ratio_low.ne_zero
    ratio ht := by rw [← (e _ ht).ratio, sub_self]; exact .zero }
  intro j hj
  have hj' := part_mem hj (a 0).2
  have s : Fixed (fun t => (f t).screen 0 ((a t).1, j*(a t).2)) := by
    intro t ht
    dsimp only
    rw [← (hlocal t ht).snd]
    exact ((e t ht).screen_segment hj').symm
  have cz := (q.meets 0).center (full (ink.trans ((q.meets 0).aperture.stretch _ hj')))
  exact {
    hit hd hm := Fixed.arc fun t ht => by
      rw [← (hlocal t ht).snd]
      have zero := (e t ht).hit hj' High.zero High.zero
      rw [add_zero, add_zero] at zero
      rw [(e t ht).hit hj' hd hm, zero]
    g hd hm := Fixed.arc fun t ht => by
      rw [← (hlocal t ht).snd]
      exact ((e t ht).metric hj' hd hm).symm
    det := (s.map Matrix.det).steady cz.det_pos.ne'
    diagonal := (s.map (· 0 0)).steady cz.diagonal.ne' }

private theorem tile_shift [ArcTheory] {h : ℝ} {r : Gear} {f : Shot K}
    (hf : Shot.Solo h r f) (l d) :
    difZ f.tile l d = difZ (fun m => f.tile m - f.tile l) l d := by
  rw [(solo_tile hf _).difZ_sub (.const _), difZ_const, sub_zero]

variable [ArcTheory] [Lens.ChargesTheory]

private theorem gradient {h : ℝ} {r : Gear} {f g : Shot K} {a b : Coord K}
    (hl : Shot.Local 1 0 f g a b) (hf : Shot.Solo h r f) (hg : Shot.Solo h r g) :
    f.gradient a = g.gradient b := by
  have hd (d) : difZ f.tile a.1 d = difZ g.tile b.1 d := by
    rw [tile_shift hf, tile_shift hg]
    apply difZ_congr_line
    filter_upwards [(limZ_line 0 d).tendsto.eventually hl.tile] with t ht
    simpa only [zero_add] using ht
  unfold Shot.gradient
  rw [(hl.clear hf hg).core]
  simp only [hd]

/-! ## Fixed readings -/

variable [Lens.Theory]

/-- What we read along a return stamp. -/
structure Still (r : Gear) (s : Bool) (f : K → Half K) (a : Label) : Prop where
  pos : Fixed (fun t => (f t).win.pos (a t))
  hit (z) : Fixed (fun t => (f t).wing.hit z (a t))
  g : Fixed (fun t => (f t).shot.g ((f t).win.pos (a t)))
  head : Fixed (fun t => (f t).shot.head 0 (a t))
  dir : Fixed (fun t => (f t).shot.dir (a t))
  grad : Fixed (fun t => (f t).shot.gradient (a t))
  sep : Fixed (fun t => (f t).shot.separation (a t))
  hazy : Hazy r f s a
  cut (w) : Cut w s f a

private theorem fixed_readings {h : ℝ} {r : Gear} {s : Bool} {f : K → Half K} {a : Label}
    (hr : Echo.Returns s f a)
    (hf : ∀ t ∈ delta, Shot.Solo h r (f t).shot) (hw : Weights h s (f 0))
    (hg : Fixed (fun t => (f t).shot.g)) : Still r s f a := by
  have h₀ := hf 0 zero_mem_delta
  have e := fun t ht => (hr.alike t ht).clear h₀ (hf t ht)
  have a' := fun t ht => (Lens.valid ..).alike h₀ (hf t ht) (hr.alike t ht)
  have pos : Fixed (fun t => (f t).win.pos (a t)) :=
    fun t ht => by simpa only [Matrix.one_mulVec, add_zero] using! (a' t ht).pos
  have head : Fixed (fun t => (f t).shot.head 0 (a t)) :=
    fun t ht => (e t ht).head.symm
  have grad : Fixed (fun t => (f t).shot.gradient (a t)) :=
    fun t ht => (gradient (hr.alike t ht) h₀ (hf t ht)).symm
  have g := (hg.pair pos).map fun p => p.1 p.2
  have lit (h : Bright ((f 0).light (a 0))) : Lit f a :=
    fun t ht => (congrArg Bright (hr.light t ht)).mpr h
  have along := thick hf hr.alike
  have c := (h₀.meets 0).center (full (along.ink zero_mem_delta))
  exact {
    pos
    hit z t ht := by simpa only [Matrix.one_mulVec, add_zero] using! (a' t ht).hit z
    g
    head
    dir := head.map fun v => (v 0)⁻¹ • v
    grad
    sep := fun t ht => (e t ht).separation.symm
    hazy := {
      toAlong := along
      plus := hr.plus.arc
      minus := hr.minus.arc
      shine := hr.shine.arc
      canvas := hr.canvas.arc
      hinge := hr.hinge.arc
      mesh hb := (hr.mesh (lit hb)).arc
      meshDet hb := ((hr.mesh (lit hb)).map Matrix.det).steady
        ((h₀.meets 0).mesh hb).det_low.ne_zero
      fine hb d := ((hr.fine (lit hb)).map (· d)).arc
      fires t ht := (congrArg Bright (hr.haze t ht)).mpr hr.bright
      haze := hr.haze.arc
      light := hr.light.arc
      mark := hr.mark.arc }
    cut w := {
      norm hm := ((grad.pair g).map fun (v, m) => v ⬝ᵥ (m⁻¹ *ᵥ v)).certain
        (hw.norm (hm 0 zero_mem_delta)).ne_zero
      time hl := (head.map (· 0)).certain (hw.time (hl 0 zero_mem_delta)).ne_zero
      rate _ _ := Fixed.certain (fun t ht => (e t ht).rate.symm) c.rate_pos.ne'
      tilt _ _ := Fixed.moves (fun t ht => (e t ht).tilt.symm)
      gain _ _ := Fixed.moves (fun t ht => (e t ht).gain.symm) } }

variable {ρ : Type} [Finite ρ] {c d : Cell ρ} {v : K → (ρ → K)} {σ τ : Stamps}
variable {i : Bool} {B : Bond (ρ → K)}

def Echo.stamp (c : Costume K) (σ : Stamps) : Stamps :=
  fun e a => Echo.Returns c.short (c.half e) a ∧ σ e a

theorem Entry.still (hc : Entry c) (h : Echo.Repeats (c.pull v) σ)
    {e a} (ha : Echo.stamp (c.pull v) σ e a) :
    Still c.gear c.short ((c.pull v).half e) a :=
  fixed_readings ha.1 (hc.solo_path _ _) ((hc.escort e).weights _)
    fun _ ht => (hc.metric _ _).trans ((h.nom _ ht).trans (hc.metric _ _).symm)

theorem Entry.echo (hc : Entry c) (h : Echo.Repeats (c.pull v) σ)
    (w x) : Charged w true (c.pull v) (fun _ => x) (Echo.stamp (c.pull v) σ) where
  arc := .const x
  fixed _ _ _ := rfl
  nom := by
    have g := h.nom.map (· x)
    have e := g.map Matrix.det
    exact ⟨g.arc, (e.certain (hc.det _ x).ne_zero).firm e.arc⟩
  cut _ {_} p := (hc.still h p.stamp).cut w
  lease e := by
    intro y _ _ hy t ht b hb eqn
    obtain ⟨a, hr, ha, rfl⟩ := h.lift e t ht b hb
    have s := hc.still h ⟨hr, ha⟩
    refine ⟨a, rfl, ⟨?_, s.hazy, hr, ha⟩, fun _ => s.hit⟩
    intro u hu
    rw [hy rfl u hu, ← hy rfl t ht, ← eqn]
    exact (s.pos u hu).trans (s.pos t ht).symm

theorem Paired.echo (pair : Paired c d i B) (hc : Entry c) (hd : Entry d)
    (h : Echo.Repeats (c.pull v) σ) (k : Echo.Repeats (d.pull v) τ)
    (phase : Echo.Cancels (c.pull v) (d.pull v) i (B.pull v) σ τ) (w x) :
    Double w (c.pull v) (d.pull v) i (B.pull v) (fun _ => x) := by
  refine ⟨_, _, _, hc.echo h w x, hd.echo k w x, ?_⟩
  intro e a b p q
  have s := hc.still h p.stamp
  have t := hd.still k q.stamp
  have z := zero_mem_delta
  have xy := (p.pos 0 z).trans (q.pos 0 z).symm
  have ring := (s.dir.pair (s.g.pair t.dir)).map fun (u, m, v) => u ⬝ᵥ (m *ᵥ v)
  have chime := (s.grad.pair t.dir).map fun (u, v) => u ⬝ᵥ v
  exact {
    ring hw l r := ring.certain ((pair.strong hw e _).ring (l 0 z) (r 0 z) xy).ne_zero
    chime hw l r := chime.certain ((pair.strong hw e _).chime (l 0 z) (r 0 z) xy).ne_zero
    sep hw l r := s.sep.certain ((pair.weak hw e _).sep (l 0 z) (r 0 z) xy).ne_zero
    phase hw m := phase hw e p.stamp.1 p.stamp.2 q.stamp.1 q.stamp.2 m xy }

end

/-!
# Speeds

Close the circuit: speeds for pairing with a Tabs velocity.
Combining this with the automatic criteria above yields the
provider for `Spark.Theory`. In particular the cross proof:

* Snapshot gap `Couple.gap`;
* pose beat `Duet.beat`;
* `Couple.cross`, also using the twist result of `Clearance`.
-/

section
open ZoomCalc DSL Stave Wing Silo Lens
open scoped Filter Matrix

section

variable [Zoom] {ρ : Type}
local notation "V" => (ρ → K)
variable {c d : Cell ρ} {e i : Bool} {B : Bond (ρ → K)} {w : ℝ}

theorem Entry.cheap (hc : Entry c) (hw : w ≤ c.gear.b) : Cheap w (1000*c.gear.b) c :=
  ⟨by rarith [hc.room, hc.width, hw, hc.valid.cap_le], le_rfl⟩

theorem Covers.all {b : ℝ} {P : Tabs.Weather ρ} {test} (h : Covers P b test)
    (iso : ∀ v x, Soft (1000*b) v → Soft (1000*b) x → test v x) (q) (hq : q ∈ P) :
    ∃ v x, test v x ∧ q = Tabs.ray (fun t => (v t, x t)) := by
  by_cases hi : q ∈ Tabs.iso (1000*b)
  · obtain ⟨a, ⟨ha, m⟩, rfl⟩ := hi
    exact ⟨_, _, iso _ _ ⟨ha.fst, fun _ ht => (mem_disc.mp (m ht)).fst⟩
      ⟨ha.snd, fun _ ht => (mem_disc.mp (m ht)).snd⟩, rfl⟩
  exact h q ⟨hq, hi⟩

variable [Finite ρ]

namespace Entry
variable (hc : Entry c) {v : ρ → K} {a : Coord K}
include hc

theorem book [Stave.Theory] (e) :
    Tabs.Keeper.Book c.gear c.nom (wing c e) :=
  Tabs.Keeper.book hc.stave e

omit [Finite ρ] in
theorem center (ha : Bright ((c.half e v).light a)) :
    Shot.Center c.h c.gear (c.shot e v) a :=
  (hc.meets e v).center (full (hc.ink ha))

theorem rate_price [ChargesTheory] (ha : Bright ((c.half e v).light a)) :
    Price (-(10^40*c.h)) ((c.shot e v).rate a) :=
  ((hc.shots e).charges (v := v) (a := a) (full (hc.ink ha))).rate.bound (v, a) mem_disc_self

theorem tempo_low [ChargesTheory] (ha : Bright ((c.half e v).light a)) :
    Low (c.gear.b / 2) (tempo c e v a) :=
  (((hc.rate_price ha).inv (hc.center ha).rate_pos.ne').mul (hc.time ha)).mono
    (by rarith [hc.room, hc.width])

variable [ArcTheory]

theorem run [ChartTheory] [Stave.Theory] [Lens.Theory]
    (ha : Bright ((c.half e v).light a)) :
    vel c e v ((c.half e v).win.pos a) =
      ((c.shot e v).rate a)⁻¹ • (c.shot e v).head 0 a := by
  have eq : (c.shot e v).hit 0 =ᶠ[nhdsZ a] (c.shot e v).chart.pos :=
    Filter.eventually_of_mem (disc_mem_nhdsZ c.h) fun b hb =>
      (hc.center ((hc.escort e).light_shift (c := (v, a)) (z := (v, b)) ha
        ((mem_disc.mp mem_disc_self).pair (mem_disc.mp hb)))).zero
  have f := (Lens.valid ..).formulas ((hc.shots e).solo _) (hc.ink ha)
  rw [Shot.head, difZ_congr eq, ← f.stretch]
  exact (hc.book e).std.vision.velocity_pos (b := ()) (v := v) (bright_pos ha)

end Entry

theorem Couple.full [ArcTheory] [ChargesTheory] {P} (C : Couple c d i B) (hw : 0 ≤ w) (hb : w ≤ c.gear.b)
    (cover : Covers P c.gear.b
      (fun v x => Double w (c.pull v) (d.pull v) i (B.pull v) x)) :
    Full P c d i B w := by
  have eq := C.paired.widths
  have pc := C.fst.cheap hb
  have pd : Cheap w (1000*c.gear.b) d := by rw [eq]; exact C.snd.cheap (eq ▸ hb)
  exact cover.all fun _ _ hv hx =>
    ⟨_, _, _, C.fst.soft_charged hw pc hv hx, C.snd.soft_charged hw pd hv hx,
      C.paired.soft_synced C.fst C.snd hw pc pd hv⟩

/-!
# Snapshot clearance

Here we get gap everywhere, and more precision to quote in pose
arguments. Note that in weak clearance, to test for a thin angle
through the shot displacement one needs alignment not merely at
the encounter coordinates, but nearby as well. Use persistence
and reapply the paired criterion.
-/

section
variable {v : ρ → K} {a b : Coord K}

namespace Couple
variable (r : Couple c d i B)
variable [Stave.Theory]
include r

theorem standard : Tabs.Standard c.gear.b (ray d i) := by
  rw [r.paired.widths]
  exact (r.snd.book i).std

variable [ArcTheory] [ChartTheory]

theorem sound (e) : Tabs.Sounding c.gear (ray d i) c.nom (wing c e) :=
  (r.fst.book e).sounding r.standard

theorem error {z} (h : Encounter c d e i v a) (hz : z ∈ c.gear.band (1/10) (9/10)) :
    High (500*c.gear.b) (speed c d e i v a z - speed c d e i v a 0) :=
  (r.fst.book _).offset_change r.standard h (Tabs.Keeper.in_band r.fst.valid hz)

variable [Lens.Theory]

theorem runs (lb : Bright ((d.half i v).light b)) :
    vel d i v ((d.half i v).win.pos b) = tempo d i v b • (d.shot i v).dir b := by
  rw [r.snd.run lb, r.snd.head lb, tempo, mul_smul]

theorem tempo_eq (lb : Bright ((d.half i v).light b)) :
    tempo d i v b = vel d i v ((d.half i v).win.pos b) 0 := by
  rw [r.snd.run lb]
  rfl

theorem sail_formula
    (m : Bright ((c.half e v).mark c.short a)) (lb : Bright ((d.half i v).light b))
    {x} (ha : (c.half e v).win.pos a = x) (hb : (d.half i v).win.pos b = x) :
    (c.stave v).sail.speed (vel d i v) x =
      sign e / (c.shot e v).tau * (tempo d i v b * (c.shot e v).chime (d.shot i v) a b) := by
  have f := ha ▸ r.fst.freq m
  have u := hb ▸ r.runs lb
  rw [Sail.speed, f, u, smul_dotProduct, dotProduct_smul]
  rfl

theorem sail_low [ChargesTheory] [Hammock.Theory]
    (hw : B.weak = false) {x} (h : Bright (pad d i v x)) (k : Bright ((c.mast v).mark x)) :
    Low (c.gear.b - c.gear.pitch) ((c.stave v).sail.speed (vel d i v) x) := by
  obtain ⟨b, hb, lb⟩ := r.snd.pad_witness h
  obtain ⟨e, a, ha, m⟩ := r.fst.mast_witness k
  rw [r.sail_formula m lb ha hb]
  have ch := (r.paired.strong hw e v).chime m lb (ha.trans hb.symm)
  exact ((r.fst.wave_price _ _).low.mul ((r.snd.tempo_low lb).mul ch)).mono
    (by rarith [r.fst.width, r.fst.fee, r.snd.fee, r.paired.widths])

theorem aligns (hw : B.weak = true)
    (h : Encounter c d e i v a) (lb : Bright ((d.half i v).light b))
    (pos : (c.half e v).win.pos a = (d.half i v).win.pos b) :
    (c.shot e v).Aligns c.gear a (vel d i v)
      (tempo d i v b * ((c.shot e v).time a)⁻¹) := by
  have t : Price (-2*c.gear.b) (tempo d i v b) := by
    rw [r.tempo_eq lb, ← pos]
    exact ((r.sound e).cheap h).apply 0
  have near := (r.paired.weak hw e v).dir h.1 lb pos
  change Price _ (vel d i v ((c.half e v).win.pos a) - _)
  rw [pos, r.runs lb, mul_smul]
  change Price _ (_ - _ • (c.shot e v).dir a)
  rw [← smul_sub, ← neg_sub ( (c.shot e v).dir a)]
  exact (t.smul near.neg).mono (by rarith [r.fst.valid.lt_pitch, r.fst.width])

theorem center
    (l : Bright ((c.half e v).light a)) (lb : Bright ((d.half i v).light b))
    (pos : (c.half e v).win.pos a = (d.half i v).win.pos b) :
    speed c d e i v a 0 = -((c.shot e v).time a *
      (tempo d i v b * (c.shot e v).ring (d.shot i v) a b)) := by
  have u : vel d i v ((c.half e v).win.pos a) = _ := pos.symm ▸ r.runs lb
  change (wing c e v).speed (vel d i v) (c.nom v) 0 a = _
  unfold Wing.speed
  rw [← r.fst.metric e v, r.fst.jac_zero l, r.fst.head l, r.fst.hit_zero l]
  dsimp only
  rw [u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  rfl

variable [Hammock.Theory]

theorem center_low [ChargesTheory] (hw : B.weak = false) (h : Encounter c d e i v a) :
    Low (300*c.gear.b) (speed c d e i v a 0) := by
  obtain ⟨b, hb, lb⟩ := r.snd.pad_witness h.2
  rw [r.center h.1 lb hb.symm]
  have k := (r.paired.strong hw e v).ring h.1 lb hb.symm
  exact ((r.fst.time h.1).mul ((r.snd.tempo_low lb).mul k)).neg.mono
    (by rarith [r.fst.width, r.fst.fee, r.snd.fee, r.paired.widths])

theorem thin (hw : B.weak = true) (h : Encounter c d e i v a) :
    (c.shot e v).Thin c.gear a (vel d i v) := by
  refine Shot.thin (r.sound e) h rfl r.fst.valid (r.paired.tiled hw) ?_ ?_
  · obtain ⟨b, hb, lb⟩ := r.snd.pad_witness h.2
    exact ((r.paired.weak hw e v).sep h.1 lb hb.symm).mono
      (by rarith [r.fst.width, r.fst.fee, r.snd.fee, r.paired.widths])
  · intro a' k
    have h' : Encounter c d e i v a' :=
      (r.sound e).persist h (High.pair (by rw [sub_self]; exact .zero)
        (k.high (by rarith [r.fst.width, r.fst.valid.lt_pitch])))
    obtain ⟨b, hb, lb⟩ := r.snd.pad_witness h'.2
    exact ⟨_, r.aligns hw h' lb hb.symm⟩

theorem gap [ChargesTheory] (hw : w ≤ c.gear.b) (e) :
    ∀ v a, Encounter c d e i v a → Tabs.Gap c.gear w (speed c d e i) v a := by
  apply (r.sound e).snapshot hw
  intro v a h
  cases k : B.weak with
  | false => exact .inl (r.center_low k h)
  | true =>
    change Tabs.ScoutGap _ (fun z => (wing c e v).speed (vel d i v) (c.nom v) z a)
    rw [← r.fst.metric e v]
    exact (r.thin k h).scout ((r.fst.shots e).solo _)

end Couple

end

/-!
# Speeds through poses

We derive the paired pose check, then finish the cross argument
given `Couple` and full pose criteria.

For the speed price in a displaced band one only needs to test
things (normalized angles, time scalings, separation) at central
contacts. But we also need analyticity of the speed through the
actual, displaced contact. This involves an extra pose lift in the
earlier chart, for a challenge position near the original one. It
doesn't matter that one makes different label choices for different
contacts: it's a velocity field on spacetime.
-/

section
open scoped KArith
variable {echo : Bool} {v : K → (ρ → K)} {x : K → K4}
variable {σ τ : Stamps} {a b : Label}
variable [Lens.Theory]

theorem Entry.vel_arc [ChartTheory] [ArcTheory] [Stave.Theory] (hd : Entry d)
    (pb : On d i v x τ b) (lb : Lit (fun t => d.half i (v t)) b) :
    Arc (fun t => vel d i (v t) (x t)) := by
  have pr := hd.probes pb
  have h : Arc (fun t => (d.shot i (v t)).head 0 (b t)) :=
    (show Arc (fun t j => (wing d i (v t)).jac 0 (b t) j 3) from
      fun j => pr.jac hd.portal j 3).congr fun t ht => hd.jac_zero (lb t ht)
  refine ((pr.stretch).smul h).congr fun t ht => ?_
  dsimp only
  rw [← pb.pos t ht, hd.run (lb t ht), (hd.formulas pb ht).stretch]

theorem Entry.hit_arc (hc : Entry c) (xa : Arc x) (pa : On c e v x σ a) (z : K) :
    Arc (fun t => (wing c e (v t)).hit z (a t)) := by
  let f (t) := c.shot e (v t)
  have hm : High (c.gear.pitch/3) (lens.mu (f 0) z) := by
    have k : Price 0 (lens.fold (f 0).port z) := by
      apply Price.one.of_abs_le
      refine (((Lens.valid ..).fold ((hc.shots e).solo _)).small z).trans ?_
      rw [abs_one]
      karith [(hc.meets e (v 0)).port_small]
    exact ((hc.meets e (v 0)).tau.price.mul k).high
      (by rarith [hc.valid.lt_pitch, hc.width])
  obtain ⟨s, ds, rt, j⟩ := pa.hazy.route
  have h := (j 1 ⟨zero_le_one, le_rfl⟩).hit High.zero hm
  refine (h.add xa).congr fun t ht => ?_
  have p : (f t).hit 0 (a t) = x t :=
    ((hc.meets e _).center (full (pa.hazy.ink ht))).zero.trans (pa.pos t ht)
  change ((f t).hit _ _ - (f t).hit _ _) + x t = ((c.stave (v t)).wing e).hit z (a t)
  rw [rt.finish ht, Prod.mk.eta, add_zero, p, sub_add_cancel, (hc.formulas pa ht).hit]
  rw [show lens.mu (c.shot e (v t)) z = lens.mu (f 0) z by
    rw [Mechanism.mu, (hc.shots e).tau (v t) (v 0), (hc.shots e).port (v t) (v 0)]
    rfl]

omit [Finite ρ] [Lens.Theory] in
theorem Pose.rate (P : Pose d w echo v x τ)
    (pb : On d i v x τ b) (lb : Lit (fun t => d.half i (v t)) b) :
    Certain w (fun t => (d.shot i (v t)).rate (b t)) := by
  by_cases hw : 0 < w
  · exact (P.charged.cut i pb).rate hw lb
  · obtain ⟨p, h⟩ := pb.hazy.rate.exact
    exact ⟨p, h, fun k => (hw k).elim⟩

omit [Finite ρ] [Lens.Theory] in
theorem Pose.tempo (P : Pose d w echo v x τ)
    (pb : On d i v x τ b) (lb : Lit (fun t => d.half i (v t)) b) :
    Certain w (fun t => Spark.tempo d i (v t) (b t)) :=
  (P.rate pb lb).inv.mul ((P.charged.cut i pb).time lb)

structure Duet (c d : Cell ρ) (i : Bool) (B : Bond V) (w : ℝ)
    (echo : Bool) (v : K → V) (x : K → K4) (σ τ : Stamps) : Prop where
  couple : Couple c d i B
  left : Pose c w echo v x σ
  right : Pose d w echo v x τ
  sync : Synced w (c.pull v) (d.pull v) i (B.pull v) x σ τ
  nonneg : 0 ≤ w
  le : w ≤ c.gear.b

variable [Hammock.Theory] [ArcTheory] [ChartTheory] [Stave.Theory] [ChargesTheory]

namespace Duet
variable (P : Duet c d i B w echo v x σ τ)
include P

/-- Pose price estimate, purely via centered contacts. -/
theorem speed_certain
    (pa : On c e v x σ a) (la : Lit (fun t => c.half e (v t)) a)
    (pb : On d i v x τ b) (lb : Lit (fun t => d.half i (v t)) b)
    (enc : ∀ t ∈ delta, Encounter c d e i (v t) (a t))
    {z} (hz : z ∈ c.gear.band (1/10) (9/10)) :
    Certain w (fun t => speed c d e i (v t) (a t) z) := by
  let hc := P.couple.fst
  have s := P.sync e pa pb
  have T := (P.left.charged.cut e pa).time la
  have S := P.right.tempo pb lb
  have pos (t) (ht : t ∈ delta) := (pa.pos t ht).trans (pb.pos t ht).symm
  cases k : B.weak with
  | false =>
    have h : Certain w (fun t => speed c d e i (v t) (a t) 0) :=
      ((Certain.const w (neg_ne_zero.mpr one_ne_zero)).mul
        (T.mul (S.mul (s.ring k la lb)))).congr fun t ht => by
          dsimp only
          rw [neg_one_mul]
          exact (P.couple.center (la t ht) (lb t ht) (pos t ht)).symm
    have err (t) (ht : t ∈ delta) := P.couple.error (enc t ht) hz
    have n := enc _ zero_mem_delta
    apply h.change P.nonneg (p := 300*c.gear.b)
    · rw [← add_sub_cancel (speed c d e i (v 0) (a 0) 0) (speed c d e i (v 0) (a 0) z)]
      exact (P.couple.center_low k n).add
        ((err _ zero_mem_delta).mono (by rarith [hc.width]))
    exact fun t ht => (err t ht).mono (by rarith [hc.width, P.le])
  | true =>
    have solved (t) (ht : t ∈ delta) : Resolved c.gear (c.shot e (v t)) (wing c e (v t))
        (a t) (vel d i (v t)) :=
      (Lens.valid ..).resolved ((hc.shots e).solo _) (P.couple.thin k (enc t ht))
    have tz := hz
    have tile := P.couple.paired.tiled k
    rw [Gear.band, ite_eq_left tile] at tz
    obtain ⟨n, hn, z1, z2⟩ := tz
    have zp : 0 < z - n := by karith [hc.valid.port_pos, z1]
    have hzn : z - n ∈ c.gear.portal := by
      rw [Gear.portal, ite_eq_left tile]
      exact ⟨by karith [hc.valid.port_pos, zp], by karith [hc.valid.port_pos, z2]⟩
    have cst := Certain.const w
      (pow_ne_zero 2 (mul_ne_zero (hc.meets e (v 0)).tau.ne_zero zp.ne'))
    obtain ⟨p, hp, num, _⟩ := (solved _ zero_mem_delta).band hz
    change Certain w (fun t => (wing c e (v t)).speed (vel d i (v t)) (c.nom (v t)) z (a t))
    simp_rw [← hc.metric e]
    refine ((cst.mul (S.mul T.inv)).mul (s.sep k la lb)).change P.nonneg num.low (fun t ht => ?_)
    rw [← (hc.shots e).tau (v t) (v 0)]
    exact ((solved t ht).expansion
      (P.couple.aligns k (enc t ht) (lb t ht) (pos t ht)) hn hzn).high
        (by rarith [hc.width, hc.valid.lt_pitch, P.le, hp.2])

theorem check
    (pa : On c e v x σ a) (la : Lit (fun t => c.half e (v t)) a)
    (ha : Stays c e echo v a) {z} (hz : z ∈ c.gear.band (1/10) (9/10)) :
    Tabs.Check Tabs.arc w (fun t => pad d i (v t) ((wing c e (v t)).hit z (a t)))
      (fun t => speed c d e i (v t) (a t) z) := by
  let y (t) := (wing c e (v t)).hit z (a t)
  let hc := P.couple.fst
  have close (t) (ht : t ∈ delta) : High (1000*c.gear.b) (y t - x t) := by
    rw [← pa.pos t ht]
    exact ((P.couple.sound e).hit (la t ht) z).high
      (by rarith [hc.width, hc.valid.lt_pitch])
  have L : Vent d i echo v y τ :=
    P.right.vent_of_near i (hc.hit_arc P.left.charged.arc pa z)
      (P.couple.paired.widths ▸ close) fun k => ha k z
  refine ⟨Or.inr L.pad_quiet, fun hb => ?_⟩
  obtain ⟨b', pb', lb', _⟩ := L.pad_place hb
  have arc : Arc (fun t => speed c d e i (v t) (a t) z) := by
    change Arc (fun t => (wing c e (v t)).speed _ (c.nom (v t)) _ _)
    simp_rw [← hc.metric e]
    exact Shot.Along.speed (u := fun t => vel d i (v t))
      (hc.solo_path _ _) pa.hazy.toAlong hz (P.couple.snd.vel_arc pb' lb')
  have bg (t) (ht : t ∈ delta) : Bright (pad d i (v t) (x t)) := by
    have n : High c.gear.b ((v t, y t) - (v t, x t)) :=
      High.pair (by rw [sub_self]; exact .zero) ((close t ht).mono (by rarith [hc.width]))
    exact ((P.couple.sound e).pad n).mpr ((quiet_bright ht L.pad_quiet).mpr hb)
  obtain ⟨b, pb, lb, _⟩ := (P.right.vent i).pad_place (bg _ zero_mem_delta)
  have enc (t) (ht : t ∈ delta) : Encounter c d e i (v t) (a t) :=
    ⟨la t ht, show Bright (pad d i (v t) ((c.half e (v t)).win.pos (a t))) from
      (pa.pos t ht).symm ▸ bg t ht⟩
  exact ⟨arc, (P.speed_certain pa la pb lb enc hz).firm arc⟩

theorem beat :
    Tabs.Beat Tabs.arc c.gear w x (fun t => c.nom (v t))
      (fun t => c.stave (v t)) (fun t => c.mast (v t)) (fun t => (ray d i (v t)).chart)
      (fun t => vel d i (v t)) (fun t => riding B (v t)) where
  wing e _ hz h := by
    obtain ⟨a, p, l, k⟩ := (P.left.vent e).pad_place h
    exact ⟨a, fun t ht => ⟨l t ht, p.pos t ht⟩, P.check p l k hz⟩
  sail h := by
    cases k : B.weak with
    | true =>
      exact .inl fun _ _ _ => ite_eq_left k
    | false =>
      refine Or.inr ⟨Or.inr (P.right.vent i).pad_quiet, fun hb => ?_⟩
      obtain ⟨e, a, pa, m⟩ := P.left.mark_place h
      obtain ⟨b, pb, l, _⟩ := (P.right.vent i).pad_place hb
      have q : Certain w (fun t => (c.stave (v t)).sail.speed (vel d i (v t)) (x t)) :=
        ((P.couple.fst.wave_certain e w v).mul
          ((P.right.tempo pb l).mul ((P.sync e pa pb).chime k m l))).congr fun t ht =>
            (P.couple.sail_formula (m t ht) (l t ht) (pa.pos t ht) (pb.pos t ht)).symm
      have arc := (P.couple.fst.freq_arc pa m).dotZ (P.couple.snd.vel_arc pb l)
      exact ⟨arc, q.firm arc⟩

end Duet

theorem Couple.cross [ElemTheory] [IntegrationTheory]
    {P} (R : Couple c d i B) (j : Full P c d i B w) (hw : 0 ≤ w) (hb : w ≤ c.gear.b) :
    Tabs.Cross P c.gear w c.nom c.stave c.mast (fun v => (ray d i v).chart) (vel d i) := by
  have hP : Tabs.Weather.Valid P := by
    intro q h; obtain ⟨_, _, _, rfl⟩ := j q h; exact Tabs.arc_legal
  refine ⟨riding B, {
    coeff := hP.const (riding B 0 0)
    decide := fun _ _ => by unfold riding; split; exact Or.inr rfl; exact Or.inl rfl
    holds := fun h => R.holds h
    twist := fun h => R.twist hP j h
    sail := fun h m k => R.sail_low (by
      by_contra z
      rw [riding, ite_eq_left (Bool.eq_true_of_not_eq_false z)] at k
      exact one_ne_zero k) h m
    gap := fun e _ _ h k => R.gap hb e _ _ ⟨h, k⟩
    checks := ?_ }⟩
  intro q h
  obtain ⟨v, x, ⟨echo, σ, τ, ha, hb', s⟩, rfl⟩ := j q h.1
  have duet : Duet c d i B w echo v x σ τ :=
    ⟨R, ⟨R.fst, ha⟩, ⟨R.snd, hb'⟩, s, hw, hb⟩
  exact duet.beat

end

end

theorem socket [ArcTheory] [IntegrationTheory] [ElemTheory] [Stave.Theory] [ChartTheory]
    [Hammock.Theory] [Lens.Theory] [ChargesTheory] : Spark.Theory where
  solo h hw hb k q hq := by
    obtain ⟨_, _, ⟨_, _, cut⟩, rfl⟩ :=
      k.all (fun _ _ hv hx => ⟨_, _, h.soft_charged hw (h.cheap hb) hv hx⟩) q hq
    exact Pose.seen ⟨h, cut⟩
  cross p hc hd hw hb k :=
    let c := Couple.mk hc hd p
    c.cross (c.full hw hb k) hw hb
  charged h := h.soft_charged
  synced p hc hd hw pc pd hv _ := p.soft_synced hc hd hw pc pd hv
  quiet hc le hv _ := hc.soft_quiet le hv
  single h r w x := ⟨_, _, h.echo r w x⟩
  double p := p.echo

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Spark.socket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Spark
