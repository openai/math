module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.VacuumTraceComparison
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StateSync
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cubic
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity

/-!
# Stability through a trial

Besides estimates, through the trial recipe (`Driver`) we propagate:

* analytic disc dependence,
* reality on the disc,
* synchronization across the seam.

All are stable under packet arithmetic, differentiation, vertical
operators, valid vacuum reads. To treat them together, work with
a pair of discs of trial data synchronized on the seam. (Of course
a single trial may also be treated this way.) See `Pair` and the
propagation steps through to `fire_wall`, `fire_lane`. Applied in
`Solve` to the old and preview trials.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FocusingFixedPoint
open Analysis.AsymptoticField Memory Packet
open scoped FastPack
variable [Scale]

/-! ## Stability calculus -/

section
variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}

/-- A pair of real discs agreeing on the starting seam. -/
structure Stable (f : Bool → 𝓡 → Packet b) : Prop where
  disc k : Disc (f k)
  real k {t} : ‖t‖ < 1 → IsSelfAdjoint (f k t)
  sync {t} : ‖t‖ < 1 → Sync seam (f false t) (f true t)

namespace Stable

theorem const {x : Packet b} (h : IsSelfAdjoint x) : Stable (fun _ _ => x) :=
  ⟨fun _ => .const x, fun _ {_} _ => h, fun _ => .refl⟩

theorem zero : Stable (fun _ _ => (0 : Packet b)) :=
  const (star_zero _)

variable {f g : Bool → 𝓡 → Packet b}

theorem add (h : Stable f) (i : Stable g) : Stable (fun k t => f k t + g k t) :=
  ⟨fun k => (h.disc k).add (i.disc k),
   fun k {_} ht => (h.real k ht).add (i.real k ht), fun ht => (h.sync ht).add (i.sync ht)⟩

theorem sub (h : Stable f) (i : Stable g) : Stable (fun k t => f k t - g k t) :=
  ⟨fun k => (h.disc k).sub (i.disc k),
   fun k {_} ht => (h.real k ht).sub (i.real k ht), fun ht => (h.sync ht).sub (i.sync ht)⟩

theorem mul (h : Stable f) (i : Stable g) : Stable (fun k t => f k t * g k t) :=
  ⟨fun k => (h.disc k).mul (i.disc k),
   fun k {_} ht => (h.real k ht).mul (i.real k ht), fun ht => (h.sync ht).mul (i.sync ht)⟩

theorem neg (h : Stable f) : Stable (fun k t => -f k t) :=
  ⟨fun k => (h.disc k).neg, fun k {_} ht => (h.real k ht).neg, fun ht => (h.sync ht).neg⟩

theorem sq (h : Stable f) : Stable (fun k t => (f k t)^2) := by
  simpa only [pow_two] using h.mul h

theorem inv (h : Stable f) (hs : ∀ k t, ‖t‖ < 1 → ‖f k t - 1‖ < 1) :
    Stable (fun k t => Ring.inverse (f k t)) :=
  ⟨fun k => (h.disc k).inverse (hs k), fun k {_} ht => (h.real k ht).ringInverse,
   fun ht => (h.sync ht).inverse (near_unit (hs _ _ ht)) (near_unit (hs _ _ ht))⟩

private theorem map_sqrt {R S : Type}
    [NormedCommRing R] [IsUltrametricDist R]
    [NormOneClass R] [NormedAlgebra 𝓒 R] [CompleteSpace R]
    [NormedCommRing S] [IsUltrametricDist S]
    [NormOneClass S] [NormedAlgebra 𝓒 S] [CompleteSpace S]
    (r : R →+* S) (hr : ∀ x, ‖r x‖ ≤ ‖x‖) {x : R} (hx : ‖x - 1‖ < 1) :
    r (Cub.sqrt x) = Cub.sqrt (r x) := by
  have h {x} (h : ‖x - 1‖ < 1) : ‖r x - 1‖ < 1 := by simpa using (hr _).trans_lt h
  refine sub_left_inj.mp (Cub.sq_inj (h ((Cub.norm_sqrt_sub_one hx).trans_lt hx))
    ((Cub.norm_sqrt_sub_one (h hx)).trans_lt (h hx)) ?_)
  rw [add_sub_cancel, add_sub_cancel, ← map_pow, Cub.sq_sqrt hx, Cub.sq_sqrt (h hx)]

theorem sqrt (h : Stable f) (hs : ∀ k t, ‖t‖ < 1 → ‖f k t - 1‖ < 1) :
    Stable (fun k t => Cub.sqrt (f k t)) where
  disc k := Cub.disc_sqrt (h.disc k) (hs k)
  real k {_} ht := by
    exact (map_sqrt (starRingEnd _) (fun _ => (norm_star _).le) (hs k _ ht)).trans
      (congrArg Cub.sqrt (h.real k ht).star_eq)
  sync ht := .of_ev fun x hx hy he => by
    rw [map_sqrt _ (norm_ev_le x) (hs _ _ ht), map_sqrt _ (norm_ev_le x) (hs _ _ ht),
      (h.sync ht).ev_eq x hx hy he]

theorem op (h : Stable f) (L : Packet b →L[𝓒] Packet b)
    (hr : ∀ x, L (star x) = star (L x))
    (hs : ∀ {x y}, Sync seam x y → Sync seam (L x) (L y)) :
    Stable (fun k t => L (f k t)) where
  disc k := (h.disc k).cmap L
  real k {_} ht := (hr _).symm.trans (congrArg _ (h.real k ht))
  sync ht := hs (h.sync ht)

theorem dt (h : Stable f) : Stable (fun k t => dt (f k t)) :=
  h.op _ (pd_star _) fun i => i.dt seam_open

theorem dz (h : Stable f) : Stable (fun k t => dz (f k t)) :=
  h.op _ (pd_star _) fun i => i.dz

theorem da (h : Stable f) : Stable (fun k t => da (f k t)) :=
  h.op _ da_star fun i => i.da

theorem red (h : Stable f) : Stable (fun k t => red (f k t)) :=
  h.op _ (fun _ => red_star _) fun i => i.red

theorem gz (h : Stable f) : Stable (fun k t => gz (f k t)) :=
  h.op _ (fun _ => gz_star _) fun i => i.gz

end Stable
end

namespace Stable
variable {f : Bool → 𝓡 → Sea}

theorem inject (h : Stable f) : Stable (fun k t => inject (f k t)) where
  disc k := (h.disc k).cmap _
  real k {_} ht := (vert_inject.star _).symm.trans (congrArg _ (h.real k ht))
  sync ht := (h.sync ht).liftY.liftQ

private theorem inertia (h : Stable f) : Stable (fun k t => inertia (f k t)) := by
  refine h.op _ (fun x => ?_) (fun i => ?_)
  · rw [inertia_apply, inertia_apply, star_smul, star_trivial (2 : 𝓡), star_sub, mean_star, am_star]
  · rw [inertia_apply, inertia_apply]
    exact (i.mean.sub (fun j => (i j).smul _)).smul _

theorem elastic (h : Stable f) : Stable (fun k t => elastic (f k t)) :=
  h.dt.dt.inertia.sub ((const (x := stiffness) stiff_profile.real).mul h.red.red.dz.dz)

variable {p : Bool → 𝓡 → Bulk} (i : ∀ b j, Stable (fun k t => p k t b j))
include i

theorem disc_bulk (k) : Disc (p k) :=
  Disc.pi₂ fun b j => (i b j).disc k

theorem real_bulk (k) {t} (ht : ‖t‖ < 1) : IsSelfAdjoint (p k t) :=
  funext fun b => funext fun j => (i b j).real k ht

theorem total : Stable (fun k t => totalV (p k t)) where
  disc k := (disc_bulk i k).cmap totalV
  real k {_} ht := (total_star _).symm.trans (congrArg _ (real_bulk i k ht))
  sync ht := .totalV fun b j => (i b j).sync ht

theorem mount (b j) : Stable (fun k t => mount (p k t) b j) where
  disc k := ((disc_bulk i k).cmap HarmonicTransfer.mount).apply₂ b j
  real k {_} ht := ((vert_mount b j).star _).symm.trans
    (congrArg (fun x => HarmonicTransfer.mount x b j) (real_bulk i k ht))
  sync ht := .mount (fun _ _ => (i ..).sync ht) b j

end Stable

/-! ## Real traces -/

private theorem real_trace {x : Sea} (h : IsSelfAdjoint x) :
    IsSelfAdjoint (traceD x) := by
  rw [IsSelfAdjoint, traceD.formula, algebraMap_smul, star_add, star_smul, star_trivial U,
    ← pd_star, ← pd_star, h.star_eq]

-- Standard data for using the nominal laws on trials
variable [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly]
  [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]
variable [ExRad]

namespace Bond

variable [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]
    {w : Wind} {p : ProfileData} (z : Bond w p)
include z

theorem clear_ψ (e) : IsSelfAdjoint (p.ψ e) :=
  IsSelfAdjoint.add (((z.normal e).qualitative (z.shape e)).pot e).real
    (z.incident e).incPot.real

theorem clear_bern (e) : IsSelfAdjoint (p.bern e) := by
  have v (d) : IsSelfAdjoint (p.vel e d) :=
    IsSelfAdjoint.add (((z.normal e).qualitative (z.shape e)).vel e d).real
      ((z.incident e).incVel d).real
  have y : IsSelfAdjoint (p.y e) := (z.shape e).real
  have half : IsSelfAdjoint (Cub.half : Sea) := by
    simp [IsSelfAdjoint, Cub.half, Algebra.algebraMap_eq_smul_one]
  rw [ProfileData.bern, quad_formula]
  exact (((v .w).mul (real_trace y)).sub (half.mul ((v .z).pow 2))).sub
    (y.mul (((v .a).pow 2).add ((v .w).pow 2)))

theorem clear_pressure (e) : IsSelfAdjoint (p.pressure e) := by
  rw [p.pressure_eq]
  exact (real_trace (z.clear_ψ e)).neg.add
    ((red_star _).symm.trans (congrArg _ (z.clear_bern e)))

end Bond

/-! ## A pair of trial discs -/

/-- Stability of the data entering the recipe. -/
structure Pair (w : 𝓡 → Wind) (p : Bool → 𝓡 → ProfileData) where
  bond (k t) : ‖t‖ < 1 → Bond (w t) (p k t)
  ground (b i) : Stable (fun _ t => (w t).ground b i)
  base (j) : Stable (fun k t => (p k t).base j)
  weight (b i) : Stable (fun k t => (p k t).weight b i)
  X : Stable (fun k t => (p k t).X)
  seed (j b i) : Stable (fun k t => (p k t).seed j b i)

omit [Nominal] [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts]
    [Theory] [ExRad] in
theorem Stable.rest (b i) : Stable (fun _ _ => rest b i) :=
  Stable.const (atlas b i).star_proto

omit [LayoutBounds] [WideOnly] [NomFacts] [Theory] [ExRad] in
theorem Stable.nominal_u (b i) : Stable (fun _ _ => nominal.u b i) :=
  Stable.const (NominalLaw.law.single_u b i).real

namespace Pair
variable [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]
    {w : 𝓡 → Wind} {p : Bool → 𝓡 → ProfileData} (z : Pair w p) (b : Block) (i : Strip)
include z

section

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory] [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]

theorem disc (k) : Disc (p k) :=
  ((Disc.pi fun j => (z.base j).disc k).prodMk (Stable.disc_bulk z.weight k)).prodMk
    (z.X.disc k |>.prodMk (Disc.pi fun j => Stable.disc_bulk (z.seed j) k))

theorem m : Stable (fun k t => (p k t).m b i) := z.seed .m b i

theorem u : Stable (fun k t => (p k t).u b i) := z.seed .u b i

theorem l : Stable (fun k t => (p k t).l b i) := z.seed .l b i

theorem wx : Stable (fun k t => (p k t).wx b i) := z.seed .wx b i

theorem wa : Stable (fun k t => (p k t).wa b i) := z.seed .wa b i

theorem N : Stable (fun k t => (p k t).N) :=
  Stable.total z.m

theorem J : Stable (fun k t => (p k t).J) :=
  Stable.total fun b i => (z.m b i).mul (z.u b i)

theorem y (e) : Stable (fun k t => (p k t).y e) := by
  have a := (z.base .y).add z.X.red
  cases e
  · exact a.sub z.N
  · exact a

theorem Y : Stable (fun k t => (p k t).Y b i) := by
  simp only [ProfileData.Y, Pi.add_apply, liftV_apply]
  exact (z.y .inner).inject.add (Stable.mount z.m b i)

theorem twoY : Stable (fun k t => 2 * (p k t).Y b i) :=
  (Stable.const (x := 2) (star_ofNat _)).mul (z.Y b i)

end

omit [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem inv : Stable (fun k t => (p k t).inv b i) :=
  (z.twoY b i).inv (fun k t ht => (z.bond k t ht).Y_norm b i)

omit [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem v : Stable (fun k t => (p k t).v b i) :=
  (z.l b i).mul (z.inv b i)

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]
  [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem along {f} (h : Stable f) : Stable (fun k t => (p k t).along b i (f k t)) :=
  ((z.wx b i).mul h.dz).add ((z.wa b i).mul h.da)

omit [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem D {f} (h : Stable f) : Stable (fun k t => (p k t).D b i (f k t)) :=
  (h.dt.add ((z.u b i).mul h.dz)).add ((z.v b i).mul h.da)

omit [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem adv {f} (h : Stable f) :
    Stable (fun k t => (p k t).adv b i (f k t)) :=
  (((z.u b i).sub (Stable.rest b i)).mul h.dz).add ((z.v b i).mul h.da)

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]
  [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem slope : Stable (fun k t => (p k t).slope b i) :=
  z.along b i (z.Y b i)

section

omit [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize]

theorem square : Stable (fun k t => (p k t).square b i) :=
  (((z.slope b i).sq.mul (z.inv b i)).add
    (z.wx b i).sq).add ((z.twoY b i).mul (z.wa b i).sq)

theorem k : Stable (fun k t => (p k t).k b i) :=
  ((z.square b i).inv (fun k t ht => (z.bond k t ht).square_norm b i)).sqrt
    (fun k t ht => (z.bond k t ht).inv_square_norm b i)

theorem forceR : Stable (fun k t => (p k t).forceR b i) := by
  have k := z.k b i
  have h := (z.slope b i).mul (z.inv b i)
  exact (z.weight b i).mul
    (((z.along b i (k.mul h)).add (k.mul h.sq)).sub
      (k.mul (z.wa b i).sq))

theorem forceZ : Stable (fun k t => (p k t).forceZ b i) :=
  (z.weight b i).mul (z.along b i ((z.k b i).mul (z.wx b i)))

theorem forceA : Stable (fun k t => (p k t).forceA b i) :=
  (z.weight b i).mul (z.along b i
    (((z.twoY b i).mul (z.k b i)).mul (z.wa b i)))

theorem net : Stable (fun k t => (p k t).net b i) := by
  have s := z.inv b i
  have d := z.D b i (z.Y b i)
  exact ((((z.D b i d).mul s).sub (d.mul s).sq).sub
    (z.v b i).sq).sub (z.forceR b i)

theorem g : Stable (fun k t => (p k t).g b i) :=
  ((z.m b i).mul (z.net b i)).neg

theorem G : Stable (fun k t => (p k t).G) := Stable.total z.g

theorem field (j) : Stable (fun k t => (p k t).field j b i) := by
  cases j
  · exact z.u b i
  · exact z.v b i
  · exact .zero
  · exact z.m b i
  · exact z.Y b i
  · exact z.wx b i
  · exact z.wa b i
  · exact .zero
  · exact z.k b i
  · exact z.weight b i

end

omit [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual]
    [ExteriorPotential.LowSize] in
private theorem valid (k t) (ht : ‖t‖ < 1) : (p k t).edge.Valid (p k t).base :=
  fun e => ((z.bond k t ht).shape e).valid

omit [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual]
    [ExteriorPotential.LowSize] in
private theorem f_disc (e k) : Disc (fun t => (p k t).f e) := by
  have a := ((z.base (.f e)).disc k).add
    (((z.X.disc k).cmap dt).add ((Disc.const U).smul ((z.X.disc k).cmap dz)))
  have err := (ExteriorPotential.inc_disc ((z.y e).disc k) ((z.base (.pot e)).disc k)
    ((z.base (.normal e)).disc k) (fun t ht => z.valid k t ht e)).incCorr
  cases e
  · exact (a.add (ContinuationToEmission.disc_current (z.N.disc k) (z.J.disc k))).add err
  · exact (a.add (.const 0)).add err

omit [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw] [NomFacts] [Theory]
    [ExRad] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
private theorem edge_sync {t} (ht : ‖t‖ < 1) :
    (p false t).edge.Sync seam (p true t).edge := by
  intro j
  cases j
  · exact z.X.sync ht
  · exact z.N.sync ht
  · exact z.J.sync ht
  · exact .refl
  · exact .refl
  · exact .refl

variable [ExteriorPotential.SliceAPI]

theorem pressure (e) : Stable (fun k t => (p k t).pressure e) where
  disc k := ExteriorPotential.fullPressure_disc e ((z.y e).disc k) (z.f_disc e k)
    ((z.base _).disc k) ((z.base _).disc k) (fun t ht => z.valid k t ht e)
  real k {_} ht := (z.bond k _ ht).clear_pressure e
  sync {t} ht := (z.edge_sync ht).pressure (fun j => (z.base j).sync ht)
    (z.valid false t ht) (z.valid true t ht) seam_open e

theorem pz : Stable (fun k t => (p k t).pz b i) :=
  (z.pressure .inner).gz.inject.add ((Stable.mount z.g b i).dz)

theorem pa : Stable (fun k t => (p k t).pa b i) :=
  (z.pressure .inner).da.inject.add (Stable.mount z.g b i).da

theorem kickU :
    Stable (fun k t => (p k t).kickU b i) :=
  (z.forceZ b i).sub (((z.adv b i (z.u b i)).add (z.pz b i)).add
    ((z.net b i).mul ((z.Y b i).dz)))

theorem kickL :
    Stable (fun k t => (p k t).kickL b i) :=
  (z.forceA b i).sub (((z.adv b i (z.l b i)).add (z.pa b i)).add
    ((z.net b i).mul (z.Y b i).da))

omit [ExteriorPotential.SliceAPI] [ExRad] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem kickX : Stable (fun k t => (p k t).kickX b i) :=
  (z.along b i (z.u b i)).sub (z.adv b i (z.wx b i))

omit [ExteriorPotential.SliceAPI] [ExRad] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] in
theorem kickA : Stable (fun k t => (p k t).kickA b i) :=
  (z.along b i (z.v b i)).sub (z.adv b i (z.wa b i))

theorem gap : Stable (fun k t => (p k t).gap) :=
  ((z.pressure .inner).add z.G.red).sub (z.pressure .outer)

theorem fire_wall : Stable (fun k t => ((w t).fire (p k t)).1) :=
  z.X.elastic.sub z.gap

theorem fire_lane (j) : Stable (fun k t => ((w t).fire (p k t)).2 j b i) := by
  have U := Stable.nominal_u b i
  have r := Stable.rest b i
  cases j
  · have h : Stable (fun _ _ => free b i (nominal.u b i)) := by
      rw [free_eq]
      exact U.dt.add (r.mul U.dz)
    exact (z.kickU b i).sub h
  · exact z.kickL b i
  · exact z.kickX b i
  · exact z.kickA b i
  · exact ((z.m b i).mul ((z.u b i).sub r)).sub ((z.ground b i).mul (U.sub r))
  · exact (z.m b i).mul (z.v b i)

/-! ### Playing the data -/

theorem wall (j) : Stable (fun k t => (p k t).wall 0 j) := by
  cases j
  · exact z.X
  · exact z.N
  · exact z.J
  · exact z.G
  · exact z.pressure .inner
  · exact .zero

omit z [Layout] [LayoutBounds] [Nominal] [Challenge] [WideOnly] [KPop] [DPop]
  [PadPop] [NominalLaw] [NomFacts] [Theory] [ExRad] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [ExteriorPotential.LowSize] [ExteriorPotential.SliceAPI] in
private theorem wall_defect (q : ProfileData) (R : Sea)
    {j} (h : j ≠ ContinuationToEmission.WallVar.defect) : q.wall R j = q.wall 0 j := by
  cases j <;> first | rfl | exact (h rfl).elim

private theorem wall_disc (k) {R} (h : Disc R) :
    Disc (fun t => (p k t).wall (R t)) := by
  refine .pi fun j => ?_
  by_cases hj : j = .defect
  · subst j; exact h
  exact ((z.wall j).disc k).congr fun _ _ => (wall_defect _ _ hj).symm

theorem plays (k) : ProfileData.Plays (p k) where
  field j := .pi₂ fun b i => (z.field b i j).disc k
  wall _ := z.wall_disc k
  state _ h := (z.wall_disc k h).prodMk (.pi fun j =>
    .pi₂ fun b i => ((z.field b i j).disc k).cmap play)

theorem cut_state {t} (ht : ‖t‖ < 1) (R) :
    ((p false t).state R).Sync seam ((p true t).state (cut * R)) where
  wall := by
    intro j
    change Sync seam ((p false t).wall _ _) ((p true t).wall _ _)
    by_cases hj : j = .defect
    · subst j
      change Sync seam R (cut * R)
      simpa only [one_mul] using cut_one.symm.mul (Sync.refl (f := R))
    rw [wall_defect _ R hj, wall_defect _ (cut * R) hj]
    exact (z.wall j).sync ht
  layer j b i := ((z.field b i j).sync ht).playQ

end Pair

omit [WideOnly] [NomFacts] [Theory] [ExRad] in
theorem stable_ground {w : 𝓡 → Wind} (hw : Disc w)
    (g : ∀ t, ‖t‖ < 1 → (w t).Good) (b i) :
    Stable (fun _ t => (w t).ground b i) := by
  have h : Stable (fun _ t => (w t).boost b i) :=
    ⟨fun _ => hw.snd.snd.fst.apply₂ b i,
     fun _ {t} ht => congrFun (congrFun (g t ht).real_boost b) i, fun _ => .refl⟩
  exact (Stable.const (NominalLaw.law.single_m b i).real).add h

/-- In particular, propagate reality on an individual trial. -/
def Bond.pair {w p} (z : Bond w p) : Pair (fun _ => w) (fun _ _ => p) where
  bond _ _ _ := z
  ground := stable_ground (.const w) (fun _ _ => z.good)
  base j := .const (z.real_base j)
  X := .const z.real_X
  seed j b i := .const (congrFun (congrFun (z.real_seed j) b) i)
  weight b i := .const (congrArg (fun p : ProfileData => p.weight b i) z.real)

end HarmonicTransfer.FocusingFixedPoint

end

end OAI.MathematicalPhysics.NavierStokes
