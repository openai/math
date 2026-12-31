module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Beacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Stitch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Forge.Global
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Engine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Excitation

ADS: we build the probe families used in
the determinant argument. A pattern of density from the disk has
excellent price of divergence in our units: calculated in the
meridian profiles, its ordinary divergence is already zero and
the required Christoffels are small by our choice of limiting
Kerr metric and choice to work in two nearly null directions.

Complete this pattern by transport in the disks for exact conservation
even with metric variation. For this we set up a fixed point for
the completion; mere size estimates on the RHS promote to contraction
by arcs, and arcs through the family follow similarly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open Glide Stage T.Round ZoomCalc Ell Bridge EE.Spot
open Cal Ell.Solver Stage.Solver Ell.Solver.Stitch

variable [Request] [Design] [Block]

namespace Bolt
open Det.Flat ZoomCalc.Flat Ell.Orbit Round.Frame Matrix

omit [Request] [Design] [Block] in
lemma parts (i : Fin 4) : (∃ j, i = fib j) ∨ ∃ j, i = bas j := by
  fin_cases i
  · exact .inl ⟨0, rfl⟩
  · exact .inl ⟨1, rfl⟩
  · exact .inr ⟨0, rfl⟩
  · exact .inr ⟨1, rfl⟩

lemma null (j : Fin 2) (k : Fin 2) :
    (mark iso).2 k (fib j) (fib j) = 0 := by
  fin_cases k
  · change _ * iso _ _ = 0
    fin_cases j <;> exact mul_zero _
  · rfl

lemma dm_null [ArcTheory] {E : Profile} {y p}
    (h : HolAt E (bot2 y)) (u : Price p (dataAt E (bot2 y) - mark iso))
    (i j) : Price p (dm (station E) y i (fib j) (fib j)) := by
  rcases parts i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [static_station]; exact Price.zero
  · have v : Price p (((dataAt E (bot2 y)).2 k) (fib j) (fib j) - (mark iso).2 k (fib j) (fib j)) :=
      u.2 k _ _
    rw [null, sub_zero] at v
    rw [dm_apply]
    change Price p (difZ (fun t => E (bot2 t) _ _) y _)
    rw [(((data_bot k).comp h).entryZ _ _).difZ]
    exact v

lemma nd_iso : ND iso :=
  ⟨iso_price, by
    rw [iso, ← panel_diag, panel_det, det_one, mul_one, det_fin_two]
    change ExactPrice _ ((0 : K) * 0 - 1 * 1); simp only [zero_mul, one_mul, zero_sub]; zprice []⟩

lemma christ_null [ArcTheory] {E : Profile} {y p} (hp : 0 < p)
    (h : HolAt E (bot2 y)) (u : Price p (dataAt E (bot2 y) - mark iso)) (i j) :
    Price p (christ (station E) y i (fib j) (fib j)) := by
  have d : ND (station E y) := nd_iso.move (u.high hp).fst
  have m : Price 0 (EE.half : K) := by rw [EE.half, map_inv₀, map_ofNat]; zprice []
  rw [christ, EE.christ, static_station]
  refine (m.mul (Price.sum fun a _ => ?_)).mono (zero_add p).ge
  exact ((d.inv i a).mul ((Price.zero.add Price.zero).sub (dm_null h u a j))).mono (zero_add p).ge

variable {n : ℕ} (a : Grid n) (σ : ℝ) (z : Keys n)

abbrev signal : Profile := mon σ • a.comb z

lemma signal_heads {i j x} (h : signal a σ z x i j ≠ 0) :
    ∃ k, i = fib k ∧ j = fib k := by
  simp only [signal, Pi.smul_apply, a.diag, Matrix.smul_apply] at h
  by_cases e : i = j
  · subst j
    rcases parts i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, rfl, rfl⟩
    · exact False.elim (h (by rw [diagonal_apply_eq]; fin_cases k <;> exact smul_zero _))
  · rw [diagonal_apply_ne _ e, smul_zero] at h; contradiction

lemma div_station (E : Profile) (y i) :
    divDen (station E) (station (signal a σ z)) y i =
    ∑ j, ∑ k, christ (station E) y i j k * signal a σ z (bot2 y) j k := by
  refine (add_eq_right.mpr (Finset.sum_eq_zero fun j _ => ?_))
  by_cases h : ∃ k, j = fib k
  · obtain ⟨k, rfl⟩ := h
    rw [static_station]; rfl
  · have d t : station (signal a σ z) t j i = 0 := by
      by_contra v
      obtain ⟨k, r, _⟩ := signal_heads a σ z v
      exact h ⟨k, r⟩
    simp only [dm_apply, d, D_zoom, difZ_const]

lemma shard_zero : shard a σ 0 = 0 := by
  funext X
  by_cases h : X ∈ Mer.tube <;> simp [shard, a.comb_zero, Mer.injectS, h]

lemma shard_arc {u : K → Keys n} (hu : Arc u) (X) : Arc (fun t => shard a σ (u t) X) := by
  unfold shard Mer.injectS
  by_cases h : X ∈ Mer.tube
  · simp only [Set.indicator_of_mem h, Pi.smul_apply]
    exact .smul (.const _) (.mul (.mul (.const _) (.smul (.const _) (a.arc hu _))) (.const _))
  · simp only [Set.indicator_of_notMem h]
    exact .const _

lemma smoke {x} (h : signal a σ z x ≠ 0) : a.comb z x ≠ 0 := fun g =>
  h (by rw [signal, Pi.smul_apply, g, smul_zero])

lemma trace_shard {X} (h : shard a σ z X ≠ 0) :
    X ∈ Mer.tube ∧ signal a σ z (Mer.project X) ≠ 0 := by
  by_cases hx : X ∈ Mer.tube
  · refine ⟨hx, fun g => h ?_⟩
    unfold signal at g
    rw [shard, Mer.injectS, Set.indicator_of_mem hx, g, mul_zero, zero_mul, smul_zero]
  · simp [shard, Mer.injectS, hx] at h

section
variable [ElemTheory]

lemma signal_patch : Mer.Patch blur (signal a σ z) where
  lifts := (LiftsOn.const (mon σ)).smul (a.patch z).lifts
  hol x hx := (Hol.const (mon σ)).smul (((a.patch z).hol x hx).mono (disc_anti (by price [])))
  symm x hx := ((a.patch z).symm x hx).smul (mon σ)
  rev x hx := by
    rw [signal, Pi.smul_apply, Pi.smul_apply, (a.patch z).rev _ hx, Mer.switch, Mer.switch,
      Matrix.mul_smul, Matrix.smul_mul]

lemma shard_source [Mer.PatchTheory] : KSourceM blur (shard a σ z) :=
  Mer.PatchTheory.sourceS (by price []) (signal_patch a σ z)
    (Mer.PatchTheory.interior (fun _ _ u => (a.inside (smoke a σ z u)).high (by price [])))

end

section
variable [IntegrationTheory] [GenericAPI.BoundTheory]

lemma signal_price (hz : Price 0 z) (x) : Price (orePrice σ) (signal a σ z x) :=
  ((Price.mon _).smul (a.cheap hz x)).mono (by price [])

variable [Mer.PatchTheory] [ElemTheory]

lemma shard_price (hz : Price 0 z) : Price (orePrice σ) (shard a σ z) := by
  intro X
  by_cases h : shard a σ z X = 0
  · simp [h]
  · have t := trace_shard a σ z h
    apply (Mer.PatchTheory.codecS.bound (fun _ _ => (shard_source a σ z).toric _) t.1).mp
    rw [shard, Mer.PatchTheory.codecS.round _
      (show Mer.project X ∈ Mer.thin from
        ((a.inside (smoke a σ z t.2)).high (by price [])).shadows)]
    exact signal_price a σ z hz _

lemma shard_ash [Forecast] [Ridge] [Loop] [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden]
    (b : Buried a) (hz : Price 0 z) : Ash (orePrice σ) (shard a σ z) where
  source := shard_source ..
  price := shard_price a σ z hz
  support := fun X h =>
    let t := trace_shard a σ z h
    b X t.1 z (smoke a σ z t.2)

end

open Atlas.Geometry
variable [Atlas.Geometry]

lemma vapor [ZoomTheory] {X} (hx : X ∉ Mer.tube) (g) :
    divDen g (shard a σ z) X = 0 := by
  have d : (0 : KFieldM) =ᶠ[hood X] shard a σ z := by
    rw [hood_zoom]
    filter_upwards [disc_mem_nhdsZ 0] with Y hy
    refine Eq.symm (by_contra fun h => hx (tube_open (trace_shard a σ z h).1 ?_))
    rw [disc_eq hy]; exact mem_disc_self
  exact ((divDen_linear _).congr (neat (w := blur) zero_m _) d).symm.trans
    ((divDen_linear g).zero _)

variable [Ridge] [Ridge.Valid] [IntegrationTheory] [Soft.LogTheory] [ZoomTheory] [ArcTheory]
  [ElemTheory] [Mer.PatchTheory] [KerrK.Theory] [Mer.Socket] [KRespond] [Mer.Theory]
  [LightTheory] [EE.Theory] [GaugeTheory]

open Soft.Forge

private lemma fetch_eq {y} (hy : y ∈ Atlas.domain) :
    station (signal a σ z) y = fetch Atlas.chart (shard a σ z) y := by
  have k := (chartJac_det_exact hy).ne_zero
  rw [fetch, Soft.Forge.chart_jac hy, shard, Mer.injectS, Set.indicator_of_mem (chart_maps hy),
    jacAt_chart hy, project_chart hy, Soft.Forge.flux, Matrix.mul_smul, Matrix.smul_mul,
    smul_inv_smul₀ (abs_ne_zero.mpr k), mul_assoc, mul_assoc, ← transpose_mul,
    nonsing_inv_mul _ k.isUnit, transpose_one, mul_one,
    ← mul_assoc, nonsing_inv_mul _ k.isUnit, one_mul]
  rfl

variable [Forecast] [Loop] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden] [AxK.Theory]
 {T : KFieldM}

lemma divergence (s : Sap T) {y} (hy : y ∈ Atlas.domain) :
    divDen (body T) (shard a σ z) (Atlas.chart y) =
    |(Atlas.chartJac y).det|⁻¹ • (Atlas.chartJac y *ᵥ
      divDen (station (sample (body T))) (station (signal a σ z)) y) := by
  apply (eq_inv_smul_iff₀ (abs_ne_zero.mpr (chartJac_det_exact hy).ne_zero)).mpr
  rw [← Soft.Forge.chart_jac hy]
  exact (fetch_div (chart_valid hy) (s.sol.metric _ (tube_belt (chart_maps hy)))
    (spread_germ (fun _ hx => s.sol.toric _ (tube_belt hx)) hy)
    (neat (shard_source ..) _) ((hood_chart hy).mono (fun _ => fetch_eq a σ z))).symm

lemma div_trace (s : Sap T) {X} (h : divDen (body T) (shard a σ z) X ≠ 0) :
    X ∈ Mer.tube ∧ a.comb z (Mer.project X) ≠ 0 := by
  have u : X ∈ Mer.tube := by_contra fun v => h (vapor a σ z v _)
  refine ⟨u, smoke a σ z (fun v => h ?_)⟩
  obtain ⟨y, hy, rfl⟩ := chart_surj u
  rw [project_chart hy] at v
  have d : divDen (station (sample (body T))) (station (signal a σ z)) y = 0 := by
    ext; rw [div_station]; simp [v]
  rw [divergence a σ z s hy, d, mulVec_zero, smul_zero]

variable [Forecast.Ready] [Radii.Spec] [RawFamily] [Silver] [Concord] [GenericAPI.BoundTheory]

lemma div_price (s : Sap T) (hz : Price 0 z) :
    Price (σ - 1.002 * hVal) (divDen (body T) (shard a σ z)) := by
  intro X
  by_cases h : divDen (body T) (shard a σ z) X = 0
  · simp [h]
  obtain ⟨t, m⟩ := div_trace a σ z s h
  obtain ⟨y, hy, rfl⟩ := chart_surj t
  rw [project_chart hy] at m
  have e := s.sample_near (by price []) le_rfl ((a.inside m).mono (by price []))
  have d : Price (σ - 1.002 * hVal)
      (divDen (station (sample (body T))) (station (signal a σ z)) y) := by
    intro i
    rw [div_station]
    refine Price.sum fun j _ => Price.sum fun k _ => ?_
    by_cases v : signal a σ z (bot2 y) j k = 0
    · simp [v]
    obtain ⟨l, rfl, rfl⟩ := signal_heads a σ z v
    exact ((christ_null (by price []) (s.germ hy) e i l).mul
      (signal_price a σ z hz _ _ _)).mono (by price [])
  rw [divergence a σ z s hy]
  zprice [chartJac_det_exact hy, (chartJac_limited hy).price, d]

end Bolt

end

/-! ## The divergence RHS in families -/
section
open ZoomCalc Ell Ell.Solver Ell.Solver.Stitch EE.Spot Cal
variable [Zoom]
namespace Bolt

lemma div_arc {g S : K → KFieldM} {x : K → KV 4}
    (c : Arc (fun t => christ (g t) (x t)))
    (a : Arc (fun t => S t (x t)))
    (d : Arc (fun t => dm (S t) (x t))) :
    Arc (fun t => divDen (g t) (S t) (x t)) :=
  fun i => .add (.sum fun j _ => d j j i)
    (.sum fun j _ => .sum fun k _ => .mul (c i j k) (a j k))

variable {w : ℝ} {x : KV 4} [ArcTheory] [ZoomTheory]

lemma jet_arc {S : K → KFieldM} (h : ∀ t ∈ delta, Hol (S t) (disc w x))
    (a : ∀ y ∈ disc w x, Arc (fun t => S t y)) :
    Arc (fun t => dm (S t) x) := by
  intro i
  have l t ht : HolAt (S t) x := ⟨_, h t ht⟩
  refine arc_of_hasDifZ (f := S) (x := fun _ => x) (v := fun _ => Pi.single i 1) (fun t ht => ?_) ?_
  · beta_reduce
    rw [dm_eq (l t ht)]
    exact (l t ht).hasDifZ _
  · filter_upwards [eventually_high_nhdsZ (x := (0 : K)) w] with s hs
    rw [sub_zero] at hs
    refine a _ (add_mem_disc (high_pi_iff.mpr fun j => ?_))
    rw [Pi.smul_apply, Pi.single_apply]
    split <;> zprice [hs]

variable [AxK.Theory]

lemma family {g S : K → KFieldM}
    (m : ∀ t ∈ delta, Ward w (g t))
    (u : ∀ t ∈ delta, KSourceM w (S t))
    (mg : ∀ y ∈ kBelt, Arc (fun t => g t y))
    (us : ∀ y, Arc (fun t => S t y))
    (hx : x ∈ kBelt) : Arc (fun t => divDen (g t) (S t) x) :=
  div_arc
    (christ_bill ⟨mg _ hx, fun _ ht => (m _ ht).nd hx⟩
      ⟨jet_arc (fun _ ht => (m _ ht).hol hx) (fun _ hy =>
        mg _ (discB (m _ zero_mem_delta).width hx hy)),
      fun _ ht => (m _ ht).dm_pay hx⟩).arc (us x)
    (jet_arc (fun _ ht => (u _ ht).hol _) (fun _ _ => us _))

variable [EE.Theory] [TransferTheory] [FilterTheory]

lemma div_port {g S : KFieldM} {U}
    (m : Ward w g) (u : KSourceM w S)
    (h : Function.support (divDen g S) ⊆ U) (k : U ⊆ kSourceAnn) :
    Port w U (divDen g S) := by
  have z := fun x => offAnn (x := x) (h.trans k)
  refine ⟨⟨Transport.KBody.sym_div
    ⟨fun _ => m.metric, fun _ => m.toric, fun _ => m.rev⟩ u.toKSymM (neat u) u.support,
    extend_lifts ?_ z, extend_hol m.width ?_ z, h.trans k⟩, h⟩
  · have l : LiftsOn S kBelt := u.lifts.mono (Set.subset_univ _)
    have d : LiftsOn (dm S) kBelt := by
      have a := l.difZ_local (fun _ hx => ⟨discB m.width hx, u.hol _⟩)
      exact .pi (fun i => (a.comp (.pair .id (.const (Pi.single i 1)))
        (fun _ hx => ⟨hx, trivial⟩)).congr (fun _ _ => (dm_eq ⟨_, u.hol _⟩ i).symm))
    exact .pi (fun i => .add (.sum fun j _ => (d.apply j).entry j i)
      (.sum fun j _ => .sum fun k _ => .mul (((m.lift_conn.apply i).apply j).apply k)
        (l.entry j k)))
  · intro x hx y a p
    refine div_arc (m.hol_conn hx a p) (u.hol _ a p) ?_
    exact fun i => ((u.hol _).hol_difZ_const (.disc ..) _ a p).congr
      (fun _ _ => (dm_eq ⟨_, u.hol _⟩ i).symm)

end Bolt
end

/-! ## The correction set -/
section
open ZoomCalc Ell Bridge T.Round Glide Stage EE.Spot Cal Stage.Solver Ell.Solver Ell.Solver.Stitch
variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [KRespond] [Gold] [Tuned]
  [DiskBase] [BareDisk] [Hidden]

variable {p q : ℝ} {S T : KFieldM}

namespace Ash

lemma zero : Ash p 0 := ⟨zero_m, by simp, Price.zero⟩

lemma mono (h : Ash p S) (g : q ≤ p) : Ash q S := {h with price := h.price.mono g}

variable [ArcTheory]

lemma add (h : Ash p S) (g : Ash p T) : Ash p (S + T) :=
  ⟨add_m h.source g.source, add_supp h.support g.support, h.price.add g.price⟩

lemma sap (h : Ash p T) (s0 : Sap S) (g : s 573 ≤ p) : Sap (S + T) where
  source := add_m s0.source h.source
  support := add_supp s0.support h.support
  price := by rw [add_sub_right_comm]; exact s0.price.add (h.price.mono g)

lemma complete (p) : CompleteZ {S | Ash p S} :=
  .of_closed fun _ _ t h =>
    ⟨lim_source h (fun n => (t n).source), lim_support h (fun n => (t n).support),
      h.price (.of_forall fun n => (t n).price)⟩

lemma line (h : Ash p S) (g : Ash p T) {r} (d : Price (p + r) (S - T)) {t} (ht : t ∈ delta) :
    Ash p (T + t • mon (-r) • (S - T)) := by
  refine g.add ⟨((h.source.sub g.source).smul _).smul _, ?_, ?_⟩
  · intro X e
    by_contra c
    have s : S X = 0 := by_contra fun v => c (h.support v)
    have u : T X = 0 := by_contra fun v => c (g.support v)
    exact e (by simp [s, u])
  · intro X; rw [Pi.smul_apply, Pi.smul_apply]; zprice [d X, (show High 0 t from ht)]

lemma basin {F : KFieldM → KFieldM} (e : p < q) (m : ∀ B, Ash p B → Ash q (F B))
    (a : Hol F {S | Ash p S}) : BasinZ F {S | Ash p S} where
  nonempty := ⟨_, zero⟩
  complete := complete p
  finite := fun _ h _ g => ⟨_, h.price.sub g.price⟩
  mapsTo := fun _ h => (m _ h).mono e.le
  contraction := by
    refine ⟨_, sub_pos.mpr e, PriceLip.pi (fun X =>
      priceLip_of_line (fun _ h => (m _ h).price X) ?_)⟩
    intro S h T g r _ d
    refine ⟨fun _ ht => line h g d ht, ?_⟩
    exact a (fun _ => .add (.const _) (.smul Arc.id (.const _)))
      (fun _ ht => line h g d ht) X

end Ash

namespace Bolt
variable [Loop.Layout] [Atlas.Geometry] [Mer.PatchTheory]

lemma radius {X} (h : X ∈ pit) : Radius hZ X (0.9 * hVal) := by
  have d : Mer.Depth (Mer.project X) hVal :=
    ⟨(Horizon.pit_near h).mono (by price []), le_rfl, .inr rfl⟩
  have e := Mer.PatchTheory.project_depth (Horizon.pit_tube h) d
  rwa [min_eq_right (by price [])] at e

lemma weight {E : Type} [AddCommGroup E] [Prices E] [PriceGroup E]
    {f : KV 4 → E} (h : Function.support f ⊆ pit) :
    KY hZ (p + 0.45 * hVal) f ↔ Price p f := by
  constructor
  · intro k X
    by_cases v : f X = 0
    · simp [v]
    · exact (k _ (Mer.PatchTheory.tube_belt (Horizon.pit_tube (h v))) _
        (radius (h v))).mono (by price [])
  · intro k X _ r e
    by_cases v : f X = 0
    · simp [v]
    · rw [Radius.unique e (radius (h v))]
      exact (k X).mono (by price [])

end Bolt

abbrev still := KerrK.bl 0

namespace Sap
open Bolt

variable [AxK.Theory] [KerrK.Theory] [ZoomTheory] [ArcTheory] [LightTheory]

lemma ward (s : Sap S) : Ward blur (body S) := .response s.light

lemma gap [Forecast.Ready] (s : Sap S) : Gap (0.44 * hVal) (body S) still := by
  have v : Ward blur Mer.refG := (Ward.bl (spin_price.high (by price []))).mono (by price [])
  have m : Gap (0.9 * hVal) Mer.refG still := Bridge.Track.bl (by price []) spin_price
  exact ((gap_light s.light (by price []) v s.residual).mono (by price [])).trans
    (m.mono (by price []))

end Sap
end

/-! ## Iterate the completion -/

section
open ZoomCalc Ell Bridge T.Round Glide Stage EE.Spot Cal Stage.Solver Ell.Solver Ell.Solver.Stitch
variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [KRespond] [Gold] [Tuned]
  [DiskBase] [BareDisk] [Hidden]

namespace Bolt

open Ell.Transport

abbrev pay (σ : ℝ) := σ - 1.56 * hVal + 0.45 * hVal

variable {n : ℕ}

def total (S : KFieldM) (σ : ℝ) (a : Grid n) (z : Keys n) (B : KFieldM) :=
  S + (shard a σ z + B)

def rhs (S : KFieldM) (σ : ℝ) (a : Grid n) (z : Keys n) (B : KFieldM) :=
  let g := body (total S σ a z B)
  0 - kDiffConn g (body S) S - divDen g (shard a σ z) - kDiffConn g still B

structure Trial (S : KFieldM) (σ : ℝ) (a : Grid n) (z : Keys n) (B : KFieldM) : Prop where
  start : Fuel S
  high : s 574 ≤ σ
  buried : Buried a
  free : Price 0 z
  ash : Ash (slagPrice σ) B

variable {S : KFieldM} {σ : ℝ} {a : Grid n}

omit [Forecast] [Ridge] [Loop] [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden] in
lemma ward_still [KerrK.Theory] [ZoomTheory] : Ward blur still :=
  (Ward.bl .zero).mono (by price [])

lemma rhs_zero [ZoomTheory] : rhs S σ a 0 0 = 0 := by
  have v (g : KFieldM) : divDen g 0 = 0 := funext (divDen_linear g).zero
  simp only [rhs, total, shard_zero, add_zero, kDiffConn, v, sub_self]

namespace Trial

variable {z : Keys n} {B} (t : Trial S σ a z B)
include t

variable [Mer.PatchTheory] [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory]

lemma ore : Ash (orePrice σ) (shard a σ z) :=
  shard_ash a σ z t.buried t.free

variable [ArcTheory]

lemma ore_add : Ash (orePrice σ) (shard a σ z + B) :=
  t.ore.add (t.ash.mono (by price []))

lemma sap : Sap (total S σ a z B) :=
  t.ore_add.sap t.start.sap (by price [t.high])

variable [ZoomTheory]

lemma equation :
    rhs S σ a z B = divDen still B - divDen (body (total S σ a z B)) (total S σ a z B) := by
  have v : divDen (body S) S = 0 := t.start.gem.conserved
  simp only [rhs, kDiffConn, v, total]
  rw [div_add t.start.sap.source t.ore_add.source, div_add t.ore.source t.ash.source]
  abel

variable [Loop.Layout] [Atlas.Geometry] [AxK.Theory] [KerrK.Theory] [LightTheory]

lemma step : Gap (orePrice σ + 0.45 * hVal) (body (total S σ a z B)) (body S) :=
  gap_lip t.sap.light t.start.sap.light (by price [t.high])
    (by rw [total, add_sub_cancel_left]; exact (weight t.ore_add.support).mpr t.ore_add.price)

variable [Ridge.Valid] [Soft.LogTheory] [Mer.Socket] [Mer.Theory] [EE.Theory] [GaugeTheory]

omit [Loop.Layout] in
lemma support :
    Function.support (divDen (body (total S σ a z B)) (shard a σ z)) ⊆ pit := by
  intro X v
  obtain ⟨u, w⟩ := div_trace a σ z t.sap v
  exact t.buried X u z w

lemma dock [FilterTheory] [TransferTheory] : Port blur pit (rhs S σ a z B) :=
  let zero : Port blur pit 0 := ⟨.zero, by simp⟩
  ((zero.sub (port t.sap.ward t.start.sap.ward t.start.sap.source t.start.sap.support)).sub
    (div_port t.sap.ward t.ore.source t.support (fun _ hx =>
      Mer.PatchTheory.tube_ann (Horizon.pit_tube hx)))).sub
        (port t.sap.ward ward_still t.ash.source t.ash.support)

variable [Forecast.Ready] [Radii.Spec] [RawFamily] [Silver] [Concord]

lemma cost : KY hZ (pay σ) (rhs S σ a z B) :=
  minus (minus (minus blank (t.step.pay t.start.sap.ky (by price [])))
    ((weight t.support).mpr ((div_price a σ z t.sap t.free).mono (by price []))))
    (t.sap.gap.pay ((weight t.ash.support).mpr t.ash.price) (by price []))

end Trial

abbrev Portage (J : KOp) := KVertical hZ blur Hidden.D J

variable {J : KOp}

def next (J : KOp) (S : KFieldM) (σ : ℝ) (a : Grid n) (z : Keys n) (B : KFieldM) :=
  J (rhs S σ a z B)

variable [Mer.PatchTheory] [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory]
  [ArcTheory] [ZoomTheory] [Loop.Layout] [Atlas.Geometry] [AxK.Theory]
  [KerrK.Theory] [LightTheory] [Ridge.Valid] [Soft.LogTheory] [Mer.Socket] [Mer.Theory]
  [EE.Theory] [GaugeTheory] [FilterTheory] [TransferTheory]

lemma update_arc (k : Portage J) {z : K → Keys n} {B : K → KFieldM} (dz : Arc z) (db : Arc B)
    (u : ∀ t ∈ delta, Trial S σ a (z t) (B t)) :
    Arc (fun t => next J S σ a (z t) (B t)) := by
  refine k.arc (fun _ ht => (u _ ht).dock) ?_
  intro X
  by_cases hx : X ∈ kBelt
  · have v : Arc (fun t => total S σ a (z t) (B t)) :=
      fun Y => .add (.const _) (.add (shard_arc a σ dz Y) (db Y))
    have g := LightTheory.arc (fun _ ht => (u _ ht).sap.light)
      (.const _) v (fun _ => .const _)
    have r := (family (fun _ _ => ward_still) (fun _ ht => (u _ ht).ash.source)
      (fun _ _ => .const _) db hx).sub (family (fun _ ht => (u _ ht).sap.ward)
        (fun _ ht => (u _ ht).sap.source) g v hx)
    exact r.congr (fun _ ht => (congrFun (u _ ht).equation X).symm)
  · exact (Arc.const 0).congr (fun _ ht =>
      (offAnn (u _ ht).dock.1.support (fun v => hx (kSourceAnn_subset v))).symm)

variable {z : Keys n} {B : KFieldM}

lemma finish (k : Portage J) (u : Trial S σ a z B)
    (e : next J S σ a z B = B) : Fuel (total S σ a z B) := by
  have v : divDen still (next J S σ a z B) = rhs S σ a z B :=
    (k.solves u.dock.1 u.dock.2).2.2
  rw [e, u.equation] at v
  exact u.sap.fuel (sub_eq_self.mp v.symm)

variable [Forecast.Ready] [Radii.Spec] [RawFamily] [Silver] [Concord]

lemma update (k : Portage J) (u : Trial S σ a z B) :
    Ash (σ - 1.56 * hVal) (next J S σ a z B) :=
  let h := u.dock
  let ⟨c, p, _⟩ := k.solves h.1 h.2
  ⟨c, p, (weight p).mp (by simpa using k.bound h.1 h.2 u.cost)⟩

theorem spark (k : Portage J) : Spark where
  excite {n S σ} start hi a b := by
    let U : Set KFieldM := {B | Ash (slagPrice σ) B}
    let F := next J S σ a
    let fix := fun z => fixedZ (F z) U
    have step {z B} (hz : z ∈ Flat.keys n) (m : B ∈ U) : Trial S σ a z B :=
      ⟨start, hi, b, by simpa using (mem_disc.mp hz).price, m⟩
    have flow z (hz : z ∈ Flat.keys n) : BasinZ (F z) U :=
      Ash.basin (by price []) (fun _ m => update k (step hz m))
        (fun _ d v => update_arc k (.const _) d (fun _ ht => step hz (v ht)))
    have hol : Hol fix (Flat.keys n) :=
      hol_fixedZ_prod flow (fun _ d v => update_arc k d.fst d.snd
        (fun _ ht => step (v ht).1 (v ht).2))
    have dark : fix 0 = 0 :=
      (flow _ mem_disc_self).eq Ash.zero (by simp [F, next, rhs_zero])
    refine ⟨fun z => total S σ a z (fix z), by simp [total, dark, shard_zero],
      fun X _ d v => .add (.const _) (.add (shard_arc a σ d X) (hol d v X)), ?_⟩
    intro z hz
    have t := step hz (flow z hz).mem
    exact ⟨finish k t (flow z hz).fixed,
      by beta_reduce; rw [total, add_sub_cancel_left]; exact t.ore_add.price,
      by beta_reduce; rw [total, add_sub_cancel_left, add_sub_cancel_left]; exact t.ash⟩

variable [Respond] [KTransportTheory] [SlideTheory] [AxisTwistTheory] [OrbitTheory]
  [Soft.World] [GenericTheory] [Belt.Geometry]

lemma locker : Locker :=
  let ⟨_, k⟩ := KTransportTheory.vertical
  (spark (k (mon_pos _) (by zprice []) (by price []) Hidden.pit.terminal)).locker

variable [D.E.Touch.Battery] [Badge] [D.Geo.OrthoTheory]

@[instance_reducible] def trim : Trim :=
  Classical.choice locker.conclude

end Bolt
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Det.Bolt.trim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det
