module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Source
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Refill
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CauchyUniquenessFromTraces
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.Exterior
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.Analysis.AsymptoticField.OpenImage
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CollarGeometryAndJetTools

/-!
# Through discrepancies

A solution with no jumps on the rail in the region goes straight
through. This is key both for uniqueness/localization of the
highs and tiny discrepancies on low velocities.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Schwarz

open Analysis.AsymptoticField ThroughLayer FiberEquations Gauge
open scoped FastPack

variable [Scale]

open Set Filter Topology EmissionCurve.Shoal

/-! ## Real harmonic pairs on a region -/

abbrev Current := AsymptoticVector3 → Water 𝓡

abbrev potential (w : Current) (x) := (w x).1
abbrev velocity (w : Current) (x) := (w x).2

/-- On an (open) spatial region, a harmonic potential and its gradient. -/
structure Still (S : Set AsymptoticVector3) (w : Current) : Prop where
  reg : RegularOn w S
  grad : EqOn (velocity w) (cgrad univ (potential w)) S
  div : EqOn (cdiv univ (velocity w)) (fun _ => 0) S

namespace Still
variable {S T : Set AsymptoticVector3} {v w : Current}

theorem zero : Still S 0 :=
  ⟨RegularOn.const _, fun x _ => (cgrad_const _ 0 x).symm, fun _ _ => cdiv_const _ 0 _⟩

theorem mono (h : Still S w) (e : T ⊆ S) : Still T w :=
  ⟨h.reg.mono e, h.grad.mono e, h.div.mono e⟩

theorem sub (hv : Still S v) (hw : Still S w) (hs : IsOpen S) :
    Still S (v - w) where
  reg := hv.reg.sub hw.reg
  grad x hx := by
    change velocity v x - velocity w x = _
    rw [hv.grad hx, hw.grad hx]
    exact ((hv.reg.regAt (hs.mem_nhds hx)).fst.cgrad_sub
      (hw.reg.regAt (hs.mem_nhds hx)).fst).symm
  div x hx := ((hv.reg.regAt (hs.mem_nhds hx)).snd.cdiv_sub
    (hw.reg.regAt (hs.mem_nhds hx)).snd).trans (sub_eq_zero.mpr
      ((hv.div hx).trans (hw.div hx).symm))

theorem congr (h : Still S w) (hs : IsOpen S) (e : EqOn v w S) : Still S v where
  reg := h.reg.congr e
  grad _ hx :=
    ((congrArg Prod.snd (e hx)).trans (h.grad hx)).trans
      (cgrad_congr ((e.eventuallyEq_of_mem (hs.mem_nhds hx)).fun_comp Prod.fst).symm)
  div _ hx :=
    (cdiv_congr ((e.eventuallyEq_of_mem (hs.mem_nhds hx)).fun_comp Prod.snd)).trans (h.div hx)

theorem union (h : Still S w) (g : Still T w) (hs : OpenRep S) (ht : OpenRep T) :
    Still (S ∪ T) w :=
  ⟨h.reg.union g.reg hs ht, h.grad.union g.grad, h.div.union g.div⟩

theorem of_fluid {U : Set Gap.Spot} {q : Gap.Panel} {f : Gap.Water}
    (hf : Gap.Fluid Prod.snd U f) (hm : ∀ x ∈ S, (q, x) ∈ U) :
    Still S (Gap.slice f q) where
  reg := hf.reg.comp ((RegularOn.const q).prod .id) hm
  grad x hx := by
    funext j
    symm
    exact ((hf.harm (hm _ hx)).grad (asymptoticUnitVec j)).trans
      ((congrArg _ (dirDerivWithin_id_univ (asymptoticUnitVec j))).trans
        (dotProduct_asymptoticUnitVec ..))
  div _ hx := (Gap.harm_div_curl (hf.harm (hm _ hx))).1

private theorem harmonic (h : Still S w) (hs : IsOpen S) {x} (hx : x ∈ S) :
    clap univ (potential w) x = 0 := by
  have hn := hs.mem_nhds hx
  rw [← (h.reg.fst.regAt hn).cdiv_cgrad,
    ← cdiv_congr (h.grad.eventuallyEq_of_mem hn)]
  exact h.div hx

variable [NearlyInternal.ColKernelTheory]

theorem interior {r : ℝ} {x : AsymptoticVector3} (hr : 0 < r)
    (h : Still (Metric.ball x r) w) {M} (hp : ∀ y ∈ Metric.ball x r, ‖potential w y‖ ≤ M) :
    JetBound (Metric.closedBall 0 r) (velocity w) x (M / r) := by
  have jet := NearlyInternal.cjet_harmonic hr h.reg.fst (fun _ => h.harmonic Metric.isOpen_ball) hp
  refine JetBound.congr (JetBound.pi (div_nonneg jet.nonneg hr.le) (fun k => ?_))
    (h.grad.eventuallyEq_of_mem (Metric.ball_mem_nhds _ hr))
  exact (jet.dirDerivWithin_ball hr _).mono (by simp [norm_asymptoticUnitVec])

open Bornology

theorem liouville (h : Still univ w)
    (hd : Tendsto (potential w) (cobounded AsymptoticVector3) (𝓝 0)) (x) :
    w x = 0 := by
  have hp : potential w = fun _ => 0 :=
    funext (NearlyInternal.liouville_harmonic_decay h.reg.fst
      (fun _ => h.harmonic isOpen_univ trivial) hd)
  refine Prod.ext (congrFun hp x) ((h.grad trivial).trans ?_)
  rw [hp, cgrad_const]
  rfl

end Still

/-!
## Through extension

A harmonic pair off the rail, admitting a common collar
representation through the cut, extends as a harmonic pair.
Everything is local (open balls on the physical scale).
-/

local instance : IsUltrametricDist AsymptoticVector3 := ModelVectorSpace.ultraDist

section Filling

open EmissionCurve

abbrev inReach (y : AsymptoticVector3) := ‖y 2‖ < Column.reach

/-- We want to work on large balls containing whole collars. -/
structure Roomy (S : Set AsymptoticVector3) : Prop where
  op : OpenRep S
  drift {x y : AsymptoticVector3} : ‖x - y‖ < 1 → y ∈ S → x ∈ S

namespace Roomy

theorem all : Roomy univ := ⟨.univ, fun _ _ => trivial⟩

theorem ball (x : AsymptoticVector3) {r : ℝ} (hr : 1 ≤ r) : Roomy (Metric.ball x r) where
  op := .ball _ _
  drift {y z} h a := by
    rw [Metric.mem_ball, dist_eq_norm] at *
    exact um_trans_lt (h.trans_le hr) a

end Roomy

variable [EmissionCurve]

/-- Collar mapped to `S`. -/
def arch (S : Set AsymptoticVector3) := {y : AsymptoticVector3 | inReach y ∧ chart y ∈ S}

theorem domain_rep [Params] [Props] : OpenRep domain :=
  k_boundary.cSet.openRep_compl

theorem height_ne {y : AsymptoticVector3} (hy : chart y ∈ domain) : y 2 ≠ 0 :=
  fun he => hy ⟨Gap.label y, by rw [boundary, ← he, Gap.coord_label]⟩

variable [Params]

theorem Roomy.boundary_iff [Props] {S} (h : Roomy S) {y} (hy : inReach y) :
    boundary (Gap.label y) ∈ S ↔ chart y ∈ S := by
  have b := (Track.surface y).trans_lt (hy.trans Column.reach_lt_one)
  exact ⟨h.drift b, h.drift (um_symm_lt b)⟩

variable [Props]

private theorem arch_rep {S} (hs : OpenRep S) : OpenRep (arch S) := by
  have op : OpenRep {a : 𝓡 | ‖a‖ < Column.reach} := by
    simpa [Metric.ball] using (OpenRep.ball (0 : 𝓡) Column.reach)
  exact (op.preimage (RegularOn.id.apply 2).ni).inter (hs.preimage Track.reg.ni)

private theorem arch_bij {S} (y) (hy : y ∈ arch S) :
    Function.Bijective (fderiv 𝓡 chart y) :=
  Track.bij (hy.1.trans Column.reach_lt_one)

/-- There are non-rail points arbitrarily near any point: vary collar height. -/
theorem wet (x : AsymptoticVector3) : (𝓝[domain] x).NeBot := by
  by_cases hx : x ∈ domain
  · exact mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hx)
  obtain ⟨z, rfl⟩ := not_not.mp hx
  let f h := chart (Gap.coord z h)
  have c : Continuous f := continuousOn_univ.mp
    (Track.reg.after (Gap.regular_coord.after ((RegularOn.const z).prod .id))).continuousOn
  suffices Tendsto f (𝓝[≠] 0) (𝓝[domain] (f 0)) from this.neBot
  refine tendsto_nhdsWithin_iff.mpr ⟨c.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
  have ev : ∀ᶠ h : 𝓡 in 𝓝[≠] 0, ‖h‖ < Column.reach :=
    nhdsWithin_le_nhds (continuous_norm.continuousAt (gt_mem_nhds Column.height_zero))
  filter_upwards [ev, self_mem_nhdsWithin] with h hh hn
  exact SolveTheory.chart_domain hh hn

variable {S : Set AsymptoticVector3} {w v : Current}

private theorem extend_still (hs : IsOpen S) (r : RegularOn w S) (h : Still (S ∩ domain) w) :
    Still S w := by
  have hd : Dense domain := fun _ => mem_closure_iff_nhdsWithin_neBot.mpr (wet _)
  have hc := hd.open_subset_closure_inter hs
  exact ⟨r, h.grad.of_subset_closure r.snd.continuousOn
    (r.fst.cgrad_univ hs).continuousOn inter_subset_left hc,
    h.div.of_subset_closure (r.snd.cdiv_univ hs).continuousOn
      continuousOn_const inter_subset_left hc⟩

/-- The discrepancy extends through the rail. Define by continuity; `v` descends
by the (NI) open mapping theorem on the chart; harmonicity extends by density. -/
theorem filling (hs : OpenRep S)
    (hw : Still (S ∩ domain) w)
    (hv : RegularOn v (arch S))
    (h : ∀ y ∈ arch S, chart y ∈ domain → v y = w (chart y)) :
    ∃ f, Still S f ∧ EqOn f w (S ∩ domain) ∧ EqOn (f ∘ chart) v (arch S) := by
  -- Recover the extension even though `chart` may not be injective.
  let f x := limUnder (𝓝[domain] x) w
  have op := hs.inter domain_rep
  have oa := arch_rep hs
  have ch := Track.reg.mono (subset_univ (arch S))
  have ew : EqOn f w (S ∩ domain) := by
    intro x hx
    have := wet x
    exact ((hw.reg.continuousOn.continuousAt
      (op.isOpen.mem_nhds hx)).mono_left nhdsWithin_le_nhds).limUnder_eq
  have ev : EqOn (f ∘ chart) v (arch S) := by
    intro y hy
    have := wet (chart y)
    suffices Tendsto w (𝓝[domain] (chart y)) (𝓝 (v y)) from this.limUnder_eq
    have e : map chart (𝓝[chart ⁻¹' domain] y) = 𝓝[domain] (chart y) := by
      rw [nhdsWithin, map_inf_principal_preimage, ch.map_nhds oa arch_bij hy]; rfl
    rw [← e, tendsto_map'_iff]
    have a := oa.isOpen.mem_nhds hy
    refine ((hv.continuousOn.continuousAt a).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds a, self_mem_nhdsWithin] with z hz hm
    exact h z hz hm
  have h1 := hw.congr op.isOpen ew
  refine ⟨f, extend_still hs.isOpen ?_ h1, ew, ev⟩
  have h2 := ch.descend (hv.congr ev) oa arch_bij
  refine (h1.reg.union h2 op (OpenRep.image_of_reg oa ch arch_bij)).mono ?_
  intro x hx
  by_cases m : x ∈ domain
  · exact Or.inl ⟨hx, m⟩
  obtain ⟨z, rfl⟩ := not_not.mp m
  exact Or.inr ⟨Gap.coord z 0, ⟨Column.height_zero, hx⟩, rfl⟩

end Filling

/-! ## Real and cylindrical components -/

section Turn

abbrev Part := 𝓒 →L[𝓡] 𝓡

theorem part_sub (u : Part) (a b) : part u (a - b) = part u a - part u b :=
  Prod.ext (map_sub ..) (funext fun _ => map_sub ..)

theorem part_norm {u : Part} (hu : u ∈ parts) (z : 𝓒) : ‖u z‖ ≤ ‖z‖ := by
  rcases hu with h | h
  · exact h ▸ norm_cre_le _
  · change u = cim at h
    exact h ▸ norm_cim_le _

theorem of_parts_le {z : 𝓒} {M : ℝ} (h : ∀ u ∈ parts, ‖u z‖ ≤ M) : ‖z‖ ≤ M :=
  (norm_eq_max z).trans_le (max_le (h _ (.inl rfl)) (h _ (.inr rfl)))

theorem part_zero {a} (h : ∀ u ∈ parts, part u a = 0) : a = 0 :=
  let hr := h _ (.inl rfl)
  let hi := h _ (.inr rfl)
  Prod.ext
    (cext ((congrArg Prod.fst hr).trans (map_zero _).symm)
      ((congrArg Prod.fst hi).trans (map_zero _).symm))
    (funext fun j => cext ((congrArg (·.2 j) hr).trans (map_zero _).symm)
      ((congrArg (·.2 j) hi).trans (map_zero _).symm))

/-- Convert cylindrical air data to a real Cartesian field, at a point. -/
def turn (u : Part) (a : 𝓡) (v : Air 𝓒) : Water 𝓡 :=
  (u v.φ, Trip.cart a (v.v.via u))

theorem turn_sub (u : Part) (a v w) : turn u a (v - w) = turn u a v - turn u a w := by
  refine Prod.ext (map_sub ..) ?_
  rw [Prod.snd_sub, eq_sub_iff_add_eq]
  refine (Trip.cart_add ..).symm.trans (congrArg _ ?_)
  have eq (b c : 𝓒) : u (b - c) + u c = u b := by rw [← map_add, sub_add_cancel]
  exact Prod.ext (eq ..) (Prod.ext (eq ..) (eq ..))

theorem turn_zero (u : Part) (a) : turn u a 0 = 0 := by
  simpa only [sub_self] using turn_sub u a 0 0

theorem of_turn_zero {a v} (h : ∀ u ∈ parts, turn u a v = 0) : v = 0 := by
  refine parts_air fun u hu => ?_
  have e : turn u a v = turn u a 0 := (h _ hu).trans (turn_zero ..).symm
  have he := congrArg Prod.fst e
  exact Prod.ext he ((Trip.cyl_cart a _).symm.trans
    ((congrArg (fun x => Trip.cyl a x.2) e).trans (Trip.cyl_cart ..)))

theorem cyl_le (a v) : ‖Trip.cyl a v‖ ≤ ‖v‖ :=
  let c := norm_ccos_le_one a
  let s := norm_csin_le_one a
  let h := norm_le_pi_norm v
  max_le (um_add (um_mul_left c (h _)) (um_mul_left s (h _)))
    (max_le (h _) (um_add (um_mul_left ((norm_neg _).trans_le s) (h _)) (um_mul_left c (h _))))

theorem turn_le {u : Part} (hu : u ∈ parts) (a v) : ‖(turn u a v).2‖ ≤ ‖v.v‖ := by
  have x := (part_norm hu v.v.r).trans (norm_fst_le v.v)
  have y := (part_norm hu v.v.a).trans ((norm_snd_le _).trans (norm_snd_le v.v))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  fin_cases i
  · exact um_sub (um_mul_left (norm_ccos_le_one _) x) (um_mul_left (norm_csin_le_one _) y)
  · exact um_add (um_mul_left (norm_csin_le_one _) x) (um_mul_left (norm_ccos_le_one _) y)
  · exact (part_norm hu v.v.z).trans ((norm_fst_le _).trans (norm_snd_le v.v))

theorem of_turn_le {a v M} (h : ∀ u ∈ parts, ‖(turn u a v).2‖ ≤ M) :
    ‖v.v‖ ≤ M := by
  have g (u) (hu : u ∈ parts) : ‖v.v.via u‖ ≤ M := by
    rw [← Trip.cyl_cart a (v.v.via u)]
    exact (cyl_le ..).trans (h _ hu)
  exact max_le (of_parts_le fun u hu => (norm_fst_le _).trans (g u hu))
    (max_le (of_parts_le fun u hu => (norm_fst_le _).trans ((norm_snd_le _).trans (g u hu)))
      (of_parts_le fun u hu => (norm_snd_le _).trans ((norm_snd_le _).trans (g u hu))))

abbrev face (t : 𝓡) (y : AsymptoticVector3) : Face := ((t, y 0), y 1)

variable {s : Segment}

def branch (a : s.Sky) (t : 𝓡) (u : Part) : Current := fun y =>
  turn u (y 1) (readAir (face t y) (y 2) a)

theorem branch_reg (a : s.Sky) {t} (ht : t ∈ s.tile.dom) (u) :
    RegularOn (branch a t u) {y | inReach y} := by
  have i (j) := (RegularOn.id (S := {y | inReach y})).apply j
  have v (f : TrigonometricField s.skin.sky) :
    RegularOn (fun y => u (f (face t y, y 2))) {y | inReach y} :=
    (f.reg.comp ((((RegularOn.const t).prod (i 0)).prod (i 1)).prod (i 2))
      (fun _ hy => ⟨s.skin_mem.mpr ht, hy⟩)).clm u
  refine (v a.φ).prod (RegularOn.pi fun j => ?_)
  fin_cases j
  · exact ((i 1).ccos.mul (v a.v.r)).sub ((i 1).csin.mul (v a.v.a))
  · exact ((i 1).csin.mul (v a.v.r)).add ((i 1).ccos.mul (v a.v.a))
  · exact v a.v.z

end Turn

/-! ## Now compare complex solutions -/

/-- Potential/velocity given in collar and physical charts. -/
abbrev House (s : Segment) := s.Atmosphere × (𝓡 → AsymptoticVector3 → Water 𝓒)

variable {s : Segment}

abbrev House.air (a : House s) := a.1
abbrev House.well (a : House s) := a.2
abbrev House.current (a : House s) (t : 𝓡) (u : Part) : Current := fun x => part u (a.well t x)

variable [EmissionCurve]

def porch (s : Segment) (S : Set AsymptoticVector3) :=
  {x : Face | x ∈ s.skin.dom ∧ boundary (x.1.2, x.2) ∈ S}

/-- The well field (physical, off cut) agrees with branches from
collar air. Work with real solutions after taking parts. -/
structure Room (S : Set AsymptoticVector3) (a : House s) : Prop where
  air i : s.column.Vacuum (porch s S) s.surface (a.air i)
  well {t u} : t ∈ s.tile.dom → u ∈ parts → Still (S ∩ domain) (a.current t u)
  join {t u y i} : t ∈ s.tile.dom → u ∈ parts → y ∈ arch S → Gap.onSide i 0 (y 2) →
    branch (a.air i) t u y = a.current t u (EmissionCurve.chart y)

/-- On a patch with room across the collar and blank jumps. -/
structure ClearRoom (S : Set AsymptoticVector3) (a : House s) : Prop extends Room S a where
  clear : ∀ x ∈ porch s S, readPair x (cut a.air) = 0
  roomy : Roomy S

def jumped (f : JumpPair s) : House s := (sprays f, fun t x => EmissionCurve.sea t x f)

variable [Params] [EmissionCurve.Props]

theorem jumped_room {S} (f : JumpPair s) : Room S (jumped f) where
  air i := (EmissionCurve.JumpSolver.vacuum i f).mono fun _ h => h.1
  well {t _} ht hu := Still.of_fluid (q := (t, 0))
    (EmissionCurve.JumpSolver.pool_good f hu).physical (fun _ hx =>
      ⟨⟨ht, trivial⟩, fun z e => hx.2 ⟨z, e⟩⟩)
  join ht hu hy k := EmissionCurve.JumpSolver.shore_eq _ f hu ht hy.1 k

variable {S : Set AsymptoticVector3} {a b : House s}

theorem Room.clear_sub (ha : Room S a) (hb : Room S b) (hs : Roomy S)
    (e : ∀ x ∈ porch s S, readPair x (cut a.air) = readPair x (cut b.air)) :
    ClearRoom S (a - b) where
  air i := (ha.air i).sub (hb.air i)
  well {t u} ht hu := by
    have eq : House.current (a - b) t u = a.current t u - b.current t u :=
      funext fun _ => part_sub ..
    rw [eq]
    exact (ha.well ht hu).sub (hb.well ht hu)
      (hs.op.isOpen.inter EmissionCurve.SolveTheory.domain_open)
  join ht hu hy k :=
    (turn_sub ..).trans ((congrArg₂ (· - ·) (ha.join ht hu hy k)
      (hb.join ht hu hy k)).trans (part_sub ..).symm)
  roomy := hs
  clear x hx := by
    change readPair x (cut (a.air - b.air)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (e x hx)

namespace ClearRoom

structure Filled (S : Set AsymptoticVector3) (a : House s) (t : 𝓡) (u : Part) (w : Current) :
    Prop extends Still S w where
  well : EqOn w (a.current t u) (S ∩ domain)
  air i : EqOn (w ∘ EmissionCurve.chart) (branch (a.air i) t u) (arch S)

private theorem porch_open (hs : Roomy S) : IsOpen (porch s S) :=
  s.skin.isOpen.inter (hs.op.isOpen.preimage
    ((continuousOn_univ.mp regular_boundary.continuousOn).comp
    (continuous_fst.snd.prodMk continuous_snd)))

/-- Zero jump gives matching through the collar by uniqueness for
Cauchy data. Now use real harmonic filling at fixed time. -/
theorem fill (h : ClearRoom S a) {t u} (ht : t ∈ s.tile.dom) (hu : u ∈ parts) :
    ∃ w, Filled S a t u w := by
  have agree : s.column.AirEq (porch s S) (a.air .outer) (a.air .inner) :=
    EmissionCurve.cauchy_unique (fun _ k => k.1) (porch_open h.roomy) (h.air _) (h.air _)
      (fun x hx => sub_eq_zero.mp (show _ from congrArg Prod.fst (h.clear x hx)))
      (fun x hx => sub_eq_zero.mp (show _ from congrArg Prod.snd (h.clear x hx)))
  have e : EqOn (branch (a.air .inner) t u) (branch (a.air .outer) t u) (arch S) := by
    intro y hy
    exact congrArg _ (airEq_iff.mp agree (face t y)
      ⟨s.skin_mem.mpr ht, (h.roomy.boundary_iff hy.1).mpr hy.2⟩ _ hy.1).symm
  have g (y) (hy : y ∈ arch S) (m : EmissionCurve.chart y ∈ domain) :
      branch (a.air .inner) t u y = a.current t u (EmissionCurve.chart y) := by
    rcases (height_ne m).lt_or_gt with k | k
    · exact h.join ht hu hy k
    · exact (e hy).trans (h.join ht hu hy k)
  obtain ⟨w, hw, ew, ea⟩ := filling h.roomy.op (h.well ht hu)
    ((branch_reg _ ht u).mono (fun _ hy => hy.1)) g
  refine ⟨w, hw, ew, fun i => ?_⟩
  cases i
  · exact ea
  · exact ea.trans e

def Local (a : House s) (t : 𝓡) (S : Set AsymptoticVector3) (M : ℝ) : Prop :=
  ∀ x ∈ S ∩ domain, ‖(a.well t x).1‖ ≤ M

variable {t : 𝓡} {M : ℝ}

theorem Filled.pot {u w} (h : Filled S a t u w) (hu : u ∈ parts)
    (hs : Roomy S) (hp : Local a t S M) :
    ∀ x ∈ S, ‖potential w x‖ ≤ M := by
  intro x hx
  have hx' := hs.op.isOpen.mem_nhds hx
  have := wet x
  refine le_of_tendsto ((h.reg.fst.continuousOn.continuousAt hx').norm.mono_left
    (nhdsWithin_le_nhds (s := domain))) ?_
  filter_upwards [nhdsWithin_le_nhds hx', self_mem_nhdsWithin] with y hy hd
  rw [h.well ⟨hy, hd⟩]
  exact (part_norm hu _).trans (hp _ ⟨hy, hd⟩)

open Bornology
variable [NearlyInternal.ColKernelTheory]

/-- Uniqueness: zero jump and decay. -/
theorem null (h : ClearRoom univ a) (ht : t ∈ s.tile.dom)
    (hd : Tendsto (fun x => (a.well t x).1) (cobounded AsymptoticVector3) (𝓝 0)) :
    (∀ x ∈ domain, a.well t x = 0) ∧
    ∀ y, inReach y → ∀ i, readAir (face t y) (y 2) (a.air i) = 0 := by
  have both u (hu : u ∈ parts) :
      (∀ x ∈ domain, a.current t u x = 0) ∧
      ∀ y, inReach y → ∀ i, branch (a.air i) t u y = 0 := by
    obtain ⟨w, hw⟩ := h.fill ht hu
    have z : ∀ x, w x = 0 := by
      refine hw.toStill.liouville (squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hd))
      have he : domain ∈ cobounded AsymptoticVector3 := k_boundary.isBounded
      filter_upwards [he] with x hx
      rw [potential, hw.well ⟨trivial, hx⟩]
      exact part_norm hu _
    exact ⟨fun x hx => (hw.well ⟨trivial, hx⟩).symm.trans (z _),
      fun y hy i => (hw.air i ⟨hy, trivial⟩).symm.trans (z _)⟩
  exact ⟨fun x hx => part_zero fun u hu => (both u hu).1 x hx,
    fun y hy i => of_turn_zero fun u hu => (both u hu).2 y hy i⟩

/-- A velocity jet estimate for real and imaginary parts of the extension. -/
structure Waft (a : House s) (t : 𝓡) (S : Set AsymptoticVector3) (r M : ℝ) : Prop where
  fills (u) : u ∈ parts → ∃ w, Filled S a t u w ∧ ∀ x ∈ S,
    JetBound (Metric.closedBall 0 r) (velocity w) x M

variable {r m : ℝ}
open IsUltrametricDist

theorem waft {c : AsymptoticVector3} (h : ClearRoom (Metric.ball c r) a)
    (ht : t ∈ s.tile.dom) (hp : Local a t (Metric.ball c r) M)
    (hr : 0 < r) (hm : M / r ≤ m) :
    Waft a t (Metric.ball c r) r m where
  fills u hu := by
    obtain ⟨w, hw⟩ := h.fill ht hu
    refine ⟨w, hw, fun x hx => ?_⟩
    have g := hw.pot hu h.roomy hp
    rw [ball_eq_of_mem hx] at g hw
    exact (Still.interior hr hw.toStill g).mono hm

omit [Params] [EmissionCurve.Props] [NearlyInternal.ColKernelTheory]

theorem Waft.air (h : Waft a t S r m) {y : AsymptoticVector3} (hy : y ∈ arch S) (i) :
    ‖(readAir (face t y) (y 2) (a.air i)).v‖ ≤ m := by
  refine of_turn_le (a := y 1) fun u hu => ?_
  obtain ⟨w, hw, g⟩ := h.fills u hu
  change ‖(branch _ _ _ _).2‖ ≤ _
  rw [← hw.air i hy]
  exact (g _ hy.2).norm

theorem Waft.speed (h : Waft a t S r m) {x} (hx : x ∈ S ∩ domain) (hm : 0 ≤ m) :
    ‖(a.well t x).2‖ ≤ m := by
  refine (pi_norm_le_iff_of_nonneg hm).mpr fun i => of_parts_le fun u hu => ?_
  obtain ⟨w, hw, g⟩ := h.fills u hu
  change ‖(a.current t u x).2 i‖ ≤ _
  rw [← hw.well hx]
  exact (norm_le_pi_norm ..).trans (g _ hx.1).norm

end ClearRoom

end HarmonicTransfer.Schwarz

end

end OAI.MathematicalPhysics.NavierStokes
