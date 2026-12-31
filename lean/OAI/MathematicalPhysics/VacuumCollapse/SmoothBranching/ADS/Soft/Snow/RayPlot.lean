module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Snow.RayRadial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice.Score

/-!
# Exact packet optics

Here we build packets for angular forcing in ADS ysoft and xray.
Exact incidence on the sheets, averaging of current and response,
low-kernel probe, unfolding. The weak form and reading extraction
will also use operator algebra.

We also prepare the integral estimates: `Drum.schur`, `Drum.weigh`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Snow

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix RealArith Ultra.Grow

set_option genSizeOf false
set_option genInjectivity false

open Micro Ultra RM Years Action Matrix Set Filter MeasureTheory
open WGeo Null Packet
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Real Years.TimePrice Bay

open Null.RayPrice

/-! ## Incidence -/

lemma angle_cts (b) : Continuous (angle b) := by
  cases b
  · exact continuous_induced_rng.mpr continuous_subtype_val.neg
  · exact continuous_id

lemma polar_cts : Continuous (Function.uncurry S3.polar) :=
  (show Cd (line ×ᵐ S2) S3 1 (Function.uncurry S3.polar) from
    fun p => S3.cdAt_polar ((cd_fst reg_line).cm p) (cd_snd S2.reg p)).continuous

lemma sheet_cts (b) : Continuous (Function.uncurry (Packet.sheet b)) := by
  cases b
  · refine continuous_fst.prodMk (continuous_induced_rng.mpr ?_)
    exact (continuous_subtype_val.comp (polar_cts.comp
      (continuous_fst.prodMk ((angle_cts false).comp continuous_snd)))).neg
  · exact continuous_fst.prodMk polar_cts

lemma xyz_sheet (b t n) : S3.xyz (Packet.sheet b t n).2 = Real.sin t • n.1 := by
  cases b
  · change -S3.xyz (S3.polar t (-n)) = _
    rw [S3.xyz_polar, show (-n).1 = -n.1 from rfl, smul_neg, neg_neg]
  · exact S3.xyz_polar ..

def zCos (b : Bool) (t : ℝ) : ℝ := if b then Real.cos t else -Real.cos t
lemma z_sheet (b t n) : S3.z (Packet.sheet b t n).2 = zCos b t := by cases b <;> rfl

lemma mirror_sheet (b t n) : ESU.mirror (Packet.sheet b t n) = Packet.sheet (!b) t n := by
  refine Prod.ext rfl (show S3.mirror _ = _ from S3.ext_xyz_z ?_ ?_)
  · rw [S3.xyz_mirror, xyz_sheet, xyz_sheet]
  · rw [S3.z_mirror, z_sheet, z_sheet]
    cases b <;> simp [zCos]

open S3 in
lemma rotate_polar (t) (n : S2) : rotate (polar t n) *ᵥ n.1 = n.1 := by
  have e : (polar (π/2) n).1 = packQ n.1 0 := by
    rw [val_polar, Real.sin_pi_div_two, Real.cos_pi_div_two, one_smul]
  rw [rotate_mulVec, S3.adj, ← e, ← val_mul, ← val_mul, ← polar_add, add_comm t, polar_add,
    mul_inv_cancel_right, e, imQ_packQ]

lemma rot_angle (b t n) :
    Reflection.rot (Packet.sheet b t n).2 *ᵥ (angle b n).1 = (angle (!b) n).1 := by
  have e : S3.rotate (Packet.sheet b t n).2 *ᵥ (angle b n).1 = (angle b n).1 := by
    cases b
    · change S3.rotate (-S3.polar t (-n)) *ᵥ (-n).1 = (-n).1
      rw [S3.rotate_neg, rotate_polar]
    · exact rotate_polar ..
  change -S3.rotate _ *ᵥ _ = _
  rw [neg_mulVec, ← e, mulVec_mulVec, ← S3.rotate_mul, inv_mul_cancel, S3.rotate_one, one_mulVec]
  cases b
  · exact neg_neg _
  · rfl

private lemma no_jump {p q : ℝ → S3} (hp : Continuous p) (hq : Continuous q)
    (h : ∀ t, p t = q t ∨ p t = -q t) {s} (e : p s = q s) (t) :
    p t = q t := by
  have hn : Continuous fun t => -q t :=
    continuous_induced_rng.mpr (continuous_subtype_val.comp hq).neg
  have ho : IsOpen {u | p u = q u} := by
    convert (isClosed_eq hp hn).isOpen_compl using 1
    ext u
    change p u = q u ↔ p u ≠ -q u
    refine ⟨fun e d => ?_, (h u).resolve_right⟩
    exact sph.incl_ne_zero _ (neg_eq_self.mp (congrArg Subtype.val (d.symm.trans e)))
  exact (Set.eq_univ_iff_forall.mp
    (IsClopen.eq_univ ⟨isClosed_eq hp hq, ho⟩ ⟨s, e⟩)) t

def Bell (s : ℝ) : Prop := Real.sin s = 0 ∧ Real.cos s = 1
lemma bell_zero : Bell 0 := ⟨Real.sin_zero, Real.cos_zero⟩
lemma bell_date (j) : Bell (date j) := by
  unfold Bell date
  rw [mul_comm, ← zero_add ((j:ℝ) * _), Real.sin_add_nat_mul_two_pi,
    Real.cos_add_nat_mul_two_pi]
  exact bell_zero

lemma Bell.polar {s} (hs : Bell s) (n : S2) : S3.polar s n = 1 :=
  S3.ext_xyz_z (by rw [S3.xyz_polar, hs.1, zero_smul, S3.xyz_one])
    (by rw [S3.z_polar, hs.2, S3.z_one])

/-- Track of an angular stream, in sheet coordinates. -/
def rail (p : Stream) (b : Bool) (n : S2) : Rail where
  x t := (Packet.sheet b t (p.u t n)).2
  a t := angle b (p.u t n)

def seed (b : Bool) (n : S2) : Ray.Point :=
  if b then launchPt n else (-1, -n.1)

lemma seed_ne (b : Bool) (n : S2) : (seed b n).2 ≠ 0 := by
  cases b
  · exact ne_n (-n)
  · exact ne_n n

lemma mirror_launch (n : S2) : Ray.mirror (launchPt n) = seed false n := by
  refine Prod.ext (show -(1 : S3)⁻¹ = -1 by rw [inv_one]) ?_
  change -S3.rotate 1⁻¹ *ᵥ n.1 = -n.1
  rw [inv_one, S3.rotate_one, neg_mulVec, one_mulVec]

section
variable [Request] [Design] [Moment]

structure Incidence (g : Ray.Metric) : Prop where
  good : Ray.Good g
  even : Rail.Even g
  aligned : Leak.Rays.Aligned g
  sheets : Yard.Sheets g

namespace Incidence

variable {g : Ray.Metric} (h : Incidence g)
include h

lemma cov (b t n) : rootCov (g (Packet.sheet b t n)) .pos (angle b n).1 =
    vecT (-1) (angle b n).1 := by
  have e := (h.good.reg (Packet.sheet b t n)).rootCov_of_sign .pos
    (p := vecT (-1) (angle b n).1) (by
      rw [Ray.vecT_eq_tx]
      exact h.sheets t _ _ (by cases b; exact .inr rfl; exact .inl rfl))
      (by rw [vecT_zero]; change 1 * (-1:ℝ) < 0; norm_num)
  rwa [space_vecT, eq_comm] at e

variable [Ray.FlowTheory] {s : ℝ}

lemma north (hs : Bell s) (n : S2) (t) :
    (northPt g s t n).1 = S3.polar t ((stream g s).u t n) := by
  let p := Rail.fromPoint g s (launchPt n)
  have hp := Rail.follows_fromPoint h.good s (launchNe n)
  change p.x t = S3.polar t (p.a t)
  apply no_jump (hp.cont_x h.good)
    (polar_cts.comp (continuous_id.prodMk (hp.cont_a h.good))) _ (s := s)
  · change (Ray.flow g _ _ _ _).1 = S3.polar s (p.a s)
    rw [hs.polar, h.good.flow_self _ _ (launchNe n)]
    rfl
  · intro u
    obtain ⟨v, he, hv⟩ := h.aligned.radial (s, 1) ⟨hs.1, Or.inl rfl⟩ .pos n.1 (ne_n n) u
    have he : p.a u = v := Subtype.ext (by
      have hf := sph.incl_toSph (h.good.flow_ne .pos s u (launchNe n))
      exact hf.trans ((one_smul ℝ _).symm.trans he))
    subst v
    exact hv

lemma energy (s t) (n : S2) : 0 < (stream g s).e t n :=
  rad_pos_iff.mpr (h.good.flow_ne .pos s t (launchNe n))

variable [Ray.GaugeTheory]

lemma flow (hs : Bell s) (t) (b) (n : S2) :
    Ray.flow g .pos s t (seed b n) =
      ((Packet.sheet b t ((stream g s).u t n)).2,
        (stream g s).e t n • (angle b ((stream g s).u t n)).1) := by
  have he : Ray.flow g .pos s t (launchPt n) =
      ((Packet.sheet true t ((stream g s).u t n)).2,
        (stream g s).e t n • (angle true ((stream g s).u t n)).1) :=
    Prod.ext (h.north hs n t) (rad_tos _).symm
  cases b
  · rw [← mirror_launch, h.good.flow_mirror h.good h.even _ _ _ (launchNe n), he]
    refine Prod.ext (congrArg Prod.snd (mirror_sheet true t _)) ?_
    change Reflection.rot _ *ᵥ ((stream g s).e t n • _) = (stream g s).e t n • _
    rw [mulVec_smul, rot_angle]
    rfl
  · exact he

lemma follows (hs : Bell s) (b) (n : S2) : (rail (stream g s) b n).Follows g := by
  have e : Rail.fromPoint g s (seed b n) = rail (stream g s) b n := by
    unfold Rail.fromPoint rail
    simp only [h.flow hs, sph.toSph_smul (h.energy ..), tos_n]
  rw [← e]
  exact Rail.follows_fromPoint h.good s (seed_ne b n)

lemma sample (hs : Bell s) (t) (b) (n : S2) (K : Query) :
    sampleRay K t (Ray.flow g .pos s t (seed b n)) =
      (stream g s).e t n • K (Packet.sheet b t ((stream g s).u t n))
        (angle b ((stream g s).u t n)) := by
  simp only [h.flow hs, sampleRay, rad_smul, abs_of_pos (h.energy s t n), rad_n, mul_one,
    sph.toSph_smul (h.energy s t n), tos_n]
  rfl

end Incidence
end

lemma Calm.incidence [Request] [Design] [Scene] [Stage] [Yard] [YardOK]
    [Leak.Rays.RayShape] [Geo.Match] (h : Calm Yard.dome) :
    Ev (Incidence Yard.dome) := by
  filter_upwards [h.good, YardOK.setup, both_eq, Leak.Rays.RayShape.align]
    with i g hz e ha
  exact ⟨g, hz.circ.mirror, e ▸ ha, hz.circ.sheets_double⟩

/-! ## Averaging on sheets -/

def single (K : Query) (b : Bool) (t n) := K (Packet.sheet b t n) (angle b n)

def LitPair (K : Query) : Prop := ∀ b, Continuous (Function.uncurry (single K b))

lemma single_launch (K : Query) (γ) (b) :
    (dry γ).avg (single K b) = Packet.launch γ b K := by
  simp only [Cloud.avg, dry_wt]
  rfl

def Cloud.roll (a : Cloud) (K : Query) : ℂ :=
  ∑ b, a.avg (single K b)

lemma Incidence.roll [Request] [Design] [Scene] [Yard] [UIdx]
    [Ray.FlowTheory] [Ray.GaugeTheory]
    (h : Incidence Yard.dome)
    {γ} {s} (ha : (wet 0 γ).Clean s) {K : Query} (hk : LitPair K) :
    (wet 0 γ).roll K = markIntegral γ K := by
  rw [Cloud.roll, ← ha.sum _ _ (fun b _ => hk b)]
  unfold markIntegral Cloud.avg
  simp only [show ∀ n, (1, (n : S2).1) = seed true n from fun _ => rfl,
    show ∀ n, (-1, -(n : S2).1) = seed false n from fun _ => rfl,
    h.sample bell_zero, Fintype.sum_bool, Cloud.wt, mul_smul, ← smul_add]
  rfl

/-- A continuous pair of tests and its reading. -/
def Reads (a : Cloud) (K : Query) (c : ℂ) : Prop := LitPair K ∧ a.roll K = c

namespace Reads
variable {a : Cloud} {s : ℝ} (ha : a.Clean s)
include ha

lemma sum {ι : Type} (s : Finset ι) (K : ι → Query) (c : ι → ℂ)
    (h : ∀ i ∈ s, Reads a (K i) (c i)) :
    Reads a (fun y u => ∑ i ∈ s, K i y u) (∑ i ∈ s, c i) := by
  refine ⟨fun b => continuous_finsetSum _ fun i hi => (h i hi).1 b, ?_⟩
  unfold Cloud.roll
  refine (Finset.sum_congr rfl fun b _ => ha.sum s
    (fun i => single (K i) b) (fun i hi => (h i hi).1 b)).trans ?_
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i hi => (h i hi).2)

lemma add {K L} {c d} (h : Reads a K c) (g : Reads a L d) :
    Reads a (fun y u => K y u + L y u) (c+d) := by
  refine ⟨fun b => (h.1 b).add (g.1 b), ?_⟩
  rw [← h.2, ← g.2, Cloud.roll, Cloud.roll, Cloud.roll, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => ha.add (h.1 b) (g.1 b)

end Reads

/-! ## Averaging modes -/

section
variable {I : Type} {a : Cloud} {s : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def harvest (a : Cloud) (F : ℝ → S2 → Arr I) : Arr I :=
  fun i => a.avg (fun t n => F t n i)

variable {F : ℝ → S2 → Arr I}

lemma harvest_map (ha : a.Clean s) (hf : Palette (Function.uncurry F))
    (L : Arr I →ₗ[ℝ] E) :
    L (harvest a F) = a.avg (fun t n => L (F t n)) := by
  classical
  obtain ⟨p, hp, hm⟩ := hf.few
  let := hp.fintype
  let G : ℝ → S2 → (p → ℂ) := fun t n i => F t n i
  have hc : Continuous (Function.uncurry G) :=
    continuous_pi fun i => (continuous_apply _).comp hf.cont
  let V : (p → ℂ) →ₗ[ℝ] Arr I := LinearMap.pi fun i =>
    if h : i ∈ p then LinearMap.proj ⟨i, h⟩ else 0
  have e (t n) : V (G t n) = F t n := by
    funext i
    rw [LinearMap.pi_apply]
    split
    · rfl
    · exact (not_ne_iff.mp (mt (@hm (t, n) i) ‹_›)).symm
  have e' : harvest a F = V (a.avg G) := by
    funext i
    refine Eq.trans ?_ (ha.clm hc
      ((LinearMap.proj i).comp V).toContinuousLinearMap).symm
    change a.avg _ = a.avg (fun t n => V (G t n) i)
    simp only [e]
  rw [e']
  refine (ha.clm hc (L.comp V).toContinuousLinearMap).trans ?_
  change a.avg (fun t n => L (V (G t n))) = _
  simp only [e]

lemma harvest_fixed (ha : a.Clean s) (hf : Palette (Function.uncurry F))
    (L : Arr I →ₗ[ℝ] Arr I) (e : ∀ t n, L (F t n) = F t n) :
    L (harvest a F) = harvest a F := by
  funext i
  refine (harvest_map ha hf ((LinearMap.proj i).comp L)).trans ?_
  simp only [LinearMap.comp_apply, e]
  rfl

lemma harvest_range (ha : a.Clean s) (hf : Palette (Function.uncurry F))
    (B : Arr I →ₗ[ℂ] Arr I) (e : ∀ t n, F t n ∈ B.range) :
    harvest a F ∈ B.range :=
  let ⟨R, h⟩ := Palette.section_of B
  ⟨_, harvest_fixed ha hf ((B.comp R).restrictScalars ℝ) fun t n => h _ (e t n)⟩

lemma harvest_passage (ha : a.Clean s) (hf : Continuous (Function.uncurry F))
    {b : Cloud} {f} (hb : Passage a b f) :
    harvest a F = harvest b F :=
  funext fun i => ha.passage (F := fun t n => F t n i) ((continuous_apply i).comp hf) hb

lemma harvest_zero (h : ∀ t n, a.wt t n = 0 ∨ F t (a.u t n) = 0) :
    harvest a F = 0 := by
  funext i
  have e (t n) : a.wt t n • F t (a.u t n) i = 0 := by
    rcases h t n with e|e <;> simp [e]
  simp [harvest, Cloud.avg, e]

end

lemma bar_rsmul {I : Type} [Swap I] (c : ℝ) (v : CField I) : cbar (c • v) = c • cbar v := by
  rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]

def bar {I : Type} [Swap I] : CField I →ₗ[ℝ] CField I where
  toFun := cbar
  map_add' := map_add cbar
  map_smul' := bar_rsmul

/-! ## Labels -/

def ticket (l : Label) (flip : Bool := false) : Event := ⟨l.k, l.tile, flip⟩

def pairLabels : (Σ _ : ℝ, Tile × Bool) ↪ Label :=
  ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl⟩

def asEvent : Label ↪ Event :=
  ⟨fun l => ticket l l.north, by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl⟩

section
variable [Request] [Design]
section
variable [Scene] [UIdx] [Mosaic]

def labels : Finset Label :=
  (scales.sigma fun k => tiles k ×ˢ Finset.univ).map pairLabels

lemma labels_mem {l : Label} : l ∈ labels ↔ l.k ∈ scales ∧ l.tile ∈ tiles l.k := by
  simp only [labels, Finset.mem_map, Finset.mem_sigma, Finset.mem_product, Finset.mem_univ,
    and_true]
  exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h => ⟨⟨l.k, l.tile, l.north⟩, h, rfl⟩⟩

lemma ticket_mem {l} (h : l ∈ labels) (flip := false) : ticket l flip ∈ events :=
  let ⟨hk, ht⟩ := labels_mem.mp h
  (mem_events _).mpr ⟨(Finset.mem_filter.mp hk).1, ht⟩

lemma events_eq : (events.filter fun e => e.k ≤ lowRadius) = labels.map asEvent := by
  ext e
  simp only [Finset.mem_filter, mem_events, Finset.mem_map, labels_mem, scales]
  constructor
  · rintro ⟨⟨h, g⟩, u⟩
    exact ⟨⟨e.k, e.tile, e.flip⟩, ⟨⟨h, u⟩, g⟩, rfl⟩
  · rintro ⟨_, ⟨⟨h, u⟩, g⟩, rfl⟩
    exact ⟨⟨h, g⟩, u⟩

lemma sum_labels {M : Type} [AddCommMonoid M] (f : Label → M) :
    ∑ l ∈ labels, f l = ∑ k ∈ scales, ∑ s ∈ tiles k, ∑ b, f ⟨k, s, b⟩ := by
  simp only [labels, Finset.sum_map, Finset.sum_sigma, Finset.sum_product]
  rfl

end

/-! ## Packets -/

inductive Side
  | J
  | T

def bundle (f : Side → RawField) : Packet.Raw := ⟨f .J, f .T⟩

def swap (flip : Bool) : RawField →ₗ[ℂ] RawField :=
  if flip then (reflectState .wall).run else LinearMap.id

omit [Request] [Design] in
lemma turnRaw (e : Event) (x) : e.turnRaw x = swap e.flip x := by
  unfold Event.turnRaw swap; split <;> rfl

variable [RawKit] [TieSym] [Horizon]
section
variable [Moment]

def spark (b : RayBG) (l : Label) (y : ESU) (n : S2) : Side → RawField
  | .J => b.j l.k y n
  | .T => b.echo l.tile l.k y n

/-- Signed tile kernel on the sheet. -/
def flake (b : RayBG) (l : Label) (i : Side) (t : ℝ) (n : S2) :=
  let y := Packet.sheet l.north t n
  (ticket l).signed y • spark b l y (angle l.north n) i

/-- The two fields of a packet at a label. -/
def seedling (b : RayBG) (a : Cloud) (l : Label) (i : Side) : RawField :=
  harvest a (flake b l i)

/-- The two summands of the probe (with separate test fields). -/
def hook (b : RayBG) (e : Event) (i : Side) (v : RawField) (y : ESU) (n : S2) : ℂ :=
  match i with
  | .J => e.current b y n (cut e.k v)
  | .T => cbra (e.response b y n) v

structure Sight (b : RayBG) (l : Label) : Prop where
  one : 1 ≤ l.k
  eye (flip : Bool) : Optics (ticket l flip) b

namespace Sight

variable {b : RayBG} {l : Label} {a : Cloud} {s : ℝ}
  (h : Sight b l) (ha : a.Clean s)
include h

lemma cont (i : Side) : Continuous (Function.uncurry (flake b l i)) := by
  have hc : Continuous (fun z : ESU × S2 => spark b l z.1 z.2 i) := by
    cases i
    · exact (h.eye false).j_cont
    · exact (h.eye false).echo_cont
  have g := sheet_cts l.north
  exact ((h.eye false).signed_cont.comp g).smul
    (hc.comp (g.prodMk ((angle_cts _).comp continuous_snd)))

lemma real (i : Side) (t n) : cbar (flake b l i t n) = flake b l i t n := by
  simp only [flake, bar_rsmul]
  congr 1
  cases i
  · exact (h.eye false).j_real ..
  · exact (h.eye false).echo_real ..

lemma range (i : Side) (t n) : ∃ v, cut l.k v = flake b l i t n := by
  change flake b l i t n ∈ (cut l.k).run.range
  unfold flake
  refine Submodule.smul_of_tower_mem _ _ ?_
  cases i
  · exact (h.eye false).j_range ..
  · exact (h.eye false).echo_range ..

variable [CutAPI]

lemma palette (i) : Palette (Function.uncurry (flake b l i)) :=
  Palette.of_range (cut_laws h.one).finite (h.cont i) fun _ => h.range ..

include ha

lemma cut_range (i) : ∃ v, cut l.k v = seedling b a l i :=
  harvest_range ha (h.palette i) _ (h.range i)

lemma finite (i) : FinSupp (seedling b a l i) :=
  let ⟨v, e⟩ := h.cut_range ha i
  e ▸ (cut_laws h.one).finite.ap v

lemma cbar_seedling (i) : cbar (seedling b a l i) = seedling b a l i :=
  harvest_fixed ha (h.palette i) bar (h.real i)

lemma map (i) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (L : RawField →ₗ[ℂ] E) :
    L (seedling b a l i) = a.avg (fun t n => L (flake b l i t n)) :=
  harvest_map ha (h.palette i) (L.restrictScalars ℝ)

lemma testJ (v) : cbra (seedling b a l .J) v = a.avg
    (single (fun y n => l.tile.weight y • Packet.testJ b v l.k y n) l.north) := by
  refine (h.map ha .J (leftPair v)).trans (congrArg a.avg ?_)
  funext t n
  change cbra (_ • b.j (ticket l).k _ _) v = _
  rw [cbra_real_smul, (h.eye false).j_test]
  simp only [single, Packet.testJ, smul_smul]
  rfl

lemma testT (v) : cbra (seedling b a l .T) v = a.avg
    (single (fun y n => l.tile.weight y • Packet.testT b v l.tile l.k y n) l.north) := by
  refine (h.map ha .T (leftPair v)).trans (congrArg a.avg ?_)
  funext t n
  change cbra (_ • b.echo (ticket l).tile (ticket l).k _ _) v = _
  rw [cbra_real_smul, (h.eye false).echo_test]
  simp only [single, Packet.testT, smul_smul]
  rfl

end Sight

/-- Reading of one event by testing the unflipped field.
Use the opposite launch in case of a flip. -/
lemma Sight.hook_eq [MirrorOK] {b l} (h : Sight b l) (f : Bool) (i) (v) (t n) :
    single (hook b (ticket l f) i v) (xor f l.north) t n =
      cbra (swap f (flake b l i t n)) v := by
  let e := ticket l f
  let o := xor f l.north
  let y := Packet.sheet o t n
  let u := angle o n
  change hook b e i v y u = cbra (swap e.flip _) v
  have hy : e.turn y = Packet.sheet l.north t n := by
    cases f
    · simp [Event.turn, e, y, o, ticket]
    · simpa [Event.turn, e, ticket, y, o] using mirror_sheet o t n
  have hu : e.turnAngle y u = angle l.north n := by
    cases f
    · simp [Event.turnAngle, e, u, o, ticket]
    · change sph.toSph _ = _
      unfold y u
      rw [rot_angle, tos_n]
      simp [o]
  have fw : flake b l i t n = e.signed y • spark b l (e.turn y) (e.turnAngle y u) i := by
    rw [Event.signed, Event.weight, hu, hy]
    rfl
  rw [fw, (swap _).map_smul_of_tower, cbra_real_smul, ← turnRaw]
  have he : Optics e b := h.eye f
  cases i
  · change _ = _ • cbra (e.turnRaw (b.j e.k _ _)) _
    rw [turn_cbra e (by rw [he.j_real]; exact he.j_finite ..)]
    exact he.current_test ..
  · change cbra (e.response b y u) _ = _
    rw [Event.response_eq, cbra_real_smul]
    rfl

lemma hook_reads [CutAPI] [MirrorOK] {b k s}
    (h : ∀ n, Sight b ⟨k, s, n⟩) {a : Cloud} {r} (ha : a.Clean r)
    (f : Bool) (i) (v) :
    Reads a (hook b ⟨k, s, f⟩ i v)
      (∑ n, cbra (swap f (seedling b a ⟨k, s, n⟩ i)) v) := by
  let L := leftPair v ∘ₗ swap f
  let F := single (hook b ⟨k, s, f⟩ i v)
  have e (n) : F (xor f n) = fun t u => L (flake b ⟨k, s, n⟩ i t u) := by
    funext t u; exact (h n).hook_eq f i v t u
  constructor
  · intro n
    have hn : n = xor f (xor f n) := by cases n <;> cases f <;> rfl
    change Continuous (Function.uncurry (F n))
    rw [hn, e]
    exact ((h _).palette i).map _
  · calc
      _ = ∑ n, a.avg (F (xor f n)) := by
        change ∑ n, a.avg (F n) = _
        cases f <;> simp [add_comm]
      _ = _ := Finset.sum_congr rfl fun n _ => by
        rw [e]
        exact ((h n).map ha i L).symm

end

variable [Scene] [Mosaic]
section
variable [UIdx]

def twice (x : StateField) := x + reflectState .wall x

def bank (b : RayBG) (a : Cloud) (i : Side) : RawField :=
  ∑ l ∈ labels, twice (seedling b a l i)

def parcelK (b : RayBG) (a : Cloud) (i : Side) (k : ℝ) : RawField :=
  ∑ s ∈ tiles k, ∑ n, twice (seedling b a ⟨k, s, n⟩ i)

lemma bank_sum (b a i) : bank b a i = ∑ k ∈ scales, parcelK b a i k :=
  sum_labels _

lemma bank_wall [MirrorOK] (b a i) : reflectState .wall (bank b a i) = bank b a i := by
  rw [bank, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [twice, map_add, MirrorOK.state.inv, add_comm]

lemma bank_zero (b : RayBG) {a : Cloud} (h : a.γ = 0) (i) : bank b a i = 0 := by
  rw [bank]
  apply Finset.sum_eq_zero
  intro l _
  have e : seedling b a l i = 0 :=
    harvest_zero fun t n => Or.inl (by simp [Cloud.wt, h])
  simp [twice, e]

structure Gallery (b : RayBG) : Prop where
  sight : ∀ l ∈ labels, Sight b l
  partition : ∀ k ∈ scales, ∀ y,
    ∑ s ∈ tiles k, (s.weight y + s.weight (ESU.mirror y)) = 1

namespace Gallery
variable {b} (h : Gallery b) {a : Cloud} {r} (ha : a.Clean r)
include h ha

lemma passage {a'} {f} (hb : Passage a a' f) (i) :
    bank b a i = bank b a' i :=
  Finset.sum_congr rfl fun _ hl =>
    congrArg twice (harvest_passage ha ((h.sight _ hl).cont i) hb)

variable [CutAPI] [MirrorOK]

lemma real (i) : cbar (bank b a i) = bank b a i := by
  rw [bank, map_sum]
  exact Finset.sum_congr rfl fun _ hl => by
    rw [twice, map_add, MirrorOK.state.cbar_ap, (h.sight _ hl).cbar_seedling ha]

lemma finite (i) : FinSupp (bank b a i) :=
  FinSupp.sum fun l hl =>
    let hf := (h.sight _ hl).finite ha i
    hf.add (turn_finite (ticket l true) hf)

def probeK (b : RayBG) (i : Side) (k : ℝ) (v : RawField) : Query :=
  fun y n => ∑ s ∈ tiles k, ∑ f, hook b ⟨k, s, f⟩ i v y n

lemma reads (i) {k} (hk : k ∈ scales) (v) :
    Reads a (probeK b i k v) (cbra (parcelK b a i k) v) := by
  change Reads _ _ (leftPair v _)
  rw [parcelK, map_sum]
  refine Reads.sum ha _ (fun s y n => ∑ f, hook b ⟨k, s, f⟩ i v y n) _ fun s hs => ?_
  have e (x) : twice x = ∑ f, swap f x := by
    rw [Fintype.sum_bool, add_comm]; rfl
  simp only [e, map_sum]
  rw [Finset.sum_comm]
  exact Reads.sum ha _ _ _ fun f _ =>
    hook_reads (fun _ => h.sight _ (labels_mem.mpr ⟨hk, hs⟩)) ha f i v

lemma current {k} (hk : k ∈ scales) (v) :
    Reads a (Packet.testJ b v k) (cbra (parcelK b a .J k) v) := by
  have e : probeK b .J k v = Packet.testJ b v k := by
    funext y n
    calc
      _ = ∑ s ∈ tiles k,
          (s.weight y + s.weight (ESU.mirror y)) • Packet.testJ b v k y n := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Fintype.sum_bool, add_smul, add_comm]
            simp only [hook, Event.current, Packet.testJ, smul_smul]
            rfl
      _ = _ := by rw [← Finset.sum_smul, h.partition k hk, one_smul]
  rw [← e]
  exact h.reads ha .J hk v

lemma unfolded (v) (L : Query → ℂ) (hl : ∀ K, LitPair K → a.roll K = L K) :
    cbra (bank b a .J) v = ∑ k ∈ scales, L (Packet.testJ b v k) := by
  change leftPair v _ = _
  rw [bank_sum, map_sum]
  exact Finset.sum_congr rfl fun _ hk =>
    let hr := h.current ha hk v
    hr.2.symm.trans (hl _ hr.1)

lemma roll (v) :
    Reads a (fun y n => lowProbe b y n v)
      (cbra (bank b a .J) v + cbra (bank b a .T) (b.hessian v)) := by
  have r (i) (w) : Reads a (fun y n => ∑ k ∈ scales, probeK b i k w y n)
      (cbra (bank b a i) w) := by
    change Reads _ _ (leftPair w _)
    rw [bank_sum, map_sum]
    exact Reads.sum ha _ _ _ fun _ hk => h.reads ha i hk w
  convert Reads.add ha (r .J v) (r .T (b.hessian v)) using 1
  funext y n
  rw [lowProbe, events_eq, Finset.sum_map, sum_labels]
  simp only [Event.probe, Finset.sum_add_distrib]
  rfl

end Gallery
end
end

section
open scoped DecArith

/-! ## Label counts and support -/

variable [Request] [Design]

lemma scale_one [Moment] [CutAPI] {k : ℝ} (h : k ∈ scales) : 1 ≤ k :=
  (dyads_size (Finset.mem_filter.mp h).1).1

variable [Scene]

lemma count [Sparse] : (↑allBands.card) ≲[puff] 1 := by
  have e : Ev ((allBands.card:ℝ) ≤ dyadCount + 1) :=
    .of_forall (by
      intro
      exact_mod_cast (Finset.card_insert_le ..).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans (Finset.card_range _).le) 1))
  have hc : (↑dyadCount) ≲[puff] 1 := by
    unfold dyadCount
    price []
  price [hc, e]

lemma count_scales [Sparse] : (↑scales.card) ≲[puff] 1 := by
  have e : Ev ((scales.card:ℝ) ≤ allBands.card) :=
    .of_forall (by
      intro
      exact_mod_cast Finset.card_le_card ((Finset.filter_subset ..).trans
        (Finset.subset_insert overflow dyads)))
  price [count, e]

lemma below [Sparse] : Ev (lowRadius ≤ N^Null.thicken) := by
  unfold lowRadius thicken
  price []

variable [Mosaic]

def here [UIdx] (s : ℝ) :=
  labels.filter fun l => arc l.tile.center.1 s ≤ 201

lemma here_card [UIdx] (s : ℝ) :
    (here s).card = ∑ k ∈ scales,
      ((tiles k).filter fun x => arc x.center.1 s ≤ 201).card * 2 := by
  rw [here, Finset.card_eq_sum_ones, Finset.sum_filter, sum_labels]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.card_filter, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_bool, mul_two]

variable [Pace]

lemma count_here [Sparse] [CutAPI] [MosaicOK] (s : Hy ℝ) :
    (↑(here s).card) ≲[puff] 1 := by
  have h : Ev ((↑(here s).card) ≤ scales.card * (d ^ (-5:ℝ) * 2)) := by
    have h201 : Ev (201 ≤ d ^ (-4:ℝ)) := by price []
    filter_upwards [h201, MosaicOK.local_count] with _ h201 hc
    rw [here_card, Nat.cast_sum]
    apply Finset.sum_le_card_nsmul _ _ _ ?_ |>.trans
    · rw [nsmul_eq_mul]
    · intro k hk
      rw [Nat.cast_mul, Nat.cast_ofNat]
      gcongr
      refine le_trans ?_ (hc k (scale_one hk) s)
      gcongr
  price [count_scales, h]

lemma radius_label [Sparse] [CutAPI] [MosaicOK] {l : Hy Label} (h : Ev (l ∈ labels)) :
    Ev (l.tile.R = 1) := by
  filter_upwards [h, below, MosaicOK.shape] with _ h hb ht
  obtain ⟨hk, hl⟩ := labels_mem.mp h
  have h1 := scale_one hk
  have hs := (ht _ h1 _ hl).1
  refine le_antisymm hs.hi (le_trans ?_ hs.lo)
  exact le_max_of_le_right (le_min le_rfl
    ((one_le_div (zero_lt_one.trans_le h1)).mpr ((Finset.mem_filter.mp hk).2.trans hb)))

variable [RawKit] [TieSym]

omit [Pace] in
lemma bank_here [UIdx] [Horizon] {a : Cloud} {s} (ha : a.Clean s)
    {C} (h : ∀ l ∈ labels, Site C (ticket l)) (b) (i) :
    bank b a i = ∑ l ∈ here s, twice (seedling b a l i) := by
  refine (Finset.sum_subset (Finset.filter_subset _ _) (fun l hl hn => ?_)).symm
  have hs := h l hl
  have e : seedling b a l i = 0 := by
    refine harvest_zero fun t n => ?_
    by_cases ht : t ∈ watch s
    swap
    · exact Or.inl (ha.vanish ht n)
    right
    have hw (y : ESU) (hy : y.1 = t) : (ticket l).weight y = 0 := by
      by_contra hne
      refine hn (Finset.mem_filter.mpr ⟨hl, (arc_triangle _ t _).trans ?_⟩)
      have hle : arc t l.tile.center.1 ≤ 0.000001 * (ticket l).tile.R := by
        rw [← hy]; exact le_trans (le_max_left ..) (hs.support hne)
      rw [arc_comm]
      darith [hle, hs.hi, (arc_le t s).trans (mem_watch.mp ht)]
    simp only [flake, Event.signed, hw _ (show (Packet.sheet l.north t (a.u t n)).1 = t from rfl),
      zero_mul, zero_smul]
  simp [e, twice]

variable [Span]

lemma localize [SiteAPI] : Ev (∀ a : Cloud, ∀ s, a.Clean s → ∀ b i,
    bank b a i = ∑ l ∈ here s, twice (seedling b a l i)) := by
  obtain ⟨C, -, h⟩ := SiteAPI.sites
  filter_upwards [h] with _ h a s ha
  refine bank_here ha (C := C) fun l hl => ?_
  exact h.2.1 _ (h.2.2 _ (ticket_mem hl)) (labels_mem.mp hl).2

lemma galleries [Kit] [Stage] [GoodSpan] [CutAPI] [MosaicOK] [OpticsAPI] :
    Ev (Gallery .actual ∧ Gallery .clear) := by
  filter_upwards [OpticsAPI.actual, OpticsAPI.clear, MosaicOK.partition]
    with _ a c p
  have g (b : RayBG) (h : ∀ e ∈ events, Optics e b) : Gallery b :=
    ⟨fun _ hl => ⟨scale_one (labels_mem.mp hl).1, fun _ => h _ (ticket_mem hl _)⟩,
      fun _ hk => p _ (scale_one hk)⟩
  exact ⟨g _ a, g _ c⟩

end

/-! ## Schur estimate

We will estimate the packet fields after integration by parts
along rays. Here is the positive-kernel integral estimate we'll use.

Let d = k⁻¹ + distance of the output x from the tip of the ray at t
with launch angle n. For |t-s| ≤ 200, charge
* cylinder volume at scale d in x, d⁴
* angular area at the same distance scale, (d/arm)² where
  arm = k⁻¹ + |sin t|
* time length at the scale arm/ink, where ink is the cost of
  differentiating through the wall sign.

Thus an integral in t and n of ink/d³ has bounded L² cost in x,
up to logarithmic losses. We implement as a nested charge (`schur`)
to allow a time integration by parts. In transferring a cylinder
charge we average d⁻⁴ over angles first (`Columns.transfer`).
-/

open scoped Null.RayPrice.RailPrices

def arm (k t : ℝ) := k⁻¹ + |Real.sin t|

private lemma alarm {s t : ℝ} (hs : Bell s) (ht : |t-s| ≤ 200) :
    ∃ i ∈ Finset.Icc (-300 : ℤ) 300, |t - (s + i * π / 2)| ≤
      (π/2) * |Real.sin t| * |Real.cos t| := by
  let i := round (2*(t-s)/π)
  have hi : |2*(t-s) - i*π| ≤ π / 2 := by
    have h := abs_sub_round (2*(t-s)/π)
    rw [show 2*(t-s)-i*π = (2*(t-s)/π - i)*π by field_simp, abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_right h Real.pi_pos.le).trans (by rarith)
  refine ⟨i, Finset.mem_Icc.mpr ?_, ?_⟩
  · have h : (-300:ℝ) ≤ i ∧ (i:ℝ) ≤ 300 := by
      constructor <;> apply (mul_le_mul_iff_left₀ Real.pi_pos).mp <;>
        rarith [(abs_le.mp hi).1, (abs_le.mp hi).2, (abs_le.mp ht).1, (abs_le.mp ht).2,
          Real.two_le_pi]
    exact_mod_cast h
  · have h := Real.mul_abs_le_abs_sin hi
    rw [Real.sin_sub_int_mul_pi, Real.sin_two_mul, Real.sin_sub, Real.cos_sub, hs.1, hs.2,
      show 2*(t-s)-i*π = 2*(t-(s+i*π/2)) by ring] at h
    simp [abs_mul, abs_zpow] at h
    field_simp at h ⊢
    rarith [h]

def radiusAt [Period] (P : Stream) (b : Bool) (k : ℝ) (x : ESU) (t : ℝ) (n : S2) :=
  k⁻¹ + cdist x (Packet.sheet b t (P.u t n))

variable [Request] [Design]

def nib [Moment] (k t : ℝ) := hWall k + |Real.cos t|
def ink [Moment] (k t : ℝ) := 1 + (nib k t)⁻¹

variable [Scene]

structure Drum (s k : Hy ℝ) : Prop extends Frequency k where
  bell : Ev (Bell s)
  edges : Ev (1 ≤ k ∧ 0 < hWall k ∧ hWall k ≤ 1)
  coarseWall : hWall k ≐[coarse] 1

lemma grid_price [Sparse] : (↑RayPrice.grid.card) ≲[puff] 1 := by
  simp only [RayPrice.grid, RayPrice.radius, Int.card_Icc]
  price []

lemma drum [Sparse] {s k : Hy ℝ} (hs : Ev (Bell s)) (hk : Ev (1 ≤ k ∧ k ≤ lowRadius)) :
    Drum s k := by
  unfold lowRadius at hk
  refine ⟨⟨?_, ?_⟩, hs, ?_, ?_⟩ <;>
    try unfold hWall
  · price [hk]
  · price [hk]
  · unfold Dwall thicken; price [hk.left]
  · unfold Dwall thicken; price [hk]

namespace Drum
variable {s k : Hy ℝ} (h : Drum s k)
include h

lemma ink_min (t : Hy ℝ) : Ev (1 ≤ ink k t) := by
  unfold Snow.ink nib
  price [h.edges]

variable [Sparse]

lemma clock :
    Pass puff volume (fun t v => Ev (|t-s| ≤ 200) → v * ink k t ≲[puff] arm k t) := by
  have hc : (↑((Finset.Icc (-300 : ℤ) 300) ×ˢ RayPrice.grid).card) ≲[puff] 1 := by
    simp only [Finset.card_product, Nat.cast_mul]
    ugrow [grid_price]
  refine (Pass.regions hc (s := fun p => Metric.closedBall
      (s + p.1*π/2) (Real.exp p.2)) (.of_forall fun _ _ => measure_closedBall_lt_top.ne)).mono ?_
  intro t v _ w ht
  obtain ⟨i, hi⟩ := ev_exists.mp ((h.bell.and ht).mono fun z => alarm z.1 z.2)
  let r : Hy ℝ := π/2 * arm k t * nib k t
  have hb : Ev (|Real.sin t| ≤ 1 ∧ |Real.cos t| ≤ 1) :=
    .of_forall ⟨Real.abs_sin_le_one _, Real.abs_cos_le_one _⟩
  have hp : Ev (0 < r) := by unfold r arm nib; price [h.edges, Real.pi_pos]
  have hr : r ≐[coarse] 1 := by
    unfold r arm nib
    price [h.edges, Real.pi_pos, hb, h.coarseWall, h.scale]
  obtain ⟨j, hj, hj'⟩ := grid_hit hp hr
  have hz : Ev (dist t (s + i*π/2) ≤ r) := by
    unfold r arm nib
    filter_upwards [hi, h.edges] with _ hi he
    rw [_root_.Real.dist_eq]
    refine hi.2.trans ?_
    have hpos := zero_lt_one.trans_le he.1
    have := he.2.1
    gcongr <;> exact le_add_of_nonneg_left (by positivity)
  have hv : v ≲[puff] r := by
    refine (w (i, j) ?_).trans ?_
    · filter_upwards [hi, hj, hz] with _ hi hj hz
      rw [Finset.mem_product]
      exact ⟨⟨hi.1, hj.1⟩, hz.trans hj.2⟩
    · simp only [Real.volume_real_closedBall (Real.exp_pos _).le]
      price [hj']
  unfold r arm nib at hv
  unfold ink arm nib
  price [h.edges, hb, hv]

end Drum

omit [Request] [Design] [Scene] in
private lemma fan_min [Period] [LocalGeoAPI] {C k t : ℝ} (hk : 0 < k)
    (hc : ∀ n m : S2, dist n m ≤ C) (x : ESU) (P : Stream) (b : Bool)
    (hp : Continuous (P.u t)) (hw : Wide (P.u t)) :
    ∃ z : S2, ∀ n, dist n z ≤ (C+4) * radiusAt P b k x t n / arm k t := by
  let y n := Packet.sheet b t (P.u t n)
  have hu : Continuous (fun n => cdist x (y n)) :=
    continuous_cdist.comp (continuous_const.prodMk
      ((sheet_cts b).comp (continuous_const.prodMk hp)))
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty hu.continuousOn
  refine ⟨z, fun n => (le_div_iff₀ (by unfold arm; positivity)).mpr ?_⟩
  have hy : dist (S3.xyz (y n).2) (S3.xyz (y z).2) ≤ cdist (y n) (y z) :=
    le_trans ((dist_pi_le_iff dist_nonneg).mpr (fun i =>
      dist_le_pi_dist (y n).2.1 (y z).2.1 i.castSucc)) (le_max_right ..)
  have g : |Real.sin t| * dist (P.u t n) (P.u t z) ≤ 2 * cdist x (y n) := by
    unfold y at hy
    rw [xyz_sheet, xyz_sheet, dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm,
      Real.norm_eq_abs] at hy
    refine hy.trans ((cdist_triangle (y n) x (y z)).trans ?_)
    rw [cdist_comm (y n), two_mul]
    exact add_le_add le_rfl (hz (mem_univ n))
  change _ * (k⁻¹ + _) ≤ _ * (_ + cdist x (y n))
  have a := mul_le_mul_of_nonneg_right (hc n z) (inv_pos.mpr hk).le
  have d := mul_le_mul_of_nonneg_left (hw n z) (abs_nonneg (Real.sin t))
  have nn := mul_nonneg (dist_nonneg.trans (hc n z)) (cdist_nonneg x (y n))
  linarith only [a, d, nn, g, inv_pos.mpr hk]

namespace Drum
variable {s k : Hy ℝ} (h : Drum s k)
include h

lemma positive (P : Hy Stream) (b : Hy Bool) (x : Hy ESU) (t : Hy ℝ) (n : Hy S2) :
    Ev (0 < arm k t ∧ 0 < radiusAt P b k x t n) := by
  unfold arm radiusAt
  price [h.pos]

variable [LocalGeoAPI] [Sparse]
  (P : Hy Stream) (b : Hy Bool)
  (hp : Ev (Continuous (Function.uncurry P.u)))
include hp

lemma fan (x : Hy ESU) (t : Hy ℝ) (hw : Ev (Wide (P.u t))) :
    Pass puff area2 (fun n v => v ≲[puff] (radiusAt P b k x t n / arm k t)^2) := by
  obtain ⟨C, hc⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := S2)).isBounded
  have c0 : 0 ≤ C := dist_nonneg.trans (hc (mem_univ (Classical.arbitrary _))
    (mem_univ (Classical.arbitrary _)))
  obtain ⟨z, hz⟩ := ev_exists.mp (((hp.and hw).and h.pos).mono fun g =>
    fan_min (t := t) g.2 (fun n m => hc (mem_univ n) (mem_univ m)) x P b
      (g.1.1.comp (continuous_const.prodMk continuous_id)) g.1.2)
  refine (vol_pass grid_price area2 2 (fun n => dist n z)
    (.of_forall inferInstance) (2*π*2) (.of_forall fun r _ => ?_)).mono ?_
  · rw [mul_assoc]; exact cap_area ..
  · intro n v _ w
    have hz' := hz.mono fun g => g n
    have hp' := h.positive P b x t n
    have inf : radiusAt P b k x t n ≐[coarse] 1 :=
      (inflation x (Packet.sheet b t (P.u t n)) h.toFrequency).2
    refine (w _ (Ev.and ?_ hz') ?_).trans ?_
    · price [c0, hp']
    · have hb : Ev (|Real.sin t| ≤ 1) := .of_forall (Real.abs_sin_le_one _)
      unfold arm
      price [inf, h.edges, h.scale, hb, c0]
    · ugrow []

end Drum

private def rush [Period] (P : Stream) (b : Bool) (k : ℝ) (x : ESU) (t : ℝ) (n : S2) :=
  (radiusAt P b k x t n ^ 4)⁻¹

private def flood [Period] (P : Stream) (b : Bool) (k : ℝ) (x : ESU) (t : ℝ) :=
  ∫ n, rush P b k x t n ∂area2

omit [Request] [Design] [Scene] in
private lemma water [Period] [LocalGeoAPI] (P : Stream) (b : Bool) (k : ℝ)
    (hp : Continuous (Function.uncurry P.u)) (hk : 0 < k) :
    (Measurable (Function.uncurry (flood P b k)) ∧
      ∃ C, ∀ x t, 0 < flood P b k x t ∧ flood P b k x t ≤ C) ∧
    (∀ x t, Integrable (rush P b k x t) area2 ∧ 0 ≤ᵐ[area2] rush P b k x t) ∧
    (∀ t, (∫ x, flood P b k x t ∂cylVol) = ∫ n, ∫ x, rush P b k x t n ∂cylVol ∂area2) := by
  have hr (x t n) : 0 < radiusAt P b k x t n :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hk) (cdist_nonneg ..)
  have hc : Continuous (fun p : (ESU × ℝ) × S2 => rush P b k p.1.1 p.1.2 p.2) :=
    ((continuous_const.add (continuous_cdist.comp (continuous_fst.fst.prodMk
      ((sheet_cts b).comp (continuous_fst.snd.prodMk
        (hp.comp (continuous_fst.snd.prodMk continuous_snd))))))).pow 4).inv₀
      (fun _ => pow_ne_zero _ (hr _ _ _).ne')
  have hn x t n : 0 < rush P b k x t n := inv_pos.mpr (pow_pos (hr ..) _)
  have hb x t n : rush P b k x t n ≤ (k⁻¹ ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right (cdist_nonneg ..)) _)
  have hi x t : Integrable (rush P b k x t) area2 :=
    let g := hc.comp ((continuous_const (y := (x, t))).prodMk continuous_id)
    g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨⟨hc.stronglyMeasurable.integral_prod_right.measurable, _, fun x t =>
    ⟨?_, integral_mono (hi x t) (integrable_const _) (hb x t)⟩⟩,
    fun x t => ⟨hi x t, .of_forall fun n => (hn ..).le⟩,
    fun t => integral_integral_swap ?_⟩
  · refine (integral_pos_iff_support_of_nonneg (fun n => (hn x t n).le) (hi x t)).mpr ?_
    rw [Set.eq_univ_of_forall (show ∀ n, n ∈ Function.support (rush P b k x t)
      from fun n => (hn ..).ne')]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  · exact Integrable.of_bound (hc.comp
      ((continuous_fst.prodMk (continuous_const (y := t))).prodMk continuous_snd)
      ).aestronglyMeasurable _
      (.of_forall fun p => (le_of_eq (Real.norm_of_nonneg (hn ..).le)).trans (hb ..))

namespace Drum
variable [LocalGeoAPI] [Sparse] {s k : Hy ℝ} (h : Drum s k)
  (P : Hy Stream) (b : Hy Bool)
  (hp : Ev (Continuous (Function.uncurry P.u)))
include h hp

private lemma columns : Columns puff cylVol volume (flood P b k) := by
  have g := (hp.and h.pos).mono fun a => water P b k a.1 a.2
  refine ⟨g.mono (fun a => ⟨inferInstance, inferInstance, a.1⟩), fun t => ?_⟩
  refine Budget.Bound.trans (.of_ev_eq (g.mono fun a => a.2.2 t)) ?_
  apply (Pass.mass (.of_forall (measure_ne_top area2 _))).integral
  intro n w pw hw
  have bound : (∫ x, rush P b k x t n ∂cylVol) ≲[puff] 1 := by
    apply (h.toFrequency.cyl (Packet.sheet b t (P.u t n)) grid_price).integral
    intro x u pu hu
    unfold rush
    have hi : u ≲[puff] (radiusAt P b k x t n)^4 := hu
    ugrow [hi]
  ugrow [bound, hw]

variable (hw : Ev (∀ t, |t-s| ≤ 200 → Wide (P.u t)))
include hw

/-- Schur estimate in nested-weights form. At an output volume u,
inside a double integral it suffices to estimate with volume factors
v, w under the given constraint; `√u` is the cost of taking L². -/
lemma schur :
    Pass puff cylVol (fun x u =>
      Pass puff volume (fun t v => Ev (|t-s| ≤ 200) →
        Pass puff area2 (fun n w =>
          √u * v * w * ink k t ≲[puff] (radiusAt P b k x t n)^3))) := by
  apply ((h.columns P b hp).transfer h.clock).mono
  intro x u pu hu
  apply (hu.and h.clock).mono
  intro t v pv hv ht
  have hf := h.fan P b hp x t ((hw.and ht).mono fun a => a.1 _ a.2)
  have hi := (hp.and h.pos).mono fun a => (water P b k a.1 a.2).2.1 x t
  apply (hf.and (Pass.one hi)).mono
  intro n w pw hn
  have hk : w * ((radiusAt P b k x t n)^4)⁻¹ ≲[puff] flood P b k x t := hn.2
  ugrow [hv.1 ht, hv.2 ht, hk, hn.1, pu, h.positive P b x t n]

end Drum

section
omit [Request] [Design] [Scene]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Cloud

/-- Integrand after integration by parts along rays of the stream.
F, G are in sheet coordinates. -/
def runoff (a : Cloud) (F G : ℝ → S2 → E) (t : ℝ) (n : S2) :=
  a.recv F t n - deriv (fun v => a.recv G v n) t

structure Warm (a : Cloud) (s : ℝ) (F G : ℝ → S2 → E) : Prop extends Clean a s where
  val : Continuous (Function.uncurry F)
  prim : Continuous (Function.uncurry G)
  diff (t n) : DifferentiableAt ℝ (fun v => a.recv G v n) t
  bound : ∃ C, ∀ t n, ‖a.runoff F G t n‖ ≤ C

variable {a : Cloud} {F G : ℝ → S2 → E} {s : ℝ}

lemma outside {t : ℝ} (h : a.Clean s) (ht : t ∉ watch s) (n : S2) :
    DifferentiableAt ℝ (fun v => a.recv G v n) t ∧ a.runoff F G t n = 0 := by
  have e : (fun v => a.recv G v n) =ᶠ[𝓝 t] (fun _ => 0) :=
    eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds ht) fun _ hu => h.recv_vanish hu n G
  refine ⟨e.differentiableAt_iff.mpr (differentiableAt_const _), ?_⟩
  rw [runoff, h.recv_vanish ht, e.deriv_eq, deriv_const, sub_self]

namespace Warm
variable (h : a.Warm s F G)
include h

lemma meas : StronglyMeasurable (Function.uncurry (a.runoff F G)) := by
  have hf := (h.toClean.recv h.val).stronglyMeasurable
  have hg := h.toClean.recv h.prim
  let k (r : ℝ) (p : ℝ × S2) :=
    r⁻¹ • (a.recv G (p.1+r) p.2 - a.recv G p.1 p.2)
  have hk r : Continuous (k r) := continuous_const.smul
    ((hg.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub hg)
  let d (p : ℝ × S2) := deriv (fun v => a.recv G v p.2) p.1
  change StronglyMeasurable (Function.uncurry (a.recv F) - d)
  refine hf.sub (stronglyMeasurable_of_tendsto (𝓝[≠] 0) (fun r => (hk r).stronglyMeasurable)
    (tendsto_pi_nhds.mpr (fun p => ?_)))
  have z := hasDerivAt_iff_tendsto_slope_zero.mp (h.diff p.1 p.2).hasDerivAt
  exact z

lemma meas_at (t) : StronglyMeasurable (a.runoff F G t) :=
  h.meas.comp_measurable (measurable_const.prodMk measurable_id)

lemma integrable : Integrable (Function.uncurry (a.runoff F G)) (volume.prod area2) := by
  obtain ⟨C, hC⟩ := h.bound
  let S := watch s ×ˢ (univ : Set S2)
  have hf : IsCompact S := isCompact_Icc.prod isCompact_univ
  have : IsFiniteMeasure ((volume.prod area2).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hf.measure_lt_top⟩
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := S)
    (Integrable.of_bound h.meas.aestronglyMeasurable C (.of_forall fun _ => hC ..))
    fun p hp => (outside h.toClean (fun ht => hp ⟨ht, trivial⟩) _).2

lemma angular (t) : Integrable (a.runoff F G t) area2 :=
  let ⟨_, g⟩ := h.bound
  Integrable.of_bound (h.meas_at t).aestronglyMeasurable _ (.of_forall fun _ => g ..)

lemma drain [CompleteSpace E] :
    a.avg F = ∫ t, ∫ n, a.runoff F G t n ∂area2 := by
  rw [integral_integral_swap h.integrable]
  apply integral_congr_ae
  filter_upwards [h.integrable.prod_left_ae, (h.toClean.integ h.val).prod_left_ae] with n hi hf
  let g t := a.recv G t n
  change (∫ t, a.recv F t n) = _
  simp only [Function.uncurry] at hi hf
  rw [← sub_eq_zero, ← integral_sub hf hi]
  have e : (fun t => a.recv F t n) - (fun t => a.runoff F G t n) = deriv g := by
    funext t; simp [runoff, g]
  have hd : Integrable (deriv g) volume := e ▸ hf.sub hi
  have ht : HasCompactSupport g := HasCompactSupport.intro
    (show IsCompact (watch s) from isCompact_Icc)
    fun _ ht => h.toClean.recv_vanish ht _ _
  have hz : Tendsto g (atBot ⊔ atTop) (𝓝 0) := by
    rw [← cocompact_eq_atBot_atTop, ← coclosedCompact_eq_cocompact]
    exact tendsto_const_nhds.congr' (hasCompactSupport_iff_eventuallyEq.mp ht).symm
  change (∫ t, ((fun t => a.recv F t n) - (fun t => a.runoff F G t n)) t) = 0
  rw [e, integral_of_hasDerivAt_of_tendsto (f := g) (fun t => (h.diff t n).hasDerivAt) hd
    (hz.mono_left le_sup_left) (hz.mono_left le_sup_right), sub_self]

variable
  {b : Cloud} {J L : ℝ → S2 → E} (g : b.Warm s J L)
include g

lemma exchange (t) (ft : Turn (a.u t)) (r : ℝ) :
    (∫ n, a.runoff F G t n ∂area2) - r • ∫ n, b.runoff J L t n ∂area2 =
    ∫ n, a.runoff F G t n - (r * fee (a.u t) n) • b.runoff J L t (a.u t n) ∂area2 := by
  have hi : Integrable (fun n => fee (a.u t) n • b.runoff J L t (a.u t n)) area2 := by
    obtain ⟨C, hC⟩ := g.bound
    have hf := ft.cd.cts_fee
    refine (hf.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const C |>.mono'
      (hf.stronglyMeasurable.smul ((g.meas_at t).comp_measurable ft.cd.cts.measurable)
      ).aestronglyMeasurable (.of_forall fun _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC ..) (norm_nonneg _)
  rw [ft.integral (g.meas_at t), ← integral_smul]
  simp only [mul_smul]
  exact (integral_sub (h.angular t) (hi.smul r)).symm

end Warm
end Cloud
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Request] [Design] [Scene] in
lemma warm_of {a : Hy Cloud} {s : Hy ℝ} (ha : Ev (a.Clean s)) (r : Budget) (B : Hy ℝ)
    {F G : Hy (ℝ → S2 → E)}
    (hf : Ev (Continuous (Function.uncurry F)))
    (hg : Ev (Continuous (Function.uncurry G)))
    (check : ∀ t : Hy ℝ, Ev (|t-s| ≤ 200) → ∀ n : Hy S2,
      Ev (DifferentiableAt ℝ (fun v => a.recv G v n) t) ∧ ‖a.runoff F G t n‖ ≲[r] B) :
    Ev (a.Warm s F G) := by
  have hh (t : Hy ℝ) (n : Hy S2) :
      Ev (DifferentiableAt ℝ (fun v => a.recv G v n) t) ∧ ‖a.runoff F G t n‖ ≲[r] B := by
    by_cases ht : Ev (|t-s| ≤ 200)
    · exact check _ ht n
    have h := (ha.and (ev_not.mpr ht)).mono fun z =>
      Cloud.outside (F := F) (G := G) z.1 (mt mem_watch.mp z.2) n
    exact ⟨h.left, Budget.Bound.trans (.of_ev_eq
      (h.right.mono fun e => (congrArg norm e).trans norm_zero)) (by ugrow [])⟩
  have hd : Ev (∀ t n, DifferentiableAt ℝ (fun v => a.recv G v n) t) :=
    ev_forall.mpr fun t => ev_forall.mpr fun n => (hh t n).1
  obtain ⟨C, -, -, hc⟩ := r.uniform (fun _ : ℝ × S2 => True)
    (fun p => ‖a.runoff F G p.1 p.2‖) (fun _ => B) (fun _ _ => (hh _ _).2)
  filter_upwards [ha, hf, hg, hd, hc] with _ ha hf hg hd hc
  exact ⟨ha, hf, hg, hd, _, fun t n => (le_abs_self _).trans (hc (t, n) trivial)⟩

variable [CompleteSpace E] [LocalGeoAPI] [Sparse]

/-- A packet comparison estimate. In sheet coordinates `F`, `J` are
the kernels for two packets and `G`, `L` are their approximate primitives.
The error comparison uses a change of variables in angle:
`a` describes the angular flow, `c` the model packet which in applications
has trivial angular flow. Thus errors can be compared at the same sheet
location even though time derivatives are taken along the flow. -/
lemma Drum.weigh {s k : Hy ℝ} (h : Drum s k) (b : Hy Bool)
    {a c : Hy Cloud} (hc : Ev (a.Clean s))
    (hturn : Ev (∀ t, |t-s| ≤ 200 → Turn (a.u t) ∧ Wide (a.u t)))
    (r A : Hy ℝ) {X : Hy (ESU → E)}
    (packet : ∀ x : Hy ESU, ∃ F G J L : Hy (ℝ → S2 → E),
      Ev (X x = a.avg F - r • c.avg J) ∧
      Ev (a.Warm s F G) ∧ Ev (c.Warm s J L) ∧
      ∀ t : Hy ℝ, Ev (|t-s| ≤ 200) → ∀ n : Hy S2,
        ‖a.runoff F G t n - (r * fee (a.u t) n) • c.runoff J L t (a.u t n)‖ ≲[puff]
          A * ink k t / (radiusAt a.toStream b k x t n)^3) :
    (∫ x, ‖X x‖^2 ∂cylVol) ≲[puff] A^2 := by
  apply (h.schur a.toStream b (hc.mono fun g => g.fluid.u)
    (hturn.mono fun g t ht => (g t ht).2)).integral
  intro x u pu hu
  obtain ⟨F, G, J, L, e, hf, hj, bound⟩ := packet x
  let f : Hy (ℝ → E) := fun t => ∫ n, a.runoff F G t n ∂area2
  let j : Hy (ℝ → E) := fun t => ∫ n, c.runoff J L t n ∂area2
  have ex : Ev (‖X x‖ = ‖∫ t, f t - r • j t‖) := by
    filter_upwards [e, hf, hj] with _ e hf hj
    rw [e, hf.drain, hj.drain, ← integral_smul]
    exact congrArg norm (integral_sub hf.integrable.integral_prod_left
      (hj.integrable.integral_prod_left.smul r)).symm
  suffices ‖X x‖ ≲[puff] A / √u by price [this, pu]
  refine Budget.Bound.trans (.of_ev_eq ex) (hu.norm_integral ?_)
  intro t v pv hv
  suffices ‖f t - r • j t‖ ≲[puff] A / √u / v by price [this, pv]
  by_cases ht : Ev (|t-s| ≤ 200)
  · have et := ((hf.and hj).and (hturn.and ht)).mono fun z =>
      congrArg norm (z.1.1.exchange z.1.2 t (z.2.1 _ z.2.2).1 r)
    refine Budget.Bound.trans (.of_ev_eq et) ((hv ht).norm_integral ?_)
    intro n w pw hw
    price [bound t ht n, pu, pv, hw]
  · have hz : Ev (‖f t - r • j t‖ = 0) := by
      filter_upwards [hf, hj, ev_not.mpr ht] with _ hf hj ht
      simp only [f, j,
        fun n => (Cloud.outside (F := F) (G := G) hf.toClean (mt mem_watch.mp ht) n).2,
        fun n => (Cloud.outside (F := J) (G := L) hj.toClean (mt mem_watch.mp ht) n).2]
      simp
    ugrow [hz]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Snow
