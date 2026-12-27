module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Factor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Faces
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiDiff

/-!
# Transverse restriction: CutEquations by free plaque coordinates

Function germs, and the resulting plaque/frame on the cut.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


variable {B : Boundary X} {E : Boundary Y} {p : B.Plaque} {u : Y ⟶ X}
variable {I : Type} {j : I → p.ι} {v : View R} {y : v.site Y}

namespace Boundary.Plaque

/-- E traces B on a closed subscheme cut out (on this plaque)
by the free coordinates indexed by j. -/
structure Window (p : B.Plaque) (j : I → p.ι)
    (u : Y ⟶ X) (E : Boundary Y) : Prop where
  traces : E.Traces B u
  closed : IsClosedImmersion u.hom.scheme.left
  equations : p.c.CutEquations u.hom (p.z ∘ j)
  inj : Function.Injective j
  free (i) : j i ∉ Set.range p.slot

end Boundary.Plaque

lemma View.Reg.lift_closed [GoodBase R] (u : Y ⟶ X) [IsClosedImmersion u.hom.scheme.left]
    {f : Y.space.All → ℂ} (h : v.Reg f y) :
    ∃ g, v.Reg g (v.map u y) ∧ f =ᶠ[v.nh y] g ∘ u.hom.allApp := by
  cases v with
  | alg => exact Sch.AlgAt.lift_closed u.hom h
  | hol r =>
    obtain ⟨a,ha,e⟩ := u.hom.exists_leftInverse_app (y : Y.space.pt r)
    let t (x : X.space.pt r) := f ⟨r,a x⟩
    let g := Function.extend (Sch.All.mk r) t 0
    have gg (x) : g ⟨r,x⟩ = t x := (Sch.All.injective_mk r).extend_apply _ _ _
    refine ⟨g,(X.reg_hol r _ _).mpr ?_, eventually_map.mpr ?_⟩
    · simp only [gg]
      exact ha.trans_of_eq ((Y.reg_hol r f y).mp h) e.eq_of_nhds
    · filter_upwards [e] with z hz
      rw [Function.comp_apply]
      exact (congrArg (fun w => f ⟨r,w⟩) hz).symm.trans (gg _).symm

private lemma analytic_coord_ker {ι : Type} [Fintype I] [Fintype ι]
    (j : I → ι) (hj : Function.Injective j)
    {x : ι → ℂ} (hx : ∀ i, x (j i) = 0)
    {f : (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f x)
    (he : ∀ᶠ y in 𝓝 x, (∀ i, y (j i) = 0) → f y = 0) :
    ∃ g : I → (ι → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (g i) x) ∧
      ∀ᶠ y in 𝓝 x, f y = ∑ i, g i y * y (j i) := by
  classical
  let e (i) : ι → ℂ := Pi.single (j i) 1
  let q : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := {
    toFun := fun y => y - ∑ i, y (j i) • e i
    map_add' := by
      intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
    map_smul' := by
      intros
      simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply,
        smul_sub, Finset.smul_sum] }
  have vanish (y : ι → ℂ) (i : I) : q y (j i) = 0 := by
    simp [q, e, Pi.single_apply, hj.eq_iff]
  have eq : q x = x := by simp [q,hx]
  have hq : AnalyticAt ℂ q x := q.toContinuousLinearMap.analyticAt x
  obtain ⟨L,hL,h⟩ := analytic_diDiff hf
  have hpair : AnalyticAt ℂ (fun y => (y,q y)) x := analyticAt_id.prod hq
  have ee : (x,q x) = (x,x) := by rw [eq]
  rw [← ee] at hL h
  have hh := hL.comp (f := fun y => (y,q y)) hpair
  refine ⟨fun i y => L (y,q y) (e i),
    fun i => ((ContinuousLinearMap.apply ℂ ℂ (e i)).analyticAt _).comp hh, ?_⟩
  have ht : Tendsto q (𝓝 x) (𝓝 x) := by simpa [ContinuousAt,eq] using hq.continuousAt
  filter_upwards [ht.eventually he, hpair.continuousAt.eventually h] with y hy k
  change f y - f (q y) = L (y,q y) (y - q y) at k
  have d : y - q y = ∑ i, y (j i) • e i := sub_sub_cancel ..
  rw [hy (vanish y),sub_zero,d,map_sum] at k
  rw [k]; exact Finset.sum_congr rfl fun _ _ => (map_smul ..).trans (mul_comm ..)

private lemma ker_coord {r : R →+* ℂ} [Fintype I]
    (j : I → p.ι) (hj : Function.Injective j)
    {x : X.space.pt r} (hx : p.c.contains x)
    (hz : ∀ i, p.vec x (j i) = 0)
    {f : X.space.All → ℂ} (hf : (View.hol r).Reg f x)
    (he : ∀ᶠ z in 𝓝 x, (∀ i, p.vec z (j i) = 0) → f ⟨r,z⟩ = 0) :
    ∃ g : I → X.space.All → ℂ, (∀ i, (View.hol r).Reg (g i) x) ∧
      f =ᶠ[(View.hol r).nh x] (fun z => ∑ i, g i z * p.coordFn (j i) z) := by
  obtain ⟨a,ha⟩ := p.localIso hx
  have t : Tendsto a (𝓝 (p.vec x)) (𝓝 x) := by
    simpa only [ContinuousAt, ha.eq] using ha.hol_inv.continuousAt
  have h := ha.holAt_salon.mp ((X.reg_hol r f x).mp hf)
  have van : ∀ᶠ y in 𝓝 (p.vec x), (∀ i, y (j i) = 0) → f ⟨r,a y⟩ = 0 := by
    filter_upwards [t.eventually he, ha.right] with y hy e hz using
      hy (show ∀ i, (p.vec ∘ a) y (j i) = 0 by rw [e]; exact hz)
  obtain ⟨g,hg,k⟩ := analytic_coord_ker j hj hz h van
  refine ⟨fun i z => g i (fun l => p.coordFn l z),
    fun i => (X.reg_hol r _ x).mpr (ha.hol.post (hg i)), eventually_map.mpr ?_⟩
  filter_upwards [ha.hol.continuousAt.eventually k, ha.left] with z hz e
  exact (congrArg (fun z => f ⟨r,z⟩) e).symm.trans hz

namespace Boundary.Plaque.Window

variable (w : p.Window j u E)
include w

lemma range_map {x : v.site X} (hx : v.atPt x ∈ p.c.region) :
    x ∈ Set.range (v.map u) ↔ ∀ i, p.coordFn (j i) (v.atPt x) = 0 := by
  rw [v.mem_range_map]
  exact w.equations.iff hx

lemma zero {z : Y.space.All} (hx : u.hom.allApp z ∈ p.c.region) (i) :
    p.coordFn (j i) (u.hom.allApp z) = 0 :=
  (w.equations.iff hx).mp (Set.mem_range_self _) i

lemma ker_reg [GoodBase R] [Fintype I] (hx : v.atPt (v.map u y) ∈ p.c.region)
    {f : X.space.All → ℂ} (hf : v.Reg f (v.map u y))
    (he : f ∘ u.hom.allApp =ᶠ[v.nh y] 0) :
    ∃ g : I → X.space.All → ℂ, (∀ i, v.Reg (g i) (v.map u y)) ∧
      f =ᶠ[v.nh (v.map u y)] (fun z => ∑ i, g i z * p.coordFn (j i) z) := by
  have := w.closed
  have h : ∀ᶠ z in 𝓝 y, f (v.atPt (v.map u z)) = 0 :=
    (v.eventually_nh.mp he).mono fun z hz => by rw [v.atPt_map]; exact hz
  rw [(v.isClosedEmbedding_map u).isEmbedding.nhds_eq_comap, eventually_comap] at h
  have he' : ∀ᶠ x in 𝓝 (v.map u y), x ∈ Set.range (v.map u) → f (v.atPt x) = 0 := by
    filter_upwards [h] with x hx
    rintro ⟨z,rfl⟩; exact hx z rfl
  cases v with
  | alg => exact Sch.AlgAt.ker_closed w.equations hx hf he'
  | hol r =>
    have hz := (w.range_map hx).mp (Set.mem_range_self _)
    apply ker_coord j w.inj hx hz hf
    exact ((View.hol r).continuous_atPt.continuousAt.eventually (p.c.region_mem hx)).mp
      (he'.mono fun x h k e => h ((w.range_map k).mpr e))

lemma existsAbove : ∃ c, Sch.AffChart.Above c u.hom p.c :=
  have := w.closed
  Sch.AffChart.exists_above ..

-- Keep all parameters via ensuing signatures.
def chart : Y.space.AffChart := w.existsAbove.choose

lemma above : w.chart.Above u.hom p.c := w.existsAbove.choose_spec

def active : Finset E.I := p.active.preimage w.traces.idx w.traces.idx.injective.injOn

def remap (i : w.active) : p.active := ⟨w.traces.idx i, Finset.mem_preimage.mp i.2⟩

lemma remap_bijective : Function.Bijective w.remap := by
  refine ⟨fun _ _ e => Subtype.ext (w.traces.idx.injective (congrArg Subtype.val e)), ?_⟩
  rintro ⟨i,hi⟩
  obtain ⟨i,rfl⟩ := w.traces.idx.surjective i
  exact ⟨⟨i, Finset.mem_preimage.mpr hi⟩,rfl⟩

def slot : w.active ↪ ↥(Set.range j)ᶜ where
  toFun i := ⟨p.slot (w.remap i), fun ⟨k,e⟩ => w.free k ⟨_,e.symm⟩⟩
  inj' := fun _ _ e =>
    w.remap_bijective.injective (p.slot.injective (congrArg Subtype.val e))

@[instance_reducible]
def plaque : E.Plaque where
  c := w.chart
  ι := ↥(Set.range j)ᶜ
  fintype := Fintype.ofFinite _
  z := fun i => w.above.mapsTo.map (p.z i)
  coord := by have := w.closed; exact p.coord.cut w.above.mapsTo w.equations
  active := w.active
  slot := w.slot
  zero_iff hy i := by
    rw [w.traces.cut, ← w.above.mapsTo.coord hy]
    exact p.zero_iff (w.above.mapsTo.contains hy) (w.remap i)
  inactive hy i hi := by
    rw [w.traces.cut]
    exact p.inactive (w.above.mapsTo.contains hy)
      (fun k => hi (Finset.mem_preimage.mpr k))

def keep : w.plaque.ι ↪ p.ι :=
  ⟨Subtype.val,Subtype.val_injective⟩

lemma keep_mono : StrictMono w.keep := fun _ _ h => h

lemma keep_range : Set.range w.keep = (Set.range j)ᶜ := Subtype.range_val

lemma keep_slot (i : w.plaque.ι) :
    w.keep i ∈ Set.range p.slot ↔ i ∈ Set.range w.plaque.slot := by
  constructor
  · rintro ⟨k,e⟩
    obtain ⟨k,rfl⟩ := w.remap_bijective.surjective k
    exact ⟨k, w.keep.injective e⟩
  · rintro ⟨k,rfl⟩; exact ⟨w.remap k,rfl⟩

variable (hx : v.atPt (v.map u y) ∈ p.c.region)
include hx

lemma mem : v.atPt y ∈ w.plaque.c.region := by
  change _ ∈ w.chart.region
  rw [w.above.region, Set.mem_preimage, ← v.atPt_map]
  exact hx

lemma coord_zero (i : I) :
    p.coordFn (j i) ∘ u.hom.allApp =ᶠ[v.nh y] 0 :=
  ((v.map_nh u y).eventually ((p.c.region_mem hx).filter_mono (v.nh_le _))).mono fun _ k =>
    w.zero k i

lemma df_zero (i : I) :
    Y.Match (v.nh y) (u.raw (X.df (p.coordFn (j i)))) 0 := by
  apply (raw_df u (.of_algAt (p.coord_algAt hx _))).trans
  simpa using df_nh (w.coord_zero hx i)

lemma coord_keep (i : w.plaque.ι) :
    p.coordFn (w.keep i) ∘ u.hom.allApp =ᶠ[v.nh y] w.plaque.coordFn i :=
  ((w.plaque.c.region_mem (w.mem hx)).filter_mono (v.nh_le _)).mono fun _ k =>
    w.above.mapsTo.value _ k

lemma atom_keep (i : w.plaque.ι) :
    Y.Match (v.nh y) (u.raw (p.atom (w.keep i))) (w.plaque.atom i) := by
  have hr : v.Reg (p.coordFn (w.keep i)) (v.map u y) := .of_algAt (p.coord_algAt hx _)
  simp only [atom, w.keep_slot]
  split
  · exact (raw_dLog u hr).trans (dLog_nh (w.coord_keep hx _))
  · exact (raw_df u hr).trans (df_nh (w.coord_keep hx _))

lemma mono_keep (s : Finset w.plaque.ι) :
    Y.Match (v.nh y) (u.raw (p.mono (s.map w.keep))) (w.plaque.mono s) := by
  rw [mono, Finset.map_eq_image, pword_image w.keep_mono, map_pword]
  exact QP.Match.word s fun i _ => w.atom_keep hx i

end Boundary.Plaque.Window

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
