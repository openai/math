module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Affine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen

/-! # Line bundles as vector bundles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory
namespace BSD.P6.PathMark

universe v u v' u'

namespace VB
open BSD.Common.Sch Filter Topology
open scoped Classical

variable {X Y : QP ℚ}

namespace Line
variable (L : LineBundle X.space)

abbrev Field := ∀ x : X.space.All, L.fiber x.pt

def value (c : X.space.AffChart) (v : L.fiber c.pt) : Field L :=
  fun x => if h : x ∈ c.region then L.map (c.lift h) (c.lift_a h) (c.map_lift h) v else 0

def Regular (v : Field L) (x : X.space.All) : Prop :=
  ∃ (c : X.space.AffChart) (a : L.fiber c.pt),
    x ∈ c.region ∧ ∀ᶠ y in 𝓝 x, v y = value L c a y

theorem trans_eq {S T : Type} [CommRing S] [CommRing T] {f : ℚ →+* S} {g : ℚ →+* T}
    {x : X.space.pt f} {y : X.space.pt g} {i j : S →+* T} {h h'} {e : X.space.map i h x = y}
    {e' : X.space.map j h' x = y} {a}
    (p : i = j) : L.map i h e a = L.map j h' e' a := by cases p; rfl

theorem value_map (u : Y ⟶ X) {d : Y.space.AffChart} {c : X.space.AffChart}
    (h : d.MapsTo u.hom c) (a : L.fiber c.pt) {y} (hy : y ∈ d.region) :
    value L c a (u.hom.allApp y) =
      value (L.pull u.hom) d (L.map h.map h.triangle h.app_pt a) y := by
  rw [value, value, _root_.dite_eq_left hy, _root_.dite_eq_left (h.region_mapsTo hy)]
  unfold LineBundle.pull
  erw [L.map_map]
  exact trans_eq L (h.lift hy)

variable {L} {x : X.space.All} {v w : Field L}

theorem Regular.pull (u : Y ⟶ X) {y} (r : Regular L v (u.hom.allApp y)) :
    Regular (L.pull u.hom) (fun z => v (u.hom.allApp z)) y := by
  obtain ⟨c,a,hy,h⟩ := r
  obtain ⟨d,hd,e⟩ := AffChart.exists_mapsTo (u := u.hom) (x := y.pt) hy
  refine ⟨d,L.map e.map e.triangle e.app_pt a,hd,?_⟩
  filter_upwards [d.region_mem (x := y) hd,(u.hom.continuous_allApp.tendsto y).eventually h]
    with _ k h
  exact h.trans (value_map L u e a k)

open AffChart

variable {c d : X.space.AffChart}

def smaller (h : d ≤ c) :=
  L.map (res h) (res_a h) (map_res h)

theorem smaller_value (h : d ≤ c) (a) (hx : x ∈ d.region) :
    value L c a x = value L d (smaller h a) x :=
  value_map L (𝟙 X) (d := d) (c := c) (contains_mono h d.contains_pt) a hx

theorem Regular.shrink (r : Regular L v x) (hc : x ∈ c.region) :
    ∃ d : X.space.AffChart, d ≤ c ∧ x ∈ d.region ∧
      ∃ b, ∀ y ∈ d.region, v y = value L d b y := by
  obtain ⟨e,a,hx,h⟩ := r
  obtain ⟨z,hz,k,hv⟩ := e.exists_away_region_le hx ((c.mem_region' x).mp hc) h
  exact ⟨_,k,hz,smaller (e.away_le z) a,
    fun _ hy => (hv _ hy).trans (smaller_value _ _ hy)⟩

@[instance_reducible]
def rule (L : LineBundle X.space) : Rule X (fun x => L.fiber x.pt) where
  Valid := Regular L
  event := by
    rintro v x ⟨c,a,hx,h⟩
    filter_upwards [c.region_mem hx,eventually_eventually_nhds.mpr h] with _ hy k
    exact ⟨c,a,hy,k⟩
  cong := by
    rintro v w x ⟨c,a,hx,h⟩ e
    exact ⟨c,a,hx,(e.and h).mono (fun _ he => he.1.symm.trans he.2)⟩
  zero x := by
    obtain ⟨c,hc⟩ := X.space.exists_affChart_contains x.pt
    refine ⟨c,0,hc,(c.region_mem (x := x) hc).mono fun _ hy => ?_⟩
    rw [value, _root_.dite_eq_left hy, map_zero]; rfl
  add := by
    rintro v w x ⟨c,a,hx,h⟩ hw
    obtain ⟨d,k,hd,b,hb⟩ := hw.shrink hx
    refine ⟨d,smaller k a + b,hd,?_⟩
    filter_upwards [d.region_mem hd,h] with y hy e
    rw [Pi.add_apply, e, hb _ hy, smaller_value k a hy]
    simp [value, hy]
  smul := by
    rintro f v x ⟨c,a,hx,h⟩ hv
    obtain ⟨d,k,hd,b,hb⟩ := hv.shrink hx
    refine ⟨d,res k a • b,hd,?_⟩
    filter_upwards [d.region_mem hd,h] with y hy e
    change f y • v y = _
    rw [ e, hb _ hy, ← c.value_res k a hy, d.value_eq hy]
    simp [Line.value,hy,LineMod.Trans.map_smul]

theorem ribbon (L : LineBundle X.space) : (rule L).fabric.Ribbon := by
  intro x
  obtain ⟨c,hx,-,⟨e⟩⟩ := L.exists_frame_chart_le (p := x.support) (V := ⊤) trivial
  refine ⟨Unit,inferInstance,fun _ => value L c e.val,?_⟩
  filter_upwards [c.region_mem ((c.mem_region' x).mpr hx)] with y hy
  let m := L.map (c.lift hy) (c.lift_a hy) (c.map_lift hy)
  refine Fabric.ribbonBasis ⟨fun _ => ⟨c,e.val,hy,.of_forall fun _ => rfl⟩, ?_⟩
    ((Module.Basis.singleton Unit ℂ).map (m.frame e).coord.symm) ?_
  · intro v hv
    obtain ⟨d,k,hd,b,hb⟩ := Regular.shrink hv hy
    obtain ⟨a,rfl⟩ := ((smaller k).frame e).spans b
    refine ⟨fun _ => d.value a,fun _ => d.algAt hd a,?_⟩
    filter_upwards [d.region_mem hd] with z hz
    rw [Fintype.sum_unique,hb _ hz]
    change d.value a z • value L c e.val z = value L d (a • smaller k e.val) z
    rw [smaller_value k _ hz,d.value_eq hz]
    simp [Line.value,hz,LineMod.Trans.map_smul]
  · intro i
    erw [Module.Basis.map_apply, Module.Basis.singleton_apply]
    erw [LineMod.Frame.coord_symm_apply, one_smul, value, _root_.dite_eq_left hy]
    rfl
end Line

variable {L M : LineBundle X.space}

/-- The VB of an algebraic line bundle. Strict pullback. -/
@[instance_reducible]
def line (L : LineBundle X.space) : VB X where
  fiber x := L.fiber x.pt
  rule u := Line.rule (L.pull u.hom)
  ribbon_rule u := Line.ribbon (L.pull u.hom)
  change_rule u v := by exact fun h => Line.Regular.pull (L := L.pull u.hom) v h

theorem line_rank (L : LineBundle X.space) : (line L).Rank 1 := by
  intro x
  let e := Classical.choice (inferInstance : Nonempty (L.fiber x.pt).Frame)
  exact e.coord.finrank_eq.trans (Module.finrank_self _)

theorem line_valid {v x} : (line L).Valid v x ↔ Line.Regular L v x := Iff.rfl

theorem line_pull (L : LineBundle X.space) (u : Y ⟶ X) :
    (line L).pull u = line (L.pull u.hom) := rfl

def lineSect (s : L.Section) : (line L).Sect :=
  sectionOf (fun x => s.app x.pt) fun x => by
    obtain ⟨c,h⟩ := X.space.exists_affChart_contains x.pt
    rw [line_valid]
    refine ⟨c,s.app c.pt,h,(c.region_mem (x := x) h).mono fun y hy => ?_⟩
    rw [Line.value, _root_.dite_eq_left hy, s.naturality]

theorem lineSect_value (s : L.Section) (x) :
    (lineSect s).value x = s.app x.pt :=
  value_sectionOf ..

def lineMap (e : L.Iso M) : line L ⟶ line M where
  atPt x := (e.app x.pt).toLinearMap
  valid' {v x} := by
    rw [line_valid,line_valid]
    rintro ⟨c,a,hx,h⟩
    refine ⟨c,e.app _ a,hx,?_⟩
    filter_upwards [c.region_mem hx,h] with y hy k
    change e.app y.pt (v y) = _
    rw [k, Line.value, Line.value, _root_.dite_eq_left hy, _root_.dite_eq_left hy, e.naturality]

def lineIso (e : L.Iso M) : line L ≅ line M where
  hom := lineMap e
  inv := lineMap e.symm
  hom_inv_id := hom_ext fun x v => (e.app x.pt).symm_apply_apply v
  inv_hom_id := hom_ext fun x v => (e.app x.pt).apply_symm_apply v

theorem lineIso_atPt (e : L.Iso M) (x v) :
    (lineIso e).hom.atPt x v = e.app x.pt v := rfl

theorem lineSect_pull (s : L.Section) (u : Y ⟶ X) :
    (lineSect s).pull u = lineSect (s.pull u.hom) := rfl

theorem lineIso_pull (e : L.Iso M) (u : Y ⟶ X) :
    pullIso (lineIso e) u = lineIso (e.pull u.hom) := rfl

theorem lineSect_add (s t : L.Section) : lineSect (s+t) = lineSect s + lineSect t :=
  sect_ext fun x => (lineSect_value _ x).trans
    (congrArg₂ (· + ·) (lineSect_value _ x).symm (lineSect_value _ x).symm)

theorem lineSect_zero (L : LineBundle X.space) : lineSect (L := L) 0 = 0 :=
  sect_ext fun _ => lineSect_value ..

theorem line_one_valid {v : (line (X := X) 1).Raw} {x} :
    (line (X := X) 1).Valid v x ↔ AlgAt v x := by
  rw [line_valid]
  refine exists_congr fun c => exists_congr fun a => and_congr_right fun h => ?_
  refine eventually_congr ((c.region_mem h).mono fun y hy => ?_)
  rw [Line.value, _root_.dite_eq_left hy, c.value_eq hy]
  rfl

def lineOne (X : QP ℚ) : line 1 ≅ one X where
  hom := ⟨fun _ => .id, fun h => line_one_valid.mp h⟩
  inv := ⟨fun _ => .id, fun h => line_one_valid.mpr h⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem lineOne_atPt (x : X.space.All) (v : ℂ) : (lineOne X).hom.atPt x v = v := rfl

/-! ### Point tests on line quotients -/
open Function
variable {E F : VB X} {x : X.space.All}

theorem Surj.isIso {a : E ⟶ F} (h : Surj a) (r : ∀ x, E.rank x = F.rank x) :
    IsIso a :=
  isIso_of_bijective fun x => ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (r x)).mpr (h x),h x⟩

theorem surjective_of_nonzero {a : E ⟶ F} (h : F.rank x = 1)
    {v} (hv : a.atPt x v ≠ 0) : Surjective (a.atPt x) := by
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← (finrank_eq_one_iff_of_nonzero _ hv).mp h]
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨_,rfl⟩)

theorem Rank.nontrivial (h : E.Rank 1) (x) : Nontrivial (E.fiber x) :=
  Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℂ (E.fiber x) by
    rw [← rank,h]; decide)

theorem isIso_section (h : E.Rank 1) (s : E.Sect) :
    IsIso s ↔ ∀ x, s.value x ≠ 0 := by
  constructor
  · intro _ x hv
    exact (one_ne_zero : (1:ℂ) ≠ 0) ((inj s x) (hv.trans (map_zero _).symm))
  · intro hs
    exact Surj.isIso (fun x => surjective_of_nonzero (h x) (hs x))
      (fun x => (rank_one x).trans (h x).symm)

variable {I : Type} [Finite I]

theorem surj_write (h : E.Rank 1) (s : I → E.Sect) :
    Surj (write s) ↔ ∀ x, ∃ i, (s i).value x ≠ 0 := by
  constructor
  · intro t x
    have := h.nontrivial x
    obtain ⟨y,hy⟩ := exists_ne (0 : E.fiber x)
    obtain ⟨v,rfl⟩ := t x y
    cases nonempty_fintype I
    by_contra! k
    exact hy (by rw [write_atPt]; simp [k])
  · intro k x
    obtain ⟨i,hi⟩ := k x
    refine surjective_of_nonzero (h x) (v := (gen X i).value x) ?_
    simpa only [← comp_value,gen_write] using hi

theorem write_gen (q : free X I ⟶ E) : write (fun i => gen X i ≫ q) = q :=
  gen_ext (gen_write _)

theorem surj_free (h : E.Rank 1) (q : free X I ⟶ E) :
    Surj q ↔ ∀ x, ∃ i, (gen X i ≫ q).value x ≠ 0 := by
  rw [← surj_write h,write_gen]

theorem surj_line (s : I → L.Section) :
    Surj (write (fun i => lineSect (s i))) ↔ ∀ x : X.space.All, ∃ i, (s i).app x.pt ≠ 0 := by
  simp only [surj_write (line_rank L), lineSect_value]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB
