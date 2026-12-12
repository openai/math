import OAI.Geometry.Skein.BallGerm.GermComposition
import OAI.Geometry.Skein.CupCap.Degree
import OAI.Geometry.Skein.CupCap.SnakeIsotopies

/-!
Translation in the length coordinate extends to a smooth ambient isotopy of the plane and transports
the associated movie.
-/

/-! Move length by 10 (around the length -5), preserving width. Use a cut-off and interpolate
length. We construct the resulting isotopy of the full plane, identity off a compact subset
of the strip. -/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open scoped ContDiff

structure PlaneIsotopy where
  f : ℝ → ℝ × ℝ → ℝ × ℝ
  start : f 0 = id
  smooth : ∀ z, SmoothAt (R.prod vecR2) vecR2 (uncurry f) z
  localDiffeoAt : ∀ t z, LocalDiffeoAt vecR2 vecR2 (f t) z
  bij : ∀ t, Bijective (f t)
  small : ∃ K, K ⊆ square ∧ IsCompact K ∧ ∀ z, z ∉ K → ∀ t, f t z = z

variable {b : ℝ × ℝ → ℝ} {c k : ℝ}

/-- Lengths move by 10 on the central block. -/
structure LengthShift (h : CupCoordinates b c k) (d : ℝ) (e : PlaneIsotopy) : Prop where
  width (z) : b (e.f 1 z) = b z
  lengthCoordinate : ∃ p : Manifold.Collars.IncreasingDiffeo, (∀ x, |x| ≤ d → p (-5+x) = 5+x) ∧
    ∀ z ∈ strip b, |b z| ≤ d → h.len (e.f 1 z) = p (h.len z)

private lemma here_uncast {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n}
    {x : A.X} {f : A.X → B.X} {g : B.X → A.X}
    (hf : SmoothAt A B f x) (hg : SmoothAt B A g (f x)) (eq : g ∘ f = id) (mn : m = n) :
    LocalDiffeoAt A B f x := by
  have r := hg.d_comp hf
  rw [eq, d_id] at r
  exact hf.localDiffeoAt_inj (Injective.of_comp (f := derivAt B A g (f x))
    (by
      intro u v h
      have e : (derivAt B A g (f x)).comp (derivAt A B f x) u = _ := h
      exact (DFunLike.congr_fun r u).trans (e.trans (DFunLike.congr_fun r v).symm))) mn

private lemma cast_in {z} : LocalDiffeoAt (R.prod R) vecR2 id z :=
  here_uncast (to_pair smoothAt_fst smoothAt_snd)
    ((smooth_pair contDiff_fst).pair (smooth_pair contDiff_snd)) rfl rfl

private lemma cast_out {z} : LocalDiffeoAt vecR2 (R.prod R) id z :=
  cast_in.of_left .rfl

private lemma here_diag (p : ℝ → Manifold.Collars.IncreasingDiffeo)
    (hs : ∀ z, SmoothAt vecR2 R (fun z => p z.1 z.2) z) (z) :
    LocalDiffeoAt vecR2 vecR2 (fun z => (z.1, p z.1 z.2)) z := by
  have s : SmoothAt (R.prod R) R (fun z => p z.1 z.2) z :=
    (hs z).comp (A := R.prod R) (B := vecR2) (f := fun x => x) cast_in.smoothAt
  have v :=
    s.localDiffeoAt_over (A := R) (B := R) (C := R) (f := fun z => p z.1 z.2) (p := z.1) (x := z.2)
    ((p z.1).positive.pointwise z.2).regular
  exact cast_in.comp (A := vecR2) (B := R.prod R) (f := fun z => (z.1, p z.1 z.2))
    (v.comp (A := vecR2) (B := R.prod R) (f := fun x => x) (x := z) cast_out)

private structure PlaneMotion where
  f : ℝ → ℝ × ℝ → ℝ × ℝ
  start : f 0 = id
  smooth : ∀ z, SmoothAt (R.prod vecR2) vecR2 (uncurry f) z
  localDiffeoAt : ∀ t z, LocalDiffeoAt vecR2 vecR2 (f t) z
  bij : ∀ t, Bijective (f t)
  small : ∃ K, K ⊆ longStrip ∧ IsCompact K ∧ ∀ z, z ∉ K → ∀ t, f t z = z

private lemma longStrip_planeMotion {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∃ r : PlaneMotion, (∀ z, (r.f 1 z).1 = z.1) ∧
      ∃ p : Manifold.Collars.IncreasingDiffeo, (∀ x, |x| ≤ d → p (-5+x) = 5+x) ∧
        ∀ z, |z.1| ≤ d → (r.f 1 z).2 = p z.2 := by
  obtain ⟨e, hde, he⟩ := exists_between hd1
  obtain ⟨q, ql, qr⟩ := Manifold.Collars.IncreasingDiffeo.refl.splice' (.translate 10)
    (show -5-e < -5-d by linarith)
    (show -5-e < -5-d+10 by linarith)
  obtain ⟨p, pl, pr⟩ := q.splice' Manifold.Collars.IncreasingDiffeo.refl
    (show -5+d < 5+e by linarith)
    (by rw [qr _ (by linarith)]; change -5+d+10 < 5+e; linarith)
  have pp (x : ℝ) (hx : |x| ≤ d) : p (-5+x) = 5+x := by
    obtain ⟨u, v⟩ := abs_le.mp hx
    rw [pl _ (by linarith), qr _ (by linarith)]
    change -5+x+10 = _
    ring
  let cut (x : ℝ) := Real.smoothTransition ((e^2 - x^2)/(e^2-d^2))
  have hsq : 0 < e^2-d^2 := by nlinarith
  have cs : ContDiff ℝ ∞ cut := Real.smoothTransition.contDiff.comp (by fun_prop)
  have cl (x) (hx : |x| ≤ d) : cut x = 1 := by
    obtain ⟨u, v⟩ := abs_le.mp hx
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hsq).mpr (by nlinarith))
  have cr (x) (hx : x ∉ Icc (-e) e) : cut x = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ((div_le_iff₀ hsq).mpr ?_)
    rcases not_and_or.mp hx with u|v <;> nlinarith
  let a (t x) := Real.smoothTransition t * cut x
  have ha (t x) : a t x ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _)⟩
  let b (t x) := Manifold.Collars.IncreasingDiffeo.refl.blend p (a t x) (ha t x)
  have be (t x y) : b t x y = (1-a t x)*y + a t x*p y := rfl
  have hsmooth (z) :
      SmoothAt (R.prod vecR2) R (fun z => b z.1 z.2.1 z.2.2) z := by
    have w : SmoothAt (R.prod vecR2) R (fun z => a z.1 z.2.1) z :=
      ((smooth_line Real.smoothTransition.contDiff).comp smoothAt_fst).mul
        ((smooth_line cs).comp ((smooth_pair contDiff_fst).comp smoothAt_snd))
    have v : SmoothAt (R.prod vecR2) R (fun z => z.2.2) z :=
      (smooth_pair contDiff_snd).comp smoothAt_snd
    exact (((smoothAt_const (1 : ℝ)).sub w).mul v).add
      (w.mul ((smooth_line p.smooth).comp v))
  let f (t : ℝ) (z : ℝ × ℝ) := (z.1, b t z.1 z.2)
  refine ⟨⟨f, ?_, fun z => to_pair ((smooth_pair contDiff_fst).comp smoothAt_snd) (hsmooth z),
    fun t => here_diag (b t) (fun z => (hsmooth (t, z)).slice), ?_, ?_⟩,
    fun _ => rfl, p, pp, ?_⟩
  · funext z
    exact Prod.ext rfl
      (show b 0 z.1 z.2 = z.2 by
        simp [be, a, Real.smoothTransition.zero_of_nonpos (show (0 : ℝ) ≤ 0 from le_rfl)])
  · intro t
    constructor
    · rintro ⟨x, y⟩ ⟨u, v⟩ h
      obtain ⟨rfl, e⟩ := Prod.mk.inj h
      exact Prod.ext rfl ((b t x).inj e)
    · rintro ⟨x, y⟩
      obtain ⟨v, rfl⟩ := (b t x).onto y
      exact ⟨(x, v), rfl⟩
  · refine ⟨Icc (-e) e ×ˢ Icc (-5-e) (5+e),
      prod_mono (Icc_subset_Ioo (by linarith) he)
        (Icc_subset_Ioo (by linarith) (by linarith)),
      isCompact_Icc.prod isCompact_Icc, ?_⟩
    rintro ⟨x, y⟩ hz t
    refine Prod.ext rfl (show b t x y = y from ?_)
    rw [be]
    rcases not_and_or.mp hz with hx|hy
    · simp [a, cr x hx]
    · have h : p y = y := by
        rcases not_and_or.mp (show y ∉ Icc (-5-e) (5+e) from hy) with l|r
        · rw [pl _ (by linarith), ql _ (by linarith)]; rfl
        exact pr _ (by linarith)
      rw [h]; ring
  · intro z hz
    change b 1 z.1 z.2 = _
    simp [be, a, Real.smoothTransition.one_of_one_le (le_rfl : (1 : ℝ) ≤ 1), cl z.1 hz]

lemma bijOn_id_outside {X : Type} {f : X → X} (hf : Bijective f) {s : Set X}
    (fix : ∀ x, x ∉ s → f x = x) : BijOn f s s := by
  refine ⟨?_, hf.1.injOn, ?_⟩
  · intro x hx
    by_contra h
    exact h (by rw [hf.1 (fix _ h)]; exact hx)
  · intro y hy
    obtain ⟨x, rfl⟩ := hf.2 y
    exact ⟨x, Classical.byContradiction fun hn => hn (fix x hn ▸ hy), rfl⟩

lemma PlaneIsotopy.square_bij (e : PlaneIsotopy) (t) : BijOn (e.f t) square square := by
  obtain ⟨_, s, _, h⟩ := e.small
  exact bijOn_id_outside (e.bij t) (fun z hz => h z (fun h => hz (s h)) t)

/-- Lift the slide into the width-length chart. -/
lemma CupCoordinates.lengthShift (h : CupCoordinates b c k) {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∃ e, LengthShift h d e := by
  classical
  obtain ⟨r, w, p, s, v⟩ := longStrip_planeMotion hd hd1
  obtain ⟨K, j, kc, tail⟩ := r.small
  have rb (t) : BijOn (r.f t) longStrip longStrip :=
    bijOn_id_outside (r.bij t) (fun z hz => tail z (fun h => hz (j h)) t)
  let f (t : ℝ) (z : ℝ × ℝ) :=
    if z ∈ strip b then h.invCoords (r.f t (h.coords z)) else z
  have comm {z} (hz : z ∈ strip b) (t) :
      h.coords (f t z) = r.f t (h.coords z) := by
    rw [show f t z = _ from ite_eq_left hz]
    exact h.coords_invCoords ((rb t).mapsTo (h.coords_maps hz))
  let J := h.invCoords '' K
  have jc : IsCompact J :=
    kc.image_of_continuousOn (fun z hz => (h.invCoords_here (j hz)).continuous.continuousWithinAt)
  have i : J ⊆ strip b := by rintro _ ⟨z,hz,rfl⟩; exact h.invCoords_maps (j hz)
  have tail' (z) (hz : z ∉ J) (t) : f t z = z := by
    unfold f; split
    · rename_i hm
      rw [tail, h.invCoords_coords hm]
      intro hx; exact hz ⟨_, hx, h.invCoords_coords hm⟩
    rfl
  refine ⟨⟨f, ?_, ?_, ?_, ?_, J, i.trans inter_subset_left, jc, tail'⟩, ?_, p, s, ?_⟩
  · funext z
    unfold f
    rw [r.start]; split
    · exact h.invCoords_coords ‹_›
    · rfl
  · rintro ⟨t, z⟩
    by_cases hz : z ∈ strip b
    · have hh := (h.invCoords_here ((rb t).mapsTo (h.coords_maps hz))).smoothAt.comp
        (A := R.prod vecR2) (B := vecR2) (f := uncurry r.f) (x := (t, h.coords z)) (r.smooth _)
      have hs : SmoothAt (R.prod vecR2) (R.prod vecR2) (fun a => (a.1, h.coords a.2)) (t, z) :=
        smoothAt_fst.pair ((h.coords_here hz).smoothAt.comp (A := R.prod vecR2) (x := (t, z)) (f := Prod.snd) smoothAt_snd)
      refine (hh.comp (A := R.prod vecR2) (B := R.prod vecR2) (f := fun a => (a.1, h.coords a.2))
          hs).congr ?_
      filter_upwards [continuous_snd.continuousAt (h.open_strip.mem_nhds hz)] with a ha
      exact (ite_eq_left ha).symm
    · refine smoothAt_snd.congr ?_
      filter_upwards [continuous_snd.continuousAt
        (jc.isClosed.isOpen_compl.mem_nhds (x := z) (fun hz' => hz (i hz')))] with a ha
      exact (tail' _ ha _).symm
  · intro t z
    by_cases hz : z ∈ strip b
    · refine (((h.invCoords_here ((rb t).mapsTo (h.coords_maps hz))).comp
            (r.localDiffeoAt t _)).comp
        (h.coords_here hz)).congr ?_
      filter_upwards [h.open_strip.mem_nhds hz] with a ha
      exact (ite_eq_left ha).symm
    · refine localDiffeoAt_id.congr ?_
      filter_upwards [jc.isClosed.isOpen_compl.mem_nhds (x := z)
        (fun hz' => hz (i hz'))] with a ha
      exact (tail' _ ha _).symm
  · intro t
    have mem (z) : f t z ∈ strip b ↔ z ∈ strip b := by
      unfold f; split
      · rename_i hz
        exact iff_of_true (h.invCoords_maps ((rb t).mapsTo (h.coords_maps hz))) hz
      · rfl
    constructor
    · intro x y eq
      by_cases hx : x ∈ strip b
      · have hy := (mem y).mp (eq ▸ (mem x).mpr hx)
        exact h.coords_bij.injOn hx hy ((r.bij t).1
          (by rw [←comm hx t,← comm hy t,eq]))
      · have hy := mt (mem y).mpr (eq ▸ mt (mem x).mp hx)
        simpa only [f, ite_eq_right hx, ite_eq_right hy] using eq
    · intro z
      by_cases hz : z ∈ strip b
      · obtain ⟨x, hx, e⟩ := (rb t).surjOn (h.coords_maps hz)
        refine ⟨h.invCoords x, h.coords_bij.injOn ((mem _).mpr (h.invCoords_maps hx)) hz ?_⟩
        rw [comm (h.invCoords_maps hx), h.coords_invCoords hx, e]
      exact ⟨z, ite_eq_right hz⟩
  · intro z
    change b (f 1 z) = _
    by_cases hz : z ∈ strip b
    · exact (congrArg Prod.fst (comm hz 1)).trans (w _)
    · rw [show f 1 z = z from ite_eq_right hz]
  · intro z hz hb
    exact (congrArg Prod.snd (comm hz 1)).trans (v _ hb)

end

end OAI.Geometry.Skein.CupCap

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open scoped ContDiff
open LittleDisks CylinderReparam

variable {h : PhaseMode} {K : BallOperations} {Y : Manifold.Collars.OrientedManifold 2}
variable {e : Cylinder.Boundary h Y} {x y : DecoratedTangle e.signature}

abbrev MovieDomain (Y : Manifold.Collars.OrientedManifold 2) := Ambient Y.cylinder

abbrev base (z : (MovieDomain Y).X) := z.1.1

abbrev plot (z : (MovieDomain Y).X) := (field z).2

lemma plot_mem (z : (MovieDomain Y).X) : plot z ∈ square :=
  ⟨z.1.2.prop, bandTime_mem _⟩

lemma movieDomain_ext {z w : (MovieDomain Y).X}
    (a : base z = base w) (b : plot z = plot w) : z = w :=
  field_injective (Prod.ext a b)

lemma smooth_plot {z : (MovieDomain Y).X} : SmoothAt (MovieDomain Y) vecR2 plot z :=
  smoothAt_snd.comp (here_field z).smoothAt

lemma smooth_base {z : (MovieDomain Y).X} : SmoothAt (MovieDomain Y) Y.toOpenManifold base z :=
  smoothAt_fst.comp smoothAt_fst

lemma smooth_of_coords {k} {T : OpenManifold k} {f : T.X → (MovieDomain Y).X} {z}
    (a : SmoothAt T Y.toOpenManifold (base ∘ f) z) (b : SmoothAt T vecR2 (plot ∘ f) z) :
    SmoothAt T (MovieDomain Y) f z :=
  smooth_of_field (a.pair b)

lemma here_of_field {f : (MovieDomain Y).X → (MovieDomain Y).X} {z}
    (h : LocalDiffeoAt (MovieDomain Y) (extendedDomain Y) (field ∘ f) z) :
    LocalDiffeoAt (MovieDomain Y) (MovieDomain Y) f z := by
  have i := here_field (f z)
  refine (i.localDiffeoAt_inv.comp (f := field ∘ f) h).congr ?_
  filter_upwards [(smooth_of_field h.smoothAt).continuous.eventually i.left] with a ha
  exact ha

lemma movie_blank (a : Movie K x y) :
    ∃ J : Set Y.X, IsCompact J ∧ ∀ z, base z ∉ J → a.val.field z = 0 := by
  obtain ⟨L, hL, h⟩ := mem_cocompact.mp x.flat.small
  obtain ⟨T, hT, o⟩ := mem_cocompact.mp a.endCondition.off
  refine ⟨_, hL.union (hT.image continuous_fst), ?_⟩
  rintro ⟨z, t⟩ hz
  refine (o (show z ∈ Tᶜ from fun h => hz (.inr ⟨_, h, rfl⟩)) t).trans (pullField_blank ?_)
  rw [← x.flat_decoratedTangle]
  exact pullField_blank (h (show z.1 ∈ Lᶜ from fun h => hz (.inl h)) _)

namespace PlaneIsotopy

variable (d : PlaneIsotopy)

private lemma exists_ambientMap (t : ℝ) (z : (MovieDomain Y).X) :
    ∃ w : (MovieDomain Y).X, field w = (base z, d.f t (plot z)) :=
  (field_range _).mpr ((d.square_bij t).mapsTo (plot_mem z))

def ambientMap (t : ℝ) (z : (MovieDomain Y).X) : (MovieDomain Y).X :=
  (d.exists_ambientMap t z).choose

lemma ambientMap_field (t : ℝ) (z : (MovieDomain Y).X) :
    field (d.ambientMap t z) = (base z, d.f t (plot z)) :=
  (d.exists_ambientMap t z).choose_spec

lemma ambientMap_base (t) (z : (MovieDomain Y).X) : base (d.ambientMap t z) = base z :=
  without_expected_type congrArg Prod.fst (d.ambientMap_field t z)

lemma ambientMap_plot (t) (z : (MovieDomain Y).X) : plot (d.ambientMap t z) = d.f t (plot z) :=
  congrArg Prod.snd (d.ambientMap_field t z)

lemma ambientMap_fixed {t} {z : (MovieDomain Y).X} (h : d.f t (plot z) = plot z) :
    d.ambientMap t z = z :=
  movieDomain_ext (d.ambientMap_base t z) ((d.ambientMap_plot t z).trans h)

lemma ambientMap_id : d.ambientMap (Y := Y) 0 = id :=
  funext fun _ => d.ambientMap_fixed (by rw [d.start]; rfl)

lemma ambientMap_bij (t) : Bijective (d.ambientMap (Y := Y) t) := by
  constructor
  · intro z w e
    exact movieDomain_ext (by rw [← d.ambientMap_base t z, e, d.ambientMap_base])
      ((d.bij t).1 (by rw [← d.ambientMap_plot t z, e, d.ambientMap_plot]))
  · intro z
    obtain ⟨w, hw, eq⟩ := (d.square_bij t).surjOn (plot_mem z)
    obtain ⟨u, hu⟩ := (field_range (base z, w)).mpr hw
    exact ⟨u, movieDomain_ext ((d.ambientMap_base t u).trans
          (without_expected_type congrArg Prod.fst hu)) (by
      rw [d.ambientMap_plot, show plot u = w from congrArg Prod.snd hu, eq])⟩

lemma ambientMap_here (t) (z : (MovieDomain Y).X) :
    LocalDiffeoAt (MovieDomain Y) (MovieDomain Y) (d.ambientMap t) z := by
  apply here_of_field
  rw [show field (Y := Y) ∘ d.ambientMap t = Prod.map id (d.f t) ∘ field from
    funext (d.ambientMap_field t)]
  exact (localDiffeoAt_id.prod (d.localDiffeoAt t (plot z))).comp (A := MovieDomain Y)
    (B := extendedDomain Y) (f := field) (x := z) (here_field z)

lemma ambientMap_smooth (w) :
    SmoothAt (R.prod (MovieDomain Y)) (MovieDomain Y) (uncurry d.ambientMap) w := by
  apply smooth_of_coords
  · rw [show base (Y := Y) ∘ uncurry d.ambientMap = base ∘
        Prod.snd from funext fun _ => d.ambientMap_base ..]
    exact smooth_base.comp smoothAt_snd
  · rw [show plot (Y := Y) ∘ uncurry d.ambientMap = uncurry d.f ∘ Prod.map id plot from
      funext fun _ => d.ambientMap_plot ..]
    exact (d.smooth _).comp (smoothAt_fst.pair (smooth_plot.comp smoothAt_snd))

def place (t : ℝ) :
    Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder Y.cylinder)
      (CylinderMovie.cylinder Y.cylinder) where
  f := d.ambientMap t
  inj := (d.ambientMap_bij t).1
  preservesOrientation := Manifold.Orientation.PreservesOrientation.along (P := R) d.ambientMap
    (show IsPreconnected (univ : Set ℝ) from isPreconnected_univ)
    (fun _ _ _ => (d.ambientMap_smooth _).atPoint)
    (fun t _ => d.ambientMap_here t)
    (mem_univ (0 : ℝ)) (mem_univ t)
    (by rw [d.ambientMap_id]; exact .identity _)

lemma ambientMap_passage :
    GaugedPlacementFamily h R univ (fun _ => ambientWeight e.signature)
      (fun _ => ambientWeight e.signature) d.place 1 := by
  refine ⟨fun _ _ _ => (d.ambientMap_smooth _).smoothGermWithin, ?_⟩
  change GaugeOn h (fun z : ℝ × (MovieDomain Y).X => e.src.phases (base z.2))
    (fun z => e.src.phases (base (d.ambientMap z.1 z.2))) 1 _
  simp_rw [d.ambientMap_base]
  exact GaugeOn.refl

lemma ambientMap_small (a : Movie K x y) :
    ∀ᶠ z in cocompact (MovieDomain Y).X, ∀ t, ∀ p : Field (MovieDomain Y),
      gaugePull (MovieDomain Y) (d.ambientMap t) 1 p = a.val.field → p z = a.val.field z := by
  obtain ⟨J, hJ, blank⟩ := movie_blank a
  obtain ⟨L, i, hL, tail⟩ := d.small
  have hc : IsCompact (field ⁻¹' (J ×ˢ L)) := by
    rw [field_open.isEmbedding.isCompact_iff, image_preimage_eq_of_subset
      (show J ×ˢ L ⊆ range field from fun z hz => (field_range z).mpr (i hz.2))]
    exact hJ.prod hL
  filter_upwards [hc.compl_mem_cocompact] with z hz t p hp
  rcases not_and_or.mp (show ¬(base z ∈ J ∧ plot z ∈ L) from hz) with h|h
  · obtain ⟨w, rfl⟩ := (d.ambientMap_bij t).2 z
    rw [← gaugePull_cancel (g := 1) (d.ambientMap_here t w).bij.2, hp]
    exact (blank w (by rw [← d.ambientMap_base t]; exact h)).trans (pullField_blank (blank _ h)).symm
  · have e : d.ambientMap t =ᶠ[𝓝 z] id := by
      filter_upwards [smooth_plot.continuous (hL.isClosed.isOpen_compl.mem_nhds h)] with z hz
      exact d.ambientMap_fixed (tail _ hz t)
    rw [← hp, gaugePull_germ (g' := 1) _ e rfl, gaugePull_id]

lemma movieIsotopy {a b : Movie K x y}
    (pen : gaugePull (MovieDomain Y) (d.ambientMap 1) 1 b.val.field = a.val.field)
    (pins : b.val.labeledGerms = a.val.labeledGerms.map (LabeledGerm.map _ (d.ambientMap 1))) :
    MovieIsotopy a b := by
  choose c hc _ using fun t =>
    exists_placed (d.place t) 1 [] [] a.val a.val.field
  have cp (t) :
      gaugePull (MovieDomain Y) (d.ambientMap t) 1 (c t).field = a.val.field := (hc t).field
  have ci (t) :
      (c t).labeledGerms = a.val.labeledGerms.map (LabeledGerm.map _ (d.ambientMap t)) := by
    rw [(hc t).labeledGerms, List.nil_append, List.append_nil]
    rfl
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · apply GermDiagram.ext
    · rw [← cp 0, d.ambientMap_id, gaugePull_id]
    · rw [ci, d.ambientMap_id, LabeledGerm.map_id, List.map_id]
  · apply GermDiagram.ext
    · funext z
      obtain ⟨w, rfl⟩ := (d.ambientMap_bij 1).2 z
      rw [← gaugePull_cancel (g := 1) (d.ambientMap_here 1 w).bij.2, cp, pen]
    · rw [ci, pins]
  · exact (a.admissible.const.map d.ambientMap_passage
      (fun t _ => cp t) (fun t _ => ci t)
      (fun t _ y hy => (hy ((d.ambientMap_bij t).2 y)).elim)).mono (subset_univ _)
  · filter_upwards [d.ambientMap_small a] with z hz t _
    exact hz _ _ (cp t)

end PlaneIsotopy

end

end OAI.Geometry.Skein.CupCap
