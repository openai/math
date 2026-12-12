import OAI.Geometry.ExoticSphere.PageCuts.AxisCrossings
import OAI.Geometry.ExoticSphere.PageCuts.TransverseStraightening
import OAI.Geometry.Manifold.PlanarMulticurve.Transport

/-!
Increasing reparametrizations align cuts with the same endpoint and pairing data.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

section Smooth

variable {m : ℕ} {M : OpenManifold m} {x : M.X}

lemma smooth_realpart {f : M.X → ℂ} (h : SmoothAt M ComplexPlane f x) :
    SmoothAt M R (fun y => (f y).re) x :=
  h.postSmoothAt (smoothAt_of_global Complex.reCLM.contDiff.contMDiff _)

lemma smooth_signedHeight (d) {f : M.X → ℂ} (h : SmoothAt M ComplexPlane f x) :
    SmoothAt M R (fun y => signedHeight d (f y)) x :=
  h.postSmoothAt (smoothAt_of_global (signedHeight d).contDiff.contMDiff _)

lemma smooth_imag {f : M.X → ℂ} (h : SmoothAt M ComplexPlane f x) :
    SmoothAt M R (fun y => (f y).im) x :=
  smooth_signedHeight false h

lemma smooth_pointAtHeight (d) {a b : M.X → ℝ} (h : SmoothAt M R a x) (i : SmoothAt M R b x) :
    SmoothAt M ComplexPlane (fun y => pointAtHeight d (a y) (b y)) x := by
  -- Assemble by two vectors.
  let v : ℂ := pointAtHeight d 0 1
  have e : SmoothAt M ComplexPlane (fun y => a y • (1 : ℂ) + b y • v) x :=
    (h.smul (smoothAt_const _)).add (i.smul (smoothAt_const _))
  refine e.congr (Eventually.of_forall fun y => ?_)
  cases d <;> apply Complex.ext <;> simp [pointAtHeight, v]

lemma smooth_z {a b : M.X → ℝ} (h : SmoothAt M R a x) (i : SmoothAt M R b x) :
    SmoothAt M ComplexPlane (fun y => ⟨a y, b y⟩) x :=
  smooth_pointAtHeight false h i

lemma isotopic_of_family [T2Space M.X] [SecondCountableTopology M.X]
    {f : ℝ → M.X → M.X} {s u : Set M.X}
    (c : IsCompact s) (o : IsOpen u)
    (sm : ∀ z, SmoothAt (R.prod M) M (uncurry f) z)
    (inv : ∀ t, ∃ g, (∀ x, SmoothAt M M g x) ∧ LeftInverse g (f t) ∧ RightInverse g (f t))
    (stay : ∀ t, MapsTo (f t) s u)
    (base : f 0 = id) : IsotopicWithin M u s (f 1 '' s) := by
  have near (t) : ∀ᶠ r in 𝓝 t, IsotopicWithin M u (f t '' s) (f r '' s) := by
    obtain ⟨g, k, l, p⟩ := inv t
    have ct : Continuous (f t) :=
      continuous_iff_continuousAt.mpr fun x =>
        (((smoothAt_const (B := R) t).pair smoothAt_id).postSmoothAt (sm (t, x))).continuous
    refine (local_isotopy (c.image ct) o (stay t).image_subset
      (f := fun z => f z.1 (g z.2)) (a := t)
      (fun _ _ => (smoothAt_fst.pair (smoothAt_snd.postSmoothAt (k _))).postSmoothAt (sm _))
      (fun _ _ => Eventually.of_forall p)).mono ?_
    intro r d
    rwa [image_image, image_congr (show EqOn (fun x => f r (g (f t x))) (f r) s
      from fun x _ => congrArg (f r) (l x))] at d
  let J := {t | IsotopicWithin M u s (f t '' s)}
  have cl : IsClopen J := by
    constructor
    swap
    · exact isOpen_iff_mem_nhds.mpr fun t h =>
        (near t).mono fun _ d => IsotopicWithin.trans h d
    · exact isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t h =>
        (near t).mono fun _ d h' => h (IsotopicWithin.trans h' d.symm))
  exact show 1 ∈ J from (cl.eq_univ
    ⟨0, show IsotopicWithin M u s (f 0 '' s) by rw [base,image_id]; exact IsotopicWithin.refl⟩).symm ▸ mem_univ _

end Smooth

local instance : SecondCountableTopology ComplexPlane.X := inferInstanceAs (SecondCountableTopology ℂ)

variable {n : ℕ}

def punctures (n : ℕ) : Set ℝ := Complex.ofReal ⁻¹' Pages.PlanarCurves.punctures n

def portIndex (n) (x : ℝ) := (PageCuts.punctures n ∩ Iio x).ncard

def portInterval (n) (i) := {x | x ∉ PageCuts.punctures n ∧ portIndex n x = i}

lemma punctures_finite (n) : (PageCuts.punctures n).Finite :=
  (finite_punctures n).preimage Complex.ofReal_injective.injOn

lemma portIndex_le (n) (x) : portIndex n x ≤ (PageCuts.punctures n).ncard :=
  ncard_le_ncard inter_subset_left (punctures_finite n)

lemma portIndex_mono (n) : Monotone (portIndex n) :=
  fun _ _ e => ncard_le_ncard
    (inter_subset_inter_right _ (Iio_subset_Iio e))
    ((punctures_finite n).subset inter_subset_left)

lemma portInterval_open (n) (i) : IsOpen (portInterval n i) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, m⟩
  have e : ∀ᶠ y in 𝓝 x, ∀ p ∈ PageCuts.punctures n, (p < y ↔ p < x) := by
    apply (punctures_finite n).eventually_all.mpr
    intro p hp
    rcases lt_or_gt_of_ne (show p ≠ x from fun t => hx (t ▸ hp)) with l|l
    · exact (eventually_gt_nhds l).mono fun _ m => iff_of_true m l
    · exact (eventually_lt_nhds l).mono fun _ m => iff_of_false m.not_gt l.not_gt
  filter_upwards [e, (punctures_finite n).isClosed.isOpen_compl.mem_nhds hx] with y ey hy
  refine ⟨hy, Eq.trans ?_ m⟩
  refine congrArg ncard ?_
  ext p
  simp only [mem_inter_iff, mem_Iio]
  exact and_congr_right (ey p)

lemma portInterval_ord (n) (i) : (portInterval n i).OrdConnected := by
  constructor
  rintro a ⟨ha, m⟩ b ⟨hb, k⟩ x ⟨ax, xb⟩
  refine ⟨fun p => ?_, le_antisymm ((portIndex_mono n xb).trans k.le)
      (m.ge.trans (portIndex_mono n ax))⟩
  have e : PageCuts.punctures n ∩ Iio a = PageCuts.punctures n ∩ Iio b :=
    eq_of_subset_of_ncard_le
      (inter_subset_inter_right _ (Iio_subset_Iio (ax.trans xb)))
      (k.trans m.symm).le
      ((punctures_finite n).subset inter_subset_left)
  have : x ∈ PageCuts.punctures n ∩ Iio b :=
    ⟨p, xb.lt_of_ne (fun t => hb (t ▸ p))⟩
  exact ax.not_gt (e.symm.subset this).2

variable {c : Set ℂ}

lemma TransverseCut.in_portInterval (h : TransverseCut n c) {x} (m : x ∈ tracks c) :
    x ∈ portInterval n (portIndex n x) := ⟨h.pearl.sub m, rfl⟩

def moveHorizontal (p : Manifold.Collars.IncreasingDiffeo) (z : ℂ) : ℂ := ⟨p z.re, z.im⟩

lemma moveHorizontal_left (p : Manifold.Collars.IncreasingDiffeo) :
    LeftInverse (moveHorizontal p.symm) (moveHorizontal p) :=
  fun _ => Complex.ext (p.left _) rfl

lemma smooth_moveHorizontal (p : Manifold.Collars.IncreasingDiffeo) (z) :
    SmoothAt ComplexPlane ComplexPlane (moveHorizontal p) z :=
  smooth_z ((smooth_realpart smoothAt_id).postSmoothAt (p.localDiffeoAt _).smoothAt)
    (smooth_imag smoothAt_id)

lemma tracks_moveHorizontal (p) (c) : tracks (moveHorizontal p '' c) = p '' tracks c := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨z, hz, e⟩
    have im := congrArg Complex.im e
    exact ⟨z.re, (show (z.re : ℂ) = z from Complex.ext rfl im.symm).symm ▸ hz,
      congrArg Complex.re e⟩
  · rintro _ ⟨x, h, rfl⟩
    exact ⟨_, h, rfl⟩

lemma exists_transverse_motion (h : TransverseCut n c) (p : Manifold.Collars.IncreasingDiffeo)
    (same : ∀ x ∈ tracks c, p x ∈ portInterval n (portIndex n x)) :
    TransverseCut n (moveHorizontal p '' c) ∧ IsotopicWithin ComplexPlane (puncturedPlane n) c
      (moveHorizontal p '' c) := by
  let χ := Real.smoothTransition
  have rangeχ t : χ t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let P t := Manifold.Collars.IncreasingDiffeo.refl.blend p (χ t) (rangeχ t)
  have val t x : P t x = (1-χ t)*x + χ t * p x := rfl
  have drift : IsotopicWithin ComplexPlane (puncturedPlane n) c (moveHorizontal p '' c) := by
    have e : moveHorizontal p = moveHorizontal (P 1) := by
      funext z
      simp [moveHorizontal, val, χ]
    rw [e]
    refine isotopic_of_family (M := ComplexPlane) h.pearl.smoothJordanCurve.compact
      (open_puncturedPlane _) (f := fun t => moveHorizontal (P t)) ?_ ?_ ?_ ?_
    · intro z
      have chi : SmoothAt R R χ z.1 :=
        smoothAt_of_global Real.smoothTransition.contDiff.contMDiff _
      have s := (smoothAt_fst (B := ComplexPlane) (z := z)).postSmoothAt chi
      exact smooth_z ((((smoothAt_const _).sub s).mul (smooth_realpart smoothAt_snd)).add
        (s.mul ((smooth_realpart smoothAt_snd).postSmoothAt (p.localDiffeoAt _).smoothAt))) (smooth_imag smoothAt_snd)
    · exact fun t => ⟨_, smooth_moveHorizontal _, moveHorizontal_left _,
          fun _ => Complex.ext ((P t).right _) rfl⟩
    · intro t z m k
      have h₀ := congrArg Complex.im (hole_real k)
      obtain ⟨x, rfl⟩ : z ∈ range Complex.ofReal :=
        ⟨z.re, Complex.ext rfl h₀⟩
      have : P t x ∈ portInterval n (portIndex n x) :=
        (portInterval_ord n _).convex (h.in_portInterval m) (same x m)
          (sub_nonneg.mpr (rangeχ t).2) (rangeχ t).1 (sub_add_cancel _ _)
      exact this.1 k
    · funext z
      simp [moveHorizontal, val, χ]
  obtain ⟨δ, pos, u⟩ := h.uniform
  refine ⟨⟨h.pearl.isotopicWithin drift, δ, pos, ?_⟩, drift⟩
  intro z b
  rw [tracks_moveHorizontal]
  constructor
  · rintro ⟨y, m, rfl⟩
    exact ⟨_, (u y b).mp m, rfl⟩
  · rintro ⟨x, m, e⟩
    exact ⟨⟨x, z.im⟩, (u ⟨x, z.im⟩ b).mpr m, Complex.ext e rfl⟩

lemma moveHorizontal_knits (p : Manifold.Collars.IncreasingDiffeo) {d} {x y}
    (k : PairedEnds (halfSpace d) (half c d) x y) :
    PairedEnds (halfSpace d) (half (moveHorizontal p '' c) d) (moveHorizontal p x)
      (moveHorizontal p y) := by
  have e z : signedHeight d (moveHorizontal p z) = signedHeight d z := by cases d <;> rfl
  have sub : moveHorizontal p '' half c d ⊆ half (moveHorizontal p '' c) d := by
    rintro _ ⟨z, ⟨m, b⟩, rfl⟩
    exact ⟨mem_image_of_mem _ m, show 0 ≤ signedHeight d (moveHorizontal p z) by rw [e]; exact b⟩
  refine (k.image (fun z _ => (smooth_moveHorizontal p z).continuous.continuousWithinAt) ?_
    (moveHorizontal_left p).injective.injOn).mono sub
  intro z m
  change ¬0 < signedHeight d _
  rw [e]; exact m.2

theorem align (h : TransverseCut n c) {c'} (h' : TransverseCut n c')
    (e : tracks c ≃o tracks c')
    (tagged : ∀ x, portIndex n (e x) = portIndex n x)
    (turn : ∀ d x, e (h.mate d x) = h'.mate d (e x)) :
    IsotopicWithin ComplexPlane (puncturedPlane n) c c' := by
  classical
  let f x : ℝ := if m : x ∈ tracks c then e ⟨x, m⟩ else 0
  obtain ⟨p, fit⟩ := profile_interpolation (f := f) h.finite (by
    intro x m y k lt
    simp only [f, dite_eq_left m, dite_eq_left k]
    exact e.strictMono lt)
  have eq (x : tracks c) : p x = e x := by
    simpa [f, x.property] using (fit _ x.property).self_of_nhds
  obtain ⟨g, dg⟩ := exists_transverse_motion h p (fun x m => by
    rw [show p x = _ from eq ⟨x, m⟩, ← tagged ⟨x, m⟩]
    exact h'.in_portInterval (e ⟨x, m⟩).property)
  have onto : tracks c' = tracks (moveHorizontal p '' c) := by
    rw [tracks_moveHorizontal]
    refine Subset.antisymm ?_ ?_
    · intro x m
      obtain ⟨y, r⟩ := e.surjective ⟨x, m⟩
      exact ⟨_, y.property, (eq y).trans (congrArg Subtype.val r)⟩
    · rintro _ ⟨x, m, rfl⟩
      exact (eq ⟨x, m⟩).symm ▸ (e ⟨x, m⟩).property
  refine dg.trans (h'.match_halves g onto ?_).symm
  intro d z w k
  obtain ⟨x, rfl⟩ : ∃ x : tracks c, z = ((e x).val : ℂ) := by
    obtain ⟨m, a⟩ := dry_iff.mp k.1
    have r := real_of_signedHeight_zero a
    obtain ⟨x, i⟩ := e.surjective ⟨z.re, r.symm ▸ m⟩
    exact ⟨x, by rw [i]; exact r.symm⟩
  rw [← h'.mate_det (e x) k, ← turn, ← eq x, ← eq]
  exact moveHorizontal_knits p (h.mate_connected d x)

structure ReducedCut (n : ℕ) (c : Set ℂ) : Prop extends TransverseCut n c where
  leaves : ∀ d x, portIndex n (toTransverseCut.mate d x) ≠ portIndex n x

def ReducedCut.alternatingItinerary (h : ReducedCut n c) : AlternatingItinerary ℕ where
  Point := tracks c
  finit := h.finite
  edge x := portIndex n x
  mono := fun _ _ m => portIndex_mono n m
  turn := h.mate
  twice := h.twice
  leaves := h.leaves
  clear d x _ e k := h.noncross d k.symm fun t => h.leaves d x (t ▸ e.symm)
  active := h.active

lemma ReducedCut.identify (h : ReducedCut n c) {c'} (h' : ReducedCut n c') (x y)
    (e : h.alternatingItinerary.route x = h'.alternatingItinerary.route y) : isotopyClass n c =
      isotopyClass n c' := by
  obtain ⟨f, t, u⟩ := h.alternatingItinerary.identify h'.alternatingItinerary x y e
  exact isotopyClass_eq.mpr (align h.toTransverseCut h'.toTransverseCut f t u)

section Preparing

private def dropBy (v : ℝ) (z : ℂ) : ℂ := ⟨z.re, z.im-v⟩

private lemma dropInj (v) : Injective (dropBy v) :=
  by
    intro z w e
    simp only [dropBy, Complex.mk.injEq, sub_left_inj] at e
    exact Complex.ext e.1 e.2

private def transverseChart (v : ℝ) (z : ℝ × ℝ) : ℂ := ⟨z.2, z.1-v⟩

private lemma transverseChartHere (v z) :
    Skein.FramedFamily.LocalDiffeoAt (R.prod R) ComplexPlane (transverseChart v) z := by
  let g (z : ℂ) := (z.im+v, z.re)
  have e : g ∘ transverseChart v = id := by ext <;> simp [transverseChart,g]
  apply ImmersionAt.localDiffeoAt _ rfl
  refine ImmersionAt.of_comp (C := R.prod R) (g := g) (e.symm ▸ localDiffeoAt_id.immersionAt)
    (smooth_z smoothAt_snd (smoothAt_fst.sub (smoothAt_const _))) ?_
  exact ((smooth_imag smoothAt_id).add (smoothAt_const _)).pair (smooth_realpart smoothAt_id)

private lemma isotopic_subset {s t u} (d : IsotopicWithin ComplexPlane u s t) (h : s ⊆ u) : t ⊆ u :=
  let ⟨_, w, e⟩ := d
  e ▸ ((w.maps _).mono_left h).image_subset

lemma prepare (p : EssentialCurve n c) {u} (op : IsOpen u) (sub : c ⊆ u)
    (safe : u ⊆ puncturedPlane n) :
    ∃ᶠ v in 𝓝 (0 : ℝ), ∃ t, TransverseCut n t ∧ t ⊆ u ∧ isotopyClass n t = isotopyClass n c ∧
      tracks t = {x | (⟨x,v⟩ : ℂ) ∈ c} := by
  have trans : ∀ᶠ v in 𝓝 (0 : ℝ), IsotopicWithin ComplexPlane u c (dropBy v '' c) := by
    refine local_isotopy (A := ComplexPlane) (f := uncurry dropBy) p.smoothJordanCurve.compact op
      sub
      (fun _ _ => smooth_z (smooth_realpart smoothAt_snd) ((smooth_imag smoothAt_snd).sub smoothAt_fst))
      (fun _ _ => Eventually.of_forall ?_)
    exact fun z => Complex.ext rfl (sub_zero _)
  have : T2Space R.X := inferInstanceAs (T2Space ℝ)
  have : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  refine ((haarAE_frequently (usual_crosses (fun z h =>
    pull_mid (transverseChartHere 0 z) (circle_regular p.smoothJordanCurve h))) 0).and_eventually trans).mono ?_
  rintro v ⟨cross, d⟩
  let s := dropBy v '' c
  have cp : IsCompact s := (p.isotopicWithin (d.mono safe)).smoothJordanCurve.compact
  have iffmem (q x : ℝ) : transverseChart v (q, x) ∈ s ↔ (⟨x, q⟩ : ℂ) ∈ c :=
    (show dropBy v ⟨x, q⟩ ∈ s ↔ _ from (dropInj v).mem_set_image)
  have pre : transverseChart v ⁻¹' s = transverseChart 0 ⁻¹' c := by
    ext ⟨q, x⟩
    simpa only [mem_preimage, transverseChart, sub_zero] using iffmem q x
  obtain ⟨-, t, h, near⟩ := square_up (a := v) (transverseChartHere v)
    (show Injective (transverseChart v) by intro z w e; simp only [transverseChart, Complex.mk.injEq, sub_left_inj] at e; exact Prod.ext e.2 e.1)
    cp.isClosed (cp.image Complex.continuous_re)
    (Eventually.of_forall fun _ _ m => mem_image_of_mem Complex.re m)
    (show ∀ x, (v, x) ∈ transverseChart v ⁻¹' s → _ by rw [pre]; exact cross) op (isotopic_subset d sub)
  have center (x : ℝ) : x ∈ tracks t ↔ transverseChart v (v, x) ∈ s := by
    rw [← near.self_of_nhds x]
    simp only [transverseChart, sub_self]; rfl
  have drift := d.trans h
  refine ⟨t, ⟨p.isotopicWithin (drift.mono safe), ?_⟩, isotopic_subset drift sub,
    isotopyClass_eq.mpr (drift.symm.mono safe), Set.ext fun x => (center x).trans (iffmem v x)⟩
  obtain ⟨δ, pos, ok⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨δ, pos, fun z m => ?_⟩
  have dst : dist (z.im + v) v < δ := by rwa [Real.dist_eq,add_sub_cancel_right]
  rw [center, ← ok dst]
  simp [transverseChart]

end Preparing

structure MinimalCut (n : ℕ) (c : Set ℂ) : Prop extends TransverseCut n c where
  minimal : ∀ t, TransverseCut n t → IsotopicWithin ComplexPlane (puncturedPlane n) c t → (tracks c).ncard ≤ (tracks t).ncard

lemma exists_minimal_cut {k} (p : EssentialClass n k) :
    ∃ c, MinimalCut n c ∧ isotopyClass n c = k := by
  classical
  have existsCut : ∃ u, ∃ c, TransverseCut n c ∧ isotopyClass n c = k ∧ (tracks c).ncard = u := by
    obtain ⟨s, m, rfl⟩ := p
    obtain ⟨_, c, h, -, e, -⟩ := (prepare m (open_puncturedPlane _) m.sub Subset.rfl).exists
    exact ⟨_, c, h, e, rfl⟩
  obtain ⟨c, h, e, u⟩ := Nat.find_spec existsCut
  refine ⟨c, ⟨h, fun t g d => u.le.trans ?_⟩, e⟩
  exact Nat.find_min' existsCut ⟨t, g, (isotopyClass_eq.mpr d.symm).trans e, rfl⟩

lemma minimalCut_avoids {k} (p : EssentialClass n k) {F : Set ℝ} (f : F.Finite) :
    ∃ c, MinimalCut n c ∧ isotopyClass n c = k ∧ Disjoint (tracks c) F := by
  obtain ⟨c, h, e⟩ := exists_minimal_cut p
  have ok : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ tracks c, x+t ∈ portInterval n (portIndex n x) \ F := by
    apply h.finite.eventually_all.mpr
    intro x m
    have add : Tendsto (x+·) (𝓝[>] 0) (𝓝 x) := by
      simpa using! (((continuous_const (y := x)).add continuous_id).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    have away : x ∉ F \ {x} := fun h => h.2 rfl
    filter_upwards [self_mem_nhdsWithin,
      add ((portInterval_open _ _).mem_nhds (h.in_portInterval m)),
      add ((f.sdiff).isClosed.isOpen_compl.mem_nhds away)] with t pos a b
    exact ⟨a, fun k => b ⟨k, (lt_add_of_pos_right x pos).ne'⟩⟩
  obtain ⟨t, m⟩ := ok.exists
  let q := Manifold.Collars.IncreasingDiffeo.translate t
  obtain ⟨g, d⟩ := exists_transverse_motion h.toTransverseCut q (fun x k => (m x k).1)
  refine ⟨_, ⟨g, fun _ i j => ?_⟩, (isotopyClass_eq.mpr d.symm).trans e, ?_⟩
  · rw [tracks_moveHorizontal, ncard_image_of_injective _ q.inj]
    exact h.minimal _ i (d.trans j)
  · rw [tracks_moveHorizontal, disjoint_left]
    rintro _ ⟨x, k, rfl⟩; exact (m x k).2

lemma two_le (h : TransverseCut n c) : 2 ≤ (tracks c).ncard := by
  obtain ⟨x, m⟩ := tracks_ne h.pearl
  let y := h.mate false ⟨x, m⟩
  have e : y.val ≠ x := fun t => h.mate_ne _ _ (Subtype.ext t)
  rw [← ncard_pair e]
  exact ncard_le_ncard (insert_subset y.property (singleton_subset_iff.mpr m)) h.finite

lemma minimalCut_sphere {z : ℂ} {r} (p : EssentialCurve n (Metric.sphere z r))
    {u} (op : IsOpen u) (sub : Metric.sphere z r ⊆ u) (safe : u ⊆ puncturedPlane n) :
    ∃ c, MinimalCut n c ∧ c ⊆ u ∧ isotopyClass n c = isotopyClass n (Metric.sphere z r) := by
  obtain ⟨v, c, h, i, e, T⟩ := (prepare p op sub safe).exists
  suffices (tracks c).ncard ≤ 2 from
    ⟨c, ⟨h, fun _ k _ => this.trans (two_le k)⟩, i, e⟩
  obtain ⟨x, m⟩ := tracks_ne h.pearl
  have sq {y} (k : y ∈ tracks c) :
      (y-z.re)*(y-z.re)+(v-z.im)*(v-z.im) = r^2 := by
    have d := Metric.mem_sphere.mp (T.subset k)
    rw [← d, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    rfl
  have pair : tracks c ⊆ {x, 2*z.re-x} := by
    intro y k
    have t : (y-x)*(y-(2*z.re-x)) = 0 := by linarith [sq m, sq k]
    rwa [mul_eq_zero, sub_eq_zero, sub_eq_zero] at t
  refine (ncard_le_ncard pair ((finite_singleton _).insert _)).trans ?_
  by_cases b : 2*z.re-x = x
  · simp [b]
  · exact (ncard_pair (Ne.symm b)).le

end PageCuts

end

end OAI.Geometry.ExoticSphere
