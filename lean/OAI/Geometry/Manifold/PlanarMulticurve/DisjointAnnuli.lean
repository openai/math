import OAI.Geometry.Manifold.PlanarMulticurve.AnnularIsotopies
import OAI.Geometry.Skein.FramedFamily.TubularCoordinates

/-!
Compact annular germs extend to systems of disjoint annuli about the circles of a multicurve.
-/

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

variable {n : ℕ}

lemma increasingEmbedding_near {a b : ℝ} (h : a ≤ b) {W : Set ℝ}
    (w : W ∈ 𝓝ˢ (Icc a b)) :
    ∃ j : IncreasingEmbedding, j =ᶠ[𝓝ˢ (Icc a b)] id ∧ (∀ x, j x ∈ W) := by
  obtain ⟨x, y, ⟨xa, ay⟩, l⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (nhds_le_nhdsSet (left_mem_Icc.mpr h) w)
  obtain ⟨u, v, ⟨ub, bv⟩, r⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (nhds_le_nhdsSet (right_mem_Icc.mpr h) w)
  obtain ⟨s, xs, sa⟩ := exists_between xa
  obtain ⟨t, bt, tv⟩ := exists_between bv
  obtain ⟨j, e, m⟩ := IncreasingEmbedding.squeeze xs (sa.le.trans (h.trans bt.le)) tv
  refine ⟨j, mem_nhdsSet_iff_forall.mpr (fun z hz =>
    mem_of_superset (Icc_mem_nhds (sa.trans_le hz.1) (lt_of_le_of_lt hz.2 bt)) e), ?_⟩
  intro z
  by_cases ll : j z < a
  · exact l ⟨(m z).1, ll.trans ay⟩
  by_cases rr : b < j z
  · exact r ⟨ub.trans rr, (m z).2⟩
  exact subset_of_mem_nhdsSet w ⟨le_of_not_gt ll, le_of_not_gt rr⟩

/-- Extend a `AnnularChart` germ on a compact band. -/
lemma annularChart_extend (f : Circle × ℝ → ℂ) {a b : ℝ} (h : a ≤ b)
    (sub : MapsTo f (univ ×ˢ Icc a b) (puncturedPlane n))
    (inj : InjOn f (univ ×ˢ Icc a b))
    (pos : ∀ p ∈ univ ×ˢ Icc a b,
      Orientation.PreservesOrientationAt (Orientation.rightFirst Orientation.circleOrientation Orientation.realOrientation) Orientation.complexOrientation f p) :
    ∃ B : AnnularChart n, B =ᶠ[𝓝ˢ (univ ×ˢ Icc a b)] f := by
  let K := (univ : Set Circle) ×ˢ Icc a b
  have he (p) (hp : p ∈ K) : Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus ComplexPlane f p :=
    (pos p hp).regular
  obtain ⟨U, u, i⟩ := immersion_inj_near (A := InfiniteAnnulus) (B := ComplexPlane) (s := K)
    (isCompact_univ.prod isCompact_Icc)
    (fun p hp => (he p hp).immersionAt) inj
  let V := U ∩ (f ⁻¹' puncturedPlane n) ∩
    {p | Orientation.PreservesOrientationAt (Orientation.rightFirst Orientation.circleOrientation Orientation.realOrientation) Orientation.complexOrientation f p}
  have v : V ∈ 𝓝ˢ K := mem_nhdsSet_iff_forall.mpr fun p hp =>
    inter_mem (inter_mem (nhds_le_nhdsSet hp u)
      ((he p hp).continuous ((open_puncturedPlane n).mem_nhds (sub hp)))) (pos p hp).eventually
  let W := {r | ∀ θ : Circle, (θ,r) ∈ V}
  have w : W ∈ 𝓝ˢ (Icc a b) := by
    apply mem_nhdsSet_iff_forall.mpr
    intro r hr
    have : ∀ᶠ s in 𝓝 r, ∀ θ ∈ (univ : Set Circle), (θ, s) ∈ V :=
      isCompact_univ.eventually_forall_of_forall_eventually fun θ _ =>
        continuous_swap.continuousAt (nhds_le_nhdsSet (show (θ, r) ∈ K from ⟨trivial, hr⟩) v)
    exact this.mono fun _ g θ => g θ trivial
  obtain ⟨j, e, m⟩ := increasingEmbedding_near h w
  refine ⟨AnnularChart.build f W (fun p hp => (hp p.1).2)
    (i.mono (fun p hp => (hp.2 p.1).1.1)) (fun p hp => (hp.2 p.1).1.2) j m,
    mem_nhdsSet_iff_forall.mpr ?_⟩
  intro p hp
  exact (continuous_snd.continuousAt.eventually (e.filter_mono
    (nhds_le_nhdsSet hp.2))).mono fun q eq => congrArg (fun r => f (q.1, r)) eq

open TopologicalSpace in
lemma annularChart_chunk {f : Circle → ℂ}
    (h : EmbeddedArc ComplexPlane .loop f) (sub : range f ⊆ puncturedPlane n) :
    ∃ B : AnnularChart n, ∀ θ, B (θ, 0) = f θ := by
  have : SecondCountableTopology ComplexPlane.X := inferInstanceAs (SecondCountableTopology ℂ)
  have : T2Space Surface.smoothCircle.X := inferInstanceAs (T2Space Circle)
  have : SecondCountableTopology Surface.smoothCircle.X :=
    inferInstanceAs (SecondCountableTopology Circle)
  obtain ⟨g, u⟩ := orientedRibbon (A := Surface.smoothCircle) (B := ComplexPlane)
    (Orientation.rightFirst Orientation.circleOrientation Orientation.realOrientation) Orientation.complexOrientation
    (isCompact_univ (X := Circle)) h.reg
  have e (θ) : g (θ, 0) = f θ := (u θ trivial).center.self_of_nhds
  obtain ⟨B, v⟩ := annularChart_extend (n := n) g (le_refl 0)
    (by
      rintro ⟨θ, r⟩ ⟨-, l, d⟩
      rw [show r = 0 from le_antisymm d l, e]
      exact sub (mem_range_self θ))
    (by
      simp only [Icc_self]; rintro ⟨θ, r⟩ ⟨-, rfl⟩ ⟨φ, s⟩ ⟨-, rfl⟩ h'
      rw [e, e] at h'
      exact Prod.ext (h.inj trivial trivial h') rfl)
    (by
      simp only [Icc_self]; rintro ⟨θ, r⟩ ⟨-, rfl⟩
      exact (u θ trivial).positive)
  exact ⟨B, fun θ => (subset_of_mem_nhdsSet v (show (θ, (0 : ℝ)) ∈ _
    from ⟨trivial, le_rfl, le_rfl⟩)).trans (e θ)⟩

lemma AnnularChart.restrict_levelCircle (B : AnnularChart n) {U : Set ℂ}
    (m : U ∈ 𝓝ˢ (B.levelCircle 0)) :
    ∃ j : IncreasingEmbedding, j 0 = 0 ∧ range (B.resize j) ⊆ U := by
  obtain ⟨j, e, s⟩ := B.restrict_band (le_refl 0)
    (U := U) (by rwa [Icc_self, B.circleFamily_singleton])
  exact ⟨j, e ⟨le_rfl, le_rfl⟩, s⟩

lemma smoothJordanCurve_annularChart {c : Set ℂ} (h : SmoothJordanCurve c)
    (sub : c ⊆ puncturedPlane n)
    {U : Set ℂ} (m : U ∈ 𝓝ˢ c) :
    ∃ B : AnnularChart n, B.levelCircle 0 = c ∧ B.Preferred ∧ range B ⊆ U := by
  obtain ⟨f, q, rfl⟩ := h.exists_loop
  obtain ⟨B, e⟩ := annularChart_chunk q sub
  have core : B.levelCircle 0 = range f := by simp [AnnularChart.levelCircle,e]
  rw [←core] at m ⊢
  obtain ⟨j, z, s⟩ := B.restrict_levelCircle m
  obtain ⟨C, p, t, r, -⟩ := (B.resize j).prefer
  rw [B.resize_levelCircle, z] at t
  exact ⟨C, t, p, r.trans_subset s⟩

lemma EssentialClass.annularChart {k} (t : EssentialClass n k) :
    ∃ B : AnnularChart n, B.curveClass = k ∧ B.Preferred := by
  obtain ⟨c, p, rfl⟩ := t
  obtain ⟨B, e, h, -⟩ := smoothJordanCurve_annularChart p.smoothJordanCurve p.sub univ_mem
  exact ⟨B, congrArg (isotopyClass n) e, h⟩

def OneToThree (n : ℕ) : Prop := 1 ≤ n ∧ n ≤ 3

lemma TwoOrThree.oneToThree (h : TwoOrThree n) : OneToThree n :=
  ⟨(by decide : 1 ≤ 2).trans h.1, h.2⟩

lemma cast_hole (j : Fin n) : (j.val : ℂ) ∈ punctures n := ⟨j, rfl⟩

lemma hole_ncard (n : ℕ) : (punctures n).ncard = n := by
  rw [punctures, ←image_univ, ncard_image_of_injective]
  · simp
  · exact fun _ _ e => Fin.ext (Nat.cast_injective e)

lemma endCircle_smoothJordanCurve (i : Option (Fin n)) {d : ℝ} (p : 0 < d) :
    SmoothJordanCurve (endCircle i d) :=
  smoothJordanCurve_infiniteAnnulus (fun _ => (positiveAt_collarMap i p).regular)
    (fun _ _ e => congrArg Prod.fst (collarMap_inj i p p e))

open Metric

private lemma smoothJordanCurve_sphere {c : Set ℂ} (h : SmoothJordanCurve c) {z : ℂ} {r : ℝ}
    (p : 0 < r)
    (s : c ⊆ sphere z r) : c = sphere z r := by
  have no : puncturedPlane 0 = univ := by simp [puncturedPlane,punctures]
  have q := sphere_smoothJordanCurve z p
  have g := (multicurve_smoothJordanCurve q (n := 0) (by rw [no]; exact subset_univ _)).component_of h s
  rwa [components_singleton q.connected, mem_singleton_iff] at g

variable {x : ℂ} {d : ℝ}

lemma endCircle_none (n : ℕ) (p : 0 < d) :
    endCircle (none : Option (Fin n)) d = sphere 0 (32/d) := by
  apply smoothJordanCurve_sphere (endCircle_smoothJordanCurve _ p) (by positivity)
  rintro _ ⟨θ, rfl⟩
  simp [collarMap_none, norm_inv, abs_of_pos p]

lemma endCircle_some (j : Fin n) (p : 0 < d) :
    endCircle (some j) d = sphere (j.val : ℂ) (d/32) := by
  apply smoothJordanCurve_sphere (endCircle_smoothJordanCurve _ p) (by positivity)
  rintro _ ⟨θ, rfl⟩
  simp [collarMap_some, abs_of_pos p]

lemma innerRegion_none (n : ℕ) (p : d ∈ Ioc (0 : ℝ) 8) :
    x ∈ innerRegion (endCircle (none : Option (Fin n)) d) ↔
    d < depth (none : Option (Fin n)) x := by
  rw [endCircle_none _ p.1, sphere_innerRegion _ (div_pos (by norm_num) p.1),
      mem_ball,dist_zero_right,depth,lt_div_iff₀ (by positivity : 0 < max 1 ‖x‖)]
  rw [show d * max 1 ‖x‖ = max 1 ‖x‖ * d by ring,
      ← lt_div_iff₀ p.1, max_lt_iff]
  exact (and_iff_right ((lt_div_iff₀ p.1).mpr (by linarith [p.2]))).symm

lemma innerRegion_some (j : Fin n) (p : 0 < d) :
    x ∈ innerRegion (endCircle (some j) d) ↔ depth (some j) x < d := by
  rw [endCircle_some _ p, sphere_innerRegion _ (by positivity),
      mem_ball,dist_eq_norm,depth,lt_div_iff₀ (by norm_num),mul_comm]

lemma depth_hole (j : Fin n) : depth (some j) j.val = 0 := by simp [depth]

lemma depth_other (b : n ≤ 3) {i : Option (Fin n)} {j : Fin n} (h : i ≠ some j) :
    8 < depth i j.val :=
  lt_of_not_ge fun l => h (depth_unique b l (by rw [depth_hole]; norm_num))

lemma leg_innerRegion_hole (b : n ≤ 3) (i : Option (Fin n))
    (p : d ∈ Ioc (0 : ℝ) 8) (j : Fin n) :
    (j.val : ℂ) ∈ innerRegion (endCircle i d) ↔ i = none ∨ i = some j := by
  cases i with
  | none =>
    rw [innerRegion_none _ p]
    exact iff_of_true (p.2.trans_lt (depth_other b (by simp))) (.inl rfl)
  | some k =>
    rw [innerRegion_some _ p.1, or_iff_right (by simp)]
    constructor
    · intro h
      exact by_contra fun e => (depth_other b e).not_ge (h.le.trans p.2)
    · intro e; rw [e, depth_hole]; exact p.1

lemma leg_puncturedPlane (b : n ≤ 3) (i : Option (Fin n)) (p : d ∈ Ioc (0 : ℝ) 8) :
    endCircle i d ⊆ puncturedPlane n := by
  rintro _ ⟨_, rfl⟩
  exact collarMap_mem b p i

lemma leg_essentialCurve (b : OneToThree n) (i : Option (Fin n)) (p : d ∈ Ioc (0 : ℝ) 8) :
    EssentialCurve n (endCircle i d) := by
  refine ⟨endCircle_smoothJordanCurve i p.1, leg_puncturedPlane b.2 i p, ?_⟩
  obtain ⟨j, g⟩ : ∃ j : Fin n, i = none ∨ i = some j := by
    cases i with
    | none => exact ⟨⟨0,b.1⟩,.inl rfl⟩
    | some j => exact ⟨j,.inr rfl⟩
  exact ⟨_, (leg_innerRegion_hole b.2 i p j).mpr g, cast_hole j⟩

lemma leg_one : (1 : ℝ) ∈ Ioc (0 : ℝ) 8 := by constructor <;> norm_num

lemma peripheral_essentialClass (b : OneToThree n) (i : Option (Fin n)) :
    EssentialClass n (boundaryClass i) :=
  (leg_essentialCurve b i leg_one).essentialClass

lemma enclosedPunctures_peripheral (b : n ≤ 3) (i : Option (Fin n)) (j : Fin n) :
    (j.val : ℂ) ∈ enclosedPunctures n (boundaryClass i) ↔ i = none ∨ i = some j := by
  rw [boundaryClass, enclosedPunctures_isotopyClass, mem_inter_iff, and_iff_right (cast_hole j)]
  exact leg_innerRegion_hole b i leg_one j

lemma enclosedPunctures_none (b : n ≤ 3) :
    enclosedPunctures n (boundaryClass (none : Option (Fin n))) = punctures n := by
  apply Subset.antisymm (fun _ h => h.1)
  rintro _ ⟨j, rfl⟩
  exact (enclosedPunctures_peripheral b _ j).mpr (.inl rfl)

lemma enclosedPunctures_some (b : n ≤ 3) (j : Fin n) :
    enclosedPunctures n (boundaryClass (some j)) = { (j.val : ℂ) } := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨k, rfl⟩ := hx.1
    obtain h|h := (enclosedPunctures_peripheral b _ k).mp hx
    · contradiction
    · rw [Option.some.inj h]; rfl
  · exact singleton_subset_iff.mpr ((enclosedPunctures_peripheral b _ j).mpr (.inr rfl))

lemma peripheral_inj (b : TwoOrThree n) : Injective (boundaryClass (n := n)) := by
  have ne (j : Fin n) : boundaryClass (some j) ≠ boundaryClass (none : Option (Fin n)) := by
    intro e
    have h := congrArg (fun k => (enclosedPunctures n k).ncard) e
    simp only [enclosedPunctures_none b.2, enclosedPunctures_some b.2, hole_ncard,
        ncard_singleton] at h
    have := b.1
    omega
  rintro (_|j) (_|k) e
  · rfl
  · exact (ne _ e.symm).elim
  · exact (ne _ e).elim
  · have h := (enclosedPunctures_peripheral b.2 (some k) k).mpr (.inr rfl)
    rw [←e] at h
    exact ((enclosedPunctures_peripheral b.2 _ k).mp h).resolve_left (by simp)

lemma leg_annularChart (b : n ≤ 3) (i : Option (Fin n))
    {l r : ℝ} (h : l ≤ r) (hl : 0 < l) (hr : r ≤ 8) :
    ∃ B : AnnularChart n, ∀ t ∈ Icc l r, ∀ θ, B (θ, t) = collarMap i (θ, t) := by
  obtain ⟨B, e⟩ := annularChart_extend (n := n) (collarMap i) h
    (fun _ hp => collarMap_mem b ⟨hl.trans_le hp.2.1, hp.2.2.trans hr⟩ _)
    (fun _ hp _ hq => collarMap_inj _ (hl.trans_le hp.2.1) (hl.trans_le hq.2.1))
    (fun _ hp => positiveAt_collarMap _ (hl.trans_le hp.2.1))
  exact ⟨B, fun _ ht _ => subset_of_mem_nhdsSet e ⟨trivial, ht⟩⟩

lemma isotopyClass_leg (b : n ≤ 3) (i : Option (Fin n)) (p : d ∈ Ioc (0 : ℝ) 8) :
    isotopyClass n (endCircle i d) = boundaryClass i := by
  obtain ⟨B, e⟩ := leg_annularChart b i (l := min d 1) (r := max d 1)
    ((min_le_left ..).trans (le_max_left ..))
    (lt_min p.1 one_pos) (max_le p.2 (by norm_num))
  have t (r) (hr : r ∈ Icc (min d 1) (max d 1)) :
      endCircle i r = B.levelCircle r := by simp [endCircle,AnnularChart.levelCircle,e r hr]
  rw [boundaryClass, t d ⟨min_le_left .., le_max_left ..⟩, t 1 ⟨min_le_right .., le_max_right ..⟩,
      B.isotopyClass_levelCircle, B.isotopyClass_levelCircle]

structure RadialEmbedding extends IncreasingEmbedding where
  span : ∀ r, fn r ∈ Ioc (0 : ℝ) 8

namespace RadialEmbedding

instance : CoeFun RadialEmbedding (fun _ => ℝ → ℝ) := ⟨fun j => j.toIncreasingEmbedding⟩

lemma squeeze {a b c d : ℝ} (h : 0 ≤ a)
    (ab : a < b) (bc : b ≤ c) (cd : c < d) (l : d ≤ 8) :
    ∃ j : RadialEmbedding, EqOn j id (Icc b c) ∧ (∀ x, j x ∈ Ioo a d) :=
  let ⟨j, e, s⟩ := IncreasingEmbedding.squeeze ab bc cd
  ⟨⟨j, fun r => ⟨h.trans_lt (s r).1, (s r).2.le.trans l⟩⟩, e, s⟩

lemma small {d : ℝ} (p : 0 < d) :
    ∃ j : RadialEmbedding, ∀ x, j x < d := by
  obtain ⟨b, h, t⟩ := exists_between (lt_min p (by norm_num : (0 : ℝ) < 8))
  obtain ⟨j, -, s⟩ := squeeze le_rfl h le_rfl t (min_le_right ..)
  exact ⟨j, fun x => (s x).2.trans_le (min_le_left ..)⟩

variable (j : RadialEmbedding) (b : n ≤ 3) (i : Option (Fin n))

def annularChart : AnnularChart n :=
  AnnularChart.build (collarMap i) (Ioc 0 8)
    (fun _ h => positiveAt_collarMap i h.1)
    (fun _ h _ g => collarMap_inj i h.2.1 g.2.1)
    (fun _ h => collarMap_mem b h.2 i) j.toIncreasingEmbedding j.span

lemma levelCircle_annularChart (r) : (j.annularChart b i).levelCircle r = endCircle i (j r) := rfl

lemma curveClass_annularChart : (j.annularChart b i).curveClass = boundaryClass i :=
  isotopyClass_leg b i (j.span 0)

lemma depth_annularChart (θ r) : depth i (j.annularChart b i (θ, r)) = j r :=
  depth_collarMap _ ⟨(j.span _).1, (j.span _).2.trans (by norm_num)⟩

lemma limit_annularChart {x : ℂ} (hx : x ∈ range (j.annularChart b i)) :
    depth i x ≤ 8 := by
  obtain ⟨⟨θ, r⟩, rfl⟩ := hx
  rw [depth_annularChart]
  exact (j.span _).2

lemma out_annularChart : (j.annularChart b i).PointsOutward ↔ i ≠ none := by
  rw [AnnularChart.PointsOutward, levelCircle_annularChart]
  have l : j (-1) < j 0 := j.strict (by norm_num)
  cases i with
  | none => rw [innerRegion_none _ (j.span _),depth_annularChart]; simp [l.not_gt]
  | some k => rw [innerRegion_some _ (j.span _).1,depth_annularChart]; simp [l]

lemma preferred (s : TwoOrThree n) : (j.annularChart s.2 i).Preferred := by
  rw [AnnularChart.Preferred, curveClass_annularChart, out_annularChart, Ne, Ne,
      (peripheral_inj s).eq_iff]

lemma sep {i k : Option (Fin n)} (h : i ≠ k) :
    Disjoint (range (j.annularChart b i)) (range (j.annularChart b k)) :=
  disjoint_left.mpr fun _ hx hy => h (depth_unique b
    (j.limit_annularChart b i hx) (j.limit_annularChart b k hy))

def peripherals (j : RadialEmbedding) (s : TwoOrThree n) : DisjointAnnuli n (Option (Fin n)) where
  annularChart := j.annularChart s.2
  sep _ _ := j.sep s.2
  essentialClass i := by rw [curveClass_annularChart]; exact peripheral_essentialClass s.oneToThree i
  inj := by simpa only [curveClass_annularChart] using peripheral_inj s
  preferred i := j.preferred i s

lemma avoid_body {d : ℝ} (h : ∀ x, j x < d) :
    Disjoint (range (j.annularChart b i)) (compactCore n d) := by
  rw [disjoint_left]
  rintro _ ⟨⟨θ, r⟩, rfl⟩ q
  exact (h r).not_ge ((j.depth_annularChart b i θ r) ▸ q i)

end RadialEmbedding

/-! ## Realization -/

open scoped Function

variable {ι : Type} [Finite ι]

lemma disjoint_windows {K : ι → Set ℂ}
    (cl : ∀ i, IsClosed (K i)) (ne : ∀ i, (K i).Nonempty)
    (sep : Pairwise (Disjoint on K)) :
    ∃ U : ι → Set ℂ, (∀ i, IsOpen (U i)) ∧
      (∀ i, K i ⊆ U i) ∧ Pairwise (Disjoint on U) := by
  let U i := {x | ∀ j, i ≠ j → infDist x (K i) < infDist x (K j)}
  refine ⟨U, ?_, ?_, fun i j h => disjoint_left.mpr fun _ a b =>
    (a j h).not_gt (b i h.symm)⟩
  · intro i
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
  · intro i x hx j g
    rw [infDist_zero_of_mem hx]
    exact ((cl j).notMem_iff_infDist_pos (ne j)).mp (disjoint_left.mp (sep g) hx)

lemma essentialCurve_disjointAnnuli {c : ι → Set ℂ} (p : ∀ i, EssentialCurve n (c i))
    (sep : Pairwise (Disjoint on c))
    (inj : Injective (fun i => isotopyClass n (c i)))
    {U : ι → Set ℂ} (m : ∀ i, U i ∈ 𝓝ˢ (c i)) :
    ∃ C : DisjointAnnuli n ι, ∀ i, (C i).levelCircle 0 = c i ∧ range (C i) ⊆ U i := by
  obtain ⟨V, o, s, d⟩ := disjoint_windows
    (fun i => (p i).smoothJordanCurve.compact.isClosed)
    (fun i => (p i).smoothJordanCurve.connected.nonempty) sep
  choose B e pw r using fun i => smoothJordanCurve_annularChart (p i).smoothJordanCurve (p i).sub
    (inter_mem (m i) ((o i).mem_nhdsSet.mpr (s i)))
  refine ⟨⟨B, ?_, ?_, ?_, pw⟩, fun i => ⟨e i, (r i).trans inter_subset_left⟩⟩
  · intro i j h
    exact (d h).mono ((r i).trans inter_subset_right) ((r j).trans inter_subset_right)
  · intro i; rw [AnnularChart.curveClass, e]; exact (p i).essentialClass
  · simpa only [AnnularChart.curveClass, e] using inj

lemma realize_avoid (b : OneToThree n) {k : ι → CurveClass}
    (t : ∀ i, EssentialClass n (k i))
    (inj : Injective k)
    (uniq : ∀ i j, NonperipheralClass n (k i) → NonperipheralClass n (k j) → i = j)
    {K : Set ℂ} (cp : IsCompact K) (sub : K ⊆ puncturedPlane n)
    (seed : ∀ i, NonperipheralClass n (k i) → ∃ c ∈ k i, Disjoint c K) :
    ∃ C : DisjointAnnuli n ι, ∀ i, (C i).curveClass = k i ∧ Disjoint (range (C i)) K := by
  classical
  have init (i) : ∃ c, EssentialCurve n c ∧ isotopyClass n c = k i ∧
      (NonperipheralClass n (k i) → Disjoint c K) := by
    by_cases h : NonperipheralClass n (k i)
    · obtain ⟨c, hc, d⟩ := seed i h
      exact ⟨c, (t i).essentialCurve hc, (t i).isotopyClass_iff.mpr hc, fun _ => d⟩
    · obtain ⟨c, p, e⟩ := t i
      exact ⟨c, p, e, fun g => (h g).elim⟩
  choose c p e d using init
  obtain ⟨r, pos, g⟩ := in_compactCore n
    (cp.union (isCompact_iUnion fun i => (p i).smoothJordanCurve.compact))
    (union_subset sub (iUnion_subset fun i => (p i).sub))
  obtain ⟨v, z⟩ := RadialEmbedding.small pos
  have get (i) : ∃ d', EssentialCurve n d' ∧ isotopyClass n d' = k i ∧ Disjoint d' K ∧
      ((NonperipheralClass n (k i) ∧ d' ⊆ compactCore n r) ∨
        ∃ j : Option (Fin n), k i = boundaryClass j ∧ d' ⊆ range (v.annularChart b.2 j)) := by
    rcases (t i).cases with ⟨j,jk⟩|h
    · exact ⟨_, leg_essentialCurve b j (v.span 0),
        (isotopyClass_leg b.2 j (v.span 0)).trans jk.symm,
        (v.avoid_body b.2 j z).mono ((v.annularChart b.2 j).levelCircle_sub 0)
          (subset_union_left.trans g),
        .inr ⟨j, jk, (v.annularChart b.2 j).levelCircle_sub 0⟩⟩
    · exact ⟨c i, p i, e i, d i h, .inl ⟨h, fun _ hx =>
        g (.inr (mem_iUnion.mpr ⟨i, hx⟩))⟩⟩
  choose a q s l w using get
  have sep : Pairwise (Disjoint on a) := by
    intro i j h
    rcases w i with ⟨hi,si⟩ | ⟨f,fi,si⟩ <;>
      rcases w j with ⟨hj,sj⟩ | ⟨g,gj,sj⟩
    · exact (h (uniq i j hi hj)).elim
    · exact (v.avoid_body b.2 g z).symm.mono si sj
    · exact (v.avoid_body b.2 f z).mono si sj
    · exact (v.sep b.2 (fun eq => h (inj (by rw [fi, gj, eq])))).mono si sj
  obtain ⟨C, u⟩ := essentialCurve_disjointAnnuli q sep (by simpa only [s] using inj)
    (U := fun _ => Kᶜ)
    (fun i => cp.isClosed.isOpen_compl.mem_nhdsSet.mpr (disjoint_left.mp (l i)))
  exact ⟨C, fun i => ⟨by rw [AnnularChart.curveClass, (u i).1, s], disjoint_left.mpr (u i).2⟩⟩

lemma realize (b : OneToThree n) {k : ι → CurveClass}
    (t : ∀ i, EssentialClass n (k i))
    (inj : Injective k)
    (uniq : ∀ i j, NonperipheralClass n (k i) → NonperipheralClass n (k j) → i = j) :
    ∃ C : DisjointAnnuli n ι, ∀ i, (C i).curveClass = k i := by
  obtain ⟨C, u⟩ := realize_avoid b t inj uniq isCompact_empty (empty_subset _) (by
    intro i _
    obtain ⟨c, -, e⟩ := t i
    rw [←e]; exact ⟨c, isotopyClass_self .., disjoint_empty _⟩)
  exact ⟨C, fun i => (u i).1⟩

omit [Finite ι] in
lemma DisjointAnnuli.union_disjoint_left (C : DisjointAnnuli n ι) {K : Set ℂ}
    (d : ∀ i, Disjoint (range (C i)) K) (D : ι → Set ℝ) :
    Disjoint (C.union D) K := by
  rw [disjoint_left]
  intro x hx
  obtain ⟨i, h⟩ := mem_iUnion.mp hx
  exact disjoint_left.mp (d i) ((C i).circleFamily_sub _ h)

variable {a : ClassMultiplicity}

lemma CompatibleClasses.realize (g : CompatibleClasses n a) (b : OneToThree n) :
    ∃ C : DisjointAnnuli n a.support, ∀ i, (C i).curveClass = i.1 :=
  PlanarMulticurve.realize b (k := Subtype.val) (fun i => g.essentialClass i.2) Subtype.val_injective
    (fun i j l r => Subtype.ext (g.uniq i.2 j.2 l r))

lemma DisjointAnnuli.classMultiplicity_support (C : DisjointAnnuli n a.support)
    (e : ∀ i, (C i).curveClass = i.1) :
    C.classMultiplicity (fun i => a i.1) = a :=
  C.classMultiplicity_eq_of _ (fun i => congrArg a (e i)) (fun k hk => ⟨⟨k, hk⟩, e _⟩)

lemma CompatibleClasses.essentialMulticurve_avoid (g : CompatibleClasses n a) (b : OneToThree n)
    {K : Set ℂ} (cp : IsCompact K) (sub : K ⊆ puncturedPlane n)
    (seed : ∀ k ∈ a.support, NonperipheralClass n k → ∃ c ∈ k, Disjoint c K) :
    ∃ γ, EssentialMulticurve n γ ∧ label n γ = a ∧ Disjoint γ K := by
  obtain ⟨C, u⟩ := realize_avoid b (k := Subtype.val (p := fun k => k ∈ a.support))
    (fun i => g.essentialClass i.2) Subtype.val_injective
    (fun i j l r => Subtype.ext (g.uniq i.2 j.2 l r))
    cp sub (fun i => seed i.1 i.2)
  obtain ⟨γ, h, e, l⟩ := C.fill (fun i => a i.1) (D := fun _ => univ) (fun _ => infinite_univ)
  exact ⟨γ, h, e.trans (C.classMultiplicity_support (fun i => (u i).1)),
    (C.union_disjoint_left (fun i => (u i).2) _).mono_left l⟩

lemma CompatibleClasses.essentialMulticurve (g : CompatibleClasses n a) (b : OneToThree n) :
    ∃ γ, EssentialMulticurve n γ ∧ label n γ = a := by
  obtain ⟨C, u⟩ := g.realize b
  obtain ⟨γ, h, e, -⟩ := C.fill (fun i => a i.1) (D := fun _ => univ) (fun _ => infinite_univ)
  exact ⟨γ, h, e.trans (C.classMultiplicity_support u)⟩

lemma CompatibleClasses.peripheralPart_avoid (g : CompatibleClasses n a) (b : OneToThree n)
    {K : Set ℂ} (cp : IsCompact K) (sub : K ⊆ puncturedPlane n) :
    ∃ γ, EssentialMulticurve n γ ∧ label n γ = peripheralPart n a ∧ Disjoint γ K :=
  (g.mono (peripheralPart_le _ _)).essentialMulticurve_avoid b cp sub
    (fun _ hk h => ((in_peripheralPart.mp hk).2 h).elim)

end

end OAI.Geometry.Manifold.PlanarMulticurve
