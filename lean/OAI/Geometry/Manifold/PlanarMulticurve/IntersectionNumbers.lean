import OAI.Geometry.ExoticSphere.PageCuts.TransverseStraightening
import OAI.Geometry.Manifold.PlanarMulticurve.CheckerboardColoring

/-!
Transverse representatives compute minimum intersection counts on systems of disjoint annuli.
-/

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

variable {n : ℕ} {γ η : Set ℂ} {a b c : ClassMultiplicity} {k : CurveClass}

namespace AnnularChart

variable {B : AnnularChart n} {D : Set ℝ} {r : ℝ} {F : Set Circle}

def intersectionAngles (B : AnnularChart n) (γ : Set ℂ) (r : ℝ) : Set Circle :=
  {θ | B (θ,r) ∈ γ}

namespace Straight

lemma shrink (s : B.Straight γ D F) {E} (e : E ⊆ D) :
    B.Straight γ E F := fun _ hr => s _ (e hr)

lemma squeeze (s : B.Straight γ D F) (d : D ∈ 𝓝 r) :
    ∃ B' : AnnularChart n, B'.curveClass = B.curveClass ∧ B'.Straight γ univ F := by
  obtain ⟨j, -, m⟩ := increasingEmbedding_near (le_refl r) (W := D) (by simpa)
  exact ⟨_, B.resize_curveClass j, fun t _ => s _ (m t)⟩

lemma sub (s : B.Straight γ D F)
    (p : Multicurve n γ) (q : Multicurve n η) (h : η ⊆ γ)
    (d : IsPreconnected D) (hr : r ∈ D) :
    B.Straight η D (B.intersectionAngles η r) ∧ B.intersectionAngles η r ⊆ F := by
  refine ⟨?_, fun θ u => (s _ hr _).mp (h u)⟩
  intro t ht θ
  have aux {x y} (hx : x ∈ D) (hy : y ∈ D) (m : B (θ, x) ∈ η) : B (θ, y) ∈ η := by
    have z := (s _ hx θ).mp (h m)
    obtain ⟨c, w, u⟩ := component_exists m
    apply component_sub w
    exact component_fill (q.components_mono p h w)
      (d.image (fun t => B (θ, t))
        (B.continuous.comp (continuous_const.prodMk continuous_id')).continuousOn)
      (image_subset_iff.mpr (fun _ ht => (s _ ht θ).mpr z))
      u (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  exact ⟨aux ht hr, aux hr ht⟩

lemma minIntersections_le_essentialMulticurve (s : B.Straight γ D F)
    (p : EssentialMulticurve n γ) (d : D ∈ 𝓝 r) (f : F.Finite) :
    minIntersections n B.curveClass (label n γ) ≤ F.ncard := by
  obtain ⟨C, e, t⟩ := s.squeeze d
  apply csInf_le (OrderBot.bddBelow _)
  exact ⟨C, γ, univ, F, e, p, rfl, univ_mem, t, f, rfl⟩

lemma minIntersections_le_classMultiplicity (s : B.Straight γ D F)
    (p : Multicurve n γ) (d : D ∈ 𝓝 r) (f : F.Finite) (h : b ≤ label n γ) :
    minIntersections n B.curveClass b ≤ F.ncard := by
  obtain ⟨η, q, u, rfl⟩ := p.subbatch h
  obtain ⟨x, y, m, e⟩ := mem_nhds_iff_exists_Ioo_subset.mp d
  obtain ⟨t, w⟩ := (s.shrink e).sub p u.toMulticurve q isPreconnected_Ioo m
  exact (t.minIntersections_le_essentialMulticurve u (Ioo_mem_nhds m.1 m.2) (f.subset w)).trans
    (ncard_le_ncard w f)

lemma minIntersections_le (s : B.Straight γ D F)
    (p : Multicurve n γ) (d : D ∈ 𝓝 r) (f : F.Finite) :
    minIntersections n B.curveClass (label n γ) ≤ F.ncard :=
  s.minIntersections_le_classMultiplicity p d f le_rfl

lemma minIntersections_lt (s : B.Straight γ D F)
    (p : Multicurve n γ) (d : D ∈ 𝓝 r) (f : F.Finite)
    (q : Multicurve n η) (h : η ⊆ γ) {θ} (m : B (θ, r) ∈ γ \ η) :
    minIntersections n B.curveClass (label n η) < F.ncard := by
  obtain ⟨x, y, g, e⟩ := mem_nhds_iff_exists_Ioo_subset.mp d
  obtain ⟨t, w⟩ := (s.shrink e).sub p q h isPreconnected_Ioo g
  exact (t.minIntersections_le q (Ioo_mem_nhds g.1 g.2) (f.subset w)).trans_lt
    (ncard_lt_ncard ⟨w, fun l => m.2 (l ((s _ (e g) θ).mp m.1))⟩ f)

lemma minIntersections_lt_disk (s : B.Straight γ D F)
    (p : Multicurve n γ) (d : D ∈ 𝓝 r) (f : F.Finite)
    {c} (hc : c ∈ components γ) (disk : ¬ EssentialCurve n c) {θ} (m : B (θ, r) ∈ c) :
    minIntersections n B.curveClass (label n γ) < F.ncard := by
  rw [←p.erase_disk hc ((disk_iff (p.smoothJordanCurve hc) ((component_sub hc).trans p.sub)).mp
        disk)]
  exact s.minIntersections_lt p d f (p.erase hc) sdiff_subset
    (θ := θ) ⟨component_sub hc m, fun h => h.2 m⟩

end Straight

lemma minIntersections_le_cross (B : AnnularChart n) (p : Multicurve n γ) {r}
    (h : ExoticSphere.PageCuts.DiagramEmbeddingBelt B γ r) :
    (B.intersectionAngles γ r).Finite ∧ minIntersections n B.curveClass (label n γ) ≤
      (B.intersectionAngles γ r).ncard := by
  obtain ⟨f, t, w, D, d, s⟩ := ExoticSphere.PageCuts.belt_square B p h
  exact ⟨f, (p.label_isotopicWithin w).symm ▸ s.minIntersections_le (p.isotopicWithin w) d f⟩

lemma minIntersections_le_section (B : AnnularChart n) (p : Multicurve n γ) (r)
    (h : ∀ θ, B (θ, r) ∈ γ →
      ∃ f : ℝ → Circle, f r = θ ∧ SmoothAt R Surface.smoothCircle f r ∧ ∀ᶠ t in 𝓝 r, B (f t, t) ∈ γ) :
    (B.intersectionAngles γ r).Finite ∧ minIntersections n B.curveClass (label n γ) ≤
      (B.intersectionAngles γ r).ncard := by
  apply B.minIntersections_le_cross p
  intro θ m
  obtain ⟨f, rfl, u, k⟩ := h θ m
  refine ⟨f, u, ?_⟩
  let s := (B ∘ Prod.swap) ⁻¹' γ
  let g (t) := (t, f t)
  have v : InteriorPoint (R.prod Surface.smoothCircle) s (g r) :=
    ExoticSphere.PageCuts.pull_mid ((B.localDiffeoAt _).comp (ExoticSphere.PageCuts.here_swap _)) (p.mid _ m)
  have i : ImmersionAt R (R.prod Surface.smoothCircle) g r :=
    ImmersionAt.of_comp (g := Prod.fst) localDiffeoAt_id.immersionAt (smoothAt_id.pair u) smoothAt_fst
  have w := LocallyEmbedded.full (.inl v) i (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    g i.smoothAt.continuous k)
  have a : ∀ᶠ z in 𝓝[s] (g r), f z.1 = z.2 := by
    rw [←w, eventually_map]; exact Eventually.of_forall (fun _ => rfl)
  filter_upwards [eventually_nhdsWithin_iff.mp a,
    continuous_fst.continuousAt (x := g r) |>.eventually k]
  rintro ⟨t, θ⟩ e j
  refine ⟨e, ?_⟩
  change f t = θ → _
  rintro rfl
  exact j

lemma minIntersections_zero_disjoint (B : AnnularChart n) (p : Multicurve n γ)
    (h : Disjoint (B.levelCircle r) γ) :
    minIntersections n B.curveClass (label n γ) = 0 := by
  obtain ⟨D, d, w⟩ := B.near_circleFamily
    (p.closed.isOpen_compl.mem_nhdsSet.mpr (disjoint_left.mp h))
  have s : B.Straight γ D ∅ :=
    fun _ hr _ => iff_of_false (w (B.circleFamily_iff.mpr hr)) id
  simpa using s.minIntersections_le p d finite_empty

private def counts (n : ℕ) (k : CurveClass) (a : ClassMultiplicity) : Set ℕ :=
  {u | ∃ B : AnnularChart n, ∃ γ F, B.curveClass = k ∧ EssentialMulticurve n γ ∧ label n γ = a ∧
    B.Straight γ univ F ∧ F.Finite ∧ F.ncard = u}

private lemma minIntersections_eq (n : ℕ) (k : CurveClass) (a : ClassMultiplicity) :
    minIntersections n k a = sInf (counts n k a) := by
  unfold minIntersections
  congr 1
  ext u
  constructor
  · rintro ⟨B, γ, D, F, e, p, l, d, s, f, c⟩
    obtain ⟨C, v, w⟩ := s.squeeze d
    exact ⟨_, _, _, v.trans e, p, l, w, f, c⟩
  · rintro ⟨B, γ, F, e, p, l, s, f, c⟩
    exact ⟨_, _, _, _, e, p, l, univ_mem, s, f, c⟩

private lemma minIntersections_best (t : EssentialClass n k) (p : EssentialMulticurve n γ) :
    minIntersections n k (label n γ) ∈ counts n k (label n γ) := by
  rw [minIntersections_eq]
  apply Nat.sInf_mem
  obtain ⟨B, e, -⟩ := t.annularChart
  obtain ⟨r, h⟩ := (ExoticSphere.PageCuts.belt_crosses B p.toMulticurve 0).exists
  obtain ⟨f, η, w, D, d, s⟩ := ExoticSphere.PageCuts.belt_square B p.toMulticurve h
  obtain ⟨C, v, u⟩ := s.squeeze d
  exact ⟨_, _, _, _, v.trans e, p.isotopicWithin w, (p.toMulticurve.label_isotopicWithin w).symm, u,
      f, rfl⟩

lemma attain_any (t : EssentialClass n k) (br : OneToThree n) (g : CompatibleClasses n a) :
    ∃ B : AnnularChart n, ∃ γ F, B.curveClass = k ∧ EssentialMulticurve n γ ∧ label n γ = a ∧
      B.Straight γ univ F ∧ F.Finite ∧ F.ncard = minIntersections n k a := by
  obtain ⟨γ, p, rfl⟩ := g.essentialMulticurve br
  exact minIntersections_best t p

lemma Straight.reverse (s : B.Straight γ D F) {D' : Set ℝ}
    (neg : MapsTo Neg.neg D' D) (f : F.Finite) :
    ∃ F', B.flip.Straight γ D' F' ∧ F'.Finite ∧ F'.ncard = F.ncard := by
  refine ⟨Inv.inv '' F, ?_, f.image _, ncard_image_of_injective _ inv_injective⟩
  intro t ht θ
  rw [B.flip_apply, s _ (neg ht)]
  exact ⟨fun m => ⟨_, m, inv_inv _⟩,
    by rintro ⟨y,m,rfl⟩; rwa [inv_inv]⟩

lemma flip_flip (B : AnnularChart n) (p) : B.flip.flip p = B p := by
  obtain ⟨θ, r⟩ := p
  simp [flip_apply]

def singleDisjointAnnuli (B : AnnularChart n) (t : EssentialClass n B.curveClass)
    (p : B.Preferred) :
    DisjointAnnuli n Unit :=
  ⟨fun _ => B, fun _ _ h => (h rfl).elim, fun _ => t, fun _ _ _ => rfl, fun _ => p⟩

variable [BoundaryClassification]

private lemma attain_preferred (B : AnnularChart n) (br : OneToThree n)
    (t : EssentialClass n B.curveClass)
    (p : B.Preferred) (g : CompatibleClasses n a) (x y : ℝ) :
    ∃ γ F, EssentialMulticurve n γ ∧ label n γ = a ∧
      B.Straight γ (Icc x y) F ∧ F.Finite ∧ F.ncard = minIntersections n B.curveClass a := by
  obtain ⟨C, γ, F, e, q, l, s, f, c⟩ := attain_any t br g
  obtain ⟨A, F, e, h, s, f, c⟩ :
      ∃ A : AnnularChart n, ∃ F, A.curveClass = B.curveClass ∧ A.Preferred ∧
      A.Straight γ univ F ∧ F.Finite ∧ F.ncard = minIntersections n B.curveClass a := by
    rcases C.preferred_or with v|v
    · exact ⟨_, _, e, v, s, f, c⟩
    obtain ⟨F', s', f', c'⟩ := s.reverse (D' := univ) (fun _ _ => trivial) f
    exact ⟨_, _, C.flip_curveClass.trans e, v, s', f', c'.trans c⟩
  obtain ⟨r, w, z⟩ := BoundaryClassification.align br (A.singleDisjointAnnuli (e.symm ▸ t) h)
    (B.singleDisjointAnnuli t p) (fun _ => e) x y
  have d : IsotopicWithin ComplexPlane (puncturedPlane n) γ (r.f 1 '' γ) := ⟨_, w, rfl⟩
  refine ⟨_, _, q.isotopicWithin d, (q.toMulticurve.label_isotopicWithin d).symm.trans l, ?_, f, c⟩
  intro u hu θ
  rw [← show _ = B (θ, u) from z () u hu θ]
  exact ((r.f 1).injective.mem_set_image).trans (s _ trivial θ)

lemma attain (B : AnnularChart n) (br : OneToThree n) (t : EssentialClass n B.curveClass)
    (g : CompatibleClasses n a) (x y : ℝ) :
    ∃ γ F, EssentialMulticurve n γ ∧ label n γ = a ∧
      B.Straight γ (Icc x y) F ∧ F.Finite ∧ F.ncard = minIntersections n B.curveClass a := by
  rcases B.preferred_or with p|p
  · exact B.attain_preferred br t p g x y
  obtain ⟨γ, F, q, l, s, f, c⟩ :=
    B.flip.attain_preferred br (B.flip_curveClass.symm ▸ t) p g (-y) (-x)
  rw [B.flip_curveClass] at c
  obtain ⟨F', s', f', c'⟩ := s.reverse (D' := Icc x y)
    (fun _ m => ⟨neg_le_neg m.2, neg_le_neg m.1⟩) f
  exact ⟨_, _, q, l, fun _ t θ => B.flip_flip _ ▸ s' _ t θ, f', c'.trans c⟩

end AnnularChart

lemma minIntersections_mono (br : OneToThree n) (t : EssentialClass n k) (g : CompatibleClasses n b)
    (h : a ≤ b) :
    minIntersections n k a ≤ minIntersections n k b := by
  obtain ⟨B, γ, F, rfl, p, rfl, s, f, c⟩ := AnnularChart.attain_any t br g
  exact (s.minIntersections_le_classMultiplicity (r := 0) p.toMulticurve univ_mem f h).trans_eq c

lemma intersectionNumber_mono_right (br : OneToThree n) (gc : CompatibleClasses n c)
    (g : CompatibleClasses n b)
    (h : a ≤ b) :
    intersectionNumber n c a ≤ intersectionNumber n c b :=
  Finset.sum_le_sum fun _ hk =>
    Nat.mul_le_mul_left _ (minIntersections_mono br (gc.essentialClass hk) g h)

lemma EssentialCurve.minIntersections_zero {d} (q : EssentialCurve n d) (p : Multicurve n γ)
    (h : Disjoint d γ) :
    minIntersections n (isotopyClass n d) (label n γ) = 0 := by
  obtain ⟨B, rfl, -, -⟩ := smoothJordanCurve_annularChart q.smoothJordanCurve q.sub univ_mem
  exact B.minIntersections_zero_disjoint p h

lemma Multicurve.intersectionNumber_zero (p : Multicurve n γ) (q : Multicurve n η)
    (h : Disjoint γ η) :
    intersectionNumber n (label n γ) (label n η) = 0 := by
  rw [intersectionNumber_eq_zero]
  intro k hk
  obtain ⟨d, m, r, rfl⟩ := p.label_support.mp hk
  exact r.minIntersections_zero q (h.mono_left (component_sub m))

lemma CompatibleClasses.tandem (g : CompatibleClasses n (a+b)) (br : OneToThree n) :
    ∃ γ η, EssentialMulticurve n γ ∧ EssentialMulticurve n η ∧ label n γ = a ∧ label n η = b ∧
      Disjoint γ η := by
  obtain ⟨t, p, e⟩ := g.essentialMulticurve br
  obtain ⟨η, u, q, rfl⟩ := p.toMulticurve.subbatch (b := b) (by rw [e]; exact le_add_self)
  exact ⟨_, _, (p.toMulticurve.sdiff q.toMulticurve u).essentialMulticurve_of p sdiff_subset, q,
    add_right_cancel ((p.toMulticurve.label_split q.toMulticurve u).symm.trans e), rfl,
    disjoint_left.mpr (fun _ m => m.2)⟩

lemma CompatibleClasses.zero_intersectionNumber (g : CompatibleClasses n (a+b))
    (br : OneToThree n) :
    intersectionNumber n a b = 0 := by
  obtain ⟨_, _, p, q, rfl, rfl, h⟩ := g.tandem br
  exact p.toMulticurve.intersectionNumber_zero q.toMulticurve h

lemma minIntersections_zero_of (br : OneToThree n) (t : EssentialClass n k)
    (g : CompatibleClasses n a)
    (h : ∀ l ∈ a.support, NonperipheralClass n k → NonperipheralClass n l → k = l) :
    minIntersections n k a = 0 := by
  have z : CompatibleClasses n (Finsupp.single k 1 + a) :=
    (t.compatibleClasses 1).add g fun i hi => by
      have e := Finset.mem_singleton.mp (Finsupp.support_single_subset hi)
      subst i; exact h
  simpa only [intersectionNumber_single, one_mul] using z.zero_intersectionNumber br

lemma minIntersections_zero_peripheral (br : OneToThree n) (i : Option (Fin n))
    (g : CompatibleClasses n a) :
    minIntersections n (boundaryClass i) a = 0 :=
  minIntersections_zero_of br (peripheral_essentialClass br i) g
    (fun _ _ h => (h.notPeripheral i rfl).elim)

lemma intersectionNumber_eq (br : OneToThree n)
    (fa : CompatibleClasses n a) (g : CompatibleClasses n b)
    (hk : k ∈ a.support) (h : NonperipheralClass n k) :
    intersectionNumber n a b = a k * minIntersections n k b := by
  unfold intersectionNumber Finsupp.sum
  apply Finset.sum_eq_single_of_mem k hk
  intro l hl ne
  obtain ⟨i,rfl⟩ | t := (fa.essentialClass hl).cases
  · simp only [minIntersections_zero_peripheral br i g, mul_zero]
  · exact (ne (fa.uniq hl hk t h)).elim

lemma intersectionNumber_active (br : OneToThree n) (fa : CompatibleClasses n a)
    (g : CompatibleClasses n b)
    (pos : 0 < intersectionNumber n a b) :
    ∃ k ∈ a.support, NonperipheralClass n k ∧ 0 < minIntersections n k b := by
  have z := mt intersectionNumber_eq_zero.mpr pos.ne'
  push Not at z
  obtain ⟨k, hk, t⟩ := z
  obtain ⟨i,rfl⟩ | h := (fa.essentialClass hk).cases
  · exact (t (minIntersections_zero_peripheral br i g)).elim
  exact ⟨_, hk, h, Nat.pos_of_ne_zero t⟩

lemma minIntersections_nonperipheralPart (br : OneToThree n) (t : EssentialClass n k)
    (g : CompatibleClasses n a) :
    minIntersections n k (nonperipheralPart n a) = minIntersections n k a := by
  apply le_antisymm (minIntersections_mono br t g (nonperipheralPart_le n a))
  obtain ⟨B, γ, F, rfl, p, e, s, f, c⟩ :=
    AnnularChart.attain_any t br (g.mono (nonperipheralPart_le n a))
  let D := Icc (-1 : ℝ) 1
  obtain ⟨η, q, l, h⟩ := g.peripheralPart_avoid br
    (p.compact.union (B.compact (R := D) isCompact_Icc))
    (union_subset p.sub ((B.circleFamily_sub D).trans B.range_sub))
  have d := h.symm.mono_left subset_union_left
  have z : B.Straight (γ ∪ η) D F := by
    intro t ht θ
    have m := disjoint_left.mp h.symm (.inr ((B.circleFamily_iff (θ := θ)).mpr ht))
    exact (or_iff_left m).trans (s _ trivial θ)
  have y := z.minIntersections_le_essentialMulticurve (p.union q d)
    (r := 0) (Icc_mem_nhds (by norm_num) (by norm_num)) f
  rwa [p.toMulticurve.label_union q.toMulticurve d, e, l, nonperipheralPart_peripheralPart, c] at y

variable [BoundaryClassification]

lemma minIntersections_zero_iff (br : OneToThree n) (t : EssentialClass n k)
    (g : CompatibleClasses n a) :
    minIntersections n k a = 0 ↔ ∀ l ∈ a.support, NonperipheralClass n k → NonperipheralClass n l →
      k = l := by
  refine ⟨?_, minIntersections_zero_of br t g⟩
  intro z
  obtain ⟨B, γ, F, rfl, p, rfl, s, f, c⟩ := AnnularChart.attain_any t br g
  have empty : F = ∅ := (ncard_eq_zero f).mp (c.trans z)
  subst F
  have d : Disjoint (B.levelCircle 0) γ := by
    rw [disjoint_left]
    rintro _ ⟨θ, rfl⟩
    exact (s _ trivial θ).mp
  have u := ((B.multicurve_levelCircle 0).union p.toMulticurve d).compatibleClasses br
  rw [(B.multicurve_levelCircle 0).label_union p.toMulticurve d, B.label_levelCircle t] at u
  intro l hl
  exact u.uniq (in_support_add.mpr (.inl (by simp)))
    (in_support_add.mpr (.inr hl))

lemma intersectionNumber_zero_iff (br : OneToThree n) (ga : CompatibleClasses n a)
    (gb : CompatibleClasses n b) :
    intersectionNumber n a b = 0 ↔ CompatibleClasses n (a+b) :=
  ⟨fun z => ga.add gb (fun k hk =>
    (minIntersections_zero_iff br (ga.essentialClass hk) gb).mp (intersectionNumber_eq_zero.mp z k hk)),
    fun g => g.zero_intersectionNumber br⟩

lemma EssentialCurve.meets_nonperipheralPart {c} (r : EssentialCurve n c)
    (br : OneToThree n) (g : CompatibleClasses n a)
    (pos : 0 < minIntersections n (isotopyClass n c) a)
    (p : EssentialMulticurve n γ) (e : label n γ = nonperipheralPart n a)
    {d} (hd : d ∈ components γ) :
    (c ∩ d).Nonempty := by
  have q := p.essentialCurve hd
  have sd := p.support_of hd
  rw [e, in_nonperipheralPart] at sd
  by_contra m
  have dis : Disjoint c d := disjoint_left.mpr (fun _ x y => m ⟨_, x, y⟩)
  have z := r.minIntersections_zero q.essentialMulticurve.toMulticurve dis
  apply pos.ne'
  refine minIntersections_zero_of br r.essentialClass g ?_
  intro l hl h k
  rw [g.uniq hl sd.1 k sd.2]
  exact (minIntersections_zero_iff br r.essentialClass
      (q.essentialMulticurve.toMulticurve.compatibleClasses br)).mp z _
    (by simp [q.label_eq]) h sd.2

end

end OAI.Geometry.Manifold.PlanarMulticurve
