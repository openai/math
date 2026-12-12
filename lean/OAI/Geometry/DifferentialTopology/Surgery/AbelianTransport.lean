import OAI.Geometry.DifferentialTopology.Surgery.ImmersedDisks
import OAI.Geometry.DifferentialTopology.Surgery.LocalMeridians

/-!
Analyze loop transport in the complement of two transverse sheets. Commutation of local meridians
permits reduction to abelian transport.
-/

/-! Transport along chords, locally stable. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

section
variable {Y : Type}
 [TopologicalSpace Y] [SmoothRetract Y]

variable {X : Type}[TopologicalSpace X][RegularSpace X] {K : Set X} {f : X→Y}

/-- Interpolation gives a homotopy between nearby maps. -/
lemma interpolation_near_map {I : Set ℝ} {U : Set Y}
    (i : IsCompact I)(k : IsCompact K)
    (c : ContinuousOn f K)(o : IsOpen U)(d : MapsTo f K U) :
    ∀ᶠg in compactOpenNhds K f, ∀t ∈ I, ∀x ∈ K,
        SmoothAt interpolationMap ((t, f x), g x) ∧ interpolate t (f x) (g x) ∈ U := by
 have r :=
   OAI.Topology.Compactness.eventually_forall_of_prod_nhdsWithin (i.prod k)
     (m := compactOpenNhds K f)
    (p := fun g z => SmoothAt interpolationMap ((z.1, f z.2), g z.2) ∧ interpolate z.1 (f z.2) (g z.2) ∈ U)
 refine (r ?_).mono fun g h t e x j => h (t, x) ⟨e, j⟩
 rintro ⟨t, x⟩ p
 rw[nhdsWithin_prod_eq]
 have T : Tendsto (fun z : (X→Y) × (ℝ×X) => ((z.2.1, f z.2.2), z.1 z.2.2))
    (compactOpenNhds K f ×ˢ 𝓝[I] t ×ˢ 𝓝[K] x) (𝓝 ((t, f x), f x)) :=
   ((tendsto_fst.comp tendsto_snd |>.mono_right nhdsWithin_le_nhds).prodMk_nhds
     ((c x p.2).tendsto.comp (tendsto_snd.comp tendsto_snd))).prodMk_nhds
      ((compactOpen_tendsto_eval k (c x p.2)).comp (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)))
 exact T.eventually ((interpolate_smoothAt _ _).eventually.and
    ((interpolate_smoothAt _ _).cont.eventually (o.eventually_mem (by rw[interpolationMap,interpolate_self];exact d p.2))))

/-- The corresponding continuous homotopy statement. -/
lemma interpolation_mapsTo {I : Set ℝ} {U : Set Y}
    (i : IsCompact I)(k : IsCompact K)
    (c : ContinuousOn f K)(o : IsOpen U)(d : MapsTo f K U) :
    ∀ᶠg in compactOpenNhds K f, ContinuousOn g K→
        ContinuousOn (interpolateMaps f g) (I×ˢK) ∧ MapsTo (interpolateMaps f g) (I×ˢK) U := by
 filter_upwards[interpolation_near_map i k c o d] with g a b
 refine ⟨?_, fun _ m => (a _ m.1 _ m.2).2⟩
 have h : ContinuousOn (fun z : ℝ×X => ((z.1, f z.2), g z.2)) (I×ˢK) := by
    fun_prop (disch := intro x p;exact p.2)
 exact fun x m =>
    ((a _ m.1 _ m.2).1.cont.comp_continuousWithinAt (f := fun z : ℝ×X => ((z.1, f z.2), g z.2)) (h x m))

end

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

variable {f : Time→X} {A B : Set X} {a b : Time}

lemma ChordCommutes.segmentCommutes (j : ChordCommutes U H f)
 (m : IsNormalPatch U A)(n : IsNormalPatch U B)
 (x : EndpointSegment A f 0 a)(y : EndpointSegment B f 1 b)
 (h : PathCharacter U H)(k : AdmissibleChord U f) :
 SegmentCommutes U A B H f a b := by
   obtain ⟨D, l, E, r, _, _, c, d, t⟩ := j
   have u {e : Time} : Tendsto f (𝓝[innerTimes] e) (𝓝 (f e)) :=
         (k.continuous.tendsto _).mono_left nhdsWithin_le_nhds
   obtain ⟨p, la, lc, ll⟩ := ((projectTangent_near k.continuous l).and
      ((projectTangent_near k.continuous (m.isOpen.mem_nhds x.start)).and
        (u.eventually (m.local_transport_subset h x.start k.start l)))).exists
   obtain ⟨q, ra, rc, rr⟩ := ((projectTangent_near k.continuous r).and
      ((projectTangent_near k.continuous (n.isOpen.mem_nhds y.start)).and
        (u.eventually (n.local_transport_subset h y.start k.finish r)))).exists
   exact SegmentCommutes.slide ⟨(t.slide k h c d la ra).toConjugateCommutes.of_transport_subset ll
       rr⟩ k h lc rc x y

lemma chordCommutes_iff
 (m : IsNormalPatch U A)(n : IsNormalPatch U B)
 (x : EndpointSegment A f 0 a)(y : EndpointSegment B f 1 b)
 (h : PathCharacter U H)(k : AdmissibleChord U f) :
  ChordCommutes U H f ↔ SegmentCommutes U A B H f a b :=
   ⟨fun t => t.segmentCommutes m n x y h k, fun t => ⟨_, m.isOpen.mem_nhds x.start, _,
         n.isOpen.mem_nhds y.start,
     _, _, x, y, t⟩⟩

omit [SmoothRetract X] in
lemma ConjugateCommutes.transfer_iff {x y s t : X} {d e g l : G}
 (h : PathCharacter U H)(m : A ⊆ U)(n : B ⊆ U)
 (i : d ∈ transportValues A H x s)(j : e ∈ transportValues B H y t)(v : d*l = g*e) :
   ConjugateCommutes A B H x y g ↔ ConjugateCommutes A B H s t l :=
 ⟨fun a => a.transfer h m n i j v, fun a => a.transfer h m n ((h.mono m).inv_mem i)
     ((h.mono n).inv_mem j)
     (by rw[inv_mul_eq_iff_eq_mul,←mul_assoc,v,mul_inv_cancel_right])⟩

omit [SmoothRetract X] in lemma segmentCommutes_def:SegmentCommutes U A B H f a b ↔
    ConjugateCommutes (U∩A) (U∩B) H (f a) (f b) (H (f∘subinterval a b)) := ⟨SegmentCommutes.toConjugateCommutes, fun t => ⟨t⟩⟩

omit [SmoothRetract X] in
lemma segmentCommutes_hom {r : Time→X} (h : PathCharacter U H)
 {g : Time×Time→X}
 (i : ContinuousInto g U)
 (l : ∀t, g (0, t) ∈ A)(u : ∀t, g (1, t) ∈ B)
 (c : ∀ t, g (t, 0) = f (subinterval a b t))
 (d : ∀ t, g (t, 1) = r (subinterval a b t)) :
    SegmentCommutes U A B H f a b ↔ SegmentCommutes U A B H r a b := by
 rw[segmentCommutes_def, segmentCommutes_def]
 have t₁ := (show ContinuousInto (fun t => g (0, t)) (U∩A) from
    ⟨i.continuous.comp (by fun_prop),fun t=>⟨i.mem _,l t⟩⟩).mem_transportSet (H:=H)
 have t₂ := (show ContinuousInto (fun t => g (1, t)) (U∩B) from
    ⟨i.continuous.comp (by fun_prop),fun t=>⟨i.mem _,u t⟩⟩).mem_transportSet (H:=H)
 rw[c, d, subinterval_l] at t₁
 rw[c, d, subinterval_r] at t₂
 exact ConjugateCommutes.transfer_iff h inter_subset_left inter_subset_left t₁ t₂ (by
  rw[show f∘subinterval a b = _ from (funext c).symm, show r∘subinterval a b =
      _ from (funext d).symm]
  exact (h.square i).symm)

def HasNormalPatch (U : Set X) (x : X) := ∃A, x ∈ A ∧ IsNormalPatch U A

lemma chordCommutes_near (k : AdmissibleChord U f) (o : IsOpen U)
 (x : HasNormalPatch U (f 0))(y : HasNormalPatch U (f 1)) :
 ∀ᶠg in compactOpenNhds univ f, AdmissibleChord U g→∀{G : Type}[Group G] (H : (Time→X)→G),
   PathCharacter U H→
    (ChordCommutes U H g ↔ ChordCommutes U H f) := by
 obtain ⟨A, i, n⟩ := x
 obtain ⟨B, j, m⟩ := y
 obtain ⟨a, l⟩ := (projectTangent_near k.continuous (n.isOpen.mem_nhds i)).exists
 obtain ⟨b, r⟩ := (projectTangent_near k.continuous (m.isOpen.mem_nhds j)).exists
 let hit {C : Set Time} (u : IsCompact C){V : Set X}(o : IsOpen V)(w : MapsTo f C V) :=
       (interpolation_mapsTo (show IsCompact timeInterval from isCompact_Icc)
             u k.continuous.continuousOn o w).filter_mono
            (compactOpenNhds_mono (subset_univ _) (fun _ _ => rfl))
 have d : MapsTo f (uIcc a b) U :=
   k.mapsTo_interior.mono (ordConnected_Ioo.uIcc_subset l.interior r.interior)
    Subset.rfl
 filter_upwards [hit isCompact_uIcc o d,
       hit isCompact_uIcc n.isOpen l.mapsTo, hit isCompact_uIcc m.isOpen r.mapsTo] with g p q s e Γ _ H h
 have u := p e.continuous.continuousOn
 have v := (q e.continuous.continuousOn).2
 have z := (s e.continuous.continuousOn).2
 have a' : EndpointSegment A g 0 a :=
   ⟨l.interior, fun t w => by simpa using v (x := (1, t)) ⟨one_mem_timeInterval, w⟩⟩
 have b' : EndpointSegment B g 1 b :=
   ⟨r.interior, fun t w => by simpa using z (x := (1, t)) ⟨one_mem_timeInterval, w⟩⟩
 have W :
     ContinuousInto (fun x : Time×Time => (x.2.val, subinterval a b x.1))
       (timeInterval×ˢuIcc a b) :=
      ⟨by fun_prop, fun x => ⟨x.2.prop, subinterval_in a b _⟩⟩
 rw[chordCommutes_iff n m l r h k, chordCommutes_iff n m a' b' h e, iff_comm]
 exact segmentCommutes_hom h (W.comp_right u.1 u.2) (fun t => v ⟨t.prop, by simp⟩)
    (fun t => z ⟨t.prop, by simp⟩) (by simp) (by simp)

structure RegularChord (U : Set X) (f : Time→X) : Prop extends AdmissibleChord U f where
 initial_patch : HasNormalPatch U (f 0)
 terminal_patch : HasNormalPatch U (f 1)

variable {S : Type}[TopologicalSpace S]

lemma chordCommutes_along {g : S→Time→X} {s : Set S}
 (h : PathCharacter U H)(o : IsOpen U)
 (k : IsPreconnected s) (c : ContinuousOn (uncurry g) (s×ˢuniv))
 (l : ∀u ∈ s, RegularChord U (g u)) {a b : S}(i : a ∈ s)(j : b ∈ s) :
 ChordCommutes U H (g a) ↔ ChordCommutes U H (g b) := by
 refine k.induction₂' (fun a b => ChordCommutes U H (g a) ↔ ChordCommutes U H (g b))
   ?_ (fun _ _ _ _ _ _ => Iff.trans) i j
 intro x w
 have t : Tendsto g (𝓝[s] x) (compactOpenNhds univ (g x)) := tendsto_compactOpenNhds (fun y z => by
    rw[←nhdsWithin_prod_eq]
    exact c (x, y) ⟨w, z⟩)
 filter_upwards [t.eventually (chordCommutes_near (l _ w).toAdmissibleChord o (l _ w).initial_patch
       (l _ w).terminal_patch),
     self_mem_nhdsWithin] with y u v
 exact ⟨(u (l _ v).toAdmissibleChord H h).symm, u (l _ v).toAdmissibleChord H h⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

structure AbelianTransport (U : Set X) (H : (Time→X)→G) : Prop where
 commute : ∀{x a b}, a ∈ transportValues U H x x → b ∈ transportValues U H x x →Commute a b

variable {S V : Set X}

lemma AbelianTransport.pullback {L : Set Y} {J : (Time→Y)→G} {f : X→Y}
  (m : AbelianTransport L J)(c : ContinuousOn f U)(d : MapsTo f U L) :
  AbelianTransport U (fun p => J (f∘p)) := ⟨fun a b => m.commute
      (transportValues_pullback_subset c d a) (transportValues_pullback_subset c d b)⟩

lemma AbelianTransport.belong {f : Time→X}
   (m : AbelianTransport (U∩S) H) (h : PathCharacter U H) (i : IsOpen S)
   (w : ∀t, f t ∈ S)(b : AdmissibleChord U f) : ChordCommutes U H f := by
 let a : Time := ⟨1/2, by norm_num⟩
 have d : a ∈ innerTimes := ⟨unitInterval.coe_pos.mp (by simp[a]), unitInterval.coe_lt_one.mp (by simp[a];norm_num)⟩
 refine ⟨_, i.mem_nhds (w _), _, i.mem_nhds (w _), a, a, ⟨d, fun z _ => w z⟩,
    ⟨d, fun z _ => w z⟩, ⟨⟨fun {_ _} p q => ?_⟩⟩⟩
 simp only[comp_def, subinterval_self, h.const _ (b.mapsTo_interior d), conj_one]
 exact m.commute p q

abbrev ComplexAxes := ℂ × ℂ

def complexAxesComplement :Set ComplexAxes := {z | z.1≠0∧z.2≠0}

variable {K : (Time→ComplexAxes)→G}

lemma abelianTransport_axesComplement (k : PathCharacter complexAxesComplement K) :
    AbelianTransport complexAxesComplement K := by
  constructor
  rintro x a b ⟨p, i, m, n, rfl⟩ ⟨q, j, r, s, rfl⟩
  have z : x ∈ complexAxesComplement := m ▸ i.mem 0
  let f : Time×Time→ComplexAxes := fun t => p t.1*x⁻¹*q t.2
  have cp := i.continuous
  have cq := j.continuous
  have u : ContinuousInto f complexAxesComplement := by
    constructor
    · unfold f;fun_prop
    exact fun _ => ⟨mul_ne_zero (mul_ne_zero (i.mem _).1 (inv_ne_zero z.1)) (j.mem _).1,
        mul_ne_zero (mul_ne_zero (i.mem _).2 (inv_ne_zero z.2)) (j.mem _).2⟩
  have d : x*x⁻¹ = (1 : ComplexAxes) := Prod.ext (mul_inv_cancel₀ z.1) (mul_inv_cancel₀ z.2)
  have e : x⁻¹*x = 1 := (mul_comm ..).trans d
  have v := k.square u
  simp only[f, m, n, r, s, d] at v
  simpa[mul_assoc, e, Commute, SemiconjBy] using! v

lemma AbelianTransport.recover {N : Set Y} {g : Y→X}
  {f : X→Y}(c : ContinuousOn f S)(u : MapsTo f S N)
  (e : EqOn (g∘f) id S)
  (h : AbelianTransport N (fun p => H (g∘p))) :
  AbelianTransport S H := by
  constructor
  rintro _ _ _ ⟨p, i, r, s, rfl⟩ ⟨q, j, l, m, rfl⟩
  have t := (h.pullback c u).commute (x := _)
     (show H (g∘(f∘p)) ∈ _ from ⟨_, i, r, s, rfl⟩)
     (show H (g∘(f∘q)) ∈ _ from ⟨_, j, l, m, rfl⟩)
  rw[show g∘(f∘p) = p from funext fun x => e (i.mem x), show g∘(f∘q) = q from funext fun x => e
      (j.mem x)] at t
  exact t

abbrev PlaneProduct := RealPlane×RealPlane

def realAxesComplement:Set PlaneProduct := {z|z.1≠0 ∧ z.2≠0}

variable {J : (Time→PlaneProduct)→G}

lemma realAxesComplement.abel (k : PathCharacter realAxesComplement J) :
    AbelianTransport realAxesComplement J := by
  let e := Complex.equivRealProdCLM
  let g : ComplexAxes→PlaneProduct := Prod.map e e
  let f : PlaneProduct→ComplexAxes := Prod.map e.symm e.symm
  have l := k.pullback (U := complexAxesComplement) (f := g)
    (show ContinuousOn g complexAxesComplement by exact Continuous.continuousOn (by unfold g;fun_prop))
    (fun x i => ⟨(e.map_ne_zero_iff).mpr i.1, e.map_ne_zero_iff.mpr i.2⟩)
  exact AbelianTransport.recover (N := complexAxesComplement) (g := g) (f := f) (Continuous.continuousOn (by unfold f;fun_prop))
   (fun x i => ⟨e.symm.map_ne_zero_iff.mpr i.1, e.symm.map_ne_zero_iff.mpr i.2⟩)
   (fun x _ => show g (f x) = x by simp [g, f, Prod.map]) (abelianTransport_axesComplement l)

/-- Radial retraction onto a box. -/
def clampRadius (r : ℝ) (x : PlaneProduct) := (r/max r ‖x‖) • x

lemma clampRadius_preserves_axesComplement {r : ℝ} (v : 0 < r) :
  Continuous (clampRadius r) ∧ (∀x, clampRadius r x ∈ closedBall 0 r) ∧
  EqOn (clampRadius r) id (closedBall 0 r) ∧ MapsTo (clampRadius r) realAxesComplement
    realAxesComplement := by
  have z (x : PlaneProduct) : 0 < max r ‖x‖ := lt_max_of_lt_left v
  refine ⟨by unfold clampRadius;fun_prop (disch := intro x;exact (z x).ne'), ?_, ?_, ?_⟩
  · intro x
    rw [mem_closedBall_zero_iff, clampRadius, norm_smul, Real.norm_of_nonneg (div_pos v (z x)).le,
       div_mul_eq_mul_div, div_le_iff₀ (z x)]
    gcongr;exact le_max_right ..
  · intro x i
    rw[clampRadius, max_eq_left (mem_closedBall_zero_iff.mp i), div_self v.ne', one_smul, id]
  exact fun x i =>
   ⟨smul_ne_zero (div_pos v (z x)).ne' i.1, smul_ne_zero (div_pos v (z x)).ne' i.2⟩

variable [SmoothRetract X]

theorem locally_abelian_of_crossing {x : X} {f : X→PlaneProduct}
 (h : PathCharacter U H)
 (n : RegularAt f x)(e : f x = 0)(l : ∀ᶠy in 𝓝 x, y ∈ U ↔ f y ∈ realAxesComplement) :
   ∃W, IsOpen W ∧ x ∈ W ∧ AbelianTransport (U∩W) H := by
  obtain ⟨g, i⟩ := n.smoothInverseAt
  obtain ⟨t, v, d⟩ := nhds_basis_closedBall.mem_iff.mp (show
   {z|SmoothAt g z ∧ (z∈realAxesComplement→g z∈U)}∈𝓝 (0:PlaneProduct) from by
    rw [←e]
    filter_upwards [i.smooth_inverse.eventually, i.smooth_inverse.cont.eventually
        (i.toSmoothLeftInverseAt.left_apply.symm ▸ l), i.right]
        with z m r s
    exact ⟨m,fun u=>r.mpr (by rwa[show f (g z)=z from s])⟩)
  obtain ⟨a, b, c, r⟩ := clampRadius_preserves_axesComplement v
  have j := realAxesComplement.abel (h.pullback
    (show ContinuousOn (g∘clampRadius t) realAxesComplement from fun y m =>
     ((d (b y)).1.cont.comp (a.continuousAt)).continuousWithinAt)
    fun y m => (d (b y)).2 (r m))
  have k:{z|SmoothAt f z∧(z∈U→f z∈realAxesComplement) ∧ g (clampRadius t (f z))=z}∈𝓝 x:=by
    filter_upwards[n.smoothAt.eventually, l, n.smoothAt.cont.eventually
     (show closedBall (0:PlaneProduct) t∈𝓝 (f x) by rw [e];exact closedBall_mem_nhds _ v),i.left] with y k l a b
    exact ⟨k, l.mp, by rw[c a]; exact b⟩
  obtain ⟨T, p, m, u⟩ := mem_nhds_iff.mp k
  refine ⟨T, m, u,
    AbelianTransport.recover (f := f) (N := realAxesComplement) (g := g∘clampRadius t)
      (fun z i => (p i.2).1.cont.continuousWithinAt) (fun z i => (p i.2).2.1 i.1)
       (fun z i => (p i.2).2.2) j⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

variable {x : X}

lemma locallyTrivial_along {S : Set X}
 (p : IsPreconnected S)(c : ∀x ∈ S, HasNormalPatch U x ∧ x ∉ U)
 (h : PathCharacter U H) (i : x ∈ S)(t : LocallyTrivial U H x) :
 ∀y ∈ S, LocallyTrivial U H y := by
   intro y j
   refine p.induction₂' (fun x y => LocallyTrivial U H x→LocallyTrivial U H y) ?_
     (fun _ _ _ _ _ _ X Y t => Y (X t)) i j t
   intro z e
   obtain ⟨⟨W, w, m⟩, r⟩ := c z e
   filter_upwards [(m.isOpen.eventually_mem w).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with a n b
   let a := (m.trivial_iff h w r).trans (m.trivial_iff h n (c a b).2).symm
   exact ⟨a.mp, a.mpr⟩

variable {V R : Set X}

lemma trivialOnLoops_of_meridians (h : PathCharacter U H) (s : ThinComplement U V R)
    (q : KillsLoops V V)
   (t : ∀x ∈ V\U, x ∈ R→ LocallyTrivial U H x) :
   TrivialOnLoops H U := by
 intro p i l
 refine mem_singleton_iff.mp (null_loop_transport_mem h s multiplicative_one ?_ i rfl l.symm
     (q.trivialTransport (i.mono s.subset) l.symm))
 intro f z n w
 obtain ⟨_, d⟩ := w.exists_normal
 have v := t _ ⟨n.2, d.outside_iff.self_of_nhds.2 d.zero⟩ n.1
 exact (v.eventually_meridian_eq_one w.smoothAt w.isolated).mono fun _ e _ _=>by simp[e]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

structure NormalWallPatch (U R W : Set X) : Prop where
   chart : IsNormalPatch U W
   subset : W ⊆ R
   nonempty : W.Nonempty

def CommutesAcrossWalls (U R B : Set X) (H : (Time→X)→G) :=
 ∀ {W V}, NormalWallPatch U R W→NormalWallPatch U B V→∀ {p : Time→X}, ContinuousInto p U→p 0 ∈
   W→p 1 ∈ V→
       ConjugateCommutes (U∩W) (U∩V) H (p 0) (p 1) (H p)

variable {R V W : Set X} {b : X}

/-- Regular sheets tested in a prescribed region. -/
structure CoveredComplement (U V R : Set X) : Prop extends ThinComplement U V R where
 exists_patch : ∀x ∈ V\U, x ∈ R→∃W, NormalWallPatch U R W ∧ x ∈ W

structure MeridiansIn (U R : Set X) (D : Set G) (H : (Time→X)→G) (b : X) : Prop where
 meridians : ∀{W}, NormalWallPatch U R W→∀{x t}, t ∈ transportValues U H b x→
    ∀q ∈ transportValues (U∩W) H x x, (t ◩ q) ∈ D

variable {D : Set G}

lemma CoveredComplement.of_wall
 (k : ThinComplement U V R)(r : IsOpen R)
 (a : ∀x ∈ V\U, x ∈ R→HasNormalPatch U x) : CoveredComplement U V R := by
  refine ⟨k, ?_⟩
  intro x i j
  obtain ⟨_, n, t⟩ := a x i j
  obtain ⟨_, s, w, d⟩ := t.shrink n i.2 (r.mem_nhds j)
  exact ⟨_, ⟨s, d, ⟨x, w⟩⟩, w⟩

lemma MeridiansIn.localCircuitValues (m : MeridiansIn U R D H b)
 (k : CoveredComplement U V R) :
 LocalCircuitValues (R∩V) U D H b := by
 intro f z j t
 obtain ⟨_, x⟩ := t.exists_normal
 have n : f z ∉ U := (x.outside_iff.self_of_nhds).mpr x.zero
 obtain ⟨W, a, v⟩ := k.exists_patch (f z) ⟨j.2, n⟩ j.1
 exact (squareLoop_in_exterior t.smoothAt (a.chart.isOpen.mem_nhds v) t.isolated).mono fun _ i _
   u =>
  m.meridians a u _ ⟨_, i, rfl, by simp[squareLoop_closed], rfl⟩

def centralizerSet (q:G):={a|Commute a q}

lemma multiplicative_centralizerSet (q : G) : Multiplicative (centralizerSet q) :=
  ⟨Commute.one_left _, fun u v => Commute.mul_left u v⟩

variable {B Z : Set X}

lemma CommutesAcrossWalls.transfers (l : CommutesAcrossWalls U R B H)
 {V : Set X}(d : NormalWallPatch U R W)(e : NormalWallPatch U B V)
 {g : G}{x y : X} (i : g ∈ transportValues U H x y)(p : x ∈ W)(q : y ∈ V) :
  ConjugateCommutes (U∩W) (U∩V) H x y g := by
 obtain ⟨t, j, rfl, rfl, rfl⟩ := i
 exact l d e j p q

lemma CommutesAcrossWalls.half (l : CommutesAcrossWalls U R B H) (h : PathCharacter U H)
   (d : NormalWallPatch U B V){y : X}{u v : G}(i : u ∈ transportValues U H b y)(j : v ∈
       transportValues (U∩V) H y y) :
   MeridiansIn U R (centralizerSet (u ◩ v)) H b := by
 constructor
 intro W a x t r g s
 have p:x∈W:= by obtain ⟨_,k,rfl,-⟩:=s;exact (k.mem _).2
 have q:y∈V:= by obtain ⟨_,k,rfl,-⟩:=j;exact (k.mem _).2
 have w := ((l.transfers a d (h.chain (h.inv_mem r) i) p q).commute s j).map (MulAut.conj t)
 rw[←conj_mul, mul_inv_cancel_left] at w
 exact w

theorem CommutesAcrossWalls.commute (l : CommutesAcrossWalls U R B H)
 (h : PathCharacter U H)(a : CoveredComplement U V R)(d : CoveredComplement U Z B)
 {p q : Time→X}(i : ContinuousInto p U)(j : ContinuousInto q U)
 (w : p 0 = p 1)(u : q 0 = q 1)(v : p 0 = q 0)
 (p' : TrivialTransport V p)(q' : TrivialTransport Z q) : Commute (H p) (H q) := by
  have m : MeridiansIn U B (centralizerSet (H p)) H (p 0) :=
    by
      constructor
      intro _ k _ t y r s
      apply Commute.symm
      exact null_loop_transport_mem h a.toThinComplement (multiplicative_centralizerSet (t ◩ r))
        ((l.half h k y s).localCircuitValues a) i rfl w.symm p'
  exact Commute.symm
    (null_loop_transport_mem h d.toThinComplement (multiplicative_centralizerSet _) (m.localCircuitValues d) j v.symm (u.symm.trans v.symm) q')

variable {T : Set (Time→X)}

def WallsCommute (U R B : Set X) (T : Set (Time→X)) : Prop :=
   ∀ {G : Type}[Group G](H : (Time→X)→G), PathCharacter U H→CommutesAcrossWalls U R B H→∀p ∈ T,
     H p = 1

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Realize abelian loop transport in an abelian target group. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X]
variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

def PathCharacter.loopSubgroup (h : PathCharacter U H) {x : X} (o : x ∈ U) : Subgroup G where
 carrier := transportValues U H x x
 one_mem' := h.one_mem o
 mul_mem' := h.chain
 inv_mem' := h.inv_mem

lemma exists_transport_choice {x : X} (w : IsPathConnected U) (o : x ∈ U) :
  ∃p : X→G, ∀y ∈ U, p y ∈ transportValues U H x y := by
  have q (y : X) : ∃g : G, y ∈ U→g ∈ transportValues U H x y := by
    by_cases n : y ∈ U
    · obtain ⟨r, v⟩ := w.joinedIn _ o _ n
      exact ⟨_, fun _ => ⟨_, ⟨r.continuous, v⟩, r.source, r.target, rfl⟩⟩
    exact ⟨1, fun z => (n z).elim⟩
  choose p n using q
  exact ⟨p, n⟩

def gaugeTransform (H : (Time→X)→G) (p : X→G) (f : Time→X) := p (f 0)*H f* (p (f 1))⁻¹

variable {p : X→G}

lemma PathCharacter.gaugeTransform (h : PathCharacter U H) :
    PathCharacter U (gaugeTransform H p) := by
 constructor
 · simp only [Surgery.gaugeTransform]
   intro x i
   rw[h.const x i, mul_one, mul_inv_cancel]
 intro f j
 unfold Surgery.gaugeTransform
 dsimp

 simp only[mul_assoc, inv_mul_cancel_left]
 rw [←mul_assoc (H _), h.square j, mul_assoc]

variable {S : Subgroup G}

lemma PathCharacter.restrict_group (h : PathCharacter U H)
  (m : ∀ {f}, ContinuousInto f U→H f ∈ S) :
  ∃J : (Time→X)→S, PathCharacter U J ∧ ∀ {f}, ContinuousInto f U→ (J f : G) = H f := by
  classical
  let J(f) : S := if t : H f ∈ S then ⟨H f, t⟩ else 1
  have n {f}(i:ContinuousInto f U):(J f:G)=H f:=by simp [J,m i]
  refine ⟨J, ⟨?_, ?_⟩, fun i => n i⟩
  · exact fun _ i => Subtype.ext ((n (.const i)).trans (h.const _ i))
  intro p q
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul]
  convert h.square q using 1

  all_goals
    congr 1 <;> apply n
    <;> exact ⟨q.continuous.comp (by fun_prop), fun _ => q.mem _⟩

lemma AbelianTransport.exists_abelian_transport (a : IsPathConnected U)
  (h : PathCharacter U H) (w : AbelianTransport U H) :
 ∃D : Type, ∃_ : CommGroup D, ∃J : (Time→X)→D,
   PathCharacter U J ∧ ∀{f}, ContinuousInto f U → f 0 = f 1 → (J f = 1 ↔ H f = 1) := by
 obtain ⟨x, i⟩ := a.nonempty
 let S := h.loopSubgroup i
 let : CommGroup S := { (inferInstance : Group S) with
     mul_comm := fun n m => Subtype.ext ((w.commute n.2 m.2).eq)}
 obtain ⟨q, j⟩ := exists_transport_choice (H := H) a i
 obtain ⟨J, k, p⟩ := (h.gaugeTransform (p := q)).restrict_group (S := S) (fun {_} l =>
     h.chain (h.chain (j _ (l.mem _)) l.mem_transportSet) (h.inv_mem (j _ (l.mem _))))
 refine ⟨S, inferInstance, J, k, ?_⟩
 intro f l e
 rw[Subtype.ext_iff, p l]
 simp [gaugeTransform, e]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {I : Type} {A : Set I} {d : I→ChartMap} {U V : Set ComplexPlanePair}

def doublePoints (d : I→ChartMap) (A : Set I) : Set ComplexPlanePair :=
 {x|∃p∈indexedDisks A,∃q∈indexedDisks A,p≠q ∧ diskMap d p=x ∧ diskMap d q=x}

lemma eq_of_not_double {p q : I× ℂ} {x : ComplexPlanePair}
  (u : x ∉ doublePoints d A)(i : p ∈ indexedDisks A)(j : q ∈ indexedDisks A)
  (e : diskMap d p = x)(f : diskMap d q = x) : p = q :=
 not_not.mp fun h => u ⟨_, i, _, j, h, e, f⟩

lemma GenericDisks.finite_crossings {i j} (b : GenericDisks d A V) (a : i ∈ A) (h : j ∈ A)
    {S : Set ComplexPlanePair}
  (s : Disjoint (doublePoints d A ∩ Vᶜ) S)
  (u : IsClosed S) :
  {z∈closedUnitDisk×ˢclosedUnitDisk |
    (i,z.1) ≠ (j,z.2) ∧ coreDisk (d i) z.1 ∈ S ∧ coreDisk (d i) z.1=coreDisk (d j) z.2}.Finite:=by

 refine (OAI.Topology.Compactness.finite_of_locally_isolated
     (isCompact_closedUnitDisk.prod isCompact_closedUnitDisk)) ?_
 intro z m
 have t := b.immersionAt a m.1
 have r := b.immersionAt h m.2
 by_cases n : (i, z.1) = (j, z.2)
 · rcases z with ⟨x, y⟩; change (i, x) = (j, y) at n; obtain ⟨rfl, rfl⟩ := Prod.mk.inj n
   obtain ⟨_, w, k⟩ := t.inj
   exact Eventually.filter_mono nhdsWithin_le_nhds <| by
     filter_upwards[continuousAt_fst.preimage_mem_nhds w, continuousAt_snd.preimage_mem_nhds w]
         using fun _ u v l => (l.1 (congrArg _ (k u v l.2.2))).elim
 apply Eventually.filter_mono nhdsWithin_le_nhds
 by_cases v : coreDisk (d i) z.1 ∈ S
 · by_cases e : coreDisk (d i) z.1 = coreDisk (d j) z.2
   · have ic : (i, z.1) ∈ indexedDisks A := ⟨a, m.1⟩
     have jc : (j, z.2) ∈ indexedDisks A := ⟨h, m.2⟩
     have l := (b.ordinary ic jc n (not_not.mp fun ne =>
       disjoint_left.mp s ⟨⟨_, ic, _, jc, n, rfl, e.symm⟩, ne⟩ v) e).1
     exact (l.isolated (by simp)).mono fun _ k g => k g.2.2
   exact ((t.smoothAt.cont.comp continuousAt_fst).ne_iff_eventually_ne
      (r.smoothAt.cont.comp continuousAt_snd) |>.mp e).mono fun _ k g => (k g.2.2).elim
 exact ((t.smoothAt.cont.comp continuousAt_fst).eventually
    (u.isOpen_compl.mem_nhds v)).mono fun _ k g => (k g.2.1).elim

variable [Finite I]

lemma GenericDisks.finite_doublePoints (b : GenericDisks d A V) {S : Set ComplexPlanePair}
  (s : Disjoint (doublePoints d A ∩ Vᶜ) S)
  (u : IsClosed S) :
  (doublePoints d A ∩ S).Finite := by
 let bad (i j : ↥A):= {z∈closedUnitDisk×ˢclosedUnitDisk |
    (i.val, z.1) ≠ (j.val, z.2) ∧ coreDisk (d i) z.1 ∈ S ∧ coreDisk (d i) z.1 = coreDisk (d j) z.2}
 refine (finite_iUnion
   (fun i : ↥A => finite_iUnion (fun j : ↥A =>
     Set.Finite.image (s := bad i j) (coreDisk (d i) ∘ Prod.fst) (b.finite_crossings i.property j.property s u)))).subset ?_
 rintro _ ⟨⟨p, i, q, j, n, rfl, e⟩, k⟩
 exact mem_iUnion.mpr ⟨⟨_, i.1⟩, mem_iUnion.mpr ⟨⟨_, j.1⟩,
    ⟨(p.2, q.2), ⟨⟨i.2, j.2⟩, n, k, e.symm⟩, rfl⟩⟩⟩

lemma GenericDisks.locally_finite_doublePoints (b : GenericDisks d A V) {x} (q : V∈𝓝 x) :
    ∃T∈𝓝 x, (doublePoints d A∩T).Finite := by
 obtain ⟨T, i, u, s⟩ := exists_mem_nhds_isClosed_subset q
 exact ⟨T, i, b.finite_doublePoints (disjoint_left.mpr fun _ a c => a.2 (s c)) u⟩

lemma GenericDisks.isOpen_diff_doublePoints (b : GenericDisks d A V) (v : IsOpen V) :
 IsOpen (V \ doublePoints d A) := isOpen_iff_mem_nhds.mpr fun x i => by
 obtain ⟨T, j, u⟩ := b.locally_finite_doublePoints (v.mem_nhds i.1)
 exact inter_mem (v.mem_nhds i.1)
   (mem_of_superset (inter_mem j
      (u.isClosed.isOpen_compl.mem_nhds (mt And.left i.2))) fun _ p m => p.2 ⟨m, p.1⟩)

lemma GenericDisks.dim_doublePoints_zero (b : GenericDisks d A V) (v : IsOpen V) :
    SmoothDimLE 0 (V∩doublePoints d A) := by
 refine local_smoothDimLE ?_
 intro x i
 obtain ⟨T, j, l⟩ := b.locally_finite_doublePoints (v.mem_nhds i.1)
 refine ⟨_, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_, j, le_rfl⟩, ?_⟩
 exact (OAI.Geometry.DifferentialTopology.smoothDimLE_of_countable l.countable).subset
   (fun _ m => ⟨m.2.2, m.1⟩)

lemma GenericDisks.fiber {p : I× ℂ} (b : GenericDisks d A V) (i : p ∈ indexedDisks A)
  (l : diskMap d p ∉ doublePoints d A)
  {T}(m : T∈𝓝 p.2) :
 ∀ᶠx in 𝓝 (diskMap d p), x ∈ diskUnion d A→∃z ∈ T, coreDisk (d p.1) z = x := by
 classical
 obtain ⟨B, v, w, j⟩ := _root_.mem_nhds_iff.mp m
 let f k : Set ℂ := closedUnitDisk \ if k = p.1 then B else ∅
 have a(k : I) : IsCompact (f k) :=
    isCompact_closedUnitDisk.inter_right (IsOpen.isClosed_compl (by split <;> simp [w]))
 let out:=⋃k ∈ A, coreDisk (d k) '' f k
 have c : IsCompact out := (toFinite A).isCompact_biUnion fun k e =>
    (a k).image_of_continuousOn ((b.cont e).mono sdiff_subset)
 have r : diskMap d p ∈ outᶜ := by
    intro g
    obtain ⟨k, h, z, u, y⟩ := mem_iUnion₂.mp g
    have t := eq_of_not_double l i (q := (k, z)) ⟨h, u.1⟩ rfl y
    apply u.2
    subst p; simpa using j
 filter_upwards [c.isClosed.isOpen_compl.mem_nhds r] with x e
 rintro ⟨⟨k, z⟩, u, rfl⟩
 have r : z ∈ (if k = p.1 then B else ∅) :=
   not_not.mp fun t => e (mem_iUnion₂.mpr ⟨k, u.1, z, ⟨u.2, t⟩, rfl⟩)
 split at r
 · subst k; exact ⟨_, v r, rfl⟩
 exact r.elim

def complexPlaneCoords : ℂ ≃L[ℝ] RealPlane :=
 Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
     (by simp[RealPlane]))

def normalCoords : ComplexPlanePair→RealPlane := complexPlaneCoords ∘ Prod.snd

lemma normalCoords_surjectiveDeriv (w) : SurjectiveDeriv normalCoords w := by
 have h:SmoothAt complexPlaneCoords w.2:=by fun_prop
 refine SurjectiveDeriv.comp (SmoothAt.snd _) h ?_ ?_
 · intro u _; exact ⟨(0, u), by rw[d_snd, tangentProj_euclidean];rfl⟩
 intro u _
 exact ⟨_, Eq.trans (d_lin complexPlaneCoords.toContinuousLinearMap _ _)
     (complexPlaneCoords.apply_symm_apply u)⟩

lemma normalCoordinate_of_smoothInverseAt {c g : ComplexPlanePair→ComplexPlanePair} {z}
  (e : SmoothInverseAt c g (z, 0))
  (p : ∀ᶠw in 𝓝 (c (z, 0)), w ∉ U ↔ (g w).2 = 0) :
  NormalCoordinate U (normalCoords ∘ g) (c (z, 0)) := by
 have h := e.flip.regularAt
 have a:SmoothAt normalCoords (g (c (z,0))):=by unfold normalCoords; fun_prop
 refine ⟨h.smoothAt.compWith a, SurjectiveDeriv.comp h.smoothAt a h.surjectiveDeriv
     (normalCoords_surjectiveDeriv _),
    by simp[normalCoords,e.left_apply],?_⟩
 exact p.mono (by simp [normalCoords])

def diskComplement (d : I→ChartMap) (A : Set I) (V : Set ComplexPlanePair) := V\diskUnion d A

lemma GenericDisks.isOpen_complement (b : GenericDisks d A V) (v : IsOpen V) :
    IsOpen (diskComplement d A V) :=
  v.sdiff b.compact.isClosed

omit [Finite I] in
lemma mem_diskComplement {x} (u : x ∈ V) : x ∉ diskComplement d A V ↔ x ∈ diskUnion d A :=
  ⟨fun h => not_not.mp fun l => h ⟨u, l⟩, fun h a => a.2 h⟩

lemma GenericDisks.exists_normalCoords (b : GenericDisks d A V) (e : InteriorIn d A V)
    (v : IsOpen V)
 {x}(i : x ∈ V)(m : x ∈ diskUnion d A)(n : x ∉ doublePoints d A) : ∃μ,
   NormalCoordinate (diskComplement d A V) μ x := by
 obtain ⟨p, t, rfl⟩ := m
 obtain ⟨g, h⟩ := (b.regular _ t).smoothInverseAt
 refine ⟨_, normalCoordinate_of_smoothInverseAt h ?_⟩
 have r : closedUnitDisk∈𝓝 (g (diskMap d p)).1 := by
   change closedUnitDisk∈𝓝 (g (d _ _)).1; rw[h.left_apply]
   exact closedUnitDisk_nhds (e _ t i)
 filter_upwards [v.mem_nhds i, h.right,
    h.smooth_inverse.cont.fst.eventually r,
    b.fiber t n ((immersionAt_firstAxis _).smoothAt.cont.eventually h.left)] with y u a k f
 rw[mem_diskComplement u]

 constructor
 · intro w
   obtain ⟨z, b, j⟩ := f w
   rw [← j]
   change g (d _ (z, 0)) = (z, 0) at b
   unfold coreDisk; rw [b]
 intro l
 exact ⟨(p.1, (g y).1), ⟨t.1, k⟩, by change d p.1 ((g y).1, 0) = y;rw[←l];exact a⟩

def regularComplement (d : I→ChartMap) (A : Set I) (V P : Set ComplexPlanePair) :=
  (V \ doublePoints d A)\P

lemma GenericDisks.coveredComplement (b : GenericDisks d A V) (e : InteriorIn d A V) (v : IsOpen V)
  {P}(p : IsClosed P)(s : Disjoint P (diskUnion d A)) :
 CoveredComplement (diskComplement d A V) V (regularComplement d A V P) := by
 let clean := V \ diskComplement d A V
 have a(x)(i : x ∈ clean)(m : x ∈ regularComplement d A V P) :=
   b.exists_normalCoords e v i.1 ((mem_diskComplement i.1).mp i.2) m.1.2
 refine CoveredComplement.of_wall ⟨b.isOpen_complement v, v, sdiff_subset, a, 0,
     (b.dim_doublePoints_zero v).subset ?_, by simp⟩
    ((b.isOpen_diff_doublePoints v).sdiff p) ?_
 · intro x ⟨hx, n⟩
   exact ⟨hx.1, not_not.mp fun l => n ⟨⟨hx.1, l⟩, disjoint_right.mp s
         ((mem_diskComplement hx.1).mp hx.2)⟩⟩
 intro x t h
 obtain ⟨_, q⟩ := a x t h
 obtain ⟨_, _, _, _, l, w⟩ := q.exists_inverseChart (complexPlanePair_localDim x)
 exact ⟨_, l, w.isNormalPatch⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
