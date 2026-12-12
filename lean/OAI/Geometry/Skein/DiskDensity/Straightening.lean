import OAI.Geometry.Skein.DiskDensity.Isotopy

/-!
A smooth change of height straightens the family near finitely many transverse cuts.
-/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder

open _root_.CategoryTheory TransverseSlice

variable {ι : Type} {hue : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
  {P Q : Topology.Prism}
  {D : Type} {X : D → Manifold.Collars.OrientedManifold 2}
  {e : P → Cylinder.Boundary hue Y} {p : P} {t : ℝ} {K U : Set ℝ}
  {s : Slots hue ι} {a : Layout P X Y}

structure Smoothing (J : Finset ℝ) (ε : ℝ) where
  level : ℝ → ℝ → ℝ
  smoothAt : ∀ z, SmoothAt (straightR.prod straightR) straightR (uncurry level) z
  start : level 0 = id
  flatten : ∀ j ∈ J, ∀ᶠ x in 𝓝 j, level 1 x = j
  moves (p : Topology.Prism.interval) (x) :
    (level p.val =ᶠ[𝓝 x] id) ∨ ∃ j ∈ J, x ∈ strip j ε ∧ level p.val x ∈ strip j ε
  displacementBound (p : Topology.Prism.interval) (x) : level p.val x ∈ strip x ε
  side (p : Topology.Prism.interval) (x j) (hj : j ∈ J) :
    (x ≤ j → level p.val x ≤ j) ∧ (j ≤ x → j ≤ level p.val x)

private lemma spot_bump (δ : ℝ) (hδ : 0 < δ) (j : ℝ) :
    ∃ b : ℝ → ℝ, (∀ x, SmoothAt straightR straightR b x) ∧
      (∀ x, b x ∈ Icc 0 1) ∧
      (∀ x ∉ strip j δ, ∀ᶠ t in 𝓝 x, b t = 0) ∧
      (∀ᶠ t in 𝓝 j, b t = 1) := by

  obtain ⟨b, h, v, b₀, b₁⟩ :=
    bump straightR (s := (strip j δ)ᶜ) (t := {j}) Metric.isOpen_ball.isClosed_compl
      isClosed_singleton (disjoint_right.mpr (by
        rintro _ rfl n; exact n (strip_self hδ)))
  exact ⟨b, h, v, eventually_nhdsSet_iff_forall.mp b₀,
    eventually_nhdsSet_iff_forall.mp b₁ _ rfl⟩

lemma Smoothing.exists (J : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (Smoothing J ε) := by

  have h : ∀ᶠ δ in widths, ∀ i ∈ J, ∀ j ∈ J, i ≠ j → δ + δ < dist i j := by
    refine width_double (G := fun t => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → t < dist i j)
       ((eventually_all_finite J.finite_toSet).mpr fun i _ =>
      (eventually_all_finite J.finite_toSet).mpr fun j _ => ?_)
    by_cases h : i = j
    · exact .of_forall fun _ ne => (ne h).elim
    exact (widths_small (dist_pos.mpr h)).mono fun _ ht _ => ht
  obtain ⟨δ, hδ, dε, sep⟩ := widths_exists ((width_double (widths_small hε)).and h)
  have dε' : δ ≤ ε := by linarith
  choose b bs bound off top using spot_bump δ hδ

  let d (x : ℝ) := ∑ j ∈ J, b j x * (j - x)
  let level (u x : ℝ) := x + u * d x

  have ds (x) : SmoothAt straightR straightR d x := by
    suffices H : ∀ K : Finset ℝ, SmoothAt straightR straightR
        (fun x => ∑ j ∈ K, b j x * (j - x)) x from H J
    intro K
    induction K using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact smoothAt_const _
    | insert i K hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((bs i x).mul ((smoothAt_const (B := straightR) i).sub smoothAt_id)).add ih
  have formula (i) (hi : i ∈ J) (x) (hx : x ∈ strip i δ) (u) :
      level u x = x + (u * b i x) * (i - x) := by
    unfold level d
    rw [Finset.sum_eq_single_of_mem i hi, mul_assoc]
    intro j hj ne
    have jo : x ∉ strip j δ := by
      intro h
      exact (sep j hj i hi ne).not_ge
        ((dist_triangle j x i).trans (add_le_add
          (dist_comm x j ▸ (Metric.mem_ball.mp h).le)
          (Metric.mem_ball.mp hx).le))
    rw [(off j x jo).self_of_nhds, zero_mul]

  have motion (p : Topology.Prism.interval) (x) :
      level p.val =ᶠ[𝓝 x] id ∨
        ∃ i ∈ J, x ∈ strip i δ ∧ level p.val x ∈ strip i δ ∧
          (x ≤ i → level p.val x ≤ i) ∧ (i ≤ x → i ≤ level p.val x) := by
    by_cases hn : ∃ i ∈ J, x ∈ strip i δ

    · obtain ⟨i, hi, hx⟩ := hn
      right
      refine ⟨i, hi, hx, ?_⟩
      rw [formula i hi x hx]
      have hp : (p.val : ℝ) ∈ Icc 0 1 := p.prop
      have l := mul_nonneg hp.1 (bound i x).1
      have u := (mul_le_of_le_one_left (bound i x).1 hp.2).trans (bound i x).2
      generalize (p.val : ℝ) * b i x = q at *
      rw [strip, Metric.mem_ball, Real.dist_eq, abs_lt] at hx ⊢
      rcases le_total x i with e|e
      · have := mul_nonneg l (sub_nonneg.mpr e)
        have := mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr e)
        constructor
        · constructor <;> linarith
        exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      · have := mul_nonneg l (sub_nonneg.mpr e)
        have := mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr e)
        constructor
        · constructor <;> linarith
        exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · left
      filter_upwards [(eventually_all_finite J.finite_toSet).mpr
        (fun i hi => off i x (fun h => hn ⟨i, hi, h⟩))] with x hx
      unfold level d
      rw [Finset.sum_eq_zero, mul_zero, add_zero, id_eq]
      intro i hi; rw [hx i hi, zero_mul]

  refine ⟨⟨level, fun _ => smoothAt_snd.add (smoothAt_fst.mul
    (smoothAt_snd.comp_smoothMap (ds _))), by funext; simp [level], ?_, ?_, ?_, ?_⟩⟩
  · intro j hj
    filter_upwards [top j, Metric.ball_mem_nhds j hδ] with x hx dx
    rw [formula j hj x dx, hx]; ring
  · intro p x
    refine (motion p x).imp_right ?_
    rintro ⟨_, hi, hx, hy, _⟩
    exact ⟨_, hi, strip_mono dε' hx, strip_mono dε' hy⟩
  · intro p x
    rcases motion p x with k|⟨_,_,hx,hy,_⟩
    · rw [k.eq_of_nhds]; exact strip_self hε
    · exact strip_add dε.le (Metric.mem_ball_comm.mp hx) hy
  · intro p x j hj
    rcases motion p x with k|⟨i,hi,hx,hy,h⟩
    · rw [k.eq_of_nhds]; exact ⟨id, id⟩
    by_cases ne : i = j
    · exact ne ▸ h
    have s := sep i hi j hj ne
    rw [strip, Metric.mem_ball, Real.dist_eq, abs_lt] at hx hy
    rw [Real.dist_eq, lt_abs] at s
    rcases s with s|s <;> (constructor <;> intro <;> linarith)

variable {J : Finset ℝ} {ε : ℝ}

namespace Smoothing

variable (τ : Smoothing J ε)

lemma fix (p : Topology.Prism.interval) (j) (hj : j ∈ J) :
    τ.level p.val j = j :=
  le_antisymm ((τ.side p _ j hj).1 le_rfl) ((τ.side p _ j hj).2 le_rfl)

def verticalHomotopy : VerticalHomotopy Y :=
  fun p => Prod.map id (τ.level p.val)

lemma verticalHomotopy_zero : τ.verticalHomotopy (Y := Y) 0 = id := by
  change Prod.map id (τ.level 0) = _
  rw [τ.start]; rfl

lemma verticalHomotopy_displacementBound : DisplacementBound (τ.verticalHomotopy (Y := Y)) ε :=
  fun p z => τ.displacementBound p z.2

lemma smoothAt_level (u x : ℝ) : SmoothAt straightR straightR (τ.level u) x :=
  (τ.smoothAt (u, x)).slice

lemma locally {p : Topology.Prism.interval} {z : Y.X × ℝ}
    (h : τ.level p.val =ᶠ[𝓝 z.2] id) :
    τ.verticalHomotopy p =ᶠ[𝓝 z] id :=
  (continuous_snd.continuousAt.eventually h).mono fun _ hz => Prod.ext rfl hz

lemma straight_on_small_strips :
    ∀ᶠ δ in widths, ∀ j ∈ J, ∀ w : DiskDensity.Frame Y, DiskDensity.Straight
      (pullFrame (infiniteCylinder Y) (B := infiniteCylinder Y) (τ.verticalHomotopy 1) w)
        (strip j δ) := by
  refine (eventually_all_finite J.finite_toSet).mpr fun j hj => ?_
  obtain ⟨r, rp, k⟩ := Metric.eventually_nhds_iff.mp (τ.flatten j hj)
  filter_upwards [widths_small rp] with δ hδ w
  refine ⟨sliceW w j, fun x hx y => ?_⟩
  let i : Y.X → Y.X × ℝ := fun y => (y, j)
  have hi : SmoothAt Y.toOpenManifold (infiniteCylinder Y) i y :=
    smoothAt_id.pair (smoothAt_const _)
  have e : τ.verticalHomotopy 1 =ᶠ[𝓝 (y, x)] (i ∘ Prod.fst) := by
    filter_upwards [continuous_snd.continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds hx)] with z hz
    exact Prod.ext rfl (k ((Metric.mem_ball.mp hz).trans hδ))
  exact (pullFrame_germ w e).trans (smoothAt_fst.pullFrame_comp hi w).symm

end Smoothing

structure AdmitsSmoothing (f : DiskDensity.PlacementFamily s P e) (J : Finset ℝ) (ε : ℝ) :
    Prop where
  pos : 0 < ε
  bound : ∃ d : ℝ, d < 1 ∧ ∀ j ∈ J, ∀ x ∈ strip j ε, |x| ≤ d
  avoidsSlots (p : P) : ∀ j ∈ J, AvoidsSlots f p (strip j ε)
  transverse (p : P) : ∀ j ∈ J, ∀ t ∈ strip j ε, Transverse (f.frame p) t

namespace AdmitsSmoothing

variable {f : DiskDensity.PlacementFamily s P e}

lemma closer (h : AdmitsSmoothing f J ε) {g} (c : Closer f g) : AdmitsSmoothing g J ε where
  pos := h.pos
  bound := h.bound
  avoidsSlots p j hj := c.avoidsSlots (h.avoidsSlots p j hj)
  transverse p j hj t ht :=
    (h.transverse p j hj t ht).congr (c.same (h.avoidsSlots p j hj) t ht)

lemma verticalMap [Finite ι] (h : AdmitsSmoothing f J ε) (τ : Smoothing J ε) :
    ∃ g, Slides τ.verticalHomotopy f g := by
  have sm (z) : SmoothAt (straightR.prod (infiniteCylinder Y)) (infiniteCylinder Y)
      (uncurry (fun t => Prod.map id (τ.level t))) z :=
    smoothAt_snd.fst.pair ((smoothAt_fst.pair smoothAt_snd.snd).comp_smoothMap (τ.smoothAt _))
  have push : Pushes (f.pull (fst P)) (fun p => τ.verticalHomotopy (time P p)) := by
    refine ⟨fun _ _ => rfl, fun p x => (sm ((time P p).val, x)).slice,
      ?_, motion_pp sm (time P), fun p x hx => ?_⟩
    · obtain ⟨d, hd, k⟩ := h.bound
      refine ⟨_, hd, fun p z hz => ?_⟩
      rcases τ.moves (time P p) z.2 with e|⟨_,hj,t,_⟩
      · exact (τ.locally e).eq_of_nhds
      exact (hz.not_ge (k _ hj _ t)).elim
    rcases τ.moves (time P p) x.2 with e|⟨j,hj,_,t⟩

    · exact ((f.regularAt (fst P p) _).surjective hx).comp
        ((localDiffeoAt_id.congr (τ.locally (z := x) e).symm).bij.2)
    · have hg :
          TransverseSlice.Regular Y.toOpenManifold (f.frame (fst P p))
            (τ.verticalHomotopy (time P p) x) :=
        h.transverse _ _ hj _ t _
      exact hg.map_surj hx localDiffeoAt_id (τ.smoothAt_level _ _)
  refine push.transportsFrame (fun p => (f.op (fst P p)).placements)
    (fun i => (f.op_placePlotwiseRegular i).reindex (Topology.Prism.piecewiseLinear (fst P))) ?_
  intro p z i x
  change z = f.placement (fst P p) i x ↔ τ.verticalHomotopy (time P p) z = f.placement (fst P p) i x
  rcases τ.moves (time P p) z.2 with e|⟨_,hj,t,u⟩
  · rw [(τ.locally (z := z) e).eq_of_nhds, id_eq]
  have ex := h.avoidsSlots _ _ hj _ (f.placement_in (fst P p) i x)
  exact iff_of_false (fun e => ex (e ▸ t)) (fun e => ex (e ▸ u))

lemma shifted_transverse {τ : Smoothing J ε} {g} (h : AdmitsSmoothing f J ε)
    (move : Slides τ.verticalHomotopy f g) (p : cyl P) {j} (hj : j ∈ J) :
    Transverse (g.frame p) j := by
  intro y
  rw [move.frame]
  have hg :
      TransverseSlice.Regular Y.toOpenManifold (f.frame (fst P p)) (τ.verticalHomotopy (time P p)
          (y, j)) :=
    h.transverse _ _ hj _ (show τ.level (time P p).val j ∈ _ from by
      rw [τ.fix _ j hj]; exact strip_self h.pos) _
  exact hg.map localDiffeoAt_id (τ.smoothAt_level _ _)

lemma sliceFiniteIterates [Finite ι] (C : SlotContractions s) {τ : Smoothing J ε} {g}
    (h : AdmitsSmoothing f J ε) (move : Slides τ.verticalHomotopy f g)
      (hf : SliceFiniteIterates C f) :
    SliceFiniteIterates C g := by
  intro n p z
  have d := (move.toTransportsSlots.iterate C n).frame p
  rw [← PlacementFamily.pull_iterate] at d
  change (g.iterate C n).frame p = pullFrame (infiniteCylinder Y) (B := infiniteCylinder Y)
    (τ.verticalHomotopy (time P p)) ((f.iterate C n).frame (fst P p)) at d
  rcases τ.moves (time P p) z.2 with e|⟨_,hj,_,t⟩
  · rw [d]
    apply (hf n (fst P p) z).congr
    filter_upwards [(τ.locally (z := z) e).symm.eventually_nhds] with x ex
    exact (congrFun (pullFrame_id _) _).symm.trans (pullFrame_germ (A := infiniteCylinder Y)
        (B := infiniteCylinder Y)
      (x := x) (f' := τ.verticalHomotopy (time P p)) _ ex)
  · refine Regular.finite ?_ ((g.iterate C n).regularAt p z)
    rw [d]
    have hz : TransverseSlice.Regular Y.toOpenManifold ((f.iterate C n).frame (fst P p))
        (τ.verticalHomotopy (time P p) z) :=
      (h.closer (f.closer C n)).transverse _ _ hj _ t _
    exact hz.map localDiffeoAt_id (τ.smoothAt_level ..)

end AdmitsSmoothing

lemma compact_transverse [Finite ι] {f : DiskDensity.PlacementFamily s P e} {j : ℝ}
    (h : ∀ p, Transverse (f.frame p) j) :
    ∀ᶠ ε in widths, ∀ p t, t ∈ strip j ε → Transverse (f.frame p) t := by

  have near : ∀ᶠ t in 𝓝 j, ∀ p ∈ (univ : Set P), Transverse (f.frame p) t :=
    (compact_prism P).eventually_forall_of_forall_eventually fun p _ =>
      (continuous_swap.tendsto (j, p)).eventually (f.transverse_near (z := (p, j)) (h p))
  obtain ⟨r, rp, k⟩ := Metric.eventually_nhds_iff.mp near
  filter_upwards [widths_small rp] with ε hε p _ ht
  exact k ((Metric.mem_ball.mp ht).trans hε) p trivial

lemma admitsSmoothing_of_admits [Finite ι] {f : DiskDensity.PlacementFamily s P e}
    (h : ∀ j ∈ J, ∃ a : Layout P X Y, Admits a f ∧ j ∈ a.pins) :
    ∀ᶠ ε in widths, AdmitsSmoothing f J ε := by
  have k : ∀ᶠ ε in widths, ∀ j ∈ J,
      (|j| < 1 - (ε + ε)) ∧
      (∀ p, AvoidsSlots f p (strip j ε)) ∧
      (∀ p t, t ∈ strip j ε → Transverse (f.frame p) t) := by
    refine (eventually_all_finite J.finite_toSet).mpr fun j hj => ?_
    obtain ⟨a, ⟨k, s⟩, hp⟩ := h j hj
    have ht : 0 < 1 - |j| := sub_pos.mpr (abs_lt.mpr (a.pin_middle hp))
    have tr := compact_transverse (fun p => k.transverse p j (a.gap_pin hp p))
    filter_upwards [width_double (widths_small ht), s, tr] with _ hx s t
    exact ⟨by linarith, fun _ => s _ _ (a.gap_pin hp _), t⟩

  filter_upwards [widths_pos, k] with ε hε k
  refine ⟨hε, ⟨1-ε, by linarith, fun j hj x hx => ?_⟩,
    fun p j hj => (k j hj).2.1 p,
    fun p j hj => (k j hj).2.2 p⟩
  rw [abs_le]
  rw [strip, Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  constructor <;> linarith [abs_lt.mp (k j hj).1]

lemma Slides.uniformlyCompatible_finish {f : DiskDensity.PlacementFamily s P e} {τ : Smoothing J ε}
    {g}
    (move : Slides τ.verticalHomotopy f g)
    (k : Admits (a.pull (fst P)) g) (sub : a.pins ⊆ J) :
    UniformlyCompatible a (g.pull (atTime P 1)) := by
  have u := k.pull (atTime P 1)
  rw [Layout.pull_comp,
    show atTime P 1 ≫ fst P = 𝟙 _ from rfl, Layout.pull_id] at u
  refine ⟨strictlyCompatible_of u.1.packs u.1.avoids ?_, u.2⟩
  filter_upwards [τ.straight_on_small_strips (Y := Y), u.1.straight] with _ crush st p t gap
  by_cases h : t ∈ a.pins
  · change DiskDensity.Straight (g.frame (atTime P 1 p)) _
    rw [move.frame]
    exact crush t (sub h) _
  exact st p t gap h

structure Straightens (f : DiskDensity.PlacementFamily s P e) (a : Layout P X Y)
    (g : Homotopy s P e) :
    Prop where
  admits : Admits (a.pull (fst P)) g
  finish : UniformlyCompatible a (g.pull (atTime P 1))
  keep : UniformlyCompatible a f → UniformlyCompatible (a.pull (fst P)) g

lemma eventually_straightens {f : DiskDensity.PlacementFamily s P e} (k : Admits a f)
    (sub : a.pins ⊆ J) :
    ∀ᶠ ε in widths, AdmitsSmoothing f J ε → ∀ (τ : Smoothing J ε) g,
      Slides τ.verticalHomotopy f g → Straightens f a g := by
  have keep : ∀ᶠ ε in widths, UniformlyCompatible a f →
      ∀ (τ : Smoothing J ε) g, Slides τ.verticalHomotopy f g → UniformlyCompatible (a.pull (fst P)) g := by
    by_cases h : UniformlyCompatible a f
    · exact (uniformlyCompatible_verticalMap h).mono fun _ k _ τ => k _
        τ.verticalHomotopy_displacementBound
    exact .of_forall fun _ m => (h m).elim
  filter_upwards [k.1.verticalMap k.2, keep] with ε sh keep h τ g move
  have adm : Admits (a.pull (fst P)) g :=
    sh _ (fst P) _ (fun p => τ.verticalHomotopy_displacementBound (time P p))
      (fun _ hj p z => (τ.side (time P p) z.2 _ (sub hj)).symm)
      _ move.toTransportsSlots (fun _ hj p => h.shifted_transverse move p (sub hj))
  exact ⟨adm, move.uniformlyCompatible_finish adm sub, fun hr => keep hr _ _ move⟩

variable {β : Type} [Finite β]

/-- Seams that need simultaneously straightening. -/
def seams (a : β → Layout P X Y) : Finset ℝ :=
  letI := Fintype.ofFinite β
  Finset.univ.biUnion fun i => (a i).pins

lemma mem_seams (a : β → Layout P X Y) (t) :
    t ∈ seams a ↔ ∃ i, t ∈ (a i).pins := by
  simp [seams]

theorem soften [Finite ι] (C : SlotContractions s) {f : DiskDensity.PlacementFamily s P e}
    (hf : SliceFiniteIterates C f)
    (a : β → Layout P X Y) (ha : ∀ i, Admits (a i) f) :
    ∀ᶠ ε in widths, ∀ τ : Smoothing (seams a) ε,
      ∃ g, Slides τ.verticalHomotopy f g ∧ SliceFiniteIterates C g ∧ ∀ i,
        Straightens f (a i) g := by
  have rdy := admitsSmoothing_of_admits (f := f) (J := seams a) (X := X) (fun j hj =>
    let ⟨i, h⟩ := (mem_seams a j).mp hj
    ⟨_, ha i, h⟩)
  filter_upwards [rdy, eventually_all.mpr (fun i =>
    eventually_straightens (ha i) (fun _ h => (mem_seams a _).mpr ⟨i, h⟩))]
    with ε r k τ

  obtain ⟨g, hg⟩ := r.verticalMap τ
  exact ⟨g, hg, r.sliceFiniteIterates C hg hf, fun i => k i r _ _ hg⟩

end

end OAI.Geometry.Skein.DiskDensity
