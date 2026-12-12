import OAI.Geometry.FramedLink.CrossingResolution
import OAI.Geometry.FramedLink.SmoothHomotopy

/-!
Generic homotopies control the double points of immersed loops. They give framed representatives of
loop classes and invariance under homotopy.
-/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

local instance sndCount {n m : ℕ} (A : OpenManifold n) (B : OpenManifold m)
    [SecondCountableTopology A.X] [SecondCountableTopology B.X] :
    SecondCountableTopology (A.prod B).X :=
  (inferInstance : SecondCountableTopology (A.X × B.X))

local instance : SecondCountableTopology R.X :=
  (inferInstance : SecondCountableTopology ℝ)

variable {A : Manifold.Collars.OrientedManifold 1} {M : Manifold.Collars.OrientedManifold 3}

def CoveredByCharts (A : Manifold.Collars.OrientedManifold 1) : Prop :=
  ∀ x : A.X, ∃ i : ℝ → A.X, (∀ r, LocalDiffeoAt R A.toOpenManifold i r) ∧ x ∈ range i

lemma CoveredByCircles.coveredByCharts (r : CoveredByCircles A) : CoveredByCharts A := by
  intro x
  obtain ⟨i, h, _, z, _⟩ := r.exists_oriented_chart (univ_mem (f := 𝓝 x))
  exact ⟨i, fun t => (h.pointwise t).regular, 0, z⟩

lemma copies_coveredByCharts (ι : Type) [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι] :
    CoveredByCharts (copies ι line) := by
  rintro ⟨j, x⟩
  exact ⟨Prod.mk j, fun t => ((copies_enter line j).pointwise t).regular, x, rfl⟩

private lemma immersion_of_nonzero_velocity {k : ℕ} {N : OpenManifold k} {i : ℝ → A.X}
    {f : A.X → N.X}
    (h : LocalDiffeoAt R A.toOpenManifold i (0 : ℝ))
    (s : SmoothAt A.toOpenManifold N f (i 0))
    (v : derivAt R N (f ∘ i) 0 (1 : ℝ) ≠ 0) : ImmersionAt A.toOpenManifold N f (i 0) := by
  refine ⟨s, (injective_iff_map_eq_zero _).mpr ?_⟩
  rw [s.d_comp h.smoothAt] at v
  intro x hx
  obtain ⟨t, rfl⟩ := h.bij.2 x
  change ((derivAt _ _ _ _).comp _) t = _ at hx
  change ℝ at t
  rw [show t = (t : ℝ) • (1 : ℝ) from (mul_one _).symm] at hx
  erw [map_smul] at hx
  rw [smul_eq_zero] at hx
  rw [hx.resolve_right v, map_zero]

section Tests
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma eventually_immersed {k : ℕ} {N : OpenManifold k} (s : Set N.X) (g : E → N.X → M.X)
    (air : CoveredByCharts A) (r : ℝ → A.X → N.X)
    (sr : ∀ z, SmoothAt (R.prod A.toOpenManifold) N (uncurry r) z)
    (ir : ∀ t x, ImmersionAt A.toOpenManifold N (r t) x) :
    ∀ᶠ p in haarAE E, ∀ x, PerturbationAt N M.toOpenManifold s 3 g p →
      ∀ t, r t x ∈ s → ImmersionAt A.toOpenManifold M.toOpenManifold (g p ∘ r t) x := by
  apply haarAE_patch
  intro p x _
  obtain ⟨i, h, a, rfl⟩ := air x
  have m : range i ∈ 𝓝 (i a) :=
    (h a).lift (.of_forall (mem_range_self (f := i)))
  refine ⟨_, continuous_snd.continuousAt m, ?_⟩
  let arc (z : (ℝ × ℝ) × ℝ) := r z.1.1 (i (z.1.2 + z.2))
  filter_upwards [haarAE_varyDerivative N M.toOpenManifold (R.prod R) s 3 (by decide) g arc] with q
    k
  intro y hy ruf t ht
  obtain ⟨u, rfl⟩ := hy
  let j (b : ℝ) := i (u+b)
  have pos : LocalDiffeoAt R R (fun b : ℝ => u+b) (0 : ℝ) :=
    ((Manifold.Orientation.positive_real (contDiff_const.add contDiff_id)
      (fun b => by simp)).pointwise _).regular
  have hj : LocalDiffeoAt R A.toOpenManifold j (0 : ℝ) := (h _).comp pos
  rw [show i u = j 0 by simp [j]] at ht ⊢
  have sc := (ruf.smoothAt _ ht).slice
  refine immersion_of_nonzero_velocity hj (sc.comp (ir t _).smoothAt) ?_
  have v := smoothAt_id (A := (R.prod R).prod R) (x := ((t, u), 0))
  have a := (v.fst.fst.pair ((v.fst.snd.add v.snd).comp_smoothMap
    (h _).smoothAt)).comp_smoothMap (sr _)
  have hrt : ImmersionAt R N (r t ∘ j) (0 : ℝ) := (ir t _).comp hj.immersionAt
  change SmoothAt _ _ (g q) ((r t ∘ j) 0) at sc
  rw [Function.comp_assoc, SmoothAt.d_comp (f := r t ∘ j) (A := R) (x := 0) sc hrt.smoothAt]
  refine k ruf (t, u) ht a ?_
  exact fun hz => (one_ne_zero (α := ℝ)) (hrt.inj (hz.trans (map_zero _).symm))

lemma no_second {X Y : Type} (f : X → Y)
    (h : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      f a = f c → f b ≠ f d) {x y} (eq : f x = f y) (ne : x ≠ y) :
    UniqueDoublePoint f x y := by
  refine ⟨eq, ne, ?_⟩
  have k (u v) (e : f u = f v) (n : u ≠ v) : u = x ∨ u = y := by
    by_contra! both
    by_cases z : x = v
    · subst v
      exact h y u x x both.2.symm ne.symm ne.symm n n eq.symm e
    exact h x u y v both.1.symm ne z both.2 n eq e
  intro a b e n
  rcases k a b e n with h|h <;>
    rcases k b a e.symm n.symm with j|j <;> grind

def GenericAt (A : Manifold.Collars.OrientedManifold 1) (M : Manifold.Collars.OrientedManifold 3)
    (J : ℝ → A.X → M.X) (t : ℝ) : Prop :=
  ImmersionFamily R A M J t ∧ (¬ Injective (J t) → ∃ x y, TransverseCrossing A M J t x y)

lemma usual_genericAt (s : Set (ℝ × A.X)) (g : E → ℝ × A.X → M.X)
    (air : CoveredByCharts A) :
    ∀ᶠ p in haarAE E, PerturbationAt (R.prod A.toOpenManifold) M.toOpenManifold s 3 g p →
      ∀ t, (∀ x, (t, x) ∈ s) → GenericAt A M (curry (g p)) t := by
  classical
  let N := R.prod A.toOpenManifold
  let D := A.toOpenManifold.prod A.toOpenManifold
  let Q := R.prod (D.prod D)
  have im (t : ℝ) (x) : ImmersionAt A.toOpenManifold N (Prod.mk t) x :=
    ImmersionAt.of_comp (C := A.toOpenManifold) (g := Prod.snd) localDiffeoAt_id.immersionAt
      ((smoothAt_const _).pair smoothAt_id) smoothAt_snd
  filter_upwards [
    eventually_immersed (N := N) s g air (@Prod.mk ℝ A.X) (fun _ => smoothAt_id) im,
    haarAE_pair N M.toOpenManifold (doublePointDomain A) s 3 (by decide) g
      (fun z => (z.1, z.2.1)) (fun z => (z.1, z.2.2)),
    haarAE_two N M.toOpenManifold Q s 3 (by decide) g
      (fun z => (z.1, z.2.1.1)) (fun z => (z.1, z.2.1.2))
      (fun z => (z.1, z.2.2.1)) (fun z => (z.1, z.2.2.2))] with p kick pair two
  intro r t active
  have v := fun x => r.smoothAt _ (active x)
  have film : ImmersionFamily R A M (curry (g p)) t :=
    ⟨fun x => (v x).slice, fun x => kick x r t (active x)⟩
  refine ⟨film, ?_⟩
  intro bad
  unfold Injective at bad
  push Not at bad
  obtain ⟨x, y, eq, ne⟩ := bad
  refine ⟨x, y, film, no_second _ ?_ eq ne, ?_⟩
  · intro a b c d ab ac ad bc bd
    have z := smoothAt_id (A := Q) (x := (t, (a, b), c, d))
    have diff {x y : A.X} (n : x ≠ y) : (t, x) ≠ (t, y) :=
      fun h => n (congrArg Prod.snd h)
    exact two r (t, (a, b), c, d) (active a) (active b)
      Finset.card_le_three (by simp; exact ⟨diff ab, diff ac, diff ad⟩)
      Finset.card_le_three (by simp; exact ⟨diff ab.symm, diff bc, diff bd⟩)
      (z.fst.pair z.snd.fst.fst) (z.fst.pair z.snd.fst.snd)
      (z.fst.pair z.snd.snd.fst) (z.fst.pair z.snd.snd.snd) (v c) (v d)
  · have z := smoothAt_id (A := doublePointDomain A) (x := (t, x, y))
    exact pair r (t, x, y) (active x) (fun h => ne (congrArg Prod.snd h))
      (z.fst.pair z.snd.fst) (z.fst.pair z.snd.snd) (v y) eq

end Tests

section Movie
variable [CompactSpace A.X]
variable {p : CrossingModel} {Z : Type*} {I : Frame M.toOpenManifold → Z}

lemma InvarianceLaws.follow (te : InvarianceLaws M univ p I) (r : CoveredByCircles A)
    {f g : A.X → M.X} (gf : InjectiveImmersion A M f) (gg : InjectiveImmersion A M g)
    {J : ℝ × A.X → M.X}
    (s : ∀ z, SmoothAt (R.prod A.toOpenManifold) M.toOpenManifold J z)
    (l : ∀ x, J (0, x) = f x) (b : ∀ x, J (1, x) = g x) :
    value I A f = value I A g := by
  have : T2Space (R.prod A.toOpenManifold).X :=
    (inferInstance : T2Space (ℝ × A.X))
  let w := (Ioo (0 : ℝ) 1) ×ˢ @univ A.X
  have k : IsCompact (closure w) :=
    (compact_seg.prod isCompact_univ).closure_of_subset
      (prod_mono Ioo_subset_Icc_self (subset_refl _))
  obtain ⟨m, j, h⟩ := exists_perturbation (R.prod A.toOpenManifold) M.toOpenManifold
    (s := w) (show IsOpen w from isOpen_Ioo.prod isOpen_univ) k (fun x _ => s x) 3
  obtain ⟨a, e, u, reg⟩ := ((haarAE_frequently
    (usual_genericAt w j r.coveredByCharts) 0).and_eventually (h.perturbation.and h.smoothAt)).exists
  let K : ℝ → A.X → M.X := curry (j a)
  have lhs : K 0 = f := funext fun x =>
    (h.fixed _ _ (fun y => lt_irrefl _ y.1.1)).trans (l x)
  have rhs : K 1 = g := funext fun x =>
    (h.fixed _ _ (fun y => lt_irrefl _ y.1.2)).trans (b x)
  rw [← lhs] at gf ⊢
  rw [← rhs] at gg ⊢
  have easy (t) (gig : InjectiveImmersion A M (K t)) : GenericAt A M K t :=
    ⟨⟨fun _ => (reg _ (s _)).slice, gig.imm⟩,
      fun n => (n gig.inj).elim⟩
  have all (t) (st : t ∈ seg) : GenericAt A M K t := by
    rcases st.1.eq_or_lt with he|lo
    · exact he ▸ easy 0 gf
    rcases st.2.eq_or_lt with he|up
    · exact he.symm ▸ easy 1 gg
    exact e u t (fun _ => ⟨⟨lo, up⟩, trivial⟩)
  exact te.constant_along_family r (s := seg) isPreconnected_Icc
    (fun t st => (all t st).1) (fun t st => (all t st).2)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ gf.inj gg.inj

end Movie

theorem InvarianceLaws.invariant {U : Set M.X} {p : CrossingModel} {Z : Type*}
    {I : Frame M.toOpenManifold → Z} (t : InvarianceLaws M U p I)
    (o : IsOpen U) (d : Dense U) {l : List (BasedLoopClass M.X)} {w v}
    (tw : RepresentsLink M w l) (tv : RepresentsLink M v l) : I w = I v := by
  let A := circles (Fin l.length)
  have := circles_compact (Fin l.length)
  have r := circles_coveredByCircles (Fin l.length)
  have te := t.extend_of_open_dense o d
  obtain ⟨f, _, cf, b⟩ := tw.exists_tubularFraming
  obtain ⟨g, _, cg, c⟩ := tv.exists_tubularFraming
  have enter (i : Fin l.length) (x) :
      LocalDiffeoAt smoothCircle A.toOpenManifold (Prod.mk i) x := ((copies_enter orientedCircle i).pointwise x).regular
  have each (i : Fin l.length) := exists_smooth_homotopy (M := M)
    (f := f ∘ Prod.mk i) (g := g ∘ Prod.mk i)
    (fun x => (enter i x).smoothAt.comp_smoothMap (cf.injectiveImmersion.imm _).smoothAt)
    (fun x => (enter i x).smoothAt.comp_smoothMap (cg.injectiveImmersion.imm _).smoothAt)
    ((b i).choose_spec.trans (c i).choose_spec.symm)
  choose J s a b' using each
  rw [← te.read r cf, ← te.read r cg]
  refine te.follow r cf.injectiveImmersion cg.injectiveImmersion
    (J := fun z => J z.2.1 (z.1, z.2.2)) ?_
    (fun x => a x.1 x.2) (fun x => b' x.1 x.2)
  rintro ⟨t, i, x⟩
  apply smooth_factor ((localDiffeoAt_id (A := R) (x := t)).prod (enter i x))
  exact s i (t, x)

open scoped unitInterval

/-- Relative smooth perturbation of arcs to embeddings. -/
lemma exists_supported_homotopy (air : CoveredByCharts A) {K s : Set A.X} (k : IsCompact K)
    (o : IsOpen s) (sub : closure s ⊆ K)
    (f : A.X → M.X) (sf : ∀ x ∈ K, SmoothAt A.toOpenManifold M.toOpenManifold f x)
    (reg : ∀ x ∈ K \ s, ImmersionAt A.toOpenManifold M.toOpenManifold f x)
    (inj : InjOn f (K \ s))
    {U : Set M.X} (ou : IsOpen U) (into : MapsTo f (closure s) U) :
    ∃ (d : A.X → M.X) (H : I × A.X → M.X),
      InjOn d K ∧
      (∀ x ∈ K, ImmersionAt A.toOpenManifold M.toOpenManifold d x) ∧
      MapsTo d (closure s) U ∧
      ContinuousOn H (univ ×ˢ K) ∧
      (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = d x) ∧
      ∀ t x, x ∉ s → H (t, x) = f x := by
  have cl := k.of_isClosed_subset isClosed_closure sub
  obtain ⟨m, g, h⟩ := exists_perturbation A.toOpenManifold M.toOpenManifold o cl
    (fun x hx => sf x (sub hx)) 3
  obtain ⟨δ, pos, smooth⟩ := (Metric.mem_nhds_iff (x := (0 : Skein.Euclidean m))).mp h.smoothAt
  have smooth0 (x) (hx : x ∈ K) :=
    smooth (Metric.mem_ball_self pos) x (sf x hx)
  have keepU : ∀ᶠ p in 𝓝 0, ∀ x ∈ closure s, g p x ∈ U :=
    cl.eventually_forall_of_forall_eventually fun x hx =>
      (smooth0 x (sub hx)).continuous (ou.mem_nhds
        (show g 0 x ∈ U by rw [h.zero]; exact into hx))
  have keepImm : ∀ᶠ p in 𝓝 0, ∀ x ∈ K \ s,
      ImmersionAt A.toOpenManifold M.toOpenManifold (g p) x := by
    apply (k.diff o).eventually_forall_of_forall_eventually
    intro x hx
    have im0 : ImmersionAt A.toOpenManifold M.toOpenManifold (g 0) x := by
      rw [h.zero]; exact reg x hx
    exact (imm_over (smooth0 x hx.1) im0).near.mono fun _ => imm_slice
  have freq := haarAE_frequently
    ((eventually_immersed (N := A.toOpenManifold) s g air (fun _ => id)
      (fun _ => smoothAt_snd) (fun _ _ => localDiffeoAt_id.immersionAt)).and
    (haarAE_pair A.toOpenManifold M.toOpenManifold (A.toOpenManifold.prod A.toOpenManifold) s 3
      (by decide) g Prod.fst Prod.snd)) 0
  obtain ⟨p, ⟨kick, pair⟩, r, small, keep, ok⟩ :=
    (freq.and_eventually (h.perturbation.and ((eventually_mem_set.mpr
      (Metric.ball_mem_nhds 0 pos)).and (keepU.and keepImm)))).exists
  let q (z : I × A.X) := (z.1.val • p, z.2)
  refine ⟨g p, uncurry g ∘ q, ?_, ?_, keep, ?_,
    by simp [q,h.zero],by simp [q], fun t x hx => h.fixed _ _ hx⟩
  · have only {x y} (a : x ∈ s) (b : y ∈ K)
        (eq : g p x = g p y) : x = y := by
      by_contra ne
      have sur := pair r (x, y) a ne smoothAt_fst smoothAt_snd
        (smooth small y (sf y b)) eq
      suffices ∀ L :
          ModelSpace (A.toOpenManifold.prod A.toOpenManifold) →L[ℝ] ModelSpace M.toOpenManifold,
          ¬ Surjective L from this _ sur
      intro L sl
      have u := LinearMap.finrank_le_finrank_of_surjective
        (show Surjective L.toLinearMap from sl)
      rw [(A.toOpenManifold.prod A.toOpenManifold).atlas.dim, M.toOpenManifold.atlas.dim] at u
      omega
    intro x a y b eq
    by_cases u : x ∈ s
    · exact only u b eq
    by_cases v : y ∈ s
    · exact (only v a eq.symm).symm
    rw [h.fixed _ _ u, h.fixed _ _ v] at eq
    exact inj ⟨a, u⟩ ⟨b, v⟩ eq
  · intro x hx
    by_cases a : x ∈ s
    · exact kick x r 0 a
    exact ok x ⟨hx, a⟩
  · have c : Continuous q := by unfold q; fun_prop
    rintro ⟨t, x⟩ hx
    have k := (convex_ball _ _).smul_mem_of_zero_mem
      (Metric.mem_ball_self pos) small t.prop
    exact ((smooth k x (sf x hx.2)).continuous.comp (f := q) (x := (t, x))
      c.continuousAt).continuousWithinAt

theorem exists_framed_representative (d : BasedLoopClass M.X) : ∃ w, RepresentsLink M w [d] := by
  have := orientedCircle_compact
  have r : CoveredByCircles orientedCircle :=
    fun x => ⟨_, Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.circleOrientation, injective_id, x, rfl⟩
  obtain ⟨f, s, date⟩ := exists_smooth_loop (M := M) d.2
  obtain ⟨g, H, inj, im, _, c, b, z, _⟩ :=
    exists_supported_homotopy (M := M) r.coveredByCharts isCompact_univ
    isOpen_univ (subset_univ _) f (fun x _ => s x) (by simp)
    (by simp) isOpen_univ (fun _ _ => trivial)
  have gig : InjectiveImmersion orientedCircle M g := ⟨fun x => im x trivial, injOn_univ.mp inj⟩
  obtain ⟨_, band⟩ := gig.exists_tube
  have play := band.tubularFraming gig.inj
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (gig.imm x).continuous
  refine ⟨_, RepresentsLink.single gig.inj play.supp (play.framedComponent
        (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation))
    cg (Conjugate.symm ?_)⟩
  rw [univ_prod_univ, continuousOn_univ] at c
  refine RepresentsPath.independentOn c ?_ ?_
  · simp only [b]
    exact date
  · simp only [z]
    exact RepresentsPath.mk (circleLoop.map cg)

end

end OAI.Geometry.FramedLink
