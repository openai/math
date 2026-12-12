import OAI.Geometry.Skein.FramedFamily.CompactIsotopies
import OAI.Geometry.Skein.FramedFamily.SmoothExtension

/-!
Local deformations close to the identity extend to diffeomorphisms with controlled support.
-/

/-!
## Local extension of a family near the identity

Given a smooth family of germs near a compact set, based at the identity, locally (in the
parameter) realize the family by global diffeomorphisms with compact support in any
prescribed open neighborhood. The parameter may be relative in the sense of
`SmoothGermWithin`.
-/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Skein TangleCategory
open Manifold.Gluing Set Function Filter
open scoped _root_.Topology

lemma compact_uniform {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X} {s : Set X} {K : Set Y} (h : IsCompact K)
    {r : X → Y → Prop}
    (a : ∀ y ∈ K, ∀ᶠ z in fiberNhds s (p, y), r z.1 z.2) :
    ∀ᶠ q in 𝓝[s] p, ∀ y ∈ K, r q y := by
  have b : ∀ᶠ q in 𝓝 p, ∀ y ∈ K, q ∈ s → r q y :=
    h.eventually_forall_of_forall_eventually fun y hy =>
      eventually_nhdsWithin_iff.mp (a y hy)
  exact eventually_nhdsWithin_iff.mpr (b.mono fun q hq qs y hy => hq y hy qs)

variable {m n t : ℕ} {P : OpenManifold t} {p : P.X} {s : Set P.X}
  {A : OpenManifold n} {B : OpenManifold m}

/-- Injectivity persists on a fixed compact. -/
lemma fiber_inj_compact [T2Space B.X] {f : P.X × A.X → B.X}
    {K : Set A.X} (h : IsCompact K)
    (g : ∀ x ∈ K, FiberwiseDiffeoAt P A B f s (p, x))
    (i : InjOn (fun x => f (p, x)) K) :
    ∀ᶠ q in 𝓝[s] p, InjOn (fun x => f (q, x)) K := by
  have a : ∀ᶠ q in 𝓝[s] p, ∀ z ∈ K ×ˢ K, f (q, z.1) = f (q, z.2) → z.1 = z.2 := by
    apply compact_uniform (h.prod h)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have l : Tendsto (fun z => (z.1, z.2.1)) (fiberNhds s (p, x, y)) (fiberNhds s (p, x)) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt.continuousWithinAt.tendsto_nhdsWithin
        (fun _ => id)
    have r : Tendsto (fun z => (z.1, z.2.2)) (fiberNhds s (p, x, y)) (fiberNhds s (p, y)) :=
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt.continuousWithinAt.tendsto_nhdsWithin
        (fun _ => id)
    by_cases e : x = y
    · subst y
      obtain ⟨u, hu, ii⟩ := (g x hx).inj
      filter_upwards [l hu, r hu] with z lz rz
      intro E
      exact congrArg Prod.snd (ii lz rz (Prod.ext rfl E))
    have dx := ((g x hx).smoothGermWithin.continuous (g x hx).mem).tendsto.comp l
    have dy := ((g y hy).smoothGermWithin.continuous (g y hy).mem).tendsto.comp r
    have ne : f (p, x) ≠ f (p, y) := fun E => e (i hx hy E)
    obtain ⟨u, v, U, V, X, Y, d⟩ := t2_separation ne
    filter_upwards [dx (U.mem_nhds X), dy (V.mem_nhds Y)] with z xz yz
    intro E
    change f (z.1, z.2.1) ∈ u at xz
    rw [E] at xz
    exact (disjoint_left.mp d xz yz).elim
  exact a.mono fun _ r _ hx _ hy => r (_, _) ⟨hx, hy⟩

variable [T2Space A.X]

/-- Smooth compact perturbations at the identity are diffeomorphisms. -/
lemma diffeoNearId_open {f : P.X × A.X → A.X} (hp : p ∈ s)
    (hsmooth : ∀ x, SmoothGermWithin (P.prod A) A f (Prod.fst ⁻¹' s) (p, x))
    (base : ∀ x, f (p, x) = x)
    {K : Set A.X} (h : IsCompact K)
    (fixed : ∀ᶠ q in 𝓝[s] p, ∀ x ∉ K, f (q, x) = x) :
    ∀ᶠ q in 𝓝[s] p, ∃ g : Diffeo A A, ∀ x, g x = f (q, x) := by
  have t (x) : FiberwiseDiffeoAt P A A f s (p, x) :=
    ⟨hp, hsmooth x, show LocalDiffeoAt A A (fun y => f (p, y)) x by
      simp only [base]; exact localDiffeoAt_id⟩
  have := locallyCompact A
  obtain ⟨L, c, Ksub⟩ := exists_compact_superset h
  have mi : ∀ᶠ q in 𝓝[s] p, ∀ x ∈ K, f (q, x) ∈ L :=
    compact_uniform h (fun x hx => ((hsmooth x).continuous hp) (by
      rw [base]; exact mem_interior_iff_mem_nhds.mp (Ksub hx)))
  have he : ∀ᶠ q in 𝓝[s] p, ∀ x ∈ K, LocalDiffeoAt A A (fun y => f (q, y)) x :=
    compact_uniform h (fun x _ => (t x).near.mono fun _ g => g.localDiffeoAt)
  have sur : ∀ᶠ q in 𝓝[s] p, ∀ x ∈ K, ∃ y, f (q, y) = x := by
    apply compact_uniform h
    intro x _
    rw [show (p, x) = FramedFamily.over f (p, x) from Prod.ext rfl (base x).symm]
    apply (t x).lift
    exact Eventually.of_forall fun z => ⟨z.2, rfl⟩
  filter_upwards [fixed, mi, he, sur, fiber_inj_compact c
    (fun x _ => t x) (by simp [base,InjOn])] with q fix mi he sur inj
  have lo (x) : LocalDiffeoAt A A (fun y => f (q, y)) x := by
    by_cases hx : x ∈ K
    · exact he x hx
    · apply localDiffeoAt_id.congr
      filter_upwards [h.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact (fix y hy).symm
  have bij : Bijective (fun x => f (q, x)) := by
    have eq (x) : f (q, x) ∈ L ↔ x ∈ L := by
      by_cases hx : x ∈ K
      · exact iff_of_true (mi x hx) (interior_subset (Ksub hx))
      rw [fix x hx]
    constructor
    · intro x y e
      change f (q, x) = f (q, y) at e
      by_cases hx : x ∈ K
      · exact inj (interior_subset (Ksub hx)) ((eq y).mp (e ▸ mi x hx)) e
      by_cases hy : y ∈ K
      · exact inj ((eq x).mp (e ▸ mi y hy)) (interior_subset (Ksub hy)) e
      rwa [fix x hx, fix y hy] at e
    · intro x
      by_cases hx : x ∈ K
      · exact sur x hx
      exact ⟨x, fix x hx⟩
  exact ⟨IsLocalDiffeomorph.diffeomorphOfBijective lo bij, fun _ => rfl⟩

/-- Extend a family of germs based at the identity to a family of diffeomorphisms supported on a
compact subset of U. Family smoothness and agreement requested only locally in the
parameter, relative to s. -/
lemma diffeoNearId_extend [SecondCountableTopology A.X]
    {K U : Set A.X} (c : IsCompact K) (o : IsOpen U) (ku : K ⊆ U)
    (hp : p ∈ s) {f : P.X × A.X → A.X}
    (hsmooth : ∀ x ∈ K, SmoothGermWithin (P.prod A) A f (Prod.fst ⁻¹' s) (p, x))
    (base : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, f (p, y) = y) :
    ∃ J : Set A.X, IsCompact J ∧ J ⊆ U ∧
    ∃ g : P.X → Diffeo A A, (∀ x, g p x = x) ∧
      (∀ q, ∀ x ∉ J, g q x = x) ∧
      (∀ x, SmoothGermWithin (P.prod A) A (fun z => g z.1 z.2) (Prod.fst ⁻¹' s) (p, x)) ∧
      (∀ x ∈ K, ∀ᶠ z in fiberNhds s (p, x), g z.1 z.2 = f z) := by
  classical
  let refl : Diffeo A A := .refl _ _ _
  rcases K.eq_empty_or_nonempty with e|⟨x₀,-⟩
  · subst K
    exact ⟨∅, isCompact_empty, empty_subset _, fun _ => refl, fun _ => rfl,
      fun _ _ _ => rfl, fun _ => smoothAt_snd.smoothGermWithin,by simp⟩
  have := locallyCompact A
  have : Nonempty A.X := ⟨x₀⟩
  let V := {x | x ∈ U ∧ SmoothGermWithin (P.prod A) A f (Prod.fst ⁻¹' s) (p,x) ∧ f (p,x) = x}
  have kv : K ⊆ interior V := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    have s₁ : ∀ᶠ y in 𝓝 x, SmoothGermWithin (P.prod A) A f (Prod.fst ⁻¹' s) (p, y) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hsmooth x hx).near
    exact Eventually.and (show ∀ᶠ y in 𝓝 x, y ∈ U from o.mem_nhds (ku hx)) (s₁.and (base x hx))
  obtain ⟨J, hJ, kj, j⟩ := exists_compact_between c isOpen_interior kv
  have jv : J ⊆ V := j.trans interior_subset
  obtain ⟨b, sb, -, bz, bo⟩ := bump A isOpen_interior.isClosed_compl c.isClosed
    (disjoint_compl_left_iff_subset.mpr kj)
  obtain ⟨v⟩ := EuclideanRetraction.exists_euclideanRetraction hJ
  let w (z : P.X × A.X) :=
    v.lift z.2 + b z.2 • (v.lift (f z) - v.lift z.2)
  let a (z : P.X × A.X) := if z.2 ∈ interior J then v.drop (w z) else z.2
  have az (z : P.X × A.X) (h : b z.2 = 0) : a z = z.2 := by
    by_cases i : z.2 ∈ interior J
    · simpa [a, i, w, h] using v.at_drop (interior_subset i)
    simp [a, i]
  have wp (x : A.X) (hx : x ∈ J) : w (p,x) = v.lift x := by simp [w,(jv hx).2.2]
  have ap (x : A.X) : a (p, x) = x := by
    by_cases hx : x ∈ interior J
    · unfold a
      dsimp only
      rw [ite_eq_left hx, wp x (interior_subset hx)]
      exact v.at_drop (interior_subset hx)
    · simp [a, hx]
  have af (q) (x) (hx : x ∉ J) : a (q, x) = x :=
    ite_eq_right fun h => hx (interior_subset h)
  have sa (x : A.X) : SmoothGermWithin (P.prod A) A a (Prod.fst ⁻¹' s) (p, x) := by
    have snd : Tendsto Prod.snd (fiberNhds s (p, x)) (𝓝 x) :=
      continuous_snd.continuousAt.continuousWithinAt
    by_cases i : x ∈ interior J
    case neg =>
      apply smoothAt_snd.smoothGermWithin.congr
      filter_upwards [snd.eventually (bz.filter_mono (nhds_le_nhdsSet i))] with z hz
      exact (az z hz).symm
    have h := interior_subset i
    have sf := (jv h).2.1
    have l :=
      ((v.smooth_lift x).comp (smoothAt_snd (A := P) (B := A) (z := (p, x)))).smoothGermWithin
      (s := Prod.fst ⁻¹' s)
    have d := (v.smooth_lift _).smoothGermWithin (s := univ) |>.comp sf hp
      (Eventually.of_forall fun _ => trivial)
    have u :=
      ((sb x).comp (smoothAt_snd (A := P) (B := A) (z := (p, x)))).smoothGermWithin
        (s := Prod.fst ⁻¹' s)
    have v₁ := l.add (u.smul (d.sub l))
    have t := v.smooth_drop x h
    rw [←wp x h] at t
    have va :=
      (t.smoothGermWithin (s := univ)).comp (B := TangleCategory.Euclidean v.rank) (C := A) (f := w)
        (A := P.prod A) (s := Prod.fst ⁻¹' s)
      (x := (p, x)) (t := univ) v₁ hp
      (Eventually.of_forall fun _ => trivial)
    apply va.congr
    filter_upwards [snd (isOpen_interior.mem_nhds i)] with z hz
    change z.2 ∈ interior J at hz
    change v.drop (w z) = a z
    unfold a; rw [ite_eq_left hz]
  let Good (q) := ∃ g : Diffeo A A, ∀ x, g x = a (q, x)
  let g (q) := if h : Good q then h.choose else refl
  have gg : ∀ᶠ q in 𝓝[s] p, Good q :=
    diffeoNearId_open hp sa ap hJ (Eventually.of_forall af)
  have ga {q} (h : Good q) (x) : g q x = a (q, x) := by
    unfold g; rw [dite_eq_left h]
    exact h.choose_spec x
  have agree (x) : ∀ᶠ z in fiberNhds s (p, x), g z.1 z.2 = a z :=
    (continuous_fst.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun _ => id)).eventually gg |>.mono fun _ h => ga h _
  refine ⟨J, hJ, fun _ hx => (jv hx).1, g, fun x =>
    (ga (gg.self_of_nhdsWithin hp) x).trans (ap x), ?_,
    fun x => (sa x).congr (EventuallyEq.symm (agree x)), ?_⟩
  · intro q x hx
    by_cases h : Good q
    · exact (ga h x).trans (af q x hx)
    unfold g; rw [dite_eq_right h]; rfl
  intro x hx
  have snd : Tendsto Prod.snd (fiberNhds s (p, x)) (𝓝 x) :=
    continuous_snd.continuousAt.continuousWithinAt
  have t := ((hsmooth x hx).continuous hp).tendsto
  rw [(jv (interior_subset (kj hx))).2.2] at t
  filter_upwards [agree x, snd.eventually (bo.filter_mono (nhds_le_nhdsSet hx)),
    snd (isOpen_interior.mem_nhds (kj hx)),
    t (isOpen_interior.mem_nhds (kj hx))] with z e hz zi fi
  change b z.2 = 1 at hz
  rw [e]
  change z.2 ∈ interior J at zi
  unfold a; rw [ite_eq_left zi]; unfold w; rw [hz, one_smul, add_sub_cancel]
  exact v.at_drop (interior_subset fi)

end

end OAI.Geometry.Skein.FramedFamily

/-! Ambient extension for a path of diffeomorphic germs. -/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter
open Manifold.PlanarIsotopy
open scoped ContDiff
open scoped _root_.Topology

variable {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n}
  {U V : Set B.X} {X : Type*} {l : Filter X} {f g h : X → B.X}

def IsotopicNear (B : OpenManifold n) (U : Set B.X) (l : Filter X) (f g : X → B.X) : Prop :=
  ∃ p : CompactIsotopy B, p.Within U ∧ p.f 1 ∘ f =ᶠ[l] g

lemma IsotopicNear.refl : IsotopicNear B U l f f :=
  ⟨_, CompactIsotopy.within_refl, EventuallyEq.refl _ _⟩

lemma IsotopicNear.same (e : f =ᶠ[l] g) : IsotopicNear B U l f g :=
  ⟨_, CompactIsotopy.within_refl, e⟩

lemma IsotopicNear.symm (s : IsotopicNear B U l f g) : IsotopicNear B U l g f :=
  let ⟨p, u, e⟩ := s
  ⟨_, u.symm, e.mono fun _ h =>
    (congrArg (p.f 1).symm h.symm).trans ((p.f 1).symm_apply_apply _)⟩

lemma IsotopicNear.trans (s : IsotopicNear B U l f g) (t : IsotopicNear B U l g h) :
    IsotopicNear B U l f h :=
  let ⟨_, u, e⟩ := s
  let ⟨q, v, d⟩ := t
  ⟨_, u.trans v, (e.fun_comp (q.f 1)).trans d⟩

lemma IsotopicNear.pre {Y : Type*} {l' : Filter Y} {k : Y → X} (s : IsotopicNear B U l f g)
    (w : Tendsto k l' l) :
    IsotopicNear B U l' (f ∘ k) (g ∘ k) :=
  let ⟨_, u, e⟩ := s
  ⟨_, u, w.eventually e⟩

lemma IsotopicNear.isotopic_image [TopologicalSpace X] {K : Set X}
    (s : IsotopicNear B U (𝓝ˢ K) f g) :
    IsotopicWithin B U (f '' K) (g '' K) := by
  obtain ⟨_, u, e⟩ := s
  refine ⟨_, u, ?_⟩
  rw [←image_comp]
  exact image_congr fun _ hx => (e.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds

lemma germ_const {Y : Type*} [TopologicalSpace X] {K : Set X}
    (c : IsPreconnected K) {v : X → Y}
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝[K] x, v y = v x)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) : v x = v y := by
  have := isPreconnected_iff_preconnectedSpace.mp c
  have d : IsLocallyConstant (fun z : K => v z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuous_subtype_val.continuousAt (Eventually.of_forall fun z => z.2)).eventually (h _ z.2)
  exact d.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

variable [T2Space B.X] {p : ℝ}

lemma compactIsotopy_near {J : Set B.X} (c : IsCompact J)
    {φ : ℝ → Diffeo B B} (base : ∀ x, φ p x = x)
    (support : ∀ t, ∀ x ∉ J, φ t x = x)
    (smooth : ∀ x, SmoothAt (R.prod B) B (fun z => φ z.1 z.2) (p, x)) :
    ∀ᶠ q in 𝓝 p, ∃ w : CompactIsotopy B, w.Within J ∧ w.f 1 = φ q := by
  have near : ∀ᶠ q in 𝓝 p, ∀ x, SmoothAt (R.prod B) B (fun z => φ z.1 z.2) (q, x) := by
    have near : ∀ᶠ q in 𝓝 p, ∀ x ∈ J, SmoothAt (R.prod B) B (fun z => φ z.1 z.2) (q, x) :=
      c.eventually_forall_of_forall_eventually fun x _ => (smooth x).near
    filter_upwards [near] with q h
    intro x
    by_cases i : x ∈ J
    · exact h _ i
    apply smoothAt_snd.congr
    filter_upwards [continuous_snd.continuousAt (c.isClosed.isOpen_compl.mem_nhds i)]
      with z zi using (support _ _ zi).symm
  obtain ⟨δ, d, pos⟩ := (Metric.mem_nhds_iff (x := p)).mp near
  filter_upwards [Metric.ball_mem_nhds p d] with q hq
  let v (t : ℝ) := (1-t.smoothTransition)*p + t.smoothTransition*q
  have v₀ : v 0 = p := by simp [v]
  have v₁ : v 1 = q := by simp [v]
  have inb (t) : v t ∈ Metric.ball p δ :=
    convex_ball _ _ (Metric.mem_ball_self d) hq
      (sub_nonneg.mpr (Real.smoothTransition.le_one t))
      (Real.smoothTransition.nonneg t) (by ring)
  have vs : ContDiff ℝ ∞ v := by
    have a : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    unfold v; fun_prop
  have si (t) : SmoothAt R R v t :=
    (smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => vs.contDiffAt)
  have ss (t) : EqOn (φ (v t)) id Jᶜ := fun _ => support _ _
  let w : CompactIsotopy B :=
    { f := φ ∘ v
      start := funext fun x => by simp only [comp_apply,v₀,base,id_eq]
      smooth := fun z => ((pos (inb z.1) z.2).comp (A := R.prod B) (x := z)
        (B := R.prod B) (C := B) (g := fun y => φ y.1 y.2)
        (f := fun y => (v y.1, y.2)) (((si _).comp smoothAt_fst).pair smoothAt_snd)).atPoint
      support := ⟨_, c, ss⟩ }
  exact ⟨w, ⟨J, Subset.rfl, c, ss⟩, congrArg φ v₁⟩

variable [SecondCountableTopology B.X]

lemma isotopicNear_id {L : Set B.X}
    (c : IsCompact L) (o : IsOpen U) (ku : L ⊆ U)
    {φ : ℝ × B.X → B.X}
    (hsmooth : ∀ x ∈ L, SmoothAt (R.prod B) B φ (p, x))
    (base : ∀ x ∈ L, ∀ᶠ y in 𝓝 x, φ (p, y) = y) :
    ∀ᶠ q in 𝓝 p, IsotopicNear B U (𝓝ˢ L) id (fun y => φ (q, y)) := by
  obtain ⟨J, j, ju, ψ, ψ₀, ψj, s, e⟩ :=
    diffeoNearId_extend (P := R) c o ku (mem_univ p) (fun x hx => (hsmooth x hx).smoothGermWithin) base
  simp only [fiberNhds, preimage_univ, nhdsWithin_univ] at e s
  have ee : ∀ᶠ q in 𝓝 p, ∀ x ∈ L, ∀ᶠ z in 𝓝 (q, x), ψ z.1 z.2 = φ z :=
    c.eventually_forall_of_forall_eventually fun x hx => (e _ hx).eventually_nhds
  filter_upwards [ee, compactIsotopy_near j ψ₀ ψj (fun x => (s x).smoothAt univ_mem)] with q eq w
  obtain ⟨w, wj, eqw⟩ := w
  refine ⟨w, wj.mono ju, ?_⟩
  rw [eqw]
  exact mem_nhdsSet_iff_forall.mpr fun x hx =>
    (continuous_const.prodMk continuous_id).continuousAt.eventually (eq x hx)

variable {K : Set A.X} {φ : ℝ → A.X → B.X}

lemma eventually_isotopicNear
    (c : IsCompact K) (o : IsOpen U)
    (sub : MapsTo (φ p) K U)
    (hsmooth : ∀ x ∈ K, SmoothAt (R.prod A) B (fun z => φ z.1 z.2) (p, x))
    (here : ∀ x ∈ K, LocalDiffeoAt A B (φ p) x)
    (inj : InjOn (φ p) K) :
    ∀ᶠ q in 𝓝 p, IsotopicNear B U (𝓝ˢ K) (φ p) (φ q) := by
  rcases K.eq_empty_or_nonempty with rfl|⟨x₀,-⟩
  · exact Eventually.of_forall fun _ => .same (by simp [EventuallyEq])
  have : Nonempty A.X := ⟨x₀⟩
  obtain ⟨e, ee, ks, -⟩ := compact_partialDiffeo c here inj univ_mem
  let L := e '' K
  have lc : IsCompact L := by
    unfold L; rw [ee]
    exact c.image_of_continuousOn (fun x hx => (here _ hx).continuous.continuousWithinAt)
  have lt : L ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩; exact e.map_source (ks hx)
  have lu : L ⊆ U := by unfold L; rw [ee]; exact sub.image_subset
  let ψ := fun z : ℝ × B.X => φ z.1 (e.symm z.2)
  have sy (y) (hy : y ∈ L) : SmoothAt (R.prod B) B ψ (p, y) := by
    have ky : e.symm y ∈ K := by
      obtain ⟨x, hx, rfl⟩ := hy
      rwa [show e.symm (e x) = x from e.left_inv (ks hx)]
    exact (hsmooth _ ky).comp (A := R.prod B) (B := R.prod A)
      (f := fun z => (z.1, e.symm z.2)) (x := (p, y))
      (smoothAt_fst.pair ((localDiffeoAt_partialDiffeo e.symm (lt hy)).smoothAt.comp smoothAt_snd))
  have base (y) (hy : y ∈ L) : ∀ᶠ z in 𝓝 y, ψ (p, z) = z := by
    filter_upwards [e.open_target.mem_nhds (lt hy)] with z hz
    exact (congrFun ee.symm _).trans (e.right_inv hz)
  have t : Tendsto e (𝓝ˢ K) (𝓝ˢ L) := by
    intro S hS
    exact mem_nhdsSet_iff_forall.mpr fun x hx =>
      (localDiffeoAt_partialDiffeo e (ks hx)).continuous (nhds_le_nhdsSet (mem_image_of_mem _ hx) hS)
  filter_upwards [isotopicNear_id lc o lu sy base] with q sq
  rw [←ee]
  refine (sq.pre t).trans (.same ?_)
  filter_upwards [e.open_source.mem_nhdsSet.mpr ks] with x hx
  exact congrArg (φ q) (e.left_inv hx)

/-- Extend the change-of-chart germ along a path of embeddings near a compact. -/
lemma isotopicNear_path (φ : ℝ → A.X → B.X) (c : IsCompact K) (o : IsOpen U)
    {I : Set ℝ} (d : IsPreconnected I)
    (sub : ∀ t ∈ I, MapsTo (φ t) K U)
    (hsmooth : ∀ t ∈ I, ∀ x ∈ K, SmoothAt (R.prod A) B (fun z => φ z.1 z.2) (t, x))
    (here : ∀ t ∈ I, ∀ x ∈ K, LocalDiffeoAt A B (φ t) x)
    (inj : ∀ t ∈ I, InjOn (φ t) K)
    {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) :
    IsotopicNear B U (𝓝ˢ K) (φ p) (φ q) := by
  let v t := IsotopicNear B U (𝓝ˢ K) (φ p) (φ t)
  have loc (t) (ht : t ∈ I) : ∀ᶠ u in 𝓝[I] t, v u = v t :=
    ((eventually_isotopicNear c o (sub t ht) (hsmooth t ht) (here t ht) (inj t ht)).filter_mono
      nhdsWithin_le_nhds).mono fun _ s => propext ⟨fun a => a.trans s.symm, fun a => a.trans s⟩
  exact cast (germ_const d loc hp hq) IsotopicNear.refl

end

end OAI.Geometry.Skein.FramedFamily
