import OAI.Geometry.Manifold.EmbeddedLoop

/-!
Smooth families near the identity give local isotopies on compact manifolds. Supported isotopies
factor over a two-set open cover while keeping a prescribed subset fixed.
-/

/-!
## Parametric inverses through the identity on compact manifolds

Generalizing time to several parameters.
-/

namespace OAI.Geometry.Skein.BallIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem invertible_fderiv_of_slice_eq_id
    {f : Z × E → E} {t : Z} {x : E}
    (h : DifferentiableAt ℝ f (t, x))
    (d : ∀ᶠ y in 𝓝 x, f (t, y) = y) :
    (fderiv ℝ (fun y => (y.1, f y)) (t, x)).IsInvertible := by
  let L := fderiv ℝ f (t, x)
  have q : ∀ e : E, L (0, e) = e := by
    have e := h.hasFDerivAt.comp x (f := fun w => (t, w))
      ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
    have a := e.unique ((hasFDerivAt_id x).congr_of_eventuallyEq d)
    exact fun e => DFunLike.congr_fun a e
  erw [((ContinuousLinearMap.fst ℝ Z E).hasFDerivAt.prodMk h.hasFDerivAt).fderiv]
  refine invertible_of_embeddings _ ?_ le_rfl
  intro p s h
  have a : p.1 = s.1 := by
    have hh := congrArg Prod.fst h; exact hh
  have b : L p = L s := congrArg Prod.snd h
  have g : p - s = (0, p.2 - s.2) := Prod.ext (sub_eq_zero.mpr a) rfl
  exact Prod.ext a (sub_eq_zero.mp <| by rw [← q (p.2-s.2), ← g,map_sub,b,sub_self])

abbrev paramModel (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (𝓘(ℝ, Z).prod 𝓘(ℝ, E))

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M]

def paramChart (a : Manifold.SmoothPartialEquiv E E M E) :
    PartialDiffeomorph (paramModel Z E) 𝓘(ℝ, Z × E) (Z × M) (Z × E) ∞ where
  __ := (OpenPartialHomeomorph.refl Z).prod a.toOpenPartialHomeomorph
  contMDiffOn_toFun {p} h := ((contMDiff_fst.contMDiffAt (x := p)).prodMk_space
    ((a.contMDiffAt h.2).comp p contMDiff_snd.contMDiffAt)).contMDiffWithinAt
  contMDiffOn_invFun {p} h := ((contDiff_fst.contMDiff.contMDiffAt (x := p)).prodMk
    ((a.symm.contMDiffAt h.2).comp p contDiff_snd.contMDiff.contMDiffAt)).contMDiffWithinAt

variable [IsManifold 𝓘(ℝ, E) ∞ M]

lemma isLocalDiffeomorphAt_of_slice_eq_id {f : Z × M → M} {t : Z} {x : M}
    (h : ∀ᶠ y in 𝓝 (t, x), ContMDiffAt (paramModel Z E) 𝓘(ℝ, E) ∞ f y)
    (d : ∀ᶠ y in 𝓝 x, f (t, y) = y) :
    IsLocalDiffeomorphAt (paramModel Z E) (paramModel Z E) ∞ (fun y => (y.1, f y)) (t, x) := by
  let a := ofChartAt E M x
  have i : x ∈ a.source := mem_ofChartAt_source ..
  let g : Z × E → E := fun p => a (f (p.1, a.symm p.2))
  have iy := a.mem_target i
  let y₀ := (t, a x)
  have n : f (t, x) ∈ a.source := d.self_of_nhds.symm ▸ i
  have θ : Tendsto (fun p : Z × E => (p.1, a.symm p.2)) (𝓝 y₀) (𝓝 (t, x)) := by
    have v : ContinuousAt _ y₀ :=
      continuousAt_fst.prodMk ((a.symm.continuousAt iy).comp (x := y₀)
          (f := Prod.snd) continuousAt_snd)
    simpa [ContinuousAt, y₀, i, Function.comp] using v
  have u : ∀ᶠ p in 𝓝 y₀, ContDiffAt ℝ ∞ g p := by
    have e := h.self_of_nhds.continuousAt.eventually (a.open_source.mem_nhds n)
    filter_upwards [continuousAt_snd (p := y₀) |>.eventually (a.open_target.mem_nhds iy),
      θ.eventually h, θ.eventually e] with p v z w
    have q := (a.contMDiffAt (x := f (p.1, a.symm p.2)) w).comp _ z
    exact (q.comp₂ contDiff_fst.contMDiff.contMDiffAt
      ((a.symm.contMDiffAt v).comp p contDiff_snd.contMDiff.contMDiffAt)).contDiffAt
  have l : ∀ᶠ w in 𝓝 (a x), g (t, w) = w := by
    have e := (a.symm.continuousAt iy).eventually (a.symm_apply_apply i |>.symm ▸ d)
    filter_upwards [e, a.open_target.mem_nhds iy] with w v m
    exact (congrArg a v).trans (a.apply_symm_apply m)
  let := FiniteDimensional.complete ℝ Z
  let := FiniteDimensional.complete ℝ E
  let k := fun p : Z × E => (p.1, g p)
  have b : IsLocalDiffeomorphAt 𝓘(ℝ, Z × E) 𝓘(ℝ, Z × E) ∞ k y₀ :=
    Manifold.isLocalDiffeomorphAt_of_invertible_fderiv (u.mono (fun _ v => contDiffAt_fst.prodMk v))
      (invertible_fderiv_of_slice_eq_id (u.self_of_nhds.differentiableAt (by simp)) l)
  let A := paramChart (Z := Z) a
  have j := A.isLocalDiffeomorphAt _ _ _ (x := (t, x)) ⟨trivial, i⟩
  have e := A.symm.isLocalDiffeomorphAt _ _ _ (x := k y₀)
    (show k y₀ ∈ _ from ⟨trivial, show g (t, a x) ∈ a.target by rw [l.self_of_nhds]; exact iy⟩)
  apply Manifold.IsLocalDiffeomorphAt.congr ((j.comp _ _ b).comp _ _ e)
  filter_upwards [continuousAt_snd (p := (t, x)) |>.eventually (a.open_source.mem_nhds i),
    h.self_of_nhds.continuousAt.eventually (a.open_source.mem_nhds n)] with y v z
  show (y.1, f y) = (y.1, a.symm (a (f (y.1, a.symm (a y.2)))))
  rw [a.symm_apply_apply v]
  exact Prod.ext rfl (a.symm_apply_apply z).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

/-- Small data. All of this, not just smoothness at a point, will hold on a neighbourhood. -/
structure SmoothInverseAt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M]
    (f g : Z × M → M) (t : Z) : Prop where
  left_inv : ∀ x, g (t, f (t, x)) = x
  right_inv : ∀ x, f (t, g (t, x)) = x
  smooth : ∀ x : M, ContMDiffAt (paramModel Z E) 𝓘(ℝ, E) ∞ f (t, x)
  smooth_inv : ∀ x : M, ContMDiffAt (paramModel Z E) 𝓘(ℝ, E) ∞ g (t, x)

namespace SmoothInverseAt

variable {t : Z} {f : Z × M → M}

def totalMap (f : Z × M → M) : Z × M → Z × M := fun y => (y.1, f y)

omit [FiniteDimensional ℝ Z] in
private lemma eventually_injective [T2Space M] [CompactSpace M]
    (h : ∀ x, IsLocalDiffeomorphAt (paramModel Z E) (paramModel Z E) ∞ (totalMap f) (t, x))
    (d : ∀ x, f (t, x) = x) :
    ∀ᶠ s in 𝓝 t, Injective (fun x => f (s, x)) := by
  suffices ∀ᶠ s in 𝓝 t, ∀ z : M × M, f (s, z.1) = f (s, z.2) → z.1 = z.2 from
    this.mono fun s w x y v => w (x, y) v
  let a := fun z : Z × M × M => (z.1, z.2.1)
  let b := fun z : Z × M × M => (z.1, z.2.2)
  have q : Continuous a := continuous_fst.prodMk continuous_snd.fst
  have r : Continuous b := continuous_fst.prodMk continuous_snd.snd
  apply tube_around (p := fun z => f (a z) = f (b z) → z.2.1 = z.2.2)
  rintro ⟨x, y⟩
  have l : ContinuousAt a (t, x, y) := q.continuousAt
  have j : ContinuousAt b (t, x, y) := r.continuousAt
  by_cases k : x = y
  · obtain ⟨Φ, i, u⟩ := h x
    have o : Φ.source ∈ 𝓝 (t, x) := Φ.open_source.mem_nhds i
    have n : Φ.source ∈ 𝓝 (b (t,x,y)) := by subst y; exact o
    filter_upwards [l.eventually o, j.eventually n] with z m v w
    have g := Φ.toPartialEquiv.injOn m v <|
      (u m).symm.trans ((show totalMap f (a z) = totalMap f (b z) from Prod.ext rfl w).trans (u v))
    have e := congrArg Prod.snd g
    exact e
  have g : ContinuousAt (totalMap f ∘ a) (t, x, y) :=
    ContinuousAt.comp (g := totalMap f) (f := a) (x := (t, x, y)) (h x).contMDiffAt.continuousAt l
  have u : ContinuousAt (totalMap f ∘ b) (t, x, y) :=
    ContinuousAt.comp (g := totalMap f) (f := b) (x := (t, x, y)) (h y).contMDiffAt.continuousAt j
  have v : ∀ᶠ z in 𝓝 (t, x, y), f (a z) ≠ f (b z) :=
    (g.snd.prodMk u.snd).eventually (isClosed_diagonal.isOpen_compl.mem_nhds (by
      show f (t, x) ≠ f (t, y)
      rwa [d, d]))
  exact v.mono fun _ hv w => (hv w).elim

omit [FiniteDimensional ℝ Z] in
private lemma eventually_surjective [CompactSpace M]
    (h : ∀ x, IsLocalDiffeomorphAt (paramModel Z E) (paramModel Z E) ∞ (totalMap f) (t, x))
    (d : ∀ x, f (t, x) = x) :
    ∀ᶠ s in 𝓝 t, Surjective (fun x => f (s, x)) := by
  apply tube_around (p := fun z => ∃ x, f (z.1, x) = z.2)
  intro x
  have n : totalMap f (t, x) = (t, x) := Prod.ext rfl (d x)
  rw [← n]
  filter_upwards [(h x).localInverse_open_source.mem_nhds
    (h x).localInverse_mem_source] with z w
  let y := (h x).localInverse z
  use y.2
  have g : totalMap f y = z := (h x).localInverse_right_inv w
  nth_rewrite 1 [← show y.1 = z.1 by have e := congrArg Prod.fst g; exact e]
  exact congrArg Prod.snd g

omit [FiniteDimensional ℝ Z] in
lemma contMDiffAt_inverse {g : Z × M → M} {s : Z} {x}
    (e : ∀ᶠ p in 𝓝 (s, x), g (p.1, f p) = p.2)
    (h : IsLocalDiffeomorphAt (paramModel Z E) (paramModel Z E) ∞ (totalMap f) (s, x)) :
    ContMDiffAt (paramModel Z E) 𝓘(ℝ, E) ∞ g (totalMap f (s, x)) := by
  apply (contMDiff_snd.contMDiffAt.comp _ h.localInverse_contMDiffAt).congr_of_eventuallyEq
  have v : h.localInverse (totalMap f (s, x)) = (s, x) :=
    h.localInverse_left_inv h.localInverse_mem_target
  filter_upwards [h.localInverse_contMDiffAt.continuousAt.eventually
      (by rw [v]; exact e : ∀ᶠ p in 𝓝 _, g (p.1, f p) = p.2),
    h.localInverse_eventuallyEq_right] with p a b
  exact (congrArg g (show totalMap f (h.localInverse p) = p from b)).symm.trans a

theorem exists_near_id [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    (h : ∀ x, ∀ᶠ y in 𝓝 (t, x), ContMDiffAt (paramModel Z E) 𝓘(ℝ, E) ∞ f y)
    (d : ∀ x, f (t, x) = x) :
    ∃ g, ∀ᶠ s in 𝓝 t, SmoothInverseAt E f g s := by
  have l : ∀ x, IsLocalDiffeomorphAt (paramModel Z E) (paramModel Z E) ∞ (totalMap f) (t, x) :=
    fun x => isLocalDiffeomorphAt_of_slice_eq_id (h x) (Eventually.of_forall d)
  classical
  let g := fun p : Z × M => if e : ∃ y, f (p.1, y) = p.2 then e.choose else p.2
  have gf : ∀ᶠ s in 𝓝 t, ∀ x, g (s, f (s, x)) = x := by
    filter_upwards [eventually_injective l d] with s j x
    let e : ∃ y, f (s, y) = f (s, x) := ⟨_, rfl⟩
    exact (dite_eq_left e).trans (j e.choose_spec)
  have w :
      ∀ᶠ s in 𝓝 t, ∀ x, IsLocalDiffeomorphAt (paramModel Z E) (paramModel Z E) ∞ (totalMap f)
        (s, x) :=
    tube_around (p := IsLocalDiffeomorphAt _ _ _ _) fun y => Manifold.IsLocalDiffeomorphAt.eventually (l y)
  refine ⟨g, ?_⟩
  filter_upwards [w, gf.eventually_nhds, eventually_surjective l d] with s hs u v
  refine ⟨u.self_of_nhds, ?_, fun y => (hs y).contMDiffAt.snd, ?_⟩
  · intro y; obtain ⟨x, e : f (s, x) = y⟩ := v y
    rw [← e, u.self_of_nhds]
  · intro y; obtain ⟨x, e : f (s, x) = y⟩ := v y
    rw [← e]
    apply contMDiffAt_inverse _ (hs x)
    filter_upwards [(continuousAt_fst (p := (s, x))).eventually u] with z a
    exact a _

end SmoothInverseAt
namespace SmoothInverseAt
section along
variable {S : Ambient} {f g : Z × S.X → S.X}
    (k : ℝ → Z) (sm : ContDiff ℝ ∞ k) (h : ∀ t, SmoothInverseAt AmbientSpace f g (k t))

def diffeomorph (t : ℝ) : S.X ≃ₘ⟮𝓡 4, 𝓡 4⟯ S.X where
  toFun x := f (k t, x)
  invFun x := g (k t, x)
  left_inv := (h t).left_inv
  right_inv := (h t).right_inv
  contMDiff_toFun x := ((h t).smooth x).comp₂ contMDiff_const.contMDiffAt contMDiff_id.contMDiffAt
  contMDiff_invFun x := ((h t).smooth_inv x).comp₂ contMDiff_const.contMDiffAt contMDiff_id.contMDiffAt

def isotopy (sm : ContDiff ℝ ∞ k) (d : ∀ x, f (k 0, x) = x) : Isotopy (diffeomorph k h 1) where
  step := diffeomorph k h
  starts := Diffeomorph.ext d
  ends := rfl
  smooth p :=
    ((h p.1).smooth p.2).comp₂ ((sm.contMDiff.comp contMDiff_fst).contMDiffAt)
      contMDiff_snd.contMDiffAt
  smooth_inv p :=
    ((h p.1).smooth_inv p.2).comp₂ ((sm.contMDiff.comp contMDiff_fst).contMDiffAt)
      contMDiff_snd.contMDiffAt

end along

variable {S : Ambient}

theorem exists_isotopy {f : Z × S.X → S.X}
    (d : ∀ x, f (0, x) = x)
    (h : ∀ x, ∀ᶠ y in 𝓝 ((0 : Z), x), ContMDiffAt (paramModel Z AmbientSpace) (𝓡 4) ∞ f y) :
    ∃ ε > (0 : ℝ), ∀ k : ℝ → Z, ContDiff ℝ ∞ k → k 0 = 0 → (∀ t, ‖k t‖ < ε) →
      ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl S ∧ ∀ t x, (γ.step t).f x =
        f (k t, x) := by
  obtain ⟨g, h⟩ := exists_near_id h d
  obtain ⟨ε, z, r⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε, z, ?_⟩
  intro k sm i b
  let h' := fun t => r (y := k t) (by simpa using b t)
  let w := isotopy k (g := g) h' sm (i.symm ▸ d)
  let γ : SmoothFamily S :=
    ⟨fun t => ⟨w.step t, positive_step S.orientation w t⟩, w.smooth, w.smooth_inv⟩
  exact ⟨γ, PositiveDiffeomorph.ext w.starts, fun _ _ => rfl⟩

end SmoothInverseAt

end

end OAI.Geometry.Skein.BallIsotopy

namespace OAI.Geometry.Skein.BallIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

variable {S : Ambient}

namespace Translation
variable [Nonempty S.X] {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {e : S.X→W} (p : Manifold.SmoothEuclideanEmbedding (P := AmbientSpace) e) {a : S.X → ℝ}

include p
theorem exists_supported_isotopy {A C : Set S.X} (o : IsOpen A) (c : IsClosed C) (i : C ⊆ A) :
    ∃ ε > 0, ∀ k : ℝ→W, ContDiff ℝ ∞ k → k 0 = 0 → (∀ t, ‖k t‖ < ε) →
      ∃ γ : SmoothFamily S, (∀ t, k t = 0 → γ.step t = PositiveDiffeomorph.refl S) ∧
        (∀ x ∉ A, ∀ᶠ y in 𝓝 x, ∀ t, (γ.step t).f y = y) ∧
        ∀ x ∈ C, ∀ t, (γ.step t).f x = p.nearestPoint (e x+k t) := by
  obtain ⟨a, s, -, g, b⟩ :=
    Manifold.exists_smooth_cutoff (𝓡 4) o.isClosed_compl c (disjoint_compl_left.mono_right i)
  let f (z : W×S.X) := e z.2 + a z.2 • z.1
  have r : ContMDiff (paramModel W AmbientSpace) 𝓘(ℝ, W) ∞ f :=
    (p.smooth.comp contMDiff_snd).add ((s.comp contMDiff_snd).smul contMDiff_fst)
  have h (x : S.X) : ∀ᶠ y in 𝓝 ((0 : W), x),
      ContMDiffAt (paramModel W AmbientSpace) (𝓡 4) ∞ (p.nearestPoint∘f) y :=
    (((r.continuous.tendsto _).eventually (show ∀ᶠ z in 𝓝 (f (0, x)), ContMDiffAt 𝓘(ℝ, W) (𝓡 4) ∞ p.nearestPoint z from by simpa [f] using p.eventually_smooth_nearestPoint x))).mono
        fun _ u => u.comp _ r.contMDiffAt
  obtain ⟨ε, i, d⟩ := SmoothInverseAt.exists_isotopy (h := h) (by simp [f])
  refine ⟨ε, i, fun k u t v => ?_⟩
  obtain ⟨γ, -, eγ⟩ := d _ u t v
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro t i; apply PositiveDiffeomorph.ext (Diffeomorph.ext _)
    simp [eγ, f, i]; exact fun _ => rfl
  · intro x i
    filter_upwards [g _ i] with y h t
    simp [eγ, f, h]
  intro x i t
  simp [eγ, f, (b _ i).self_of_nhds]

end Translation

theorem eventually_exists_move {x : S.X} {A} (o : IsOpen A) (i : x ∈ A) :
    ∀ᶠ y in 𝓝 x, ∃ m : PositiveDiffeomorph S, m.IsotopicIn A ∧ m.f x = y := by
  let := Nonempty.intro x
  obtain ⟨_, e, a, d, b⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 4) (M := S.X)
  let p : Manifold.SmoothEuclideanEmbedding (P := AmbientSpace) e := ⟨d.isEmbedding, a, b⟩
  obtain ⟨ε, H, Q⟩ :=
    Translation.exists_supported_isotopy p o isClosed_singleton (singleton_subset_iff.mpr i)
  filter_upwards [a.continuous.continuousAt.eventually (Metric.ball_mem_nhds (e x) H)] with y h
  let k : ℝ → _ := fun t => Real.smoothTransition t • (e y-e x)
  have z : ∀ t, ‖k t‖ < ε := fun t => by
    simp [k, norm_smul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t))
      (show _ from by simpa [dist_eq_norm_sub] using h)
  have t : k 0=0 := by simp [k,Real.smoothTransition.zero]
  obtain ⟨γ, g, s, f⟩ := Q k (Real.smoothTransition.contDiff.smul contDiff_const) t z
  exact ⟨_, SmoothFamily.isotopicIn (g _ t) s, (f x rfl 1).trans
      (by simp [k, Real.smoothTransition.one])⟩

theorem exists_move_of_isPreconnected {x y : S.X} {W A} (h : IsPreconnected W) (i : x ∈ W)
    (j : y ∈ W) (o : IsOpen A) (w : W ⊆ A) :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn A ∧ m.f x = y := by
  let f : W → Prop := fun z => ∃ m : PositiveDiffeomorph S, m.IsotopicIn A ∧ m.f x = z
  suffices k : IsLocallyConstant f by
    let := Subtype.preconnectedSpace h
    change f ⟨y, j⟩; exact k.apply_eq_of_preconnectedSpace ⟨x, i⟩ ⟨y, j⟩ ▸
      (show f ⟨x, i⟩ from ⟨PositiveDiffeomorph.refl S, PositiveDiffeomorph.isotopicIn_refl, rfl⟩)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z; filter_upwards [continuous_subtype_val.continuousAt.eventually (eventually_exists_move o (w z.prop))]
    with q h; obtain ⟨m, u, e⟩ := h
  apply propext
  constructor
  · rintro ⟨n, t, r⟩
    exact ⟨_,
        t.trans
        u.symm, by rw [PositiveDiffeomorph.trans_apply, r, PositiveDiffeomorph.symm_f, (show q.val = m.f z from e.symm), Diffeomorph.symm_apply_apply]⟩
  rintro ⟨n, t, r⟩
  exact ⟨_, t.trans u, by rw [PositiveDiffeomorph.trans_apply, r]; exact e⟩

end

end OAI.Geometry.Skein.BallIsotopy

/-! ## Smooth nullhomotopies of based smooth loops, avoiding a finite set -/

namespace OAI.Geometry.Skein.BallIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open scoped unitInterval
variable {S : Ambient} [SimplyConnectedSpace S.X]

namespace LoopContraction

def reparam (s : ℝ) : ℝ := Real.smoothTransition (3*s-1)

lemma contDiff_reparam : ContDiff ℝ ∞ reparam :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma reparam_eq_zero {s : ℝ} (h : s < 1/3) : reparam s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma reparam_eq_one {s : ℝ} (h : 2/3 < s) : reparam s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

@[simp] lemma reparam_zero : reparam 0 = 0 := reparam_eq_zero (by norm_num)

@[simp] lemma reparam_one : reparam 1 = 1 := reparam_eq_one (by norm_num)

def reparamUnit (s : ℝ) : I := ⟨reparam s, transition_mem _⟩

abbrev Plane := ℝ×ℝ

variable {x : S.X} {u : ℝ → S.X}

structure IsSmoothContraction (x : S.X) (u : ℝ → S.X) (f : Plane → S.X) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, Plane) (𝓡 4) ∞ f
  initial : ∀ t, f (0, t) = u (reparam t)
  terminal : ∀ t, f (1, t) = x
  start : ∀ s, f (s, 0) = x
  finish : ∀ s, f (s, 1) = x

end LoopContraction

end

end OAI.Geometry.Skein.BallIsotopy

namespace OAI.Geometry.Skein.BallIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open scoped unitInterval
variable {S : Ambient}
open LoopContraction
variable {x : S.X} {u : ℝ → S.X} {f : Plane → S.X} {m : PositiveDiffeomorph S}
    {P : Finset S.X}

/-- Same as `IsotopicIn`, with all-steps-positive. -/
lemma exists_supported_isotopy {W} (h : m.IsotopicIn W) :
    ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl S ∧ γ.step 1 = m ∧
       ∀ x ∉ W, ∀ᶠ y in 𝓝 x, ∀ t, (γ.step t).f y = y := by
  obtain ⟨γ, t⟩ := h
  let r : SmoothFamily S :=
    ⟨fun t => ⟨γ.step t, positive_step S.orientation γ t⟩, γ.smooth, γ.smooth_inv⟩
  exact ⟨r, PositiveDiffeomorph.ext γ.starts, PositiveDiffeomorph.ext γ.ends, t⟩

end

end OAI.Geometry.Skein.BallIsotopy

namespace OAI.Geometry.Skein.BallIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

namespace Fragmentation
variable {S : Ambient} {A B C P : Set S.X} {m n : PositiveDiffeomorph S}

def IsotopicRel (m : PositiveDiffeomorph S) (A P : Set S.X) : Prop :=
  ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl S ∧ γ.step 1 = m ∧
    (∀ x ∉ A, ∀ᶠ y in 𝓝 x, ∀ t, (γ.step t).f y = y) ∧ ∀ t, EqOn (γ.step t).f id P

lemma IsotopicRel.compactlyIsotopic (h : IsotopicRel m A P) : m.IsotopicIn A := by
  obtain ⟨γ, z, t, d, -⟩ := h
  exact t ▸ SmoothFamily.isotopicIn z d

lemma IsotopicRel.eqOn (h : IsotopicRel m A P) : EqOn m.f id P := by
  obtain ⟨γ, -, t, -, d⟩ := h
  exact t ▸ d 1

lemma IsotopicRel.symm (h : IsotopicRel m A P) : IsotopicRel m.symm A P := by
  obtain ⟨γ, z, t, d, i⟩ := h
  refine ⟨γ.symm, (by simp [SmoothFamily.symm, z]; rfl), (by simp [SmoothFamily.symm, t]), ?_, ?_⟩
  · intro x p; filter_upwards [d x p] with y u t
    exact ((congrArg (γ.step t).f.symm (u t)).symm.trans (Diffeomorph.symm_apply_apply ..))
  exact fun t _ x => ((congrArg (γ.step t).f.symm (i t x)).symm.trans
      (Diffeomorph.symm_apply_apply ..))

private lemma eventually_factors (γ : SmoothFamily S) (o : IsOpen A) (q : IsOpen B)
    (p : ∀ t, EqOn (γ.step t).f id P)
    (d : ∀ x ∉ A∪B, ∀ᶠ y in 𝓝 x, ∀ t, (γ.step t).f y = y) (t : ℝ) :
    ∀ᶠ w in 𝓝 t, ∃ m n, IsotopicRel m B P ∧ IsotopicRel n A P ∧
       ((γ.step t).trans m).trans n = γ.step w := by
  let K : Set S.X := (interior {y|∀ t, (γ.step t).f y=y})ᶜ
  have k : IsClosed K := isOpen_interior.isClosed_compl
  have l : K ⊆ A∪B := fun x j => not_not.mp (fun e => j (mem_interior_iff_mem_nhds.mpr (d x e)))
  obtain ⟨χ, s, -, z, b⟩ := Manifold.exists_smooth_cutoff (𝓡 4) (k.sdiff o) (k.sdiff q)
    (disjoint_left.mpr fun _ i j => (l i.1).elim i.2 j.2)

  let τ (p : ℝ × S.X) := towards t p.1 (χ p.2)
  let ρ := (SmoothFamily.still (γ.step t).symm).trans γ
  have e : ρ.step t = PositiveDiffeomorph.refl S := PositiveDiffeomorph.symm_trans _
  let f (p : ℝ × S.X) := (ρ.step (τ p)).f p.2
  have sm : ContMDiff (TimeProductModel AmbientSpace) (𝓡 4) ∞ f := by
    have r : ContMDiff (TimeProductModel AmbientSpace) 𝓘(ℝ, ℝ) ∞ τ :=
      contMDiff_const.add ((s.comp contMDiff_snd).smul (contMDiff_fst.sub contMDiff_const))
    exact ρ.smooth.comp (r.prodMk contMDiff_snd)
  have d (x) : f (t,x) = x := by simp [f,τ,towards,e,PositiveDiffeomorph.refl]
  have h := FamilyInverse.exists_local_route (fun _ => Eventually.of_forall sm) d
  filter_upwards [h] with w β
  obtain ⟨β, r, q⟩ := β

  let Φ := ρ.reparam _ (smoothInterpolate_smooth t w)
  let Γ := Φ.trans β.symm
  have z' : β.symm.step 0 = PositiveDiffeomorph.refl S := by
    rw [SmoothFamily.symm]; dsimp only
    rw [r]; rfl
  let U := {y|∀ u,(γ.step u).f y=y}
  have still {y} (h : y ∈ U) (a) : (ρ.step a).f y = y := by
    change (γ.step a).f ((γ.step t).f.symm y) = _
    rw [((congrArg (γ.step t).f.symm (h t)).symm.trans ((γ.step t).f.symm_apply_apply y))]
    exact h a
  have G {y} {s} (e : (ρ.step (smoothInterpolate t w s)).f y = (β.step s).f y) :
      (Γ.step s).f y = y :=
    (congrArg (β.step s).f.symm e).trans (Diffeomorph.symm_apply_apply ..)
  have H {y} (m : y ∈ U) s : (β.step s).f y = y := (q _ _).trans (still m _)
  have W {y} (m : y ∈ U) s : (Γ.step s).f y = y := G ((still m _).trans (H m _).symm)
  refine ⟨Γ.step 1, β.step 1, ⟨Γ, ?_, rfl, ?_, fun _ y i => W (fun t => p t i) _⟩,
    ⟨β, r, rfl, ?_, fun _ y i => H (fun t => p t i) _⟩, ?_⟩
  · change (ρ.step (smoothInterpolate _ _ _)).trans (β.symm.step 0) = _
    rw [z', smoothInterpolate_zero, e, PositiveDiffeomorph.refl_trans]
  · intro x i
    by_cases l : x ∈ K; swap
    · exact (show ∀ᶠ y in 𝓝 x, y ∈ U from mem_interior_iff_mem_nhds.mp (not_not.mp l)).mono
        fun _ u => W u
    filter_upwards [b _ ⟨l, i⟩] with y y' s
    apply G; simp [q, f, τ, y', towards]
  · intro x i
    by_cases l : x ∈ K; swap
    · exact (show ∀ᶠ y in 𝓝 x, y ∈ U from mem_interior_iff_mem_nhds.mp (not_not.mp l)).mono
        fun _ u => H u
    filter_upwards [z _ ⟨l, i⟩] with y y' s
    simp [q, f, τ, y', towards, e, PositiveDiffeomorph.refl]
  change ((γ.step t).trans (((γ.step t).symm.trans (γ.step (smoothInterpolate t w 1))).trans
    (β.step 1).symm)).trans (β.step 1) = _
  simp [PositiveDiffeomorph.trans_assoc]
  simp [← PositiveDiffeomorph.trans_assoc]

variable {good : PositiveDiffeomorph S→Prop} (z : good (PositiveDiffeomorph.refl S))
    (j : ∀ {m n}, good m → good n → good (PositiveDiffeomorph.trans m n))

def HoldsForIsotopies (good : PositiveDiffeomorph S→Prop) (A P : Set S.X) :=
  ∀ {m}, IsotopicRel m A P → good m

include z j in
lemma holdsForIsotopies_union (o : IsOpen A) (q : IsOpen B) (i : HoldsForIsotopies good A P)
    (b : HoldsForIsotopies good B P) :
    HoldsForIsotopies good (A∪B) P := by
  intro m e
  obtain ⟨γ, t, h, d, p⟩ := e
  suffices g : IsLocallyConstant (good ∘ γ.step) by
    rw [←h]; change (good ∘ γ.step) 1; rw [g.apply_eq_of_preconnectedSpace _ 0]
    change good (γ.step 0); exact t.symm ▸ z
  rw [IsLocallyConstant.iff_eventually_eq]; intro s
  filter_upwards [eventually_factors γ o q p d s] with u k
  obtain ⟨l, n, r, f, e⟩ := k
  have y : γ.step s=((γ.step u).trans n.symm).trans l.symm := by rw [←e]; simp [PositiveDiffeomorph.trans_assoc]
  change good (γ.step u) = good (γ.step s)
  exact propext ⟨fun x => y.symm ▸ j (j x (i f.symm)) (b r.symm), fun x => e ▸ j (j x (b r)) (i f)⟩

end Fragmentation

end

end OAI.Geometry.Skein.BallIsotopy
