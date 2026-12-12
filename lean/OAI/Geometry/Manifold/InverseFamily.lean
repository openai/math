import OAI.Geometry.Skein.SeparatingCut.FamilyInverse

/-!
A smooth family of maps near the identity admits smoothly varying inverses near a compact set.
-/

/-! Finite-dimensional parameter space B. -/

namespace OAI.Geometry.Manifold.IsotopyExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

open Skein.SeparatingCut
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem partial_identity
    {f : B × E → E} {t : B} {x : E}
    (h : DifferentiableAt ℝ f (t, x))
    (d : ∀ᶠ y in 𝓝 x, f (t, y) = y) :
    (fderiv ℝ (fun y => (y.1, f y)) (t, x)).IsInvertible := by
  let L := fderiv ℝ f (t, x)
  have q : ∀ e : E, L (0, e) = e := by
    have e := h.hasFDerivAt.comp x (f := fun w => (t, w))
      ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
    have a := e.unique ((hasFDerivAt_id x).congr_of_eventuallyEq d)
    exact fun e => DFunLike.congr_fun a e
  erw [((ContinuousLinearMap.fst ℝ B E).hasFDerivAt.prodMk h.hasFDerivAt).fderiv]
  refine invertible_of_embeddings _ ?_ le_rfl
  intro p s h
  have a : p.1 = s.1 := by
    have hh := congrArg Prod.fst h; exact hh
  have b : L p = L s := congrArg Prod.snd h
  have g : p - s = (0, p.2 - s.2) := Prod.ext (sub_eq_zero.mpr a) rfl
  exact Prod.ext a (sub_eq_zero.mp <| by rw [← q (p.2-s.2), ← g,map_sub,b,sub_self])

abbrev ProductModel (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (𝓘(ℝ, B).prod 𝓘(ℝ, E))

def timedChart (a : SmoothPartialEquiv E E M E) :
    _root_.PartialDiffeomorph (ProductModel B E) 𝓘(ℝ, B × E) (B × M) (B × E) ∞ where
  __ := (OpenPartialHomeomorph.refl B).prod a.toOpenPartialHomeomorph
  contMDiffOn_toFun {p} h := ((contMDiff_fst.contMDiffAt (x := p)).prodMk_space
    ((a.contMDiffAt h.2).comp p contMDiff_snd.contMDiffAt)).contMDiffWithinAt
  contMDiffOn_invFun {p} h := ((contDiff_fst.contMDiff.contMDiffAt (x := p)).prodMk
    ((a.symm.contMDiffAt h.2).comp p contDiff_snd.contMDiff.contMDiffAt)).contMDiffWithinAt

section Local
variable [IsManifold 𝓘(ℝ, E) ∞ M]

lemma local_product_diffeomorph {f : B × M → M} {t : B} {x : M}
    (h : ∀ᶠ y in 𝓝 (t, x), ContMDiffAt (ProductModel B E) 𝓘(ℝ, E) ∞ f y)
    (d : ∀ᶠ y in 𝓝 x, f (t, y) = y) :
    IsLocalDiffeomorphAt (ProductModel B E) (ProductModel B E) ∞ (fun y => (y.1, f y)) (t, x) := by
  let a := ofChartAt E M x
  have i : x ∈ a.source := mem_ofChartAt_source ..
  let g : B × E → E := fun p => a (f (p.1, a.symm p.2))
  have iy := a.mem_target i
  let y₀ := (t, a x)
  have n : f (t, x) ∈ a.source := d.self_of_nhds.symm ▸ i
  have θ : Tendsto (fun p : B × E => (p.1, a.symm p.2)) (𝓝 y₀) (𝓝 (t, x)) := by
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
  let := FiniteDimensional.complete ℝ E
  let := FiniteDimensional.complete ℝ B
  let k := fun p : B × E => (p.1, g p)
  have b : IsLocalDiffeomorphAt 𝓘(ℝ, B × E) 𝓘(ℝ, B × E) ∞ k y₀ :=
    isLocalDiffeomorphAt_of_invertible_fderiv (u.mono (fun _ v => contDiffAt_fst.prodMk v))
      (IsotopyExtension.partial_identity (u.self_of_nhds.differentiableAt (by simp)) l)
  let A := IsotopyExtension.timedChart (B := B) a
  have j := A.isLocalDiffeomorphAt _ _ _ (x := (t, x)) ⟨trivial, i⟩
  have e := A.symm.isLocalDiffeomorphAt _ _ _ (x := k y₀)
    (show k y₀ ∈ _ from ⟨trivial, show g (t, a x) ∈ a.target by rw [l.self_of_nhds]; exact iy⟩)
  apply IsLocalDiffeomorphAt.congr ((j.comp _ _ b).comp _ _ e)
  filter_upwards [continuousAt_snd (p := (t, x)) |>.eventually (a.open_source.mem_nhds i),
    h.self_of_nhds.continuousAt.eventually (a.open_source.mem_nhds n)] with y v z
  show (y.1, f y) = (y.1, a.symm (a (f (y.1, a.symm (a y.2)))))
  rw [a.symm_apply_apply v]
  exact Prod.ext rfl (a.symm_apply_apply z).symm

end Local
/-- Invertible with uniformly smooth maps on B×X. -/
structure InverseFamilyAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M]
    (f g : B × M → M) (t : B) : Prop where
  left_inv : ∀ x, g (t, f (t, x)) = x
  right_inv : ∀ x, f (t, g (t, x)) = x
  smooth : ∀ x : M, ContMDiffAt (ProductModel B E) 𝓘(ℝ, E) ∞ f (t, x)
  smooth_inv : ∀ x : M, ContMDiffAt (ProductModel B E) 𝓘(ℝ, E) ∞ g (t, x)

namespace InverseFamilyAt

variable {t : B} {f : B × M → M}

def withParameter (f : B × M → M) : B × M → B × M := fun y => (y.1, f y)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
lemma smooth_inverse {g : B × M → M} {s : B} {x}
    (e : ∀ᶠ p in 𝓝 (s, x), g (p.1, f p) = p.2)
    (h : _root_.IsLocalDiffeomorphAt (ProductModel B E) (ProductModel B E) ∞ (withParameter f)
        (s, x)) :
    ContMDiffAt (ProductModel B E) 𝓘(ℝ, E) ∞ g (withParameter f (s, x)) := by
  apply (contMDiff_snd.contMDiffAt.comp _ h.localInverse_contMDiffAt).congr_of_eventuallyEq
  have v : h.localInverse (withParameter f (s, x)) = (s, x) :=
    h.localInverse_left_inv h.localInverse_mem_target
  filter_upwards [h.localInverse_contMDiffAt.continuousAt.eventually
      (by rw [v]; exact e : ∀ᶠ p in 𝓝 _, g (p.1, f p) = p.2),
    h.localInverse_eventuallyEq_right] with p a b
  exact (congrArg g (show withParameter f (h.localInverse p) = p from b)).symm.trans a

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
private lemma inj_compact [T2Space M] {K : Set M} (m : IsCompact K)
    (h : ∀ x, _root_.IsLocalDiffeomorphAt (ProductModel B E) (ProductModel B E) ∞ (withParameter f)
        (t, x))
    (d : ∀ x, f (t, x) = x) :
    ∀ᶠ s in 𝓝 t, InjOn (fun x => f (s, x)) K := by
  suffices ∀ᶠ s in 𝓝 t, ∀ z ∈ (K ×ˢ K), f (s, z.1) = f (s, z.2) → z.1 = z.2 from
    this.mono fun s w x k y j v => w (x, y) ⟨k, j⟩ v
  let a := fun z : B × M × M => (z.1, z.2.1)
  let b := fun z : B × M × M => (z.1, z.2.2)
  have q : Continuous a := continuous_fst.prodMk continuous_snd.fst
  have r : Continuous b := continuous_fst.prodMk continuous_snd.snd
  apply tube_compact (m.prod m) (p := fun z => f (a z) = f (b z) → z.2.1 = z.2.2)
  rintro ⟨x, y⟩ _
  have l : ContinuousAt a (t, x, y) := q.continuousAt
  have j : ContinuousAt b (t, x, y) := r.continuousAt
  by_cases k : x = y
  · obtain ⟨Φ, i, u⟩ := h x
    have o : Φ.source ∈ 𝓝 (t, x) := Φ.open_source.mem_nhds i
    have n : Φ.source ∈ 𝓝 (b (t,x,y)) := by subst y; exact o
    filter_upwards [l.eventually o, j.eventually n] with z m v w
    have g := Φ.toPartialEquiv.injOn m v <|
      (u m).symm.trans ((show withParameter f (a z) = withParameter f (b z) from Prod.ext rfl w).trans (u v))
    have e := congrArg Prod.snd g
    exact e
  have g : ContinuousAt (withParameter f ∘ a) (t, x, y) :=
    ContinuousAt.comp (g := withParameter f) (f := a) (x := (t, x, y)) (h x).contMDiffAt.continuousAt l
  have u : ContinuousAt (withParameter f ∘ b) (t, x, y) :=
    ContinuousAt.comp (g := withParameter f) (f := b) (x := (t, x, y)) (h y).contMDiffAt.continuousAt j
  have v : ∀ᶠ z in 𝓝 (t, x, y), f (a z) ≠ f (b z) :=
    (g.snd.prodMk u.snd).eventually (isClosed_diagonal.isOpen_compl.mem_nhds (by
      show f (t, x) ≠ f (t, y)
      rwa [d, d]))
  exact v.mono fun _ hv w => (hv w).elim

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
private lemma onto_compact {K : Set M} (m : IsCompact K)
    (h : ∀ x, _root_.IsLocalDiffeomorphAt (ProductModel B E) (ProductModel B E) ∞ (withParameter f)
        (t, x))
    (d : ∀ x, f (t, x) = x) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ K, ∃ y, f (s, y) = x := by
  apply tube_compact m (p := fun z => ∃ x, f (z.1, x) = z.2)
  intro x _
  have n : withParameter f (t, x) = (t, x) := Prod.ext rfl (d x)
  rw [← n]
  filter_upwards [(h x).localInverse_open_source.mem_nhds
    (h x).localInverse_mem_source] with z w
  let y := (h x).localInverse z
  use y.2
  have g : withParameter f y = z := (h x).localInverse_right_inv w
  nth_rewrite 1 [← show y.1 = z.1 by have e := congrArg Prod.fst g; exact e]
  exact congrArg Prod.snd g

variable [IsManifold 𝓘(ℝ, E) ∞ M]

theorem around_compact  [T2Space M] [WeaklyLocallyCompactSpace M]
     {K : Set M} (k : IsCompact K)
    (p : ∀ x ∉ K, ∀ s, f (s, x) = x)
    (h : ∀ x, ∀ᶠ y in 𝓝 (t, x), ContMDiffAt (ProductModel B E) 𝓘(ℝ, E) ∞ f y)
    (d : ∀ x, f (t, x) = x) :
    ∃ g, (∀ x ∉ K, ∀ s, g (s, x) = x) ∧ ∀ᶠ s in 𝓝 t, InverseFamilyAt E f g s := by
  have l :
      ∀ x, IsLocalDiffeomorphAt (ProductModel B E) (ProductModel B E) ∞ (withParameter f) (t, x) :=
    fun x => local_product_diffeomorph (h x) (Eventually.of_forall d)
  obtain ⟨L, u, w⟩ := exists_compact_superset k
  have e : ∀ᶠ s in 𝓝 t, MapsTo (fun x => f (s, x)) K L := by
    apply tube_compact k (p := fun z => f z ∈ L)
    intro x m
    filter_upwards [(h x).self_of_nhds.continuousAt.eventually (isOpen_interior.mem_nhds
      ((d x).symm ▸ w m : f (t, x) ∈ interior L))] with y hy using interior_subset hy
  have n := w.trans interior_subset
  classical
  let g : B × M → M :=
    fun q => if q.2 ∉ K then q.2 else if m : ∃ y, f (q.1, y) = q.2 then m.choose else q.2
  have a (x) (hx : x ∉ K) (s : B) : g (s, x) = x := ite_eq_left hx
  have b : ∀ᶠ s in 𝓝 t, Injective (fun x => f (s, x)) := by
    filter_upwards [e, inj_compact u l d] with s m g x y z
    change f (s, x) = f (s, y) at z
    by_cases u : x ∈ K
    · by_cases k' : y ∈ L; exact g (n u) k' z
      rw [p y (fun i => k' (n i)) s] at z; exact False.elim (k' (z ▸ m u))
    by_cases r : y ∈ K
    · rw [p x u] at z
      exact g (z.symm ▸ m r) (n r) ((p x u _).trans z)
    rw [p _ u, p _ r] at z; exact z
  have c : ∀ᶠ s in 𝓝 t, Surjective (fun x => f (s, x)) := by
    filter_upwards [onto_compact k l d] with s m y
    by_cases q : y ∈ K; exact m y q
    exact ⟨y, p y q s⟩
  have gf : ∀ᶠ s in 𝓝 t, ∀ x, g (s, f (s, x)) = x := by
    filter_upwards [b] with s b x
    by_cases m : f (s, x) ∈ K
    · let i : ∃ y, f (s, y) = f (s, x) := ⟨_, rfl⟩
      exact (ite_eq_right (not_not.mpr m)).trans ((dite_eq_left i).trans (b i.choose_spec))
    rw [a _ m]; exact b (p _ m s)
  have r :
      ∀ᶠ s in 𝓝 t, ∀ x, IsLocalDiffeomorphAt (ProductModel B E) (ProductModel B E) ∞
        (withParameter f) (s, x) := by
    filter_upwards [tube_compact k (p := _root_.IsLocalDiffeomorphAt _ _ _ _)
        (fun y _ => IsLocalDiffeomorphAt.eventually (l y))] with s q x
    by_cases m : x ∈ K; exact q x m
    apply IsLocalDiffeomorphAt.congr (((Diffeomorph.refl (ProductModel B E)
            (B × M) ∞).isLocalDiffeomorph (s, x)))
    filter_upwards [continuousAt_snd (p := (s, x)) |>.eventually
        (k.isClosed.isOpen_compl.mem_nhds m)] with y v
    exact Prod.ext rfl (p _ v _)
  refine ⟨g, a, ?_⟩
  filter_upwards [r, gf.eventually_nhds, c] with s hs u v
  refine ⟨u.self_of_nhds, ?_, fun y => (hs y).contMDiffAt.snd, ?_⟩
  · intro y; obtain ⟨x, e : f (s, x) = y⟩ := v y
    rw [← e, u.self_of_nhds]
  · intro y; obtain ⟨x, e : f (s, x) = y⟩ := v y
    rw [← e]; apply smooth_inverse _ (hs x)
    filter_upwards [(continuousAt_fst (p := (s, x))).eventually u] with z a
    exact a _

section

def diffeomorph (t : B) (g) (h : InverseFamilyAt E f g t) : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M where
  toFun x := f (t, x)
  invFun x := g (t, x)
  left_inv := h.left_inv
  right_inv := h.right_inv
  contMDiff_toFun x := (h.smooth x).comp₂ contMDiff_const.contMDiffAt contMDiff_id.contMDiffAt
  contMDiff_invFun x := (h.smooth_inv x).comp₂ contMDiff_const.contMDiffAt contMDiff_id.contMDiffAt

end

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] {k : D → B}

def along (f : B×M→M) (k : D→B) (p : D×M) := f (k p.1, p.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ D] in
lemma reparametrize {g : B × M → M} {s : D} (h : InverseFamilyAt E f g (k s))
    (hk : ContDiffAt ℝ ∞ k s) :
    InverseFamilyAt E (along f k) (along g k) s where
  left_inv := h.left_inv
  right_inv := h.right_inv
  smooth x := (h.smooth x).comp₂ (x := (s, x)) (f := k ∘ Prod.fst) (g := Prod.snd) (h := f)
    (hk.contMDiffAt.comp _ (f := Prod.fst) contMDiff_fst.contMDiffAt) contMDiff_snd.contMDiffAt
  smooth_inv x := (h.smooth_inv x).comp₂ (x := (s, x)) (f := k ∘ Prod.fst) (g := Prod.snd) (h := g)
    (hk.contMDiffAt.comp _ (f := Prod.fst) contMDiff_fst.contMDiffAt) contMDiff_snd.contMDiffAt

end InverseFamilyAt

end

end OAI.Geometry.Manifold.IsotopyExtension
