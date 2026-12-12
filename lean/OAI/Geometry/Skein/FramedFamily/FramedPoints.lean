import OAI.Geometry.Skein.FramedFamily.RegularFamilies

/-!
Regular frames describe points on surfaces and their tracks under variation of parameters.
-/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff
open Skein TangleCategory

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
  {D : OpenManifold n}

variable {M : OpenManifold (n+2)} {w : Frame M}

lemma SmoothAt.pullFrame_snd {c : M.X → (TangleCategory.Euclidean n).X ×
      (TangleCategory.Euclidean 2).X} {y : M.X}
    (h : SmoothAt M ((TangleCategory.Euclidean n).prod (TangleCategory.Euclidean 2)) c y) :
    pullFrame M (B := (TangleCategory.Euclidean n).prod (TangleCategory.Euclidean 2)) c
      (fun _ => normalProjection n) y =
    derivAt M (TangleCategory.Euclidean 2) (Prod.snd ∘ c) y := by
  erw [smoothAt_snd.d_comp h, d_snd]
  rfl

lemma regularFrameAt_of_neat (h : Neat M w) (x : M.X) (hx : x ∈ TangleCategory.support w) :
    RegularFrameAt M w x := by
  obtain ⟨c, hc, h⟩ := h x hx
  have h0 : LocalDiffeoAt M ((TangleCategory.Euclidean n).prod (TangleCategory.Euclidean 2)) c x :=
    localDiffeoAt_partialDiffeo (A := M) (B := (TangleCategory.Euclidean n).prod
        (TangleCategory.Euclidean 2)) c hc
  refine ⟨_, h0.smoothAt.snd, ?_⟩
  filter_upwards [h0.near, c.open_source.mem_nhds hc] with y hc hy
  refine ⟨(h y hy).1, fun he => ?_⟩
  erw [(h y hy).2 he, hc.smoothAt.pullFrame_snd]
  exact ⟨hc.surjective_snd, rfl⟩

lemma neat_iff : Neat M w ↔ ∀ x ∈ TangleCategory.support w, RegularFrameAt M w x := by
  refine ⟨regularFrameAt_of_neat, ?_⟩
  intro h x hx
  obtain ⟨f, hf, hg⟩ := h x hx
  obtain ⟨hs, e⟩ := hg.self_of_nhds.2 hx
  rw [← e] at hs
  obtain ⟨g, H⟩ := hf.split hs
  obtain ⟨i, hi, hj⟩ := H.inj
  obtain ⟨u, hu, ho, hx⟩ := mem_nhds_iff.mp ((H.near.and hg).and (show ∀ᶠ y in 𝓝 x, y ∈ i from hi))
  have : Nonempty M.X := ⟨x⟩
  refine ⟨openPartialDiffeo ho (fun _ h => (hu h).1.1) (hj.mono (fun _ h => (hu h).2)), hx, ?_⟩
  intro y hy
  obtain ⟨hc, t, k⟩ := (hu hy).1
  exact ⟨t, fun he => (k he).2.symm.trans hc.smoothAt.pullFrame_snd.symm⟩

lemma regularFrameAt_of_closed (h : Neat M w) (hc : IsClosed (TangleCategory.support w)) (x : M.X) :
    RegularFrameAt M w x := by
  by_cases hx : x ∈ TangleCategory.support w
  · exact regularFrameAt_of_neat h x hx
  · exact regularFrameAt_blank (hc.isOpen_compl.mem_nhds hx)

lemma neat_of_regularFrameAt (h : ∀ x, RegularFrameAt M w x) : Neat M w :=
  neat_iff.mpr (fun x _ => h x)

lemma closed_of_regularFrameAt {a : Frame A} (h : ∀ x, RegularFrameAt A a x) :
    IsClosed (TangleCategory.support a) :=
  isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x => (h x).off)

lemma regularFrameAt_tangle {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M}
    (a : Tangle M p)
    (x) : RegularFrameAt M.inside.toOpenManifold a.w x :=
  regularFrameAt_of_closed a.neat a.relCompact.1 x

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff
open Skein TangleCategory

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
  {D : OpenManifold n}

variable {M : OpenManifold 2} {a : Frame M} {x : M.X}

lemma spot_support (p : FramedPoints M) : TangleCategory.support p.w = (p.sites : Set M.X) := by
  ext x
  constructor
  · exact fun hx => by_contradiction fun he => hx (dite_eq_right he)
  · intro hx
    apply surjective_nonzero
    rw [FramedPoints.w, dite_eq_left (show x ∈ p.sites from hx)]
    exact (p.atSite x hx).surjective

lemma spot_compact (p : FramedPoints M) : IsCompact (TangleCategory.support p.w) := by
  rw [spot_support]
  exact p.sites.finite_toSet.isCompact

lemma spot_ext {p q : FramedPoints M} (e : p.w = q.w) : p = q := by
  have heq : p.sites = q.sites :=
    Finset.coe_injective ((spot_support p).symm.trans (e ▸ spot_support q))
  cases p with
  | mk s f =>
    cases q with
    | mk t g =>
      obtain rfl : s = t := ‹_›
      refine congrArg _ (funext fun x => funext fun hx => ?_)
      have ee := congrFun e x
      simp only [FramedPoints.w, dite_eq_left hx] at ee
      have v := DFunLike.congr_fun ee
      exact ContinuousLinearEquiv.ext (funext v)

lemma SmoothAt.localDiffeoAt_surjective {f : A.X → B.X} {x' : A.X} (h : SmoothAt A B f x')
    (hs : Surjective (derivAt A B f x')) (e : k = l) :
    LocalDiffeoAt A B f x' :=
  h.localDiffeoAt ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (derivAt A B f x').toLinearMap)
    (A.atlas.dim.trans (e.trans B.atlas.dim.symm))).mpr hs, hs⟩

lemma regularFrameAt_spot [T1Space M.X] (p : FramedPoints M) (x : M.X) :
    RegularFrameAt M p.w x := by
  classical
  by_cases hx : x ∈ TangleCategory.support p.w
  · have xs : x ∈ p.sites := show x ∈ (p.sites : Set M.X) from (spot_support p) ▸ hx
    have hs : Surjective (p.w x) := by
      rw [FramedPoints.w, dite_eq_left xs]
      exact (p.atSite x xs).surjective
    obtain ⟨f, hf, e, dj⟩ :=
      realize_d (E := Skein.Euclidean 2) x (TangleCategory.Euclidean 2).atlas.dim 0 (p.w x)
    change SmoothAt M (TangleCategory.Euclidean 2) f x at hf
    obtain ⟨i, hi, hj⟩ := (hf.localDiffeoAt_surjective (dj.symm ▸ hs) rfl).inj
    have exc : ({y | y ∈ TangleCategory.support p.w ∧ y ≠ x}ᶜ : Set M.X) ∈ 𝓝 x :=
      (p.sites.finite_toSet.subset (fun _ h => (spot_support p) ▸ h.1)).isClosed.isOpen_compl.mem_nhds
        (fun h => h.2 rfl)
    refine ⟨f, hf, ?_⟩
    filter_upwards [hi, exc] with y hy he
    by_cases ey : y = x
    · subst y; exact ⟨iff_of_true e hx, fun _ => ⟨hs, dj⟩⟩
    · have no : y ∉ TangleCategory.support p.w := fun h => he ⟨h, ey⟩
      exact ⟨iff_of_false (fun ez => ey (hj hy (mem_of_mem_nhds hi) (ez.trans e.symm))) no,
        fun h => False.elim (no h)⟩
  · exact regularFrameAt_blank ((by rw [spot_support]; exact p.sites.finite_toSet.isClosed :
        IsClosed (TangleCategory.support p.w)).isOpen_compl.mem_nhds hx)

lemma RegularFrameAt.isolated (h : RegularFrameAt M a x) (hx : x ∈ TangleCategory.support a) :
    ∀ᶠ y in 𝓝 x, y ∈ TangleCategory.support a → y = x := by
  obtain ⟨f, hf, n⟩ := h
  obtain ⟨hs, dj⟩ := n.self_of_nhds.2 hx
  obtain ⟨i, hi, hj⟩ := (hf.localDiffeoAt_surjective (dj.symm ▸ hs) rfl).inj
  filter_upwards [hi, n] with y hy e ys
  exact hj hy (mem_of_mem_nhds hi) ((e.1.mpr ys).trans (n.self_of_nhds.1.mpr hx).symm)

theorem mk_spot (h : ∀ x, RegularFrameAt M a x) (hc : IsCompact (TangleCategory.support a)) :
    ∃ p : FramedPoints M, p.w = a := by
  classical
  have hd : IsDiscrete (TangleCategory.support a) :=
    isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => by
      obtain ⟨u, h, o, xu⟩ := mem_nhds_iff.mp ((h x).isolated hx)
      exact ⟨u, o, ext fun y => ⟨fun e => h e.1 e.2, by rintro rfl; exact ⟨xu, hx⟩⟩⟩
  have hf := hc.finite hd
  have bij (x) (hx : x ∈ hf.toFinset) : Bijective (a x) :=
    let hs := (h x).surjective (hf.mem_toFinset.mp hx)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (a x).toLinearMap)
      (M.atlas.dim.trans (TangleCategory.Euclidean 2).atlas.dim.symm)).mpr hs, hs⟩
  refine ⟨⟨_, fun x hx => (LinearEquiv.ofBijective _ (bij x hx)).toContinuousLinearEquiv⟩, ?_⟩
  funext x
  unfold FramedPoints.w
  split
  · rfl
  · rename_i hx
    exact (not_not.mp (hf.mem_toFinset.not.mp hx)).symm

lemma tangle_ext {C : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints C} {a b : Tangle C p}
    (h : a.w = b.w) : a = b := by cases a; cases b; cases h; rfl

def ofRegularFrameAt {C : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints C}
    {w : Frame C.inside.toOpenManifold}
    (h : ∀ x, RegularFrameAt C.inside.toOpenManifold w x) (hc : Collared C w p.w)
    (hb : ∃ K, IsCompact K ∧ C.interiorInclusion '' TangleCategory.support w ⊆ K) : Tangle C p :=
  ⟨w, neat_of_regularFrameAt h, hc, closed_of_regularFrameAt h, by
    obtain ⟨K, hk, hs⟩ := hb
    exact hk.of_isClosed_subset isClosed_closure (closure_minimal hs hk.isClosed)⟩

variable {P : OpenManifold n} {s : Set P.X} {t : Set B.X} {i : B.X → P.X}
  {N : Manifold.Collars.CollaredPiece m} {b b' : P.X → Frame N.bd}
  {w w' : P.X → Frame N.inside.toOpenManifold} {g g' : P.X → Frame A}

lemma CompactFamily.reparam (h : CompactFamily P A s g)
    (hi : ∀ x ∈ t, SmoothGermWithin B P i t x) (hs : MapsTo i t s) :
    CompactFamily B A t (g ∘ i) :=
  let ⟨_, hc, hK⟩ := h.2
  ⟨h.1.reparam hi hs, _, hc, fun _ hx => hK _ (hs hx)⟩

lemma ProperFamily.reparam (h : ProperFamily P N s b w)
    (hi : ∀ x ∈ t, SmoothGermWithin B P i t x) (hs : MapsTo i t s) :
    ProperFamily B N t (b ∘ i) (w ∘ i) :=
  let ⟨_, hc, hK⟩ := h.compact
  let ⟨_, hd⟩ := h.collar
  ⟨h.bd.reparam hi hs, h.inner.reparam hi hs,
    ⟨_, hc, fun _ hx => hK _ (hs hx)⟩, ⟨_, fun _ hx => hd _ (hs hx)⟩⟩

lemma RegularFamily.congr (h : RegularFamily P A s g) (e : EqOn g g' s) : RegularFamily P A s g' :=
  fun _ hx => (h _ hx).congr (eventually_nhdsWithin_iff.mpr
    (Eventually.of_forall fun _ hy => congrFun (e hy) _))

lemma CompactFamily.congr (h : CompactFamily P A s g) (e : EqOn g g' s) :
    CompactFamily P A s g' :=
  let ⟨_, hc, hK⟩ := h.2
  ⟨h.1.congr e, _, hc, fun _ hx => e hx ▸ hK _ hx⟩

lemma ProperFamily.congr (h : ProperFamily P N s b w)
    (eb : EqOn b b' s) (ew : EqOn w w' s) :
    ProperFamily P N s b' w' :=
  let ⟨_, hc, hK⟩ := h.compact
  let ⟨_, hd⟩ := h.collar
  ⟨h.bd.congr eb, h.inner.congr ew,
    ⟨_, hc, fun _ hx => ew hx ▸ hK _ hx⟩, ⟨_, fun _ hx => ew hx ▸ eb hx ▸ hd _ hx⟩⟩

lemma constant_spot [T1Space M.X] (p : FramedPoints M) : SpotPlot P M s (fun _ => p) :=
  ⟨fun _ _ => (regularFrameAt_spot p _).family, _, spot_compact p, fun _ _ => Subset.rfl⟩

lemma constant_tangle {C : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints C}
    (a : Tangle C p) :
    TanglePlot P C s (fun _ => p) (fun _ => a) := by
  obtain ⟨_, hd⟩ := a.collar
  have : T2Space C.bd.X := C.orientedBoundary.hausdorff
  exact ⟨constant_spot p, fun _ _ => (regularFrameAt_tangle a _).family,
    ⟨_, a.relCompact.2, fun _ _ => subset_closure⟩, ⟨_, fun _ _ => hd⟩⟩

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff
open Skein TangleCategory

variable {k l m : ℕ} {P : OpenManifold k} {M : OpenManifold 2} {A : OpenManifold l}
  {B : OpenManifold m}
variable {s : Set P.X} {p : P.X} {x : M.X} {w : P.X → Frame M}

structure Tracks {M : OpenManifold 2} (P : OpenManifold k) (s : Set P.X) (w : P.X → Frame M)
    (p : P.X) (x : M.X) (a : P.X → M.X) : Prop where
  value_eq : a p = x
  smoothWithin : SmoothGermWithin P M a s p
  support_iff : ∀ᶠ z in fiberNhds s (p, x), z.2 ∈ TangleCategory.support (w z.1) ↔ z.2 = a z.1

lemma track_tendsto {a : P.X → A.X} {x : A.X}
    (h : ContinuousWithinAt a s p) (e : a p = x) :
    Tendsto (fun q => (q, a q)) (𝓝[s] p) (fiberNhds s (p, x)) :=
  e ▸ (continuousWithinAt_id.prodMk h).tendsto_nhdsWithin (fun _ => id)

lemma Tracks.eq {a b : P.X → M.X} (h : Tracks P s w p x a)
    (hc : ContinuousWithinAt b s p) (e : b p = x)
    (hm : ∀ᶠ q in 𝓝[s] p, b q ∈ TangleCategory.support (w q)) :
    b =ᶠ[𝓝[s] p] a :=
  (((track_tendsto hc e).eventually h.support_iff).and hm).mono fun _ h => h.1.mp h.2

lemma RegularFamilyAt.track (h : RegularFamilyAt P M s w (p, x)) (hp : p ∈ s)
    (hx : x ∈ TangleCategory.support (w p)) : ∃ a, Tracks P s w p x a := by
  obtain ⟨f, hf⟩ := h
  have hfib : FiberwiseDiffeoAt P M (TangleCategory.Euclidean 2) f s (p, x) := hf.1.fiber
    (hf.1.slice.localDiffeoAt_surjective ((hf.jet hp hx).2.symm ▸ (hf.jet hp hx).1) rfl) hp
  obtain ⟨g, hg, l, r⟩ := hfib.inverse
  have f0 : f (p, x) = 0 := (hf.test hp).mpr hx
  have e : «over» f (p, x) = (p, 0) := Prod.ext rfl f0
  have g0 : g (p, 0) = x := e ▸ congrArg Prod.snd (l.eq_of_nhdsWithin hp)
  rw [e] at hg r
  refine ⟨fun q => g (q, 0), g0, hg.smoothGermWithin.comp
    (smoothAt_id.pair (smoothAt_const 0) |>.smoothGermWithin) hp self_mem_nhdsWithin, ?_⟩
  have ht : Tendsto (fun z : P.X × M.X => (z.1, (0 : Skein.Euclidean 2)))
      (fiberNhds s (p, x)) (fiberNhds s (p, 0)) :=
    (continuousWithinAt_fst.prodMk continuousWithinAt_const).tendsto_nhdsWithin (fun _ => id)
  filter_upwards [self_mem_nhdsWithin, hf.near.filter_mono nhdsWithin_le_nhds, l, ht.eventually r]
  rintro ⟨q, y⟩ hq H L R
  refine (H.test hq).symm.trans ?_
  change f (q, y) = 0 ↔ y = g (q, 0)
  refine ⟨fun e => ?_, ?_⟩
  · simpa [«over», e] using congrArg Prod.snd L.symm
  · rintro rfl
    exact congrArg Prod.snd R

/-- Tube variant useful for support-control arguments. -/
lemma uniform_fiberNhds {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {K : Set β} (hK : IsCompact K) {a : α} {t : Set α} {p : α → β → Prop}
    (h : ∀ b ∈ K, ∀ᶠ z in fiberNhds t (a, b), p z.1 z.2) :
    ∀ᶠ x in 𝓝[t] a, ∀ y ∈ K, p x y := by
  have u : ∀ᶠ x in 𝓝 a, ∀ y ∈ K, x ∈ t → p x y :=
    hK.eventually_forall_of_forall_eventually fun _ hb =>
      eventually_nhdsWithin_iff.mp (h _ hb)
  exact eventually_nhdsWithin_iff.mpr (u.mono fun _ e hx _ hy => e _ hy hx)

lemma ev_sep {α β : Type*} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {a b : β} {f g : α → β}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (ne : a ≠ b) :
    ∀ᶠ i in l, f i ≠ g i :=
  hf.prodMk_nhds hg ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds ne)

def EnumeratesSupport {ι : Type*} (w : Frame M) (a : ι → M.X) : Prop :=
  range a = TangleCategory.support w ∧ Injective a

lemma EnumeratesSupport.mem {ι : Type*} {w : Frame M} {a : ι → M.X}
    (h : EnumeratesSupport w a) (i) : a i ∈ TangleCategory.support w := h.1 ▸ mem_range_self _

lemma tends_fiberNhds_fst {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {t : Set α} {z : α × β} : Tendsto Prod.fst (fiberNhds t z) (𝓝[t] z.1) :=
  continuousWithinAt_fst.tendsto_nhdsWithin (fun _ => id)

section
variable [T2Space M.X] {ι : Type*} [Finite ι] {a : ι → P.X → M.X}

lemma enumeratesSupport_control (ct : ∀ i, ContinuousWithinAt (a i) s p)
    (e : ∀ᶠ q in 𝓝[s] p, EnumeratesSupport (w q) (fun i => a i q)) :
    ∀ᶠ z in fiberNhds s (p, x), z.2 ∈ TangleCategory.support (w z.1) ↔
      ∃ i, x = a i p ∧ z.2 = a i z.1 := by
  have sep (i : ι) : ∀ᶠ z in fiberNhds s (p, x), z.2 = a i z.1 → x = a i p := by
    by_cases h : x = a i p
    · exact Eventually.of_forall fun _ _ => h
    exact (ev_sep continuousWithinAt_snd ((ct i).tendsto.comp tends_fiberNhds_fst) h).mono
      (fun _ ne eq => (ne eq).elim)
  filter_upwards [eventually_all.mpr sep, tends_fiberNhds_fst.eventually e] with z s e
  constructor
  · intro hz
    obtain ⟨i, h⟩ := e.1.symm.subset hz
    exact ⟨i, s i h.symm, h.symm⟩
  · rintro ⟨i, _, hi⟩
    exact hi.symm ▸ e.mem i

lemma enumeratesSupport_blank (ct : ∀ i, ContinuousWithinAt (a i) s p)
    (e : ∀ᶠ q in 𝓝[s] p, EnumeratesSupport (w q) (fun i => a i q))
    (ne : ∀ i, x ≠ a i p) :
    RegularFamilyAt P M s w (p, x) :=
  regularFamilyAt_blank ((enumeratesSupport_control ct e).mono fun _ t hy =>
    let ⟨i, h, _⟩ := t.mp hy
    ne i h)

lemma enumeratesSupport_track (ha : ∀ i, SmoothGermWithin P M (a i) s p) (hp : p ∈ s)
    (e : ∀ᶠ q in 𝓝[s] p, EnumeratesSupport (w q) (fun i => a i q))
    (i : ι) :
    Tracks P s w p (a i p) (a i) :=
  ⟨rfl, ha i, (enumeratesSupport_control (fun j => (ha j).continuous hp) e).mono fun _ t =>
    t.trans ⟨fun ⟨_, h, k⟩ => ((e.self_of_nhdsWithin hp).2 h).symm ▸ k,
      fun k => ⟨i, rfl, k⟩⟩⟩

end

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma coordSelf {α : Type} (a : α → E) (b : α → F)
    (c : α → E →L[ℝ] F) (p : α) :
    inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, F) a b c p = c := by
  funext x
  erw [inTangentCoordinates_eq_mfderiv_comp (by exact trivial) (by exact trivial)]
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
  unfold mvfderiv; erw [mfderiv_id, mfderiv_id]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Vertical differential varies smoothly. -/
lemma smoothAt_deriv_slice (e : Module.finrank ℝ E = l) (f : Module.finrank ℝ F = m)
    {g : P.X × E → F} {a : P.X → E}
    (hg : SmoothAt (P.prod (.self E e)) (.self F f) g (p, a p))
    (ha : SmoothAt P (.self E e) a p) :
    SmoothAt P (vec (E →L[ℝ] F))
      (fun q => derivAt (.self E e) (.self F f) (fun y => g (q, y)) (a q)) p := by
  filter_upwards [ha, (smoothAt_id.pair ha).continuous.eventually hg] with q h H
  have h' : ContMDiffAt P.atlas.I 𝓘(ℝ, E) ∞ a q := h
  have H' : ContMDiffAt (P.atlas.I.prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (uncurry (curry g)) (q, a q) := H
  have k := H'.mfderiv (curry g) a h' (by simp)
  erw [coordSelf] at k
  exact k

lemma RegularFamilyAt.slope {e : Module.finrank ℝ E = l}
    {w : P.X → Frame (.self E e)} {a : P.X → E}
    (h : RegularFamilyAt P (.self E e) s w (p, a p)) (hp : p ∈ s)
    (ha : SmoothGermWithin P (.self E e) a s p)
    (i : ∀ᶠ q in 𝓝[s] p, a q ∈ TangleCategory.support (w q)) :
    SmoothGermWithin P (vec (E →L[ℝ] Skein.Euclidean 2)) (fun q => w q (a q)) s p := by
  obtain ⟨g, H⟩ := h
  have t := track_tendsto (ha.continuous hp) rfl
  obtain ⟨b, hb, j⟩ := ha
  refine ⟨_, smoothAt_deriv_slice e (TangleCategory.Euclidean 2).atlas.dim (g := g)
    (by rw [j.eq_of_nhdsWithin hp]; exact H.1) hb,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    t.eventually (H.near.filter_mono nhdsWithin_le_nhds), i, j] with q hq H i j
  rw [j]
  exact (H.jet hq i).2

private lemma smoothAtLR {a b : P.X → E} {c : P.X → E →L[ℝ] F}
    (ha : SmoothAt P (vec E) a p) (hb : SmoothAt P (vec E) b p)
    (hc : SmoothAt P (vec (E →L[ℝ] F)) c p) :
    SmoothAt P (vec F) (fun q => c q (a q - b q)) p := by
  filter_upwards [ha, hb, hc]
  intro q (ha : ContMDiffAt P.atlas.I 𝓘(ℝ, E) ∞ a q) (hb : ContMDiffAt P.atlas.I 𝓘(ℝ, E) ∞ b q)
    (hc : ContMDiffAt P.atlas.I 𝓘(ℝ, E →L[ℝ] F) ∞ c q)
  exact hc.clm_apply (ha.sub hb)

lemma Tracks.regularFrameAt {e : Module.finrank ℝ E = 2}
    {w : P.X → Frame (.self E e)} {a : P.X → E} {x : E}
    (h : Tracks P s w p x a) (hp : p ∈ s)
    (bij : Surjective (w p x))
    (hs : SmoothGermWithin P (vec (E →L[ℝ] Skein.Euclidean 2)) (fun q => w q (a q)) s p) :
    RegularFamilyAt P (.self E e) s w (p, x) := by
  obtain ⟨(b : P.X → E), hb, j⟩ := h.smoothWithin
  obtain ⟨(c : P.X → E →L[ℝ] Skein.Euclidean 2), hc, k⟩ := hs
  let f (z : P.X × E) := c z.1 (z.2 - b z.1)
  have hf : SmoothAt (P.prod (.self E e)) (TangleCategory.Euclidean 2) f (p, x) :=
    smoothAtLR smoothAt_snd (hb.comp smoothAt_fst) (hc.comp smoothAt_fst)
  have df (q) (y : E) :
      derivAt (.self E e) (TangleCategory.Euclidean 2) (fun v => f (q, v)) y = c q := by
    refine (d_self e (TangleCategory.Euclidean 2).atlas.dim _ _).trans ?_
    exact ((c q).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const (b q))).fderiv
  have near := localDiffeoAt_slice_near hf (hf.slice.localDiffeoAt_surjective (by
    rw [df, k.eq_of_nhdsWithin hp, h.value_eq]; exact bij) rfl)
  refine ⟨_, hf, eventually_nhdsWithin_iff.mp ?_⟩
  filter_upwards [h.support_iff, tends_fiberNhds_fst.eventually j, tends_fiberNhds_fst.eventually k,
    near.filter_mono nhdsWithin_le_nhds]
  rintro ⟨q, y⟩ test j k here
  have bij := here.bij
  erw [df] at bij
  refine ⟨Iff.trans ?_ test.symm, fun hy => ?_⟩
  · exact (map_eq_zero_iff _ bij.1).trans
      (sub_eq_zero.trans (by rw [j]; rfl))
  · have e : c q = w q y := by rw [show y = a q from test.mp hy]; exact k
    exact ⟨e ▸ bij.2, (df q y).trans e⟩

variable {e : Module.finrank ℝ E = 2}

/-- Smooth presentation by finite labels in flat coordinates. -/
structure SpotLabels (P : OpenManifold k) (s : Set P.X)
    (w : P.X → Frame (.self E e)) (p : P.X) {ι : Type*} (a : ι → P.X → E) : Prop where
  smoothWithin (i : ι) : SmoothGermWithin P (.self E e) (a i) s p
  bij (i : ι) : Surjective (w p (a i p))
  slope (i : ι) : SmoothGermWithin P (vec (E →L[ℝ] Skein.Euclidean 2)) (fun q => w q (a i q)) s p
  enumeratesSupport : ∀ᶠ q in 𝓝[s] p, EnumeratesSupport (w q) (fun i => a i q)

variable {w₂ : P.X → Frame (.self E e)}

lemma SpotLabels.regularFrameAt {ι : Type*} [Finite ι] {a : ι → P.X → E}
    (h : SpotLabels P s w₂ p a) (hp : p ∈ s) (x : E) :
    RegularFamilyAt P (.self E e) s w₂ (p, x) := by
  let : T2Space (.self E e : OpenManifold 2).X := inferInstanceAs (T2Space E)
  by_cases ex : ∃ i, x = a i p
  · obtain ⟨i, rfl⟩ := ex
    exact (enumeratesSupport_track h.smoothWithin hp h.enumeratesSupport i).regularFrameAt hp
      (h.bij i) (h.slope i)
  exact enumeratesSupport_blank (fun i => (h.smoothWithin i).continuous hp) h.enumeratesSupport
    (fun i e => ex ⟨i, e⟩)

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Skein Set Filter Function _root_.Topology _root_.Manifold TangleCategory
open scoped ContDiff

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def flat (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (h : Module.finrank ℝ E = n) (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] : OpenManifold n where
  X := M
  atlas := { E := E, dim := h, H := E, I := 𝓘(ℝ, E) }

lemma neat_sheet (h : Module.finrank ℝ E = n+2) (a : FramedSubmanifold E M n) :
    Neat (flat E h M) a.frame := by
  have hs : a.support = TangleCategory.support (M := flat E h M) a.frame := by ext; exact a.frame_ne.symm
  unfold Neat
  rw [← hs]
  have hh := a.exists_flattening_chart
  unfold SliceModel Manifold.SmoothPartialEquiv Manifold.PartialDiffeomorph.tangent at hh
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hh
  exact hh

def toSheet {h : Module.finrank ℝ E = n+2} {w : Frame (flat E h M)}
    (hw : Neat (flat E h M) w) : FramedSubmanifold E M n where
  frame := w
  support := TangleCategory.support w
  frame_zero_off_support _ hx := not_ne_iff.mp hx
  exists_flattening_chart := by
    unfold SliceModel Manifold.SmoothPartialEquiv Manifold.PartialDiffeomorph.tangent
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hw

end

end OAI.Geometry.Skein.FramedFamily
