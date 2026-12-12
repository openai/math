import OAI.Geometry.Manifold.PartialDiffeomorph
import OAI.Geometry.Manifold.TangentOrientation

/-!
An orientation assigns locally constant signs to smooth charts, related on overlaps by the sign of
the transition determinant.
-/

/-!
## Sign in smooth charts

This atlas definition avoids a topology on the orientation line.
-/

namespace OAI.Geometry.Manifold

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

universe uE uM uN uP
variable (E : Type uE) (M : Type uM) (N : Type uN) (P : Type uP)
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  [TopologicalSpace P] [ChartedSpace E P]

abbrev SmoothChart := SmoothPartialEquiv E E M E

/-- `PositiveTransition a b x` is the usual orientation check on two coordinate charts around x. -/
def PositiveTransition (a b : SmoothChart E M) (x : M) : Prop :=
  0 < ((a.symm.trans b).tangent (a x)).det

/-- An orientation assigns signs to smooth coordinate charts at each point, locally constant in
the point, and two signs agree iff the smooth transition has positive determinant. -/
structure ChartOrientation where
  positive : SmoothChart E M → M → Prop
  local_const (a : SmoothChart E M) (x : M) (hx : x ∈ a.source) :
    ∀ᶠ y in 𝓝 x, positive a y ↔ positive a x
  compatible (a b : SmoothChart E M) (x : M) (ha : x ∈ a.source) (hb : x ∈ b.source) :
    (positive a x ↔ positive b x) ↔ PositiveTransition E M a b x

variable {E M N P}

namespace PositiveTransition
variable (a b : SmoothChart E M) {x : M}

lemma of_germ (ha : x ∈ a.source) (_hb : x ∈ b.source) (h : (a : M → E) =ᶠ[𝓝 x] b) :
    PositiveTransition E M a b x := by
  have hi := a.symm.continuousAt (a.mem_target ha)
  have hb : ∀ᶠ z in 𝓝 (a x), a (a.symm z) = b (a.symm z) :=
    hi.eventually (by rwa [a.symm_apply_apply ha])
  have he : ∀ᶠ z in 𝓝 (a x), (a.symm.trans b) z = id z := by
    filter_upwards [hb, a.comp_symm_eventuallyEq_id (a.mem_target ha)] with z hz hid
    simpa only [trans_apply, ← hz, Function.comp_apply] using hid
  unfold PositiveTransition
  rw [tangent_congr _ (refl E E) he, tangent_refl]
  change 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)
  simp

end PositiveTransition

namespace ChartOrientation
variable (o : ChartOrientation E M) {a b : SmoothChart E M} {x : M}

lemma positive_congr (ha : x ∈ a.source) (hb : x ∈ b.source) (h : (a : M → E) =ᶠ[𝓝 x] b) :
    o.positive a x ↔ o.positive b x :=
  (o.compatible a b x ha hb).mpr (.of_germ a b ha hb h)

def reverse : ChartOrientation E M where
  positive a x := ¬o.positive a x
  local_const a x hx := (o.local_const a x hx).mono fun _ h => not_congr h
  compatible _ _ _ ha hb := by
    have hh := o.compatible _ _ _ ha hb
    tauto

/-- Pull orientation along a global diffeo. -/
def pull (onTarget : ChartOrientation E N) (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) :
    ChartOrientation E M where
  positive a x := onTarget.positive (f.symm.toPartialDiffeomorph.trans a) (f x)
  local_const a x hx := f.continuous.continuousAt.eventually
    (onTarget.local_const _ (f x) (by simp [hx]))
  compatible a b x ha hb := by
    rw [onTarget.compatible _ _ _ (by simp [ha]) (by simp [hb])]
    simp only [PositiveTransition, trans_apply, ofDiffeomorph_apply, Diffeomorph.symm_apply_apply]
    have hs : (( (f.symm.toPartialDiffeomorph.trans a).symm.trans
          (f.symm.toPartialDiffeomorph.trans b) : SmoothPartialEquiv E E E E) : E → E) =
          ↑(a.symm.trans b).toPartialEquiv := by
      funext z
      change b (f.symm (f (a.symm z))) = b (a.symm z)
      rw [f.symm_apply_apply]
    exact Eq.to_iff (congrArg (fun L : E →L[ℝ] E => 0 < L.det) (tangent_congr _ _
          (Filter.Eventually.of_forall (congrFun hs))))

-- Orient-preserving insertions between ambient manifolds (same model).
def PreservesOrientation (onTarget : ChartOrientation E N) (φ : SmoothPartialEquiv E E M N) :
    Prop :=
  ∀ (b : SmoothChart E N) (x : M), x ∈ φ.source → φ x ∈ b.source →
    (o.positive (φ.trans b) x ↔ onTarget.positive b (φ x))

lemma preservesOrientation_comp {o' : ChartOrientation E N} {o'' : ChartOrientation E P}
    {φ : SmoothPartialEquiv E E M N} {ψ : SmoothPartialEquiv E E N P}
    (h : o.PreservesOrientation o' φ) (h' : o'.PreservesOrientation o'' ψ) :
      o.PreservesOrientation o'' (φ.trans ψ) := by
  rintro c x ⟨hx, hy⟩ hz
  change ψ (φ x) ∈ c.source at hz
  calc
    o.positive ((φ.trans ψ).trans c) x ↔ o.positive (φ.trans (ψ.trans c)) x :=
      o.positive_congr ⟨⟨hx, hy⟩, hz⟩ ⟨hx, hy, hz⟩ (EventuallyEq.refl _ _)
    _ ↔ o'.positive (ψ.trans c) (φ x) := h _ x hx ⟨hy, hz⟩
    _ ↔ o''.positive c (ψ (φ x)) := h' c (φ x) hy hz

lemma preservesOrientation_symm {o' : ChartOrientation E N} {φ : SmoothPartialEquiv E E M N}
    (h : o.PreservesOrientation o' φ) : o'.PreservesOrientation o φ.symm := by
  rintro a y hy hx
  have hs := φ.mem_source hy
  have hr := φ.apply_symm_apply hy
  refine Iff.symm ?_
  rw [← hr]
  rw [φ.symm_apply_apply hs]
  calc
    _ ↔ o.positive (φ.trans (φ.symm.trans a)) (φ.symm y) :=
      o.positive_congr hx ⟨hs, (φ.mem_target hs), by
        change φ.symm (φ (φ.symm y)) ∈ a.source
        rwa [hr]⟩ (by
          filter_upwards [φ.symm_comp_eventuallyEq_id hs] with w hw
          change a w = a (φ.symm (φ w))
          rw [show φ.symm (φ w) = w from hw])
    _ ↔ _ := h _ _ hs ⟨φ.mem_target hs, by
      change φ.symm (φ (φ.symm y)) ∈ a.source
      rwa [hr]⟩

lemma pull_preservesOrientation (onTarget : ChartOrientation E N) (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) :
    (onTarget.pull f).PreservesOrientation onTarget f.toPartialDiffeomorph := by
  intro b x _hx hy
  change onTarget.positive _ (f x) ↔ onTarget.positive b _
  refine onTarget.positive_congr (by simp; exact hy) hy ?_
  exact Eventually.of_forall fun y => by simp

end ChartOrientation

-- Elementary determinant identities for our partial diffeos.
variable (a b : SmoothChart E E)

private lemma det_eq_comp (f g : E →L[ℝ] E) : (f.comp g).det = f.det * g.det :=
  LinearMap.det_comp _ _

private lemma det_identity : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id

lemma tangent_det_trans {x : E} (hx : x ∈ (a.trans b).source) :
    ((a.trans b).tangent x).det = (b.tangent (a x)).det * (a.tangent x).det := by
  rw [tangent_trans _ _ hx, det_eq_comp]

lemma tangent_det_ne_zero {x : E} (hx : x ∈ a.source) : (a.tangent x).det ≠ 0 := by
  have h := congrArg ContinuousLinearMap.det (a.tangent_symm_comp hx)
  rw [det_eq_comp, det_identity] at h
  intro he; rw [he, mul_zero] at h; exact zero_ne_one h

lemma tangent_det_symm {x : E} (hx : x ∈ a.source) :
    (a.symm.tangent (a x)).det = ((a.tangent x).det)⁻¹ := by
  have h := congrArg ContinuousLinearMap.det (a.tangent_symm_comp hx)
  rw [det_eq_comp, det_identity] at h
  rw [inv_eq_one_div, eq_div_iff (tangent_det_ne_zero a hx)]
  exact h

lemma continuousOn_tangent_det : ContinuousOn (fun x : E => (a.tangent x).det) a.source := by
  apply ContinuousLinearMap.continuous_det.comp_continuousOn
  have hh : ContDiffOn ℝ ∞ (a : E → E) a.source := a.contMDiffOn.contDiffOn
  have : a.tangent = fderiv ℝ (a : E → E) := by
    funext x; exact mfderiv_eq_fderiv
  rw [show (a.tangent) = _ from this]
  exact hh.continuousOn_fderiv_of_isOpen a.open_source (by simp)

namespace ChartOrientation

variable (E)
/-- The identity coordinate system is positive on a model vector space. -/
def standard : ChartOrientation E E where
  positive a x := 0 < (a.tangent x).det
  local_const a x hx := by
    have h := (continuousOn_tangent_det a).continuousAt (a.open_source.mem_nhds hx)
    rcases lt_or_gt_of_ne (tangent_det_ne_zero a hx) with hneg | hpos
    · exact (h.eventually (gt_mem_nhds hneg)).mono fun y hy => iff_of_false hy.not_gt hneg.not_gt
    · exact (h.eventually (lt_mem_nhds hpos)).mono fun y hy => iff_of_true hy hpos
  compatible a b x ha hb := by
    unfold PositiveTransition
    rw [tangent_det_trans _ _ (show a x ∈ (a.symm.trans b).source from
      ⟨a.mem_target ha, by change a.symm (a x) ∈ b.source; rwa [a.symm_apply_apply ha]⟩), tangent_det_symm _ ha, a.symm_apply_apply ha]
    rcases lt_or_gt_of_ne (tangent_det_ne_zero a ha) with hn | hn <;>
      rcases lt_or_gt_of_ne (tangent_det_ne_zero b hb) with hm | hm
    · exact iff_of_true (iff_of_false hn.not_gt hm.not_gt)
        (mul_pos_of_neg_of_neg hm (inv_lt_zero.mpr hn))
    · exact iff_of_false (fun h => hn.not_gt (h.mpr hm))
        (mul_neg_of_pos_of_neg hm (inv_lt_zero.mpr hn)).not_gt
    · exact iff_of_false (fun h => hm.not_gt (h.mp hn))
        (mul_neg_of_neg_of_pos hm (inv_pos.mpr hn)).not_gt
    · exact iff_of_true (iff_of_true hn hm) (mul_pos hm (inv_pos.mpr hn))

variable {E} (o : ChartOrientation E M)

lemma chart_preservesOrientation (a : SmoothChart E M) (ha : ∀ x ∈ a.source, o.positive a x) :
    o.PreservesOrientation (standard E) a := by
  intro b x hx hy
  have hh := o.compatible a (a.trans b) x hx ⟨hx, hy⟩
  change o.positive (a.trans b) x ↔ 0 < (b.tangent (a x)).det
  unfold PositiveTransition at hh
  have he : ∀ᶠ z in 𝓝 (a x), (a.symm.trans (a.trans b)) z = b z := by
    filter_upwards [a.comp_symm_eventuallyEq_id (a.mem_target hx)] with z hz
    simp only [trans_apply, show a (a.symm z) = z from hz]
  rw [tangent_congr _ _ he] at hh
  simpa only [ha x hx, true_iff] using hh

lemma chart_preservesOrientation_iff (a : SmoothChart E M) :
    o.PreservesOrientation (standard E) a ↔ ∀ x ∈ a.source, o.positive a x := by
  refine ⟨fun h x hx => ?_, o.chart_preservesOrientation a⟩
  have hh := h (refl E E) x hx (by trivial)
  have hs : (standard E).positive (refl E E) (a x) := by
    change 0 < _
    rw [tangent_refl, det_identity]
    simp
  refine (o.positive_congr (a := a.trans (refl E E)) (b := a) ⟨hx, by trivial⟩ hx ?_).mp (hh.mpr hs)
  exact EventuallyEq.refl _ _

lemma positive_trans_negative_det_iff (a : SmoothChart E M) (x : M) (hx : x ∈ a.source)
    (d : E ≃L[ℝ] E) (hd : d.toContinuousLinearMap.det < 0) :
    o.positive (a.trans (ofLinearEquiv d)) x ↔ ¬o.positive a x := by
  have hh := o.compatible a (a.trans (ofLinearEquiv d)) x hx ⟨hx, by simp⟩
  have he : ∀ᶠ z in 𝓝 (a x), (a.symm.trans (a.trans (ofLinearEquiv d))) z = ofLinearEquiv d z := by
    filter_upwards [a.comp_symm_eventuallyEq_id (a.mem_target hx)] with z hz
    simp only [trans_apply, show a (a.symm z) = z from hz]
  unfold PositiveTransition at hh
  rw [tangent_congr _ _ he, tangent_ofLinearEquiv] at hh
  have hh' := hd.not_gt
  tauto

lemma positive_iff_of_isPreconnected {s : Set M} (hs : IsPreconnected s) (a : SmoothChart E M)
    (hsa : s ⊆ a.source)
    {x y : M} (hx : x ∈ s) (hy : y ∈ s) :
    o.positive a x ↔ o.positive a y := by
  let U := {x | x ∈ a.source ∧ o.positive a x}
  let V := {x | x ∈ a.source ∧ ¬o.positive a x}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun z ⟨hz, hp⟩ => by
    filter_upwards [a.open_source.mem_nhds hz, o.local_const a z hz] with w hw he
    exact ⟨hw, he.mpr hp⟩
  have hV : IsOpen V := isOpen_iff_mem_nhds.mpr fun z ⟨hz, hp⟩ => by
    filter_upwards [a.open_source.mem_nhds hz, o.local_const a z hz] with w hw he
    exact ⟨hw, hp ∘ he.mp⟩
  have hs' : s ⊆ U ∪ V := by
    intro z hz
    by_cases hp : o.positive a z
    · exact Or.inl ⟨hsa hz, hp⟩
    · exact Or.inr ⟨hsa hz, hp⟩
  have aux : ∀ u ∈ s, ∀ v ∈ s, o.positive a u → o.positive a v := by
    intro u hu v hv hp
    by_contra hn
    obtain ⟨w, _, ⟨_, hw⟩, _, hnw⟩ :=
      hs U V hU hV hs' ⟨u, hu, hsa hu, hp⟩ ⟨v, hv, hsa hv, hn⟩
    exact hnw hw
  exact ⟨aux x hx y hy, aux y hy x hx⟩

lemma exists_positive_chart [PreconnectedSpace E] (a : SmoothChart E M) (ht : a.target = Set.univ)
    (d : E ≃L[ℝ] E) (hd : d.toContinuousLinearMap.det < 0) :
    ∃ b : SmoothChart E M, b.source = a.source ∧ b.target = a.target ∧ o.PreservesOrientation
      (standard E) b := by
  have hs : IsPreconnected a.source := by
    have hh : a.symm '' (Set.univ : Set E) = a.source := by
      ext z
      constructor
      · rintro ⟨w, _, rfl⟩
        exact a.mem_source (by simp [ht])
      · intro hz
        exact ⟨a z, mem_univ _, a.symm_apply_apply hz⟩
    rw [← hh]
    exact isPreconnected_univ.image _ (ht ▸ continuousOn a.symm)
  by_cases hh : ∀ x ∈ a.source, o.positive a x
  · exact ⟨a, rfl, rfl, o.chart_preservesOrientation a hh⟩
  · push Not at hh
    obtain ⟨y, hy, neg⟩ := hh
    refine ⟨a.trans (ofLinearEquiv d), by simp, by simp [ht], o.chart_preservesOrientation _ ?_⟩
    rintro x ⟨hx, _⟩
    exact (o.positive_trans_negative_det_iff a x hx d hd).mpr
      fun hp => neg ((o.positive_iff_of_isPreconnected hs a Subset.rfl hx hy).mp hp)

end ChartOrientation

end

end OAI.Geometry.Manifold

/-! ## Supplying the `ChartOrientation` in the signed presentation -/

namespace OAI.Geometry.Manifold.ChartOrientation

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph _root_.Manifold
open ExoticSphere TangentOrientation

noncomputable section

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
   [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ}

private abbrev PositiveChart (F : AtlasOrientation 𝓘(ℝ, E) M n) (o : Orientation ℝ E (Fin n))
    (a : SmoothChart E M) (x : M) :=
  ∃ hx : x ∈ a.source, map (a.tangentIso hx) n (F.field x) = o

private lemma positiveChart_iff_of_transition (F : AtlasOrientation 𝓘(ℝ, E) M n)
    (o : Orientation ℝ E (Fin n))
    (a b : SmoothChart E M) (x : M) (p : x ∈ a.source) (q : x ∈ b.source) :
    (PositiveChart F o a x ↔ PositiveChart F o b x) ↔ PositiveTransition E M a b x := by
  let A := map (a.tangentIso p) n (F.field x)
  let B := map (b.tangentIso q) n (F.field x)
  have h1 : PositiveChart F o a x ↔ A = o := ⟨fun ⟨_, e⟩ => e, (⟨p,·⟩)⟩
  have h2 : PositiveChart F o b x ↔ B = o := ⟨fun ⟨_, e⟩ => e, (⟨q,·⟩)⟩
  have h3 : a x ∈ (a.symm.trans b).source := ⟨a.mem_target p, by
    change a.symm (a x) ∈ b.source
    rwa [a.symm_apply_apply p]⟩
  let T := (a.symm.trans b).tangentIso h3
  have h4 : B = map T n A := by
    have eq : b.tangentIso q = (a.tangentIso p).trans T := by
      ext y
      change b.tangent x y = (a.symm.trans b).tangent _ (a.tangent x y)
      rw [tangent_trans _ _ h3, ContinuousLinearMap.comp_apply, a.symm_apply_apply p,
          show a.symm.tangent _ (a.tangent x y) = y from DFunLike.congr_fun (a.tangent_symm_comp p) y]
    dsimp only [B, A]; rw [eq, map_trans]
  have h5 : ((A = o ↔ B = o) ↔ B = A) := by
    constructor
    · intro e
      by_cases g : A = o
      · exact (e.mp g).trans g.symm
      have i := Orientation.eq_or_eq_neg A o (by simp [F.finrank_eq]); have j := Orientation.eq_or_eq_neg B o (by simp [F.finrank_eq])
      exact (j.resolve_left (mt e.mpr g)).trans (i.resolve_left g).symm
    rintro e; rw [e]
  rw [h1, h2, h5, h4]
  exact Orientation.map_eq_iff_det_pos A T.toLinearEquiv (by simp [F.finrank_eq])

omit [FiniteDimensional ℝ E] in
private lemma locally_constant_positiveChart (F : AtlasOrientation 𝓘(ℝ, E) M n)
    (o : Orientation ℝ E (Fin n))
    (x : M) : ∀ᶠ y in 𝓝 x, PositiveChart F o (ofChartAt E M x) y ↔ PositiveChart F o
      (ofChartAt E M x) x := by
  let a := ofChartAt E M x
  have same y (e : y ∈ (ofChartAt E M x).source) (h : y ∈ chartDomain 𝓘(ℝ, E) x) :
      toChart h = a.tangentIso e := by
    apply ContinuousLinearEquiv.ext
    funext p
    exact DFunLike.congr_fun (toChart_eq_mfderiv h) p
  filter_upwards [a.open_source.mem_nhds (mem_ofChartAt_source _ _ _), extChartAt_source_mem_nhds
      (I := 𝓘(ℝ, E)) x,
    F.locally_constant x x (mem_extChartAt_source ..)] with y h k e
  have v :
      map ((ofChartAt E M x).tangentIso h) n (F.field y) = map ((ofChartAt E M x).tangentIso
          (mem_ofChartAt_source _ _ _)) n (F.field x) := by
    change map (a.tangentIso h) _ _ = map (a.tangentIso _) _ _
    rw [← same _ h k, ← same x (mem_ofChartAt_source ..) (mem_extChartAt_source ..)]
    exact e k
  exact ⟨fun ⟨_, g⟩ => ⟨mem_ofChartAt_source .., v.symm.trans g⟩, fun ⟨_, g⟩ => ⟨h, v.trans g⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private lemma locally_constant_transitionPos (a b : SmoothChart E M) (x : M) (p : x ∈ a.source)
    (q : x ∈ b.source) :
    ∀ᶠ y in 𝓝 x, PositiveTransition E M a b y ↔ PositiveTransition E M a b x := by
  let c := a.symm.trans b
  suffices h : ∀ᶠ z in 𝓝 (a x), 0 < (c.tangent z).det ↔ 0 < (c.tangent (a x)).det from
    (a.continuousAt p).eventually h
  have u : a x ∈ c.source := ⟨a.mem_target p, by
    change a.symm (a x) ∈ b.source
    rwa [a.symm_apply_apply p]⟩
  exact (standard E).local_const c _ u

def ofTangentOrientation (F : AtlasOrientation 𝓘(ℝ, E) M n) : ChartOrientation E M :=
 let o := Classical.choice (nonempty_modelOrientation F.finrank_eq)
 { positive := PositiveChart F o
   compatible := positiveChart_iff_of_transition F o
   local_const := by
     intro a x p; let b := ofChartAt E M x
     filter_upwards [a.open_source.mem_nhds p, b.open_source.mem_nhds (mem_ofChartAt_source ..),
         locally_constant_positiveChart F o x, locally_constant_transitionPos a b x p (mem_ofChartAt_source ..)] with y u v k h
     have l := positiveChart_iff_of_transition F o a b x p (mem_ofChartAt_source ..)
     have j := positiveChart_iff_of_transition F o a b y u v
     change PositiveChart F o b y ↔ PositiveChart F o b x at k
     tauto }

end

end OAI.Geometry.Manifold.ChartOrientation

namespace OAI.Geometry.Manifold.ChartOrientation

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph _root_.Manifold
open ExoticSphere TangentOrientation
noncomputable section

local notation "J" e => 𝓘(ℝ,e)
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace M] [ChartedSpace E M] [IsManifold (J E) ∞ M] {n : ℕ}

variable (o : ChartOrientation E M)
-- Reference orientation(r) of tangent of model space.
variable (r : ModelOrientation E n)

open Classical in

def rayAt (a : SmoothChart E M) {x} (h : x ∈ a.source) :=
  (map (a.tangentIso h) n).symm (if o.positive a x then r else -r)

variable (dim : Module.finrank ℝ E = n)
include dim
omit [IsManifold (J E) ∞ M] in
lemma rayAt_eq_iff (a : SmoothChart E M) {x} (h : x ∈ a.source) (y : ModelOrientation E n) :
    rayAt o r a h = y ↔ (o.positive a x ↔ map (a.tangentIso h) n y = r) := by
  classical
  unfold rayAt
  rw [Equiv.symm_apply_eq]
  let K := map (a.tangentIso h) n y
  by_cases h : o.positive a x
  · simp [h, eq_comm]
  simp only [h, ↓reduceIte, false_iff]
  constructor
  · rintro H i; exact Module.Ray.ne_neg_self r (i.symm.trans H.symm)
  intro i; exact ((Orientation.eq_or_eq_neg K r (by simp [dim])).resolve_left i).symm

-- `PositiveTransition` already symmetric under o, but use direct chart test from tangent.
omit [IsManifold (J E) ∞ M] in
private lemma eq_iff_transitionPos {a b : SmoothChart E M} {x} (ha : x ∈ a.source)
    (hb : x ∈ b.source)
    (y : ModelOrientation E n) :
    (map (a.tangentIso ha) n y = r ↔ map (b.tangentIso hb) n y = r) ↔
      PositiveTransition E M a b x := by
  let Z := map (a.tangentIso ha) n y
  let U := map (b.tangentIso hb) n y
  have h₃ : a x ∈ (a.symm.trans b).source := ⟨a.mem_target ha, by
    change a.symm (a x) ∈ b.source; rwa [a.symm_apply_apply ha]⟩
  let M := (a.symm.trans b).tangentIso h₃
  have h₄ : U = map M n Z := by
    dsimp only [U, Z]
    rw [map_trans]; congr 2
    ext w
    change b.tangent x w = (a.symm.trans b).tangent _ (a.tangent x w)
    rw [tangent_trans _ _ h₃, ContinuousLinearMap.comp_apply, a.symm_apply_apply ha,
       show a.symm.tangent _ (a.tangent x w) = w from DFunLike.congr_fun (a.tangent_symm_comp ha) w]
  have e : (Z = r ↔ U = r) ↔ U = Z := by
    constructor
    · intro i
      by_cases h : Z = r
      · exact (i.mp h).trans h.symm
      have H := (Orientation.eq_or_eq_neg U r (by simp [dim])).resolve_left (mt i.mpr h)
      exact H.trans ((Orientation.eq_or_eq_neg Z r (by simp [dim])).resolve_left h).symm
    intro h; rw [h]
  change (Z = r ↔ U = r) ↔ _
  rw [e, h₄]; exact Orientation.map_eq_iff_det_pos Z M.toLinearEquiv (by simp [dim])

omit [IsManifold (J E) ∞ M] in
theorem rayAt_eq {a b : SmoothChart E M} {x} (ha : x ∈ a.source) (hb : x ∈ b.source) :
    rayAt o r a ha = rayAt o r b hb := by
  rw [rayAt_eq_iff o r dim a ha]
  have l := (o.compatible a b x ha hb)
  have i := eq_iff_transitionPos r dim ha hb (rayAt o r b hb)
  have k := (rayAt_eq_iff o r dim b hb (rayAt o r b hb)).1 rfl
  tauto

omit dim in
omit [FiniteDimensional ℝ E] in
private lemma exists_chart_tangentIso {x i : M} (h : x ∈ chartDomain (J E) i) :
    ∃ j : x ∈ (ofChartAt E M i).source, toChart h = (ofChartAt E M i).tangentIso j := by
  have l : x ∈ (ofChartAt E M i).source := by rw [chartDomain,extChartAt_source] at h; exact h
  refine ⟨l, ?_⟩
  ext y; exact DFunLike.congr_fun (toChart_eq_mfderiv h) y

/-- `AtlasOrientation` calibrated relative to model's chosen positive face `r`. -/
def tangentOrientation : AtlasOrientation (J E) M n :=
 AtlasOrientation.ofLocal dim (fun x => rayAt o r (ofChartAt E M x) (mem_ofChartAt_source E M x))
   (by
   intro x
   refine ⟨x, mem_extChartAt_source x, ?_⟩
   -- Compare through here charts.
   filter_upwards [o.local_const (ofChartAt E M x) x (mem_ofChartAt_source E M x)] with y H h
   obtain ⟨p, hp⟩ := exists_chart_tangentIso (E := E) (i := x) h
   obtain ⟨q, hq⟩ := exists_chart_tangentIso (E := E) (x := x) (i := x) (mem_extChartAt_source x)
   rw [hp, hq, rayAt_eq o r dim (mem_ofChartAt_source E M y) p]
   simp only [rayAt, Equiv.apply_symm_apply]
   classical
   split <;> split <;> tauto)

lemma positive_iff {a : SmoothChart E M} {x} (h : x ∈ a.source) : o.positive a x ↔
    map (a.tangentIso h) n ((tangentOrientation o r dim).field x) = r :=
  (rayAt_eq_iff o r dim a h _).1 (rayAt_eq o r dim h (mem_ofChartAt_source ..) : rayAt o r a h = _)

lemma chart_preserves (a : SmoothChart E M) (x) (h : x ∈ a.source) :
    AtlasOrientation.PreservesAt (tangentOrientation o r dim)
      (AtlasOrientation.VectorSpace.constant dim r) (f := a)
      (a.isLocalDiffeomorphAt _ _ _ h) ↔ o.positive a x := by
  unfold AtlasOrientation.PreservesAt
  have p : AtlasOrientation.derivativeEquiv (a.isLocalDiffeomorphAt _ _ _ h) = a.tangentIso h := by
    apply DFunLike.ext; intro z; rfl
  rw [p]; exact (positive_iff o r dim h).symm

variable {N : Type} [TopologicalSpace N] [ChartedSpace E N] [IsManifold (J E) ∞ N]
variable (t : ChartOrientation E N)

theorem preserves_of_positive {a : SmoothPartialEquiv E E M N} {x} (p : x ∈ a.source) :
    AtlasOrientation.PreservesAt (tangentOrientation o r dim) (tangentOrientation t r dim) (f := a)
      (a.isLocalDiffeomorphAt _ _ _ p) ↔
      (let b := ofChartAt E N (a x); o.positive (a.trans b) x ↔ t.positive b (a x)) := by
  let w := (a.isLocalDiffeomorphAt _ _ _ p)
  let b := ofChartAt E N (a x)
  have Eq : ∀ (b : SmoothChart E N) (h : a x ∈ b.source),
      (a.trans b).tangentIso (x := x) ⟨p, h⟩ = (a.tangentIso p).trans (b.tangentIso h) := by
    intro b h; apply DFunLike.ext; intro v; exact DFunLike.congr_fun (tangent_trans _ _ (show x ∈ (a.trans b).source from ⟨p, h⟩)) v
  have T : AtlasOrientation.derivativeEquiv w = a.tangentIso p := by apply DFunLike.ext; intro x; rfl
  unfold AtlasOrientation.PreservesAt
  rw [T]
  have V : a x ∈ b.source := mem_ofChartAt_source ..
  change _ ↔ (o.positive (a.trans b) x ↔ t.positive b _)
  rw [positive_iff o r dim (a := a.trans b) (x := x) ⟨p, V⟩, Eq b V, ← map_trans]
  let K := map (a.tangentIso p) n (((tangentOrientation o r dim).field x))

  change K = _ ↔ _
  constructor
  · intro h; rw [show map (a.tangentIso p) n ((tangentOrientation o r dim).field x) = _ from h]; exact (positive_iff t r dim V).symm
  exact fun i => ((rayAt_eq_iff t r dim b V K).2 i.symm).symm

theorem preserves_iff (a : SmoothPartialEquiv E E M N) :
    (∀ (x) (p : x ∈ a.source), AtlasOrientation.PreservesAt (tangentOrientation o r dim)
        (tangentOrientation t r dim) (f := a)
      (a.isLocalDiffeomorphAt _ _ _ p)) ↔ o.PreservesOrientation t a := by
  constructor
  · intro h b x p q
    have e : AtlasOrientation.derivativeEquiv (a.isLocalDiffeomorphAt _ _ _ p) = a.tangentIso p := by apply DFunLike.ext; intro v; rfl
    have H :
        map (AtlasOrientation.derivativeEquiv (a.isLocalDiffeomorphAt _ _ _ p)) n
          ((tangentOrientation o r dim).field x) = _ := h x p
    rw [e] at H
    have eq' :
        (a.trans b).tangentIso (x := x) ⟨p, q⟩ = (a.tangentIso p).trans (b.tangentIso q) := by
      apply DFunLike.ext; intro v; exact DFunLike.congr_fun (tangent_trans _ _ (show x ∈ (a.trans b).source from ⟨p, q⟩)) v
    rw [positive_iff o r dim (a := a.trans b) (x := x) ⟨p, q⟩, positive_iff t r dim q, eq',
        ← map_trans, H]
  intro h x p; exact (preserves_of_positive o r dim t p).mpr (h _ x p (mem_ofChartAt_source ..))

end

end OAI.Geometry.Manifold.ChartOrientation
