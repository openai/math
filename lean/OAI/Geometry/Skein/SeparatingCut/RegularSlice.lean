import OAI.Geometry.Skein.SeparatingCut.AmbientIsotopy
import OAI.Geometry.Skein.SeparatingCut.LevelChart

/-!
A transverse level of a framed sheet gives a framed link. A supported ambient isotopy straightens
the frame to product form near the level.
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient} {A B C D : Set S.X}
namespace SmoothFamily

/-- Joint support inside A. -/
def Inside (γ : SmoothFamily S) (A : Set S.X) : Prop :=
  ∀ x ∉ A, ∀ᶠ y in 𝓝 x, ∀ t, (γ.step t).f y = y

variable {γ β : SmoothFamily S}

namespace Inside

lemma isotopicIn (k : Inside γ A) (a : γ.step 0 = PositiveDiffeomorph.refl S) :
    (γ.step 1).IsotopicIn A :=
  SmoothFamily.isotopicIn a k

lemma each (k : Inside γ A) (t : ℝ) : (γ.step t).SupportedIn A :=
  fun x p => (k x p).mono fun _ h => h t

lemma still {g : PositiveDiffeomorph S} (h : g.SupportedIn A) : Inside (SmoothFamily.still g) A :=
  fun x p => (h x p).mono fun _ k _ => k

lemma symm (h : Inside γ A) : Inside γ.symm A := by
  intro x p
  filter_upwards [h x p] with y q t
  exact (congrArg (γ.step t).f.symm (q t).symm).trans ((γ.step t).f.symm_apply_apply _)

lemma trans (h : Inside γ A) (g : Inside β A) : Inside (γ.trans β) A := by
  intro x p
  filter_upwards [h x p, g x p] with y k j t
  change (β.step t).f ((γ.step t).f y) = y
  rw [k, j]

lemma mono (h : Inside γ A) (e : A ⊆ B) : Inside γ B := fun x p => h x (mt (fun m => e m) p)

lemma reparam {f h} (k : Inside γ A) : Inside (γ.reparam f h) A :=
  fun x p => (k x p).mono fun _ v _ => v _

end Inside

lemma fragment (h : Inside γ C) (u : IsClosed A) (v : IsClosed B) (q : Disjoint A B) (t : ℝ) :
    ∀ᶠ w in 𝓝 t, ∃ m n : PositiveDiffeomorph S,
      m.IsotopicIn (C \ A) ∧ n.IsotopicIn (C \ B) ∧
      (γ.step t).trans m = (γ.step w).trans n := by
  obtain ⟨k, b, _, qa, qb⟩ := Manifold.exists_smooth_cutoff (𝓡 4) v u q.symm
  let τ (p : ℝ × S.X) := towards t p.1 (k p.2)
  let ρ := (SmoothFamily.still (γ.step t).symm).trans γ
  have r : Inside ρ C := (Inside.still (h.symm.each t)).trans h
  have e : ρ.step t = PositiveDiffeomorph.refl S := PositiveDiffeomorph.symm_trans _
  let f (p : ℝ × S.X) := (ρ.step (τ p)).f p.2
  have sm : ContMDiff (TimeProductModel AmbientSpace) (𝓡 4) ∞ f := by
    have r : ContMDiff (TimeProductModel AmbientSpace) 𝓘(ℝ, ℝ) ∞ τ :=
      contMDiff_const.add ((b.comp contMDiff_snd).smul (contMDiff_fst.sub contMDiff_const))
    exact ρ.smooth.comp (r.prodMk contMDiff_snd)
  have d (x) : f (t,x) = x := by simp [f,τ,towards,e,PositiveDiffeomorph.refl]
  filter_upwards [FamilyInverse.exists_local_route (fun _ => Eventually.of_forall sm) d] with w m
  obtain ⟨β, z, l⟩ := m
  let Φ := ρ.reparam _ (smoothInterpolate_smooth t w)
  let Γ := Φ.trans β.symm
  have z' : β.symm.step 0 = PositiveDiffeomorph.refl S := by rw [SmoothFamily.symm]; dsimp only; rw [z]; rfl
  have a : Inside β (C \ B) := by
    intro x p
    by_cases g : x ∈ C
    · filter_upwards [qa x (Classical.byContradiction fun m => p ⟨g, m⟩)] with y j s
      rw [l]; unfold f τ towards; rw [j, zero_mul, add_zero, e]; rfl
    filter_upwards [r x g] with y j s
    rw [l]; exact j _
  refine ⟨Γ.step 1, β.symm.step 1, ?_, a.symm.isotopicIn z', ?_⟩
  · apply SmoothFamily.isotopicIn
    · change (ρ.step (smoothInterpolate _ _ _)).trans (β.symm.step 0) = _
      rw [z', smoothInterpolate_zero, e, PositiveDiffeomorph.refl_trans]
    intro x p
    by_cases g : x ∈ C
    · filter_upwards [qb x (Classical.byContradiction fun m => p ⟨g, m⟩)] with y j s
      have t' : (β.step s).f y = (Φ.step s).f y := by rw [l]; unfold f τ towards; rw [j]; simp; rfl
      show (β.step s).f.symm ((Φ.step s).f y) = y
      rw [← t', Diffeomorph.symm_apply_apply]
    exact (r.reparam.trans (a.symm.mono sdiff_subset) (β := β.symm)) x g
  · change (γ.step t).trans (((γ.step t).symm.trans (γ.step (smoothInterpolate t w 1))).trans _) = _
    simp [← PositiveDiffeomorph.trans_assoc]

variable (γ)

open Classical in
/-- Angular restriction by open support, auxiliary to constructing a move. -/
def cutOff (A : Set S.X) (p : ℝ × S.X) := if p.2 ∈ A then (γ.step p.1).f p.2 else p.2

variable {γ}
namespace Inside

variable (u : IsOpen A) (v : IsOpen B) (d : Disjoint A B)
    (g : Inside γ (A ∪ B))
    (e : γ.step 0 = PositiveDiffeomorph.refl S)
include u v g d

include e in
lemma keeps (t : ℝ) : MapsTo (γ.step t).f A A := by
  intro x hx
  let k := fun s : ℝ => (γ.step s).f x
  have h : Continuous k := γ.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have c : IsPreconnected (range k) := isPreconnected_range h
  have m : range k ⊆ A := IsPreconnected.subset_left_of_subset_union u v d
    (by rintro y ⟨s, rfl⟩; exact (g.each s).mapsTo Subset.rfl (Or.inl hx))
    ⟨x, ⟨0, by dsimp [k]; rw [e]; rfl⟩, hx⟩ c
  exact m (mem_range_self t)

omit u in
lemma cutOff_out (x : S.X) (h : x ∉ A) : ∀ᶠ y in 𝓝 x, ∀ t, γ.cutOff A (t, y) = y := by
  by_cases p : x ∈ B
  · filter_upwards [v.mem_nhds p] with y j t
    exact ite_eq_right (Set.disjoint_right.mp d j)
  filter_upwards [g x (show x ∉ A∪B from fun s => p (s.resolve_left h))] with y j t
  unfold cutOff; split <;> first | exact j t | rfl

include e in
lemma cancel (t : ℝ) (x : S.X) : γ.symm.cutOff A (t, γ.cutOff A (t, x)) = x := by
  classical by_cases p : x ∈ A
  · rw [show γ.cutOff A (t, x) = (γ.step t).f x from ite_eq_left p]
    exact (ite_eq_left (g.keeps u v d e t p)).trans ((γ.step t).f.symm_apply_apply _)
  rw [(g.cutOff_out v d x p).self_of_nhds t]; exact ite_eq_right p

lemma cutOff_smooth (t : ℝ) (x : S.X) :
    ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 4) ∞ (γ.cutOff A) (t, x) := by
  by_cases p : x ∈ A
  · apply (γ.smooth (t, x)).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd (p := (t, x))|>.eventually (u.mem_nhds p)] with y j
    exact ite_eq_left j
  apply contMDiff_snd.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd (p := (t, x))|>.eventually (g.cutOff_out v d x p)] with y j
  exact j _

include e in
lemma cutOff_route : ∃ δ : SmoothFamily S, δ.step 0 = PositiveDiffeomorph.refl S ∧ Inside δ A ∧
    ∀ t x, (δ.step t).f x = γ.cutOff A (t, x) := by
  have z : γ.symm.step 0 = PositiveDiffeomorph.refl S := by rw [SmoothFamily.symm]; dsimp only; rw [e]; rfl
  let k : ∀ t, FamilyInverse AmbientSpace (γ.cutOff A) (γ.symm.cutOff A) t := fun t => {
    gf := g.cancel u v d e t
    fg := g.symm.cancel u v d z t
    smooth := g.cutOff_smooth u v d t
    inverse_smooth := g.symm.cutOff_smooth u v d t }
  have i (x) : γ.cutOff A (0,x) = x := by unfold cutOff; dsimp; rw [e]; split <;> rfl
  exact ⟨FamilyInverse.route k i, FamilyInverse.route_start k i, g.cutOff_out v d, fun _ _ => rfl⟩

end Inside
end SmoothFamily
namespace PositiveDiffeomorph.IsotopicIn

lemma route {m : PositiveDiffeomorph S} (q : m.IsotopicIn A) :
    ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl _ ∧ γ.step 1 = m ∧ γ.Inside A := by
  obtain ⟨h, u⟩ := q
  exact ⟨⟨fun t => ⟨_, positive_step S.orientation h t⟩, h.smooth, h.smooth_inv⟩,
      PositiveDiffeomorph.ext h.starts, PositiveDiffeomorph.ext h.ends, u⟩

lemma separated (u : IsOpen A) (v : IsOpen B) (g : Disjoint A B) {m : PositiveDiffeomorph S}
    (k : m.IsotopicIn (A∪ B)) :
    ∃ i j : PositiveDiffeomorph S, i.IsotopicIn A ∧ j.IsotopicIn B ∧ m = i.trans j := by
  obtain ⟨γ, z, rfl, t⟩ := k.route
  obtain ⟨ι, e, h, l⟩ := t.cutOff_route u v g z
  have q : γ.Inside (B∪A) := union_comm A B ▸ t
  obtain ⟨κ, f, w, b⟩ := q.cutOff_route v u g.symm z
  classical
  refine ⟨_, _, h.isotopicIn e, w.isotopicIn f, PositiveDiffeomorph.ext
      (Diffeomorph.ext fun x => ?_)⟩
  by_cases p : x ∈ A
  · rw [PositiveDiffeomorph.trans_apply, l, b, SmoothFamily.cutOff, SmoothFamily.cutOff]; dsimp; rw [ite_eq_left p, ite_eq_right (Set.disjoint_left.mp g (t.keeps u v g z 1 p))]
  have d : (ι.step 1).f x = x := (h.each 1).apply p
  rw [PositiveDiffeomorph.trans_apply, d, b]
  by_cases k : x ∈ B
  · exact (ite_eq_left k).symm
  rw [show γ.cutOff B (1, x) = x from ite_eq_right k]; exact (t.each 1).apply (fun m => k (m.resolve_left p))

end PositiveDiffeomorph.IsotopicIn

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut.Straightening

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {P Q M N : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [TopologicalSpace M] [ChartedSpace P M]
      [TopologicalSpace N]
    [ChartedSpace Q N] {f g : ℝ × M → M} {V U : Set M} {K : Set N}

namespace FixedOff
variable (k : FixedOff f V) (e : ∀ t, FamilyInverse P f g t)
include k e
lemma inverse : FixedOff g V := fun x hx s => by simpa only [k x hx] using (e s).gf x

lemma mapsTo (s : ℝ) (a : V ⊆ U) : MapsTo (e s).diffeo U U := by
  intro x hx; by_contra p; change f (s, x) ∉ U at p
  have a := k.inverse e _ (fun m => p (a m)) s
  rw [(e s).gf] at a; exact p (a ▸ hx)

end FixedOff

variable (c : Manifold.SmoothPartialEquiv P Q M N)

open Classical in
/-- Shift in a chart based on shift of its source. -/
def onChart (f : ℝ × M → M) (x : ℝ × N) := if x.2 ∈ c.target then c (f (x.1, c.symm x.2)) else x.2

namespace onChart
variable (k : IsCompact V) (h : V ⊆ c.source) (a : FixedOff f V) (e : ∀ t, FamilyInverse P f g t)

lemma apply {x : M} (m : x ∈ c.source) (s : ℝ) : onChart c f (s, c x) = c (f (s, x)) := by
  simp [onChart, c.mem_target m, m]

lemma atZero (d : ∀ x, f (0, x) = x) (x : N) : onChart c f (0, x) = x := by
  unfold onChart; dsimp; split
  · rename_i p; rw [d, c.apply_symm_apply p]
  rfl
include a
lemma fixed_off_image : FixedOff (onChart c f) (c '' V) := by
  intro x p s; unfold onChart; dsimp; split
  · rename_i b; rw [a _ (show c.symm x ∉ V from fun i => p ⟨_, i, c.apply_symm_apply b⟩), c.apply_symm_apply b]
  rfl

include e h
lemma inverse_apply (s : ℝ) (x : N) : onChart c g (s, onChart c f (s, x)) = x := by
  by_cases p : x ∈ c.target
  · rw [← c.apply_symm_apply p, apply c (c.mem_source p),
      apply c (x := f (s, c.symm x)) ((a.mapsTo e s h) (c.mem_source p)), (e s).gf]
  exact (congrArg (fun y => onChart c g (s, y)) (ite_eq_right p)).trans (ite_eq_right p)

include k
lemma regular [T2Space N] (z : ℝ × N) :
    ContMDiffAt (TimeProductModel Q) 𝓘(ℝ, Q) ∞ (onChart c f) z := by
  by_cases p : z.2 ∈ c.target
  · let g (z : ℝ × N) := (z.1, c.symm z.2)
    have d : ContMDiffAt (TimeProductModel Q) (TimeProductModel P) ∞ g z :=
      contMDiff_fst.contMDiffAt.prodMk
      ((c.symm.contMDiffAt p).comp z contMDiff_snd.contMDiffAt)
    have v : f (g z) ∈ c.source := a.mapsTo e z.1 h (c.mem_source p)
    apply ((c.contMDiffAt v).comp z (((e z.1).smooth (g z).2).comp z d)).congr_of_eventuallyEq
    filter_upwards [(continuousAt_snd (p := z)).eventually (c.open_target.mem_nhds p)] with y hy; exact ite_eq_left hy
  have m : z.2∉ c '' V := by rintro ⟨x,v,q⟩; exact p (q ▸ c.mem_target (h v))
  apply contMDiff_snd.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [(continuousAt_snd (p := z)).eventually
      ((k.image_of_continuousOn (c.continuousOn.mono h)).isClosed.isOpen_compl.mem_nhds m)] with y
    hy
  exact fixed_off_image c a y.2 hy y.1

lemma transfer [T2Space N] (s : ℝ) : FamilyInverse Q (onChart c f) (onChart c g) s := by
  let d : ∀ t, FamilyInverse P g f t :=
    fun t => ⟨(e t).fg, (e t).gf, (e t).inverse_smooth, (e t).smooth⟩
  exact ⟨inverse_apply c h a e s, inverse_apply c h (a.inverse e) d s, fun _ => regular c k h a e _,
      fun _ => regular c k h (a.inverse e) d _⟩

omit k h a e

variable {S : Ambient} (c : Manifold.SmoothPartialEquiv P AmbientSpace M S.X) (v : FixedOff f V)
    (kk : IsCompact V) (b : V ⊆ c.source) (q : ∀ t, FamilyInverse P f g t) (w : ∀ x, f (0, x) = x)

def toFamily := FamilyInverse.route (transfer c kk b v q) (atZero c w)

lemma still : (toFamily c v kk b q w).step 0 = PositiveDiffeomorph.refl S :=
  FamilyInverse.route_start ..

lemma family_supported : SmoothFamily.Inside (toFamily c v kk b q w) (c '' V) := by
  intro x p
  filter_upwards [(kk.image_of_continuousOn (c.continuousOn.mono b)).isClosed.isOpen_compl.mem_nhds
      p]
    with y m s
  exact fixed_off_image c v _ m s

lemma family_apply {x : M} (m : x ∈ c.source) (s : ℝ) :
    ((toFamily c v kk b q w).step s).f (c x) = c (f (s, x)) := apply c m s

lemma reverse {x : M} (m : x ∈ c.source) (s : ℝ) :
    ((toFamily c v kk b q w).step s).f.symm (c x) = c (g (s, x)) := apply c m s

end onChart

end

end OAI.Geometry.Skein.SeparatingCut.Straightening

/-! Extracting level charts at transverse points of actual framed sheets using the derivative. -/

namespace OAI.Geometry.Skein.SeparatingCut.Straightening

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M]

/-- Regular in support direction at x. -/
def TransverseAt (p : FramedSubmanifold E M 2) (l : M → ℝ) (x : M) :=
  ∃ u, p.frame x u = 0 ∧ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) l x) u ≠ 0

structure SurfaceChart (p : FramedSubmanifold E M 2) where
  chart : Manifold.SmoothPartialEquiv E (SliceModel 2) M (SliceModel 2)
  fits {x : M} : x ∈ chart.source → (((chart x).2 = 0 ↔ x ∈ p.support) ∧
    (x ∈ p.support → p.frame x = (Skein.normalProjection 2).comp (chart.tangent x)))

namespace SurfaceChart

variable {p : FramedSubmanifold E M 2} (c : Straightening.SurfaceChart p)

lemma covers {x} (hx : x ∈ p.support) :
    ∃ a : Straightening.SurfaceChart p, x ∈ a.chart.source :=
  let ⟨a, v, j⟩ := p.exists_flattening_chart _ hx
  ⟨⟨a, fun h => j _ h⟩, v⟩

variable (l : M → ℝ)

def heightCoord : SliceModel 2 → ℝ := l ∘ c.chart.symm

variable (d : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ l)
include d
lemma smooth {w} (hw : w ∈ c.chart.target) :
    ContDiffAt ℝ ∞ (c.heightCoord l) w :=
  (d.contMDiffAt.comp _ (c.chart.symm.contMDiffAt hw)).contDiffAt

lemma deriv {w} (hw : w ∈ c.chart.target) :
    fderiv ℝ (c.heightCoord l) w = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) l (c.chart.symm w)).comp
      (c.chart.symm.tangent w) := by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp w (d.mdifferentiable (by simp) _)
    (c.chart.symm.mdifferentiableAt (by simp) hw)

lemma transverseAt_iff {x} (hx : x ∈ c.chart.source) (q : x ∈ p.support) :
    Straightening.TransverseAt p l x ↔ ∃ v : Euclidean 2, fderiv ℝ (c.heightCoord l) (c.chart x)
      (v, 0) ≠ 0 := by
  rw [deriv _ l d (c.chart.mem_target hx), c.chart.symm_apply_apply hx]
  unfold Straightening.TransverseAt
  rw [(c.fits hx).2 q]
  constructor
  · rintro ⟨v, e, g⟩
    refine ⟨(c.chart.tangent x v).1, ?_⟩
    erw [← show (c.chart.tangent x v).2 = 0 from e, Prod.mk.eta, ContinuousLinearMap.comp_apply]
    erw [show c.chart.symm.tangent _ (c.chart.tangent x v) = v from (c.chart.tangentIso hx).symm_apply_apply v]; exact g
  rintro ⟨v, g⟩
  refine ⟨c.chart.symm.tangent (c.chart x) (v, 0), ?_, g⟩
  exact congrArg Prod.snd ((c.chart.tangentIso hx).apply_symm_apply (v, 0))

end SurfaceChart

variable (l : M → ℝ) (d : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ l) {p : FramedSubmanifold E M 2}
/-- Flattening on which height is the first coordinate. -/
structure LevelChart (p : FramedSubmanifold E M 2) where
  chart : Manifold.SmoothPartialEquiv E Latitude M Latitude
  height {x} : x ∈ chart.source → (chart x).1 = l x
  support_iff {x} : x ∈ chart.source → ((chart x).2.2 = 0 ↔ x ∈ p.support)
  frames {x} : x ∈ chart.source → x ∈ p.support → p.frame x = SeparatingCut.normalProjection.comp (chart.tangent x)

namespace SurfaceChart

variable (u : Straightening.SurfaceChart p) {x : M}

/-- Coordinate change on a patch. -/
def shift (b : Euclidean 2 →L[ℝ] Euclidean 1) (w : SliceModel 2) : Latitude :=
  (u.heightCoord l w, strand b w)

include d
lemma adapted (hx : x ∈ u.chart.source)
    (q : x ∈ p.support) (e : Straightening.TransverseAt p l x) :
    ∃ b, ∃ (φ : Manifold.SmoothPartialEquiv (SliceModel 2) Latitude (SliceModel 2) Latitude),
      x ∈ (u.chart.trans φ).source ∧ EqOn (u.shift l b) φ φ.source := by
  obtain ⟨b, D⟩ := latitude_deriv _ ((u.transverseAt_iff l d hx q).mp e)
  have g := u.chart.mem_target hx
  have t : ∀ᶠ y in 𝓝 (u.chart x),
      ContDiffAt ℝ ∞ (u.shift l b) y := by
    filter_upwards [u.chart.open_target.mem_nhds g] with y i
    exact (u.smooth l d i).prodMk (strand b).contDiff.contDiffAt
  have j := (((u.smooth l d g).differentiableAt (by simp)).hasFDerivAt.prodMk
      (strand b).hasFDerivAt).fderiv
  obtain ⟨φ, v, r⟩ := Manifold.isLocalDiffeomorphAt_of_invertible_fderiv t (j.symm ▸ D)
  exact ⟨b, φ, ⟨hx, v⟩, r⟩

lemma normal (b : Euclidean 2 →L[ℝ] Euclidean 1)
    (φ : Manifold.SmoothPartialEquiv (SliceModel 2) Latitude (SliceModel 2) Latitude)
    (r : EqOn (u.shift l b) φ φ.source)
    {z} (hz : z ∈ (u.chart.trans φ).source) :
    SeparatingCut.normalProjection.comp ((u.chart.trans φ).tangent z) =
      (Skein.normalProjection 2).comp (u.chart.tangent z) := by
  have t : u.chart z ∈ φ.source := hz.2
  have j :=
    (((u.smooth l d (u.chart.mem_target hz.1)).differentiableAt (by simp)).hasFDerivAt.prodMk
      (strand b).hasFDerivAt)
  have k := (j.congr_of_eventuallyEq (r.symm.eventuallyEq_of_mem
      (φ.open_source.mem_nhds t))).fderiv
  rw [tangent_trans _ _ hz]
  change fderiv ℝ _ _ = _ at k
  rw [← mfderiv_eq_fderiv] at k
  unfold tangent
  rw [k]
  rfl

end SurfaceChart

include d in
theorem LevelChart.exists_chart {x} (q : x ∈ p.support) (e : Straightening.TransverseAt p l x) :
    ∃ d : Straightening.LevelChart l p, x ∈ d.chart.source := by
  obtain ⟨u, hx⟩ := Straightening.SurfaceChart.covers q
  obtain ⟨b, φ, v, r⟩ := u.adapted l d hx q e
  let f := u.chart.trans φ
  have g {y} (w : y ∈ f.source) :
      f y = (l y, strand b (u.chart y)) := by
    rw [show f y = u.shift l b (u.chart y) from (r w.2).symm]
    exact Prod.ext (congrArg l (u.chart.symm_apply_apply w.1)) rfl
  refine ⟨⟨f, fun w => congrArg Prod.fst (g w), ?_, ?_⟩, v⟩
  · intro y w; rw [g w]; exact (u.fits w.1).1
  · intro y w z
    rw [u.normal l d b φ r w]
    exact (u.fits w.1).2 z

def criticalSet (p : FramedSubmanifold E M 2) : Set M := {x | x ∈ p.support ∧ ¬Straightening.TransverseAt p l x}

include d
lemma chart_critical_values_bound (c : Straightening.SurfaceChart p) :
    dimH (l '' (c.chart.source ∩ Straightening.criticalSet l p)) ≤ 2/3 := by
  let L := ContinuousLinearMap.inl ℝ (Euclidean 2) (Euclidean 2)
  let g := (c.heightCoord l) ∘ L
  let K := (c.chart.source ∩ Straightening.criticalSet l p)
  let q : M → Euclidean 2 := Prod.fst ∘ c.chart
  have i {x} (e : x ∈ K) : L (q x) = c.chart x :=
    Prod.ext rfl (((c.fits e.1).1).mpr e.2.1).symm
  have j {x} (e : x ∈ K) :
      ContDiffAt ℝ ∞ (c.heightCoord l) (L (q x)) := by
    rw [i e]; exact c.smooth l d (c.chart.mem_target e.1)
  have m : ∀ y ∈ q '' K, ContDiffAt ℝ ∞ g y := by
    rintro _ ⟨_, e, rfl⟩
    exact (j e).comp _ L.contDiff.contDiffAt
  have z : ∀ y ∈ q '' K, fderiv ℝ g y = 0 := by
    rintro _ ⟨x, e, rfl⟩
    unfold g
    rw [fderiv_comp (q x) ((j e).differentiableAt (by simp)) L.differentiableAt,
      i e, L.hasFDerivAt.fderiv]
    ext v
    by_contra d'
    exact e.2.2 ((c.transverseAt_iff l d e.1 e.2.1).mpr ⟨v, d'⟩)
  have v : g '' (q '' K) = l '' K := by
    rw [image_image]
    apply EqOn.image_eq
    intro x e
    show l (c.chart.symm (L (q x))) = _
    rw [i e, c.chart.symm_apply_apply e.1]
  change dimH (l '' K) ≤ _
  rw [← v]
  apply (Analysis.CriticalValues.dimH_image_le_third_of_fderiv_eq_zero z m).trans
  have : dimH (q '' K) ≤ 2 :=
    (dimH_mono (subset_univ _)).trans_eq
      (by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]; norm_num)
  gcongr

lemma critical_values_bound {K} (e : IsCompact K) (u : K ⊆ p.support) :
    dimH (l '' (K ∩ Straightening.criticalSet l p)) ≤ 2/3 := by
  obtain ⟨s, v⟩ := e.elim_finite_subcover (fun c : Straightening.SurfaceChart p => c.chart.source)
    (fun c => c.chart.open_source)
    (fun _ h => mem_iUnion.mpr (Straightening.SurfaceChart.covers (u h)))
  let f :=
    fun c : Straightening.SurfaceChart p => l '' (c.chart.source ∩ Straightening.criticalSet l p)
  have g :
      l '' (K ∩ Straightening.criticalSet l p) ⊆ ⋃ c ∈ (s : Set (Straightening.SurfaceChart p)),
        f c := by
    rintro _ ⟨x, ⟨hx, k⟩, rfl⟩
    obtain ⟨c, cs, h⟩ := mem_iUnion₂.mp (v hx)
    exact mem_iUnion₂.mpr ⟨c, cs, mem_image_of_mem _ (show x ∈ _ ∩ _ from ⟨h, k⟩)⟩
  apply (dimH_mono g).trans
  rw [dimH_bUnion s.countable_toSet f]
  exact iSup₂_le fun c _ => Straightening.chart_critical_values_bound l d c

end

end OAI.Geometry.Skein.SeparatingCut.Straightening

/-! Extraction of the actual framed link and straightening `Straightening.exists_straightening`
on a regular compactly-bounded slice. -/

namespace OAI.Geometry.Skein.SeparatingCut.Straightening

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open _root_.OAI.Geometry.Skein.SeparatingCut.Straightening.TimeSpace FrameField
variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace Y] [ChartedSpace P Y]

variable {p : FramedSubmanifold (ℝ × P) (Straightening.TimeSpace Y) 2}

def sliceFrame (p : FramedSubmanifold (ℝ × P) (Straightening.TimeSpace Y) 2) (t : ℝ) :
    FrameField P Y :=
  pull P (base t) p.frame

namespace LevelChart
variable (d : Straightening.LevelChart Prod.fst p)

lemma preserves_height {z} (e : z ∈ d.chart.source) : (d.chart z).1 = z.1 := d.height e

lemma reverse {w} (e : w ∈ d.chart.target) :
    (d.chart.symm w).1 = w.1 := by
  rw [← d.preserves_height (d.chart.mem_source e), d.chart.apply_symm_apply e]

def transverseCoord (z : Straightening.TimeSpace Y) : SliceModel 1 := (d.chart z).2

lemma smooth_transverseCoord {z} (e : z ∈ d.chart.source) :
    SmoothNear 𝓘(ℝ, ℝ×P) 𝓘(ℝ, SliceModel 1) d.transverseCoord z :=
  (.of contDiff_snd.contMDiff : SmoothNear 𝓘(ℝ, Latitude) _ _ _).comp (chartSM _ e)

lemma frame_eq_pullback {z} (e : z ∈ d.chart.source) :
    p.frame z = pull (ℝ×P) d.transverseCoord standardFrame z := by
  classical
  let snd : Latitude →L[ℝ] SliceModel 1 := ContinuousLinearMap.snd ℝ _ _
  have q :
      mfderiv 𝓘(ℝ, ℝ×P) 𝓘(ℝ, SliceModel 1) d.transverseCoord z = snd.comp (d.chart.tangent z) := by
    show mfderiv 𝓘(ℝ, ℝ×P) 𝓘(ℝ, SliceModel 1) (snd ∘ d.chart) z = _
    rw [mfderiv_comp z (snd.contMDiff.mdifferentiable (n := ∞) (by simp) _)
      (d.chart.mdifferentiableAt (by simp) e), mfderiv_eq_fderiv, snd.hasFDerivAt.fderiv]
    rfl
  unfold pull standardFrame
  by_cases a : z ∈ p.support
  · have k : (d.transverseCoord z).2 = 0 := (d.support_iff e).mpr a
    rw [d.frames (x := z) e a, q, ite_eq_left k]
    rfl
  have k : (d.transverseCoord z).2 ≠ 0 := mt (d.support_iff e).mp a
  erw [p.frame_zero_off_support _ a, ite_eq_right k, ContinuousLinearMap.zero_comp]

private lemma chart_eq {t} {y : Y} (h : (t, y) ∈ d.chart.source) :
    d.chart (t, y) = (t, d.transverseCoord (t, y)) :=
  Prod.ext (d.preserves_height h) rfl

private lemma reverse_base {t} {w : SliceModel 1} (h : (t, w) ∈ d.chart.target) :
    d.chart.symm (t, w) = (t, (d.chart.symm (t, w)).2) :=
  Prod.ext (d.reverse h) rfl

def sliceChart (t : ℝ) : Manifold.SmoothPartialEquiv P (SliceModel 1) Y (SliceModel 1) where
  toFun := d.transverseCoord ∘ base t
  invFun := Prod.snd ∘ d.chart.symm ∘ Prod.mk t
  source := Prod.mk t ⁻¹' d.chart.source
  target := Prod.mk t ⁻¹' d.chart.target
  open_source := d.chart.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := d.chart.open_target.preimage (continuous_const.prodMk continuous_id)
  map_source' y e := by
    change (t, d.transverseCoord (t, y)) ∈ d.chart.target
    rw [← d.chart_eq e]; exact d.chart.mem_target e
  map_target' w g := by
    change (t, (d.chart.symm (t, w)).2) ∈ d.chart.source
    rw [← d.reverse_base g]; exact d.chart.mem_source g
  left_inv' y e := by
    change (d.chart.symm (t, d.transverseCoord (t, y))).2 = y
    rw [← d.chart_eq e, d.chart.symm_apply_apply e]
  right_inv' w g := by
    change (d.chart (t, (d.chart.symm (t, w)).2)).2 = w
    rw [← d.reverse_base g, d.chart.apply_symm_apply g]
  contMDiffOn_toFun y e := (((d.smooth_transverseCoord e).comp_at (smooth_base t) rfl).contMDiffAt).contMDiffWithinAt
  contMDiffOn_invFun w g := by
    have v : ContDiff ℝ ∞ (Prod.mk t : SliceModel 1 → Latitude) :=
      contDiff_const.prodMk contDiff_id
    exact (sm_snd.contMDiffAt.comp w ((d.chart.symm.contMDiffAt g).comp w
      v.contMDiff.contMDiffAt)).contMDiffWithinAt

lemma source_sliceChart {t} {y} (h : y ∈ (d.sliceChart t).source) :
    (d.sliceChart t y).2 = 0 ↔ (t, y) ∈ p.support :=
  d.support_iff h

lemma sliceFrame_eq_pullback {t} {y} (h : y ∈ (d.sliceChart t).source) :
    sliceFrame p t y = pull P (d.sliceChart t) standardFrame y :=
  calc
    _ = pull P (base t) (pull (ℝ×P) d.transverseCoord standardFrame) y :=
      congrArg (fun v : (ℝ×P) →L[ℝ] Euclidean 2 =>
        v.comp (mfderiv (𝓘(ℝ, P)) 𝓘(ℝ, ℝ×P) (base t) y)) (d.frame_eq_pullback h)
    _ = _ := pull_comp_pt _ (d.smooth_transverseCoord h).contMDiffAt (smooth_base t).contMDiffAt

lemma frames_sliceChart {t} {y} (h : y ∈ (d.sliceChart t).source)
    (a : (t, y) ∈ p.support) :
    sliceFrame p t y = (Skein.normalProjection 1).comp ((d.sliceChart t).tangent y) := by
  classical
  rw [d.sliceFrame_eq_pullback h]; unfold pull standardFrame
  rw [ite_eq_left ((d.source_sliceChart h).mpr a)]

lemma exists_pullback {t} {y} (e : (t, y) ∈ d.chart.source) :
    ∃ g, Straightening.StraightensFrame (p.frame) (prod (sliceFrame p t)) g t y := by
  let c := d.sliceChart t
  let h := fun z : Straightening.TimeSpace Y => (z.1, c z.2)
  have fh (w) (k : w ∈ c.source) : h (t, w) = d.chart (t, w) :=
    Prod.ext (d.preserves_height k).symm rfl
  let z := (t, y)
  have sm : SmoothNear (𝓘(ℝ, P)) 𝓘(ℝ, SliceModel 1) c y := chartSM c e
  have s : SmoothNear 𝓘(ℝ, ℝ×P) 𝓘(ℝ, Latitude) h z :=
    smooth_fst.prodMk_space (sm.comp (x := z) (f := Prod.snd) smooth_snd)
  let g := Prod.snd ∘ (d.chart.symm ∘ h)
  have v := (chartSM d.chart.symm (d.chart.mem_target e)).comp_at s (fh y e)
  have b : Straightening.SmoothIdentityGerm P g t y := by
    refine ⟨smooth_snd.comp v, ?_⟩
    filter_upwards [c.open_source.mem_nhds (show y ∈ c.source from e)] with w i
    show (d.chart.symm (h (t, w))).2 = w
    rw [fh w i, d.chart.symm_apply_apply i]
  have k : d.transverseCoord ∘ tag g =ᶠ[𝓝 z] c ∘ Prod.snd := by
    have a : h z ∈ d.chart.target := (fh y e).symm ▸ d.chart.mem_target e
    filter_upwards [s.cont.eventually (d.chart.open_target.mem_nhds a)] with w j
    have u : tag g w = d.chart.symm (h w) :=
      Prod.ext (d.reverse j).symm rfl
    have a : d.chart (tag g w) = h w := u.symm ▸ d.chart.apply_symm_apply j
    exact congrArg Prod.snd (a₁ := d.chart (tag g w)) (a₂ := h w) a
  have r : p.frame =ᶠ[𝓝 z] pull (ℝ×P) d.transverseCoord standardFrame :=
    eventuallyEq_of_mem (d.chart.open_source.mem_nhds e) fun _ i => d.frame_eq_pullback i
  have u : sliceFrame p t =ᶠ[𝓝 y] pull P c standardFrame :=
    eventuallyEq_of_mem (c.open_source.mem_nhds (show y ∈ c.source from e))
      fun _ i => d.sliceFrame_eq_pullback i
  refine ⟨g, b, ?_⟩
  calc
    _ =ᶠ[𝓝 z] pull (ℝ×P) (tag g) (pull (ℝ×P) d.transverseCoord standardFrame) :=
      pull_eventuallyEq (ℝ×P) b.tendsto r
    _ =ᶠ[𝓝 z] pull (ℝ×P) (d.transverseCoord ∘ tag g) standardFrame :=
      through standardFrame (d.smooth_transverseCoord e) (smooth_tag b.smoothNear) b.tag_id
    _ =ᶠ[𝓝 z] pull (ℝ×P) (c ∘ Prod.snd) standardFrame := pull_congr (ℝ×P) _ k
    _ =ᶠ[𝓝 z] prod (pull P c standardFrame) :=
      (through standardFrame sm smooth_snd rfl).symm
    _ =ᶠ[𝓝 z] prod (sliceFrame p t) :=
      pull_eventuallyEq (ℝ×P) (continuousAt_snd (p := z)) u.symm

end LevelChart

variable {t : ℝ}
/-- Regularity and closure of the slice at t. -/
structure RegularSlice (p : FramedSubmanifold (ℝ × P) (Straightening.TimeSpace Y) 2) (t : ℝ) :
    Prop where
  transverse y : (t, y) ∈ p.support → Straightening.TransverseAt p Prod.fst (t, y)
  open_off_support y : (t, y) ∉ p.support → p.supportᶜ ∈ 𝓝 ((t, y) : Straightening.TimeSpace Y)

namespace RegularSlice
variable (k : RegularSlice p t)
include k
lemma exists_levelChart {x} (h : (t, x) ∈ p.support) :
    ∃ d : Straightening.LevelChart Prod.fst p, (t, x) ∈ d.chart.source :=
  Straightening.LevelChart.exists_chart _ sm_fst h (k.transverse x h)

lemma frame_zero_near {y} (h : (t, y) ∉ p.support) : p.frame =ᶠ[𝓝 (t, y)] 0 := by
  filter_upwards [k.open_off_support _ h] with u m; exact p.frame_zero_off_support _ m

lemma sliceFrame_zero_near {y} (h : (t, y) ∉ p.support) : sliceFrame p t =ᶠ[𝓝 y] 0 := by
  filter_upwards [(smooth_base (P := P) t (y := y)).cont.eventually (show ∀ᶠ z in 𝓝 (t, y),
        p.frame z = 0 from k.frame_zero_near h)] with w a
  show (p.frame (base t w)).comp _ = _
  erw [a, ContinuousLinearMap.zero_comp]; rfl

lemma eq_product_near {y} (h : (t, y) ∉ p.support) :
    p.frame =ᶠ[𝓝 (t, y)] prod (sliceFrame p t) := by
  filter_upwards [k.frame_zero_near h, (continuousAt_snd (p := (t, y))).eventually
    (k.sliceFrame_zero_near h)] with z a b
  rw [show p.frame z = 0 from a, prod_formula, show sliceFrame p t z.2 = 0 from b,
      ContinuousLinearMap.zero_comp]

protected def strand : FramedSubmanifold P Y 1 where
  support := Prod.mk t ⁻¹' p.support
  frame := sliceFrame p t
  frame_zero_off_support _ h := (k.sliceFrame_zero_near h).self_of_nhds
  exists_flattening_chart _ h := let ⟨d, e⟩ := k.exists_levelChart h
              ⟨d.sliceChart t, e, fun _ q => ⟨d.source_sliceChart q, d.frames_sliceChart q⟩⟩

lemma closed : IsClosed k.strand.support := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y e
  exact (smooth_base (P := P) t (y := y)).cont.eventually (k.open_off_support y e)

@[simp] lemma strand_mem (y) : y ∈ k.strand.support ↔ (t, y) ∈ p.support := Iff.rfl

variable [IsManifold 𝓘(ℝ, P) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [FiniteDimensional ℝ P]
    [LocallyCompactSpace Y]
-- Now the product time germ written once along whole height.
lemma exists_straightening {V} (u : IsCompact k.strand.support) (h : IsOpen V)
    (e : k.strand.support ⊆ V) :
    ∃ f L, (∀ y, Straightening.StraightensFrame p.frame (prod k.strand.frame) f t y) ∧ L ⊆ V ∧
      IsCompact L ∧ FixedOff f L := by
  apply Straightening.exists_straightening u h e (fun y v => ?_) (fun y => k.eq_product_near)
  obtain ⟨d, q⟩ := k.exists_levelChart v
  exact d.exists_pullback q

end RegularSlice

end

end OAI.Geometry.Skein.SeparatingCut.Straightening

namespace OAI.Geometry.Skein.SeparatingCut.Straightening

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open _root_.OAI.Geometry.Skein.SeparatingCut.Straightening.TimeSpace FrameField
variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Y]
  [ChartedSpace P Y]
  {t : ℝ} {A : Set ℝ}
  (σ : TimeCutoff t A) {f g : Straightening.TimeSpace Y → Y} {V : Set Y}

def shift (f : Straightening.TimeSpace Y → Y) (p : ℝ × Straightening.TimeSpace Y) :
    Straightening.TimeSpace Y :=
  (p.2.1, f (σ.τ (p.1, p.2.1), p.2.2))

variable {σ}

lemma outerSupport (p : FixedOff f V) (u : ∀ y, Straightening.SmoothIdentityGerm P f t y) :
    FixedOff (shift σ f) (A ×ˢ V) := by
  rintro ⟨x, y⟩ h s
  refine Prod.ext rfl ?_; unfold shift; dsimp
  by_cases g : y ∈ V
  · rw [(σ.outer x (fun k => h ⟨k, g⟩)).self_of_nhds s]; exact (u _).base_id
  exact p y g _

lemma shift_zero (u : ∀ y, Straightening.SmoothIdentityGerm P f t y) (x) :
    shift σ f (0, x) = x := by
  refine Prod.ext rfl ?_; unfold shift; dsimp; rw [σ.start]; exact (u _).base_id

variable (e : ∀ s v, FamilyInverse P f g (σ.τ (s, v)))
include e
lemma shift_inverse (t : ℝ) : FamilyInverse (ℝ×P) (shift σ f) (shift σ g) t := by
  let h := fun p : ℝ × Straightening.TimeSpace Y => σ.τ (p.1, p.2.1)
  have H :
      ContMDiff (TimeProductModel (ℝ×P)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ ×
          Straightening.TimeSpace Y => p.2.1) :=
    sm_fst.comp contMDiff_snd
  have w (p : ℝ × Straightening.TimeSpace Y) :
      ContMDiffAt (TimeProductModel (ℝ×P)) (TimeProductModel P) ∞ (fun p : ℝ ×
          Straightening.TimeSpace Y => (h p, p.2.2)) p :=
    (σ.smooth.contMDiff.contMDiffAt.comp p (contMDiff_fst.contMDiffAt.prodMk_space (H p))).prodMk
      ((sm_snd (P := P)).comp contMDiff_snd).contMDiffAt
  exact {
    gf := fun x => Prod.ext rfl ((e t x.1).gf x.2)
    fg := fun x => Prod.ext rfl ((e t x.1).fg x.2)
    smooth := fun x => pair_sm (H (t, x)) (((e t x.1).smooth x.2).comp (t, x) (f := fun a : ℝ × Straightening.TimeSpace Y => (h a, a.2.2)) (w (t, x)))
    inverse_smooth := fun x => pair_sm (H (t, x)) (((e t x.1).inverse_smooth x.2).comp (t, x) (f := fun a : ℝ × Straightening.TimeSpace Y => (h a, a.2.2)) (w (t, x))) }

omit e

variable {S : Ambient} (c : Manifold.SmoothPartialEquiv (ℝ×P) AmbientSpace
    (Straightening.TimeSpace Y) S.X)
-- Realize chart germs.
lemma realize_by_isotopy {p : FramedSubmanifold (ℝ×P) (Straightening.TimeSpace Y) 2}
    (d : RegularSlice p t)
    [IsManifold 𝓘(ℝ, P) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [FiniteDimensional ℝ P]
      [LocallyCompactSpace Y]
    (a : A ×ˢ V ⊆ c.source) (r : A ∈ 𝓝 t) (b : IsCompact A)
    (m : IsCompact d.strand.support) (h : IsOpen V) (k : d.strand.support ⊆ V) :
    ∃ (i : PositiveDiffeomorph S), i.IsotopicIn (c '' (A ×ˢ V)) ∧
      ∃ (f : Straightening.TimeSpace Y → Y), (∀ y, Straightening.StraightensFrame p.frame
          (prod d.strand.frame) f t y) ∧
      ∀ y, (t, y) ∈ c.source → i.f.symm ∘ c =ᶠ[𝓝 (t, y)] c ∘ tag f := by
  obtain ⟨f, L, g, l, j, e⟩ := d.exists_straightening m h k
  let u := fun y => (g y).toSmoothIdentityGerm
  obtain ⟨v, x, w, n⟩ := SmoothIdentityGerm.inverse u j e
  obtain ⟨σ, y'⟩ := schedule r n
  have q : ∀ t s, FamilyInverse P v f (σ.τ (t, s)) :=
    fun t s => ⟨(y' t s).fg, (y' t s).gf, (y' t s).inverse_smooth, (y' t s).smooth⟩
  have E := outerSupport (σ := σ) x w
  have C := b.prod j
  have D : A ×ˢ L ⊆ A×ˢ V := Set.prod_mono Subset.rfl l
  have O := fun t => shift_inverse (σ := σ) q t
  have Q := shift_zero (σ := σ) w
  let γ := onChart.toFamily c E C (D.trans a) O Q
  have z : γ.step 0 = PositiveDiffeomorph.refl _ := onChart.still ..
  refine ⟨γ.step 1, ((onChart.family_supported c E C (D.trans a) O Q).mono
        (image_mono D)).isotopicIn z, f, g, fun y hy => ?_⟩
  filter_upwards [c.open_source.mem_nhds hy, (continuousAt_fst (p := (t, y))).eventually
      σ.finish] with x e d
  calc
    _ = c (shift σ f (1, x)) := onChart.reverse c E C (D.trans a) O Q e 1
    _ = c (tag f x) := by unfold shift tag; dsimp; rw [d]

end

end OAI.Geometry.Skein.SeparatingCut.Straightening
