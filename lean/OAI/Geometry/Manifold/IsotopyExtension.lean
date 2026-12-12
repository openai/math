import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.Geometry.Manifold.InverseFamily

/-!
Local extensions with prescribed values and affine constraints on the spatial derivative glue to a
compactly supported family of diffeomorphisms.
-/

/-! ## Extending germs which solve convex jet constraints -/

namespace OAI.Geometry.Manifold.IsotopyExtension

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology OAI.Geometry.Manifold.PartialDiffeomorph Skein
  Skein.SeparatingCut
noncomputable section

namespace JetGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
local notation "DM" => 𝓘(ℝ,E)
local notation "DR" => 𝓘(ℝ,ℝ)

def spatialDerivative (f : X→X) (x : X) : E →L[ℝ] E := mfderiv DM DM f x

variable {a : SmoothPartialEquiv E E X E}
    {f g : X→X} {v : X→ℝ} {x : X}

def chartInterpolate (a : SmoothPartialEquiv E E X E) (v : X→ℝ) (f g : X→X) (x : X) : X :=
  a.symm (a (f x)+v x•(a (g x)-a (f x)))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma smul_small {g : X→E}
    (w : MDifferentiableAt DM DR v x)
    (h : MDifferentiableAt DM DM g x)
    (e : g x = 0) :
    mfderiv DM DM (v•g) x = v x•(mfderiv DM DM g x) := by

  let G : ℝ×E→E := fun z => z.1•z.2
  have m : HasFDerivAt G (v x•ContinuousLinearMap.snd ℝ ℝ E) (v x, g x) := by
    have k := (hasFDerivAt_fst (𝕜 := ℝ) (p := (v x, g x))).smul hasFDerivAt_snd
    simp only [e] at k
    -- Remove zero term.
    have a : (ContinuousLinearMap.fst ℝ ℝ E).smulRight (0 : E) = 0 :=
      ContinuousLinearMap.ext fun y=> by simp
    rw [a, add_zero] at k
    rw [e]; exact k
  change mfderiv DM DM (G ∘ fun y => (v y, g y)) _ = _
  have u := mfderiv_prodMk w h
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at u
  rw [mfderiv_comp x m.differentiableAt.mdifferentiableAt (w.prodMk_space h),
      mfderiv_eq_fderiv, m.fderiv];erw [u]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma derivative_chartInterpolate
    (u : ContMDiffAt DM DM ∞ f x) (w : ContMDiffAt DM DM ∞ g x)
    (q : ContMDiffAt DM DR ∞ v x) (e : g x = f x) (d : f x ∈ a.source) :
    spatialDerivative (E := E) (chartInterpolate a v f g) x = spatialDerivative (E := E) f x +
      v x • (spatialDerivative (E := E) g x-spatialDerivative (E := E) f x) := by
  let l := a ∘ f
  let r := a ∘ g
  have l' := (a.contMDiffAt d).comp x u
  have r' := (a.contMDiffAt (e.symm ▸ d)).comp x w
  have p : (r-l) x = 0 := sub_eq_zero.mpr (congrArg a e)
  have s : (l+v•(r-l)) x = a (f x) := by change l x + v x•(r-l) x=_; rw [p,smul_zero,add_zero];rfl
  let o:(∞:WithTop ℕ∞)≠0 := by simp
  let z : E →L[ℝ] E := a.tangent (f x)
  have l₂ : mfderiv DM DM l x = z.comp (spatialDerivative (E := E) f x) :=
    mfderiv_comp x (a.mdifferentiableAt o d) (u.mdifferentiableAt o)
  have r₂ : (mfderiv DM DM r x : E →L[ℝ] E) = z.comp (spatialDerivative (E := E) g x) := by
    dsimp only [r]; rw [mfderiv_comp x (a.mdifferentiableAt o (e.symm ▸ d)) (w.mdifferentiableAt o), e];rfl

  have k : ContMDiffAt DM DM ∞ (v•(r-l)) x := q.smul (r'.sub l')
  change mfderiv DM DM (a.symm ∘ (l+v•(r-l))) _ = _
  erw [mfderiv_comp x (a.symm.mdifferentiableAt o (s.symm ▸ a.mem_target d))
      ((l'.add k).mdifferentiableAt o),
    mfderiv_add (l'.mdifferentiableAt o) (k.mdifferentiableAt o),
    smul_small (q.mdifferentiableAt o) ((r'.sub l').mdifferentiableAt o) p,
    mfderiv_sub (r'.mdifferentiableAt o) (l'.mdifferentiableAt o), l₂, r₂, s]
  change (a.symm.tangent _).comp (z.comp (spatialDerivative (E := E) f x) +
      (v x•(z.comp (spatialDerivative (E := E) g x) - z.comp (spatialDerivative (E := E) f x)))) = _
  apply ContinuousLinearMap.ext
  intro y
  change a.symm.tangent _ (z ((spatialDerivative (E := E) f x) y)+v x•(z
        ((spatialDerivative (E := E) g x) y)-z ((spatialDerivative (E := E) f x) y))) =
    (spatialDerivative (E := E) f x) y + v x•((spatialDerivative (E := E) g x) y-(spatialDerivative (E := E) f x) y)
  rw [map_add, map_smul, map_sub]
  repeat rw [show ∀y, a.symm.tangent (a (f x)) (z y) = y from fun y => DFunLike.congr_fun (a.tangent_symm_comp d) y]

abbrev Flow (B X : Type*) := B×X → X

abbrev TangentEnd (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

structure JetCondition (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (B X : Type*) where
  K : Set X
  values : Flow B X
  allowedDerivative : (B×X) → TangentEnd E → Prop
  affine : ∀p (l r : TangentEnd E) (t : ℝ), allowedDerivative p l → allowedDerivative p r → allowedDerivative p (l+t•(r-l))

variable {P : JetCondition E B X} {d : B}

def MatchesJet (P : JetCondition E B X) (f : Flow B X) (p : B×X) : Prop :=
  p.2 ∈ P.K → f p = P.values p ∧ P.allowedDerivative p (spatialDerivative (fun y => f (p.1, y)) p.2)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma matchesJet_congr {p : B×X} {f g : Flow B X}
    (e : f =ᶠ[𝓝 p] g) : MatchesJet P f p → MatchesJet P g p := by
  intro h m
  have a := h m
  have u :=
    (((continuous_const (y := p.1)).prodMk continuous_id').continuousAt (x := p.2)).eventually e
  have w :
      spatialDerivative (E := E) (fun y => f (p.1, y)) p.2 = spatialDerivative
        (fun y => g (p.1, y)) p.2 := by
    apply ContinuousLinearMap.ext
    intro x
    exact DFunLike.congr_fun (EventuallyEq.mfderiv_eq (I := DM) (I' := DM) u) x
  rw [← w]
  exact ⟨e.self_of_nhds.symm.trans a.1, a.2⟩

abbrev SmoothAt (f : Flow B X) (p : B×X) := ContMDiffAt (ProductModel B E) DM ∞ f p

structure LocalSolution (P : JetCondition E B X) (d : B) (f : Flow B X) (x : X) : Prop where
  initial_eq_id : ∀ᶠ y in 𝓝 x, f (d, y) = y
  smooth_near : ∀ᶠ z in 𝓝 (d, x), SmoothAt (E := E) f z
  matches_jet : ∀ᶠ z in 𝓝 (d, x), MatchesJet P f z

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma LocalSolution.eventually_localSolution {f : Flow B X} (s : LocalSolution P d f x) :
    ∀ᶠ y in 𝓝 x, LocalSolution P d f y :=
  (s.initial_eq_id.eventually_nhds.and
      ((((continuous_const (y := d)).prodMk continuous_id').continuousAt (x := x)).eventually
    (s.smooth_near.eventually_nhds.and s.matches_jet.eventually_nhds))).mono fun _ i => ⟨i.1, i.2.1, i.2.2⟩

structure CompactFamily (U : Set X) (d : B) (f : Flow B X) : Prop where
  initial_eq_id : ∀x, f (d, x) = x
  smooth_near : ∀x, ∀ᶠ z in 𝓝 (d, x), SmoothAt (E := E) f z
  compact_support : ∃T : Set X, IsCompact T ∧ T ⊆ U ∧ ∀ x ∉ T, ∀s, f (s, x) = x

abbrev LocallyMatches (P : JetCondition E B X) (d : B) (f : Flow B X) (x : X) :=
  ∀ᶠ z in 𝓝 (d, x), MatchesJet P f z

variable {f g : Flow B X} (a : SmoothPartialEquiv E E X E)

open scoped Classical in

def blend (v : X→ℝ) (f g : Flow B X) : Flow B X := fun p =>
  if v p.2 = 0 then f p else a.symm (a (f p)+v p.2•(a (g p)-a (f p)))

def interpolate (v : X→ℝ) (f g : Flow B X) : Flow B X := fun p =>
  a.symm (a (f p)+v p.2•(a (g p)-a (f p)))

variable {T U : Set X} (v : X→ℝ) (w : CompactFamily (E := E) U d f)
    (k : ∀x ∈ T, LocalSolution P d g x)
    (p : T ⊆ a.source)
    (s : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ v)
    (h : support v ⊆ T)
    (c : IsCompact T) [T2Space X]
include w

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] in
lemma blend_eq_interpolate (i : x ∈ a.source) :
    blend a v f g =ᶠ[𝓝 (d, x)] interpolate a v f g := by
  classical
  unfold blend interpolate
  filter_upwards [(w.smooth_near x).self_of_nhds.continuousAt.eventually
    (a.open_source.mem_nhds ((w.initial_eq_id x).symm ▸ i))] with q b
  split_ifs with k
  · rw [k, zero_smul, add_zero, a.symm_apply_apply b]
  rfl

omit w
include h c
omit [FiniteDimensional ℝ E] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma blend_off_support (i : x ∉ T) :
    blend a v f g =ᶠ[𝓝 (d, x)] f := by
  classical
  filter_upwards [(continuousAt_snd (p := (d, x))).eventually
    (c.isClosed.isOpen_compl.mem_nhds i)] with u q using
    ite_eq_left (notMem_support.mp (fun m => q (h m)))

include w k s p
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma compactFamily_blend (o : T ⊆ U) : CompactFamily (E := E) U d (blend a v f g) := by
  classical
  have n (x) :
      (blend a v f g) (d, x) = x ∧ ∀ᶠz in 𝓝 (d, x), SmoothAt (E := E) (blend a v f g) z := by
    by_cases b : x ∈ T
    · have u := blend_eq_interpolate (g := g) a v w (p b)
      let i := (k x b)
      have j : a (f (d, x))+v (d, x).2•(a (g (d, x))-a (f (d, x))) = a x := by
        rw [w.initial_eq_id, i.initial_eq_id.self_of_nhds, sub_self, smul_zero, add_zero]
      constructor
      · rw [u.self_of_nhds, interpolate, j, a.symm_apply_apply (p b)]
      let al : B×X→E := fun z => a (f z)+v z.2•(a (g z)-a (f z))

      have m : ∀ᶠz in 𝓝 (d, x), ContMDiffAt (ProductModel B E) DM ∞ al z := by
        filter_upwards [w.smooth_near x, i.smooth_near,
            (w.smooth_near x).self_of_nhds.continuousAt.eventually
            (a.open_source.mem_nhds ((w.initial_eq_id x).symm ▸ p b)),
            i.smooth_near.self_of_nhds.continuousAt.eventually
            (a.open_source.mem_nhds (i.initial_eq_id.self_of_nhds.symm ▸ p b))]
          with z l r ha hb using
          ((a.contMDiffAt ha).comp z l).add ((s.comp contMDiff_snd).contMDiffAt.smul
            (((a.contMDiffAt hb).comp z r).sub ((a.contMDiffAt ha).comp z l)))

      filter_upwards [m, u.eventually_nhds, m.self_of_nhds.continuousAt.eventually
        (a.open_target.mem_nhds (show al (d, x) ∈ _ from (show a x = al (d, x) from j.symm) ▸ a.mem_target (p b)))] with y i t u
      exact ((a.symm.contMDiffAt u).comp y i).congr_of_eventuallyEq t
    have u := blend_off_support (f := f) (g := g) (d := d) a v h c b
    refine ⟨u.self_of_nhds.trans (w.initial_eq_id x), ?_⟩
    filter_upwards [u.eventually_nhds, w.smooth_near x] with y t l using l.congr_of_eventuallyEq t

  obtain ⟨D, l, b, m⟩ := w.compact_support
  exact ⟨fun x => (n x).1, fun x => (n x).2, D∪T, l.union c, union_subset b o,
    fun x r t =>
      (blend_off_support (d := t) _ v h c (fun k => r (Or.inr k))).self_of_nhds.trans (m x (fun k => r (Or.inl k)) t)⟩

omit [FiniteDimensional ℝ B] in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma locallyMatches_blend (u : LocallyMatches P d f x) :
    LocallyMatches P d (blend a v f g) x := by
  classical
  by_cases b : x ∈ T
  · let i := k x b
    filter_upwards [u, i.matches_jet, (blend_eq_interpolate (g := g) a v w (p b)).eventually_nhds,
      w.smooth_near x, i.smooth_near, (w.smooth_near x).self_of_nhds.continuousAt.eventually
        (a.open_source.mem_nhds ((w.initial_eq_id x).symm ▸ p b))]
      with z l r t n n' e
    apply matchesJet_congr (f := interpolate a v f g) (EventuallyEq.symm t)
    intro d
    have y : g z = f z := (r d).1.trans (l d).1.symm
    refine ⟨by rw [interpolate, y, sub_self, smul_zero, add_zero, a.symm_apply_apply e, (l d).1], ?_⟩
    change P.allowedDerivative z (spatialDerivative (chartInterpolate a v (fun y => f (z.1, y))
          (fun y => g (z.1, y))) z.2)

    let j : ContMDiffAt DM (ProductModel B E) ∞ (fun y : X => (z.1, y)) z.2 :=
      contMDiff_const.prodMk contMDiff_id |>.contMDiffAt
    erw [derivative_chartInterpolate (n.comp z.2 j) (n'.comp z.2 j) s.contMDiffAt y e]
    exact P.affine z _ _ _ (l d).2 (r d).2
  filter_upwards [u, (blend_off_support (d := d) (f := f) (g := g) a v h c
        b).eventually_nhds] with q l j
    using matchesJet_congr (f := f) (EventuallyEq.symm j) l

omit w c s
omit [T2Space X] in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma locallyMatches_blend_of_one (q : ∀ᶠ y in 𝓝 x, v y = 1) :
    LocallyMatches P d (blend a v f g) x := by
  classical
  have b := h (mem_support.mpr (show v x ≠ 0 from q.self_of_nhds ▸ one_ne_zero))
  let i := k x b
  have u : blend a v f g =ᶠ[𝓝 (d, x)] g := by
    filter_upwards [(continuousAt_snd (p := (d, x))).eventually q,
      i.smooth_near.self_of_nhds.continuousAt.eventually (a.open_source.mem_nhds (i.initial_eq_id.self_of_nhds.symm ▸ p b))]
      with z u l
    simp [blend, u];exact a.symm_apply_apply l
  filter_upwards [u.eventually_nhds, i.matches_jet] with z e d using matchesJet_congr (f := g) (EventuallyEq.symm e) d
omit k p h

omit [FiniteDimensional ℝ B] in
/-- First stage of gluing. -/
theorem exists_compactFamily [SigmaCompactSpace X] (U : Set X) (P : JetCondition E B X) (d : B)
    (m : IsCompact P.K) (u0 : P.K ⊆ interior U)
    (l : ∀x ∈ P.K, ∃f : Flow B X, LocalSolution P d f x) :
    ∃ f : Flow B X, CompactFamily (E := E) U d f ∧ ∀x ∈ P.K, LocallyMatches P d f x := by
  classical
  have := ChartedSpace.locallyCompactSpace E X
  have step (x : X) :
      ∃D∈𝓝 x, x ∈ P.K → ∀f : Flow B X, CompactFamily (E := E) U d f → ∃t,
        CompactFamily (E := E) U d t ∧
      ∀y, LocallyMatches P d f y ∨ y ∈ D → LocallyMatches P d t y := by
    by_cases i : x ∈ P.K
    swap
    · exact ⟨_, univ_mem, fun h => False.elim (i h)⟩
    obtain ⟨g, u⟩ := l x i
    let a := ofChartAt E X x

    obtain ⟨T, ⟨j, c⟩, e⟩ := (compact_basis_nhds x).eventually_iff.mp
      (u.eventually_localSolution.and <| Eventually.and (a.open_source.mem_nhds (mem_ofChartAt_source _ _ _))
        (show ∀ᶠ y in 𝓝 x, y ∈ U from mem_interior_iff_mem_nhds.mp (u0 i)))
    obtain ⟨L, ⟨k, c'⟩, p⟩ := (compact_basis_nhds x).mem_iff.mp (interior_mem_nhds.mpr j)
    obtain ⟨v, w, -, h, q⟩ := exists_contMDiff_support_eq_eq_one_iff DM (n:=⊤) isOpen_interior
      c'.isClosed p
    let r : ∀y ∈ T, LocalSolution P d g y := fun y i => (e i).1
    let t : T ⊆ a.source := fun {y} i => (e i).2.1
    let s : support v ⊆ T := h.symm ▸ interior_subset
    refine ⟨{y|∀ᶠ z in 𝓝 y,v z=1},((show ∀ᶠy in 𝓝 x,v y=1 from eventually_of_mem k fun y i=>
      (q y).mp i)).eventually_nhds, fun _ f u => ?_⟩
    exact ⟨_, compactFamily_blend a v u r t w s c (fun {y} i => (e i).2.2),
        fun y i => i.elim (locallyMatches_blend a v u r t w s c)
      (fun j => locallyMatches_blend_of_one a v r t s j)⟩
  choose V h k using step
  show ∃f, CompactFamily (E := E) U d f ∧ _
  obtain ⟨T, n, c⟩ := m.elim_nhds_subcover V (fun x _ => h x)

  suffices ∃f, CompactFamily (E := E) U d f ∧ ∀x∈⋃y ∈ T, V y, LocallyMatches P d f x by
    exact this.imp fun _ b => ⟨b.1, fun _ i => b.2 _ (c i)⟩
  clear c
  induction T using Finset.induction with
  | empty =>
    exact ⟨Prod.snd, ⟨fun _ => rfl, fun _ => Eventually.of_forall
          fun _ => contMDiff_snd.contMDiffAt,
      ∅,isCompact_empty, empty_subset _, fun _ _ _=>rfl⟩,by simp⟩
  | @insert y S _ ih =>
    obtain ⟨f, w, t⟩ := ih (fun z i => n z (Finset.mem_insert_of_mem i))
    obtain ⟨g, u, s⟩ := k y (n y (Finset.mem_insert_self ..)) f w
    refine ⟨g, u, fun x i => s _ ?_⟩
    obtain ⟨z, r, b⟩ := mem_iUnion₂.mp i
    exact (Finset.mem_insert.mp r).elim (fun h => Or.inr (h ▸ b))
      (fun i => Or.inl (t x (mem_iUnion₂.mpr ⟨z, i, b⟩)))

end JetGluing

end

end OAI.Geometry.Manifold.IsotopyExtension

/-! ## U-supported extensions in finite-dimensional parameter space -/

namespace OAI.Geometry.Manifold.IsotopyExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function NNReal
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

open Skein.SeparatingCut JetGluing InverseFamilyAt
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] [SigmaCompactSpace X] [T2Space X]

lemma exists_smooth_cutoff (W : Set B) (d : B) (w : W∈𝓝 d) {U : Set B} (u : U∈𝓝 d) :
    ∃ k : B→B, ContDiff ℝ ∞ k ∧ k =ᶠ[𝓝 d] id ∧
      (∃ L : Set B, IsCompact L ∧ L ⊆ U ∧ ∀x ∉ L, k x = d) ∧ (∀x, k x ∈ W) := by
  let := FiniteDimensional.proper ℝ B
  obtain ⟨r, h, s⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem w u)
  let V := Metric.ball d (r/2)
  let Q := Metric.closedBall d (r/4)
  have one : Q ⊆ V := Metric.closedBall_subset_ball (by linarith : r/4 < r/2)
  obtain ⟨f, g, t, m, n⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, B) (n:=⊤) (s := V) Metric.isOpen_ball (t := Q)
    Metric.isClosed_closedBall one
  let k (x : B) := (1-f x) • d + f x • x
  have off {x:B} (hx:x∉V) : k x=d := by simp [k,notMem_support.mp (show x∉support f from m.symm ▸ hx)]
  refine ⟨k, ((contDiff_const.sub g.contDiff).smul contDiff_const).add
      (g.contDiff.smul contDiff_id), ?_, ?_, ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds d (show 0 < r/4 by linarith)] with y hi
    simp [k, (n y).mp hi]
  · refine ⟨Metric.closedBall d (r/2), isCompact_closedBall _ _, ?_,
        fun x i => off (mt (Metric.ball_subset_closedBall ·) i)⟩
    exact (Metric.closedBall_subset_ball (by linarith : r/2 < r)).trans (s.trans inter_subset_right)
  · intro x; apply s.trans inter_subset_left
    by_cases i : x ∈ V
    · have j := t (mem_range_self x)
      exact convex_ball d r (Metric.mem_ball_self h) (Metric.ball_subset_ball
          (by linarith : r/2 ≤ r) i)
        (sub_nonneg.mpr j.2) j.1 (sub_add_cancel (1 : ℝ) _)
    rw [off i]; exact Metric.mem_ball_self h

abbrev ExtendsJet (P : JetCondition E B X) (t : B) (e : X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X) :=
  ∀x ∈ P.K, e x = P.values (t, x) ∧ P.allowedDerivative (t, x) (spatialDerivative e x)

structure JetExtension (P : JetCondition E B X) (d : B) (U : Set X) (C : Set B)
    (e : B → X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X) : Prop where
  start : e d = Diffeomorph.refl _ _ _
  extends_jet : ∀ᶠ t in 𝓝 d, ExtendsJet P t (e t)
  smooth : ContMDiff (ProductModel B E) 𝓘(ℝ, E) ∞ (fun p : B×X => e p.1 p.2)
  smooth_inv : ContMDiff (ProductModel B E) 𝓘(ℝ, E) ∞ (fun p : B×X => (e p.1).symm p.2)
  compact_support : ∃K : Set X, IsCompact K ∧ K ⊆ U ∧ ∀x ∉ K, ∀t, e t x = x
  compact_parameter_support : ∃K : Set B, IsCompact K ∧ K ⊆ C ∧ ∀t ∉ K, e t = Diffeomorph.refl _ _ _

theorem exists_jetExtension (U : Set X) (d : B) (C : Set B) (c : C∈𝓝 d)
    (P : JetCondition E B X) (p : IsCompact P.K) (q : P.K ⊆ interior U)
    (l : ∀x ∈ P.K, ∃f : Flow B X, LocalSolution P d f x) : ∃ e, JetExtension P d U C e := by
  have := ChartedSpace.locallyCompactSpace E X
  obtain ⟨f, w, r⟩ := exists_compactFamily U P d p q l
  obtain ⟨T, i, j, a⟩ := w.compact_support
  obtain ⟨g, -, u⟩ := InverseFamilyAt.around_compact i a w.smooth_near w.initial_eq_id
  let W := {t|InverseFamilyAt E f g t}
  obtain ⟨k, z, v, s, o⟩ := exists_smooth_cutoff W d u c
  have hh (t : B) :=
    InverseFamilyAt.reparametrize (show InverseFamilyAt E f g (k t) from o t)
      (z.contDiffAt (x := t))
  let e := fun t => InverseFamilyAt.diffeomorph (f := along f k) t (along g k) (hh t)
  have he (t) (x : X) : e t x = f (k t, x) := rfl
  refine ⟨e, ?_⟩; constructor
  · apply Diffeomorph.ext; intro x; rw [he, v.self_of_nhds]; exact w.initial_eq_id _
  · filter_upwards [v, tube_compact p (p := MatchesJet P f) (x := d) r] with t j m x i
    have q0 : spatialDerivative (E := E) (e t) x = spatialDerivative (fun y => f (t, y)) x := by
      congr
      case e_f => funext y; rw [he,j]; rfl
    rw [q0, he, j]
    exact m x i i
  · exact fun p => (hh p.1).smooth p.2
  · exact fun p => (hh p.1).smooth_inv p.2
  · exact ⟨T, i, j, fun x i t => (he t x).trans (a x i _)⟩
  · refine s.imp fun K n => ?_
    refine ⟨n.1, n.2.1, fun t i => Diffeomorph.ext ?_⟩
    intro x; rw [he, n.2.2 t i]; exact w.initial_eq_id x

end

end OAI.Geometry.Manifold.IsotopyExtension

/-! ## Compact ambient extension along compact regions -/

namespace OAI.Geometry.Manifold.IsotopyExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

open Skein.SeparatingCut JetGluing InverseFamilyAt
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [SigmaCompactSpace X] [T2Space X]

structure GermExtension (U : Set X) (K : Set X) (d : B) (f : Flow B X)
    (C : Set B) (e : B → X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X) : Prop where
  start : e d = Diffeomorph.refl _ _ _
  eventually_eq : ∀x ∈ K, (fun p : B×X => e p.1 p.2) =ᶠ[𝓝 (d, x)] f
  smooth : ContMDiff (ProductModel B E) 𝓘(ℝ, E) ∞ (fun p : B×X => e p.1 p.2)
  smooth_inv : ContMDiff (ProductModel B E) 𝓘(ℝ, E) ∞ (fun p : B×X => (e p.1).symm p.2)
  compact_support : ∃L : Set X, IsCompact L ∧ L ⊆ U ∧ ∀x ∉ L, ∀t, e t x = x
  compact_parameter_support : ∃L : Set B, IsCompact L ∧ L ⊆ C ∧ ∀t ∉ L, e t = Diffeomorph.refl _ _ _

lemma exists_germExtension {U K : Set X} (k : IsCompact K) {d : B} (f : Flow B X)
    (q : ∀x ∈ K, f ∘ (fun y => (d, y)) =ᶠ[𝓝 x] id)
    (h : ∀x ∈ K, ∀ᶠ p in 𝓝 (d, x), ContMDiffAt (ProductModel B E) 𝓘(ℝ, E) ∞ f p)
    {C : Set B} (b : K ⊆ interior U) (r : C∈𝓝 d) : ∃e, GermExtension (E := E) U K d f C e := by
  have := ChartedSpace.locallyCompactSpace E X
  let Z:= interior U ∩ Prod.mk d ⁻¹' interior {p|SmoothAt (E:=E) f p} ∩ interior {y| f (d,y)=y}
  have u : IsOpen Z :=
    (isOpen_interior.inter (isOpen_interior.preimage (continuous_const.prodMk continuous_id))).inter
      isOpen_interior
  obtain ⟨L, a, i, p⟩ := exists_compact_between k u (fun y j =>
    ⟨⟨b j, mem_interior_iff_mem_nhds.mpr (h _ j)⟩, mem_interior_iff_mem_nhds.mpr (q _ j)⟩)
  let P : JetCondition E B X := ⟨L, f, fun _ _ => True, fun _ _ _ _ _ _ => trivial⟩
  obtain ⟨e, c⟩ :=
    exists_jetExtension U d C r P a (p.trans ((inter_subset_left (t := interior _)).trans
          inter_subset_left))
    (fun x j => ⟨f, mem_interior_iff_mem_nhds.mp (p j).2,
       mem_interior_iff_mem_nhds.mp (p j).1.2, Eventually.of_forall fun _ _ => ⟨rfl, trivial⟩⟩ )
  refine ⟨e, c.start, fun x j => ?_, c.smooth, c.smooth_inv, c.compact_support,
      c.compact_parameter_support⟩
  filter_upwards [continuousAt_fst.eventually c.extends_jet, continuousAt_snd.eventually
    (mem_interior_iff_mem_nhds.mp (i j))] with z h j
  exact (h z.2 j).1

end

end OAI.Geometry.Manifold.IsotopyExtension
