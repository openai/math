import OAI.Geometry.Manifold.EmbeddedLoop

/-!
Local solutions of affine first-jet constraints combine to give diffeomorphisms near a compact
framed locus.
-/

/-! ## Extension of first jets -/

namespace OAI.Geometry.Skein.Isotopy

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology Manifold.PartialDiffeomorph Skein SeparatingCut
noncomputable section

namespace JetExtension

variable {X : Type} [TopologicalSpace X] [ChartedSpace AmbientSpace X] [IsManifold (𝓡 4) ∞ X]
local notation "DM" => 𝓡 4
local notation "DR" => 𝓘(ℝ,ℝ)

def jacobian (f : X→X) (x : X) : AmbientSpace →L[ℝ] AmbientSpace := mfderiv DM DM f x

variable {a : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace X AmbientSpace}
    {f g : X→X} {v : X→ℝ} {x : X}

def chartInterpolate (a : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace X AmbientSpace)
    (v : X→ℝ) (f g : X→X) (x : X) :
    X :=
  a.symm (a (f x)+v x•(a (g x)-a (f x)))

omit [IsManifold (𝓡 4) ∞ X] in
lemma derivative_smul_of_eq_zero {g : X→AmbientSpace}
    (w : MDifferentiableAt DM DR v x)
    (h : MDifferentiableAt DM DM g x)
    (e : g x = 0) :
    mfderiv DM DM (v•g) x = v x•(mfderiv DM DM g x) := by

  let G : ℝ×AmbientSpace→AmbientSpace := fun z => z.1•z.2
  have m : HasFDerivAt G (v x•ContinuousLinearMap.snd ℝ ℝ AmbientSpace) (v x, g x) := by
    have k := (hasFDerivAt_fst (𝕜 := ℝ) (p := (v x, g x))).smul hasFDerivAt_snd
    simp only [e] at k

    have a : (ContinuousLinearMap.fst ℝ ℝ AmbientSpace).smulRight (0 : AmbientSpace) = 0 :=
      ContinuousLinearMap.ext fun y=> by simp
    rw [a, add_zero] at k
    rw [e]; exact k
  change mfderiv DM DM (G ∘ fun y => (v y, g y)) _ = _
  have u := mfderiv_prodMk w h
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at u
  rw [mfderiv_comp x m.differentiableAt.mdifferentiableAt (w.prodMk_space h),
      mfderiv_eq_fderiv, m.fderiv];erw [u]
  rfl

omit [IsManifold (𝓡 4) ∞ X] in
lemma jacobian_chartInterpolate
    (u : ContMDiffAt DM DM ∞ f x) (w : ContMDiffAt DM DM ∞ g x)
    (q : ContMDiffAt DM DR ∞ v x) (e : g x = f x) (d : f x ∈ a.source) :
    jacobian (chartInterpolate a v f g) x = jacobian f x + v x • (jacobian g x-jacobian f x) := by
  let l := a ∘ f
  let r := a ∘ g
  have l' := (a.contMDiffAt d).comp x u
  have r' := (a.contMDiffAt (e.symm ▸ d)).comp x w
  have p : (r-l) x = 0 := sub_eq_zero.mpr (congrArg a e)
  have s : (l+v•(r-l)) x = a (f x) := by change l x + v x•(r-l) x=_; rw [p,smul_zero,add_zero];rfl
  let o:(∞:WithTop ℕ∞)≠0 := by simp
  let z : AmbientSpace →L[ℝ] AmbientSpace := a.tangent (f x)
  have l₂ : mfderiv DM DM l x = z.comp (jacobian f x) :=
    mfderiv_comp x (OAI.Geometry.Manifold.PartialDiffeomorph.mdifferentiableAt a d) (u.mdifferentiableAt o)
  have r₂ : (mfderiv DM DM r x : AmbientSpace →L[ℝ] AmbientSpace) = z.comp (jacobian g x) := by
    dsimp only [r]; rw [mfderiv_comp x (OAI.Geometry.Manifold.PartialDiffeomorph.mdifferentiableAt a (e.symm ▸ d)) (w.mdifferentiableAt o), e];rfl

  have k : ContMDiffAt DM DM ∞ (v•(r-l)) x := q.smul (r'.sub l')
  change mfderiv DM DM (a.symm ∘ (l+v•(r-l))) _ = _
  erw [mfderiv_comp x (a.symm.mdifferentiableAt o (s.symm ▸ a.mem_target d))
      ((l'.add k).mdifferentiableAt o),
    mfderiv_add (l'.mdifferentiableAt o) (k.mdifferentiableAt o),
    derivative_smul_of_eq_zero (q.mdifferentiableAt o) ((r'.sub l').mdifferentiableAt o) p,
    mfderiv_sub (r'.mdifferentiableAt o) (l'.mdifferentiableAt o), l₂, r₂, s]
  change (a.symm.tangent _).comp (z.comp (jacobian f x) +
      (v x•(z.comp (jacobian g x) - z.comp (jacobian f x)))) = _
  apply ContinuousLinearMap.ext
  intro y
  change a.symm.tangent _ (z ((jacobian f x) y)+v x•(z ((jacobian g x) y)-z ((jacobian f x) y))) =
    (jacobian f x) y + v x•((jacobian g x) y-(jacobian f x) y)
  rw [map_add, map_smul, map_sub]
  repeat rw [show ∀y, a.symm.tangent (a (f x)) (z y) = y from fun y => DFunLike.congr_fun (a.tangent_symm_comp d) y]

abbrev Flow (X : Type) := ℝ×X → X

abbrev TangentMap := AmbientSpace →L[ℝ] AmbientSpace

structure JetConstraint (X : Type) where
  locus : Set X
  value : Flow X
  admissible : (ℝ×X) → TangentMap → Prop
  affine : ∀p (l r : TangentMap) (t : ℝ), admissible p l → admissible p r → admissible p (l+t•(r-l))

variable {P : JetConstraint X} {d : ℝ}

def SatisfiesAt (P : JetConstraint X) (f : Flow X) (p : ℝ×X) : Prop :=
  p.2 ∈ P.locus → f p = P.value p ∧ P.admissible p (jacobian (fun y => f (p.1, y)) p.2)

omit [IsManifold (𝓡 4) ∞ X] in
lemma satisfiesAt_congr {p : ℝ×X} {f g : Flow X}
    (e : f =ᶠ[𝓝 p] g) : SatisfiesAt P f p → SatisfiesAt P g p := by
  intro h m
  have a := h m
  have u :=
    (((continuous_const (y := p.1)).prodMk continuous_id').continuousAt (x := p.2)).eventually e
  have d : jacobian (fun y => f (p.1, y)) p.2 = jacobian (fun y => g (p.1, y)) p.2 :=
    EventuallyEq.mfderiv_eq (I := DM) (I' := DM) u
  rw [← d]
  exact ⟨e.self_of_nhds.symm.trans a.1, a.2⟩

abbrev SmoothAt (f : Flow X) (p : ℝ×X) :=
  ContMDiffAt (SeparatingCut.TimeProductModel AmbientSpace) DM ∞ f p

structure LocalExtension (P : JetConstraint X) (d : ℝ) (f : Flow X) (x : X) : Prop where
  eventually_id : ∀ᶠ y in 𝓝 x, f (d, y) = y
  eventually_smooth : ∀ᶠ z in 𝓝 (d, x), SmoothAt f z
  eventually_satisfies : ∀ᶠ z in 𝓝 (d, x), SatisfiesAt P f z

omit [IsManifold (𝓡 4) ∞ X] in
lemma LocalExtension.eventually_localExtension {f : Flow X} (s : LocalExtension P d f x) :
    ∀ᶠ y in 𝓝 x, LocalExtension P d f y :=
  (s.eventually_id.eventually_nhds.and
      ((((continuous_const (y := d)).prodMk continuous_id').continuousAt (x := x)).eventually
    (s.eventually_smooth.eventually_nhds.and s.eventually_satisfies.eventually_nhds))).mono fun _ i => ⟨i.1, i.2.1, i.2.2⟩

structure CompactExtension (d : ℝ) (f : Flow X) : Prop where
  at_base : ∀x, f (d, x) = x
  eventually_smooth : ∀x, ∀ᶠ z in 𝓝 (d, x), SmoothAt f z
  compact_support : ∃T : Set X, IsCompact T ∧ ∀ x ∉ T, ∀s, f (s, x) = x

abbrev SatisfiesNear (P : JetConstraint X) (d : ℝ) (f : Flow X) (x : X) :=
  ∀ᶠ z in 𝓝 (d, x), SatisfiesAt P f z

variable {f g : Flow X} (a : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace X AmbientSpace)

open scoped Classical in

def splice (v : X→ℝ) (f g : Flow X) : Flow X := fun p =>
  if v p.2 = 0 then f p else a.symm (a (f p)+v p.2•(a (g p)-a (f p)))

def interpolateFlow (v : X→ℝ) (f g : Flow X) : Flow X := fun p =>
  a.symm (a (f p)+v p.2•(a (g p)-a (f p)))

variable {T : Set X} (v : X→ℝ) (w : CompactExtension d f)
    (k : ∀x ∈ T, LocalExtension P d g x)
    (p : T ⊆ a.source)
    (s : ContMDiff DM DR ∞ v)
    (h : support v ⊆ T)
    (c : IsCompact T) [T2Space X]
include w

omit [IsManifold (𝓡 4) ∞ X] [T2Space X] in
lemma splice_eventually_interpolate (i : x ∈ a.source) :
    splice a v f g =ᶠ[𝓝 (d, x)] interpolateFlow a v f g := by
  classical
  unfold splice interpolateFlow
  filter_upwards [(w.eventually_smooth x).self_of_nhds.continuousAt.eventually
    (a.open_source.mem_nhds ((w.at_base x).symm ▸ i))] with q b
  split_ifs with k
  · rw [k, zero_smul, add_zero, a.symm_apply_apply b]
  rfl

omit w
include h c
omit [IsManifold (𝓡 4) ∞ X] in
lemma splice_eventually_left (i : x ∉ T) :
    splice a v f g =ᶠ[𝓝 (d, x)] f := by
  classical
  filter_upwards [(continuousAt_snd (p := (d, x))).eventually
    (c.isClosed.isOpen_compl.mem_nhds i)] with u q using
    ite_eq_left (notMem_support.mp (fun m => q (h m)))

include w k s p
omit [IsManifold (𝓡 4) ∞ X] in
lemma compactExtension_splice : CompactExtension d (splice a v f g) := by
  classical
  have n (x) : (splice a v f g) (d, x) = x ∧ ∀ᶠz in 𝓝 (d, x), SmoothAt (splice a v f g) z := by
    by_cases b : x ∈ T
    · have u := splice_eventually_interpolate (g := g) a v w (p b)
      let i := (k x b)
      have j : a (f (d, x))+v (d, x).2•(a (g (d, x))-a (f (d, x))) = a x := by
        rw [w.at_base, i.eventually_id.self_of_nhds, sub_self, smul_zero, add_zero]
      constructor
      · rw [u.self_of_nhds, interpolateFlow, j, a.symm_apply_apply (p b)]
      let al : ℝ×X→AmbientSpace := fun z => a (f z)+v z.2•(a (g z)-a (f z))

      have m :
          ∀ᶠz in 𝓝 (d, x), ContMDiffAt (SeparatingCut.TimeProductModel AmbientSpace) DM ∞ al z := by
        filter_upwards [w.eventually_smooth x, i.eventually_smooth,
            (w.eventually_smooth x).self_of_nhds.continuousAt.eventually
            (a.open_source.mem_nhds ((w.at_base x).symm ▸ p b)),
            i.eventually_smooth.self_of_nhds.continuousAt.eventually
            (a.open_source.mem_nhds (i.eventually_id.self_of_nhds.symm ▸ p b))]
          with z l r ha hb using
          ((a.contMDiffAt ha).comp z l).add ((s.comp contMDiff_snd).contMDiffAt.smul
            (((a.contMDiffAt hb).comp z r).sub ((a.contMDiffAt ha).comp z l)))

      filter_upwards [m, u.eventually_nhds, m.self_of_nhds.continuousAt.eventually
        (a.open_target.mem_nhds (show al (d, x) ∈ _ from (show a x = al (d, x) from j.symm) ▸ a.mem_target (p b)))] with y i t u
      exact ((a.symm.contMDiffAt u).comp y i).congr_of_eventuallyEq t
    have u := splice_eventually_left (f := f) (g := g) (d := d) a v h c b
    refine ⟨u.self_of_nhds.trans (w.at_base x), ?_⟩
    filter_upwards [u.eventually_nhds, w.eventually_smooth x] with y t
      l using l.congr_of_eventuallyEq t

  obtain ⟨D, l, m⟩ := w.compact_support
  exact ⟨fun x => (n x).1, fun x => (n x).2, D∪T, l.union c,
    fun x r t =>
      (splice_eventually_left (d := t) _ v h c (fun k => r (Or.inr k))).self_of_nhds.trans (m x (fun k => r (Or.inl k)) t)⟩

omit [IsManifold (𝓡 4) ∞ X] in
lemma satisfiesNear_splice (u : SatisfiesNear P d f x) :
    SatisfiesNear P d (splice a v f g) x := by
  classical
  by_cases b : x ∈ T
  · let i := k x b
    filter_upwards [u, i.eventually_satisfies, (splice_eventually_interpolate (g := g) a v w
          (p b)).eventually_nhds,
      w.eventually_smooth x, i.eventually_smooth, (w.eventually_smooth x).self_of_nhds.continuousAt.eventually
        (a.open_source.mem_nhds ((w.at_base x).symm ▸ p b))]
      with z l r t n n' e
    apply satisfiesAt_congr (f := interpolateFlow a v f g) (EventuallyEq.symm t)
    intro d
    have y : g z = f z := (r d).1.trans (l d).1.symm
    refine ⟨by rw [interpolateFlow, y, sub_self, smul_zero, add_zero, a.symm_apply_apply e, (l d).1], ?_⟩
    change P.admissible z (jacobian (chartInterpolate a v (fun y => f (z.1, y))
          (fun y => g (z.1, y))) z.2)

    let j :
        ContMDiffAt DM (SeparatingCut.TimeProductModel AmbientSpace) ∞
          (fun y : X => (z.1, y)) z.2 :=
      contMDiff_const.prodMk contMDiff_id |>.contMDiffAt
    erw [jacobian_chartInterpolate (n.comp z.2 j) (n'.comp z.2 j) s.contMDiffAt y e]
    exact P.affine z _ _ _ (l d).2 (r d).2
  filter_upwards [u, (splice_eventually_left (d := d) (f := f) (g := g) a v h c
        b).eventually_nhds] with q l j
    using satisfiesAt_congr (f := f) (EventuallyEq.symm j) l

omit w c s
omit [T2Space X] in
omit [IsManifold (𝓡 4) ∞ X] in
lemma satisfiesNear_splice_of_one (q : ∀ᶠ y in 𝓝 x, v y = 1) :
    SatisfiesNear P d (splice a v f g) x := by
  classical
  have b := h (mem_support.mpr (show v x ≠ 0 from q.self_of_nhds ▸ one_ne_zero))
  let i := k x b
  have u : splice a v f g =ᶠ[𝓝 (d, x)] g := by
    filter_upwards [(continuousAt_snd (p := (d, x))).eventually q,
      i.eventually_smooth.self_of_nhds.continuousAt.eventually (a.open_source.mem_nhds (i.eventually_id.self_of_nhds.symm ▸ p b))]
      with z u l
    simp [splice, u];exact a.symm_apply_apply l
  filter_upwards [u.eventually_nhds, i.eventually_satisfies] with z e d using satisfiesAt_congr (f := g) (EventuallyEq.symm e) d
omit k p h

theorem exists_compactExtension [SigmaCompactSpace X] (P : JetConstraint X) (d : ℝ)
    (m : IsCompact P.locus)
    (l : ∀x ∈ P.locus, ∃f : Flow X, LocalExtension P d f x) :
    ∃ f : Flow X, CompactExtension d f ∧ ∀x ∈ P.locus, SatisfiesNear P d f x := by
  classical
  have := ChartedSpace.locallyCompactSpace AmbientSpace X
  have step (x : X) :
      ∃U∈𝓝 x, x ∈ P.locus → ∀f : Flow X, CompactExtension d f → ∃t, CompactExtension d t ∧
      ∀y, SatisfiesNear P d f y ∨ y ∈ U → SatisfiesNear P d t y := by
    by_cases i : x ∈ P.locus
    swap
    · exact ⟨_, univ_mem, fun h => False.elim (i h)⟩
    obtain ⟨g, u⟩ := l x i
    let a := ofChartAt AmbientSpace X x

    obtain ⟨T, ⟨j, c⟩, e⟩ := (compact_basis_nhds x).eventually_iff.mp
      (u.eventually_localExtension.and (a.open_source.mem_nhds (mem_ofChartAt_source _ _ _)))
    obtain ⟨L, ⟨k, c'⟩, p⟩ := (compact_basis_nhds x).mem_iff.mp (interior_mem_nhds.mpr j)
    obtain ⟨v, w, -, h, q⟩ := exists_contMDiff_support_eq_eq_one_iff DM (n:=⊤) isOpen_interior
      c'.isClosed p
    let r : ∀y ∈ T, LocalExtension P d g y := fun y i => (e i).1
    let t : T ⊆ a.source := fun {y} i => (e i).2
    let s : support v ⊆ T := h.symm ▸ interior_subset
    refine ⟨{y|∀ᶠ z in 𝓝 y,v z=1},((show ∀ᶠy in 𝓝 x,v y=1 from eventually_of_mem k fun y i=>
      (q y).mp i)).eventually_nhds, fun _ f u => ?_⟩
    exact ⟨_, compactExtension_splice a v u r t w s c, fun y i => i.elim
        (satisfiesNear_splice a v u r t w s c)
      (fun j => satisfiesNear_splice_of_one a v r t s j)⟩
  choose U h k using step
  show ∃f, CompactExtension d f ∧ _
  obtain ⟨T, n, c⟩ := m.elim_nhds_subcover U (fun x _ => h x)

  suffices ∃f, CompactExtension d f ∧ ∀x∈⋃y ∈ T, U y, SatisfiesNear P d f x by
    exact this.imp fun _ b => ⟨b.1, fun _ i => b.2 _ (c i)⟩
  clear c
  induction T using Finset.induction with
  | empty =>
    exact ⟨Prod.snd, ⟨fun _ => rfl, fun _ => Eventually.of_forall
          fun _ => contMDiff_snd.contMDiffAt,
      ∅,isCompact_empty,fun _ _ _=>rfl⟩,by simp⟩
  | @insert y S _ ih =>
    obtain ⟨f, w, t⟩ := ih (fun z i => n z (Finset.mem_insert_of_mem i))
    obtain ⟨g, u, s⟩ := k y (n y (Finset.mem_insert_self ..)) f w
    refine ⟨g, u, fun x i => s _ ?_⟩
    obtain ⟨z, r, b⟩ := mem_iUnion₂.mp i
    exact (Finset.mem_insert.mp r).elim (fun h => Or.inr (h ▸ b))
      (fun i => Or.inl (t x (mem_iUnion₂.mpr ⟨z, i, b⟩)))

abbrev SelfDiffeomorph (X : Type) [TopologicalSpace X] [ChartedSpace AmbientSpace X] :=
  X ≃ₘ⟮𝓡 4, 𝓡 4⟯ X

abbrev RealizesJet (P : JetConstraint X) (t : ℝ) (f : SelfDiffeomorph X) :=
  ∀x ∈ P.locus, f x = P.value (t, x) ∧ P.admissible (t, x) (jacobian f x)

open SeparatingCut

theorem exists_diffeomorph_near [SigmaCompactSpace X] (P : JetConstraint X) (d : ℝ)
    (m : IsCompact P.locus)
    (l : ∀x ∈ P.locus, ∃f : Flow X, LocalExtension P d f x)
      (o : Manifold.ChartOrientation AmbientSpace X) :
    ∀ᶠt in 𝓝 d, ∃e : SelfDiffeomorph X, Nonempty (Isotopy e) ∧
      o.PreservesOrientation o e.toPartialDiffeomorph ∧ RealizesJet P t e := by
  have := ChartedSpace.locallyCompactSpace AmbientSpace X
  obtain ⟨f, w, r⟩ := exists_compactExtension P d m l
  obtain ⟨T, c, h⟩ := w.compact_support
  obtain ⟨g, -, u⟩ := FamilyInverse.exists_compact_family c h w.eventually_smooth w.at_base
  have b := tube_compact m (p := SatisfiesAt P f) (x := d) r
  filter_upwards [eventually_between u, b] with t v n
  let q : ∀s, FamilyInverse AmbientSpace (FamilyInverse.changeTime (smoothInterpolate d t) f)
      (FamilyInverse.changeTime (smoothInterpolate d t) g) s :=
    fun s => FamilyInverse.reparam (smoothInterpolate_smooth d t).contDiffAt (v _ (transition_mem s))

  let z : Isotopy (q 1).diffeo :=
    { step := fun s => (q s).diffeo
      starts := Diffeomorph.ext (by
        intro x
        change f (smoothInterpolate d t 0, x) = x
        rw [smoothInterpolate_zero, w.at_base])
      ends := rfl
      smooth := fun x => (q x.1).smooth x.2
      smooth_inv := fun x => (q x.1).inverse_smooth x.2 }
  refine ⟨_, ⟨z⟩, positive_step o z 1, ?_⟩
  intro x i
  change f (smoothInterpolate d t 1, x) = _ ∧ P.admissible (t, x)
    (jacobian (fun y => f (smoothInterpolate d t 1, y)) x)
  rw [smoothInterpolate_one]
  exact n x i i

end JetExtension

end

end OAI.Geometry.Skein.Isotopy

/-! ## Isotopy -/

namespace OAI.Geometry.Skein.Isotopy

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology Manifold.PartialDiffeomorph Skein SeparatingCut
noncomputable section

namespace CompactFraming

variable {X : Type} [TopologicalSpace X] [ChartedSpace AmbientSpace X]
open JetExtension

local notation "Fmx" => (AmbientSpace →L[ℝ] Euclidean 2)

@[ext]
structure Framing (X : Type) [TopologicalSpace X] where
  frame : X→Fmx
  locus : Set X
  support_subset : Function.support frame ⊆ locus
  isCompact_locus : IsCompact locus

abbrev frameSupport (L : Framing X) := support L.frame

def jetConstraint (L : ℝ→Framing X) (d : ℝ) (G : Flow X) : JetConstraint X where
  locus := (L d).locus
  value := G
  admissible p := fun B => p.2 ∈ frameSupport (L d) → ((L p.1).frame (G p)).comp B = (L d).frame p.2
  affine := by
    intro p l r t h j w
    let v := (L p.1).frame (G p)
    let z := (L d).frame p.2
    change v.comp _ = _
    refine ContinuousLinearMap.ext fun y => ?_
    have a : v (l y) = z y := DFunLike.congr_fun (h w) y
    have b : v (r y) = z y := DFunLike.congr_fun (j w) y
    change v (l y+t•(r y-l y)) = z y
    rw [map_add, map_smul, map_sub, b, a, sub_self, smul_zero, add_zero]

structure LocalMotion (L : ℝ→Framing X) (d : ℝ) (G : Flow X) : Prop where
  image_support : ∀ᶠ t in 𝓝 d, (fun y => G (t, y)) '' frameSupport (L d) = frameSupport (L t)
  local_extensions : ∀x ∈ (L d).locus, ∃ f : Flow X, LocalExtension (jetConstraint L d G) d f x

def PullsBack (A B : Framing X) (e : SelfDiffeomorph X) :=
   ∀x, (B.frame (e x)).comp (jacobian e x) = A.frame x

variable [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] [T2Space X]

lemma exists_motion_near {L : ℝ→Framing X} {d : ℝ} {G : Flow X} (h : LocalMotion L d G)
    (o : Manifold.ChartOrientation AmbientSpace X) :
    ∀ᶠt in 𝓝 d, ∃e : SelfDiffeomorph X, Nonempty (Isotopy e) ∧
      o.PreservesOrientation o e.toPartialDiffeomorph ∧ PullsBack (L d) (L t) e ∧
      EqOn e (fun y => G (t, y)) (L d).locus := by
  filter_upwards [h.image_support, exists_diffeomorph_near (jetConstraint L d G) d
      (L d).isCompact_locus h.local_extensions o] with t b s
  obtain ⟨e, u, v, r⟩ := s
  have a : EqOn e (fun y => G (t, y)) (L d).locus := fun x i => (r x i).1
  refine ⟨e, u, v, ?_, a⟩

  have p : e '' frameSupport (L d) = frameSupport (L t) :=
    (a.mono (L d).support_subset).image_eq.trans b
  intro x
  by_cases i : x ∈ frameSupport (L d)
  · have j := (L d).support_subset i
    let m := (r x j).2
    rw [a j]; exact m i
  have z : e x∉frameSupport (L t) := by rw [← p,(show Injective (e:X→X) from e.injective).mem_set_image]; exact i
  rw [notMem_support.mp i, notMem_support.mp z, ContinuousLinearMap.zero_comp]

end CompactFraming

end

end OAI.Geometry.Skein.Isotopy
