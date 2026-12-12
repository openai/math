import OAI.Geometry.Skein.SeparatingCut.AmbientIsotopy
import OAI.Geometry.Skein.SeparatingCut.LevelChart

/-!
At a transverse cut, extend the slice frame to a product frame. A supported ambient isotopy brings
the given filling into this form near the cut.
-/

/-! ## Lift smooth families from Y to motions on X -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open TimeSpace

variable {S : Ambient} {t : ℝ} {A : Set ℝ}
    {f g : TimeSpace S → S.Y}

lemma FamilyInverse.flip {z} (h : FamilyInverse (Euclidean 3) f g z) :
    FamilyInverse (Euclidean 3) g f z :=
  ⟨h.fg, h.gf, h.inverse_smooth, h.smooth⟩

namespace TimeCutoff

variable (σ : TimeCutoff t A) (f : TimeSpace S → S.Y)

open Classical in
def lift (p : ℝ × S.X) : S.X :=
  if p.2 ∈ S.collar.target then
    S.collar (S.height p.2, f (σ.τ (p.1, S.height p.2), (S.collar.symm p.2).2))
  else p.2

lemma lift_collar (s : ℝ) {z : ℝ} (h : z ∈ collarInterval) (y) :
    σ.lift f (s, S.collar (z, y)) = S.collar (z, f (σ.τ (s, z), y)) := by
  have e : (z,y) ∈ S.collar.source := by rw [S.collar_source]; exact h
  simp [lift, S.collar.mem_target e, S.collar_height _ e, e]

lemma lift_height (s x) :
    S.height (σ.lift f (s, x)) = S.height x := by
  unfold lift; dsimp only; split
  next h =>
    apply S.collar_height
    rw [S.collar_source]
    change x ∈ S.height ⁻¹' collarInterval
    rwa [← S.collar_target]
  rfl

variable {f}

lemma lift_at_same (s x) (j : ∀ y, f (σ.τ (s, S.height x), y) = y) :
    σ.lift f (s, x) = x := by
  by_cases h : x ∈ S.collar.target
  · simp only [lift, h, ↓reduceIte, j]
    rw [← S.height_symm h, Prod.mk.eta, S.collar.apply_symm_apply h]
  exact ite_eq_right h

lemma lift_outer (d : ∀ y, SmoothIdentityGerm f t y)
    {x} (h : S.height x ∉ A) :
    ∀ᶠ y in 𝓝 x, ∀ s, σ.lift f (s, y) = y := by
  filter_upwards [S.height_cont.continuousAt.eventually (σ.outer _ h)] with y e s
  apply σ.lift_at_same
  rw [e]
  exact fun z => (d z).base_id

lemma lift_rev (e : ∀ s z, FamilyInverse (Euclidean 3) f g (σ.τ (s, z)))
    (s x) :
    σ.lift g (s, σ.lift f (s, x)) = x := by
  by_cases v : x ∈ S.collar.target
  · have j := S.collar.mem_source v
    rw [S.collar_source] at j
    rw [← S.collar.apply_symm_apply v,
      ← Prod.mk.eta (p := S.collar.symm x),
      σ.lift_collar f s j, σ.lift_collar g s j, (e s _).gf]
  simp [lift, v]

lemma lift_sm (incl : A ⊆ collarInterval)
    (d : ∀ y, SmoothIdentityGerm f t y)
    (e : ∀ s z, FamilyInverse (Euclidean 3) f g (σ.τ (s, z))) :
    ContMDiff (TimeProductModel AmbientSpace) (𝓡 4) ∞ (σ.lift f) := by
  intro p
  by_cases j : p.2 ∈ S.collar.target
  · let r : ℝ × S.X → TimeSpace S :=
      fun q => (S.height q.2, f (σ.τ (q.1, S.height q.2), (S.collar.symm q.2).2))
    have b : r p ∈ S.collar.source := by
      rw [S.collar_source]
      change p.2 ∈ S.height ⁻¹' collarInterval
      rwa [← S.collar_target]
    suffices a : ContMDiffAt (TimeProductModel AmbientSpace) timeModel ∞ r p by
      apply ((S.collar.contMDiffAt b).comp _ a).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd (p := p) |>.eventually
        (S.collar.open_target.mem_nhds j)] with q m
      exact ite_eq_left m
    let H : ℝ × S.X → ℝ := S.height ∘ Prod.snd
    let V : ℝ × S.X → S.Y := Prod.snd ∘ S.collar.symm ∘ Prod.snd
    let T : ℝ × S.X → ℝ := fun q => σ.τ (q.1, H q)
    have h : ContMDiffAt (TimeProductModel AmbientSpace) 𝓘(ℝ, ℝ) ∞ H p :=
      (S.height_smooth.comp contMDiff_snd).contMDiffAt
    have v : ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 3) ∞ V p :=
      sm_snd.contMDiffAt.comp p ((S.collar.symm.contMDiffAt j).comp p
        contMDiff_snd.contMDiffAt)
    have u : ContMDiffAt (TimeProductModel AmbientSpace) 𝓘(ℝ, ℝ) ∞ T p :=
      σ.smooth.contMDiff.contMDiffAt.comp p
        (contMDiff_fst.contMDiffAt.prodMk_space h)
    exact pair_sm h (((e p.1 (H p)).smooth (V p)).comp₂
      (x := p) (f := T) (g := V) (h := f) u v)
  have v : S.height p.2 ∉ A := fun i =>
    j (S.collar_target.symm ▸ (show p.2 ∈ S.height ⁻¹' collarInterval from incl i))
  apply contMDiff_snd.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd (p := p) |>.eventually (σ.lift_outer d v)]
    with q u using u q.1

lemma lift_times (incl : A ⊆ collarInterval) (d : ∀ y, SmoothIdentityGerm f t y)
    (d' : ∀ y, SmoothIdentityGerm g t y)
    (e : ∀ s z, FamilyInverse (Euclidean 3) f g (σ.τ (s, z))) (s) :
    FamilyInverse AmbientSpace (σ.lift f) (σ.lift g) s :=
  let v := fun s z => (e s z).flip
  ⟨σ.lift_rev e s, σ.lift_rev v s, fun _ => σ.lift_sm incl d e _,
    fun _ => σ.lift_sm incl d' v _⟩

lemma realize {t : ℝ} {f g : TimeSpace S → S.Y} {A : Set ℝ}
    (incl : A ⊆ collarInterval) (a : A ∈ 𝓝 t)
    (d : ∀ y, SmoothIdentityGerm f t y) (v : ∀ y, SmoothIdentityGerm g t y)
    (e : ∀ᶠ z in 𝓝 t, FamilyInverse (Euclidean 3) f g z) :
    ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl S ∧
      (∀ x, S.height x ∉ A → ∀ᶠ y in 𝓝 x, ∀ s, (γ.step s).f y = y) ∧
      (∀ s x, S.height ((γ.step s).f x) = S.height x) ∧
      (∀ s x, S.height x = t → (γ.step s).f x = x) ∧
      ∀ y, ((γ.step 1).f.symm ∘ S.collar) =ᶠ[𝓝 (t, y)] S.collar ∘ tag f := by
  obtain ⟨r, b⟩ := schedule a e
  let T := r.lift_times incl v d (fun s z => (b s z).flip)
  have i : ∀ x, r.lift g (0, x) = x := by
    intro x
    apply r.lift_at_same
    rw [r.start]
    exact fun y => (v y).base_id
  refine ⟨FamilyInverse.route T i, FamilyInverse.route_start T i,
    fun _ h => r.lift_outer v h, r.lift_height g, ?_, ?_⟩
  · intro s x u
    show r.lift g (s, x) = x
    apply r.lift_at_same
    rw [u, r.center]
    exact fun y => (v y).base_id
  · intro y
    have j := ((continuousAt_fst (p := (t, y))).eventually (eventually_mem_set.mpr a))
    filter_upwards [j, (continuousAt_fst (p := (t, y))).eventually r.finish]
      with z q u
    show r.lift f (1, S.collar (z.1, z.2)) = S.collar (z.1, f z)
    rw [r.lift_collar f 1 (incl q), u]

end TimeCutoff

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Bumping on Y while preserving a product -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open TimeSpace FrameField
variable {S : Ambient} {t : ℝ} {y : S.Y}
    {τ : TimeSpace S → ℝ} {w : TimeSpace S → S.Y}
    {B : FrameField (Euclidean 3) S.Y}

def retime (τ : TimeSpace S → ℝ) (z : TimeSpace S) := (τ z, z.2)

lemma SmoothIdentityGerm.retime_at (h : SmoothIdentityGerm w t y) (e : ∀ u, τ (t, u) = t)
    (r : SmoothNear timeModel 𝓘(ℝ, ℝ) τ (t, y)) :
    SmoothIdentityGerm (w ∘ retime τ) t y :=
  ⟨h.smoothNear.comp_at (smooth_pair r smooth_snd) (Prod.ext (e _) rfl),
   h.fix.mono fun u g => by
    show w (τ (t, u), u) = u
    rw [e, g]⟩

lemma tag_pull_eq (h : SmoothIdentityGerm w t y) (B : FrameField (Euclidean 3) S.Y) :
    pull TimeSpaceModel (tag w) (prod B) =ᶠ[𝓝 (t, y)] pull TimeSpaceModel w B :=
  FrameField.pull_comp (x := (t, y)) (f := tag w) (g := Prod.snd) B smooth_snd
    (smooth_tag h.smoothNear)

lemma time_pull_eq (a : SmoothNear timeModel timeModel (retime τ) (t, y))
    (B : FrameField (Euclidean 3) S.Y) :
    pull TimeSpaceModel (retime τ) (prod B) =ᶠ[𝓝 (t, y)] prod B :=
  FrameField.pull_comp (x := (t, y)) (f := retime τ) (g := Prod.snd) B smooth_snd a

lemma StraightensFrame.product_retime (h : StraightensFrame (prod B) (prod B) w t y)
    (e : ∀ u, τ (t, u) = t)
    (r : SmoothNear timeModel 𝓘(ℝ, ℝ) τ (t, y)) :
    StraightensFrame (prod B) (prod B) (w ∘ retime τ) t y := by
  let f := retime τ
  let a : SmoothNear timeModel timeModel f (t, y) := smooth_pair r smooth_snd
  let i : f (t, y) = (t, y) := Prod.ext (e _) rfl
  let b := h.toSmoothIdentityGerm.retime_at e r
  let q : FrameField.pull TimeSpaceModel w B =ᶠ[𝓝 (t, y)] prod B :=
    (tag_pull_eq h.toSmoothIdentityGerm B).symm.trans h.pull
  refine ⟨b, ?_⟩
  calc
    _ =ᶠ[𝓝 (t, y)] FrameField.pull TimeSpaceModel (w ∘ f) B :=
      tag_pull_eq b B
    _ =ᶠ[𝓝 (t, y)] FrameField.pull TimeSpaceModel f (FrameField.pull TimeSpaceModel w B) :=
      (through B h.smoothNear a i).symm
    _ =ᶠ[𝓝 (t, y)] FrameField.pull TimeSpaceModel f (prod B) :=
      pull_eventuallyEq TimeSpaceModel (A := FrameField.pull TimeSpaceModel w B) (B := prod B) a.cont.tendsto (i.symm ▸ q)
    _ =ᶠ[𝓝 (t, y)] _ := time_pull_eq a B

lemma extend_straightening {A : FrameField TimeSpaceModel (TimeSpace S)} {D U K : Set S.Y}
    (hU : IsOpen U) (hK : IsClosed K) (k : K ⊆ U)
    (h : ∀ y ∈ D, A =ᶠ[𝓝 (t, y)] prod B)
    (g : ∀ y ∈ U, StraightensFrame A (prod B) w t y) :
    ∃ f, (∀ y, SmoothIdentityGerm f t y) ∧ ∀ y ∈ D ∪ K, StraightensFrame A (prod B) f t y := by
  classical
  obtain ⟨χ, u, _, d, b⟩ := Manifold.exists_smooth_cutoff (𝓡 3) hU.isClosed_compl hK
    (Set.disjoint_left.mpr fun _ i j => i (k j))
  let τ := fun z : TimeSpace S => t + χ z.2 * (z.1-t)
  let W := w ∘ retime τ
  let f := fun z : TimeSpace S => if z.2 ∈ U then W z else z.2
  let sm : ContMDiff timeModel 𝓘(ℝ, ℝ) ∞ τ :=
    contMDiff_const.add ((u.comp sm_snd).smul (sm_fst.sub contMDiff_const))
  let e : ∀ y, τ (t,y) = t := fun _ => by simp [τ]
  have onU (y) (hy : y ∈ U) : f =ᶠ[𝓝 (t, y)] W := by
    filter_upwards [continuousAt_snd (p := (t, y)) |>.eventually (hU.mem_nhds hy)]
    exact fun _ i => ite_eq_left i
  have offU (y) (i : y ∉ U) : f =ᶠ[𝓝 (t, y)] Prod.snd := by
    filter_upwards [continuousAt_snd (p := (t, y)) |>.eventually (d y i)] with z r
    unfold f
    split
    next hz =>
      show w (retime τ z) = _
      have a := (g _ hz).base_id
      simpa [retime, τ, r]
    rfl
  refine ⟨f, ?_, ?_⟩
  · intro y
    by_cases v : y ∈ U
    · exact ((g y v).toSmoothIdentityGerm.retime_at e (.of sm)).congr (onU y v)
    exact SmoothIdentityGerm.refl.congr (offU y v)
  intro y i
  rcases i with i|i
  · by_cases v : y ∈ U
    · exact ((((g y v).compare (h y i).symm).product_retime e (.of sm)).compare
        (h y i)).congr (onU y v)
    exact (StraightensFrame.refl_of (h y i)).congr (offU y v)
  apply (g y (k i)).congr
  filter_upwards [onU y (k i), continuousAt_snd (p := (t, y)) |>.eventually (b y i)]
    with z r j
  calc
    _ = w (retime τ z) := r
    _ = w z := congrArg w (Prod.ext (by simp [retime, τ, j]) rfl)

end

end OAI.Geometry.Skein.SeparatingCut

/-! Induction on patches. -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open TimeSpace FrameField
variable {S : Ambient} {t : ℝ} {f g : TimeSpace S → S.Y}

lemma untag_sm {z} (e : ContMDiffAt (TimeProductModel (Euclidean 3)) (𝓡 3) ∞ f z) :
    ContMDiffAt timeModel (𝓡 3) ∞ f z := by
  unfold TimeProductModel at e
  rw [← modelWithCornersSelf_prod] at e
  exact e

lemma SmoothIdentityGerm.inverse (h : ∀ y, SmoothIdentityGerm f t y) :
    ∃ g, (∀ y, SmoothIdentityGerm g t y) ∧ ∀ᶠ s in 𝓝 t, FamilyInverse (Euclidean 3) f g s := by
  have s : ∀ y : S.Y, SmoothNear (TimeProductModel (Euclidean 3)) (𝓡 3) f (t, y) := by
    intro y
    have e := (h y).smoothNear
    unfold TimeProductModel
    rw [← modelWithCornersSelf_prod]
    exact e
  obtain ⟨g, k⟩ := FamilyInverse.exists_local_family s (fun y => (h y).base_id)
  refine ⟨g, fun y => ⟨?_, Eventually.of_forall fun w => ?_⟩, k⟩
  · unfold SmoothNear
    filter_upwards [continuousAt_fst (p := (t, y)) |>.eventually k] with z d
    exact untag_sm (d.inverse_smooth z.2)
  · have v := k.self_of_nhds.gf w
    rwa [(h w).base_id] at v

variable {w : TimeSpace S → S.Y} {y}
    {A R : FrameField TimeSpaceModel (TimeSpace S)} {B : FrameField (Euclidean 3) S.Y}

lemma adjust_pullback (d : SmoothIdentityGerm g t y) (h : SmoothIdentityGerm f t y)
    (u : ∀ᶠ s in 𝓝 t, FamilyInverse (Euclidean 3) f g s)
    (q : StraightensFrame A R w t y) :
    StraightensFrame (FrameField.pull TimeSpaceModel (tag f) A) R (g ∘ tag w) t y := by
  let r := q.toSmoothIdentityGerm.compose d
  refine ⟨r, (through A (smooth_tag h.smoothNear) (smooth_tag r.smoothNear) r.tag_id).trans
    ((pull_congr TimeSpaceModel _ ?_).trans q.pull)⟩
  filter_upwards [continuousAt_fst (p := (t, y)) |>.eventually u] with z k
  exact Prod.ext rfl (k.fg (w z))

def CanStraightenOn (A : FrameField TimeSpaceModel (TimeSpace S)) (B : FrameField (Euclidean 3) S.Y)
    (t : ℝ) (D : Set S.Y) :=
  ∃ f, (∀ y, SmoothIdentityGerm f t y) ∧ ∀ y ∈ D, StraightensFrame A (prod B) f t y

lemma CanStraightenOn.patch {D U K}
    (h : CanStraightenOn A B t D)
    (ho : IsOpen U) (hk : IsClosed K) (k : K ⊆ U)
    (q : ∀ y ∈ U, StraightensFrame A (prod B) w t y) :
    CanStraightenOn A B t (D ∪ K) := by
  obtain ⟨f, p, r⟩ := h
  obtain ⟨g, d, v⟩ := SmoothIdentityGerm.inverse p
  obtain ⟨a, b, c⟩ := extend_straightening ho hk k (fun y e => (r y e).pull)
    (fun y e => adjust_pullback (d y) (p y) v (q y e))
  exact ⟨f ∘ tag a, fun y => (b y).compose (p y),
    fun y e => StraightensFrame.corrected (p y) (c y e)⟩

theorem exists_global_straightening (q : ∀ y, ∃ w, StraightensFrame A (prod B) w t y) :
    ∃ f, ∀ y, StraightensFrame A (prod B) f t y := by

  classical
  choose w j using q
  let u := fun y => interior {z | StraightensFrame A (prod B) (w y) t z}
  have r (y) : y ∈ u y :=
    mem_interior_iff_mem_nhds.mpr (j y).near
  choose k v d h using (fun y => exists_mem_nhds_isClosed_subset
    (isOpen_interior.mem_nhds (r y)))
  have e (l : Finset S.Y) : CanStraightenOn A B t (⋃ y ∈ l, k y) := by
    induction l using Finset.induction_on with
    | empty =>
      simpa using
        (show CanStraightenOn A B t ∅ from ⟨Prod.snd, fun _ => SmoothIdentityGerm.refl, fun _ g => g.elim⟩)
    | insert a s _ ih =>
      have := ih.patch isOpen_interior (d a) (h a)
        (fun y i => show StraightensFrame A (prod B) (w a) t y from interior_subset i)
      simpa [union_comm] using this
  obtain ⟨l, _, b⟩ := isCompact_univ.elim_nhds_subcover k (fun y _ => v y)
  obtain ⟨f, _, g⟩ := e l
  exact ⟨f, fun y => g y (b trivial)⟩

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## The transverse cut link -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open TimeSpace FrameField

namespace RelativeFilling.Transverse

variable {S : Ambient} {F : ClosedFilling S} {t : ℝ} (h : F.Transverse t)
include h

lemma in_source (y : S.Y) : (t, y) ∈ S.collar.source :=
  S.collar_source.symm ▸ (show (t, y) ∈
      Prod.fst ⁻¹' collarInterval from levels_subset_collarInterval h.level)

lemma height (y : S.Y) : S.height (S.collar (t, y)) = t :=
  S.collar_height _ (h.in_source _)

lemma exists_levelChart {y} (e : S.collar (t, y) ∈ F.sheet.support) :
    ∃ d : LevelChart F.sheet, (t, y) ∈ d.timeChart.source :=
  let ⟨d, g⟩ := LevelChart.exists_chart e (h.regular _ e (h.height _))
  ⟨d, h.in_source _, g⟩

lemma frame_zero_near {y} (e : S.collar (t, y) ∉ F.sheet.support) :
    collarFrame F.sheet =ᶠ[𝓝 (t, y)] 0 := by
  filter_upwards [(S.collar.continuousAt (h.in_source y)).eventually
    (h.open_off_support (h.height y) e)] with z a
  unfold collarFrame pull
  erw [F.sheet.frame_zero_off_support _ a, ContinuousLinearMap.zero_comp]; rfl

lemma sliceFrame_zero_near {y} (e : S.collar (t, y) ∉ F.sheet.support) :
    levelFrame F.sheet t =ᶠ[𝓝 y] 0 := by
  filter_upwards [(smooth_base t (y := y)).cont.eventually
    (show ∀ᶠ z in 𝓝 (t, y), collarFrame F.sheet z = 0 from h.frame_zero_near e)] with w a
  show (collarFrame F.sheet (base t w)).comp _ = _
  erw [a, ContinuousLinearMap.zero_comp]; rfl

def strand (h : F.Transverse t) : FramedSubmanifold (Euclidean 3) S.Y 1 where
  support := {y | S.collar (t,y) ∈ F.sheet.support}
  frame := levelFrame F.sheet t
  frame_zero_off_support _ e := (h.sliceFrame_zero_near e).self_of_nhds
  exists_flattening_chart _ e :=
    let ⟨d, g⟩ := h.exists_levelChart e
    ⟨d.sliceChart t, g, fun _ q => ⟨d.source_sliceChart q, d.frames_sliceChart q⟩⟩

lemma closed : IsClosed h.strand.support := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y e
  exact (S.collar.continuousAt (h.in_source y) |>.comp (smooth_base t (y := y)).cont).eventually
    (h.open_off_support (h.height y) e)

/-- Actual link on this slice. -/
def cut (h : F.Transverse t) : Cut S :=
  ⟨t, ⟨h.strand, h.closed⟩, h.level⟩

end RelativeFilling.Transverse

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Local product charts across the link -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open TimeSpace FrameField

variable {S : Ambient} {p : FramedSubmanifold AmbientSpace S.X 2} {t : ℝ}

namespace LevelChart

lemma exists_straightening (d : LevelChart p) {y} (e : (t, y) ∈ d.timeChart.source) :
    ∃ g, StraightensFrame (collarFrame p) (prod (levelFrame p t)) g t y := by
  let c := d.sliceChart t
  let h := fun z : TimeSpace S => (z.1, c z.2)
  have fh (w) (k : w ∈ c.source) : h (t, w) = d.timeChart (t, w) :=
    Prod.ext (d.preserves_height k).symm rfl
  let z := (t, y)
  have sm : SmoothNear (𝓡 3) 𝓘(ℝ, SliceModel 1) c y := chartSM c e
  have s : SmoothNear timeModel 𝓘(ℝ, Latitude) h z :=
    smooth_fst.prodMk_space (sm.comp (x := z) (f := Prod.snd) smooth_snd)
  let g := Prod.snd ∘ (d.timeChart.symm ∘ h)
  have v := (chartSM d.timeChart.symm (d.timeChart.mem_target e)).comp_at s (fh y e)
  have b : SmoothIdentityGerm g t y := by
    refine ⟨smooth_snd.comp v, ?_⟩
    filter_upwards [c.open_source.mem_nhds (show y ∈ c.source from e)] with w i
    show (d.timeChart.symm (h (t, w))).2 = w
    rw [fh w i, d.timeChart.symm_apply_apply i]
  have k : d.transverseCoord ∘ tag g =ᶠ[𝓝 z] c ∘ Prod.snd := by
    have a : h z ∈ d.timeChart.target := (fh y e).symm ▸ d.timeChart.mem_target e
    filter_upwards [s.cont.eventually (d.timeChart.open_target.mem_nhds a)] with w j
    have u : tag g w = d.timeChart.symm (h w) :=
      Prod.ext (d.reverse j).symm rfl
    have a : d.timeChart (tag g w) = h w := u.symm ▸ d.timeChart.apply_symm_apply j
    exact congrArg Prod.snd (a₁ := d.timeChart (tag g w)) (a₂ := h w) a
  have r : collarFrame p =ᶠ[𝓝 z] pull TimeSpaceModel d.transverseCoord standardFrame :=
    eventuallyEq_of_mem (d.timeChart.open_source.mem_nhds e) fun _ i => d.frame_eq_pullback i
  have u : levelFrame p t =ᶠ[𝓝 y] pull (Euclidean 3) c standardFrame :=
    eventuallyEq_of_mem (c.open_source.mem_nhds (show y ∈ c.source from e))
      fun _ i => d.sliceFrame_eq_pullback i
  refine ⟨g, b, ?_⟩
  calc
    _ =ᶠ[𝓝 z] pull TimeSpaceModel (tag g) (pull TimeSpaceModel d.transverseCoord standardFrame) :=
      pull_eventuallyEq TimeSpaceModel b.tendsto r
    _ =ᶠ[𝓝 z] pull TimeSpaceModel (d.transverseCoord ∘ tag g) standardFrame :=
      through standardFrame (d.smooth_transverseCoord e) (smooth_tag b.smoothNear) b.tag_id
    _ =ᶠ[𝓝 z] pull TimeSpaceModel (c ∘ Prod.snd) standardFrame := pull_congr TimeSpaceModel _ k
    _ =ᶠ[𝓝 z] prod (pull (Euclidean 3) c standardFrame) :=
      (through standardFrame sm smooth_snd rfl).symm
    _ =ᶠ[𝓝 z] prod (levelFrame p t) :=
      pull_eventuallyEq TimeSpaceModel (continuousAt_snd (p := z)) u.symm

end LevelChart

lemma RelativeFilling.Transverse.exists_local_straightening {F : ClosedFilling S}
    (h : F.Transverse t)
    (y : S.Y) :
    ∃ g, StraightensFrame (collarFrame F.sheet) (prod (levelFrame F.sheet t)) g t y := by
  by_cases e : S.collar (t, y) ∈ F.sheet.support
  · obtain ⟨d, r⟩ := h.exists_levelChart e
    exact d.exists_straightening r
  refine ⟨Prod.snd, StraightensFrame.refl_of ((h.frame_zero_near e).trans ?_)⟩
  filter_upwards [(continuousAt_snd (p := (t, y))).eventually
    (h.sliceFrame_zero_near e)] with z v
  rw [prod_formula, show levelFrame F.sheet t z.2 = 0 from v, ContinuousLinearMap.zero_comp]
  rfl

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Straightening transverse cuts in X -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open TimeSpace FrameField

variable {S : Ambient}

lemma collar_iff {p : FramedSubmanifold AmbientSpace S.X 2} (c : Cut S) :
    c.face.Collared p ↔
    ∀ y, collarFrame p =ᶠ[𝓝 (c.time, y)] prod c.link.sheet.frame := by
  have k {z : TimeSpace S} (e : z ∈ S.collar.source) :
      p.frame (S.collar z) = c.face.frame (S.collar z) ↔
      collarFrame p z = prod c.link.sheet.frame z := by
    rw [prod_formula]
    have h := c.face.frame_apply e
    constructor
    · intro a
      apply DFunLike.ext; intro v
      exact (congrArg (fun f : AmbientSpace →L[ℝ] Euclidean 2 =>
        f (S.collar.tangent z v)) a).trans (h v)
    intro a
    ext u : 1
    obtain ⟨w, r⟩ := (S.collar.tangentIso e).surjective u
    rw [← r]
    exact (DFunLike.congr_fun a w).trans (h w).symm
  constructor
  · intro e y
    have w := c.in_collar y
    filter_upwards [(S.collar.continuousAt w).eventually (e _ (S.collar_height _ w)),
      S.collar.open_source.mem_nhds w] with z g d
    exact (k d).mp g
  intro e x u
  have i : x ∈ S.collar.target := by
    rw [S.collar_target]
    exact (u.symm ▸ c.wide : S.height x ∈ collarInterval)
  let z := S.collar.symm x
  have w : z ∈ S.collar.source := S.collar.mem_source i
  have v : (c.time, z.2) = z :=
    Prod.ext ((S.height_symm i).trans u).symm rfl
  have a := e z.2
  rw [v] at a
  rw [← S.collar.apply_symm_apply i]
  apply (S.collar.eventually_iff_comp w).mpr
  filter_upwards [a, S.collar.open_source.mem_nhds w] with y b l
  exact (k l).mpr b

namespace RelativeFilling.Transverse

variable {t : ℝ} {F : ClosedFilling S} (h : F.Transverse t)
    {m : PositiveDiffeomorph S} {f : TimeSpace S → S.Y}

lemma realizes (q : ∀ y, StraightensFrame (collarFrame F.sheet) (prod (levelFrame F.sheet t)) f t y)
    (e : ∀ y, m.f.symm ∘ S.collar =ᶠ[𝓝 (t, y)] S.collar ∘ tag f) :
    h.cut.face.Collared (F.moved m).sheet := by
  apply (collar_iff _).mpr
  intro y
  have j := (q y).toSmoothIdentityGerm
  have v : (F.moved m).sheet.frame = pull AmbientSpace m.f.symm F.sheet.frame :=
    funext fun z => F.sheet.pushforward_frame _ (by trivial)
  have sc := chartSM _ (h.in_source y)
  show pull TimeSpaceModel S.collar (F.moved m).sheet.frame =ᶠ[𝓝 (t, y)] prod (levelFrame F.sheet t)
  rw [v]
  calc
    _ =ᶠ[𝓝 (t, y)] pull TimeSpaceModel (m.f.symm ∘ S.collar) F.sheet.frame :=
      pull_comp _ (.of m.f.symm.contMDiff) sc
    _ =ᶠ[𝓝 (t, y)] pull TimeSpaceModel (S.collar ∘ tag f) F.sheet.frame :=
      pull_congr TimeSpaceModel _ (e y)
    _ =ᶠ[𝓝 (t, y)] pull TimeSpaceModel (tag f) (collarFrame F.sheet) :=
      (through _ sc (smooth_tag j.smoothNear) j.tag_id).symm
    _ =ᶠ[𝓝 (t, y)] _ := (q y).pull

structure Straightening (h : F.Transverse t) (U : Set ℝ) where
  γ : SmoothFamily S
  start : γ.step 0 = PositiveDiffeomorph.refl S
  support : ∀ x, S.height x ∉ U → ∀ᶠ y in 𝓝 x, ∀ s, (γ.step s).f y = y
  away : ∀ x ∈ bodies F.slots, ∀ᶠ y in 𝓝 x, ∀ s, (γ.step s).f y = y
  height : ∀ s x, S.height ((γ.step s).f x) = S.height x
  seam : ∀ s x, S.height x = t → (γ.step s).f x = x
  ready : (F.moved (γ.step 1)).CanCut h.cut.face

theorem can_straighten (U : Set ℝ) (v : U ∈ 𝓝 t) :
    Nonempty (Straightening h U) := by
  obtain ⟨f, p⟩ := exists_global_straightening h.exists_local_straightening
  let a := fun y => (p y).toSmoothIdentityGerm
  obtain ⟨g, d, k⟩ := SmoothIdentityGerm.inverse a
  obtain ⟨γ, z, e, j, q, r⟩ := TimeCutoff.realize
    (fun _ hx => levels_subset_collarInterval hx.2.1)
    (inter_mem v (free_nhds h.level h.free))
    a d k
  refine ⟨⟨γ, z,
    fun x l => e x fun i => l i.1, fun x hx => e x fun i => ?_,
    j, q, ⟨h.cut.lo_lt, h.cut.lt_hi, ?_, h.realizes p r⟩⟩⟩
  · have u : F.AvoidsSlots (S.height x) := i.2.2
    exact u x hx rfl
  · unfold AvoidsSlots
    rw [push_slots, push_bodies]
    rintro _ ⟨x, hx, rfl⟩
    rw [j]
    exact h.free x hx

noncomputable def straighten (U) (v : U ∈ 𝓝 t) :
    Straightening h U := (h.can_straighten U v).some

variable {h}

namespace Straightening
variable {U} (u : Straightening h U)

def endMove : PositiveDiffeomorph S := u.γ.step 1

lemma endMove_isotopicIn : u.endMove.IsotopicIn (S.height ⁻¹' U) :=
  SmoothFamily.isotopicIn u.start u.support

end Straightening
end RelativeFilling.Transverse

end

end OAI.Geometry.Skein.SeparatingCut
