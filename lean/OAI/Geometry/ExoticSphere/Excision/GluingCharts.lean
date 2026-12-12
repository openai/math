import OAI.Geometry.ExoticSphere.Excision.SlabCharts
import OAI.Topology.AlexanderSpanier.EulerCharacteristic

/-!
Compatible seam charts preserve framings and the Euler grading when a collar is trimmed.
-/

/-! Product strips, and reading through them using projection alone. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.BoundaryComparison
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting Skein Skein.SeparatingCut
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

variable {S : Ambient} {a b : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b}
  {W : OrientedAmbient}

abbrev proj (S : Ambient) : S.X → S.Y := Prod.snd ∘ S.collar.symm

lemma mem_collarSource {t} (ht : t ∈ collarInterval) (y : S.Y) :
    (t, y) ∈ S.collar.source := S.collar_source.ge ht

lemma height {t} (ht : t ∈ collarInterval) (y : S.Y) :
    S.height (S.collar (t, y)) = t :=
  S.collar_height _ (mem_collarSource ht y)

lemma proj_collar {t} (ht : t ∈ collarInterval) (y : S.Y) :
    proj S (S.collar (t, y)) = y :=
  congrArg Prod.snd (S.collar.left_inv (mem_collarSource ht y))

lemma at_height {x : S.X} {t} (ht : t ∈ collarInterval) (e : S.height x = t) :
    S.collar (t, proj S x) = x := by
  subst t
  have hx : x ∈ S.collar.target := S.collar_target.ge ht
  rw [← S.height_symm hx]
  exact S.collar.right_inv hx

private lemma collar_localDiffeo {x : S.X} (c : Manifold.SmoothPartialEquiv AmbientSpace
      (ℝ × Skein.Euclidean 3) S.X (ℝ × S.Y))
    (hx : x ∈ c.source) :
    LocalDiffeoAt (ambientAtlas S) (R.prod (boundaryAtlas S)) c x ∧
      c.tangent x = derivAt (ambientAtlas S) (R.prod (boundaryAtlas S)) c x := by
  revert c
  unfold Manifold.SmoothPartialEquiv Manifold.PartialDiffeomorph.tangent
  rw [modelWithCornersSelf_prod]
  exact fun c h => ⟨localDiffeoAt_partialDiffeo (A := ambientAtlas S)
      (B := R.prod (boundaryAtlas S)) c h, rfl⟩

lemma smoothAt_proj {x : S.X} (hx : S.height x ∈ collarInterval) :
    SmoothAt (ambientAtlas S) (boundaryAtlas S) (proj S) x :=
  (collar_localDiffeo S.collar.symm (S.collar_target.ge hx)).1.smoothAt.snd

lemma face_proj {x : S.X} (hx : S.height x ∈ collarInterval) :
    a.frame x = pullFrame (ambientAtlas S) (B := boundaryAtlas S) (proj S) a.link.sheet.frame
      x := by
  have h := collar_localDiffeo S.collar.symm (S.collar_target.ge hx)
  erw [show proj S = Prod.snd ∘ S.collar.symm from rfl, ← h.1.smoothAt.pullFrame_comp smoothAt_snd]
  rw [pullFrame_eq, pullFrame_snd, Boundary.frame, h.2]
  rfl

variable {c : Boundary S} {γ : PhasedBoundary c}

/-- Literal product at x. -/
structure AgreesAt (p : PhasedFilling α β) (γ : PhasedBoundary c) (x : S.X) : Prop where
  mem_collar : S.height x ∈ collarInterval
  frame : p.rep.frame x = c.frame x
  phase : p.u x = γ.f (proj S x)
  avoidsSlots : x ∉ bodies p.rep.slots

def AgreesOnSlice (p : PhasedFilling α β) (γ : PhasedBoundary c) (t : ℝ) : Prop :=
  ∀ x : S.X, S.height x = t → AgreesAt p γ x

lemma near_face (p : PhasedFilling α β)
    (hf : c.Collared p.rep.sheet)
    (hu : γ.ExtendsNear p.u)
    (hb : ∀ x ∈ bodies p.rep.slots, S.height x ≠ c.time) :
    ∀ᶠ t in 𝓝 c.time, AgreesOnSlice p γ t := by
  have h x (hx : S.height x = c.time) : x ∈ interior {y | AgreesAt p γ y} := by
    have ht : S.height x ∈ collarInterval := by
      rcases c.levels_or_end with i|⟨(i|i),_⟩
      · exact hx.symm ▸ levels_subset_collarInterval i
      · exact ((S.bounds x).1.ne' (hx.trans i)).elim
      · exact ((S.bounds x).2.ne (hx.trans i)).elim
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [S.height_cont.continuousAt.eventually (isOpen_Ioo.eventually_mem ht),
      hf x hx, hu x hx, (bodies_closed _).isOpen_compl.eventually_mem
        (show x ∈ _ from fun i => hb x i hx)]
      with y hy ey py ny using ⟨hy, ey, py, ny⟩
  have open' : IsOpen (S.height '' (interior {y | AgreesAt p γ y})ᶜ)ᶜ :=
    (S.height_cont.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl
  filter_upwards [open'.eventually_mem (by rintro ⟨x, hx, e⟩; exact hx (h x e))]
    with t ht x e
  exact interior_subset (by_contra fun i => ht ⟨x, i, e⟩)

lemma near_floor (p : PhasedFilling α β) : ∀ᶠ t in 𝓝 a.time, AgreesOnSlice p α t :=
  near_face p p.rep.valid.floor p.low (fun _ i => (p.rep.valid.bodies_subset i).1.ne')

lemma near_ceiling (p : PhasedFilling α β) : ∀ᶠ t in 𝓝 b.time, AgreesOnSlice p β t :=
  near_face p p.rep.valid.ceiling p.high (fun _ i => (p.rep.valid.bodies_subset i).2.ne)

variable {p : PhasedFilling α β}

lemma AgreesAt.skin_mem {x : S.X} (h : AgreesAt p γ x)
    (hx : x ∈ S.slab a.time b.time) :
    x ∈ exteriorSupport a b p.rep.slots p.rep.sheet ↔ proj S x ∈ c.link.sheet.support := by
  change _ ∧ (_ ∧ x ∉ holes _) ↔ _
  rw [and_iff_left ⟨hx, fun i => h.avoidsSlots (holes_subset _ i)⟩, ← p.rep.frame_ne,
    h.frame, Boundary.frame, ← c.link.sheet.frame_ne]
  refine not_congr ⟨fun e => ContinuousLinearMap.ext fun v => ?_, fun e => ?_⟩
  · obtain ⟨w, hw⟩ := (S.collar.symm.tangentIso (S.collar_target.ge h.mem_collar)).surjective (0, v)
    have he := DFunLike.congr_fun e w
    rw [ContinuousLinearMap.comp_apply, show S.collar.symm.tangent x w = _ from hw] at he
    exact he
  · unfold proj at e
    rw [comp_apply] at e
    rw [e]
    rfl

variable {k : ℕ} {D : OpenManifold k} {f : D.X → S.X} {x : D.X}

lemma AgreesAt.read (h : AgreesAt p γ (f x))
    (hf : SmoothAt D (ambientAtlas S) f x) :
    pullFrame D (B := ambientAtlas S) f p.rep.frame x =
      pullFrame D (B := boundaryAtlas S) (proj S ∘ f) c.link.sheet.frame x :=
  (pullFrame_mono (h.frame.trans (face_proj h.mem_collar))).trans
    (hf.pullFrame_comp (smoothAt_proj h.mem_collar) _)

lemma no_body (g : SlabChart a b W) {z}
    (h : AgreesAt p γ (g.f z)) (i) (hi : i ∈ (g.framedDiagram p).diagram.list) :
    z ∉ i.body := by
  obtain ⟨j, hj, hf, rfl⟩ := g.mem_items.mp hi
  rw [g.body]
  exact fun e => h.avoidsSlots ((mem_bodies _).mpr ⟨j, hj, e⟩)

lemma agreesAt_read (g : SlabChart a b W) {m : D.X → W.X}
    (h : AgreesAt p γ (g.f (m x))) (hm : SmoothAt D W.toOpenManifold m x) :
    pullFrame D m (g.framedDiagram p).diagram.w x =
      pullFrame D (B := boundaryAtlas S) (proj S ∘ (g.f ∘ m)) c.link.sheet.frame x :=
  (hm.pullFrame_comp (g.localDiffeo _).smoothAt _).trans
    (AgreesAt.read (f := g.f ∘ m) h ((g.localDiffeo _).smoothAt.comp hm))

end Excision.BoundaryComparison

end

end OAI.Geometry.ExoticSphere

/-! Removing end faces by homotopy equivalence, χ preserved. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.BoundaryComparison
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting Skein Skein.SeparatingCut
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

variable {S : Ambient} {a b : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b}
  {W : OrientedAmbient}
open OAI.Topology.AlexanderSpanier
open scoped unitInterval

private lemma euler_trim {X : Type} [TopologicalSpace X] (s q : Set X) (hq : q ⊆ s)
    (f : I × s → X) (cf : Continuous f)
    (init : ∀ x, f (0, x) = x.1) (mem : ∀ z, f z ∈ s)
    (stop : ∀ t x, t = 1 ∨ x.1 ∈ q → f (t, x) ∈ q) :
    χ s = χ q := by
  refine Euler.invariant_of_homotopyEquiv {
    toFun := ⟨fun x => ⟨_, stop 1 x (.inl rfl)⟩, (cf.comp
      (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    invFun := ⟨inclusion hq, continuous_inclusion hq⟩
    left_inv := .symm ⟨⟨⟨fun z => ⟨_, mem z⟩, cf.subtype_mk _⟩, fun x => Subtype.ext (init x),
      fun _ => rfl⟩⟩
    right_inv := .symm ⟨⟨⟨fun z => ⟨_, stop z.1 (inclusion hq z.2) (.inr z.2.prop)⟩,
      (cf.comp (continuous_fst.prodMk
        ((continuous_inclusion hq).comp continuous_snd))).subtype_mk _⟩,
      fun x => Subtype.ext (init (inclusion hq x)), fun _ => rfl⟩⟩ }

private lemma euler_remove {s q : Set S.X} {A : Set S.Y} {t : ℝ → ℝ}

    (d : S.X → ℝ) (cd : Continuous d) (ct : Continuous t)
    (iff' : ∀ x r, S.height x = t r ↔ d x = r)
    (pos : ∀ x ∈ s, 0 ≤ d x)
    (eqn : q = s ∩ {x | 0 < d x})
    (slice : ∀ᶠ r in 𝓝 0, 0 ≤ r → ∀ x, S.height x = t r →
      t r ∈ collarInterval ∧ (x ∈ s ↔ proj S x ∈ A)) :
    χ s = χ q := by
  subst q
  by_cases flat : ∀ x ∈ s, 0 < d x
  · rw [inter_eq_self_of_subset_left (show s ⊆ {x | 0 < d x} from fun x => flat x)]
  obtain ⟨x, hx, e⟩ := not_forall.mp flat |>.imp (fun _ => not_forall.mp)
  have t0 := (slice.self_of_nhds le_rfl x
    ((iff' x _).mpr (le_antisymm (not_lt.mp e) (pos x hx)))).1
  obtain ⟨k, hk, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (slice.and (ct.continuousAt.eventually (isOpen_Ioo.eventually_mem t0)))
  let p (u : I) := k * u.val
  have hp (u) : p u ∈ Icc 0 k :=
    ⟨mul_nonneg hk.le u.prop.1, mul_le_of_le_one_right hk.le u.prop.2⟩
  have small {r} (hr : r ∈ Icc 0 k) : r ∈ Metric.closedBall 0 k := by
    simpa [abs_of_nonneg hr.1] using hr.2
  let f (z : I × s) : S.X := if d z.2 ≤ p z.1 then
    S.collar (t (p z.1), proj S z.2) else z.2

  have ok (u) : t (p u) ∈ collarInterval := (h (small (hp u))).2
  have base (y : s) (hy : d y ≤ k) :
      S.height y ∈ collarInterval ∧ proj S y ∈ A := by
    have py := pos y y.prop
    have ey := (iff' y (d y)).mpr rfl
    have j := (h (small ⟨py, hy⟩)).1 py y ey
    exact ⟨ey.symm ▸ j.1, j.2.mp y.prop⟩
  have same (u) (y : s) (hy : d y = p u) :
      S.collar (t (p u), proj S y) = y := at_height (ok _) ((iff' _ _).mpr hy)

  have mem (z : I × s) : f z ∈ s := by
    unfold f
    split
    · rename_i hz
      refine ((h (small (hp _))).1 (hp z.1).1 _ (height (ok _) _)).2.mpr ?_
      rw [proj_collar (ok _)]
      exact (base z.2 (hz.trans (hp _).2)).2
    · exact z.2.prop

  refine euler_trim s _ inter_subset_left f ?_ ?_ mem ?_
  · have cy : Continuous (fun z : I × s => z.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have cp : Continuous (fun z : I × s => p z.1) := by unfold p; fun_prop
    refine continuous_if_le (cd.comp cy) cp (fun z hz => ?_) cy.continuousOn
      (fun z => same z.1 z.2)
    exact ((Manifold.PartialDiffeomorph.continuousAt S.collar (mem_collarSource (ok _) _)).comp
      (f := fun z : I × s => (t (p z.1), proj S z.2))
      ((ct.comp cp).continuousAt.prodMk
        ((smoothAt_proj (base z.2 (le_trans hz (hp z.1).2)).1).continuous.comp (f := fun z : I × s => z.2.val) cy.continuousAt))).continuousWithinAt
  · intro y
    unfold f
    split
    · rename_i hy
      exact same _ _ (hy.antisymm (by simpa [p] using pos y y.prop))
    · rfl
  · intro u y e
    refine ⟨mem _, ?_⟩
    change 0 < d (f (u, y))
    dsimp only [f]
    split
    · rename_i hy
      rw [(iff' _ _).mp (height (ok _) _)]
      rcases e with (rfl|de)
      · simpa [p]
      · exact lt_of_lt_of_le de.2 hy
    · exact lt_of_le_of_lt (hp _).1 (lt_of_not_ge ‹_›)

lemma open_skin (p : PhasedFilling α β) :
    let s := exteriorSupport a b p.rep.slots p.rep.sheet
    χ s = χ (s ∩ S.gap a.time b.time : Set S.X) := by
  intro s
  let q := s ∩ {x | a.time < S.height x}
  apply Eq.trans (b := χ q)
  · refine euler_remove (A := a.link.sheet.support) (fun x => S.height x - a.time)
      (S.height_cont.sub continuous_const) (continuous_const.add continuous_id)
      (fun _ _ => sub_eq_iff_eq_add'.symm)
      (fun _ h => sub_nonneg.mpr h.2.1.1) ?_ ?_
    · simp [q]
    · have ct : Tendsto (fun r => a.time + r) (𝓝 0) (𝓝 a.time) :=
        by simpa using (show Continuous (fun r => a.time + r) by fun_prop).tendsto 0
      filter_upwards [ct.eventually (near_floor p), ct.eventually (gt_mem_nhds p.rep.valid.lt)]
        with r hr lt pr x hx
      change S.height x = a.time + r at hx
      exact ⟨show a.time + r ∈ collarInterval from hx ▸ (hr x hx).mem_collar,
          (hr x hx).skin_mem ⟨by linarith, by linarith⟩⟩
  · refine euler_remove (A := b.link.sheet.support) (fun x => b.time - S.height x)
      (continuous_const.sub S.height_cont)
      (show Continuous (fun r => b.time - r) by fun_prop)
      (fun x r => by constructor <;> intro h <;> linarith)
      (fun _ h => sub_nonneg.mpr h.1.2.1.2) ?_ ?_
    · ext; simp [q, S.mem_gap, and_assoc]
    · have ct : Tendsto (fun r => b.time - r) (𝓝 0) (𝓝 b.time) :=
        by simpa using (show Continuous (fun r => b.time - r) by fun_prop).tendsto 0
      filter_upwards [ct.eventually (near_ceiling p), ct.eventually (lt_mem_nhds p.rep.valid.lt)]
        with r hr lt pr x hx
      exact ⟨hx ▸ (hr x hx).mem_collar,
        (and_iff_left (show a.time < S.height x by linarith)).trans
          ((hr x hx).skin_mem ⟨by linarith,by linarith⟩)⟩

def degree (p : PhasedFilling α β) : Bidegree :=
  (p.rep.slots.map Slot.deg).sum + (0, -χ (exteriorSupport a b p.rep.slots p.rep.sheet))

lemma SlabChart.degree (g : SlabChart a b W) (p : PhasedFilling α β) :
    (g.framedDiagram p).diagram.degree = BoundaryComparison.degree p := by
  have e (l : List (Slot S)) (hl : ∀ i ∈ l, i.Fits a.time b.time) :
      (g.items l).map (fun j => j.lbl.g) = l.map Slot.deg := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [g.items_cons (hl _ (.head ..)), List.map_cons, ih (fun _ h => hl _ (.tail _ h))]; rfl
  unfold Skein.TangleCategory.Filling.degree BoundaryComparison.degree
  change ((g.items _).map _).sum + (0, -χ (g.diagram p.rep).exteriorSurface) = _
  have χeq := Euler.invariant_of_homotopyEquiv
    (g.emb.isEmbedding.homeomorphImage (g.diagram p.rep).exteriorSurface).toHomotopyEquiv
  rw [e _ p.rep.valid.fits, χeq, g.skin_eq, image_preimage_eq_inter_range, g.onto,
      ← open_skin p]

end Excision.BoundaryComparison

end

end OAI.Geometry.ExoticSphere

/-! Matching coordinate profiles, up to adjusting heights in common product strips. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.BoundaryComparison
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting Skein Skein.SeparatingCut
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

variable {S : Ambient} {a b : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b}
  {W : OrientedAmbient}

variable {a' b' : Boundary S} {α' : PhasedBoundary a'} {β' : PhasedBoundary b'}
  {W' : OrientedAmbient}

def Extends (p : PhasedFilling α β) (q : PhasedFilling α' β') : Prop :=
  S.gap a.time b.time ⊆ S.gap a'.time b'.time ∧
  ∀ x ∈ S.slab a.time b.time, q.rep.frame x = p.rep.frame x ∧ q.u x = p.u x

lemma Extends.refl (p : PhasedFilling α β) : Extends p p := ⟨Subset.rfl, fun _ _ => ⟨rfl, rfl⟩⟩

lemma extends_upper {c : Boundary S} {γ : PhasedBoundary c} (q : PhasedFilling β γ)
    (p : PhasedFilling α β) :
    Extends q (q.glue p) := ⟨S.gap_mono p.rep.valid.lt.le le_rfl, fun _ hx =>
  ⟨q.rep.glue_left p.rep hx.1, q.glue_left p hx.1⟩⟩

lemma extends_lower {c : Boundary S} {γ : PhasedBoundary c} (q : PhasedFilling β γ)
    (p : PhasedFilling α β) :
    Extends p (q.glue p) := ⟨S.gap_mono le_rfl q.rep.valid.lt.le, fun _ hx =>
  ⟨q.rep.glue_right p.rep hx.2, q.glue_right p hx.2⟩⟩

def AgreesNearSupport (p : PhasedFilling α β) {X : Type} [TopologicalSpace X] (f f' : X → S.X)
    (x : X) :
    Prop :=
  f =ᶠ[𝓝 x] f' ∨
  (f' x ∈ S.slab a.time b.time ∧ proj S ∘ f =ᶠ[𝓝 x] proj S ∘ f' ∧
    ∃ (c : Boundary S) (γ : PhasedBoundary c), AgreesAt p γ (f x) ∧ AgreesAt p γ (f' x))

structure CompatibleCharts (p : PhasedFilling α β) (g : SlabChart a b W) (h : SlabChart a' b' W')
    (e : W.X → W'.X) (U : Set W.X := univ) : Prop where
  smoothAt (x) : SmoothAt W.toOpenManifold W'.toOpenManifold e x
  domain : g.f ⁻¹' bodies p.rep.slots ⊆ U
  close (x) : x ∈ U → AgreesNearSupport p g.f (h.f ∘ e) x

variable {p : PhasedFilling α β} {g : SlabChart a b W} {h : SlabChart a' b' W'}
  {e : W.X → W'.X} {U : Set W.X} {q : PhasedFilling α' β'}

lemma compatibleCharts (sq : g.f = h.f ∘ e) :
    CompatibleCharts p g h e := by
  constructor
  · intro x

    have hx := h.gap (e x)
    have he : e = h.inv ∘ g.f := by rw [sq]; exact (funext fun _ => h.left _).symm
    have hi : LocalDiffeoAt (ambientAtlas S) W'.toOpenManifold h.inv (g.f x) :=
      (h.pos_inv (sq.symm ▸ show (h.f ∘ e) x ∈ _ from hx)).regular
    rw [he]
    exact hi.smoothAt.comp (g.localDiffeo _).smoothAt
  · exact subset_univ _
  · intro x _
    left; rw [sq]

lemma CompatibleCharts.read (fit : CompatibleCharts p g h e U) (ext : Extends p q) {x}
    (hx : x ∈ U) :
    (g.framedDiagram p).diagram.w x = pullFrame W.toOpenManifold e (h.framedDiagram q).diagram.w x ∧
    (g.framedDiagram p).phase x = (h.framedDiagram q).phase (e x) := by
  change pullFrame W.toOpenManifold (B := ambientAtlas S) g.f p.rep.frame x =
      pullFrame W.toOpenManifold e
        (pullFrame W'.toOpenManifold (B := ambientAtlas S) h.f q.rep.frame) x ∧
    p.u (g.f x) = q.u ((h.f ∘ e) x)
  rw [(fit.smoothAt x).pullFrame_comp (h.localDiffeo _).smoothAt]
  rcases fit.close x hx with eq|⟨s,k,_,_,l,r⟩
  · obtain ⟨f, u⟩ := ext.2 _ (S.gap_subset_slab (g.gap x))
    rw [← pullFrame_germ (B := ambientAtlas S) q.rep.frame eq, ← eq.eq_of_nhds, u]
    exact ⟨pullFrame_mono f.symm, rfl⟩
  · obtain ⟨f, u⟩ := ext.2 _ s
    rw [l.read (g.localDiffeo x).smoothAt, pullFrame_germ _ k,
      ← r.read ((h.localDiffeo _).smoothAt.comp (fit.smoothAt x)), u, l.phase, r.phase]
    exact ⟨pullFrame_mono f.symm, congrArg _ k.eq_of_nhds⟩

lemma CompatibleCharts.frame (fit : CompatibleCharts p g h e) (ext : Extends p q) :
    (g.framedDiagram p).diagram.w = pullFrame W.toOpenManifold e (h.framedDiagram q).diagram.w :=
  funext fun _ => (fit.read ext (mem_univ _)).1

lemma CompatibleCharts.phase (fit : CompatibleCharts p g h e) (ext : Extends p q) :
    (g.framedDiagram p).phase = (h.framedDiagram q).phase ∘ e :=
  funext fun _ => (fit.read ext (mem_univ _)).2

lemma CompatibleCharts.sends (fit : CompatibleCharts p g h e U) (ext : Extends p q) :
    (g.framedDiagram p).diagram.Sends e (h.items p.rep.slots) := by
  suffices ∀ l ⊆ p.rep.slots, List.Forall₂ (LabelledBall.Reparametrization e) (g.items l)
      (h.items l) from
    this _ (List.Subset.refl _)
  intro l hl
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    have hi := p.rep.valid.fits i (hl (.head ..))
    have hi' : i.Fits a'.time b'.time := fun _ hx => ext.1 (hi hx)
    rw [g.items_cons hi, h.items_cons hi']
    refine .cons ⟨rfl, fun z hz => ?_⟩ (ih (fun _ hx => hl (.tail _ hx)))
    let j := g.item i hi
    have hx : g.f (j.c z) ∈ bodies p.rep.slots :=
      (mem_bodies _).mpr ⟨i, hl (.head ..), z, hz, (g.germ hi z hz).eq_of_nhds.symm⟩
    rcases fit.close _ (fit.domain hx) with eq|⟨_,_,_,_,r,_⟩
    · filter_upwards [g.germ hi z hz, h.germ hi' z hz,
        ((localDiffeoAt_partialDiffeo (A := TangleCategory.Euclidean 4) (B := W.toOpenManifold) _ (j.covers hz)).continuous.eventually eq)]
        with y i i' k using h.inj (k.symm.trans (i.trans i'.symm))
    · exact (r.avoidsSlots hx).elim

end Excision.BoundaryComparison

end

end OAI.Geometry.ExoticSphere
