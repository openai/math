import OAI.Geometry.Skein.FramedFamily.LocalDiffeomorphisms
import OAI.Geometry.Skein.TangleCategory.Framing

/-!
Regular local defining maps describe framed families and their pullbacks by smooth maps.
-/

/-! Smooth family convention for normally framed sheets, defined by local regular values. -/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
  {D : OpenManifold n}
open Skein TangleCategory

/-- Test for a function cutting out a frame in a family with parameters in s. -/
def DefinesFamilyAt (P : OpenManifold k) (M : OpenManifold l)
    (s : Set P.X) (w : P.X → Frame M) (f : P.X × M.X → Skein.Euclidean 2)
    (z : P.X × M.X) : Prop :=
  SmoothAt (P.prod M) (TangleCategory.Euclidean 2) f z ∧ ∀ᶠ y in 𝓝 z, y.1 ∈ s →
    (f y = 0 ↔ y.2 ∈ TangleCategory.support (w y.1)) ∧
    (y.2 ∈ TangleCategory.support (w y.1) →
      Surjective (w y.1 y.2) ∧
      derivAt M (TangleCategory.Euclidean 2) (fun x => f (y.1, x)) y.2 = w y.1 y.2)

/-- Smooth family of **closed** framed sheets, locally at z. -/
def RegularFamilyAt (P : OpenManifold k) (M : OpenManifold l)
    (s : Set P.X) (w : P.X → Frame M) (z : P.X × M.X) : Prop :=
  ∃ f, DefinesFamilyAt P M s w f z

def RegularFamily (P : OpenManifold k) (M : OpenManifold l)
    (s : Set P.X) (w : P.X → Frame M) : Prop :=
  ∀ z, z.1 ∈ s → RegularFamilyAt P M s w z

def CompactFamily (P : OpenManifold k) (M : OpenManifold l)
    (s : Set P.X) (w : P.X → Frame M) : Prop :=
  RegularFamily P M s w ∧ ∃ K, IsCompact K ∧ ∀ p ∈ s, TangleCategory.support (w p) ⊆ K

/-- Pointwise criterion, no parameters. -/
def RegularFrameAt (M : OpenManifold k) (w : Frame M) (x : M.X) : Prop :=
  ∃ f, SmoothAt M (TangleCategory.Euclidean 2) f x ∧ ∀ᶠ y in 𝓝 x,
    (f y = 0 ↔ y ∈ TangleCategory.support w) ∧
    (y ∈ TangleCategory.support w → Surjective (w y) ∧ derivAt M (TangleCategory.Euclidean 2) f y = w y)

structure ProperFamily (P : OpenManifold k) (M : Manifold.Collars.CollaredPiece l)
    (s : Set P.X) (b : P.X → Frame M.bd)
    (w : P.X → Frame M.inside.toOpenManifold) : Prop where
  bd : CompactFamily P M.bd s b
  inner : RegularFamily P M.inside.toOpenManifold s w
  compact : ∃ K, IsCompact K ∧ ∀ p ∈ s, M.interiorInclusion '' TangleCategory.support (w p) ⊆ K
  collar : ∃ δ : OpenUnit, ∀ p ∈ s, ∀ x : M.bd.X × OpenUnit, x.2 < δ →
    pullFrame (M.bd.prod openUnitInterval) M.body.innerCollar (w p) x = pullFrame (M.bd.prod openUnitInterval) Prod.fst (b p) x

abbrev SpotPlot (P : OpenManifold k) (M : OpenManifold 2) (s : Set P.X)
    (p : P.X → FramedPoints M) :=
  CompactFamily P M s (fun z => (p z).w)

abbrev TanglePlot (P : OpenManifold k) (M : Manifold.Collars.CollaredPiece 2) (s : Set P.X)
    (p : P.X → BoundaryPoints M) (w : (z : P.X) → Tangle M (p z)) :=
  ProperFamily P M s (fun z => (p z).w) (fun z => (w z).w)

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff
open Skein TangleCategory

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
  {D : OpenManifold n}

variable {x : A.X} {f : A.X → B.X} {g : B.X → C.X}
  {a : Frame A} {b b' : Frame B} {c : Frame C}

lemma pullFrame_eq : pullFrame A f b x = (b (f x)).comp (derivAt A B f x) := rfl

lemma pullFrame_zero (f : A.X → B.X) : pullFrame A f (0 : Frame B) = 0 := rfl

lemma pullFrame_id (a : Frame A) : pullFrame A id a = a :=
  funext fun _ => by rw [pullFrame_eq, d_id]; rfl

lemma pullFrame_mono (h : b (f x) = b' (f x)) : pullFrame A f b x = pullFrame A f b' x := by
  rw [pullFrame_eq, pullFrame_eq, h]

lemma pullFrame_germ (b : Frame B) {f' : A.X → B.X} (e : f =ᶠ[𝓝 x] f') :
    pullFrame A f b x = pullFrame A f' b x := by
  rw [pullFrame_eq, pullFrame_eq, d_congr e, e.eq_of_nhds]

lemma pullFrame_congr (b : Frame B) {f' : A.X → B.X} (e : f =ᶠ[𝓝 x] f') :
    pullFrame A f b =ᶠ[𝓝 x] pullFrame A f' b :=
  e.eventuallyEq_nhds.mono fun _ => pullFrame_germ _

lemma SmoothAt.pullFrame_comp (h : SmoothAt A B f x) (p : SmoothAt B C g (f x)) (c : Frame C) :
    pullFrame A f (pullFrame B g c) x = pullFrame A (g ∘ f) c x := by
  rw [pullFrame_eq, pullFrame_eq, pullFrame_eq, p.d_comp h]
  rfl

lemma SmoothAt.pullFrame_near (h : SmoothAt A B f x) (p : SmoothAt B C g (f x)) (c : Frame C) :
    pullFrame A f (pullFrame B g c) =ᶠ[𝓝 x] pullFrame A (g ∘ f) c := by
  filter_upwards [h.near, h.continuous.eventually p.near] with y a b using a.pullFrame_comp b c

lemma pullFrame_fst (a : Frame A) (x : A.X × B.X) :
    pullFrame (A.prod B) Prod.fst a x = (a x.1).comp (.fst ..) := by
  erw [pullFrame_eq, d_fst]
  rfl

lemma pullFrame_snd (b : Frame B) (x : A.X × B.X) :
    pullFrame (A.prod B) Prod.snd b x = (b x.2).comp (.snd ..) := by
  erw [pullFrame_eq, d_snd]
  rfl

lemma cancel_d (h : Surjective (derivAt A B f x)) :
    pullFrame A f b x = pullFrame A f b' x ↔ b (f x) = b' (f x) := by
  refine ⟨fun e => ContinuousLinearMap.ext fun v => ?_, pullFrame_mono⟩
  obtain ⟨u, rfl⟩ := h v
  exact DFunLike.congr_fun e u

namespace LocalDiffeoAt

lemma cancel (h : LocalDiffeoAt A B f x) :
    pullFrame A f b x = pullFrame A f b' x ↔ b (f x) = b' (f x) :=
  cancel_d h.bij.2

lemma supp_iff (h : LocalDiffeoAt A B f x) :
    x ∈ TangleCategory.support (pullFrame A f b) ↔ f x ∈ TangleCategory.support b :=
  not_congr (h.cancel (b' := 0))

lemma same (h : LocalDiffeoAt A B f x) (e : pullFrame A f b x = a x) :
    x ∈ TangleCategory.support a ↔ f x ∈ TangleCategory.support b :=
  (not_congr (congrArg (· = 0) e.symm).to_iff).trans h.supp_iff

lemma cancel_near (h : LocalDiffeoAt A B f x) :
    pullFrame A f b =ᶠ[𝓝 x] pullFrame A f b' ↔ b =ᶠ[𝓝 (f x)] b' :=
  ⟨fun e => h.lift ((h.near.and e).mono fun _ ⟨h, e⟩ => h.cancel.mp e),
    fun e => (h.continuous.eventually e).mono fun _ => pullFrame_mono⟩

lemma pullFrame_inverse (h : LocalDiffeoAt A B f x) {g : B.X → A.X}
    (hl : g ∘ f =ᶠ[𝓝 x] id) :
    pullFrame A f b x = a x ↔ pullFrame B g a (f x) = b (f x) := by
  rw [← h.cancel, h.smoothAt.pullFrame_comp (h.of_left hl).smoothAt,
    pullFrame_germ a hl, pullFrame_id]
  exact eq_comm

lemma pullFrame_inverse_near (h : LocalDiffeoAt A B f x) {g : B.X → A.X}
    (hl : g ∘ f =ᶠ[𝓝 x] id) :
    pullFrame A f b =ᶠ[𝓝 x] a ↔ pullFrame B g a =ᶠ[𝓝 (f x)] b := by
  rw [← h.cancel_near]
  have e := (h.smoothAt.pullFrame_near (h.of_left hl).smoothAt a).trans (pullFrame_congr _ hl)
  rw [pullFrame_id] at e
  exact ⟨fun d => e.trans d.symm, fun d => d.symm.trans e⟩

end LocalDiffeoAt

open scoped Classical in

def extendFrame (A : OpenManifold k) (B : OpenManifold l) (f : A.X → B.X)
    (s : Set A.X) (a : Frame A) (b : Frame B) : Frame B :=
  fun y => if h : ∃ x, x ∈ s ∧ f x = y ∧ LocalDiffeoAt A B f x then
    pullFrame B h.choose_spec.2.2.inv a y else b y

lemma LocalDiffeoAt.extendFrame_eq (h : LocalDiffeoAt A B f x) {s} (hi : InjOn f s) (hx : x ∈ s)
    (a : Frame A) (b : Frame B) :
    pullFrame A f (extendFrame A B f s a b) x = a x := by
  have p : ∃ z, z ∈ s ∧ f z = f x ∧ LocalDiffeoAt A B f z := ⟨x, hx, rfl, h⟩
  suffices e : extendFrame A B f s a b (f x) = pullFrame B h.inv a (f x) from
    (h.pullFrame_inverse h.left).mpr e.symm
  rw [extendFrame, dite_eq_left p]
  have eq : p.choose = x := hi p.choose_spec.1 hx p.choose_spec.2.1
  congr

lemma extendFrame_off {s} : EqOn (extendFrame A B f s a b) b (f '' s)ᶜ :=
  fun _ h => dite_eq_right (by rintro ⟨x, hx, e, _⟩; exact h ⟨x, hx, e⟩)

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff
open Skein TangleCategory

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
  {D : OpenManifold n}

variable {P : OpenManifold k} {M : OpenManifold l} {s : Set P.X} {w w' : P.X → Frame M}
  {f : P.X × M.X → Skein.Euclidean 2} {z : P.X × M.X}

namespace DefinesFamilyAt

lemma near (h : DefinesFamilyAt P M s w f z) :
    ∀ᶠ y in 𝓝 z, DefinesFamilyAt P M s w f y :=
  h.1.near.and h.2.eventually_nhds

lemma test (h : DefinesFamilyAt P M s w f z) (hz : z.1 ∈ s) :
    f z = 0 ↔ z.2 ∈ TangleCategory.support (w z.1) :=
  (h.2.self_of_nhds hz).1

lemma jet (h : DefinesFamilyAt P M s w f z) (hz : z.1 ∈ s) (he : z.2 ∈ TangleCategory.support (w z.1)) :
    Surjective (w z.1 z.2) ∧ derivAt M (TangleCategory.Euclidean 2) (fun x => f (z.1, x)) z.2 =
      w z.1 z.2 :=
  (h.2.self_of_nhds hz).2 he

lemma mono (h : DefinesFamilyAt P M s w f z) {u}
    (hs : s ∈ 𝓝[u] z.1) :
    DefinesFamilyAt P M u w f z := by
  have hp : ∀ᶠ y in 𝓝 z, y.1 ∈ u → y.1 ∈ s :=
    continuous_fst.continuousAt.eventually (eventually_nhdsWithin_iff.mp hs)
  exact ⟨h.1, (h.2.and hp).mono fun _ he hy => he.1 (he.2 hy)⟩

lemma congr (h : DefinesFamilyAt P M s w f z)
    (e : ∀ᶠ y in fiberNhds s z, w y.1 y.2 = w' y.1 y.2) :
    DefinesFamilyAt P M s w' f z := by
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2, eventually_nhdsWithin_iff.mp e] with y hy ey ys
  simp only [← ey ys]
  exact hy ys

end DefinesFamilyAt

lemma RegularFamilyAt.near (h : RegularFamilyAt P M s w z) :
    ∀ᶠ y in 𝓝 z, RegularFamilyAt P M s w y :=
  let ⟨_, h⟩ := h
  h.near.mono fun _ h => ⟨_, h⟩

lemma RegularFamilyAt.mono (h : RegularFamilyAt P M s w z) {u}
    (hs : s ∈ 𝓝[u] z.1) : RegularFamilyAt P M u w z :=
  let ⟨_, h⟩ := h
  ⟨_, h.mono hs⟩

lemma RegularFamilyAt.congr (h : RegularFamilyAt P M s w z)
    (e : ∀ᶠ y in fiberNhds s z, w y.1 y.2 = w' y.1 y.2) :
    RegularFamilyAt P M s w' z :=
  let ⟨_, h⟩ := h
  ⟨_, h.congr e⟩

lemma RegularFamilyAt.surjective (h : RegularFamilyAt P M s w z)
    (hz : z.1 ∈ s) (he : z.2 ∈ TangleCategory.support (w z.1)) : Surjective (w z.1 z.2) :=
  let ⟨_, h⟩ := h
  (h.jet hz he).1

lemma RegularFamilyAt.off (h : RegularFamilyAt P M s w z)
    (hz : z.1 ∈ s) (he : z.2 ∉ TangleCategory.support (w z.1)) :
    ∀ᶠ y in fiberNhds s z, y.2 ∉ TangleCategory.support (w y.1) := by
  obtain ⟨_, h⟩ := h
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [h.near, h.1.continuous.eventually (eventually_ne_nhds ((h.test hz).not.mpr he))]
  exact fun _ h e hy => (h.test hy).not.mp e

lemma RegularFamilyAt.slice (h : RegularFamilyAt P M s w z) (hz : z.1 ∈ s) :
    RegularFrameAt M (w z.1) z.2 := by
  obtain ⟨f, h⟩ := h
  refine ⟨_, h.1.slice, ?_⟩
  filter_upwards [smoothAt_slice.continuous.eventually h.2]
  exact fun _ hy => hy hz

variable {a a' : Frame M} {x : M.X}

lemma RegularFrameAt.family (h : RegularFrameAt M a z.2) : RegularFamilyAt P M s (fun _ => a) z :=
  let ⟨_, p, n⟩ := h
  ⟨_, p.comp (x := z) smoothAt_snd,
    (smoothAt_snd.continuous.eventually n).mono fun _ e _ => e⟩

lemma RegularFrameAt.near (h : RegularFrameAt M a x) : ∀ᶠ y in 𝓝 x, RegularFrameAt M a y :=
  let ⟨_, p, n⟩ := h
  (p.near.and n.eventually_nhds).mono fun _ he => ⟨_, he⟩

lemma RegularFrameAt.surjective (h : RegularFrameAt M a x) (hx : x ∈ TangleCategory.support a) :
    Surjective (a x) :=
  let ⟨_, _, n⟩ := h
  (n.self_of_nhds.2 hx).1

lemma RegularFrameAt.off (h : RegularFrameAt M a x) (hx : x ∉ TangleCategory.support a) :
    ∀ᶠ y in 𝓝 x, y ∉ TangleCategory.support a := by
  obtain ⟨_, p, n⟩ := h
  filter_upwards [n, p.continuous.eventually (eventually_ne_nhds (n.self_of_nhds.1.not.mpr hx))]
  exact fun _ n => n.1.not.mp

lemma RegularFrameAt.congr (h : RegularFrameAt M a x) (e : a =ᶠ[𝓝 x] a') :
    RegularFrameAt M a' x := by
  obtain ⟨_, p, n⟩ := h
  refine ⟨_, p, ?_⟩
  filter_upwards [n, e] with _ n e
  simp only [← e]
  exact n

lemma regularFrameAt_zero : RegularFrameAt M 0 x := by
  obtain ⟨b, hb⟩ := exists_ne (0 : Skein.Euclidean 2)
  exact ⟨_, smoothAt_const b, Eventually.of_forall fun _ =>
    ⟨iff_of_false hb (fun h => h rfl), fun h => absurd rfl h⟩⟩

lemma regularFamilyAt_zero : RegularFamilyAt P M s 0 z := regularFrameAt_zero.family

lemma regularFrameAt_blank (h : ∀ᶠ y in 𝓝 x, y ∉ TangleCategory.support a) : RegularFrameAt M a x :=
  regularFrameAt_zero.congr (h.mono fun _ h => (not_not.mp h).symm)

lemma regularFamilyAt_blank (h : ∀ᶠ y in fiberNhds s z, y.2 ∉ TangleCategory.support (w y.1)) :
    RegularFamilyAt P M s w z :=
  regularFamilyAt_zero.congr (h.mono fun _ h => (not_not.mp h).symm)

/-- Smooth parameter change. -/
lemma RegularFamilyAt.reparam {Q : OpenManifold n} {i : Q.X → P.X} {t}
    {p : Q.X} {x : M.X} (h : RegularFamilyAt P M s w (i p, x))
    (hp : p ∈ t) (hi : SmoothGermWithin Q P i t p) (hs : ∀ᶠ q in 𝓝[t] p, i q ∈ s) :
    RegularFamilyAt Q M t (w ∘ i) (p, x) := by
  obtain ⟨j, hj, e⟩ := hi
  rw [← e.eq_of_nhdsWithin hp] at h
  obtain ⟨f, h⟩ := h
  let g : Q.X × M.X → P.X × M.X := fun y => (j y.1, y.2)
  have gS : SmoothAt (Q.prod M) (P.prod M) g (p, x) :=
    (hj.comp (f := Prod.fst) (x := (p, x)) smoothAt_fst).pair smoothAt_snd
  refine ⟨f ∘ g, ?_, ?_⟩
  · exact SmoothAt.comp (B := P.prod M) h.1 gS
  filter_upwards [gS.continuous.eventually h.2,
    continuous_fst.continuousAt.eventually (eventually_nhdsWithin_iff.mp (hs.and e))]
  intro y a b hy
  simp only [Function.comp_apply, ← (b hy).2]
  exact a (by change j y.1 ∈ s; rw [(b hy).2]; exact (b hy).1)

lemma RegularFamily.reparam {Q : OpenManifold n} {i : Q.X → P.X} {t}
    (h : RegularFamily P M s w) (hi : ∀ p ∈ t, SmoothGermWithin Q P i t p)
    (hs : MapsTo i t s) :
    RegularFamily Q M t (w ∘ i) :=
  fun _ hp => (h _ (hs hp)).reparam hp (hi _ hp) (mem_of_superset self_mem_nhdsWithin hs)

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff
open Skein TangleCategory

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
  {D : OpenManifold n}
variable {x : A.X}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Prescribe a derivative. -/
lemma realize_d (x : A.X) (dim : Module.finrank ℝ E = n) (y : E) (L : ModelSpace A →L[ℝ] E) :
    ∃ f, SmoothAt A (.self E dim) f x ∧ f x = y ∧ derivAt A (.self E dim) f x = L := by
  obtain ⟨c, hx⟩ := A.atlas.exists_euclidean_chart x
  have h : LocalDiffeoAt A (TangleCategory.Euclidean k) c x :=
    localDiffeoAt_partialDiffeo (A := A) (B := TangleCategory.Euclidean k) c hx
  let e : ModelSpace A ≃L[ℝ] Skein.Euclidean k :=
    (LinearEquiv.ofBijective _ h.bij).toContinuousLinearEquiv
  let T := L.comp e.symm.toContinuousLinearMap
  let f : Skein.Euclidean k → E := fun z => T z + (y - T (c x))
  have s : SmoothAt (TangleCategory.Euclidean k) (.self E dim) f (c x) :=
    (smoothAt_self_iff _ _ _ _).mpr (Eventually.of_forall fun _ =>
      T.contDiff.contDiffAt.add contDiffAt_const)
  have dj : derivAt (TangleCategory.Euclidean k) (.self E dim) f (c x) = T :=
    (d_self ..).trans (T.hasFDerivAt.add_const _).fderiv
  refine ⟨_, s.comp h.smoothAt, (show f (c x) = y by simp [f]), ?_⟩
  rw [s.d_comp h.smoothAt, dj]
  ext v
  change L (e.symm (e v)) = _
  rw [e.symm_apply_apply]
  rfl

end

variable {f : A.X → B.X}

lemma SmoothAt.split (h : SmoothAt A B f x) (sur : Surjective (derivAt A B f x)) :
    ∃ g : A.X → Skein.Euclidean (k-l), LocalDiffeoAt A ((TangleCategory.Euclidean (k-l)).prod B)
      (fun y => (g y, f y)) x := by
  let F := (derivAt A B f x).toLinearMap
  have dim := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, A.atlas.dim, B.atlas.dim] at dim
  let e : LinearMap.ker F ≃ₗ[ℝ] Skein.Euclidean (k-l) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [show Module.finrank ℝ (Skein.Euclidean (k-l)) = k-l from (TangleCategory.Euclidean _).atlas.dim]; omega)
  obtain ⟨L, hL⟩ := e.toLinearMap.exists_extend
  obtain ⟨g, s, _, dj⟩ :=
    realize_d (E := Skein.Euclidean (k-l)) x (TangleCategory.Euclidean (k-l)).atlas.dim 0
      L.toContinuousLinearMap
  change SmoothAt A (TangleCategory.Euclidean (k-l)) g x at s
  change derivAt A (TangleCategory.Euclidean (k-l)) g x = _ at dj
  refine ⟨g, (s.pair h).localDiffeoAt_inj ?_ (by omega)⟩
  rw [s.d_pair h, dj]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let u : LinearMap.ker F := ⟨v, show F v = 0 from congrArg Prod.snd hv⟩
  have he : e u = 0 :=
    (DFunLike.congr_fun hL u).symm.trans (congrArg Prod.fst hv)
  exact congrArg Subtype.val ((map_eq_zero_iff _ e.injective).mp he)

lemma LocalDiffeoAt.surjective_snd {g : A.X → B.X × C.X} (h : LocalDiffeoAt A (B.prod C) g x) :
    Surjective (derivAt A C (fun y => (g y).2) x) := by
  change Surjective (derivAt A C (Prod.snd ∘ g) x)
  erw [smoothAt_snd.d_comp h.smoothAt, d_snd]
  intro v
  obtain ⟨u, hu⟩ := h.bij.2 (0, v)
  exact ⟨u, congrArg Prod.snd hu⟩

lemma SmoothAt.surjective_near (h : SmoothAt A B f x) (sur : Surjective (derivAt A B f x)) :
    ∀ᶠ y in 𝓝 x, Surjective (derivAt A B f y) :=
  let ⟨_, hg⟩ := h.split sur
  hg.near.mono fun _ h => h.surjective_snd

variable {P : OpenManifold n} {F : P.X × A.X → B.X} {s : Set P.X} {z : P.X × A.X}

lemma SmoothGermWithin.fiber_split (h : SmoothGermWithin (P.prod A) B F (Prod.fst ⁻¹' s) z)
    (hp : z.1 ∈ s) (sur : Surjective (derivAt A B (fun y => F (z.1, y)) z.2)) :
    ∃ g : A.X → Skein.Euclidean (k-l),
      FiberwiseDiffeoAt P A ((TangleCategory.Euclidean (k-l)).prod B) (fun y => (g y.2, F y)) s z :=
  let ⟨g, hg⟩ := (h.slice hp).split sur
  have hs : SmoothAt (P.prod A) (TangleCategory.Euclidean (k-l)) (fun y => g y.2) z :=
    hg.smoothAt.fst.comp (A := (P.prod A)) (x := z) (f := Prod.snd) smoothAt_snd
  ⟨_, hp, hs.smoothGermWithin.pair h, hg⟩

lemma SmoothGermWithin.surjective_near (h : SmoothGermWithin (P.prod A) B F (Prod.fst ⁻¹' s) z)
    (hp : z.1 ∈ s) (sur : Surjective (derivAt A B (fun y => F (z.1, y)) z.2)) :
    ∀ᶠ v in fiberNhds s z, Surjective (derivAt A B (fun y => F (v.1, y)) v.2) :=
  let ⟨_, hg⟩ := h.fiber_split hp sur
  hg.near.mono fun _ h => h.localDiffeoAt.surjective_snd

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff
open Skein TangleCategory

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}
  {D : OpenManifold n}

/-- Family pullback. -/
abbrev pullFamily {α : Type} (A : OpenManifold k) (B : OpenManifold l) (F : α × A.X → B.X)
    (w : α → Frame B) (p : α) : Frame A :=
  pullFrame A (fun x => F (p, x)) (w p)

variable {P : OpenManifold n} {F : P.X × A.X → B.X} {s : Set P.X} {z : P.X × A.X}
  {f : P.X × B.X → Skein.Euclidean 2} {w : P.X → Frame B}

lemma surjective_nonzero {x : A.X} {a : Frame A} (h : Surjective (a x)) :
    x ∈ TangleCategory.support a := by
  obtain ⟨v, hv⟩ := exists_ne (0 : Skein.Euclidean 2)
  obtain ⟨u, rfl⟩ := h v
  exact fun e => hv (DFunLike.congr_fun e u)

lemma fiberNhds_vert {p : P.X × A.X → Prop} (h : ∀ᶠ y in fiberNhds s z, p y) :
    ∀ᶠ y in fiberNhds s z, ∀ᶠ x in 𝓝 y.2, p (y.1, x) := by
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr h]
  exact fun y hp e => (tends_slice (show y.1 ∈ s from hp)).eventually e

lemma pullFamily_germ {G : P.X × A.X → B.X} (e : F =ᶠ[fiberNhds s z] G) (w : P.X → Frame B) :
    ∀ᶠ y in fiberNhds s z, pullFamily A B F w y.1 y.2 = pullFamily A B G w y.1 y.2 :=
  (fiberNhds_vert e).mono fun _ h => pullFrame_germ _ h

lemma DefinesFamilyAt.pullFamily_jet (hf : DefinesFamilyAt P B s w f (FramedFamily.over F z))
    (hz : z.1 ∈ s) (h : SmoothAt (P.prod A) B F z)
    (he : F z ∈ TangleCategory.support (w z.1)) :
    derivAt A (TangleCategory.Euclidean 2) (fun x => f (FramedFamily.over F (z.1, x))) z.2 =
      pullFamily A B F w z.1 z.2 := by
  refine (hf.1.slice.d_comp h.slice).trans ?_
  exact congrArg (fun T : ModelSpace B →L[ℝ] Skein.Euclidean 2 => T.comp _) (hf.jet hz he).2

lemma DefinesFamilyAt.pull (hf : DefinesFamilyAt P B s w f (FramedFamily.over F z))
    (hz : z.1 ∈ s) (h : SmoothAt (P.prod A) B F z)
    (trans : F z ∈ TangleCategory.support (w z.1) → Surjective (pullFamily A B F w z.1 z.2)) :
    DefinesFamilyAt P A s (pullFamily A B F w) (f ∘ FramedFamily.over F) z := by
  have gh : SmoothAt (P.prod A) (TangleCategory.Euclidean 2) (f ∘ FramedFamily.over F) z :=
    SmoothAt.comp (B := P.prod B) hf.1 h.graph
  refine ⟨gh, eventually_nhdsWithin_iff.mp ?_⟩
  have r : ∀ᶠ y in fiberNhds s z, F y ∈ TangleCategory.support (w y.1) →
      Surjective (derivAt A (TangleCategory.Euclidean 2) (fun x => f (FramedFamily.over F (y.1, x))) y.2) := by
    by_cases e : F z ∈ TangleCategory.support (w z.1)
    · have he := gh.smoothGermWithin.surjective_near hz (by
        change Surjective (derivAt A (TangleCategory.Euclidean 2) (fun x => f (FramedFamily.over F (z.1, x)))
            z.2)
        rw [hf.pullFamily_jet hz h e]
        exact trans e)
      exact he.mono fun _ hy _ => hy
    · have he : RegularFamilyAt P B s w (FramedFamily.over F z) := ⟨_, hf⟩
      exact ((h.smoothGermWithin.over_tends hz).eventually (he.off hz e)).mono fun _ hy he =>
        False.elim (hy he)
  filter_upwards [self_mem_nhdsWithin,
    h.near.filter_mono nhdsWithin_le_nhds,
    (h.graph.continuous.eventually hf.near).filter_mono nhdsWithin_le_nhds,
    r] with y hy h hf r
  have t := hf.test hy
  by_cases e : F y ∈ TangleCategory.support (w y.1)
  · have dj := hf.pullFamily_jet hy h e
    have sr := r e
    rw [dj] at sr
    exact ⟨iff_of_true (t.mpr e) (surjective_nonzero sr), fun _ => ⟨sr, dj⟩⟩
  · have off : y.2 ∉ TangleCategory.support (pullFamily A B F w y.1) :=
      fun he => he (pullFrame_mono (b' := 0) (not_not.mp e))
    exact ⟨iff_of_false (t.not.mpr e) off, fun he => False.elim (off he)⟩

lemma RegularFamilyAt.pull (hw : RegularFamilyAt P B s w (FramedFamily.over F z))
    (hz : z.1 ∈ s) (h : SmoothGermWithin (P.prod A) B F (Prod.fst ⁻¹' s) z)
    (trans : F z ∈ TangleCategory.support (w z.1) → Surjective (pullFamily A B F w z.1 z.2)) :
    RegularFamilyAt P A s (pullFamily A B F w) z := by
  obtain ⟨G, g, e⟩ := h
  have r := pullFamily_germ e w
  have hp := r.self_of_nhdsWithin hz
  rw [← e.eq_of_nhdsWithin hz, ← hp] at trans
  have eq : FramedFamily.over G z = FramedFamily.over F z := Prod.ext rfl (e.eq_of_nhdsWithin hz)
  rw [← eq] at hw
  obtain ⟨_, hf⟩ := hw
  exact ⟨_, (hf.pull hz g trans).congr r⟩

lemma RegularFamilyAt.pull_submersion (hw : RegularFamilyAt P B s w (FramedFamily.over F z))
    (hz : z.1 ∈ s) (h : SmoothGermWithin (P.prod A) B F (Prod.fst ⁻¹' s) z)
    (sur : Surjective (derivAt A B (fun x => F (z.1, x)) z.2)) :
    RegularFamilyAt P A s (pullFamily A B F w) z :=
  hw.pull hz h (fun he => (hw.surjective hz he).comp sur)

lemma FiberwiseDiffeoAt.pull (h : FiberwiseDiffeoAt P A B F s z)
    (hw : RegularFamilyAt P B s w (FramedFamily.over F z)) :
    RegularFamilyAt P A s (pullFamily A B F w) z :=
  hw.pull_submersion h.mem h.smoothGermWithin h.localDiffeoAt.bij.2

lemma FiberwiseDiffeoAt.regularFamily_of_pullback (h : FiberwiseDiffeoAt P A B F s z)
    (hr : RegularFamilyAt P A s (pullFamily A B F w) z) :
    RegularFamilyAt P B s w (FramedFamily.over F z) := by
  obtain ⟨G, hg, l, r⟩ := h.inverse
  rw [← (show FramedFamily.over G (FramedFamily.over F z) = z from l.eq_of_nhdsWithin h.mem)] at hr
  have hn := hg.pull hr
  apply hn.congr
  filter_upwards [hg.near, fiberNhds_vert r]
  intro y g e
  have ee : (fun x => F (y.1, x)) ∘ (fun x => G (y.1, x)) =ᶠ[𝓝 y.2] id :=
    e.mono fun _ he => congrArg Prod.snd he
  exact (g.localDiffeoAt.pullFrame_inverse ee).mpr rfl

variable {x : A.X} {g : A.X → B.X} {a : Frame A} {b : Frame B}

lemma RegularFrameAt.pull (hb : RegularFrameAt B b (g x)) (h : SmoothAt A B g x)
    (trans : g x ∈ TangleCategory.support b → Surjective (pullFrame A g b x)) :
    RegularFrameAt A (pullFrame A g b) x := by
  let G : R.X × A.X → B.X := g ∘ Prod.snd
  let z : R.X × A.X := ((0 : ℝ), x)
  have hb' : RegularFamilyAt R B univ (fun _ => b) (FramedFamily.over G z) := hb.family
  exact (hb'.pull trivial (h.comp smoothAt_snd).smoothGermWithin trans).slice trivial

lemma RegularFrameAt.pull_submersion (hb : RegularFrameAt B b (g x)) (h : SmoothAt A B g x)
    (hs : Surjective (derivAt A B g x)) : RegularFrameAt A (pullFrame A g b) x :=
  hb.pull h (fun he => (hb.surjective he).comp hs)

lemma LocalDiffeoAt.pull (h : LocalDiffeoAt A B g x) (hb : RegularFrameAt B b (g x)) :
    RegularFrameAt A (pullFrame A g b) x :=
  hb.pull_submersion h.smoothAt h.bij.2

lemma LocalDiffeoAt.regular_of_pullback (h : LocalDiffeoAt A B g x)
    (hb : RegularFrameAt A (pullFrame A g b) x) : RegularFrameAt B b (g x) := by
  have e : RegularFrameAt A (pullFrame A g b) (h.inv (g x)) := by rwa [h.at_inv]
  exact (h.localDiffeoAt_inv.pull e).congr ((h.pullFrame_inverse_near h.left).mp .rfl)

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter Function _root_.Topology

variable {k l m n : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}

structure ImmersionAt (A : OpenManifold k) (B : OpenManifold l) (f : A.X → B.X) (x : A.X) :
    Prop where
  smoothAt : SmoothAt A B f x
  inj : Injective (derivAt A B f x)

variable {f : A.X → B.X} {g : B.X → C.X} {x : A.X}

lemma LocalDiffeoAt.immersionAt (h : LocalDiffeoAt A B f x) : ImmersionAt A B f x :=
  ⟨h.smoothAt, h.bij.1⟩

namespace ImmersionAt

lemma continuous (h : ImmersionAt A B f x) : ContinuousAt f x := h.smoothAt.continuous

lemma congr (h : ImmersionAt A B f x) {f' : A.X → B.X} (e : f =ᶠ[𝓝 x] f') : ImmersionAt A B f' x :=
  ⟨h.smoothAt.congr e, d_congr e ▸ h.inj⟩

lemma comp (h : ImmersionAt B C g (f x)) (p : ImmersionAt A B f x) : ImmersionAt A C (g ∘ f) x :=
  ⟨h.smoothAt.comp p.smoothAt, by rw [h.smoothAt.d_comp p.smoothAt]; exact h.inj.comp p.inj⟩

lemma localDiffeoAt (h : ImmersionAt A B f x) (dim : k = l) : LocalDiffeoAt A B f x :=
  h.smoothAt.localDiffeoAt_inj h.inj dim

lemma of_comp (h : ImmersionAt A C (g ∘ f) x) (hf : SmoothAt A B f x) (hg : SmoothAt B C g (f x)) :
    ImmersionAt A B f x :=
  ⟨hf, let i := h.inj; by rw [hg.d_comp hf] at i; exact fun _ _ e => i (congrArg (derivAt B C g (f x)) e)⟩

lemma ret (h : ImmersionAt A B f x) :
    ∃ r : B.X → A.X, SmoothAt B A r (f x) ∧ r ∘ f =ᶠ[𝓝 x] id := by
  obtain ⟨L, e⟩ :=
    LinearMap.exists_leftInverse_of_injective (derivAt A B f x).toLinearMap
      (LinearMap.ker_eq_bot.mpr h.inj)
  obtain ⟨a, s, _, da⟩ := realize_d (f x) A.atlas.dim 0 L.toContinuousLinearMap
  have H : LocalDiffeoAt A (OpenManifold.self (ModelSpace A) A.atlas.dim) (a ∘ f) x := by
    refine (s.comp h.smoothAt).localDiffeoAt ?_
    rw [s.d_comp h.smoothAt, da]
    exact congrArg (fun f : ModelSpace A →ₗ[ℝ] ModelSpace A => Bijective f) e ▸ bijective_id
  exact ⟨H.inv ∘ a, H.localDiffeoAt_inv.smoothAt.comp (f := a) s, H.left⟩

lemma local_inj (h : ImmersionAt A B f x) : ∃ s ∈ 𝓝 x, InjOn f s :=
  let ⟨r, _, e⟩ := h.ret
  ⟨_, e, LeftInvOn.injOn (f₁' := r) fun _ e => e⟩

lemma near (h : ImmersionAt A B f x) : ∀ᶠ y in 𝓝 x, ImmersionAt A B f y := by
  obtain ⟨r, s, e⟩ := h.ret
  filter_upwards [h.smoothAt.near, h.continuous.eventually s.near, e.eventually_nhds] with y hy hs
    he
  change r ∘ f =ᶠ[𝓝 y] id at he
  exact (localDiffeoAt_id.immersionAt.congr he.symm).of_comp hy hs

lemma of_localDiffeoAt_comp (h : ImmersionAt A C (g ∘ f) x) (hf : LocalDiffeoAt A B f x) :
    ImmersionAt B C g (f x) := by
  exact ((hf.at_inv.symm ▸ h).comp hf.localDiffeoAt_inv.immersionAt).congr (hf.right.fun_comp g)

end ImmersionAt

lemma SmoothAt.d_congr_on (h : SmoothAt A B f x) {f' : A.X → B.X} (h' : SmoothAt A B f' x)
    {s} (U : UniqueMDiffWithinAt A.atlas.I s x)
    (e : f =ᶠ[𝓝[s] x] f') (e0 : f x = f' x) : derivAt A B f x = derivAt A B f' x :=
  U.eq h.diff.hasMFDerivAt.hasMFDerivWithinAt
    (h'.diff.hasMFDerivAt.hasMFDerivWithinAt.congr_of_eventuallyEq e e0)

lemma ImmersionAt.congr_on (h : ImmersionAt A B f x) {f' : A.X → B.X} (h' : SmoothAt A B f' x)
    {s} (U : UniqueMDiffWithinAt A.atlas.I s x)
    (e : f =ᶠ[𝓝[s] x] f') (e0 : f x = f' x) : ImmersionAt A B f' x :=
  ⟨h', (h.smoothAt.d_congr_on h' U e e0) ▸ h.inj⟩

/-- Change of immersive parameters, from a germ containment. -/
lemma ImmersionAt.change {f : A.X → C.X} {y : B.X} (h : ImmersionAt A C f x)
    (k : ImmersionAt B C g y)
    (e : f x = g y) {s} (U : UniqueMDiffWithinAt A.atlas.I s x)
    (le : map f (𝓝[s] x) ≤ map g (𝓝 y)) :
    ∃ r : A.X → B.X, r x = y ∧ ImmersionAt A B r x ∧ f =ᶠ[𝓝[s] x] g ∘ r := by
  obtain ⟨p, hp, a⟩ := k.ret
  let r := p ∘ f
  have r0 : r x = y := (congrArg p e).trans a.eq_of_nhds
  have rs : SmoothAt A B r x := SmoothAt.comp (e.symm ▸ hp) h.smoothAt
  have ep : id =ᶠ[map g (𝓝 y)] g ∘ p := a.symm.fun_comp g
  have hr : f =ᶠ[𝓝[s] x] g ∘ r :=
    ep.filter_mono le
  have gs : SmoothAt B C g (r x) := r0.symm ▸ k.smoothAt
  exact ⟨r, r0, (h.congr_on (gs.comp rs) U hr (by simp [r0, e])).of_comp rs gs, hr⟩

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

variable {m n : ℕ}
variable {A : OpenManifold m} {B : OpenManifold n} [T2Space B.X] {f : A.X → B.X} {s : Set A.X}

lemma immersion_inj_near (hs : IsCompact s) (h : ∀ x ∈ s, ImmersionAt A B f x)
    (i : InjOn f s) :
    ∃ t ∈ 𝓝ˢ s, InjOn f t := by
  let n := interior {z : A.X × A.X | f z.1 = f z.2 → z.1 = z.2}
  have l : s ×ˢ s ⊆ n := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [show n = interior _ from rfl, mem_interior_iff_mem_nhds]
    dsimp only at hx hy
    by_cases e : f x = f y
    · obtain rfl := i hx hy e
      obtain ⟨t, ht, it⟩ := (h _ hx).local_inj
      exact mem_of_superset (prod_mem_nhds ht ht) (fun _ k => it k.1 k.2)
    exact mem_of_superset
      ((((h _ hx).continuous.comp continuousAt_fst).prodMk_nhds
        ((h _ hy).continuous.comp continuousAt_snd)) (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds e))
      fun _ k d => (k d).elim
  obtain ⟨u, v, ou, ov, su, sv, k⟩ := generalized_tube_lemma hs hs isOpen_interior l
  exact ⟨u ∩ v, (ou.inter ov).mem_nhdsSet.mpr (subset_inter su sv),
    fun x hx y hy => interior_subset (k (show (x, y) ∈ _ from ⟨hx.1, hy.2⟩))⟩

lemma compact_partialDiffeo [Nonempty A.X]
    (hs : IsCompact s) (h : ∀ x ∈ s, LocalDiffeoAt A B f x) (i : InjOn f s)
    {t} (ht : t ∈ 𝓝ˢ s) :
    ∃ e : PartialDiffeo A B, (e : A.X → B.X) = f ∧ s ⊆ e.source ∧ e.source ⊆ t := by
  obtain ⟨r, rn, ir⟩ := immersion_inj_near hs (fun _ k => (h _ k).immersionAt) i
  have a : {x | LocalDiffeoAt A B f x} ∈ 𝓝ˢ s :=
    mem_nhdsSet_iff_forall.mpr fun x hx => (h x hx).near
  obtain ⟨u, ou, su, sub⟩ := mem_nhdsSet_iff_exists.mp (inter_mem rn (inter_mem ht a))
  exact ⟨openPartialDiffeo ou (fun x hx => (sub hx).2.2)
    (ir.mono (fun _ hx => (sub hx).1)), rfl, su, fun _ hx => (sub hx).2.1⟩

end

end OAI.Geometry.Skein.FramedFamily
