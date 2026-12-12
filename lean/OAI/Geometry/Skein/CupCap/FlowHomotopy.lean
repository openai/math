import OAI.Geometry.Skein.CupCap.FlowComposition
import OAI.Geometry.Skein.CylinderDecorations
import OAI.Geometry.Skein.CylinderMovie.MovieOperations

/-!
A homotopy of collared flows induces a smooth motion of the corresponding decorated cylinders with
prescribed boundary phases.
-/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder
open scoped ContDiff _root_.Manifold

variable {h : PhaseMode} {k l m n : ℕ}

section View

variable {P : OpenManifold k} {Y : OpenManifold l} {T : OpenManifold m} {D : OpenManifold n}

/-- Constant extension. -/
def constantParam (T : OpenManifold m) (a : Field Y) : Field (Y.prod T) :=
  gaugePull (Y.prod T) Prod.fst 1 a

/-- Cartesian pullback. -/
def pullParam (T : OpenManifold m) (a : Field (Y.prod D)) (b : T.X → D.X) : Field (Y.prod T) :=
  gaugePull (Y.prod T) (B := Y.prod D) (Prod.map id b) 1 a

/-- This column is through, literally an extension. -/
def ConstantNear (a : Field (Y.prod D)) (r : D.X) (q : Field Y) : Prop :=
  ∀ y, a (y, r) = constantParam D q (y, r)

def ActiveRegion (a : Field (Y.prod D)) (A : Set D.X) : Prop :=
  ∀ r, r ∉ A → ∃ q, ConstantNear a r q

variable {a : Field (Y.prod D)} {b : T.X → D.X} {z : Y.X × T.X}

lemma smoothAt_prodMap_id (hb : SmoothAt T D b z.2) :
    SmoothAt (Y.prod T) (Y.prod D) (Prod.map id b) z :=
  smoothAt_fst.pair (hb.comp smoothAt_snd)

lemma derivAt_prodMap_id (hb : SmoothAt T D b z.2) (u : ModelSpace Y) (v : ModelSpace T) :
    derivAt (Y.prod T) (Y.prod D) (Prod.map id b) z (u, v) = (u, derivAt T D b z.2 v) := by
  have h := SmoothAt.d_pair (x := z) smoothAt_fst (hb.comp smoothAt_snd)
  rw [d_fst, hb.d_comp smoothAt_snd, d_snd] at h
  exact DFunLike.congr_fun h (u, v)

lemma pullParam_pullParam {c : D.X → P.X} (a : Field (Y.prod P)) (hb : SmoothAt T D b z.2)
    (hc : SmoothAt D P c (b z.2)) :
    pullParam T (pullParam D a c) b z = pullParam T a (c ∘ b) z :=
  pullField_comp (smoothAt_prodMap_id hb) (smoothAt_prodMap_id hc) _

lemma pullParam_constantParam (q : Field Y) (hb : SmoothAt T D b z.2) :
    pullParam T (constantParam D q) b z = constantParam T q z :=
  pullField_comp (smoothAt_prodMap_id hb) smoothAt_fst q

lemma pullParam_id (a : Field (Y.prod D)) : pullParam D a id = a := gaugePull_id a

lemma pullParam_germ (a : Field (Y.prod D)) {b' : T.X → D.X}
    (e : b =ᶠ[𝓝 z.2] b') : pullParam T a b z = pullParam T a b' z :=
  gaugePull_germ a ((e.comp_tendsto continuous_snd.continuousAt).mono
    fun _ e => Prod.ext rfl e) rfl

lemma pullParam_congr {a' : Field (Y.prod D)}
    (e : a (z.1, b z.2) = a' (z.1, b z.2)) :
    pullParam T a b z = pullParam T a' b z :=
  gaugePull_mono e

lemma pullParam_blank (e : a (z.1, b z.2) = 0) : pullParam T a b z = 0 :=
  pullField_blank e

lemma pullParam_constantDecoration (hb : SmoothAt T D b z.2) {q : Field Y}
    (hq : ConstantNear a (b z.2) q) :
    pullParam T a b z = constantParam T q z :=
  (pullParam_congr (hq z.1)).trans (pullParam_constantParam q hb)

private lemma pullParam_factor {A : Set D.X} (core : ActiveRegion a A)
    (hb : SmoothAt T D b z.2)
    (hs : b z.2 ∈ A → Surjective (derivAt T D b z.2)) (u : ModelSpace (Y.prod D)) :
    ∃ v, (pullParam T a b).frame z v = a.frame (z.1, b z.2) u := by
  rcases u with ⟨u, t⟩
  by_cases hz : b z.2 ∈ A
  · obtain ⟨v, rfl⟩ := hs hz t
    exact ⟨(u, v), congrArg (a.frame (z.1, b z.2)) (derivAt_prodMap_id hb u v)⟩
  obtain ⟨q, hq⟩ := core _ hz
  refine ⟨(u, 0), ?_⟩
  dsimp only [Field.frame]
  rw [pullParam_constantDecoration hb hq, hq]
  change pullFrame (Y.prod T) Prod.fst q.frame z _ = pullFrame (Y.prod D) Prod.fst q.frame
    (z.1, b z.2) _
  rw [pullFrame_fst, pullFrame_fst]
  rfl

lemma pullParam_supp {A : Set D.X} (core : ActiveRegion a A) (hb : SmoothAt T D b z.2)
    (hs : b z.2 ∈ A → Surjective (derivAt T D b z.2)) :
    z ∈ TangleCategory.support (pullParam T a b).frame ↔ (z.1, b z.2) ∈ TangleCategory.support a.frame := by
  apply not_congr
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro u
    obtain ⟨v, e⟩ := pullParam_factor core hb hs u
    rw [← e, h]; rfl
  · intro h
    exact pullFrame_mono (A := Y.prod T) (B := Y.prod D) (f := Prod.map id b) (x := z)
      (b := a.frame) (b' := 0) h

lemma pullParam_surj {A : Set D.X} (core : ActiveRegion a A) (hb : SmoothAt T D b z.2)
    (hs : b z.2 ∈ A → Surjective (derivAt T D b z.2))
    (ha : Surjective (a.frame (z.1, b z.2))) :
    Surjective ((pullParam T a b).frame z) := by
  intro v
  obtain ⟨u, rfl⟩ := ha v
  exact pullParam_factor core hb hs u

variable {s : Set P.X}

/-- Smooth family of cartesian scalar maps, relative to the parameter set. The scalars
themselves defined everywhere. -/
def Smoothly (P : OpenManifold k) (s : Set P.X) (T : OpenManifold m) (D : OpenManifold n)
    (b : P.X → T.X → D.X) : Prop :=
  ∀ z : P.X × T.X, z.1 ∈ s →
    SmoothGermWithin (P.prod T) D (uncurry b) (Prod.fst ⁻¹' s) z

lemma Smoothly.fixed (hb : ∀ x, SmoothAt T D b x) :
    Smoothly P s T D (fun _ => b) :=
  fun _ _ => ((hb _).comp smoothAt_snd).smoothGermWithin

lemma phaseFamily_pullParam {a : P.X → Field (Y.prod D)} {L : P.X → (Y.prod D).X → LocalPhases}
    (ha : CompatibleFamily h P (Y.prod D) s L a)
    {A : P.X → Set D.X} (core : ∀ p ∈ s, ActiveRegion (a p) (A p))
    {b : P.X → T.X → D.X} (sm : Smoothly P s T D b)
    (sub : ∀ p ∈ s, ∀ x, b p x ∈ A p → Surjective (derivAt T D (b p) x)) :
    CompatibleFamily h P (Y.prod T) s (fun p => L p ∘ Prod.map id (b p))
      (fun p => pullParam T (a p) (b p)) := by
  intro z hz
  let f : P.X × (Y.prod T).X → (Y.prod D).X := fun z => (z.2.1, b z.1 z.2.2)
  let r : P.X × (Y.prod T).X → P.X × T.X := fun z => (z.1, z.2.2)
  have hr : SmoothAt (P.prod (Y.prod T)) (P.prod T) r z :=
    smoothAt_fst.pair smoothAt_snd.snd
  have hf : SmoothGermWithin (P.prod (Y.prod T)) (Y.prod D) f (Prod.fst ⁻¹' s) z :=
    smoothAt_snd.fst.smoothGermWithin.pair ((sm (r z) hz).comp
      (A := P.prod (Y.prod T)) (B := P.prod T) (x := z) (s := Prod.fst ⁻¹' s)
      (f := r) hr.smoothGermWithin hz self_mem_nhdsWithin)
  have g := ha («over» f z) hz
  exact g.pull (G := 1) (area hz) hf self_mem_nhdsWithin .refl
    (fun y => pullParam_surj (core _ hz) ((sm (r z) hz).slice hz)
      (sub _ hz _) (g.regularFrame.surjective hz y))

end View

abbrev vecR2 : OpenManifold 2 := { OpenManifold.self (ℝ × ℝ) (by simp) with X := ℝ × ℝ }

lemma smooth_line {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x} :
    SmoothAt straightR straightR f x :=
  (smoothAt_self_iff _ _ f x).mpr (.of_forall fun _ => hf.contDiffAt)

lemma smooth_line2 {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) {x} :
    SmoothAt straightR vecR2 f x :=
  (smoothAt_self_iff _ _ f x).mpr (.of_forall fun _ => hf.contDiffAt)

lemma smooth_pair {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x} :
    SmoothAt vecR2 straightR f x :=
  (smoothAt_self_iff _ _ f x).mpr (.of_forall fun _ => hf.contDiffAt)

lemma smooth_pair2 {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) {x} :
    SmoothAt vecR2 vecR2 f x :=
  (smoothAt_self_iff _ _ f x).mpr (.of_forall fun _ => hf.contDiffAt)

lemma to_pair {Y : OpenManifold n} {a b : Y.X → ℝ} {y}
    (ha : SmoothAt Y straightR a y) (hb : SmoothAt Y straightR b y) :
    SmoothAt Y vecR2 (fun z => (a z, b z)) y := by
  filter_upwards [ha, hb]
  intro q (hf : ContMDiffAt Y.atlas.I 𝓘(ℝ, ℝ) ∞ a q)
      (hg : ContMDiffAt Y.atlas.I 𝓘(ℝ, ℝ) ∞ b q)
  exact hf.prodMk_space hg

lemma d_pair_surj {f : ℝ × ℝ → ℝ} {x} (hf : fderiv ℝ f x ≠ 0) :
    Surjective (derivAt vecR2 straightR f x) := by
  rw [show derivAt vecR2 straightR f x = fderiv ℝ f x from d_self _ _ f _]
  exact LinearMap.surjective_of_ne_zero (f := (fderiv ℝ f x).toLinearMap) fun e =>
    hf (by have hh := DFunLike.congr_fun e; exact ContinuousLinearMap.ext hh)

variable {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y}

abbrev extendedDomain (Y : Manifold.Collars.OrientedManifold 2) := Y.toOpenManifold.prod vecR2

def pullProfile (a : ExtendedDecoration e) (b : ℝ → ℝ) : Field (infiniteCylinder Y) :=
  pullParam straightR a.field b

def pullFlow (a : ExtendedDecoration e) (b : ℝ × ℝ → ℝ) : Field (extendedDomain Y) :=
  pullParam vecR2 a.field b

lemma flat_activeRegion (a : ExtendedDecoration e) : ActiveRegion a.field (Ioo (-1 : ℝ) 1) := by
  intro r hr
  rcases le_or_gt r (-1) with w|w
  · exact ⟨_, fun _ => a.west _ w⟩
  · exact ⟨_, fun _ => a.east _ (le_of_not_gt (fun k => hr ⟨w, k⟩))⟩

variable {P : OpenManifold k} {s : Set P.X}

lemma pullFlow_phaseFamily {e : P.X → Cylinder.Boundary h Y} {a : ∀ p, ExtendedDecoration (e p)}
    (ha : ExtendedDecorationFamily P s a)
    {b : P.X → ℝ × ℝ → ℝ} (sm : Smoothly P s vecR2 straightR b)
    (sub : ∀ p ∈ s, ∀ z, b p z ∈ Ioo (-1) 1 → fderiv ℝ (b p) z ≠ 0) :
    CompatibleFamily h P (extendedDomain Y) s (fun p => (e p).src.phases ∘ Prod.fst)
      (fun p => pullFlow (a p) (b p)) :=
  phaseFamily_pullParam ha.phaseCondition (fun p _ => flat_activeRegion (a p)) sm
    (fun _ hp _ hz => d_pair_surj (sub _ hp _ hz))

lemma pullFlow_supp (a : ExtendedDecoration e) {b : ℝ × ℝ → ℝ} (sm : ContDiff ℝ ∞ b)
    (sub : ∀ z, b z ∈ Ioo (-1) 1 → fderiv ℝ b z ≠ 0)
    (y : Y.X) (z : ℝ × ℝ) :
    (y, z) ∈ TangleCategory.support (pullFlow a b).frame ↔ (y, b z) ∈ TangleCategory.support a.field.frame :=
  pullParam_supp (flat_activeRegion a) (smooth_pair sm)
    (fun hz => d_pair_surj (sub _ hz))

lemma pullFlow_reparam (a : ExtendedDecoration e) {b : ℝ × ℝ → ℝ} (sm : ContDiff ℝ ∞ b)
    {c : ℝ × ℝ → ℝ × ℝ} (sc : ContDiff ℝ ∞ c) :
    pullParam vecR2 (pullFlow a b) c = pullFlow a (b ∘ c) :=
  funext fun _ => pullParam_pullParam a.field (smooth_pair2 sc) (smooth_pair sm)

lemma pullFlow_slice (a : ExtendedDecoration e) {b : ℝ × ℝ → ℝ} (sm : ContDiff ℝ ∞ b)
    {c : ℝ → ℝ × ℝ} (sc : ContDiff ℝ ∞ c) :
    pullParam straightR (pullFlow a b) c = pullProfile a (b ∘ c) :=
  funext fun _ => pullParam_pullParam a.field (smooth_line2 sc) (smooth_pair sm)

lemma pullProfile_pullParam (a : ExtendedDecoration e) {b : ℝ → ℝ} (sm : ContDiff ℝ ∞ b)
    {c : ℝ × ℝ → ℝ} (sc : ContDiff ℝ ∞ c) :
    pullParam vecR2 (pullProfile a b) c = pullFlow a (b ∘ c) :=
  funext fun _ => pullParam_pullParam a.field (smooth_pair sc) (smooth_line sm)

lemma west_pullProfile (a : ExtendedDecoration e) :
    pullProfile a (fun _ => -1) = constantParam straightR e.src.field :=
  funext fun _ => pullParam_constantDecoration (smoothAt_const _) (fun _ => a.west _ le_rfl)

lemma east_pullProfile (a : ExtendedDecoration e) :
    pullProfile a (fun _ => 1) = constantParam straightR e.tgt.field :=
  funext fun _ => pullParam_constantDecoration (smoothAt_const _) (fun _ => a.east _ le_rfl)

def Covers (s : SmoothCutoff) (a : ExtendedDecoration e) : Prop :=
  ∃ d, 0 < d ∧ ConstantEnds e a.field d ∧ s.Fix d

theorem covers_some (a : ExtendedDecoration e) : ∃ s, Covers s a := by
  obtain ⟨d, u, v, t⟩ := a.constantEnds
  obtain ⟨s, w⟩ := SmoothCutoff.available v
  exact ⟨s, d, u, t, w⟩

theorem covers_family {e : P.X → Cylinder.Boundary h Y} {a : ∀ p, ExtendedDecoration (e p)}
    (ha : ExtendedDecorationFamily P s a) :
    ∃ v, ∀ p ∈ s, Covers v (a p) := by
  obtain ⟨d, u, v, t⟩ := ha.constantEnds
  obtain ⟨s, w⟩ := SmoothCutoff.available v
  exact ⟨s, fun p hp => ⟨d, u, t p hp, w⟩⟩

lemma Covers.pullProfile_eq {s : SmoothCutoff} {a : ExtendedDecoration e} (h : Covers s a) :
    pullProfile a s.f = a.field := by
  obtain ⟨d, u, t, w⟩ := h
  funext ⟨y, x⟩
  rcases le_or_gt x (-d) with hx|hx
  · have l := s.mono hx
    rw [w _ ⟨le_rfl, by linarith⟩] at l
    rw [t.west _ hx]
    exact pullParam_constantDecoration (smooth_line s.smooth) (fun _ => t.west _ l)
  rcases le_or_gt d x with hy|hy
  · have l := s.mono hy
    rw [w _ ⟨by linarith, le_rfl⟩] at l
    rw [t.east _ hy]
    exact pullParam_constantDecoration (smooth_line s.smooth) (fun _ => t.east _ l)
  have h : s.f =ᶠ[𝓝 (x : ℝ)] id := by
    filter_upwards [Icc_mem_nhds hx hy] with x hx using w x hx
  exact (pullParam_germ (z := (y, x)) a.field h).trans (congrFun (pullParam_id a.field) _)

end

end OAI.Geometry.Skein.CupCap

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open scoped ContDiff

variable {h : PhaseMode} {K : BallOperations} {Y : Manifold.Collars.OrientedManifold 2} {k : ℕ}

section Coord

private theorem here_of_inl {A B : OpenManifold k} {x} {f : A.X → B.X} {g : B.X → A.X}
    (f' : SmoothAt A B f x) (g' : SmoothAt B A g (f x)) (e : g ∘ f = id) :
    LocalDiffeoAt A B f x :=
  f'.localDiffeoAt_inj (show LeftInverse (derivAt B A g (f x)) (derivAt A B f x) from by
    have t := g'.d_comp f'
    rw [e, d_id] at t
    exact DFunLike.congr_fun t.symm).injective rfl

def bandTime (t : OpenUnit) : ℝ := 2 * t.val - 1

def field (z : (CylinderMovie.cylinder Y.cylinder).X) : (extendedDomain Y).X :=
  (z.1.1, (z.1.2.val, bandTime z.2))

def restrictDomain (p : Field (extendedDomain Y)) : Field (Ambient Y.cylinder) :=
  gaugePull (Ambient Y.cylinder) field 1 p

lemma here_bandTime (t : OpenUnit) : LocalDiffeoAt openUnitInterval straightR bandTime t := by
  have hh : LocalDiffeoAt openUnitInterval straightR Subtype.val t :=
    localDiffeoAt_val (A := straightR) ⟨_, isOpen_Ioo (a := (0 : ℝ)) (b := 1)⟩ t
  apply LocalDiffeoAt.comp (g := fun x => 2*x-1) _ hh
  exact here_of_inl (smooth_line (by fun_prop)) (g := fun x => (x+1)/2)
    (smooth_line (by fun_prop)) (by ext; dsimp; ring)

lemma smooth_x {z} : SmoothAt vecR2 straightR Prod.fst z := smooth_pair contDiff_fst

lemma smooth_t {z} : SmoothAt vecR2 straightR Prod.snd z := smooth_pair contDiff_snd

lemma here_field (z : (CylinderMovie.cylinder Y.cylinder).X) :
    LocalDiffeoAt (Ambient Y.cylinder) (extendedDomain Y) field z := by
  have h₁ := (bandIncl_here (Y := Y) z.1).prod (here_bandTime z.2)
  refine LocalDiffeoAt.comp (C := extendedDomain Y) (B := (infiniteCylinder Y).prod straightR)
    (g := fun z => (z.1.1, (z.1.2, z.2))) ?_ h₁
  exact here_of_inl (smoothAt_fst.fst.pair (to_pair smoothAt_fst.snd smoothAt_snd))
    ((smoothAt_fst.pair (smooth_x.comp smoothAt_snd)).pair (smooth_t.comp smoothAt_snd)) rfl

lemma pull_restrictDomain {T : OpenManifold k} {f : T.X → (CylinderMovie.cylinder Y.cylinder).X} {z}
    (hf : SmoothAt T (Ambient Y.cylinder) f z) (p : Field (extendedDomain Y)) :
    gaugePull T f 1 (restrictDomain p) z = gaugePull T (field ∘ f) 1 p z :=
  pullField_comp hf (here_field _).smoothAt p

lemma restrictDomain_congr {p q : Field (extendedDomain Y)} {z}
    (e : p (field z) = q (field z)) :
    restrictDomain p z = restrictDomain q z :=
  gaugePull_mono e

lemma restrictDomain_pullParam {e : Cylinder.Boundary h Y} (a : DecoratedTangle e.signature) :
    restrictDomain (pullParam vecR2 a.flat.field Prod.fst) = still a := by
  have e : gaugePull (TangleCategory.cylinder Y) bandIncl 1 a.flat.field = a.field :=
    congrArg DecoratedTangle.field a.flat_decoratedTangle
  rw [still, ← e]
  funext z
  exact (pullField_comp (here_field z).smoothAt (smoothAt_prodMap_id smooth_x) a.flat.field).trans
    (pullField_comp smoothAt_fst (bandIncl_here _).smoothAt a.flat.field).symm

lemma restrictDomain_constantParam {e : Cylinder.Boundary h Y} {a : DecoratedTangle e.signature}
    {p : Field (extendedDomain Y)} {z}
    (h : p (field z) = pullParam vecR2 a.flat.field Prod.fst (field z)) :
    restrictDomain p z = still a z :=
  (restrictDomain_congr h).trans (congrFun (restrictDomain_pullParam a) z)

lemma slice_restrictDomain (p : Field (extendedDomain Y)) (t : OpenUnit) :
    slice t (restrictDomain p) =
      gaugePull (TangleCategory.cylinder Y) bandIncl 1 (pullParam straightR p
          (fun x => (x, bandTime t))) := by
  funext z
  exact (pull_restrictDomain (z := z) (smoothAt_id.pair (smoothAt_const (B := openUnitInterval) t))
      p).trans
    (pullField_comp (bandIncl_here z).smoothAt (smoothAt_prodMap_id (to_pair smoothAt_id (smoothAt_const (B := straightR) (bandTime t)))) p).symm

lemma tendsto_bandTime_start : Tendsto bandTime startFilter (𝓝 (-1)) := by
  have h :=
    ((show Tendsto Subtype.val startFilter (𝓝 (0 : ℝ)) from Filter.tendsto_comap).const_mul
        2).sub_const 1
  norm_num at h
  exact h

lemma tendsto_bandTime_finish : Tendsto bandTime endFilter (𝓝 1) := by
  have h :=
    ((show Tendsto Subtype.val endFilter (𝓝 (1 : ℝ)) from Filter.tendsto_comap).const_mul
        2).sub_const 1
  norm_num at h
  exact h

end Coord

variable {b : ℝ × ℝ → ℝ} {w v : ℝ} {A : Set ℝ}

/-- Bounds for constant x tails. -/
def Flanks (b : ℝ × ℝ → ℝ) (w v d : ℝ) :=
  ∀ x t, (x ≤ -d → b (x, t) = w) ∧ (d ≤ x → b (x, t) = v)

lemma Flanks.mono {d d'} (h : Flanks b w v d) (le : d ≤ d') :
    Flanks b w v d' :=
  fun x t => ⟨fun hx => (h x t).1 (hx.trans (neg_le_neg le)), fun hx => (h x t).2 (le.trans hx)⟩

lemma Flanks.of_ends (hb : Flow b A) {d}
    (h : ∀ x, (x ≤ -d → b (x, -1) = w ∧ b (x, 1) = w) ∧
      (d ≤ x → b (x, -1) = v ∧ b (x, 1) = v)) :
    Flanks b w v d := by
  intro x t
  obtain ⟨u, z⟩ := hb.between x t
  exact ⟨fun hx => le_antisymm (z.trans_eq ((h x).1 hx).2)
    (((h x).1 hx).1.symm.trans_le u),
    fun hx => le_antisymm (z.trans_eq ((h x).2 hx).2)
    (((h x).2 hx).1.symm.trans_le u)⟩

lemma Flanks.by_ends {d} (h : Flanks b w v d) {c}
    (hc : Flow c A)
    (low : ∀ x, c (x, -1) = b (x, -1)) (high : ∀ x, c (x, 1) = b (x, 1)) :
    Flanks c w v d := by
  apply of_ends hc
  intro x
  rw [low, high]
  exact ⟨fun hx => ⟨(h x _).1 hx, (h x _).1 hx⟩, fun hx => ⟨(h x _).2 hx, (h x _).2 hx⟩⟩

lemma Flanks.fixed {d} (h : Flanks b w v d) {x} (hbig : d < |x|) (t) :
    b =ᶠ[𝓝 (x, t)] fun z => b (z.1, -1) := by
  rcases lt_abs.mp hbig with hr|hl
  · filter_upwards [continuous_fst.continuousAt (x := (x, t)) (eventually_ge_nhds hr)] with z hz
    exact ((h z.1 _).2 hz).trans ((h z.1 _).2 hz).symm
  · have hl : x < -d := by linarith
    filter_upwards [continuous_fst.continuousAt (x := (x, t)) (eventually_le_nhds hl)] with z hz
    exact ((h z.1 _).1 hz).trans ((h z.1 _).1 hz).symm

variable {e d : Cylinder.Boundary h Y} {a : DecoratedTangle e.signature}
  {x y : DecoratedTangle d.signature}

structure FlowMovie (a : DecoratedTangle e.signature) (A : Set ℝ) (b : ℝ × ℝ → ℝ) (w v : ℝ)
    (x y : DecoratedTangle d.signature) : Prop where
  weight : e.src.phases = d.src.phases
  activeRegion : ActiveRegion a.flat.field A
  flow : Flow b A
  flanks : ∃ c, c < 1 ∧ Flanks b w v c
  start : pullProfile a.flat (fun r => b (r, -1)) = x.flat.field
  finish : pullProfile a.flat (fun r => b (r, 1)) = y.flat.field

namespace FlowMovie

lemma bounds (hb : FlowMovie a A b w v x y) :
    ∃ c, c < 1 ∧ CupCap.Collar b c ∧ Flanks b w v c :=
  let ⟨_, p, P⟩ := hb.flow.collar; let ⟨_, q, Q⟩ := hb.flanks
  ⟨_, max_lt p q, Collar.mono P (le_max_left ..), Flanks.mono Q (le_max_right ..)⟩

lemma by_ends (hb : FlowMovie a A b w v x y) {c} (hc : Flow c A)
    (low : ∀ x, c (x, -1) = b (x, -1)) (high : ∀ x, c (x, 1) = b (x, 1)) :
    FlowMovie a A c w v x y :=
  let ⟨_, p, P⟩ := hb.flanks
  ⟨hb.weight, hb.activeRegion, hc, ⟨_, p, P.by_ends hc low high⟩,
    by rw [funext low,hb.start], by rw [funext high,hb.finish]⟩

lemma frozen (a : DecoratedTangle e.signature) (x : DecoratedTangle d.signature)
    {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (ex : pullProfile a.flat p = x.flat.field)
    {z : (extendedDomain Y).X}
    (germ : b =ᶠ[𝓝 z.2] p ∘ Prod.fst) :
    pullFlow a.flat b z = pullParam vecR2 x.flat.field Prod.fst z := by
  rw [← ex, pullProfile_pullParam a.flat hp contDiff_fst]
  exact pullParam_germ _ germ

lemma at_start (hb : FlowMovie a A b w v x y) {c} (col : CupCap.Collar b c)
    {z : (extendedDomain Y).X} (hz : z.2.2 < -c) :
    pullFlow a.flat b z = pullParam vecR2 x.flat.field Prod.fst z :=
  frozen a x hb.flow.initial.smooth hb.start
    (((continuous_snd.continuousAt (x := z.2)).eventually (eventually_le_nhds hz)).mono
      fun _ h => (col _ _).1 h)

lemma at_finish (hb : FlowMovie a A b w v x y) {c} (col : CupCap.Collar b c)
    {z : (extendedDomain Y).X} (hz : c < z.2.2) :
    pullFlow a.flat b z = pullParam vecR2 y.flat.field Prod.fst z :=
  frozen a y hb.flow.regular_at_one.smooth hb.finish
    (((continuous_snd.continuousAt (x := z.2)).eventually (eventually_ge_nhds hz)).mono
      fun _ h => (col _ _).2 h)

lemma at_side (hb : FlowMovie a A b w v x y) {c} (fl : Flanks b w v c)
    {z : (extendedDomain Y).X} (hz : c < |z.2.1|) :
    pullFlow a.flat b z = pullParam vecR2 x.flat.field Prod.fst z :=
  frozen a x hb.flow.initial.smooth hb.start (fl.fixed hz _)

lemma at_blank (hb : FlowMovie a A b w v x y)
    {z : (extendedDomain Y).X} (hz : ∀ r, a.flat.field (z.1, r) = 0) :
    pullFlow a.flat b z = pullParam vecR2 x.flat.field Prod.fst z := by
  rw [← hb.start]
  exact (pullParam_blank (hz _)).trans (pullParam_blank (pullParam_blank (hz _))).symm

end FlowMovie

def negative (K : BallOperations) (a : DecoratedTangle e.signature) (b : ℝ × ℝ → ℝ) :
    Picture K Y.cylinder :=
  ⟨restrictDomain (pullFlow a.flat b),[]⟩

private theorem activeRegion_compact {c : ℝ} (hc : c < 1) :
    IsCompact {z : Band | |z.val| ≤ c} := by
  have he : Subtype.val '' {z : Band | |z.val| ≤ c} = Icc (-c) c :=
    Set.Subset.antisymm (by rintro z ⟨_, h, rfl⟩; exact abs_le.mp h)
      (fun z h => ⟨⟨z, (neg_lt_neg hc).trans_le h.1, h.2.trans_lt hc⟩,
        abs_le.mpr h, rfl⟩)
  rw [IsEmbedding.subtypeVal.isCompact_iff, he]; exact isCompact_Icc

section Wide

variable {P : OpenManifold k}

/-- Uniform versions of the bounds, plus smooth family of strands and scalars. -/
structure FlowMovieFamily (P : OpenManifold k) (s : Set P.X)
    {e d : P.X → Cylinder.Boundary h Y}
    (a : ∀ p, DecoratedTangle (e p).signature) (A : Set ℝ)
    (b : P.X → ℝ × ℝ → ℝ) (w v : ℝ)
    (x y : ∀ p, DecoratedTangle (d p).signature) : Prop where
  smoothFamily : DecoratedTangleFamilyOn P s a
  flowMovie : ∀ p ∈ s, FlowMovie (a p) A (b p) w v (x p) (y p)
  smooth : Smoothly P s vecR2 straightR b
  collar : ∃ c, c < 1 ∧ ∀ p ∈ s, CupCap.Collar (b p) c
  flanks : ∃ c, c < 1 ∧ ∀ p ∈ s, Flanks (b p) w v c

lemma FlowMovie.family (hb : FlowMovie a A b w v x y) {s : Set P.X} :
    FlowMovieFamily P s (fun _ => a) A (fun _ => b) w v (fun _ => x) (fun _ => y) :=
  let ⟨_, c, k, l⟩ := hb.bounds
  ⟨.const _, fun _ _ => hb, .fixed (fun _ => smooth_pair hb.flow.smooth),
    ⟨_, c, fun _ _ => k⟩, ⟨_, c, fun _ _ => l⟩⟩

namespace FlowMovieFamily

variable {s : Set P.X} {e d : P.X → Cylinder.Boundary h Y}
  {a : ∀ p, DecoratedTangle (e p).signature}
  {b : P.X → ℝ × ℝ → ℝ} {x y : ∀ p, DecoratedTangle (d p).signature}
  (hb : FlowMovieFamily P s a A b w v x y)
include hb

lemma constantNearSource : ∀ᶠ t in startFilter, ∀ p ∈ s, ∀ z,
    restrictDomain (pullFlow (a p).flat (b p)) (z, t) = still (x p) (z, t) := by
  obtain ⟨c, hc, col⟩ := hb.collar
  filter_upwards [tendsto_bandTime_start (gt_mem_nhds (neg_lt_neg hc))] with t ht p hp z
  exact restrictDomain_constantParam ((hb.flowMovie p hp).at_start (col p hp) ht)

lemma constantNearTarget : ∀ᶠ t in endFilter, ∀ p ∈ s, ∀ z,
    restrictDomain (pullFlow (a p).flat (b p)) (z, t) = still (y p) (z, t) := by
  obtain ⟨c, hc, col⟩ := hb.collar
  filter_upwards [tendsto_bandTime_finish (lt_mem_nhds hc)] with t ht p hp z
  exact restrictDomain_constantParam ((hb.flowMovie p hp).at_finish (col p hp) ht)

lemma off : ∀ᶠ z in cocompact (TangleCategory.cylinder Y).X, ∀ p ∈ s, ∀ t,
    restrictDomain (pullFlow (a p).flat (b p)) (z, t) = still (x p) (z, t) := by
  obtain ⟨c, hc, fl⟩ := hb.flanks
  obtain ⟨u, ku, bk⟩ := mem_cocompact.mp hb.smoothFamily.flat.small
  filter_upwards [(ku.prod (activeRegion_compact hc)).compl_mem_cocompact] with z hz p hp t
  rcases lt_or_ge c |z.2.val| with hr|hr
  · exact restrictDomain_constantParam ((hb.flowMovie p hp).at_side (fl p hp) hr)
  · exact restrictDomain_constantParam ((hb.flowMovie p hp).at_blank
        (bk (fun h => hz ⟨h, hr⟩) p hp))

lemma phaseFamily :
    CompatibleFamily h P (Ambient Y.cylinder) s (fun p => ambientWeight (d p).signature)
      (fun p => restrictDomain (pullFlow (a p).flat (b p))) := by
  have g := phaseFamily_pullParam hb.smoothFamily.flat.phaseCondition (A := fun _ => A)
    (fun p hp => (hb.flowMovie p hp).activeRegion) hb.smooth
    (fun p hp z hz => d_pair_surj ((hb.flowMovie p hp).flow.sub _ hz))
  intro z hz
  refine (phaseAt_fixed g hz (here_field z.2).smoothAt (here_field z.2).bij.2).congr
    (area hz) ?_ (.refl ..)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact congrFun (hb.flowMovie _ hu).weight _

lemma spread (K : BallOperations) :
    DiagramFamily h P s (fun p => ambientWeight (d p).signature) (fun p => negative K (a p)
        (b p)) := by
  refine ⟨fun p hp => ?_, fun _ hp _ _ => hb.phaseFamily _ hp,
    ⟨[], fun _ _ => rfl, fun i hi => (List.not_mem_nil hi).elim⟩⟩
  exact ⟨fun _ hi => (List.not_mem_nil hi).elim, List.nodup_nil,
    fun e => funext fun z => (hb.phaseFamily (p, z) hp).unphased e,
    fun _ _ => (hb.phaseFamily _ hp).fiberwise hp (.of_forall fun _ => hp)⟩

end FlowMovieFamily
end Wide

def FlowMovie.movie (hb : FlowMovie a A b w v x y) (K : BallOperations) :
    Movie K x y :=
  let g := hb.family (P := straightR) (s := univ)
  ⟨negative K a b, (g.spread K).admissible 0 trivial,
    g.constantNearSource.mono fun _ h => h 0 trivial,
    g.constantNearTarget.mono fun _ h => h 0 trivial,
    g.off.mono fun _ h => h 0 trivial⟩

lemma FlowMovieFamily.rolling {P : OpenManifold k} {s : Set P.X}
    {e d : P.X → Cylinder.Boundary h Y}
    {a : ∀ p, DecoratedTangle (e p).signature}
    {b : P.X → ℝ × ℝ → ℝ} {x y : ∀ p, DecoratedTangle (d p).signature}
    (hb : FlowMovieFamily P s a A b w v x y)
    (all : ∀ p, FlowMovie (a p) A (b p) w v (x p) (y p))
    (hx : DecoratedTangleFamilyOn P s x) (hy : DecoratedTangleFamilyOn P s y) (K : BallOperations) :
    PictureFamily P s (fun p => (all p).movie K) :=
  ⟨hx, hy, hb.spread K, hb.constantNearSource, hb.constantNearTarget, hb.off⟩

lemma FlowMovieFamily.motion {b : ℝ → ℝ × ℝ → ℝ}
    (hb : FlowMovieFamily straightR unitIntervalSet (fun _ => a) A b w v (fun _ => x) (fun _ => y))
    (K : BallOperations) :
    Motion h (ambientWeight d.signature) (negative K a (b 0)) (negative K a (b 1)) := by
  have h0 : (0 : ℝ) ∈ unitIntervalSet := left_mem_Icc.mpr zero_le_one
  refine ⟨_, rfl, rfl, hb.spread K, three_ends.mpr ?_⟩
  exact ⟨hb.constantNearSource.mono (fun _ h z p hp => (h p hp z).trans (h 0 h0 z).symm),
    hb.constantNearTarget.mono (fun _ h z p hp => (h p hp z).trans (h 0 h0 z).symm),
    hb.off.mono (fun _ h t p hp => (h p hp t).trans (h 0 h0 t).symm)⟩

abbrev vecTime : OpenManifold 3 := { OpenManifold.self (ℝ × (ℝ × ℝ)) (by simp)
  with X := ℝ × (ℝ × ℝ) }

lemma smoothly_joint {b : ℝ → ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ (uncurry b)) :
    Smoothly straightR unitIntervalSet vecR2 straightR b := by
  intro z _
  have u : SmoothAt vecTime straightR (uncurry b) z :=
    (smoothAt_self_iff _ _ (uncurry b) z).mpr (.of_forall fun _ => hb.contDiffAt)
  have i : SmoothAt (straightR.prod vecR2) vecTime id z := by
    filter_upwards [smoothAt_fst (A := straightR) (B := vecR2) (z := z),
      smoothAt_snd (A := straightR) (B := vecR2) (z := z)] with _ h₁ h₂
    exact h₁.prodMk_space h₂
  exact (u.comp i).smoothGermWithin

lemma FlowMovie.motion_of_flowHomotopy
    (hb : FlowMovie a A b w v x y)
    {F : Set ℝ} {c}
    (r : FlowHomotopy A F b c) (K : BallOperations) :
    Motion h (ambientWeight d.signature) (negative K a b) (negative K a c) := by
  let f (p : ℝ) := r.f (2*p-1)
  have h :
      FlowMovieFamily straightR unitIntervalSet (fun _ => a) A f w v (fun _ => x) (fun _ => y) := by
    refine ⟨.const _, fun _ _ => hb.by_ends (r.flow _) (r.west _) (r.east _),
      smoothly_joint ?_, ?_, ?_⟩
    · exact r.smooth.comp (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk
          contDiff_snd)
    · obtain ⟨c, hc, col⟩ := r.collar
      exact ⟨c, hc, fun _ _ => col _⟩
    · obtain ⟨c, hc, col⟩ := hb.flanks
      exact ⟨c, hc, fun _ _ => col.by_ends (r.flow _) (r.west _) (r.east _)⟩
  have e := h.motion K
  norm_num [f, r.start, r.finish] at e
  exact e

end

end OAI.Geometry.Skein.CupCap
