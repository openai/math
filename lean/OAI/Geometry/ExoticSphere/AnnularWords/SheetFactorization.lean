import OAI.Geometry.ExoticSphere.AnnularWords.TorusSheets
import OAI.Geometry.Manifold.CircleReparametrization
import OAI.Geometry.Skein.FramedFamily.IsotopyStability

/-!
Forgetting the phase reduces the evaluation of torus sheets to single sheets of prescribed sign.
-/

/-! ## Geometric factorization for torus sheets -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace AnnularWords
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open scoped _root_.Manifold ContDiff

variable {M : Models} {K : BallOperations} {C : PhasedCategories}

namespace TorusSheets

lemma retrieve {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n} [T2Space A.X] [Nonempty A.X]
    {j : A.X → B.X} (loc : ∀ x, LocalDiffeoAt A B j x) (inj : Injective j)
    {p : CompactIsotopy B} (h : p.Within (range j)) :
    ∃ r : CompactIsotopy A, ∀ t x, j (r.f t x) = p.f t (j x) := by
  let g := invFun j
  have left (x) : g (j x) = x := leftInverse_invFun inj x
  have right : LeftInvOn j g (range j) := by
    rintro _ ⟨x, rfl⟩
    rw [left]
  have op : IsOpen (range j) :=
    image_univ ▸ LocalDiffeoAt.isOpen_image _ isOpen_univ (fun x _ => loc x)
  have l (y) (hy : y ∈ range j) : LocalDiffeoAt B A g y := by
    rcases hy with ⟨x, rfl⟩
    exact (loc x).of_left (.of_forall left)
  obtain ⟨r, _, e⟩ := h.through op Subset.rfl l right.injOn
  refine ⟨r, fun t x => ?_⟩
  have f := e t _ (mem_range_self x)
  rw [left] at f
  rw [f]
  exact right (h.maps t (mem_range_self x))

abbrev torus := Manifold.TorusGluing.smoothTorus

abbrev Rect := ℝ × ℝ

def rectangle : Set Rect := Ioo 0 1 ×ˢ Ioo (-1) 1

def normalCoords (x : spacetime.X) : Rect := (time x, (height ∘ Prod.fst) x)

def angle (x : spacetime.X) : torus.X := x.1.1

lemma smooth_normalCoords (x) : SmoothAt spacetime (vec Rect) normalCoords x :=
  (smooth_time x).prodVec ((smooth_height x.1).comp smoothAt_fst)

def normalTangent (v : ModelSpace spacetime) : Rect := (v.2, v.1.2)

lemma d_normalCoords (x) (v : ModelSpace spacetime) :
    derivAt spacetime (vec Rect) normalCoords x v = normalTangent v := by
  unfold normalCoords
  erw [(smooth_time x).d_prodVec ((smooth_height x.1).comp smoothAt_fst)]
  change (derivAt spacetime R time x v, derivAt spacetime R (height ∘ Prod.fst) x v) = _
  erw [d_time, (smooth_height x.1).d_comp smoothAt_fst, d_fst,
    ContinuousLinearMap.comp_apply, d_height]
  rfl

lemma d_angle (x) (v : ModelSpace spacetime) : derivAt spacetime torus angle x v = v.1.1 := by
  change derivAt spacetime torus (Prod.fst ∘ Prod.fst) x v = _
  erw [(show SmoothAt TorusSheets.cylinder torus Prod.fst x.1 from smoothAt_fst).d_comp
      smoothAt_fst, d_fst, d_fst]
  rfl

def locate (x : spacetime.X) := (angle x, normalCoords x)

lemma here_locate (x) : LocalDiffeoAt spacetime (torus.prod (vec Rect)) locate x := by
  have a : SmoothAt spacetime torus angle x := smoothAt_fst.fst
  have e (v : ModelSpace spacetime) :
      derivAt spacetime (torus.prod (vec Rect)) locate x v = (v.1.1, normalTangent v) := by
    unfold locate
    rw [a.d_pair (smooth_normalCoords x)]
    change (derivAt spacetime torus angle x v, derivAt spacetime (vec Rect) normalCoords x v) = _
    rw [d_angle, d_normalCoords]
  apply (a.pair (smooth_normalCoords x)).localDiffeoAt
  change Bijective (derivAt spacetime (torus.prod (vec Rect)) locate x)
  constructor
  · intro v w g
    rw [e, e] at g
    unfold normalTangent at g
    erw [Prod.mk.injEq, Prod.mk.injEq v.2] at g
    exact Prod.ext (Prod.ext g.1 g.2.2) g.2.1
  · rintro ⟨z, t, a⟩
    exact ⟨((z, a), t), e _⟩

lemma inj_locate : Injective locate := by
  intro x y g
  simp only [locate, normalCoords, Prod.mk.injEq] at g
  exact Prod.ext (Prod.ext g.1 (Subtype.ext g.2.2)) (Subtype.ext g.2.1)

lemma carry {p : CompactIsotopy (vec Rect)} (h : p.Within rectangle) :
    ∃ r : CompactIsotopy spacetime, ∀ x, normalCoords (r.f 1 x) = p.f 1 (normalCoords x) := by
  obtain ⟨K, u, c, f⟩ := h
  let : CompactSpace torus.X := inferInstanceAs (CompactSpace Torus)
  obtain ⟨q, w, e⟩ :=
    Manifold.PlanarIsotopy.liftFamily (A := torus) (B := vec Rect) (fun t _ y => p.f t y)
    (fun z => (p.smoothAt (z.1, z.2.2)).comp (A := R.prod (torus.prod (vec Rect)))
      (B := R.prod (vec Rect)) (x := z) (f := fun v => (v.1, v.2.2)) (smoothAt_fst.pair smoothAt_snd.snd))
    (fun t _ y => p.localDiffeoAt t y) (fun t _ => (p.f t).bijective)
    (fun _ y => congrFun p.start y)
    (isCompact_univ.prod c) (fun t _ y n => f t (show y ∉ K from fun b => n ⟨trivial, b⟩))
  have g : univ ×ˢ K ⊆ range locate := by
    rintro ⟨z, t, a⟩ hk
    have k := u hk.2
    exact ⟨((z, ⟨a, k.2⟩), ⟨t, k.1⟩), rfl⟩
  let : T2Space spacetime.X := inferInstanceAs (T2Space ((Torus × Band) × OpenUnit))
  let : Nonempty spacetime.X := ⟨((show Torus from 1, Profile.zeroBand), Profile.midpoint)⟩
  obtain ⟨r, a⟩ := retrieve here_locate inj_locate (w.mono g)
  exact ⟨r, fun x => congrArg Prod.snd ((a 1 x).trans (e 1 (angle x) _))⟩

structure SheetData where
  time : OpenUnit
  height : Band
  timeScale : ℝ
  heightScale : ℝ
  timeScale_ne : timeScale ≠ 0
  heightScale_ne : heightScale ≠ 0

def SheetData.point (m : SheetData) : Rect := (m.time.val, m.height.val)

lemma SheetData.inside (m : SheetData) : m.point ∈ rectangle := ⟨m.time.prop, m.height.prop⟩

lemma SheetData.hit (m : SheetData) (x : spacetime.X) :
    normalCoords x = m.point ↔ x.2 = m.time ∧ x.1.2 = m.height := by
  rw [Subtype.ext_iff, Subtype.ext_iff]
  unfold normalCoords point
  exact Prod.mk.injEq .. ▸ Iff.rfl

def SheetData.positive (m : SheetData) := 0 < m.timeScale*m.heightScale

lemma SheetData.negative_iff (m : SheetData) : ¬m.positive ↔ m.timeScale*m.heightScale < 0 :=
  not_lt.trans (le_iff_lt_or_eq.trans (or_iff_left (mul_ne_zero m.timeScale_ne m.heightScale_ne)))

def SheetData.change (m n : SheetData) : Rect →L[ℝ] Rect :=
  ((m.timeScale/n.timeScale) • ContinuousLinearMap.id ℝ ℝ).prodMap
    ((m.heightScale/n.heightScale) • ContinuousLinearMap.id ℝ ℝ)

lemma SheetData.change_pos {m n : SheetData} (e : m.positive ↔ n.positive) :
    0 < (m.change n).det := by
  change 0 < LinearMap.det (LinearMap.prodMap
    ((m.timeScale/n.timeScale) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    ((m.heightScale/n.heightScale) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)))
  simp only [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
    Module.finrank_self, pow_one, mul_one]
  rw [div_mul_div_comm]
  by_cases h : m.positive
  · exact div_pos h (e.mp h)
  · exact div_pos_of_neg_of_neg (m.negative_iff.mp h) (n.negative_iff.mp (h ∘ e.mpr))

variable {ι : Type} {l k : ι → SheetData} {w : Frame spacetime}

structure FramesSheets (l : ι → SheetData) (w : Frame spacetime) : Prop where
  support_eq (x) : x ∈ TangleCategory.support w ↔ ∃ i, normalCoords x = (l i).point
  normal_frame (x i) : normalCoords x = (l i).point → ∀ v,
    w x v 0 = (l i).timeScale * (normalTangent v).1 ∧
    w x v 1 = (l i).heightScale * (normalTangent v).2

lemma FramesSheets.unique {w' : Frame spacetime} (r : FramesSheets l w) (s : FramesSheets l w') :
    w = w' := by
  funext x
  by_cases h : ∃ i, normalCoords x = (l i).point
  · obtain ⟨i, g⟩ := h
    apply ContinuousLinearMap.ext
    intro v
    ext j
    fin_cases j
    · exact ((r.normal_frame x i g v).1.trans (s.normal_frame x i g v).1.symm)
    · exact ((r.normal_frame x i g v).2.trans (s.normal_frame x i g v).2.symm)
  have a : w x = 0 := not_ne_iff.mp (h ∘ (r.support_eq x).mp)
  have b : w' x = 0 := not_ne_iff.mp (h ∘ (s.support_eq x).mp)
  exact a.trans b.symm

def Distinct (l : ι → SheetData) := Injective (fun i => (l i).point)

lemma FramesSheets.move [Finite ι] (s : FramesSheets k w)
    (hl : Distinct l) (hk : Distinct k) (e : ∀ i, (l i).positive ↔ (k i).positive) :
    ∃ r : CompactIsotopy spacetime, FramesSheets l (pullFrame spacetime (r.f 1) w) := by
  have dim : 1 < Module.finrank ℝ Rect := by simp [Rect, Module.finrank_prod]
  have op : IsOpen rectangle := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨p, h, f⟩ := AffineGerms.move dim op (isPreconnected_Ioo.prod isPreconnected_Ioo)
    _ _ hl hk (fun _ => SheetData.inside _) (fun _ => SheetData.inside _)
    (fun i => (l i).change (k i)) (fun i => SheetData.change_pos (e i))
  obtain ⟨r, g⟩ := carry h
  have eq (x i) :
      normalCoords (r.f 1 x) = (k i).point ↔ normalCoords x = (l i).point := by
    rw [g, ← (f i).1]
    exact (p.f 1).injective.eq_iff
  refine ⟨r, fun x => (r.localDiffeoAt 1 x).supp_iff.trans
    ((s.support_eq _).trans (exists_congr (eq x))), fun x i hx v => ?_⟩
  let u := derivAt spacetime spacetime (r.f 1) x v
  have du : normalTangent u = (l i).change (k i) (normalTangent v) := by
    have t := congrArg (fun m => derivAt spacetime (vec Rect) m x v)
      (show normalCoords ∘ (r.f 1) = (p.f 1) ∘ normalCoords from funext g)
    rw [(smooth_normalCoords _).d_comp (r.localDiffeoAt 1 x).smoothAt,
      (p.localDiffeoAt 1 (normalCoords x)).smoothAt.d_comp (smooth_normalCoords x),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      d_normalCoords, d_normalCoords, hx, (f i).2.1] at t
    exact t
  obtain ⟨a, b⟩ := s.normal_frame _ i ((eq x i).mpr hx) u
  refine ⟨a.trans ?_, b.trans ?_⟩
  · rw [du]
    change (k i).timeScale * ((l i).timeScale / (k i).timeScale * (normalTangent v).1) = _
    rw [← mul_assoc, mul_div_cancel₀ _ (k i).timeScale_ne]
  · rw [du]
    change (k i).heightScale * ((l i).heightScale / (k i).heightScale * (normalTangent v).2) = _
    rw [← mul_assoc, mul_div_cancel₀ _ (k i).heightScale_ne]

lemma FramesSheets.compact [Finite ι] (r : FramesSheets l w) : IsCompact (TangleCategory.support w) := by
  have e : TangleCategory.support w = ⋃ i, levelTorus (l i).height (l i).time := by
    ext x
    rw [r.support_eq, mem_iUnion]
    exact exists_congr fun i => (l i).hit x
  rw [e]
  exact isCompact_iUnion (fun _ => (counts_levelTorus _ _).1)

abbrev BareEndomorphism (M : Models) (K : BallOperations) :=
  PhasedFilm K (M.empty .bare) (M.empty .bare)

structure RealizesSheets (l : ι → SheetData) (p : BareEndomorphism M K) : Prop where
  balls_nil : p.diagram.list = []
  framesSheets : FramesSheets l p.diagram.w

variable {p q : BareEndomorphism M K}

lemma RealizesSheets.equal_value (s : RealizesSheets l p) (t : RealizesSheets l q)
    (Q : FilmEvaluation K C) :
    Q.eval p = Q.eval q := by
  apply (Q.respectsRelations _ _).reparametrize
  · unfold PhasedDiagram.PhaseEqOnExterior
    rw [compatiblePhase_bare_iff.mp p.compatiblePhase, compatiblePhase_bare_iff.mp
        q.compatiblePhase]
    exact eqOn_refl _ _
  · rw [s.balls_nil, t.balls_nil]; exact .nil
  · rw [s.framesSheets.unique t.framesSheets]
    exact eqOn_refl _ _

lemma RealizesSheets.move [Finite ι] (s : RealizesSheets k p) (Q : FilmEvaluation K C)
    (hl : Distinct l) (hk : Distinct k) (e : ∀ i, (l i).positive ↔ (k i).positive) :
    ∃ q : BareEndomorphism M K, RealizesSheets l q ∧ Q.eval q = Q.eval p := by
  obtain ⟨r, t⟩ := s.framesSheets.move hl hk e
  let w : Frame spacetime := pullFrame spacetime (r.f 1) p.diagram.w
  have cp : IsCompact (TangleCategory.support w) := t.compact
  let helm : CompactMovie M.torus.cylinder .bare := {
    frame := w
    phase := 1
    compatiblePhase := compatiblePhase_bare_iff.mpr rfl
    regular := fun x => (r.localDiffeoAt 1 x).pull (PhasedFilm.nice_plain (p := p) s.balls_nil _)
    compactSupport := ⟨_, cp.image continuous_fst, fun x h d =>
      ⟨not_ne_iff.mp (fun k => h ⟨(x, d), k, rfl⟩), rfl⟩⟩
    emptyNearEnds := by
      obtain ⟨d, hd, h⟩ := cp.exists_forall_le' (time_continuous.min
        (continuous_const (y := (1 : ℝ)) |>.sub time_continuous)).continuousOn
        (fun x _ => lt_min x.2.prop.1 (sub_pos.mpr x.2.prop.2))
      refine ⟨⟨min d (1/2), lt_min hd (by norm_num),
        (min_le_right ..).trans_lt (by norm_num)⟩,fun x t v => ⟨?_,rfl⟩⟩
      by_contra n
      obtain ⟨a, b⟩ := le_min_iff.mp (h (x, t) n)
      exact v.elim ((min_le_left ..).trans a).not_gt ((min_le_left ..).trans b).not_gt
  }
  refine ⟨helm.phasedFilm K, ⟨rfl, t⟩, (Q.respectsRelations _ _).isotopy _ _
    ⟨r.f, r.start, r.smooth, r.support, rfl, ?_, ?_⟩⟩
  · rw [s.balls_nil]
    exact List.Forall₂.nil
  · rw [compatiblePhase_bare_iff.mp p.compatiblePhase]
    exact fun _ _ => rfl

lemma realizesSheets_singleSheet {pos} (s : SingleSheet p pos) :
    ∃ m : SheetData, RealizesSheets (fun _ : Unit => m) p ∧ (m.positive ↔ pos = true) := by
  obtain ⟨l, a, t, f, c, d, cn, dn, v, h⟩ := s
  let m : SheetData := ⟨t, a, c, d, cn, dn⟩
  refine ⟨m, ⟨l, ?_, ?_⟩, v⟩
  · intro x
    erw [f, exists_const]
    exact (m.hit x).symm
  · rintro ⟨⟨z, y⟩, r⟩ _ e
    obtain ⟨rfl, rfl⟩ : r = t ∧ y = a := (m.hit _).mp e
    exact h z

end TorusSheets

open TorusSheets

theorem SingleSheet.equal_value {p q : BareEndomorphism M K} {pos}
    (s : SingleSheet p pos) (t : SingleSheet q pos) (Q : FilmEvaluation K C) :
    Q.eval p = Q.eval q := by
  obtain ⟨m, u, e⟩ := realizesSheets_singleSheet s
  obtain ⟨n, v, f⟩ := realizesSheets_singleSheet t
  obtain ⟨r, w, g⟩ := v.move (l := fun _ => m) Q
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => e.trans f.symm)
  exact (u.equal_value w Q).trans g

def forgetPhase (p : PhasedFilm K (M.empty .lifted) (M.empty .lifted)) : BareEndomorphism M K where
  diagram := p.diagram
  phase := 1
  strip := p.strip
  small := compact_whole _ _
  compatiblePhase := compatiblePhase_bare_iff.mpr rfl
  collar := ⟨quarter, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

namespace TorusSheets

lemma realizesSheets_oppositeSheets {p : PhasedFilm K (M.empty .lifted) (M.empty .lifted)}
    (s : OppositeSheets p) (first : Bool) :
    ∃ l : Bool → SheetData, RealizesSheets l (forgetPhase p) ∧ Distinct l ∧
      ∀ i, (l i).positive ↔ i = first := by
  obtain ⟨u, a, b, h, t, f, c, d, cp, dp, g, k⟩ := s
  let m : SheetData := ⟨t, a, c, d, cp.ne', dp.ne'⟩
  let n : SheetData := ⟨t, b, c, -d, cp.ne', neg_ne_zero.mpr dp.ne'⟩
  have mn : m.point ≠ n.point :=
    fun e => h.ne (Subtype.ext (congrArg Prod.snd e))
  let l (i) := if i = first then m else n
  refine ⟨l, ⟨u, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    change x ∈ TangleCategory.support p.diagram.w ↔ _
    erw [f]
    simp only [SheetData.hit]
    constructor
    · rintro ⟨e,r|r⟩
      · exact ⟨first,by rw [show l first = m by simp [l]]; exact ⟨e,r⟩⟩
      · exact ⟨!first,by rw [show l (!first) = n by simp [l]]; exact ⟨e,r⟩⟩
    · rintro ⟨i, e⟩
      unfold l at e
      split at e
      · exact ⟨e.1, .inl e.2⟩
      · exact ⟨e.1, .inr e.2⟩
  · rintro ⟨⟨z, y⟩, r⟩ i
    rw [SheetData.hit]
    unfold l
    split
    · rintro ⟨hr, hy⟩
      change r = t at hr; change y = a at hy
      subst r; subst y
      exact g z
    · rintro ⟨hr, hy⟩
      change r = t at hr; change y = b at hy
      subst r; subst y
      exact k z
  · intro i j
    cases first <;> cases i <;> cases j <;> simp [l,mn,Ne.symm mn]
  · intro i
    unfold l
    split
    · exact iff_of_true (mul_pos cp dp) (by assumption)
    · exact iff_of_false (n.negative_iff.mpr (mul_neg_of_pos_of_neg cp (neg_neg_of_pos dp)))
        (by assumption)

def half : Bool → OpenUnit → OpenUnit
  | false => lower
  | true => upper

lemma earlier (t) : half false t < Profile.midpoint := by
  change t.val/2 < 1/2
  linarith [t.prop.2]

lemma later (t) : Profile.midpoint < half true t := by
  change 1/2 < (1+t.val)/2
  linarith [t.prop.1]

lemma which {i j : Bool} {t u} (e : half i t = half j u) : i = j := by
  cases i <;> cases j
  · rfl
  · exact ((earlier t).trans (later u)).ne e |>.elim
  · exact ((earlier u).trans (later t)).ne e.symm |>.elim
  · rfl

lemma shift (i) : ∃ c, ∀ t, (half i t).val = c + 1/2*t.val := by
  cases i
  · exact ⟨0, fun t => by change t.val/2 = _; ring⟩
  · exact ⟨1/2, fun t => by change (1+t.val)/2 = _; ring⟩

lemma half_inj (i) : Injective (half i) := by
  obtain ⟨c, g⟩ := shift i
  intro t u e
  have f := congrArg Subtype.val e
  rw [g, g] at f
  exact Subtype.ext (by linarith)

lemma half_positive (i) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation (half i) := by
  obtain ⟨c, g⟩ := shift i
  let f (x : ℝ) := c + 1/2*x
  have p :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation f :=
    Manifold.Orientation.positive_real (by unfold f; fun_prop) (by simp [f])
  apply Manifold.Orientation.positive_pos_val.of_comp_left Subtype.val_injective
  rw [show Subtype.val ∘ half i = f ∘ Subtype.val from funext g]
  exact Manifold.Orientation.positive_pos_val.comp p

def shrink (i : Bool) : spacetime.X → spacetime.X := Prod.map id (half i)

lemma here_shrink (i x) : LocalDiffeoAt spacetime spacetime (shrink i) x :=
  localDiffeoAt_id.prod (show LocalDiffeoAt openUnitInterval openUnitInterval
      (half i) x.2 from (half_positive i).regular x.2)

lemma jet_shrink (i x) (v : ModelSpace spacetime) :
    normalTangent (derivAt spacetime spacetime (shrink i) x v) = (1/2*(normalTangent v).1,
        (normalTangent v).2) := by
  apply Prod.ext
  · obtain ⟨c, g⟩ := shift i
    have h := (affine_jet (f := time ∘ shrink i) (smooth_time x) (1/2) c
      (.of_forall fun y => g y.2)).2 v
    erw [(smooth_time _).d_comp (here_shrink i x).smoothAt,
      ContinuousLinearMap.comp_apply, d_time, d_time] at h
    exact h
  · have h := smoothAt_fst.d_comp (here_shrink i x).smoothAt
    rw [show Prod.fst ∘ shrink i = Prod.fst from rfl, d_fst, d_fst] at h
    have g : (derivAt spacetime spacetime (shrink i) x v).1 = v.1 := DFunLike.congr_fun h.symm v
    have a := congrArg Prod.snd g
    exact a

variable {l : Bool → SheetData} {w : Frame spacetime}

def stack (l : Bool → SheetData) (i : Bool) : SheetData :=
  { l i with
    time := half i (l i).time
    timeScale := 2*(l i).timeScale
    timeScale_ne := mul_ne_zero two_ne_zero (l i).timeScale_ne }

lemma stack_distinct (l) : Distinct (stack l) := by
  intro i j h
  have t : (stack l i).time = (stack l j).time :=
    Subtype.ext (congrArg Prod.fst h)
  exact which t

lemma stack_positive (l i) : (stack l i).positive ↔ (l i).positive := by
  change 0 < 2*(l i).timeScale*(l i).heightScale ↔ 0 < (l i).timeScale*(l i).heightScale
  rw [mul_assoc]
  exact mul_pos_iff_of_pos_left (by norm_num)

lemma stack_hit (l i x) :
    normalCoords (shrink i x) = (stack l i).point ↔ normalCoords x = (l i).point := by
  rw [SheetData.hit, SheetData.hit]
  exact and_congr (half_inj i).eq_iff Iff.rfl

lemma FramesSheets.leg (s : FramesSheets (stack l) w) (i) :
    FramesSheets (fun _ : Unit => l i) (pullFrame spacetime (shrink i) w) := by
  constructor
  · intro x
    rw [(here_shrink i x).supp_iff, s.support_eq, exists_const, ← stack_hit]
    refine ⟨?_, fun h => ⟨i, h⟩⟩
    rintro ⟨j, h⟩
    have t := ((SheetData.hit _ _).mp h).1
    have e : i = j := which t
    subst j; exact h
  intro x _ h v
  obtain ⟨a, b⟩ :=
    s.normal_frame _ i ((stack_hit _ _ _).mpr h) (derivAt spacetime spacetime (shrink i) x v)
  rw [jet_shrink] at a b
  refine ⟨a.trans ?_, b⟩
  change 2*(l i).timeScale * (1/2 * (normalTangent v).1) = _
  ring

lemma FramesSheets.gap (s : FramesSheets (stack l) w) (x) :
    w (x, Profile.midpoint) = 0 := by
  by_contra h
  obtain ⟨i, g⟩ := (s.support_eq (x, Profile.midpoint)).mp h
  have t : Profile.midpoint = half i (l i).time := ((SheetData.hit _ _).mp g).1
  cases i
  · exact (earlier _).ne t.symm
  · exact (later _).ne t

lemma RealizesSheets.stack_join {p : Bool → BareEndomorphism M K} {r : BareEndomorphism M K}
    (s : RealizesSheets (stack l) r) (h : ∀ i, RealizesSheets (fun _ : Unit => l i) (p i)) :
    PhasedFilm.Stacks (p true) (p false) r := by
  refine ⟨⟨(s.framesSheets.leg false).unique (h false).framesSheets,
    (s.framesSheets.leg true).unique (h true).framesSheets, fun x => s.framesSheets.gap x,
    [],[], ?_, ?_, s.balls_nil⟩, ?_, ?_⟩
  · unfold Filling.Sends
    erw [(h true).balls_nil]
    exact List.Forall₂.nil
  · unfold Filling.Sends
    erw [(h false).balls_nil]
    exact List.Forall₂.nil
  · rw [compatiblePhase_bare_iff.mp (p false).compatiblePhase, compatiblePhase_bare_iff.mp r.compatiblePhase]; rfl
  · rw [compatiblePhase_bare_iff.mp (p true).compatiblePhase, compatiblePhase_bare_iff.mp r.compatiblePhase]; rfl

end TorusSheets

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

theorem OppositeSheets.factor {p : PhasedFilm K (M.empty .lifted) (M.empty .lifted)}
    (h : OppositeSheets p) (Q : FilmEvaluation K C) (pos : Bool) :
    Q.eval (forgetPhase p) = Q.eval (bareSheet M K (!pos)) ⋄ Q.eval (bareSheet M K pos) := by
  let sign (i : Bool) := if i then !pos else pos
  let q (i) := bareSheet M K (sign i)
  have s (i) : SingleSheet (q i) (sign i) := singleSheet_bareSheet ..
  choose l t f using fun i => realizesSheets_singleSheet (s i)
  obtain ⟨k, u, d, g⟩ := realizesSheets_oppositeSheets h (!pos)
  have e (i) : (stack l i).positive ↔ (k i).positive := by
    rw [stack_positive, f, g]
    cases pos <;> cases i <;> simp [sign]
  obtain ⟨r, v, a⟩ := u.move Q (stack_distinct l) d e
  exact a.symm.trans (Q.comp _ _ r (v.stack_join t))

end AnnularWords

end

end OAI.Geometry.ExoticSphere
