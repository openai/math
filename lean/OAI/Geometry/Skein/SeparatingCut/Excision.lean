import OAI.CategoryTheory.BigradedDG.BarAugmentation
import OAI.CategoryTheory.BigradedDG.OneObject
import OAI.Geometry.Skein.SeparatingCut.BallCompression
import OAI.Geometry.Skein.SeparatingCut.CollarStraightening
import OAI.Geometry.Skein.SeparatingCut.ParallelTori
import OAI.Geometry.Skein.SeparatingCut.PhasedPairing

/-!
Cutting defines an isomorphism from the closed skein module to the coend of the modules on either
side of a separating hypersurface. Compatible maps from phased fillings to a bar give a comparison
on closed classes.
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

lemma Ambient.regularity (S : Ambient) : Regularity S where
  prepare _ _ v :=
    let ⟨_, i, h⟩ := v.transverse
    let u := h.straighten _ (isOpen_Ioo.mem_nhds i)
    ⟨⟨u.endMove, h.cut, Ioo_subset_Icc_self i, u.endMove_isotopicIn, u.ready⟩⟩
  preserves_orientation := positive_step _
  fragment γ _ _ _ _ lt t := fragment γ lt t
  compress := compress

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Evaluating easy fillings -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient} {F : ClosedFilling S} {J K : Band}

/-- Version with two representatives and a transport. -/
theorem Coend.compare {G : ClosedFilling S}
    {c d : Cut S} {h : F.CanCut c.face} {g : G.CanCut d.face} (e : F = G) :
    split F c h = split G d g := by
  cases e; exact split_eq ..

namespace Preparation

def val (p : Preparation F J) : Coend S :=
  Coend.split (F.moved p.motion) p.cut p.collared

private lemma val_eq_off {A} {m : PositiveDiffeomorph S} (p : Preparation F J)
    (e : m.IsotopicIn A) (h : OnOneSide S J.lo J.hi A) :
    p.val = Coend.split ((F.moved p.motion).moved m) p.cut
      (p.collared.moved_off e.within (h.atPoint p.time_mem)) :=
  RelativeFilling.cutAt_off _ e p.collared (h.atPoint p.time_mem)

lemma val_eq_of_disjoint (p : Preparation F J) (q : Preparation F K) (t : J.hi ≤ K.lo) :
    p.val = q.val := by
  have h : OnOneSide S J.lo J.hi (S.gap K.lo K.hi) :=
    Or.inl (fun x v => ⟨t.trans_lt v.1, (S.bounds x).2⟩)
  have u : OnOneSide S K.lo K.hi (S.gap J.lo J.hi) :=
    Or.inr (fun x v => ⟨(S.bounds x).1, v.2.trans_le t⟩)
  have e :=
    PositiveDiffeomorph.commute p.supported.within q.supported.within
      (h.miss.mono_left S.gap_subset_slab)
  rw [p.val_eq_off q.supported h, q.val_eq_off p.supported u]
  exact Coend.compare (by rw [← RelativeFilling.moved_trans, ← RelativeFilling.moved_trans, e])

lemma val_eq (R : Regularity S)
    (j : F.FreeBand J) (p : Preparation F J)
    (k : F.FreeBand K) (q : Preparation F K) :
    p.val = q.val := by
  wlog h : J.lo ≤ K.lo generalizing J K
  · exact (this k q j p (le_of_not_ge h)).symm
  obtain ⟨L, v, e⟩ := (j J.leftMem).leftBand J.left
  obtain ⟨r⟩ := R.prepare F L v
  exact (r.val_eq_of_disjoint p e.le).symm.trans (r.val_eq_of_disjoint q (e.le.trans h))

end Preparation

namespace Regularity

variable (R : Regularity S)
include R

private lemma exists_bandValue (h : F.HasFreeBand) :
    ∃ x : Coend S, ∀ J, F.FreeBand J → ∀ p : Preparation F J, x = p.val := by
  obtain ⟨t, i, v⟩ := h
  obtain ⟨L, g, -⟩ := v.leftBand i
  obtain ⟨p⟩ := R.prepare F L g
  exact ⟨p.val, fun _ j q => Preparation.val_eq R g p j q⟩

/-- Value via any preparation in any free band. -/
def bandValue (F : ClosedFilling S) : Coend S := by
  classical exact if e : F.HasFreeBand then (R.exists_bandValue e).choose else 0

lemma val_eq (j : F.FreeBand J) (p : Preparation F J) :
    R.bandValue F = p.val := by
  unfold bandValue
  rw [dite_eq_left j.hasFreeBand]
  exact (R.exists_bandValue j.hasFreeBand).choose_spec J j p

lemma bandValue_eq_split {c : Cut S} (e : F.CanCut c.face) :
    R.bandValue F = Coend.split F c e := by
  obtain ⟨J, j, a⟩ := e.free.leftBand c.level
  let p : Preparation F J :=
    ⟨PositiveDiffeomorph.refl S, c, a ▸ J.rightMem, PositiveDiffeomorph.isotopicIn_refl, by
      rw [RelativeFilling.moved_refl]; exact e⟩
  rw [R.val_eq j p]
  exact Coend.compare (RelativeFilling.moved_refl F)

lemma bandValue_off {A} {m : PositiveDiffeomorph S} (j : F.FreeBand J)
    (e : m.IsotopicIn A) (h : OnOneSide S J.lo J.hi A) :
    R.bandValue F = R.bandValue (F.moved m) := by
  have k := j.off e.within h
  obtain ⟨p⟩ := R.prepare F J j
  have v :=
    PositiveDiffeomorph.commute p.supported.within e.within (h.miss.mono_left S.gap_subset_slab)
  have t : (F.moved p.motion).moved m = (F.moved m).moved p.motion := by
    rw [← RelativeFilling.moved_trans, ← RelativeFilling.moved_trans, v]
  let q : Preparation (F.moved m) J :=
    ⟨p.motion, p.cut, p.time_mem, p.supported, t ▸ p.collared.moved_off e.within (h.atPoint p.time_mem)⟩
  rw [R.val_eq j p, R.val_eq k q, p.val_eq_off e h]
  exact Coend.compare t

lemma bandValue_upper {l} {m : PositiveDiffeomorph S} (a : l ∈ levels) (e : F.AvoidsSlots l)
    (g : m.IsotopicIn (S.gap l S.hi.time)) :
    R.bandValue F = R.bandValue (F.moved m) := by
  obtain ⟨J, j, rfl⟩ := e.leftBand a
  exact R.bandValue_off j g (Or.inl Subset.rfl)

lemma bandValue_lower {r} {m : PositiveDiffeomorph S} (a : r ∈ levels) (e : F.AvoidsSlots r)
    (g : m.IsotopicIn (S.gap S.lo.time r)) :
    R.bandValue F = R.bandValue (F.moved m) := by
  obtain ⟨J, j, rfl⟩ := e.rightBand a
  exact R.bandValue_off j g (Or.inr Subset.rfl)

end Regularity

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Diffeotopy invariance for easy fillings -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}

namespace SmoothFamily
variable (p : SmoothFamily S)

lemma trans_still (m : PositiveDiffeomorph S) (t) :
    (p.trans (still m)).step t = (p.step t).trans m := rfl

private lemma persists {K : Set S.X} {l : ℝ} (hk : IsCompact K)
    {t : ℝ} (e : ∀ x ∈ K, S.height ((p.step t).f x) ≠ l) :
    ∃ V : Set ℝ, ∃ U, IsOpen V ∧ IsOpen U ∧ t ∈ V ∧ K ⊆ U ∧
      ∀ w ∈ V, ∀ x ∈ U, S.height ((p.step w).f x) ≠ l := by
  have o : IsOpen {z : ℝ × S.X | S.height ((p.step z.1).f z.2) ≠ l} :=
    isOpen_ne_fun (S.height_cont.comp p.smooth.continuous) continuous_const
  obtain ⟨V, U, a, b, c, g, q⟩ := generalized_tube_lemma
    (isCompact_singleton (x := t)) hk o (fun y hy => by
      have f : y.1 = t := hy.1
      simp [f, e y.2 hy.2])
  exact ⟨V, U, a, b, c rfl, g, fun w m x h => @q (w, x) ⟨m, h⟩⟩

lemma free_near {F : ClosedFilling S} {t l : ℝ} (e : (F.moved (p.step t)).AvoidsSlots l) :
    ∀ᶠ w in 𝓝 t, (F.moved (p.step w)).AvoidsSlots l := by
  simp only [RelativeFilling.AvoidsSlots, RelativeFilling.push_slots, push_bodies,
      forall_mem_image] at e ⊢
  obtain ⟨V, _, a, _, b, r, q⟩ := p.persists (bodies_compact _) e
  filter_upwards [a.mem_nhds b] with w hw x hx
  exact q w hw x (r hx)

private lemma avoid_poles (F : ClosedFilling S) (t : ℝ) :
    ∃ l : ℝ, ∃ V : Set ℝ, ∃ U : Set S.X, l ∈ levels ∧
      IsOpen V ∧ IsOpen U ∧ t ∈ V ∧ poles F ⊆ U ∧
      ∀ w ∈ V, ∀ x ∈ U, S.height ((p.step w).f x) ≠ l := by
  have n : ¬ levels ⊆ (fun x => S.height ((p.step t).f x)) '' poles F :=
    fun h => Ioo_infinite (by norm_num : (-1 : ℝ) < 1)
      (((finite_poles F).image _).subset h)
  obtain ⟨l, a, b⟩ := not_subset.mp n
  obtain ⟨V, U, r⟩ := p.persists (l := l) (t := t) (finite_poles F).isCompact
    (fun x hx e => b ⟨x, hx, e⟩)
  exact ⟨l, V, U, a, r⟩

/-- A single open set into which we can compress the ports so that at *every* step the filling
will have some free level. -/
lemma envelope (F : ClosedFilling S) :
    ∃ U, IsOpen U ∧ poles F ⊆ U ∧
      ∀ w ∈ Icc (0 : ℝ) 1,
        ∃ l ∈ levels, ∀ x ∈ U, S.height ((p.step w).f x) ≠ l := by
  choose l V O a b c d g h using p.avoid_poles F
  obtain ⟨t, s⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_finite_subcover V b
    (fun x _ => Set.mem_iUnion.mpr ⟨x, d x⟩)
  use ⋂ i ∈ t, O i
  refine ⟨isOpen_biInter_finset (fun i _ => c i),
    (fun _ hx => Set.mem_iInter₂.mpr fun i _ => g i hx), fun w hw => ?_⟩
  obtain ⟨i, m, n⟩ := Set.mem_iUnion₂.mp (s hw)
  exact ⟨_, a i, fun x hx => h i w n x (Set.mem_iInter₂.mp hx i m)⟩

end SmoothFamily

namespace Regularity
variable (R : Regularity S)
include R

lemma bandValue_locally_constant (p : SmoothFamily S)
    (F : ClosedFilling S) (t : ℝ)
    (e : (F.moved (p.step t)).HasFreeBand) :
    ∀ᶠ w in 𝓝 t,
      R.bandValue (F.moved (p.step w)) = R.bandValue (F.moved (p.step t)) := by
  obtain ⟨l, a, b⟩ := e
  obtain ⟨J, j, rfl⟩ := b.rightBand a
  filter_upwards [p.free_near (j J.rightMem), R.fragment p a J.right J.lt t]
    with w hw g
  obtain ⟨m, n, c, k, h⟩ := g
  rw [R.bandValue_lower J.right hw k, R.bandValue_upper a b c, ← RelativeFilling.moved_trans,
    ← RelativeFilling.moved_trans, h]

lemma bandValue_constant (p : SmoothFamily S) (F : ClosedFilling S)
    (e : ∀ t ∈ Icc (0 : ℝ) 1, (F.moved (p.step t)).HasFreeBand) :
    R.bandValue (F.moved (p.step 0)) = R.bandValue (F.moved (p.step 1)) := by
  have k : IsLocallyConstant (fun t : Icc (0 : ℝ) 1 => R.bandValue (F.moved (p.step t))) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t =>
      continuous_subtype_val.continuousAt.eventually (R.bandValue_locally_constant p F t (e t t.prop))
  exact k.apply_eq_of_preconnectedSpace ⟨0, by simp⟩ ⟨1, by simp⟩

lemma detour (p : SmoothFamily S) (F : ClosedFilling S) :
    ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl S ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (γ.step t).f '' bodies F.slots ⊆ bodies F.slots) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ((F.moved (γ.step 1)).moved (p.step t)).HasFreeBand := by
  obtain ⟨U, u, v, w⟩ := p.envelope F
  obtain ⟨γ, a, b, c⟩ := R.compress F U u v
  refine ⟨γ, a, b, fun t e => ?_⟩
  obtain ⟨l, d, g⟩ := w t e
  use l, d
  rw [RelativeFilling.AvoidsSlots, RelativeFilling.push_slots, push_bodies, forall_mem_image,
    RelativeFilling.push_slots, push_bodies]
  exact fun x h => g x (c h)

theorem bandValue_eq_at_endpoints (p : SmoothFamily S) (F : ClosedFilling S)
    (e : (F.moved (p.step 0)).HasFreeBand) (d : (F.moved (p.step 1)).HasFreeBand) :
    R.bandValue (F.moved (p.step 0)) = R.bandValue (F.moved (p.step 1)) := by
  obtain ⟨γ, a, b, c⟩ := R.detour p F
  have bridge := R.bandValue_constant p (F.moved (γ.step 1)) c
  have leg (m : PositiveDiffeomorph S) (h : (F.moved m).HasFreeBand) :
      R.bandValue (F.moved m) = R.bandValue ((F.moved (γ.step 1)).moved m) := by
    have v :
        ∀ t ∈ Icc (0 : ℝ) 1, (F.moved ((γ.trans (SmoothFamily.still m)).step t)).HasFreeBand := by
      intro t ht
      obtain ⟨l, i, j⟩ := h
      refine ⟨l, i, ?_⟩
      rw [SmoothFamily.trans_still]
      rw [RelativeFilling.moved_trans, RelativeFilling.AvoidsSlots, RelativeFilling.push_slots,
          push_bodies, RelativeFilling.push_slots, push_bodies]
      rw [RelativeFilling.AvoidsSlots, RelativeFilling.push_slots, push_bodies] at j
      exact fun _ hx => j _ ((Set.image_mono (b t ht)) hx)
    simpa only [SmoothFamily.trans_still, RelativeFilling.moved_trans, a,
        RelativeFilling.moved_refl] using
      R.bandValue_constant _ F v
  rw [leg _ e, bridge, ← leg _ d]

lemma bandValue_eq_of_isotopic (F : ClosedFilling S) (m : PositiveDiffeomorph S)
    (t : m.IsotopicIn (S.gap S.lo.time S.hi.time)) (e : F.HasFreeBand)
      (g : (F.moved m).HasFreeBand) :
    R.bandValue F = R.bandValue (F.moved m) := by
  obtain ⟨p, a, b⟩ := R.connect (m := m) t.choose
  simpa only [a, b, RelativeFilling.moved_refl] using R.bandValue_eq_at_endpoints p F
    (a.symm ▸ F.moved_refl.symm ▸ e) (b.symm ▸ g)

lemma exists_freeBand_of_motion (F : ClosedFilling S) :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn (S.gap S.lo.time S.hi.time) ∧
      (F.moved m).HasFreeBand := by
  obtain ⟨γ, a, _, b⟩ := R.detour (SmoothFamily.still (PositiveDiffeomorph.refl S)) F
  refine ⟨γ.step 1, (γ.step 1).isotopicIn_closed (γ.toMotion a), ?_⟩
  simpa [SmoothFamily.still, RelativeFilling.moved_refl] using b 0 (by simp)

lemma exists_collared_of_motion (F : ClosedFilling S) :
    ∃ m : PositiveDiffeomorph S, ∃ c : Cut S,
      m.IsotopicIn (S.gap S.lo.time S.hi.time) ∧ (F.moved m).CanCut c.face := by
  obtain ⟨m, g, l, a, t⟩ := R.exists_freeBand_of_motion F
  obtain ⟨J, j, _⟩ := t.leftBand a
  obtain ⟨p⟩ := R.prepare (F.moved m) J j
  exact ⟨_, p.cut, g.trans (p.supported.mono fun x _ => S.bounds x),
    (RelativeFilling.moved_trans F m p.motion).symm ▸ p.collared⟩

private lemma exists_common_value (F : ClosedFilling S) :
    ∃ x : Coend S, ∀ m : PositiveDiffeomorph S, m.IsotopicIn (S.gap S.lo.time S.hi.time) →
      (F.moved m).HasFreeBand → x = R.bandValue (F.moved m) := by
  obtain ⟨m, t, u⟩ := R.exists_freeBand_of_motion F
  use R.bandValue (F.moved m)
  intro n v w
  have e : (F.moved m).moved (m.symm.trans n) = F.moved n := by
    rw [← RelativeFilling.moved_trans, ← PositiveDiffeomorph.trans_assoc,
        PositiveDiffeomorph.trans_symm, PositiveDiffeomorph.refl_trans]
  exact (R.bandValue_eq_of_isotopic _ _ (t.symm.trans v) u (e.symm ▸ w)).trans (congrArg _ e)

/-- Evaluate on any representative. -/
def evaluate (F : ClosedFilling S) := (R.exists_common_value F).choose

lemma evaluate_move (F : ClosedFilling S) (m : PositiveDiffeomorph S)
    (t : m.IsotopicIn (S.gap S.lo.time S.hi.time)) :
    R.evaluate F = R.evaluate (F.moved m) := by
  obtain ⟨n, v, w⟩ := R.exists_freeBand_of_motion (F.moved m)
  have h := (R.exists_common_value _).choose_spec n v w
  rw [← RelativeFilling.moved_trans] at w
  exact ((R.exists_common_value F).choose_spec (m.trans n) (t.trans v) w).trans
    ((congrArg R.bandValue (RelativeFilling.moved_trans F m n)).trans h.symm)

lemma evaluate_ready {F : ClosedFilling S} {c : Cut S} (h : F.CanCut c.face) :
    R.evaluate F = Coend.split F c h := by
  have q : F.HasFreeBand := ⟨_, c.level, h.free⟩
  exact ((R.exists_common_value F).choose_spec (PositiveDiffeomorph.refl S)
      PositiveDiffeomorph.isotopicIn_refl
    (F.moved_refl.symm ▸ q)).trans
    ((congrArg R.bandValue F.moved_refl).trans (R.bandValue_eq_split h))

lemma evaluate_via {F : ClosedFilling S}
    {m : PositiveDiffeomorph S} {c : Cut S}
    (t : m.IsotopicIn (S.gap S.lo.time S.hi.time)) (h : (F.moved m).CanCut c.face) :
    R.evaluate F = Coend.split (F.moved m) c h :=
  (R.evaluate_move F m t).trans (R.evaluate_ready h)

end Regularity

end

end OAI.Geometry.Skein.SeparatingCut

/-!
## The conditional excision isomorphism

Closed-slab fillings → ordinary coend, **on quotients**.
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace Regularity
variable {S : Ambient} (R : Regularity S)

/-- Descends to the quotient. -/
theorem respects : RelativeFilling.Respects R.evaluate where
  move := R.evaluate_move
  linear {c d F G K} h := by
    obtain ⟨m, w, t, p⟩ := R.exists_collared_of_motion F
    let v := h.push m m.supportedIn_closed
    rw [R.evaluate_via t p, R.evaluate_via t (v.canCut_left p), R.evaluate_via t (v.canCut_right p)]
    exact RelativeFilling.cutAt_linear (Coend.pair w) v p
  swap {F G} h := by
    obtain ⟨m, w, t, p⟩ := R.exists_collared_of_motion F
    let v := h.push m m.supportedIn_closed
    rw [R.evaluate_via t p, R.evaluate_via t (v.ready p)]
    exact RelativeFilling.cutAt_swap (Coend.pair w) v p
  reparam {F G} h := by
    obtain ⟨m, w, t, p⟩ := R.exists_collared_of_motion F
    have v := h.push m m.supportedIn_closed
    rw [R.evaluate_via t p, R.evaluate_via t (v.ready p)]
    exact RelativeFilling.cutAt_reparam (Coend.pair w) v p
  plug {F G} h := by
    obtain ⟨m, w, t, p⟩ := R.exists_collared_of_motion F
    let v := h.push m m.supportedIn_closed
    rw [R.evaluate_via t p, R.evaluate_via t (v.ready p)]
    exact RelativeFilling.cutAt_plug (Coend.pair w) v p

def cutMap : RelativeModule S.lo S.hi →ₗ[ℂ] Coend S :=
  RelativeModule.lift R.respects

@[simp] lemma cutMap_class (F : ClosedFilling S) : R.cutMap F.cls = R.evaluate F :=
  RelativeModule.lift_cls R.respects F

lemma attach_cutMap :
    (Coend.attach S).comp R.cutMap = LinearMap.id := by
  apply RelativeModule.linear_ext
  intro F
  obtain ⟨m, w, t, p⟩ := R.exists_collared_of_motion F
  rw [LinearMap.comp_apply, R.cutMap_class, R.evaluate_via t p, Coend.attach_split]
  exact (F.cls_move m t).symm

@[simp] lemma cutMap_glue {w : Cut S} (z : UpperModule w) (k : LowerModule w) :
    R.cutMap (glueRelative z k) = Coend.pair w z k := by
  induction z using RelativeModule.induction with
  | z => simp
  | add _ _ i j => simp [i,j]
  | smul _ _ i => simp [i]
  | gen F =>
    induction k using RelativeModule.induction with
    | z => simp
    | add _ _ i j => simp [i,j]
    | smul _ _ i => simp [i]
    | gen G =>
      rw [glueRelative_class, cutMap_class, R.evaluate_ready (c := w) (F.glue_ready G),
          Coend.split_glue]

lemma cutMap_attach :
    R.cutMap.comp (Coend.attach S) = LinearMap.id :=
  Coend.linear_ext (by
    intro w z k; rw [LinearMap.comp_apply, Coend.attach, Coend.lift_pair]
    exact R.cutMap_glue z k)

/-- Glue and split are inverse. -/
def cutEquiv : RelativeModule S.lo S.hi ≃ₗ[ℂ] Coend S :=
  LinearEquiv.ofLinearMap R.cutMap (Coend.attach S) R.cutMap_attach R.attach_cutMap

end Regularity

end

end OAI.Geometry.Skein.SeparatingCut

/-!
## Ordinary excision for the ordinary filling quotient

No lift, no localization, just (zero-internal-differential) ordinary cylinders and caps and
their ordinary coend over the actual cut links and levels. Chain and grading enhancements
are separate.
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open BarStart
variable {S : Ambient} {F : ClosedFilling S}

/-- Value on a representative. -/
def ordinarySplit (T : IndexedFilling S) : Coend S :=
  S.regularity.evaluate (record T)

def excision (S : Ambient) : LasagnaModule.ModuleOf S.orientation S.ballData ≃ₗ[ℂ] Coend S :=
  (ordinaryEquiv S).trans S.regularity.cutEquiv

lemma excision_mk (T : IndexedFilling S) :
    excision S (LasagnaModule.mk T) = ordinarySplit T := by
  rw [excision, LinearEquiv.trans_apply, ordinaryEquiv_mk]
  exact S.regularity.cutMap_class _

/-- Inverse excision, evaluated on any pair of relative classes. -/
theorem fill_pair (c : Cut S) (z : UpperModule c) (k : LowerModule c) :
    (excision S).symm (Coend.pair c z k) =
      (ordinaryEquiv S).symm (glueRelative z k) := by
  apply (excision S).injective
  rw [LinearEquiv.apply_symm_apply, excision, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact (S.regularity.cutMap_glue _ _).symm

def descendPairing {W : Type*} [AddCommGroup W] [Module ℂ W] (u : Balanced S W) :
    LasagnaModule.ModuleOf S.orientation S.ballData →ₗ[ℂ] W :=
  (Coend.lift u).comp (excision S).toLinearMap

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Generic consequences for the map made by balancing -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
         {S : Ambient} (r : Balanced S W)
open OAI.Algebra.BigradedComplex

def evalPairing (T : IndexedFilling S) :=
  Coend.lift r (ordinarySplit T)

lemma respects_pairing : LasagnaModule.RespectsRelations (evalPairing r) := by
  let u := (descendPairing r).comp (ordinaryEquiv S).symm.toLinearMap
  rw [show evalPairing r = (fun T => u (readClass T)) from ?_]
  · exact read_respects_linear _
  funext T
  rw [evalPairing, ← excision_mk]
  change descendPairing r (LasagnaModule.mk T) = descendPairing r ((ordinaryEquiv S).symm _)
  rw [readClass, toOrdinary_class, toOrdinary_record]

lemma descendPairing_eq :
    descendPairing r = LasagnaModule.descend (evalPairing r) (respects_pairing r) :=
  LasagnaModule.eq_on_mk (fun T => by
    rw [LasagnaModule.descend_mk]
    exact congrArg (Coend.lift r) (excision_mk T))

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Closed comparison with lifts -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open OAI.CategoryTheory.BigradedDG

/-- Seam and cylinder/cap comparison inputs. -/
structure BarComparison (S : Ambient) (M : BarData) where
  objectOfPhase {m : Cut S} : PhasedBoundary m.face → M.Obj
  mapUpper {m} (l : PhasedBoundary (Cut.face m)) : PhasedModule l (PhasedBoundary.high S) →ₗ[ℂ]
    (M.RightComplex (objectOfPhase l)).coh
  mapLower {m} (l : PhasedBoundary (Cut.face m)) : PhasedModule (PhasedBoundary.low S) l →ₗ[ℂ]
    (M.LeftComplex (objectOfPhase l)).coh
  mapCylinder {m n} (l : PhasedBoundary (Cut.face m)) (i : PhasedBoundary (Cut.face n)) :
    PhasedModule l i →ₗ[ℂ] (M.HomComplex (objectOfPhase l) (objectOfPhase i)).coh
  right_natural {m n : Cut S} (l : PhasedBoundary m.face) (i : PhasedBoundary n.face) a c :
    mapUpper l (gluePhased a c) =
      (M.R.act (objectOfPhase l) (objectOfPhase i)).H.e (mapUpper i a) (mapCylinder l i c)
  left_natural {m n : Cut S} (l : PhasedBoundary m.face) (i : PhasedBoundary n.face) c b :
    mapLower i (gluePhased c b) =
      (M.L.act (objectOfPhase l) (objectOfPhase i)).H.e (mapCylinder l i c) (mapLower l b)

namespace BarComparison
variable {S : Ambient} {M : BarData} (d : BarComparison S M)
variable {m n : Cut S} {l : PhasedBoundary m.face} {i : PhasedBoundary n.face}
variable {F : PhasedClosedFilling S}

/-- Place at length zero. -/
def paired (l : PhasedBoundary m.face) :=
  ((((M.paired (d.objectOfPhase l)).e.flip.comp (d.mapLower l)).flip).comp (d.mapUpper l))

lemma paired_apply (l : PhasedBoundary m.face) u v :
    d.paired l u v = (M.paired (d.objectOfPhase l)).e (d.mapUpper l u) (d.mapLower l v) := rfl

def phasedPairing : PhasedPairing S M.target where
  pair := d.paired
  balanced j a _ _ _ := by rw [paired_apply,paired_apply,d.right_natural j a,d.left_natural j a,M.balance]

variable (p : PhaseLiftability S)

def ordinaryPairing : Balanced S M.target := d.phasedPairing.toOrdinary p

lemma ordinaryPairing_apply (z : PhasedFilling l (PhasedBoundary.high S))
    (k : PhasedFilling (PhasedBoundary.low S) l) :
    (d.ordinaryPairing p).pair m z.rep.cls k.rep.cls = d.paired l z.cls k.cls :=
  d.phasedPairing.pair_balance p z k

/-- Representative evaluation, implicitly makes choices (see lemmas below). -/
def evaluate : IndexedFilling S → M.target := evalPairing (d.ordinaryPairing p)

lemma respects : LasagnaModule.RespectsRelations (d.evaluate p) := respects_pairing _

/-- Closed comparison with lifts. -/
def compare : LasagnaModule.ModuleOf S.orientation S.ballData →ₗ[ℂ] M.target :=
  LasagnaModule.descend _ (d.respects p)

end BarComparison

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Slot cylinder mark and value on one pair -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open OAI.CategoryTheory.BigradedDG
variable {S : Ambient}

def emptyFilling (S : Ambient) : IndexedFilling S :=
  { count := 0
    link := Diagram.vacuumLinks
    degree := 0
    diagram := Diagram.empty S.orientation _
    labels := Diagram.vacuumVal _ }

lemma vacuum_mk (S : Ambient) :
    Diagram.vacuum S.orientation S.ballData = LasagnaModule.mk (emptyFilling S) := rfl

lemma emptyFilling_eq :
    record (emptyFilling S) =
      (vacuum (a := S.lo) (b := S.hi) rfl rfl (by simp)).rep := by
  refine RelativeFilling.ext ?_ rfl
  erw [vacuum_slots]

namespace BarComparison
variable {M : BarData} (d : BarComparison S M)

lemma compare_glue {m : Cut S} (t : PhasedBoundary m.face)
    (p : PhaseLiftability S)
    (u : PhasedFilling t (PhasedBoundary.high S)) (v : PhasedFilling (PhasedBoundary.low S) t)
    {F : IndexedFilling S} (h : record F = (u.glue v).rep) :
    d.compare p (LasagnaModule.mk F) = (M.paired (d.objectOfPhase t)).e (d.mapUpper t u.cls)
      (d.mapLower t v.cls) := by
  have i : (excision S) (LasagnaModule.mk F) = Coend.pair m u.rep.cls v.rep.cls := by
    apply (excision S).symm.injective
    rw [fill_pair, LinearEquiv.symm_apply_apply]
    apply (ordinaryEquiv S).injective
    rw [LinearEquiv.apply_symm_apply, ordinaryEquiv_mk, glueRelative_class]
    exact congrArg RelativeFilling.cls h
  rw [show d.compare p = descendPairing (d.ordinaryPairing p) from (descendPairing_eq _).symm,
    descendPairing, LinearMap.comp_apply, LinearEquiv.coe_coe, i, Coend.lift_pair, d.ordinaryPairing_apply]
  rfl

variable (J : Band)

abbrev sourceObject := d.objectOfPhase (J.α S)

abbrev targetObject := d.objectOfPhase (J.β S)

abbrev EndCohomology := (M.D.homComplex (d.targetObject J) (d.targetObject J)).coh

abbrev cylinderClass (a : PhasedFilling (J.α S) (J.β S)) :
    (M.D.homComplex (d.sourceObject J) (d.targetObject J)).coh :=
  d.mapCylinder (J.α S) (J.β S) a.cls

/-- Initial mark data over the empty lifted link. -/
def insertionData (s : d.EndCohomology J) : M.InsertionData Unit where
  obj := d.targetObject J
  right := d.mapUpper (J.β S) (J.above S).cls
  left := d.mapLower (J.β S) (J.fromBottom S).cls
  operation _ := s

variable (p : PhaseLiftability S) (s : d.EndCohomology J)

lemma compare_vacuum : d.compare p (Diagram.vacuum S.orientation S.ballData) =
    (d.insertionData J s).pairInserted [] := by
  rw [vacuum_mk, d.compare_glue (J.β S) p (J.above S) (J.fromBottom S)]
  · rfl
  rw [emptyFilling_eq]
  have v := vacuum_join (a := S.lo) (b := (J.late S).face) rfl rfl (J.late S).lo_lt
    rfl (J.late S).lt_hi
  exact congrArg PhasedFilling.rep v.symm

lemma push_insertionData :
    (M.L.act _ _).H.e (d.cylinderClass J (J.betweenVacuum S)) (d.mapLower (J.α S) (J.below S).cls) =
    (d.insertionData J s).left := by
  change (M.L.act (d.objectOfPhase _) (d.objectOfPhase _)).H.e (d.mapCylinder _ _ _) _ = _
  rw [← d.left_natural, gluePhased_cls, J.glue_betweenVacuum]
  rfl

/-- Compatibility of the slot mark over the two levels and the single-level mark. -/
def FactorsThroughInsertion (a : PhasedFilling (J.α S) (J.β S)) : Prop :=
  d.cylinderClass J a = (M.D.comp (d.sourceObject J) (d.targetObject J) (d.targetObject J)).H.e s
    (d.cylinderClass J (J.betweenVacuum S))

end BarComparison

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

open OAI.Topology.LocalSections Phases
variable {S : Ambient}

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
variable {m n : Cut S} {l : PhasedBoundary m.face} {i : PhasedBoundary n.face}
variable {Z : RelativeFilling n.face S.hi} {C : RelativeFilling m.face n.face}
  {K : RelativeFilling S.lo m.face}
variable {F : ClosedFilling S}

/-! Existence results for a *single* picture needing only phaseability of that picture. -/

def HasExteriorLogs (S : Ambient) : Prop := ∀ F : ClosedFilling S, HasCircleLogs F.puncturedSlab

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped _root_.Topology ContDiff _root_.Manifold
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Phases OAI.Topology.LocalSections
variable {S : Ambient}

namespace PuncturedDisk

open Classical in
private lemma continuousOn_union {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {A B : Set X} (ha : IsClosed A) (hb : IsClosed B)
    (p : ContinuousOn f A) (q : ContinuousOn f B) : ContinuousOn f (A ∪ B) :=
  fun x _ => (if h : x ∈ A then p x h else continuousWithinAt_of_not_mem ha h).union
    (if h : x ∈ B then q x h else continuousWithinAt_of_not_mem hb h)

lemma logs_union {A B : Set S.X} (j : HasCircleLogs (A ∪ B))
    (i : Extends (A ∩ B) Circle) (a : IsClosed A) (b : IsClosed B) : HasCircleLogs A := by
  classical
  intro f w
  obtain ⟨r, c, e⟩ := i f (w.mono inter_subset_left)
  let g := A.piecewise f r
  have h : EqOn g f A := Set.piecewise_eqOn A ..
  have k : EqOn g r B := by
    intro x u; by_cases t : x ∈ A
    · exact (h t).trans (e (show x ∈ _ from ⟨t, u⟩))
    exact piecewise_eq_of_notMem _ _ _ t
  obtain ⟨y, d, p⟩ := j g (continuousOn_union a b (w.congr h) (c.continuousOn.congr k))
  exact ⟨y, d.mono subset_union_left, h.symm.trans (p.mono subset_union_left)⟩

theorem logs_of_complement (u : Phases.HasCircleLogs (univ : Set S.X)) (l : List (Slot S))
    (h : l.Pairwise Slot.Apart) : Phases.HasCircleLogs (holes l)ᶜ := by

  classical
  induction l with
  | nil => simpa
  | cons t l ih =>
    obtain ⟨d, e⟩ := List.pairwise_cons.mp h
    have a : t.port.body ⊆ (holes l)ᶜ := by
      intro x b k
      obtain ⟨s, g, v⟩ := (mem_holes l).mp k
      exact Set.disjoint_left.mp (d s g) b (s.port.inside_sub v)
    refine logs_union (B := t.port.body) ?_ ?_ (holes_open _).isClosed_compl t.port.body_closed
    · rw [holes_cons, compl_union, show (t.port.insideᶜ ∩ (holes l)ᶜ ∪ t.port.body)
          = (holes l)ᶜ from ?_]
      · exact ih e
      exact Subset.antisymm (union_subset inter_subset_right a) (fun x y =>
        if z : x ∈ t.port.inside then Or.inr (t.port.inside_sub z) else Or.inl ⟨z, y⟩)
    · rw [show ((holes (t::l))ᶜ ∩ t.port.body) = t.port.boundary from ?_]
      · exact cut_extension t.port
      ext x
      rw [holes_cons, compl_union]; constructor
      · intro k; have g := k.2; rw [t.port.body_eq] at g; exact g.resolve_left k.1.1
      exact fun z => ⟨⟨fun k => Set.disjoint_left.mp t.port.inside_disj_boundary k z,
        a (t.port.boundary_sub z)⟩, t.port.boundary_sub z⟩

end PuncturedDisk

end

end OAI.Geometry.Skein.SeparatingCut
