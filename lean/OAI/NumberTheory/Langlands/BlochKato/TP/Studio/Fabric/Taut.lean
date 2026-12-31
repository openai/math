module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Hom.Monoid

/-!
# A compatible operator on windows of one axis

This will act on caps, but does not involve forming any inverse limits.
Only zero-fee operators needed here. Used for legs, local changes of basis
and decoding modified windows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {e : ℝ →+o D} {K L : Set D} {a b : ℝ}

theorem short_cover (F : Fabric R D) (e : ℝ →+o D) (ha : 0 ≤ a) (h : a ≤ b) :
    F.Covers {e b} {e a} := by
  intro d
  rw [den_singleton _ (map_nonneg e (ha.trans h)),
    den_singleton _ (map_nonneg e ha)]
  exact F.mono (sub_le_sub_left (e.monotone' h) _)

@[ext (iff := false)]
structure Taut (F G : Fabric R D) (e : ℝ →+o D) where
  op (a : ℝ) (ha : 0 ≤ a) : Op F G {e a} 0
  short {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    (op b (ha.trans h)).restrict (G.short_cover e ha h) = op a ha

/-- Restriction of an operator commutes with simultaneous forward
incidences on its source and target, even when these are not a composition
of the elementary moves. Prove it by lifting the input through the base. -/
theorem Op.restrict_naturality {M : Set D} {r d d' t t' : D} (f : Op F G M r)
    (hk : G.Covers M K) (hl : G.Covers M L)
    (h : d + r ≤ t) (h' : d'+r ≤ t') (hs : d ≤ d') (ht : t ≤ t')
    (u : F.To K d L d') (v : G.To K t L t') (x : F.slot K d) :
    v.map.f (((f.restrict hk).map h).f x)
      = ((f.restrict hl).map h').f (u.map.f x) := by
  obtain ⟨x, rfl⟩ := F.rf_surj K d x
  rw [To.map_rf, f.restrict_rf_apply, f.restrict_rf_apply]
  change _ = (hl.map _).f ((f.map h').f
    ((F.up M hs).f ((F.rf M d).f x)))
  rw [f.pre_apply, ← f.post_apply h ht]
  exact ((hk.to t).map_trans v _).trans ((G.to_up _ ht).map_trans (hl.to t') _).symm

namespace Taut

theorem short_restrict (f : Taut F G e) (ha : 0 ≤ a) (h : a ≤ b)
    (hk : G.Covers {e a} K) :
    (f.op b (ha.trans h)).restrict ((G.short_cover e ha h).trans hk) =
      (f.op a ha).restrict hk := by
  rw [← Op.restrict_restrict _ (G.short_cover e ha h) hk, f.short ha h]

theorem naturality (f : Taut F G e) {d t : D} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : G.Covers {e a} K) (hl : G.Covers {e b} L)
    (h : d ≤ t) (u : F.To K d L t) (v : G.To K d L t) (x : F.slot K d) :
    v.map.f ((((f.op a ha).restrict hk).diag d).f x)
      = (((f.op b hb).restrict hl).diag t).f (u.map.f x) := by
  rw [← f.short_restrict ha (le_max_left _ b), ← f.short_restrict hb (le_max_right a _)]
  exact Op.restrict_naturality _ _ _ _ _ h h _ _ _

/-- Also cut by K. -/
abbrev cut (f : Taut F G e) (K : Set D) (a : ℝ) (ha : 0 ≤ a) :
    Op F G (insert (e a) K) 0 :=
  (f.op a ha).cut (Set.singleton_subset_iff.mpr (Set.mem_insert ..))

theorem cut_naturality (f : Taut F G e) {d t : D} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : d ≤ t)
    (u : F.To (insert (e a) K) d (insert (e b) L) t)
    (v : G.To (insert (e a) K) d (insert (e b) L) t) :
    v.map.comp ((f.cut K a ha).diag d) = ((f.cut L b hb).diag t).comp u.map :=
  Hom.ext_apply (f.naturality ha hb _ _ h u v)

def id (F : Fabric R D) (e : ℝ →+o D) : Taut F F e where
  op _ _ := Op.id _ _
  short _ _ := Op.restrict_id _

def comp (g : Taut G H e) (f : Taut F G e) : Taut F H e where
  op a ha := ((g.op a ha).comp (f.op a ha)).pay (add_zero _).le
  short ha h := by
    rw [Op.restrict_pay, Op.restrict_comp _ _ _ (G.short_cover e ha h),
      g.short ha h, f.short ha h]

@[simp] theorem id_cut (F : Fabric R D) (e : ℝ →+o D)
    (K : Set D) (a : ℝ) (ha : 0 ≤ a) :
    (id F e).cut K a ha = Op.id _ _ :=
  Op.restrict_id _

theorem comp_cut (g : Taut G H e) (f : Taut F G e)
    (K : Set D) (a : ℝ) (ha : 0 ≤ a) :
    (g.comp f).cut K a ha =
      ((g.cut K a ha).comp (f.cut K a ha)).pay (add_zero _).le := by
  unfold cut
  rw [← Op.cut_comp]
  exact Op.restrict_pay _ _ _

theorem comp_diag (g : Taut G H e) (f : Taut F G e)
    (K : Set D) (a : ℝ) (ha : 0 ≤ a) (d : D) :
    ((g.comp f).cut K a ha).diag d =
      ((g.cut K a ha).diag d).comp ((f.cut K a ha).diag d) := by
  rw [comp_cut]
  exact Op.comp_map _ _ (add_zero d).le (add_zero d).le

/-- Constructor from diagonal DC maps compatible with increase
and shortening of windows. -/
@[no_expose] def ofDiag (f : ∀ a : ℝ, 0 ≤ a → ∀ d : D, F.slot {e a} d ⟶d G.slot {e a} d)
    (increase : ∀ {a} (ha : 0 ≤ a) {d t} (h : d ≤ t),
      (f a ha t).comp (F.up _ h) = (G.up _ h).comp (f a ha d))
    (shrink : ∀ {a b} (ha : 0 ≤ a) (h : a ≤ b) (d : D),
      (f a ha d).comp ((F.short_cover e ha h).map d) =
        ((G.short_cover e ha h).map d).comp (f b (ha.trans h) d)) :
    Taut F G e := by
  let o (a : ℝ) (ha : 0 ≤ a) : Op F G {e a} 0 := {
    map := fun h => (G.up _ ((add_zero _).ge.trans h)).comp (f a ha _)
    pre := by
      intro _ _ _ h k
      rw [Hom.comp_assoc, increase]
      exact Hom.ext_apply fun _ => G.up_up _ h ((add_zero _).ge.trans k) _
    post := fun h k => Hom.ext_apply fun _ => G.up_up _ ((add_zero _).ge.trans h) k _
  }
  have eqn a ha d : (o a ha).diag d = f a ha d :=
    Hom.ext_apply fun _ => G.up_self _ _ _
  refine ⟨o, fun {a b} ha h => Op.ext_diag fun d => ?_⟩
  rw [eqn]
  ext x
  obtain ⟨x, rfl⟩ := (F.short_cover e ha h).surj d x
  rw [Op.diag, Op.restrict_map_apply]
  rw [← Op.diag, eqn]
  exact congrArg (fun g => Hom.f g x) (shrink ha h d).symm

theorem ofDiag_diag (f : ∀ a : ℝ, 0 ≤ a → ∀ d : D, F.slot {e a} d ⟶d G.slot {e a} d)
    (increase shrink) (a : ℝ) (ha : 0 ≤ a) (d : D) :
    ((ofDiag f increase shrink).op a ha).diag d = f a ha d :=
  Hom.ext_apply fun _ => G.up_self _ _ _

theorem mono_diag (f : Taut F G e) (a : ℝ) (ha : 0 ≤ a)
    {d t : D} (h : d ≤ t) :
    ((f.op a ha).diag t).comp (F.up _ h) = (G.up _ h).comp ((f.op a ha).diag d) := by
  rw [Op.diag, Op.diag, Op.pre, Op.post]

theorem short_diag (f : Taut F G e) (ha : 0 ≤ a) (h : a ≤ b) (d : D) :
    ((f.op a ha).diag d).comp ((F.short_cover e ha h).map d) =
      ((G.short_cover e ha h).map d).comp ((f.op b (ha.trans h)).diag d) := by
  rw [← f.short ha h]
  exact Op.restrict_map _ _ _ _

@[simp] theorem comp_op_diag (g : Taut G H e) (f : Taut F G e)
    (a : ℝ) (ha : 0 ≤ a) (d : D) :
    ((g.comp f).op a ha).diag d =
      ((g.op a ha).diag d).comp ((f.op a ha).diag d) :=
  Op.comp_map _ _ (add_zero d).le (add_zero d).le

private theorem inv_comm {X Y X' Y' : DC R} {f : X ⟶d Y} {g : X' ⟶d Y'}
    (hf : Bijective f.f) (hg : Bijective g.f) {u : X ⟶d X'} {v : Y ⟶d Y'}
    (h : g.comp u = v.comp f) :
    (g.inv hg).comp v = u.comp (f.inv hf) := by
  ext y
  obtain ⟨x, rfl⟩ := hf.surjective y
  simp only [Hom.comp_f, LinearMap.comp_apply, Hom.inv_f_f]
  rw [show v.f (f.f x) = _ from congrArg (fun k => Hom.f k x) h.symm]
  simp

theorem exists_inverse (f : Taut F G e)
    (h : ∀ a ha d, Bijective ((f.op a ha).diag d).f) :
    ∃ g : Taut G F e, g.comp f = id F e ∧ f.comp g = id G e := by
  refine ⟨ofDiag (fun a ha d => ((f.op a ha).diag d).inv (h a ha d))
    (fun {_} ha {_ _} k => inv_comm (h ..) (h ..) (f.mono_diag _ ha k))
    (fun ha k d => inv_comm (h ..) (h ..) (f.short_diag ha k d)), ?_, ?_⟩
  all_goals
    refine Taut.ext ?_
    funext a ha
    apply Op.ext_diag
    intro d
    simp [id, ofDiag_diag]

end Taut

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
