module
public import OAI.NumberTheory.BSD.C03.Place.Cylinder
public import OAI.NumberTheory.BSD.C03.LocalStage
import OAI.NumberTheory.BSD.C03.Strong.Sat

/-!
# Extended specialization by density

When good cuts are dense, extended specialization, if it exists, is
determined by completion from the good cuts. With completeness of
torsion intervals it indeed exists (`BarePlace.toPlace`); the rectangle rule
follows from `sp_rect`.

On the way we prove automatic compatibility with arithmetic functors scaling
degrees and ranks, given a bare place link and density *at source*.
Applying this compatibility argument to amplification supplies the cylinder
axiom.

We work with local metric spaces via `RL` of `LocalStage`.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.AC
variable {A A' : AC}
namespace BarePlace

/-- At fixed duration and bundle, characterizes completed specialization in
the dense case. -/
structure Completed (v : A.BarePlace) (t : ℝ) (B : A.Bundle) (f : B.Cut → (v.RL t B).Cut) :
    Prop where
  cont : Continuous f
  eq {X} (hx : B.Good X) : f X = v.wrapR t B (v.sp t B X)

namespace Completed

variable {v : A.BarePlace} {s t : ℝ} {B D : A.Bundle}
  {f : B.Cut → (v.RL t B).Cut}

private theorem gap_bound (v : A.BarePlace) (t : ℝ) {X Y : B.Cut}
    (hx : B.Good X) (hy : B.Good Y) :
    gap (v.wrapR t B (v.sp t B X)) (v.wrapR t B (v.sp t B Y)) ≤ max t 0 * gap X Y := by
  rw [gap_eq, gap_eq, mul_sub, len_wrapR, v.ord_len_sp t hx]
  apply sub_le_sub_left
  rw [← v.ord_len_sp t (hx.inf hy), ← v.len_wrapR]
  exact len_mono (le_inf ((v.wrapR t B).monotone (v.sp_mono t hx inf_le_left))
    ((v.wrapR t B).monotone (v.sp_mono t hy inf_le_right)))

theorem exists_completed [A.Dense] (v : A.BarePlace) [v.L.Full] (t : ℝ) (B : A.Bundle) :
    ∃ f, v.Completed t B f := by
  let g : {X // B.Good X} → _ := fun X => v.wrapR t B (v.sp t B X.1)
  have hg : LipschitzWith t.toNNReal g := by
    refine LipschitzWith.of_dist_le_mul fun X Y => ?_
    change d1 _ _ ≤ max t 0 * d1 X.val Y.val
    rw [d1_eq, d1_eq, mul_add]
    exact add_le_add (gap_bound v t X.2 Y.2) (gap_bound v t Y.2 X.2)
  have hd := Dense.dense B
  exact ⟨hd.extend g, (hd.uniformContinuous_extend hg.uniformContinuous).continuous,
    fun h => hd.extend_eq hg.continuous ⟨_, h⟩⟩

variable [A.Dense]

theorem unique {g : B.Cut → (v.RL t B).Cut}
    (hf : v.Completed t B f) (hg : v.Completed t B g) : f = g := by
  funext X
  exact (Dense.dense B).induction (fun _ h => (hf.eq h).trans (hg.eq h).symm)
    (isClosed_eq hf.cont hg.cont) X

section
variable [v.L.Full]

private theorem len_eq (hf : v.Completed t B f) (X) :
    len (f X) = max t 0 * len X :=
  (Dense.dense B).induction
    (fun _ h => by rw [hf.eq h, len_wrapR, v.ord_len_sp t h])
    (isClosed_eq (continuous_len.comp hf.cont) (continuous_const.mul continuous_len)) X

private theorem monotone' (hf : v.Completed t B f) (p : B.Cut × B.Cut) :
    f (p.1 ⊓ p.2) ≤ f p.2 :=
  ((Dense.dense B).prod (Dense.dense B)).induction
    (fun _ h => by
      rw [hf.eq (Bundle.Good.inf h.1 h.2), hf.eq h.2]
      exact (v.wrapR t B).monotone (v.sp_mono t h.2 inf_le_right))
    (isClosed_le (hf.cont.comp (continuous_fst.inf continuous_snd))
      (hf.cont.comp continuous_snd)) p

private theorem monotone (hf : v.Completed t B f) : Monotone f :=
  fun {X Y} h => by
    rw [← inf_eq_left.mpr h]
    exact hf.monotone' (X, Y)

private theorem map_le {g : D.Cut → (v.RL t D).Cut}
    (hf : v.Completed t B f) (hg : v.Completed t D g) (q : B ⟶ᵦ D) (X) :
    ((v.redL t).map q.obj).map (f X) ≤ g (q.fiber.map X) := by
  induction X using (Dense.dense B).induction with
  | mem X h =>
    rw [hf.eq h, hg.eq (Bundle.Good.map h q)]
    exact v.map_sp t q h
  | isClosed =>
    exact isClosed_le (((v.redL t).map q.obj).continuous_map.comp hf.cont)
      (hg.cont.comp q.fiber.continuous_map)

private theorem shorter_eq {g : B.Cut → (v.RL s B).Cut}
    (hf : v.Completed t B f) (hg : v.Completed s B g) (hst : s ≤ t) (X) :
    (v.shorterL hst B.obj).map (f X) = g X := by
  induction X using (Dense.dense B).induction with
  | mem X h => rw [hf.eq h, hg.eq h, map_shorterL_wrapR, shorter_sp]
  | isClosed =>
    exact isClosed_eq ((v.shorterL hst B.obj).continuous_map.comp hf.cont) hg.cont

end

/-! ### Compatibility across a functor -/

omit [A.Dense] in
private theorem continuous_scaling {C E : Stage} [C.Strict] [E.Strict]
    {X : C.Obj} {Y : E.Obj} {g : X.Cut → Y.Cut} (c : ℝ)
    (hi : ∀ U V, g (U ⊓ V) = g U ⊓ g V)
    (hl : ∀ U, len (g U) = c * len U) :
    Continuous g := by
  suffices LipschitzWith c.toNNReal g from this.continuous
  refine LipschitzWith.of_dist_le_mul fun U V => ?_
  calc
    _ = c * dist U V := by
      change d1 _ _ = c * d1 _ _
      simp only [d1_eq, gap_eq, ← hi, hl, mul_add, mul_sub]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg

section
variable {F : Map A A'} {w : A'.BarePlace} {B' : A'.Bundle}

omit [A.Dense] in
private theorem continuous_fiber [F.G.Scaling] (l : F.Link B B') :
    Continuous l.fiber.cut :=
  let ⟨_, h⟩ := F.G.exists_scales
  continuous_scaling _ l.fiber.cut_inf (l.fiber.len_cut_of_scales h)

omit [A.Dense] in
private theorem continuous_red {c d} (hd : F.Degree c d)
    (m : F.C.Link (v.R t B) (w.R t B')) (hn : w.n = v.n) :
    Continuous (fun U => w.wrapR t B' (m.cut ((v.wrapR t B).symm U))) := by
  refine continuous_scaling c (fun U V => ?_) (fun U => ?_)
  · rw [map_inf, m.cut_inf, map_inf]
  · obtain ⟨X, rfl⟩ := (v.wrapR t B).surjective U
    rw [OrderIso.symm_apply_apply, len_wrapR, len_wrapR, ord_len, ord_len, hn,
      hd.dlen m (m.rel_cut X), v.len_red, mul_zero, add_zero, mul_div_assoc]

theorem link [F.G.Scaling] {c d} (hd : F.Degree c d) (h : F.BarePlaceLink v w)
    (l : F.Link B B') {g : B'.Cut → (w.RL t B').Cut}
    (hf : v.Completed t B f) (hg : w.Completed t B' g) (X) :
    (l.red h t).relCut ((v.wrapR t B).symm (f X))
      ((w.wrapR t B').symm (g (l.fiber.cut X))) := by
  apply (w.wrapR t B').injective
  rw [OrderIso.apply_symm_apply]
  induction X using (Dense.dense B).induction with
  | mem X hx =>
    rw [hf.eq hx, hg.eq (l.good hx), OrderIso.symm_apply_apply]
    exact congrArg _ (h.sp t l hx (l.fiber.rel_cut X)).eq
  | isClosed =>
    exact isClosed_eq ((continuous_red hd (l.red h t) h.n_eq).comp hf.cont)
      (hg.cont.comp (continuous_fiber l))

end

section
variable [A.Tensor] [v.IsMonoidal]

private theorem cyl_eq {g : (B ⊗ᵦ D).Cut → (v.RL t (B ⊗ᵦ D)).Cut}
    (hf : v.Completed t B f) (hg : v.Completed t (B ⊗ᵦ D) g) (X) :
    (v.wrapR t _).symm (g (D.fiber.tensRight.cut X)) =
      v.cyl t B D ((v.wrapR t _).symm (f X)) := by
  have := D.tensRight_scales.scaling
  have r := link D.tensRight_degree (v.barePlaceLink_tensRight D)
    (D.tensRightLink B) hf hg X
  have e : (D.tensRightLink B).fiber.cut X = D.fiber.tensRight.cut X := AddFun.root_cut _ _
  rw [← e]
  exact r.eq.symm.trans (v.rel_cyl t B D _).eq

private theorem rect_eq [v.L.Full] {g : (B ⊗ᵦ D).Cut → (v.RL t (B ⊗ᵦ D)).Cut}
    (hg : v.Completed t (B ⊗ᵦ D) g) (p : B.Cut × D.Cut) :
    g (D.fiber.tensRight.cut p.1 ⊓ B.fiber.tensLeft.cut p.2) =
      g (D.fiber.tensRight.cut p.1) ⊓ g (B.fiber.tensLeft.cut p.2) := by
  induction p using ((Dense.dense B).prod (Dense.dense D)).induction with
  | mem p h =>
    have hx := good_fiber_cyl B D h.1
    have hy := good_fiber_cyl' B D h.2
    rw [hg.eq (hx.inf hy), hg.eq hx, hg.eq hy, v.sp_rect t B D h.1 h.2, map_inf]
  | isClosed =>
    have cl : Continuous (D.fiber.tensRight.cut (X := B.fiber)) :=
      continuous_scaling _ (AddFun.cut_inf _) (D.fiber.scales_tensRight.len_cut)
    have cr : Continuous (B.fiber.tensLeft.cut (X := D.fiber)) :=
      continuous_scaling _ (AddFun.cut_inf _) (B.fiber.scales_tensLeft.len_cut)
    exact isClosed_eq
      (hg.cont.comp ((cl.comp continuous_fst).inf (cr.comp continuous_snd)))
      ((hg.cont.comp (cl.comp continuous_fst)).inf (hg.cont.comp (cr.comp continuous_snd)))

end

end Completed

section
variable [A.Tensor] [A.Dense] (v : A.BarePlace) [v.IsMonoidal] [v.L.Full]

theorem nonempty_spec : Nonempty v.Spec := by
  choose f hf using Completed.exists_completed v
  refine ⟨{
    mono := inferInstance
    spec t B X := (v.wrapR t B).symm (f t B X)
    dlen t B X := ?_
    map_le t B D X Y q h := ?_
    shorter h B X := ?_
    cyl t B D X := (hf t B).cyl_eq (hf t (B ⊗ᵦ D)) X
    rect t B D X Y := ?_
  }⟩
  · have e : len (v.wrapR t B ((v.wrapR t B).symm (f t B X))) = max t 0 * len X := by
      rw [OrderIso.apply_symm_apply]
      exact (hf t B).len_eq X
    rwa [len_wrapR, ord_len, div_eq_iff v.n_pos.ne', mul_comm _ v.n, ← mul_assoc] at e
  · exact ((hf t B).map_le (hf t D) q X).trans ((hf t D).monotone h)
  · exact congrArg (v.wrapR _ B).symm ((hf _ B).shorter_eq (hf _ B) h X)
  · rw [← map_inf]
    exact congrArg _ ((hf t (B ⊗ᵦ D)).rect_eq (X, Y))

/-- Extend a monoidal bare place to a place, by completion.
In particular applies with `[A.TorsionComplete]`. -/
@[expose, implicit_reducible] def toPlace : A.Place :=
  ⟨v, Classical.choice v.nonempty_spec⟩

@[simp] theorem toBarePlace_toPlace : v.toPlace.toBarePlace = v := rfl

end

end BarePlace

variable [A.Tensor] [A'.Tensor]

theorem Place.completed (v : A.Place) (t : ℝ) (B : A.Bundle) :
    v.Completed t B (v.specL t B) :=
  ⟨v.continuous_specL t B, fun h => congrArg _ (v.spec_eq_sp t h)⟩

section
variable [A.Dense]

instance (v : A.BarePlace) : Subsingleton v.Spec where
  allEq a b := by
    have e : a.spec = b.spec := by
      funext t B X
      apply (v.wrapR t B).injective
      exact congrFun ((Place.completed ⟨v, a⟩ t B).unique (Place.completed ⟨v, b⟩ t B)) X
    cases a; cases b; cases e; rfl

theorem Place.eq_of_bare {v w : A.Place} (h : v.toBarePlace = w.toBarePlace) : v = w := by
  cases v; cases w; cases h
  exact congrArg (Place.mk _) (Subsingleton.elim ..)

theorem Map.placeLink_of_dense (F : Map A A') [F.G.Scaling] {c d} (hd : F.Degree c d)
    {v : A.Place} {w : A'.Place} (h : F.BarePlaceLink v w) :
    F.PlaceLink v w := by
  refine ⟨h, fun t B B' l X Y r => ?_⟩
  rw [← r.eq]
  have H := BarePlace.Completed.link hd h l (v.completed t B) (w.completed t B') X
  rwa [Place.specL, Place.specL, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply] at H

end

end OAI.NumberTheory.BSD.AC
