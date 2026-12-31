module

public import OAI.NumberTheory.Langlands.Arrows.Scene.Hom
public import OAI.NumberTheory.Langlands.Arrows.Bridge
import OAI.NumberTheory.Langlands.Arrows.Scene.Display
import OAI.NumberTheory.Langlands.WinBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Lifting scene homomorphisms via PP

A common construction for `WinLift` and window translations.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Arrows.Scene

open scoped Ac

variable [Bridge]
variable {C D : Ac.{0}} {S : Scene C} {T : Scene D} {F : AF C D} {r : ℝ}
variable (h : S.Hom T F r)

private theorem liftGen (I : S.Indicators) (J : T.Indicators) :
    Nonempty (h.GenLift I J) := by
  have e (X) (u : Sb (I.gen X)) : h (I.lens.read u) ∈ Set.range J.lens.read := by
    rw [J.range_read_lamp]
    exact h.isLamp (I.isLamp u)
  choose f hf using e
  obtain ⟨H, a, sc, hx⟩ := Bridge.lift I.gen (F.seq J.gen) I.dense r h.nonneg f
    (fun X => J.lens.read_injective (by rw [hf, Lens.read_bot, Lens.read_bot, h.map_anchor]))
    (fun X => J.lens.read_injective (by rw [hf, Lens.read_top, Lens.read_top, h.map_anchor]))
    (fun X u v => J.lens.read_injective
      (by rw [hf, Lens.read_inf, Lens.read_inf, hf, hf, h.map_inf]))
    (fun X u v => J.lens.read_injective
      (by rw [hf, Lens.read_sup, Lens.read_sup, hf, hf, h.map_sup]))
    (fun X u => by rw [← J.rk_read, hf, h.rk_map, I.rk_read])
    (fun {_ _} g {_ _} k => (J.lens.test _ _ _).mpr
      (by rw [hf, hf]; exact h.map_arr ((I.lens.test ..).mp k)))
  exact ⟨⟨H, sc, a, by intros; rw [hx, hf]⟩⟩

namespace Motion

section
omit [Bridge]

private theorem shiftAnchor (X : C) (a t : ℝ) :
    shift (h (S.anchor X a)) t = T.anchor (F X) (a + t) := by
  rw [h.map_anchor, anchor, shift_shift]
  rfl

@[instance_reducible] private def σ (h : S.Hom T F r) (t : ℝ) : AF S.spans T.spans where
  obj X := T.span (shift (h (S.lo X)) t) (shift (h (S.hi X)) t)
    (shift_mono_left _ (h.monotone (S.lo_le_hi X))) (by
      obtain ⟨a,b,ha,hb⟩ := Span.bound X
      exact ⟨_, _, (shiftAnchor h _ a t).ge.trans (shift_mono_left _ (h.monotone ha)),
        (shift_mono_left _ (h.monotone hb)).trans (shiftAnchor h _ b t).le⟩)
  map g := T.spanMor (F.map (S.base.map g))
    (T.arr_shift t (h.map_arr (S.arr_lo g)))
    (T.arr_shift t (h.map_arr (S.arr_hi g)))
  map_aid X := T.base_injective (F.map_aid (S.base X))
  map_seq f g := T.base_injective (F.map_seq (S.base.map f) (S.base.map g))
  map_add f g := T.base_injective (F.map_add (S.base.map f) (S.base.map g))

end

variable (t : ℝ)

private theorem liftSpan (P : S.Display) (Q : T.Display) :
    ∃ (H : AF P.D Q.D) (a : AI (P.F.seq H) ((σ h t).seq Q.F)), H.Scales r ∧
      ∀ {X} (u : Sb (P.F X)), Q.read (X := σ h t X) ((a.app X).hom.push (H.sub u)) =
        shift (h (P.read u)) t := by
  have e X (u : Sb (P.F X)) : shift (h (P.read u)) t ∈ Set.range (Q.read (X := σ h t X)) := by
    rw [Q.range_read]
    exact ⟨shift_mono_left _ (h.monotone (P.read_mem u).1),
      shift_mono_left _ (h.monotone (P.read_mem u).2)⟩
  choose f hf using e
  obtain ⟨H, a, sc, hx⟩ := Bridge.lift P.F ((σ h t).seq Q.F) P.dense r h.nonneg f
    (fun X => Q.read_injective (by rw [hf, P.read_bot, Q.read_bot]; rfl))
    (fun X => Q.read_injective (by rw [hf, P.read_top, Q.read_top]; rfl))
    (fun X u v => Q.read_injective (by
      rw [hf, P.read_inf, Q.read_inf, hf, hf, h.map_inf, shift_inf]))
    (fun X u v => Q.read_injective (by
      rw [hf, P.read_sup, Q.read_sup, hf, hf, h.map_sup, shift_sup]))
    (fun X u => by
      rw [Q.len_sb, hf, show T.lo _ = shift (h (S.lo X)) t from rfl, rk_shift,
        rk_shift, add_sub_add_right_eq_sub, h.rk_map, h.rk_map, P.len_sb, mul_sub])
    (fun {_ _} g {_ _} k => (Q.test _ _ _).mpr (by
      rw [hf, hf]
      exact T.arr_shift t (h.map_arr ((P.test ..).mp k))))
  exact ⟨H, a, sc, by intros; rw [hx, hf]⟩

omit [Bridge] in
private theorem endpointIso (P : S.Display) {X} (x y : S.Band X)
    (lo : x.lo = y.lo) (hi : x.hi = y.hi) :
    ∃ e : IsoA x.span y.span,
      S.base.map e.hom = aid X ∧
      ∀ u, P.read ((P.F.map e.hom).push u) = P.read u := by
  have eq : x = y := by cases x; cases y; congr
  cases eq
  exact ⟨.refl _, rfl, fun u => by rw [IsoA.refl_hom, P.F.map_aid, Mor.aid_push]⟩

private abbrev asBand (X : S.spans) : S.Band (S.base X) :=
  ⟨S.lo X, S.hi X, S.lo_le_hi X, Span.bound X⟩

variable (p : ℝ → ℝ) (hp : Monotone p) (he : ∀ a, p a = a + t)

omit [Bridge] in
include he in
private theorem align (Q : T.Display) (X : C) (a b : ℝ) :
    ∃ e : IsoA (σ h t (S.winSpan X a b)) (T.winSpan (F X) (p a) (p b)),
      T.base.map e.hom = aid (F X) ∧
      ∀ u, Q.read ((Q.F.map e.hom).push u) = Q.read u := by
  rw [he, he]
  refine endpointIso Q (asBand (σ h t (S.winSpan X a b)))
    (asBand (T.winSpan (F X) _ _)) (shiftAnchor h X a t) ?_
  change shift (h (S.anchor X (max a b))) t = T.anchor (F X) (max (a+t) (b+t))
  rw [shiftAnchor, max_add_add_right]

omit [Bridge] in
include he in
private theorem warp (Q : T.Display) :
    ∃ i : AI (S.spanWindows.seq (Win.map (σ h t)))
        ((F.seq T.spanWindows).seq (Win.reindex _ p hp)),
      ∀ X a b u,
        Q.read ((Q.F.map ((i.app X).hom.seg a b)).push u) = Q.read u := by
  choose e base read using align h t p he Q
  have nat (X) {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
      (σ h t).map (S.winSpanCh X a b c d) ≫ₐ (e X c d).hom =
        (e X a b).hom ≫ₐ T.winSpanCh (F X) (p a) (p b) (p c) (p d) := by
    apply T.base_injective
    rw [T.base.map_seq, T.base.map_seq, base, base,
      T.base_winSpanCh _ (hp ha) (hp hb)]
    change F.map (S.base.map _) ≫ₐ _ = _
    rw [S.base_winSpanCh _ ha hb]
    exact congrArg (· ≫ₐ aid (F X)) (F.map_aid X)
  refine ⟨⟨fun X => Win.mkIso (e X) (nat X), ?_⟩, read⟩
  intro X Y f
  apply Mor.seg_ext
  intro a b
  change (σ h t).map (S.winSpanMor f a b) ≫ₐ (e Y a b).hom =
    (e X a b).hom ≫ₐ T.winSpanMor (F.map f) (p a) (p b)
  apply T.base_injective
  rw [T.base.map_seq, T.base.map_seq, base, base]
  exact (Mor.seq_aid (F.map f)).trans (Mor.aid_seq (F.map f)).symm

include he in
theorem liftWindow (P : S.Display) (Q : T.Display) :
    ∃ (H : AF P.D Q.D)
      (i : AI (P.win.seq (Win.map H))
        (F.seq (Q.win.seq (Win.reindex _ p hp)))), H.Scales r ∧
      ∀ X a b (u : Sb (P.win X a b)),
        Q.read (X := T.winSpan (F X) (p a) (p b))
            (((i.app X).hom.seg a b).push (H.sub u)) =
          shift (h (P.read (X := S.winSpan X a b) u)) t := by
  obtain ⟨H, i₀, sc, r₀⟩ := liftSpan h t P Q
  obtain ⟨i₁, r₁⟩ := warp h t p hp he Q
  let j : AI (P.win.seq (Win.map H))
      ((S.spanWindows.seq (Win.map (σ h t))).seq (Win.map Q.F)) :=
    (Win.mapAI i₀).pre S.spanWindows
  refine ⟨H, j.trans (i₁.post (Win.map Q.F)), sc, ?_⟩
  intro X a b u
  change Q.read (X := T.winSpan (F X) (p a) (p b))
    (((i₀.app (S.winSpan X a b)).hom ≫ₐ Q.F.map ((i₁.app X).hom.seg a b)).push (H.sub u)) = _
  rw [Mor.seq_push]
  exact (r₁ X a b _).trans (r₀ u)

end Motion

private theorem liftWin (w : S.Windows) (w' : T.Windows) :
    Nonempty (h.WinLift w w') := by
  rcases w with ⟨W, _, _, _, _, _, _, _, _, _, _, _, _, back⟩
  rcases w' with ⟨W', _, _, _, _, _, _, _, _, _, _, _, _, back'⟩
  obtain ⟨P, l, hl, rfl⟩ := back
  obtain ⟨Q, l', hl', rfl⟩ := back'
  obtain ⟨H, i, sc, hi⟩ :=
    Motion.liftWindow h 0 id monotone_id (by simp) P Q
  refine ⟨⟨H, sc, i, ?_⟩⟩
  intro X a b u
  exact (hl' a b (F X) _).trans ((hi X a b u).trans
    ((shift_zero _).trans (congrArg h.app (hl a b X u).symm)))

theorem liftProof : LiftTheorem where
  gen := liftGen
  win := liftWin

end OAI.NumberTheory.Langlands.Arrows.Scene
