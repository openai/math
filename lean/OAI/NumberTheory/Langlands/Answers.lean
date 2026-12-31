module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Point.Echo
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.ShadeOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Spin
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointClearAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.StageClear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut

/-!
# Answers on the deck

The criterion via shade-zero clear answers, and compatibility
of the answers (in particular WspLaws).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith WireSys
open scoped Ac

variable {R : Arith} [R.NeutralTensor] (W : WireClass R) (U : R.wires.Sub)

/-- p specializes at x to the clear cut q. -/
structure Answer (x : W.space U) {X : W.N} (p q : (W.ofN X).Cut) : Prop where
  has : W.Has U p
  clear : (W.ofN X).Clear q
  zero : W.shade U x p q + W.shade U x q p = 0

/-- Every cut in system (on a chosen wire) has a clear answer. -/
def Rings (x : W.space U) : Prop :=
  ∀ ⦃X : W.N⦄ ⦃p : (W.ofN X).Cut⦄, W.Has U p → ∃ q, W.Answer U x p q

variable {W U} {x : W.space U} {X : W.N} {p p' q q' : (W.ofN X).Cut}

namespace Answer

variable (h : W.Body U)

theorem has' (a : W.Answer U x p q) : W.Has U q :=
  W.clear_has U a.clear

theorem refl (c : (W.ofN X).Clear p) : W.Answer U x p p :=
  ⟨W.clear_has U c, c, x.spDist_self ..⟩

include h

theorem echo (a : W.Answer U x p q) :
    x.Echo (W.board U X) (W.own U p) (W.own U q) :=
  ⟨h.clear_own a.clear, a.zero⟩

theorem of_echo (hp : W.Has U p) {v}
    (e : x.Echo (W.board U X) (W.own U p) v) : W.Answer U x p (W.showCut U v) where
  has := hp
  clear := (h.clear_iff v).mpr e.clear
  zero := by rw [shade, shade, h.own_show]; exact e.zero

theorem rank (a : W.Answer U x p q) : rk q = rk p := by
  rw [← h.show_own a.has', ← h.show_own a.has, W.display_rk, W.display_rk]
  exact (a.echo h).rank (h.see _)

theorem gap_eq (a : W.Answer U x p q) (b : W.Answer U x p' q') :
    gap q q' = W.shade U x p p' := by
  rw [← h.show_own a.has', ← h.show_own b.has', W.display_gap]
  exact (a.echo h).gap_eq (h.neutral _) (b.echo h)

theorem unique (a : W.Answer U x p q) (b : W.Answer U x p q') : q = q' := by
  rw [← h.show_own a.has', ← h.show_own b.has', (a.echo h).unique (h.neutral _) (b.echo h)]

theorem send {Y} (f : Mor X Y) {r : (W.ofN Y).Cut} (a : W.Answer U x p q)
    (b : W.Answer U x (W.send f p) r) :
    W.send f q ≤ r := by
  apply gap_eq_zero.mp
  apply le_antisymm _ (gap_nonneg ..)
  rw [gap_eq h (refl (W.send_clear f a.clear)) b]
  apply (h.shade_send x f a.clear a.has).trans
  rw [← gap_eq h (refl a.clear) a]
  exact (gap_eq_zero.mpr le_rfl).le

theorem right (Y) (a : W.Answer U x p q) :
    W.Answer U x (W.right Y p) (W.right Y q) where
  has := h.has_right Y a.has
  clear := W.right_clear Y a.clear
  zero := by
    rw [h.shade_right x Y a.has a.has', h.shade_right x Y a.has' a.has, ← add_mul, a.zero,
      zero_mul]

theorem left (Y) (a : W.Answer U x p q) :
    W.Answer U x (W.left Y p) (W.left Y q) where
  has := h.has_left Y a.has
  clear := W.left_clear Y a.clear
  zero := by
    rw [h.shade_left x Y a.has a.has', h.shade_left x Y a.has' a.has, ← add_mul, a.zero,
      zero_mul]

end Answer

namespace Body

variable (h : W.Body U)
include h

theorem wsp (hx : (W.deck U).Clear x) (hp : W.Has U p) :
    W.Answer U x p ((W.deck U).wsp x p) := by
  have : (W.deck U).H.Coherent := h.valid.coherent
  exact Answer.of_echo h hp ((hx.at_wire X).echo (h.neutral X) (h.see _))

theorem clear_of_rational [ClearAPI]
    (a : ∀ ⦃X : W.N⦄ ⦃p : (W.ofN X).Cut⦄, W.Has U p → (W.ofN X).Rational p →
      ∃ q, W.Answer U x p q) : (W.deck U).Clear x := by
  apply h.valid.clear
  intro X u ru
  obtain ⟨q,b⟩ := a (h.has u) ((h.rational_iff u).mpr ru)
  have e := b.echo h
  rw [h.own_show] at e
  exact ⟨_, (x.echo_iff ru).mp e⟩

theorem rings_iff [ClearAPI] : W.Rings U x ↔ (W.deck U).Clear x :=
  ⟨fun r => h.clear_of_rational (fun _ _ hp _ => r hp),
    fun k _ _ hp => ⟨_,h.wsp k hp⟩⟩

end Body

variable {G : Type} [Group G] {D : R.wires.SubRightAct G}

theorem _root_.OAI.NumberTheory.Langlands.WireSys.SubRightAct.eval_fix_clear
    (D : R.wires.SubRightAct G) (z : G) {X : R.N} {p : R.wires.pred X}
    (c : (R.ofN X).Clear p) : D.eval z p = p := by
  obtain ⟨V,rfl⟩ := (R.exists_sub_nGen_iff X p).mpr c
  have e : R.nGen.sub V = D.sub.incl (D.sub.sys.map V.incl ⊤) := (Mor.push_top _).symm
  rw [e, D.eval_incl, (D.action.act z).app_map, (D.action.act z).app_top]

namespace Spin

variable [TopologicalSpace G]

theorem answer_act (s : W.Spin D) (z : G) (x : W.space D.sub)
    (hp : W.Has D.sub p) :
    W.Answer D.sub (s.act z x) p q ↔ W.Answer D.sub x (D.eval z (X := W.toN X) p) q := by
  have eq (c : (W.ofN X).Clear q) := D.eval_fix_clear (X := W.toN X) z c
  constructor
  · intro a
    refine ⟨D.eval_mem .., a.clear, ?_⟩
    have h := a.zero
    rwa [s.shade_act _ _ hp a.has', s.shade_act _ _ a.has' hp, eq a.clear] at h
  · intro a
    refine ⟨hp, a.clear, ?_⟩
    rw [s.shade_act _ _ hp a.has', s.shade_act _ _ a.has' hp, eq a.clear]
    exact a.zero

variable (s : WireClass.all.Spin D)

include s in
theorem wspLaws [IntervalAPI]
    (c : ∀ x : D.Pt, (D.sub.stage false).Clear x.toPoint) : D.WspLaws := by
  let W := WireClass.all (R := R)
  have h := s.toBody
  have a (x : D.Pt) {X} {p : R.wires.pred X} (hp : D.sub.mem p) :
      W.Answer D.sub x.toPoint (X := X) p (D.wsp x p) := h.wsp (X := X) (p := p) (c x) hp
  constructor
  · intro X p hp; exact h.visible (X := X) (p := p) hp
  · intro X p hp; exact h.see (X := X) (W.own D.sub (X := X) p)
  · intro X p hp; exact h.show_own (X := X) (p := p) hp
  · intro X p hp; exact h.rational (X := X) (p := p) hp
  · exact fun hc => D.sub.deck_mem hc
  · intro x X p q hp hq
    have := h.shade_down (X := X) (p := p) (q := q) x hp hq; exact this
  · intro x X p q hp hq; have := h.shade_le (X := X) (p := p) (q := q) x hp hq; exact this
  · intro x X p q hp hq; have := (a x hp).gap_eq h (a x hq); exact this
  · exact fun x _ _ hp => (a x hp).clear
  · exact fun x _ _ cp => (a x (D.sub.deck_mem cp)).unique h (.refl cp)
  · exact fun x _ _ hp => (a x hp).rank h
  · intro x z X p hp
    apply (a (z • x) hp).unique h
    rw [SubRightAct.Pt.toPoint_smul, s.actPoint]
    exact (s.answer_act _ _ hp).mpr (a x (D.eval_mem ..))
  · intro x X Y f p hp
    exact (a x hp).send h f (a x (D.sub.map f hp))
  · intro x Y X p hp
    exact (a x (X := Y ⊗ₒ X) (h.has_left Y (X := X) hp)).unique h ((a x hp).left h Y)
  · intro x Y X p hp
    exact (a x (X := X ⊗ₒ Y) (h.has_right Y (X := X) hp)).unique h ((a x hp).right h Y)
  · intro x y e
    apply h.shade_ext
    intro X p q hp hq
    have k := e (X := X) hp hq
    exact k

end Spin
end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass
