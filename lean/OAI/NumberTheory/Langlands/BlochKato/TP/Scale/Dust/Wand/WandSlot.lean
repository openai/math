module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Wand
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Promote

/-!
# Operator transfer under a wand

Scale algebra for the TP lower bound.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC Function

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F : Fabric R T} {a : Dust F} {K : Set T} {t : T}

namespace Dust

namespace Wand

variable {f : F.A.End} (h : a.Wand f)

/-- Transfer representation when the maps of slots are given by `f` and its
lift. May use e.g. when `f` doesn't induce an operator on *all* twists. -/
lemma rep_slot {L u} (g : a.Good K) (g' : a.Good L)
    (c : F.w t ≤ (F.w u).comap f)
    {p : F.slot K t ⟶d F.slot L u}
    {q : a.X.slot K t ⟶d a.X.slot L u}
    (hp : ∀ x, p.f ((F.rf K t).f x) = (F.rf L u).f ⟨_, c x.2⟩)
    (hq : ∀ x, q.f ((a.X.rf K t).f x) =
      (a.X.rf L u).f ⟨_, h.liftX_w c x.2⟩)
    {d v x} (hd : Den d) (hv : (g.win t).Rep d v x) :
    (g'.win u).Rep d (p.f v) (q.f x) := by
  obtain ⟨x,rfl⟩ := a.X.rf_surj _ _ x
  obtain ⟨v,rfl,w⟩ := g.win_lift hd hv
  rw [hp,hq]
  exact g'.win_rf (h.rep_w c w)

variable {r : T}

lemma promotes (g : a.Good K) (c : F.Carries F f r) :
    Promotes g g 1 (c.op K) ((h.carriesX c).op K) where
  den := Den.one
  rep {t u} s {e v x} he hv := by
    rw [one_mul]
    exact h.rep_slot g g (c.w s) (fun _ => rfl) (fun _ => rfl) he hv

lemma prior_slot (c : F.Carries F f r) {u} (s : t+r ≤ u) (x) :
    (a.prior_goes.map K u).f (((h.carriesPost c).map K s).f x) =
      (c.map K s).f ((a.prior_goes.map K t).f x) := by
  obtain ⟨x,rfl⟩ := a.post.rf_surj _ _ x
  rfl

lemma gate_slot (c : F.Carries F f r) {u} (s : t+r ≤ u) (x) :
    (a.gate_goes.map K u).f (((h.carriesPost c).map K s).f x) =
      ((h.carriesBridge c).map K s).f ((a.gate_goes.map K t).f x) := by
  obtain ⟨x,rfl⟩ := a.post.rf_surj _ _ x
  rfl

lemma pass_slot (c : F.Carries F f r) {u} (s : t+r ≤ u) (x) :
    (h.toOK.pass_goes.map K u).f (((h.carriesBridge c).map K s).f x) =
      ((h.carriesX c).map K s).f ((h.toOK.pass_goes.map K t).f x) := by
  obtain ⟨x,rfl⟩ := a.gate_slot_surj _ _ x
  obtain ⟨x,rfl⟩ := a.post.rf_surj _ _ x
  rfl

end Wand

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
