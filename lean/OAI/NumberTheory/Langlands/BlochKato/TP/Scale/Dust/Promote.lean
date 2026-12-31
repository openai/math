module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Windows
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# Scaling operators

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

variable {G : Fabric R T} {b : Dust G} {r : T}

/-- Estimates for an operator at a fixed cut set, all twists. -/
def Maps (h : a.OK) (j : b.OK) (d : HZ) (f : F.Op G K r) : Prop :=
  ∀ {t u} (s : t+r ≤ u), (h.ball K t).Map (j.ball K u) d (f.map s).f

/-- Promotion relation: raw f acts scaled by `1/d` from source to target windows,
inducing operator p. -/
structure Promotes (g : a.Good K) (k : b.Good K)
    (d : HZ) (f : F.Op G K r) (p : a.X.Op b.X K r) : Prop where
  den : Den d
  rep {t u} (s : t+r ≤ u) {e v x} (he : Den e) (hv : (g.win t).Rep e v x) :
    (k.win u).Rep (d*e) ((f.map s).f v) ((p.map s).f x)

variable {g : a.Good K} {k : b.Good K} {d : HZ}
  {f : F.Op G K r} {p : a.X.Op b.X K r}

namespace Promotes

lemma unique (m : Promotes g k d f p) {q} (n : Promotes g k d f q) :
    p = q := by
  apply Fabric.Op.ext
  intro t u s
  ext x
  obtain ⟨v,hv⟩ := (g.win t).exists_rep 1 x
  exact (m.rep s Den.one hv).unique (n.rep s Den.one hv) (m.den.mul Den.one)

lemma diag {f : F.Op G K 0} {p : a.X.Op b.X K 0} (m : Promotes g k d f p)
    (t) {e v x} (he : Den e) (hv : (g.win t).Rep e v x) :
    (k.win t).Rep (d*e) ((f.diag t).f v) ((p.diag t).f x) :=
  m.rep _ he hv

lemma restrict (m : Promotes g k d f p) {L}
    (g' : a.Good L) (k' : b.Good L)
    (c : G.Covers K L) (w : b.X.Covers K L) :
    Promotes g' k' d (f.restrict c) (p.restrict w) where
  den := m.den
  rep {t u} s {e v x} he hv := by
    obtain ⟨x,rfl⟩ := a.X.rf_surj _ _ x
    obtain ⟨v,rfl,hv'⟩ := g'.win_lift he hv
    rw [f.restrict_rf_apply, p.restrict_rf_apply]
    exact k.win_to (m.den.mul he) (m.rep s he (g.win_rf hv')) k' (c.to _) (w.to _)

end Promotes

namespace Maps

variable {h : a.OK} {j : b.OK}

lemma den (m : Maps h j d f) : Den d :=
  (m (le_refl (0+r))).den

lemma of_min
    (m : ∀ t, (h.ball K t).Map (j.ball K (t+r)) d (f.map le_rfl).f) :
    Maps h j d f := by
  intro t u s
  rw [← f.post le_rfl s]
  exact {
    den := (m t).den
    bound := fun hr _ hv => j.ball_to (G.to_up K s) ((m t).bound hr hv)
    comm := fun z v => by
      rw [Hom.comp_f, LinearMap.comp_apply, (m t).comm]
      exact j.ball_hz_to (G.to_up K s) ..
  }

lemma of_diag {f : F.Op G K 0}
    (m : ∀ t, (h.ball K t).Map (j.ball K t) d (f.diag t).f) :
    Maps h j d f := by
  refine of_min fun t => ?_
  suffices ∀ u (_e : t = u) (s : t+0 ≤ u), (h.ball K t).Map (j.ball K u) d (f.map s).f from
    this _ (add_zero _).symm le_rfl
  rintro _ rfl _
  exact m t

lemma restrict (m : Maps h j d f) {L} (c : G.Covers K L) :
    Maps h j d (f.restrict c) := by
  intro t u s
  exact {
    den := m.den
    bound := by
      intro r hr v hv
      obtain ⟨v,hvv,rfl⟩ := h.mem_ball.mp hv
      rw [f.restrict_rf_apply]
      exact j.ball_to (c.to _) ((m s).bound hr (h.rf_mem_ball hvv))
    comm := by
      intro z v
      obtain ⟨v,rfl⟩ := F.rf_surj _ _ v
      rw [h.ball_hz_rf, f.restrict_rf_apply, f.restrict_rf_apply,
        ← h.ball_hz_rf, (m s).comm]
      exact j.ball_hz_to (c.to _) ..
  }

end Maps

namespace Good

variable (g k)

private def slotPromote (m : Maps g.toOK k.toOK d f) {t u} (s : t+r ≤ u) :
    a.X.slot K t ⟶d b.X.slot K u :=
  (m s).scaledDC (f.map s) (g.win_walk _) (k.win_walk _)

private lemma slotPromote_rep (m : Maps g.toOK k.toOK d f)
    {t u} (s : t+r ≤ u) {e v x} (he : Den e) (hv : (g.win t).Rep e v x) :
    (k.win u).Rep (d*e) ((f.map s).f v) ((slotPromote g k m s).f x) :=
  (m s).scaledDC_rep _ (g.win_walk _) (k.win_walk _) he hv

/-- Promote an operator to windows. -/
@[no_expose] def promote (m : Maps g.toOK k.toOK d f) : a.X.Op b.X K r where
  map := slotPromote g k m
  pre {t _ _} h s := by
    ext x
    obtain ⟨v,hv⟩ := (g.win t).exists_rep 1 x
    have a' := slotPromote_rep g k m s Den.one (g.win_up Den.one hv h)
    rw [f.pre_apply] at a'
    exact a'.unique (slotPromote_rep g k m _ Den.one hv) (m.den.mul Den.one)
  post {t _ _} s h := by
    ext x
    obtain ⟨v,hv⟩ := (g.win t).exists_rep 1 x
    have a' := k.win_up (m.den.mul Den.one) (slotPromote_rep g k m s Den.one hv) h
    rw [f.post_apply] at a'
    exact a'.unique (slotPromote_rep g k m _ Den.one hv) (m.den.mul Den.one)

theorem promotes (m : Maps g.toOK k.toOK d f) :
    Promotes g k d f (g.promote k m) where
  den := m.den
  rep s := slotPromote_rep g k m s

lemma promote_scaled (m : Maps g.toOK k.toOK d f) {t u} (s : t+r ≤ u) :
    ((g.promote k m).map s).f = (m s).scaled (g.win t) (k.win u) := by rfl

end Good

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
