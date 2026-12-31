module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Music

/-!
# Local pen actions on sections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

namespace Music
open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} {s : Scene p F}
  (m : Music s)

open Fabric LinearMap

abbrev Sec (F : Fabric E.R (Paint K)) (k : Set (Paint K)) (d : Paint K) :=
  ↥((F.slot k d).cycles 0)

variable {q : ℕ} [Fact q.Prime] {U : Spot q} {k k' : Set (Paint K)} {i : ℕ}

def pen (h : Focus F (tack K i) U k) : ℕ → Nib Intpt → Op F F k 0 :=
  (m.A i).pen (m.clear i) h

def opSec (k : Set (Paint K)) (d) :
    Op F F k 0 →+* Module.End E.R (Sec F k d) :=
  (DC.End.cyclesRing _ 0).comp (Op.diagRing d)

def stroke (h : Focus F (tack K i) U k) (d) (l : ℕ) (a : Nib Intpt) :
    Module.End E.R (Sec F k d) :=
  opSec k d (m.pen h l a)

lemma pens (h : Focus F (tack K i) U k) (d) :
    PenRel (m.stroke h d) :=
  ((m.A i).pen_rel (m.clear i) h).map (opSec k d)

lemma commute {V : Spot q} {j : ℕ} (ne : i ≠ j)
    (h : Focus F (tack K i) U k) (g : Focus F (tack K j) V k)
    (d l r a b) :
    Commute (m.stroke h d l a) (m.stroke g d r b) :=
  (Waived.commute _ _ (m.comm ne _ _)).map (opSec k d)

lemma sing_comm (h : Focus F (tack K i) U k) (d j)
    (seen : F.Seen (timer p (tack K j)) k d) (l a z) :
    Commute (m.stroke h d l a) (sing (s.clock.lit j) seen z) :=
  (((m.bright j i).pen (m.clear i) h l a).comm seen z).map (DC.End.cyclesRing _ _)

private lemma span (h : Focus F (tack K i) U k) (g : Focus F (tack K i) U k') :
    ∃ j, Focus F (tack K i) U j ∧ F.Covers j k ∧ F.Covers j k' := by
  let e := U.stepper (tack K i)
  have mono {s t} (le : s ≤ t) {k} (gs : F.Guard k (e s)) : F.Covers {e t} k :=
    Covers.singleton ⟨gs.nonneg.trans (e.monotone' le), fun d =>
      (gs.le d).trans (F.den_mono k (add_le_add_right (e.monotone' le) d))⟩
  obtain ⟨s,hs,h⟩ := h
  obtain ⟨t,_,g⟩ := g
  exact ⟨_, Focus.win U (hs.trans (le_max_left _ _)), mono (le_max_left s t) h,
    mono (le_max_right s t) g⟩

lemma natural (h : Focus F (tack K i) U k) (g : Focus F (tack K i) U k')
    {d d'} (le : d ≤ d') (t : F.To k d k' d') (l a) :
    m.stroke g d' l a ∘ₗ t.map.cycles 0 = t.map.cycles 0 ∘ₗ m.stroke h d l a := by
  suffices ∀ x, ((m.pen g l a).diag d').f (t.map.f x) =
      t.map.f (((m.pen h l a).diag d).f x) from
    LinearMap.ext fun z => Subtype.ext (this z.val)
  intro x
  obtain ⟨j,u,c,c'⟩ := span h g
  obtain ⟨x,rfl⟩ := c.surj d x
  have diamond y : t.map.f ((c.map d).f y) = (c'.map d').f ((F.up j le).f y) :=
    (c.to d).diamond t (F.to_up j le) (c'.to d') y
  rw [diamond]
  unfold pen
  rw [← (m.A i).restrict_pen _ u _ _ c h, ← (m.A i).restrict_pen _ u _ _ c' g,
    Op.diag,Op.diag,Op.restrict_map_apply,Op.restrict_map_apply,diamond,
    Op.pre_apply, Op.post_apply]

end Music
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
