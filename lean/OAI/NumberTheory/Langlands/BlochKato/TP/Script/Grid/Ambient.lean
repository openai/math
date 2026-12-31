module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridBasic
public import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.AbelEnd
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Ambient embedding of a grid
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

namespace Grid

variable {C D : Ac.{0}} [Abel C] [Abel D]
variable {P : Type} [SemilatticeSup P] [Nonempty P]

/-- Embedding into an ambient object along a fully faithful exact functor. -/
structure Ambient (g : Grid C P) (F : AF C D) (Y : D) where
  out (p : P) : Mor (F (g.obj p)) Y
  monic (p : P) : (out p).Monic
  inc {p q} (h : p ≤ q) : F.map (g.inc h) ≫ₐ out q = out p
  faithful : F.Faithful
  full : F.Full
  exactF : F.Exact

namespace Ambient

variable {g : Grid C P} {F : AF C D} {Y : D}
variable (e : g.Ambient F Y) {p q : P}

def w (p : P) : Sb Y := (e.out p).range

theorem mono : Monotone e.w := fun _ _ h => by
  rw [w, ← e.inc h]
  exact Mor.range_seq_le ..

theorem sub_inc (h : p ≤ q) :
    F.sub (g.inc h).range = (e.out q).pull (e.w p) := by
  rw [w, ← e.inc h, Mor.range_seq, (e.monic q).pull_push, e.exactF.sub_range]

variable {a b : g.Actor} {f k : Mor Y Y}

/-- Intertwining. -/
def Tracks (a : g.Actor) (f : Mor Y Y) : Prop :=
  ∀ ⦃p q⦄ (h : a.Sends p q), F.map h.mor ≫ₐ e.out q = e.out p ≫ₐ f

theorem tracks_of_exists (h : ∀ p, ∃ q, ∃ ha : a.Sends p q,
    F.map ha.mor ≫ₐ e.out q = e.out p ≫ₐ f) : e.Tracks a f := by
  intro p q hq
  obtain ⟨r, hr, er⟩ := h p
  have eq : hq.mor ≫ₐ g.inc (le_sup_left (b := r)) =
      hr.mor ≫ₐ g.inc le_sup_right :=
    Mor.ext fun x => g.incl_injective _ (by simp)
  rw [← e.inc (le_sup_left (b := r)), ← Mor.seq_assoc,
    ← F.map_seq, eq, F.map_seq, Mor.seq_assoc, e.inc, er]

theorem tracks_exists (f : Mor Y Y) (v : P → P)
    (hf : ∀ p, f.Sends (e.w p) (e.w (v p))) :
    ∃ a : g.Actor, e.Tracks a f ∧ ∀ p, a.Sends p (v p) := by
  have hex (p) : ∃ k, F.map k ≫ₐ e.out (v p) = e.out p ≫ₐ f := by
    obtain ⟨u, hu⟩ := (e.monic (v p)).exists_lift (e.out p ≫ₐ f)
      (by rw [Mor.range_seq]; exact Mor.sends_iff_push.mp (hf p))
    obtain ⟨k, rfl⟩ := e.full u
    exact ⟨k, hu⟩
  choose k hk using hex
  have hn : g.Natural v k := by
    intro p q h
    apply e.faithful
    apply (e.monic _).cancel.mp
    simp only [AF.map_seq, Mor.seq_assoc, e.inc, hk]
    rw [← Mor.seq_assoc, e.inc]
  refine ⟨g.actor v k hn, ?_, g.actor_sends _ _ _⟩
  apply e.tracks_of_exists
  exact fun p => ⟨_, g.actor_sends _ _ _ p, by rw [actor_mor, hk]⟩

variable {e}

namespace Tracks

theorem mul (ha : e.Tracks a f) (hb : e.Tracks b k) :
    e.Tracks (a * b) (f * k) := by
  apply e.tracks_of_exists
  intro p
  obtain ⟨q, hq⟩ := b.exists_sends p
  obtain ⟨r, hr⟩ := a.exists_sends q
  refine ⟨_, hr.mul hq, ?_⟩
  rw [hr.mor_mul hq, F.map_seq, Mor.seq_assoc, ha hr, ← Mor.seq_assoc, hb hq, Mor.seq_assoc]
  rfl

theorem unique (ha : e.Tracks a f) (hb : e.Tracks b f) : a = b := by
  refine Actor.ext_incl fun p x => ?_
  obtain ⟨q, hq⟩ := a.exists_sends p
  obtain ⟨r, hr⟩ := b.exists_sends p
  have h := hq.mono (le_sup_left (b := r))
  have k := hr.mono (le_sup_right (a := q))
  have eq : h.mor = k.mor :=
    e.faithful ((e.monic _).cancel.mp ((ha h).trans (hb k).symm))
  rw [← h.incl_mor, ← k.incl_mor, eq]

theorem commute (ha : e.Tracks a f) (hb : e.Tracks b k)
    (h : Commute f k) : Commute a b :=
  (ha.mul hb).unique (h.eq.symm ▸ hb.mul ha)

theorem injective (ha : e.Tracks a f) (hf : f.Monic) : Function.Injective a := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, x, rfl⟩ := g.exists_incl x
  obtain ⟨q, h⟩ := a.exists_sends p
  change a _ = 0 at hx
  rw [← h.incl_mor, incl_eq_zero] at hx
  have hm : h.mor.Monic := e.faithful.of_map_monic
    (Mor.Monic.of_seq (g := e.out q) (by rw [ha h]; exact (e.monic _).seq hf))
  rw [incl_eq_zero]
  exact hm (by simpa using hx)

end Tracks
end Ambient
end Grid

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
