module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldScalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReflect

/-!
Replay with renamed oscillators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

open scoped NNRat
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {a b d t : ℝ} {S R : D.Basket}
variable {x : Book N} {Y Z : Raw p Ls} {q : ℚ≥0}

theorem Cost.congr (h : u.Cost v a) {u' v' : World D}
    (hu : ∀ᶠ n in D.U, u.k n = u'.k n)
    (hv : ∀ᶠ n in D.U, v.k n = v'.k n) :
    u'.Cost v' a := by
  intro r hr
  filter_upwards [hu,hv,h r hr] with _ hu hv h
  rwa [← hu,← hv]

theorem Here.rename (h : w.Here t Z) (e : Perms Ω) :
    (w.rename e).Here t (Raw.rename e Z) :=
  (w.good.and h).mono fun _ g => g.2.rename g.1 _

theorem LiveAt.rename (h : w.LiveAt t Z) (e : Perms Ω) :
    (w.rename e).LiveAt t (Raw.rename e Z) :=
  (w.good.and h).mono fun _ g => g.2.rename g.1 _

theorem Fixes.raw {e} (he : w.Fixes e) (hz : w.Open Z) :
    ∀ᶠ n in D.U, Raw.rename e Z n = Z n := by
  filter_upwards [w.good,he,hz] with _ hg he hz
  exact funext (hz.rename_fix hg he)

variable [Process] [Helpers]

theorem Cost.rename (h : u.Cost v a) (e : Perms Ω) :
    (u.rename e).Cost (v.rename e) a :=
  fun _ hr => (h _ hr).mono fun _ h => h.rename _

theorem Afford.rename (h : w.Afford S a) (e : Perms Ω) :
    (w.rename e).Afford (fun n => (fun a => a.rename (e n)) '' S n) a :=
  fun _ hr => (h _ hr).mono fun _ h => h.rename _

theorem Afford.rename_step (h : w.Afford (D.step x Z b q) a) (e : Perms Ω) :
    (w.rename e).Afford (D.step x (Raw.rename e Z) b q) a := by
  refine (h.rename e).subset fun n => ?_
  dsimp only
  rw [Stage.step,Stage.step,Set.image_singleton,Offer.rename_step]
  exact le_rfl

theorem Afford.rename_full (h : w.Afford (D.full x Z b) a) (e : Perms Ω) :
    (w.rename e).Afford (D.full x (Raw.rename e Z) b) a := by
  refine (h.rename e).subset fun n => ?_
  dsimp only
  rw [Stage.full,Stage.full,Vertical.rename_full]
  exact le_rfl

theorem Read.rename (h : w.Read x Z b) (e : Perms Ω) :
    (w.rename e).Read x (Raw.rename e Z) b :=
  fun _ hd q => (h _ hd q).rename_step e

theorem Full.rename (h : w.Full x Z b) (e : Perms Ω) :
    (w.rename e).Full x (Raw.rename e Z) b :=
  fun _ hd => (h _ hd).rename_full e

theorem Live.rename (h : w.Live t Z) (e : Perms Ω) :
    (w.rename e).Live t (Raw.rename e Z) :=
  ⟨h.liveAt.rename e,h.bounded.imp fun _ h => h.rename e⟩

theorem Holds.rename {u} (h : w.Holds x u) (e : Perms Ω) :
    (w.rename e).Holds x u := by
  refine (h.has.rename e).subset fun n => ?_
  dsimp only
  rw [Stage.record,Set.image_singleton,Offer.rename_record]

theorem Fixes.old {e} (he : w.Fixes e) (hz : w.Live t Z) :
    (w.rename e).Null t (Raw.rename e Z - Z) :=
  fun _ => val_zero.congr ((he.raw hz.isOpen).mono fun _ h => (sub_eq_zero.mpr h).symm)

theorem Cost.replay (h : w.Cost u a) (hv : w ≤ v) :
    ∃ e z, w.Fixes e ∧ u.rename e ≤ z ∧ v.Cost z a := by
  obtain ⟨e,he,ha⟩ := w.exists_apart u v
  have h' : w.Cost (u.rename e) a :=
    (h.rename e).congr he.k_eq (.of_forall fun _ => rfl)
  exact ⟨_,_,he,le_union_right _,h'.union hv ha⟩

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
