module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Base
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldRename

/-!
Replay any affordable acquisition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

namespace World

variable {e : A.Renaming}

lemma rename_mono (e : A.Renaming) : Monotone (fun u : A.World => u.rename e) :=
  fun _ _ h => (sub h).mono fun _ h => h.rename _

lemma Fixes.mono {e} (h : v.Fixes e) (hs : u ≤ v) : u.Fixes e :=
  ((sub hs).and h).mono fun _ g => g.2.mono g.1

lemma Fixes.le (h : w.Fixes e.val) : w ≤ w.rename e :=
  let ⟨r⟩ := (inferInstance : Nonempty A.Route)
  Vertical.World.Fixes.le (w := w.via r) h

lemma Cost.rename (h : u.Cost v a) (e : A.Renaming) :
    (u.rename e).Cost (v.rename e) a := by
  intro z hz
  filter_upwards [h z hz, e.property] with _ k he
  exact k.imp fun _ k i => (k i).rename he

lemma Afford.rename (h : w.Afford S a) (e : A.Renaming) :
    (w.rename e).Afford (fun n => (fun a => a.rename (e.val n)) '' S n) a := by
  intro z hz
  filter_upwards [h z hz, e.property] with _ k he i
  exact (k i).rename he

lemma Read.rename (h : w.Read x X b) (e : A.Renaming) :
    (w.rename e).Read x (Raw.rename e.val X) b := by
  intro a ha q
  have k := Afford.rename (h _ ha q) e
  simp only [step, Set.image_singleton, Offer.rename_step] at k
  exact k

lemma Full.rename (h : w.Full x X b) (e : A.Renaming) :
    (w.rename e).Full x (Raw.rename e.val X) b := by
  intro a ha
  have k := Afford.rename (h _ ha) e
  simp only [full, Vertical.rename_full] at k
  exact k

lemma Live.rename (h : w.Live t X) (e : A.Renaming) :
    (w.rename e).Live t (Raw.rename e.val X) :=
  let ⟨r⟩ := (inferInstance : Nonempty A.Route)
  ⟨(h.1.via r).rename _, h.2.imp fun _ h => h.rename e⟩

lemma Val.rename (h : w.Val t X b) (e : A.Renaming) :
    (w.rename e).Val t (Raw.rename e.val X) b :=
  ⟨Live.rename h.1 _, Read.rename h.2 _⟩

lemma Compact.rename (h : w.Compact X) (e : A.Renaming) :
    (w.rename e).Compact (Raw.rename e.val X) :=
  let ⟨_, _, _, _, l, r⟩ := h
  ⟨_, _, _, _, fun _ z => Val.rename (l _ z) _, fun _ z => Val.rename (r _ z) _⟩

lemma Fixes.old [Process] [Helpers] (h : w.Fixes e.val) (hx : w.Live t X) :
    (w.rename e).Null t (Raw.rename e.val X - X) := by
  intro b
  refine Val.of_via fun r => Vertical.World.val_zero.congr ?_

  exact (Vertical.World.Fixes.raw (w := w.via r) (e := e.val) h (hx.isOpen.via r)).mono fun _ g =>
    (sub_eq_zero.mpr g).symm

lemma Cost.replay (h : w.Cost u a) (hv : w ≤ v) :
    ∃ e : A.Renaming, ∃ z, w.Fixes e.val ∧ u.rename e ≤ z ∧ v.Cost z a := by
  obtain ⟨r⟩ := (inferInstance : Nonempty A.Route)
  obtain ⟨e, he, k⟩ := (w.via r).exists_apart (u.via r) (v.via r)
  let ρ : A.Renaming := ⟨e, by
    filter_upwards [he, w.safe] with _ he hw x hx
    exact he _ (hw hx)⟩
  have g : w.Cost (u.rename ρ) a := by
    intro z hz
    filter_upwards [h.rename ρ z hz, he.k_eq] with n g eq
    change (w.rename ρ).k n = w.k n at eq
    rwa [← eq]
  have c := Vertical.World.compat_of_apart (via_le hv r) (via_le g.le r) k
  let z := (v.via r).union ((u.rename ρ).via r) c
  refine ⟨ρ, ⟨z.k, z.good, ?_⟩, he, Vertical.World.le_union_right c, ?_⟩
  · filter_upwards [v.safe, Vertical.World.sub (Vertical.World.le_union_left c)] with _ hv hz x hx
    exact hz.osc.dom (hv hx)
  · intro b hb
    filter_upwards [g b hb, sub hv, v.good, k] with _ g hv good k
    exact g.imp fun _ g i => (g i).union hv good k

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
