module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.NarrowRay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldRecord
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
Copies of records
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

variable {e f : Set L}

lemma open_bit : w.Open (Raw.bit κ e) :=
  let ⟨r⟩ := (inferInstance : Nonempty A.Route)
  (Vertical.World.here_bit (w := w.via r) (t := 0) e).isOpen

lemma prepared_record : w.Prepared (A.record x e) :=
  let ⟨r⟩ := (inferInstance : Nonempty A.Route)
  ⟨Vertical.World.legal_record (w := w.via r) (x := x) (e := e),
    .of_forall fun _ _ => .bit _ _⟩

lemma Holds.extend (h : u.Holds x e) (k : u ≤ v) : v.Holds x e :=
  Afford.extend h k

lemma Holds.future (h : w.Holds x e) :
    ∀ᶠ v in w.future, ∀ r, (v.via r).Holds x e :=
  Has.future h

lemma Holds.of_free (h : v.Holds x e) (k : u.Free v) : u.Holds x e :=
  Afford.of_free h prepared_record k

variable [Engine]

lemma Holds.of_via (h : ∀ r, (w.via r).Holds x e) : w.Holds x e :=
  afford_of_via prepared_record h

lemma holds_back (h : ∀ᶠ v in w.future, ∀ r, (v.via r).Holds x e) :
    w.Holds x e :=
  let ⟨_, k, h⟩ := attained h
  (Holds.of_via h).of_free k

lemma Holds.full (h : w.Holds x e) : w.Full x (Raw.bit κ e) 0 :=
  full_back open_bit (h.future.mono fun _ k r => (k r).full)

lemma Holds.read (h : w.Holds x e) : w.Read x (Raw.bit κ e) 0 :=
  h.full.read open_bit

lemma Holds.realize (h : w.Holds (0, t) e) :
    ∃ v, w.Free v ∧ v.Live t (Raw.bit κ e) :=
  let ⟨_, c, k⟩ := Afford.buy h
  ⟨_, c, k.mono (fun _ k => Kit.live_bit (k (Set.mem_singleton _))),
    _, (h.extend c.le).full⟩

lemma Holds.future_live (h : w.Holds (0, t) e) :
    ∀ᶠ v in w.future, v.Live t (Raw.bit κ e) :=
  future_iff.mpr fun _ c =>
    let ⟨_, k, h⟩ := (h.extend c.le).realize
    ⟨_, k, fun _ z => h.extend z.le⟩

lemma holds_empty : w.Holds x ∅ :=
  Holds.of_via fun _ => Vertical.World.holds_empty

lemma holds_univ : w.Holds x Set.univ :=
  Holds.of_via fun _ => Vertical.World.holds_univ

lemma Holds.compl (h : w.Holds x e) : w.Holds x eᶜ :=
  holds_back (h.future.mono fun _ h r => (h r).compl)

lemma Holds.inter (h : w.Holds x e) (k : w.Holds x f) : w.Holds x (e ∩ f) :=
  holds_back ((h.future.and k.future).mono fun _ g r => (g.1 r).inter (g.2 r))

open Assembly
variable [Nontrivial N]

lemma convex_holds (w : A.World) (α : Apt N) (e) :
    Convex ℝ {v | w.Holds (α.site v) e} := by
  intro x hx y hy a b ha hb hab
  apply holds_back
  filter_upwards [Holds.future hx, Holds.future hy] with v h k r
  exact Law.convex_holds (d := (A.stage r).rawData) (v.via r) α e
    (x := x) (y := y) (h r) (k r) ha hb hab

lemma conditional (he : w.Holds x e)
    (h : ∃ r s, w.Compact r ∧ w.Compact s ∧ X = r + s * Raw.bit κ e)
    (k : ∃ r s, w.Compact r ∧ w.Compact s ∧ Y = r + s * Raw.bit κ e)
    (hr : w.Read x X b) (hs : w.Read x Y b) :
    w.Read x (X+Y) b := by
  obtain ⟨_, _, i, j, rfl⟩ := h
  obtain ⟨_, _, k, l, rfl⟩ := k
  refine read_back ?_ ?_
  · obtain ⟨r⟩ := (inferInstance : Nonempty A.Route)
    have here {Z} (h : w.Compact Z) : (w.via r).Here 0 Z :=
      ((Live.at_site (h.live 0)).via r).here
    have d := Vertical.World.here_bit (w := w.via r) (t := 0) e
    exact (((here i).add ((here j).mul d)).add ((here k).add ((here l).mul d))).isOpen
  · filter_upwards [he.future, i.future, j.future, k.future, l.future, hr.future, hs.future]
      with _ he i j k l hr hs r
    exact Law.conditional (d := (A.stage r).rawData) (he r)
      ⟨_, _, i r, j r, rfl⟩ ⟨_, _, k r, l r, rfl⟩ (hr r) (hs r)

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
