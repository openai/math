module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Harness
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Arrival

/-!
# A script roster

Per cell of the joint crate, select addresses across the Arc.
Leads are the simultaneous choices (with the given cell retained
on the left). A roster determines legs and script spine.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel


variable [Fuel]
variable {δ : ℝ} {t : Tour c u}


namespace Tour

inductive Lead (t : Tour c u) : c.D.Index a → Type
  | matched {v w} (k : t.Harness v w) : Lead t v.tag.1

namespace Lead

omit [GeneralizedBooleanAlgebra M] in
lemma exists_at (t : Tour c u) (i) : Nonempty (t.Lead i) := by
  obtain ⟨⟨v,p⟩⟩ := Address.nonempty c.D.d i
  obtain ⟨_,⟨k⟩⟩ := t.harnessable ⟨v,p⟩
  exact ⟨.matched k⟩

@[instance_reducible] def choice : ∀ {i}, t.Lead i → c.D.Options a i
  | _,.matched (v := v) _ => v.tag.2

abbrev left {i} (l : t.Lead i) : c.D.Tag a := ⟨_,l.choice⟩

@[instance_reducible] def right : ∀ {i}, t.Lead i → c.D.Tag o
  | _,.matched (w := w) _ => w.tag


@[instance_reducible]
def jointPair (W : u.Awake (x.F ∪ y.F) (joint r)) :
    ∀ {i} (l : t.Lead i), PairCell W (decode l.left.1) (decode l.right.1)
  | _,.matched k => k.pair W


variable [Db.Law]

@[instance_reducible]
def marker (h : t.Good δ) :
    ∀ {i} (_ : t.Lead i), Marker a o g x.F y.F
  | _,.matched k => h.mark k

end Lead

abbrev root (t : Tour c u) : t.Lead t.left.key.tag.1 :=
  .matched (.base t.moon t.pitch)

abbrev Roster (t : Tour c u) := ∀ i, t.Lead i
abbrev HasRoot (r : t.Roster) := r _ = t.root

omit [GeneralizedBooleanAlgebra M] in
lemma roster (t : Tour c u) : ∃ r : t.Roster, HasRoot r := by
  classical
  exact ⟨Function.update (fun i => (Lead.exists_at t i).some) _ t.root, Function.update_self ..⟩

variable [Db.Law] (h : t.Good δ)

namespace Roster

abbrev marks (r : t.Roster) i := (r i).marker h

lemma narrow (r : t.Roster) i : ‖(r.marks h i).displacement‖ < δ := by
  unfold marks
  obtain ⟨k⟩ := r i
  exact h.narrow_mark k

lemma rent {r : t.Roster} (p : HasRoot r) :
    ∃ w, r.marks h t.left.key.tag.1 = .rent t.booking.main w := by
  rw [marks,p]
  exact ⟨_,rfl⟩


variable [S.Pulls] [a.U.CI] [o.U.CI] (W : u.Awake (x.F ∪ y.F) (joint r))

abbrev spine (l : t.Roster) : Spine c.D e where
  part i := (l i).choice
  right i := (l i).right
  start i := ((l i).jointPair W).signal

end Roster

variable [S.Pulls] [a.U.CI] [o.U.CI] (W : u.Awake (x.F ∪ y.F) (joint r))

structure Receipts (t : Tour c u) (l : t.left.Log) (k : t.right.Log) : Prop where
  left : t.left.Posted l
  right : t.right.Posted k
  pays : PaySrc (l.map (journey e x.F y.F).h) k (t.root.jointPair W).signal

lemma valid_spine {l k} (v : Receipts W t l k) {z : t.Roster} (p : HasRoot z) :
    (z.spine W).Valid c.Ω (h.left.base l) (h.right.base k) := by
  refine ⟨h.left.valid v.left,h.right.valid v.right,?_,?_, wake_bound t.wx.top,
    wake_bound W,fun i => ((z i).jointPair W).fits,?_⟩
  · exact congrArg Lead.left p
  · exact congrArg Lead.right p
  · change PaySrc _ _ ((z t.left.key.tag.1).jointPair W).signal
    rw [p]
    exact v.pays

end Tour
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
