module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Stamp

/-!
Canonical stamp folio (scope of an arc).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W}
    (u : Arc e g) {F : Face}

abbrev Arc.Post (u : Arc e g) (F : Face) :=
  Folio u.helm (a.stamp F).batch (o.stamp F).batch

lemma Arc.post (h : e.Matches F) : Nonempty (u.Post F) := by
  classical
  unfold Link.Matches at h
  let p i (t : u.helm.Fair i) (b : (u.helm.foot i t).lens.Pkt Grade) :=
    b.left = (a.stamp F).batch i ∧ ∀ᶠ j in (e.b.over i).f, b.right j = (o.stamp F).batch j
  refine ⟨⟨fun i t => if w : ∃ b, p i t b then w.choose else
    .single ⟨0, _, _, (u.helm.foot i t).lens.unit⟩, ?_⟩⟩
  filter_upwards [h] with i v
  intro t
  have w : ∃ b, p i t b := v t.good
  simp only [dite_eq_left w]
  exact w.choose_spec

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
