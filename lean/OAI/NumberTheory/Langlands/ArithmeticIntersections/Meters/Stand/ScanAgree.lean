module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ScanAPI

/-!
# Agreement along the ultrafilter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]


open Measurements Patchwork Epoch Filter
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {N D : Type} [Finite D] {r : Epoch p N}
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C (Shelf D)} [L.Law]

namespace Stand

variable {w : Stand L r} {k : w.film.price.Recovery}

omit [Finite D] in
private lemma le_of_agree (R : w.film.Results) {A} {x y : w.film.charts A}
    (h : ∀ᶠ s in haze.f, x.strip.patch s = y.strip.patch s) :
    k.map x ≤ k.map y := by
  apply k.order
  intro J hJ
  have e : x.strip.val (aid _) y.strip J = y.strip.val (aid _) y.strip J := by
    apply nlim.congr (.of_forall fun _ => rfl)
    filter_upwards [h] with i hi
    rw [Film.Strip.raw, Film.Strip.raw, Film.Strip.block, hi]
    rfl
  have b : w.film.price x (aid _) y J = w.film.price y (aid _) y J :=
    congrArg (fun z => (expAt J z).toReal) e
  rw [Charts.Price.Q, b, R.good.partner y hJ, div_self A.dim_pos.ne']


lemma Scans.agree (H : w.Scans k) (R : w.film.Results)
    (A : Row L.cat) {x y : r.Clip A.lLab.flat}
    (hx : r.Tame norming x) (hy : r.Tame norming y)
    (h : ∀ᶠ z in haze.f, x z = y z) :
    w.point k A x = w.point k A y := by
  have a : ∀ᶠ s in haze.f, (w.scan A x).strip.patch s = (w.scan A y).strip.patch s := by
    unfold scan
    rw [frame_exact (w := w) (H.admissible A hx), frame_exact (w := w) (H.admissible A hy)]
    filter_upwards [h] with s hs
    change (w.slate A x).patch s = (w.slate A y).patch s
    simp only [slate, rebate, hs]
  exact le_antisymm (le_of_agree R a) (le_of_agree R (a.mono fun _ => Eq.symm))

end Stand
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
