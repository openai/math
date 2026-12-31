module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Certificate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Word
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Base
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldSight

/-!
Verifying positive certificates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

open Assembly Model

namespace Family.World

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

variable {c : ℝ} {α : Apt N} {C : Cell Plane} {I : Set ℝ}

private lemma Sight.route (h : w.Sight I X) (r) : (w.via r).Sight I X := h

lemma Sight.extend (h : w.Sight I X) (d : w ≤ v) : v.Sight I X :=
  let ⟨r⟩ := (inferInstance : Nonempty A.Route)
  (h.route r).extend (via_le d r)

lemma Sight.at_site (h : w.Sight I X) (k : t ∈ I) : w.LiveAt t X :=
  let ⟨r⟩ := (inferInstance : Nonempty A.Route)
  (h.route r).liveAt k

variable [Engine] [Nontrivial N]

lemma Cut.low (h : w.Cut t b c X Y) : w.Right t Y b c := by
  intro s hs
  apply val_back (h.below.at_site hs)
  filter_upwards [future_free, eventually_countable_forall.mpr fun k => Val.future (h.right k)]
    with _ e g r
  exact ((h.below.extend e.le).route r).right (fun k => g k r) s hs

lemma Cut.high (h : w.Cut t b c X Y) : w.Left t (X-Y) b c := by
  intro s hs
  apply val_back (h.above.at_site hs)
  filter_upwards [future_free, eventually_countable_forall.mpr fun k => Val.future (h.left k)]
    with _ e g r
  exact ((h.above.extend e.le).route r).left (fun k => g k r) s hs

variable [Sound A] {U : Model A.data} [Good U] {x : U.A w t}

omit [Nontrivial N] [Engine] in
private lemma ray_lin {f g : Price} (h : w.Live t X)
    (k : ∀ n : ℕ, w.Secured α X (g + (n:ℝ) • f)) :
    w.Ray α X f := by
  refine ⟨g, fun r hr => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have i : r ∈ segment ℝ 0 (n:ℝ) := by
    rw [segment_eq_uIcc]; exact Set.mem_uIcc_of_le hr hn.le
  obtain ⟨a, b, ha, hb, e, rfl⟩ := i
  have j : w.Secured α X g := by simpa using k 0
  rw [show g + (a • (0:ℝ) + b • (n:ℝ)) • f = a • g + b • (g + (n:ℝ) • f) by
    rw [smul_zero, zero_add, smul_add, smul_assoc, ← add_assoc, ← add_smul, e, one_smul]]
  exact BaseLaw.convex_secured (d := A.data) h α j (k n) ha hb e

lemma Placed.on (h : w.Placed t X α C) (x : U.A w t) (hx : Word X x) :
    (U.cuts w t α).On C x := by
  refine (Good.on_band ..).mpr fun n => ?_
  obtain ⟨_, _, _, l, r, F, k⟩ := h.2 n
  obtain ⟨z, cp⟩ := hx.band l.low l.high r.low r.high α
  rw [← z.eq, Good.on_val cp t α C F.walls F.normal F.region_eq F.gap]
  intro f hf
  obtain ⟨_, k⟩ := k f hf
  exact ray_lin z.live k

theorem Certificate.check (h : w.Certificate t X α C Y) (hx : Word X x) :
    Word Y ((U.cuts w t α).proj C x) := by
  obtain ⟨_, hs, c, f, p, e, rfl⟩ := h
  let z D := U.val w t (f D)
  have hz : ∀ D ∈ _, Word (f D) (z D) := fun D i => ⟨(p D i).1, rfl⟩
  rw [(hx.eq_iff (Word.sum hz)).mpr e, map_sum, Finset.sum_eq_single_of_mem C c]
  · rw [((p C c).on _ (hz C c)).proj_eq]
    exact hz C c
  · exact fun D i j => ((p D i).on _ (hz D i)).disjoint (hs.disjoint i c j)

end Family.World

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
