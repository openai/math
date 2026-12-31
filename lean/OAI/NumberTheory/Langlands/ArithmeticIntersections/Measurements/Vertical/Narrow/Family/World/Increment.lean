module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.NarrowRay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Diag
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReading
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReflect

/-!
Increment via fine stock purchases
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

lemma upgrade [Process] [Helpers] (hx : w.Open X) {d : ℝ}
    (h : ∀ a, a < b → ∀ q, w.Afford (A.step x X a q) d) :
    ∃ v, w.Cost v d ∧ v.Read x X b := by
  obtain ⟨c, _, hc, ct⟩ := exists_seq_strictMono_tendsto b
  choose v k stock using fun i => (h _ (hc i) (fine i)).buy
  have ε (z) (hz : z < b) (q) : ∀ᶠ i in atTop, (v i).Has (A.step x X z q) := by
    filter_upwards [ct.eventually (lt_mem_nhds hz), fine_dvd q] with i hi hf
    obtain ⟨n, rfl⟩ := hf
    have l := hx.extend (k i).le
    apply afford_of_via l.step
    intro r
    have t : ((v i).via r).Has ((A.stage r).step x X (c i) (fine i)) :=
      Vertical.World.Afford.of_stock (stock i)
    exact (t.step_multiple (l.via r) n).step_lower (le_of_lt hi)
  let : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
  obtain ⟨g, k, f⟩ := ((diag_cost (.of_forall k)).and
    (eventually_countable_forall.mpr fun i : {z : ℚ // (z:ℝ) < b} × ℚ≥0 =>
      diag_has (ε _ i.1.property i.2))).exists
  rw [diag_const] at k
  exact ⟨_, k, Read.of_rat (hx.extend k.le) fun z hz q => f (⟨z, hz⟩, q)⟩
open Assembly
variable [Engine] [Nontrivial N]

lemma coreLaw [WideAPI A] : CoreLaw A.data where
  toBaseLaw := baseLaw
  vertical h _ hc := vertical h hc
  increment := by
    intro w t x hx a s hn hs f g hg hz d hd
    change A.World at w
    change w.Live t x at hx
    refine upgrade hx.isOpen (fun b hb q => ?_)
    obtain ⟨k, hk, hk'⟩ := hz
    obtain ⟨v, c, l, h⟩ := attained (hx.future.and (hx.convoy a))
    refine Afford.of_free ?_ hx.isOpen.step c
    have o := hx.isOpen.extend c.le
    refine afford_of_via o.step (fun r => ?_)
    have rays : ∀ i ∈ s, (v.via r).Ray a x i := by
      intro i hi
      obtain ⟨_, e⟩ := hs i hi
      exact ⟨_, fun _ z => h r _ (e _ z)⟩
    obtain ⟨_, cost, k⟩ := CoreLaw.increment (d := (A.stage r).rawData)
      (l r) hn rays f (h r _ hg) ⟨_, h r _ hk, hk'⟩ hd
    exact Vertical.World.Cost.afford cost (o.via r).legal_step (k _ hb q)

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
