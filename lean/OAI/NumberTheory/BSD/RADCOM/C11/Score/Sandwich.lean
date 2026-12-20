module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Column

public section
namespace OAI.NumberTheory.BSD.RADCOM.Label
open Sheet MeasureTheory Filter
open scoped Topology

variable {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}
variable {α : Type} [MeasurableSpace α]

structure Sandwich (L : Label X.End α) (D : Deg C.Cut ℝ) (lo hi : α → ℝ) : Prop where
  lower : (∫ x, lo x ∂L.law) ≤ D.deg X.full
  event {E} : MeasurableSet E → D.deg (L.cut E) ≤ ∫ x in E, hi x ∂L.law
  bound {U} : D.Reg U → ∀ t, D.score t U ≤ ∫ x, (hi x - t)⁺ ∂L.law

namespace Sandwich

local macro "params " c:ident x:ident a:ident l:ident ", " p:term : term =>
  `(∀ {$c : Sheet} [Sheet.Ab $c] [Sheet.Length $c] [Sheet.Complete $c]
      {$x : Sheet.Ob $c} {$a : Type} [MeasurableSpace $a] [Nonempty $a]
      {$l : Label (Sheet.Ob.End $x) $a}, $p)

class API : Prop where
  of_scored : params C X α L, ∀ {D s}, L.Scored D s → L.Sandwich D s s
  of_tight : params C X α L,
    ∀ {S : Shell C} {c : Chart S ℝ} {A B B' : S.F} {Y Y' : C.Ob}
      {M : Label Y.End α} {M' : Label Y'.End α} {lo hi f g},
      c.Law → L.Integral c A →
      c.Tight B A f → f.Epi → M.Intertwines L f → M.Scored (c.D B) lo →
      c.Tight A B' g → g.Mono → L.Intertwines M' g → M'.Scored (c.D B') hi →
      L.Sandwich (c.D A) lo hi
  scored_limit : params C X α L,
    ∀ {S : Shell C} {c : Chart S ℝ} {A : S.F} {s : α → ℝ} {l : Filter ℕ} [l.NeBot]
      (D : ℕ → Deg C.Cut ℝ) (w : ℕ → ℝ) (lo hi : ℕ → α → ℝ),
      c.Law → L.Integral c A → Measurable s → Integrable s L.law →
      (∀ᶠ n in l, 0 < w n) →
      (∀ U, c.Reg A U → (∀ᶠ n in l, (D n).Reg U) ∧
        Tendsto (fun n => w n * (D n).deg U) l (𝓝 (c.deg A U))) →
      (∀ᶠ n in l, Integrable (lo n) L.law ∧ Integrable (hi n) L.law) →
      Tendsto (fun n => ∫ x, |w n * lo n x - s x| ∂L.law) l (𝓝 0) →
      Tendsto (fun n => ∫ x, |w n * hi n x - s x| ∂L.law) l (𝓝 0) →
      (∀ᶠ n in l, L.Sandwich (D n) (lo n) (hi n)) →
      L.Scored (c.D A) s

export API (of_scored of_tight scored_limit)

end Sandwich
end OAI.NumberTheory.BSD.RADCOM.Label
