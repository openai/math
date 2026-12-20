module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs

/-!
# Score API

Assume `[Label.Scored.API]`. Methods via dot notation, e.g.
`h.hi hd t` when `h : L.Scored D s` and `hd : D.Law`.

Additional lemmas with more dependencies:
* `Score.ChartAPI`: transport through chart shape operations
* `Score.EnergyAPI`: energy formula
-/

public section

open MeasureTheory OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.RADCOM.Label.Scored

-- Repeat the same prefix binding common parameters.
local macro "params " c:ident x:ident a:ident l:ident d:ident s:ident ", " p:term : term =>
  `(∀ {$c : Sheet} [Sheet.Ab $c] [Sheet.Length $c] [Sheet.Complete $c]
      {$x : Sheet.Ob $c} {$a : Type} [MeasurableSpace $a] [Nonempty $a]
      {$l : Label (Sheet.Ob.End $x) $a} {$d : Deg (Sheet.Cut $c) ℝ}
      {$s : $a → ℝ}, $p)

class API : Prop where
  full : params C X α L D s, L.Scored D s → D.Reg X.full
  deg_full : params C X α L D s, L.Scored D s → D.deg X.full = ∫ x, s x ∂L.law
  bdd : params C X α L D s, L.Scored D s → ∃ B : ℝ, ∀ ⦃U⦄, D.Reg U → D.deg U ≤ B
  le : params C X α L D s, L.Scored D s → D.Law → ∀ {U}, D.Reg U → U ≤ X.full

  H : params C X α L D s, L.Scored D s → ∀ t, D.H t = ∫ x, (s x - t)⁺ ∂L.law
  put : params C X α L D s, L.Scored D s → ∀ t,
    D.H t - D.deg X.full + t * len X.full = ∫ x, (t - s x)⁺ ∂L.law
  slope : params C X α L D s, L.Scored D s → D.slope.μ = L.law.map s
  opt_lt : params C X α L D s, L.Scored D s → ∀ t, D.Opt t (L.cut {x | t < s x})
  opt_le : params C X α L D s, L.Scored D s → ∀ t, D.Opt t (L.cut {x | t ≤ s x})
  lo : params C X α L D s, L.Scored D s → D.Law → ∀ t, D.lo t = L.cut {x | t < s x}
  hi : params C X α L D s, L.Scored D s → D.Law → ∀ t, D.hi t = L.cut {x | t ≤ s x}
  least : params C X α L D s, L.Scored D s → D.Law → ∀ {t U}, D.Opt t U → L.cut {x | t < s x} ≤ U
  greatest : params C X α L D s, L.Scored D s → D.Law → ∀ {t U}, D.Opt t U → U ≤ L.cut {x | t ≤ s x}
  event_bound : params C X α L D s, L.Scored D s → D.Law →
    ∀ {E U}, MeasurableSet E → D.Reg U → U ≤ L.cut E → ∀ t,
      D.score t U ≤ ∫ x in E, (s x - t)⁺ ∂L.law

  congr : params C X α L D s, L.Scored D s → ∀ {r}, Measurable r → s =ᵐ[L.law] r → L.Scored D r
  same : params C X α L D s, L.Scored D s → ∀ {D'}, D.Same D' → L.Scored D' s
  sameLabel : params C X α L D s, L.Scored D s → ∀ {Y : C.Ob} {M : Label Y.End α},
    L.Same M → M.Scored D s
  uniq : params C X α L D s, L.Scored D s → ∀ {r}, L.Scored D r → s =ᵐ[L.law] r
  map : params C X α L D s, L.Scored D s → ∀ {β : Type} [MeasurableSpace β]
    {f : α → β} {r}, Measurable f → Measurable r →
    s =ᵐ[L.law] (fun x => r (f x)) → (L.map f).Scored D r

  add : params C X α L D s, L.Scored D s → ∀ {D' r}, L.Scored D' r → D.Law → D'.Law →
    L.Scored (D + D') (fun x => s x + r x)
  mul : params C X α L D s, L.Scored D s → ∀ {c}, 0 ≤ c →
    L.Scored (D.map (fun x => c * x)) (fun x => c * s x)
  shift : params C X α L D s, L.Scored D s → ∀ c,
    L.Scored (D.shift c) (fun x => s x + c)
  charges : params C X α L D s, L.Scored D s → D.Law →
    ∀ {ι : Type} [Fintype ι] {E : ι → Set α} {w : ι → ℝ},
    (∀ i, MeasurableSet (E i)) → (∀ i, 0 ≤ w i) → ∀ z : ℝ,
    L.Scored
      (D.plus (fun U => (∑ i, w i * len (U ⊓ L.cut (E i))) + z * len U))
      (fun x => s x + (∑ i, (E i).indicator (fun _ => w i) x) + z)
  shifted : params C X α L D s, L.Scored D s → D.Law →
    ∀ {β : Type} [MeasurableSpace β] [Nonempty β] {f : α → β} {D' g},
    Measurable f → (L.map f).Shifted D D' g →
    L.Scored D' (fun x => s x + g (f x))

export API (full deg_full bdd le H put slope opt_lt opt_le lo hi least greatest
  event_bound congr same sameLabel uniq map add mul shift charges shifted)

end OAI.NumberTheory.BSD.RADCOM.Label.Scored
