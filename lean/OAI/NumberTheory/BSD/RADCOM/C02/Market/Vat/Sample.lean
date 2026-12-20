module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Cask

/-!
# NA samples as frost reps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

variable {K : Type} [Field K] {D : Deck}

section
variable {L : Type} [Field L] {d : Aero.Inner K L}

def onBase (r : d.Rep D.S)
    (h : ∀ᶠ i in r.f, ∀ p q, i.price.dist (D.a.site p) (D.a.site q) = dist p q) :
    Frost D d where
  toRep := r
  fast p q := tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi])

end

variable [NumberField K] {B : TPM.Board D K} {u : Ultrafilter ℕ+}

open Config (Flavor)

lemma perfect {v : Flavor K} (h : v.na = true) (s : TPM.Sample B u v) :
    ∀ᶠ i in s.rep.f, ∀ p q, i.price.dist (D.a.site p) (D.a.site q) = dist p q :=
  eventually_map.mpr (.of_forall fun i p q => by
    simpa [h] using! i.2.dist p q)

def coldRep (s : TPM.Sample B u .cold) : Frost D (Inner.cold B.σ₀) :=
  onBase s.rep (perfect rfl s)

lemma coldSolid (s : TPM.Sample B u .cold) : (coldRep s).Solid := perfect rfl s

variable {v : FinPlace K}

def hotRep (s : TPM.Sample B u (.fin v)) : Frost D (Inner.fin v.2) :=
  onBase s.rep (perfect rfl s)

lemma hotSolid (s : TPM.Sample B u (.fin v)) : (hotRep s).Solid := perfect rfl s

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
