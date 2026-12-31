module

import OAI.NumberTheory.Langlands.FinPlace.Residue
public import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.Mixed
public import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.WDEulerOps
import OAI.NumberTheory.Langlands.EulerData.Algebra

/-!
Finite Euler rules from WD
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders

open FRep

variable [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {w : ℤ}

lemma rules [GeoAPI] [LocalWDTheory] : Rules ι F where
  iso g e v := by
    simp only [eulerData, (g.wd_iso (e.geometric_iff.mp g) e v).eulerRoots]
  prod g h v := by
    simp only [eulerData, (g.wd_prod h v).eulerRoots, WD.eulerRoots_prod, Multiset.map_add]
  good g _ hv := by
    simp only [eulerData, (g.wd_unramified hv).eulerRoots, g.wd_roots_frob_inv hv]
  tate g a v := by
    simp only [EulerData.roots_translate, eulerData, (g.wd_tate a v).eulerRoots,
      WD.eulerRoots_tate, Multiset.map_map, Function.comp_def, map_mul, map_zpow₀,
      map_natCast, LocalWeil.q_eq, FinPlace.resCard_comp,
      ← Int.cast_neg, Complex.cpow_intCast]


end OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders
