module

public import OAI.NumberTheory.Langlands.WeightMonodromy.PeriodBounds
public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.WD.SquareCriterion
public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
import OAI.NumberTheory.Langlands.FRep.FactorBounds
import OAI.NumberTheory.Langlands.GoodPrimeTrace
import OAI.NumberTheory.Langlands.FRep.Weight
import OAI.NumberTheory.Langlands.FRep.Range
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.WDTate
import OAI.NumberTheory.Langlands.WD.EndExact
import OAI.NumberTheory.Langlands.RootsExact
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# The square argument at coefficient places

The period estimate gives a bound on WD coinvariant eigenvalues of the
tensor square. Actually we apply it separately to simple constituents
of the square (all have exactly twice the weight); right exactness
passes the bound to the whole square. This avoids needing semisimplicity
of the tensor square.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open WeilDegree

namespace WD

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

lemma SES.roots_coinv_le {A B C : WD k W} (e : A.SES B C) (g : W) :
    B.coinv.roots g ≤ A.coinv.roots g + C.coinv.roots g := by
  obtain ⟨i,π,h⟩ := e
  rw [h.shortExact_mapCoinv_ker.ses.roots, i.mapCoinv.ses_ker_range.roots]
  exact add_le_add (le_add_self) le_rfl

end WD

namespace WeightMonodromy

variable [PeriodRings] [LocalWDData] [GeoAPI] [LocalWDTheory]
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}

lemma wd_of_simple_factors (hg : X.Geometric) (v : FinPlace F)
    (P : WD (QpBar p) (LocalWeil v.Comp) → Prop)
    (zero : ∀ D, D.r.dim = 0 → P D)
    (ext : ∀ A B C, A.SES B C → P A → P C → P B)
    (simple : ∀ Y : FRep _ _, Y.IsSubquotient X → Y.Geometric → Y.Simple → P (Y.wd v)) :
    P (X.wd v) := by
  refine FRep.of_simple_factors (fun Y => P (Y.wd v)) X ?_ ?_ ?_
  · exact fun Y sq hd => zero _ (((hg.of_subquotient sq).wd_dim v).trans hd)
  · exact fun Y sq hs => simple _ sq (hg.of_subquotient sq) hs
  · intro A B C e sq
    have h := hg.of_subquotient sq
    obtain ⟨ha,hc⟩ := e.geometric h
    exact ext _ _ _ (ha.wd_SES h hc e v)

variable [GoodPrimeTheorem] [PeriodBounds]

lemma coeffCoinvBound (hg : X.Geometric) (he : X.Effective) (α : ℕ)
    (hw : X.GoodWeight (2 * α))
    (v : FinPlace F) (hv : v.p.val = p) (g : LocalWeil v.Comp) (hp : 0 < deg g) :
    ∀ x ∈ (X.wd v).coinv.roots g,
      IsIntegral ℤ x ∧ AllNormLe x ((v.q : ℝ) ^ (deg g * (α : ℤ))) := by
  refine wd_of_simple_factors hg v (fun D => ∀ x ∈ D.coinv.roots g,
    IsIntegral ℤ x ∧ AllNormLe x ((v.q : ℝ) ^ (deg g * (α : ℤ)))) ?_ ?_ ?_
  · intro D hd
    have := D.ses_range_coinv.dim
    rw [Multiset.card_eq_zero.mp ((D.coinv.card_roots g).trans (by omega))]
    simp
  · intro A B C e ha hc x hx
    exact (Multiset.mem_add.mp (Multiset.mem_of_le (e.roots_coinv_le g) hx)).elim (ha x) (hc x)
  · intro Y sq hy hs
    have h := GoodPrimeTheorem.simple hy hs
    obtain ⟨w,e⟩ := h.weight_int
    have eqw := (h.goodWeight e).unique (hw.of_isSubquotient sq) hs.dim_pos
    have ey := he.of_subquotient hg sq
    obtain ⟨E,hb⟩ := h.integralBound ey (IsAlgClosed.lift (R := ℚ)).toRingHom
    have : (Y.arithWeight : ℝ) / 2 = α := by
      rw [e, eqw]; push_cast; ring
    rw [this] at hb
    exact PeriodBounds.bound hy hs ey hb v hv g hp

lemma coeffSquare (hg : X.Geometric) (hs : X.Simple) (he : X.Effective)
    (v : FinPlace F) (hv : v.p.val = p) (g : LocalWeil v.Comp) (hp : 0 < deg g) :
    (X.wd v).SquareBound g X.arithWeight ∧
    ∀ x ∈ ((X.wd v).tensor (X.wd v)).coinv.roots g, IsIntegral ℤ x := by
  have h := GoodPrimeTheorem.simple hg hs
  obtain ⟨w,e⟩ := h.weight_nat he
  have hw := h.goodWeight (w := w) (by simpa)
  have hb := coeffCoinvBound (hg.tensor hg) (he.tensor he hg hg) w
    (by rw [two_mul]; exact hw.tensor hw) v hv g hp
  rw [(hg.wd_tensor hg v).coinv.roots] at hb
  refine ⟨fun x hx => ?_, fun x hx => (hb x hx).1⟩
  rw [LocalWeil.q_eq, v.resCard_comp,
    show (deg g : ℝ) * X.arithWeight = ((deg g * w : ℤ) : ℝ) by rw [e]; push_cast; rfl,
    Real.rpow_intCast]
  exact (hb x hx).2

theorem coeffSimple [WD.SquareCriterion] (hg : X.Geometric) (hs : X.Simple) (he : X.Effective)
    (v : FinPlace F) (hv : v.p.val = p) :
    (X.wd v).Pure X.arithWeight ∧
    ∀ g : LocalWeil v.Comp, 0 < deg g → ∀ x ∈ (X.wd v).r.roots g, IsIntegral ℤ x := by
  constructor
  · obtain ⟨b,r⟩ := he.exists_htRange
    have hp : 0 < deg (frob (LocalWeil v.Comp)) := by simp
    refine WD.pure_of_squareBound _ _ b hp (coeffSquare hg hs he v hv _ hp).1 ?_
    have h := (coeffSquare (hg.dual.tate b) (hs.dual.twist _) (r.effective_dual_tate hg)
      v hv _ hp).1
    have ew : ((X.dual.tate b).arithWeight : ℝ) = 2 * b - X.arithWeight := by
      rw [hg.dual.arithWeight_tate hs.dual.dim_pos.ne', hg.arithWeight_dual]
      push_cast; ring
    have e := (hg.dual.wd_tate b v).trans ((hg.wd_dual v).tate b)
    rwa [ew, WD.SquareBound, (e.tensor e).coinv.roots] at h
  · exact fun g hp => WD.isIntegral_of_square _ hp (coeffSquare hg hs he v hv g hp).2

end WeightMonodromy
end OAI.NumberTheory.Langlands
