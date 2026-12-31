module

public import OAI.NumberTheory.Langlands.Prior
public import OAI.NumberTheory.Langlands.Profile.StrictCover
public import OAI.NumberTheory.Langlands.BraidPrep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Cost
import OAI.NumberTheory.Langlands.FundamentalCurve.Lie
import OAI.NumberTheory.Langlands.Profile.CoverLimits

/-!
# Braid depth statement with inclusive width at zero prior

For regular profiles—including smooth ones, cf. `smooth`. Use
`braidCost`, cokernel in the **saturated packet** definition.
See also `HaveContactGuard`: prior allowed, both saturated presentation
and ordinary slot presentation; width *broad* for all.

`depthFee`: pressure in (20.4), using closed roofs (also works without
smoothness). Use `depthFee_caps` and `depthFee_finite` to read actual
stabilized length at the specified fee.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open FundamentalCurve.Contact TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [T2Space G] [IsTopologicalGroup G]
  (A B : Profile G)

/-- (20.4) pressure integrand. -/
def depthFee : Profile G := (A.isRoof_upper B).profile

theorem depthFee_caps : Caps A B (A.depthFee B) := by
  intro a z ha hb
  have : (z, scale a * (A a + B (a*z))) ∈ upper A B :=
    (A.mem_upper B).mpr ⟨_,A.shadow_mem ha,_,B.shadow_mem hb,by simp⟩
  exact (A.isRoof_upper B).le_roof this

/-- For continuous profiles the supremum formula. -/
theorem depthFee_le (ha : Continuous A) (hb : Continuous B) (z) {t : ℝ} :
    A.depthFee B z ≤ t ↔
    0 ≤ t ∧ ∀ a ∈ tsupport A, a*z ∈ tsupport B →
      scale a * (A a + B (a*z)) ≤ t := by
  have hs {C : Profile G} (hc : Continuous C) {a} (hx : a ∈ tsupport C) :
      (a, C a) ∈ C.shadow :=
    closure_minimal (s := Function.support C)
      (fun x hx => C.shadow_mem ((C.nonneg x).lt_of_ne hx.symm))
      (isClosed_closure.preimage (continuous_id.prodMk hc)) hx
  constructor
  · intro h
    refine ⟨((A.depthFee B).nonneg z).trans h,fun a hx hy => ?_⟩
    have : (z, scale a * (A a + B (a*z))) ∈ upper A B :=
      (A.mem_upper B).mpr ⟨_,hs ha hx,_,hs hb hy,by simp⟩
    exact ((A.isRoof_upper B).le_roof this).trans h
  · rintro ⟨ht,h⟩
    by_contra! hn
    have hx : (z, A.depthFee B z) ∈ upper A B :=
      (A.isRoof_upper B).roof_mem (ht.trans_lt hn)
    obtain ⟨x,hx,y,hy,he⟩ := (A.mem_upper B).mp hx
    rw [Prod.mk.injEq] at he
    have ey : x.1*z = y.1 := by rw [← he.1, mul_inv_cancel_left]
    apply hn.not_ge
    rw [← he.2]
    refine le_trans ?_ (h x.1 (A.fst_shadow hx) (ey.symm ▸ B.fst_shadow hy))
    rw [ey]
    exact mul_le_mul_of_nonneg_left (add_le_add (A.le_of_shadow hx ha.continuousAt)
      (B.le_of_shadow hy hb.continuousAt)) (scale_pos _).le

theorem depthFee_finite [CompactSpace G] {μ} (h : FiniteOffOne μ)
    (hd : Disjoint (tsupport A) (tsupport B)) :
    (A.depthFee B).fee μ < ⊤ := by
  apply fee_lt_top h
  intro hx
  obtain ⟨p,hp,he⟩ := (A.isRoof_upper B).tsupport_profile hx
  obtain ⟨x,hx,y,hy,rfl⟩ := (A.mem_upper B).mp hp
  have he : x.1 = y.1 := inv_mul_eq_one.mp he
  exact Set.disjoint_left.mp hd (A.fst_shadow hx) (he.symm ▸ B.fst_shadow hy)

end OAI.NumberTheory.Langlands.Profile

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {r} {t : Tape P r} (l : t.Label G) (w : ℝ)

/-- Zero-prior braid cokernel (saturated presentation). -/
def braidCost (A E : Profile G) : R.C :=
  ((t.T w).sat (l.kernel w A) ⊔ (t.T w).sat (l.kernel w E)).quot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower.Level Contact

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {q : LieQuotient T.K}
  [SecondCountableTopology T.K] [(lie q).CompactLaws]
  {r} {t : Tape B.P r}

structure BraidDepth (l : t.Label (lie q).K) (w : ℝ) (A E : Profile (lie q).K) : Prop where
  torsion : IsTorsion (l.braidCost w A E)
  trace (v) (e : (B.compact v).Eval) (d) :
    e.trace (l.braidCost w A E) d =
      e.tapeOverlap (B.compact v).canSpec l w d A E
  loss (v) (e : (B.compact v).Eval) :
    e.loss (l.braidCost w A E) = ENNReal.ofReal t.mult *
      (A.crossing E).fee ((lie q).contact ((lie q).compactPt v e))
  done (v) (e : (B.compact v).Eval) {U}
    (hc : Caps A E U) {d} (h0 : 0 ≤ d)
    (hu : U.fee ((lie q).contact ((lie q).compactPt v e)) ≤ ENNReal.ofReal d) :
    e.Done (l.braidCost w A E) d

structure BraidAt (l : t.Label (lie q).K) : Prop where
  smooth {A} : IsGroupTest A.toFun → l.RegularLsc A
  depth {A E} (ha : l.Regular A) (he : l.Regular E)
    (hd : Disjoint (Function.support A) (Function.support E))
    {w} (hw : A.mass + E.mass ≤ w) : BraidDepth l w A E

class HaveBraidDepth : Prop extends HaveContactGuard where
  atTape {B : Base} [B.Valid] {T : Tower B} [T.Valid] {q : LieQuotient T.K}
    {r} {t : Tape B.P r} {l : t.Label (lie q).K} : (lie q).IsTape l → BraidAt l

theorem braidDepth [BraidPrepTheory] [HaveContactGuard] : HaveBraidDepth where
  atTape hl :=
    { smooth := (braidPrep hl.speaks).smooth
      depth := by
        intro A E ha he hd w hw
        have h0 := (add_nonneg A.mass_nonneg E.mass_nonneg).trans hw
        have rat := ha.kernel_rat hl.label hl.tape h0
        have rat' := he.kernel_rat hl.label hl.tape h0
        refine ⟨hl.torsion_record hd hw ?_,fun v e d => Tape.Label.trace_record ?_ e
          (HaveLevelContact.ratContact _ _) d, hl.loss_record hd hw ?_,hl.done_record hd hw ?_⟩
        all_goals exact ⟨rat,rat',⟨.refl _⟩⟩ }

end OAI.NumberTheory.Langlands.FundamentalCurve
