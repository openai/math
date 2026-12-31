module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime

/-!
# Specialization excess formula

Proof of the API, for arbitrary arithmetic. Also `excess_pair` + `excess_arrow`
for the precise manuscript statement, and the comparison of coprimality formulations.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {A B : R.Bundle}

section Cut
variable (f : Mor A.obj B.obj) {X : A.Cut} {Y : B.Cut}
  (hx : A.Rational X) (hy : B.Rational Y)
include hx hy

private theorem fiber :
    B.fiber (f.push (A.sat X) ⊔ B.sat Y) = (A.map B f).push X ⊔ Y := by
  rw [B.fiber_sup, A.fiber_push B, hx.fiber_sat, hy.fiber_sat]

private theorem le_sat :
    f.push (A.sat X) ⊔ B.sat Y ≤ B.sat ((A.map B f).push X ⊔ Y) :=
  ((hx.push B f).sup hy).le_sat_iff.mpr (fiber f hx hy).le

private theorem torsion : IsTorsion (A.defect B f X Y) := by
  have hz := (hx.push B f).sup hy
  unfold Bundle.defect
  apply (hz.subbundle.fiber_eq_top _).mp
  rw [hz.subbundle.fiber_pull B, hz.subbundle_map, fiber f hx hy]
  exact top_unique (Mor.push_le_iff.mp (by simp))

private theorem degree :
    R.deg (A.defect B f X Y) =
    (B.d ((A.map B f).push X ⊔ Y)).toReal + (A.d (X ⊓ (A.map B f).pull Y)).toReal -
      (A.d X).toReal - (B.d Y).toReal := by
  rw [Bundle.defect, R.deg_quot, R.deg_pull, Sb.range_incl, (Sb.incl_monic _).ker, R.deg_bot,
    inf_eq_left.mpr (le_sat f hx hy)]
  rw [((hx.push B f).sup hy).d_eq, (hx.inf (hy.pull A f)).d_eq, hx.d_eq, hy.d_eq,
    hx.sat_inf (hy.pull A f), hy.sat_pull A]
  simp only [EReal.toReal_coe]
  linarith [R.deg_exchange f (A.sat X) (B.sat Y)]

end Cut

private theorem quotient (v : Place R) (a b : ℝ) {X : R.C} (S : Sb X) :
    R.deg (v.reduce a b S.quot) =
      R.deg (v.reduce a b X) - R.deg ((v.reduce a b).sub S).obj :=
  (R.deg_iso ((v.reduce_rightExact a b).quotComp_isIso S).iso).symm.trans (R.deg_quot _)

private theorem local_quot (v : Place R) (a b : ℝ) {Z : B.Cut} (hz : B.Rational Z)
    {U : Sb B.obj} (h : U ≤ B.sat Z) :
    v.len (v.reduce a b ((B.sat Z).incl.pull U).quot) =
      width a b * R.rank Z.obj - v.len ((v.reduce a b).sub U).obj := by
  rw [Place.len, quotient, sub_div]
  rw [v.deg_reduce, ← B.rank_fiber, hz.fiber_sat,
    mul_assoc, mul_div_cancel_left₀ _ v.weight_pos.ne']
  rw [← R.deg_push_of_monic (v.monic_reduce_incl a b _ hz.isSat.2),
    ← (v.reduce_rightExact a b).sub_push, Mor.push_pull, Sb.range_incl, inf_eq_left.mpr h]
  rfl

private theorem len_defect (v : Place R) (a b : ℝ)
    (f : Mor A.obj B.obj) {X : A.Cut} {Y : B.Cut} (hx : A.Rational X) (hy : B.Rational Y) :
    v.len (v.reduce a b (A.defect B f X Y)) =
    width a b * R.rank ((A.map B f).push X ⊔ Y).obj -
    v.len (((v.reduce a b).map f).push (v.spRat a b A X) ⊔ v.spRat a b B Y).obj := by
  rw [Bundle.defect, local_quot v a b ((hx.push B f).sup hy) (le_sat f hx hy),
    (v.reduce_rightExact a b).sub_sup, (v.reduce_rightExact a b).sub_push]
  rfl

public instance (R : Arith) : R.Excess where
  defect_torsion := torsion
  deg_defect := degree
  excessMap_eq_len s _ a b _ _ f _ _ hx hy := by
    rw [len_defect _ a b f hx hy,s.excessMap_eq,s.sp_eq_spRat a b hx,s.sp_eq_spRat a b hy]

/-! ### Manuscript statement (rational specializations only) -/

namespace Place

/-- Numerator contains denominator; quotient has indicated length, nonnegative. -/
public structure QuotLen (v : R.Place) {T : R.C} (X Y : Sb T) (r : ℝ) : Prop where
  le : Y ≤ X
  eq : v.len (X.incl.pull Y).quot = r
  nonneg : 0 ≤ r

private theorem quotientLen (v : R.Place) {T : R.C} [IsTorsion T] {X Y : Sb T} {r : ℝ}
    (h : Y ≤ X) (e : v.len X.obj - v.len Y.obj = r) : v.QuotLen X Y r := by
  subst r
  refine ⟨h, ?_, sub_nonneg.mpr (div_le_div_of_nonneg_right
    (R.deg_strictMono.monotone h) v.weight_pos.le)⟩
  rw [len, R.deg_quot,R.deg_pull,Sb.range_incl,inf_eq_left.mpr h,
    X.incl_monic.ker,R.deg_bot,zero_add,sub_div]
  rfl

end Place

variable {ι : Type*} (v : ι → R.Place)
  (cop : Pairwise (fun i j => (v i).Coprime (v j))) (a b : ι → ℝ)

include cop

private theorem bound (f : Mor A.obj B.obj)
    {X : A.Cut} {Y : B.Cut} (hx : A.Rational X) (hy : B.Rational Y) :
    let g := A.map B f
    ∃ e : ι → ℝ,
      (∀ i, let x := (v i).spRat (a i) (b i) A
            let y := (v i).spRat (a i) (b i) B
            let r := ((v i).reduce (a i) (b i)).map f
            (v i).QuotLen (x X ⊓ r.pull (y Y)) (x (X ⊓ g.pull Y)) (e i) ∧
            (v i).QuotLen (y (g.push X ⊔ Y)) (r.push (x X) ⊔ y Y) (e i)) ∧
      ∀ t : Finset ι, ∑ i ∈ t, (v i).weight * e i ≤
        (B.d (g.push X ⊔ Y)).toReal + (A.d (X ⊓ g.pull Y)).toReal - (A.d X).toReal - (B.d Y).toReal := by
  have hS := (hx.push B f).sup hy
  have hI := hx.inf (hy.pull A f)
  refine ⟨fun i => (v i).len ((v i).reduce (a i) (b i) (A.defect B f X Y)), fun i => ?_, fun t => ?_⟩
  · dsimp only
    constructor
    · apply Place.quotientLen
      · exact le_inf ((v i).spRat_mono _ _ hI hx inf_le_left)
          (Mor.push_le_iff.mp ((v i).push_spRat_le _ _ hI hy f (Mor.push_le_iff.mpr inf_le_right)))
      rw [len_defect _ _ _ f hx hy,(v i).len_spRat _ _ hI, sub_eq_sub_iff_add_eq_add, ← mul_add,
        R.rank_exchange,mul_add,← (v i).len_spRat _ _ hx,← (v i).len_spRat _ _ hy]
      unfold Place.len
      rw [← add_div, ← add_div, add_comm, R.deg_exchange]
    · apply Place.quotientLen
      · exact sup_le ((v i).push_spRat_le _ _ hx hS f le_sup_left)
          ((v i).spRat_mono _ _ hy hS le_sup_right)
      rw [len_defect _ _ _ f hx hy,(v i).len_spRat _ _ hS]
  · rw [← degree f hx hy]
    have := torsion f hx hy
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (Place.sum_deg_reduce_le cop t a b _)
    dsimp only
    rw [Place.len, mul_div_cancel₀ _ (v i).weight_pos.ne']

/-- Proposition amb:excess: meet/join bounds. -/
public theorem excess_pair {X Y : A.Cut} (hx : A.Rational X) (hy : A.Rational Y) :
    ∃ e : ι → ℝ,
      (∀ i, let sp := (v i).spRat (a i) (b i) A
            (v i).QuotLen (sp X ⊓ sp Y) (sp (X ⊓ Y)) (e i) ∧
            (v i).QuotLen (sp (X ⊔ Y)) (sp X ⊔ sp Y) (e i)) ∧
      ∀ t : Finset ι, ∑ i ∈ t, (v i).weight * e i ≤
        (A.d (X ⊔ Y)).toReal + (A.d (X ⊓ Y)).toReal - (A.d X).toReal - (A.d Y).toReal := by
  simpa using bound v cop a b (aid _) hx hy

/-- Proposition amb:excess: kernel/cokernel bounds. -/
public theorem excess_arrow (f : Mor A.obj B.obj) :
    let K := (A.map B f).ker
    let Y := (A.map B f).range
    ∃ e : ι → ℝ,
      (∀ i, let r := ((v i).reduce (a i) (b i)).map f
            (v i).QuotLen r.ker ((v i).spRat (a i) (b i) A K) (e i) ∧
            (v i).QuotLen ((v i).spRat (a i) (b i) B Y) r.range (e i)) ∧
      ∀ t : Finset ι, ∑ i ∈ t, (v i).weight * e i ≤
        (B.d Y).toReal + (A.d K).toReal - A.deg := by
  have top i : (v i).spRat (a i) (b i) A ⊤ = ⊤ := by simp [Place.spRat]
  have bot i : (v i).spRat (a i) (b i) B ⊥ = ⊥ := by simp [Place.spRat]
  simpa [top, bot] using bound v cop a b f A.rational_top B.rational_bot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v w : R.Place)

/-- Subunit from the line step at `-s` to zero, for s nonnegative. -/
@[expose] public def stepSub (s : ℝ) : Sb (tUnit R.C) :=
  (v.step (-s) 0 ≫ₐ v.lineUnit.hom).range

private theorem local_ideal {s} (hs : 0 < s) {U} (h : v.stepSub s ≤ U) :
    v.IsLocal U.quot := by
  have k : (v.windowProj (-s) 0).ker ≤ (v.lineUnit.hom ≫ₐ U.proj).ker := by
    rw [ker_windowProj, relation, ite_eq_left (neg_nonpos.mpr hs.le), Mor.ker_seq, Sb.ker_proj]
    exact Mor.push_le_iff.mp (by rwa [← Mor.range_seq])
  obtain ⟨f,hf⟩ := (v.windowProj_epic (-s) 0).exists_desc _ k
  have h₁ : (v.windowProj (-s) 0 ≫ₐ f).Epic :=
    hf.symm ▸ v.lineUnit.hom_epic.seq U.proj_epic
  exact (v.isLocal_window _ _).of_epic h₁.of_seq

private theorem ideal_kill {X} (h : v.IsLocal X) :
    ∃ s : ℝ, 0 < s ∧ (tLeft X).sub (v.stepSub s) = ⊥ := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨s,hs⟩ := exists_gt a
  have k := ha.mono hs.le
  have z := (v.killed_iff_trans k.1 (neg_add_cancel s)).mp k
  refine ⟨s,ha.1.trans_lt hs,?_⟩
  rw [stepSub,(tLeft_rightExact X).sub_range, AF.map_seq,
    show (tLeft X).map _ = 0 from z]
  simp

/-- Compatibility with Definition amb:place. -/
public theorem coprime_iff_stepSub :
    v.Coprime w ↔ ∀ s t : ℝ, 0 < s → 0 < t → v.stepSub s ⊔ w.stepSub t = ⊤ := by
  constructor
  · intro h s t hs ht
    let U := v.stepSub s ⊔ w.stepSub t
    have hv : v.IsLocal U.quot := local_ideal _ hs le_sup_left
    have hw : w.IsLocal U.quot := local_ideal _ ht le_sup_right
    rw [show v.stepSub s ⊔ w.stepSub t = U from rfl, ← U.ker_proj,
      (h.isZero hv hw).eq_to U.proj]
    simp
  intro h a b c d
  let X := v.window a b ⊗ₒ w.window c d
  have hw : w.IsLocal X := w.isLocal_reduce _ _ _
  have hv : v.IsLocal X := (v.isLocal_reduce _ _ _).of_epic (tBraid ..).hom_epic
  obtain ⟨s,hs,es⟩ := ideal_kill _ hv
  obtain ⟨t,ht,et⟩ := ideal_kill _ hw
  have g := congrArg (tLeft X).sub (h s t hs ht)
  rw [(tLeft_rightExact _).sub_sup, es,et,sup_bot_eq,AF.sub_top] at g
  apply IsZeroA.of_iso _ (tRUnit X).symm
  apply IsZeroA.iff_elements.mpr
  intro x
  change x ∈ (⊥ : Sb _)
  rw [g]
  trivial

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
