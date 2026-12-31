module

public import OAI.NumberTheory.Langlands.ContactAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.Profile.StrictCover
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular

/-!
# The O9 ideal comparisons of Paper II

Supplementary (not needed for the Green proof here — continuous covers suffice).
Recover `fc:O9:erosion` and `fc:O9:upper` as stated: the strict regime for erosion,
and the exact supremum for upper. This works at Lie levels.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter Topology Profile Arith _root_.MeasureTheory
open scoped Ac ENNReal

variable {R : Arith} {I J : R.Ideal}

private theorem actLE (h : I ≤ J) (X : R.C) : I.act X ≤ J.act X :=
  (I.actSub_top X).symm.le.trans ((Ideal.actSub_mono h le_rfl).trans (J.actSub_top X).le)

private theorem limit_act {X : R.C} [IsBundle X] {U : Sb X} {K : ℕ → R.Ideal}
    (t : Tendsto (fun n => (K n).mass) atTop (𝓝 I.mass))
    (b : ∀ᶠ n in atTop, K n ≤ I ∧ (K n).act X ≤ U) :
    I.act X ≤ U := by
  have mono {P Q : Sb X} (h : P ≤ Q) : R.rk P.obj ≤ R.rk Q.obj := by
    rw [R.rk_exact ⟨Sb.ofLE_monic h, Mor.exact_range _, Sb.proj_epic _⟩]
    exact le_add_of_nonneg_right (R.rk_nonneg _)
  have full (i : R.Ideal) : R.rk (i.act X).obj = R.rk X := by
    have h := R.rk_exact (i.act X).short
    rw [R.rk_iso (i.quot_act X).some, R.rk_tensor, IsTorsion.rk_eq i.quot, mul_zero,
      add_zero] at h
    exact h.symm
  have price (i : R.Ideal) :
      R.deg (i.act X).obj = R.deg X - R.rk X * i.mass := by
    have h := R.deg_quot (i.act X)
    rw [R.deg_iso (i.quot_act X).some, R.deg_tensor, IsTorsion.rk_eq i.quot, mul_zero,
      add_zero] at h
    exact (congrArg (R.deg X - ·) h).trans (sub_sub_cancel ..) |>.symm
  have contained : ∀ᶠ n in atTop, (K n).act X ≤ I.act X ⊓ U :=
    b.mono fun _ p => le_inf (actLE p.1 X) p.2
  have rank : R.rk (I.act X ⊓ U).obj = R.rk (I.act X).obj := by
    obtain ⟨n,s⟩ := contained.exists
    exact le_antisymm (mono inf_le_left) ((full _).trans (full _).symm |>.trans_le (mono s))
  apply inf_eq_left.mp
  apply R.eq_of_le_of_deg inf_le_left rank
  rw [price I]
  refine le_of_tendsto (tendsto_const_nhds.sub (t.const_mul _)) (contained.mono fun n s => ?_)
  rw [← price]
  exact R.deg_le_of_le s (by rw [rank, full, full])

namespace PrimeMotion.ContactLaw
variable {B : Base} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G} (h : m.ContactLaw)

private theorem cover {S : Set (TimeGroup G × ℝ)}
    (r : IsRoof S) (off : 1 ∉ Prod.fst '' S) :
    ∃ f, StrictCover (fun A => Continuous A) S f ∧
      ∀ᶠ n in atTop, (f n).ContactTest := by
  obtain ⟨f,j⟩ := fillsRoofs_continuous r
  refine ⟨f,j,?_⟩
  filter_upwards [j.eventually_tsupport (isOpen_compl_singleton (x := 1))
    (fun _ t hx => off ((Set.mem_singleton_iff.mp hx) ▸ t))] with n p
  exact ⟨j.good n, fun b => p b rfl⟩

include h
private theorem under {P Q : Profile G} (q : Q.ContactTest) (g : P ≤ Q) :
    InCone m.intensity P ∧ m.contactIdeal Q ≤ m.contactIdeal P := by
  have i := P.integrable_iff_fee.mpr
    ((fee_mono _ g).trans_lt (Q.integrable_iff_fee.mp (h.cone q).integrable))
  exact ⟨⟨P.nonneg,i⟩, h.ideal.antitone ⟨P.nonneg,i⟩ (h.cone q) g⟩

private theorem value {P : Profile G} (i : InCone m.intensity P) :
    (P.fee m.intensity).toReal = (m.contactIdeal P).mass := by
  rw [h.ideal.mass i, P.fee_eq i.integrable,
    ENNReal.toReal_ofReal (integral_nonneg P.nonneg)]

variable {L} {t : Tape B.P L} {l : t.Label G}
  {H A C U : Profile G} {w : ℝ}

/-- Erosion for a test with compact support off the identity. -/
public theorem erode_strict (s : l.Speaks m)
    (a : l.RegularLsc A) (c : l.RegularLsc C) (aw : A.mass < w)
    (off : 1 ∉ tsupport U) (g : C.Covers (grow A.shadow U.shadow)) :
    InCone m.intensity U ∧
      l.mark w A C ≤ (m.contactIdeal U).act _ := by
  have away : 1 ∉ Prod.fst '' U.shadow := by
    rintro ⟨p,n,e⟩; exact off (e ▸ U.fst_shadow n)
  obtain ⟨f,j,k⟩ := cover U.isRoof_shadow away
  have p := ((ShrinksTo.const _ _).grow j.shrinks A.isRoof_shadow.compact
    U.isRoof_shadow.compact).covers c.lsc g
  obtain ⟨n,test,g'⟩ := (k.and p).exists
  obtain ⟨i,mn⟩ := h.under test (P := U) (fun z => (U.le_roof_shadow z).trans (j.le n z))
  exact ⟨i, ((h.ideal.tracks l s).erode a c aw test g').trans (actLE mn _)⟩

/-- Upper inclusion for the limiting ideal. -/
public theorem cap_upper (s : l.Speaks m)
    (ok : l.BraidOK w H A C) (sep : Disjoint (tsupport A) (tsupport C)) :
    InCone m.intensity (roof (upper A C)) ∧
      (m.contactIdeal (roof (upper A C))).act _ ≤ (l.slots.braid w H A C).range := by
  have r := A.isRoof_upper C
  have off : 1 ∉ Prod.fst '' A.upper C := by
    rintro ⟨q,g,p⟩
    obtain ⟨x,mx,y,my,rfl⟩ := (A.mem_upper C).mp g
    have xy : x.1 = y.1 := inv_mul_eq_one.mp p
    exact Set.disjoint_left.mp sep (A.fst_shadow mx) (xy.symm ▸ C.fst_shadow my)
  obtain ⟨f,j,k⟩ := cover r off
  obtain ⟨n,q⟩ := k.exists
  have i := (h.under q (j.le n)).1
  refine ⟨i,limit_act (K := fun m₀ => m.contactIdeal (f m₀)) ?_ ?_⟩
  · have t := j.tendsto_fee n ((f n).integrable_iff_fee.mp (h.cone q).integrable)
    have t' := (ENNReal.tendsto_toReal
      (r.profile.integrable_iff_fee.mp i.integrable).ne).comp t
    rw [h.value i] at t'
    exact t'.congr' (k.mono fun _ test => h.value (h.cone test))
  filter_upwards [k] with a test
  exact ⟨(h.under test (j.le a)).2,(h.ideal.tracks l s).cap ok test (j.covers a)⟩

end PrimeMotion.ContactLaw

/-- Kernel rationality used to interpret `mark`, even when width not broad
for the profile in question. -/
public theorem Tape.Label.Speaks.trim_rational
    {B : Base} [B.Valid] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G}
    {L} {t : Tape B.P L} {l : t.Label G} (s : l.Speaks m)
    {C : Profile G} (c : l.RegularLsc C) {w} (hw : 0 ≤ w) :
    (t.T w).Rational (l.kernel w C) := by
  obtain ⟨_,p,_⟩ := s.phase
  exact c.regular.kernel_rat p.label p.tape hw

end OAI.NumberTheory.Langlands.ArithmeticIntersections
