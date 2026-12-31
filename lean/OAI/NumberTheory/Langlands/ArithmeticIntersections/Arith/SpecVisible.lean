module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dilation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.ExtensionSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Specialization commutes with exact transport on visible cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith} {v : R.Place} {w : S.Place}
variable (s : Specialization v) (t : Specialization w) (a b : ℝ)
variable [s.Good] [t.Good]

private theorem short_ker {C : Ac} [Abel C] {X Y : C} {q : Mor X Y} (h : q.Epic) :
    ShortExactA q.ker.incl q :=
  ⟨q.ker.incl_monic, q.exact_ker, h⟩

/-- Specializing a rational cut, presented as the kernel of an integral quotient. -/
theorem Specialization.sp_ker_of_epic (A B : R.Bundle) (q : Mor A.obj B.obj)
    (hq : q.Epic) :
    s.sp a b A (A.map B q).ker = ((v.reduce a b).map q).ker := by
  apply eq_of_le_of_rk_ge
  · have k := s.push_sp_le a b A B q (A.map B q).push_ker.le
    rw [s.sp_bot, Mor.push_le_iff, Mor.pull_bot] at k
    exact k
  · rw [s.rk_sp]
    have hg : (A.map B q).Epic :=
      A.iso.inv_isIso.epic.seq ((R.exact.map_epic hq).seq B.iso.hom_isIso.epic)
    have eg := R.rank_exact (short_ker hg)
    have ec := R.deg_exact (short_ker ((v.reduce_rightExact a b).map_epic hq))
    rw [v.deg_reduce, v.deg_reduce, ← A.rank_eq_rk, ← B.rank_eq_rk, Bundle.rank, eg, mul_add]
      at ec
    exact (add_right_cancel ec).symm.le

namespace AddMap

variable {a b} {a' b' : ℝ} {m : AddMap R S}
variable (e : AI ((v.reduce a b).seq m.c) (m.c.seq (w.reduce a' b')))
variable (A : R.Bundle) (A' : S.Bundle) (i : IsoA (m.c A.obj) A'.obj)

theorem exists_quot_subCmp {X : A.Cut} (hX : A.Rational X) :
    ∃ (B : R.Bundle) (q : Mor A.obj B.obj) (p : Mor A'.obj (m.bundle B).obj),
      q.Epic ∧ p.Epic ∧ i.hom ≫ₐ p = m.c.map q ∧
        X = (A.map B q).ker ∧ m.subCmp A A' i X = (A'.map (m.bundle B) p).ker := by
  let B := hX.quotBundle
  let q : Mor A.obj B.obj := (A.sat X).proj
  have hk : X = (A.map B q).ker := (congrArg Mor.ker hX.quotBundle_map |>.trans X.ker_proj).symm
  have hq : q.Epic := Sb.proj_epic _
  let B' := m.bundle B
  let p : Mor A'.obj B'.obj := i.inv ≫ₐ m.c.map q
  have hp : p.Epic := i.inv_isIso.epic.seq (m.exactC.map_epic hq)
  have hi : i.hom ≫ₐ p = m.c.map q := IsoA.hom_inv_seq ..
  have cg := (m.carries_iff A B A' B' i (.refl _) q p).mp
    ((Mor.seq_aid _).trans hi.symm)
  refine ⟨B, q, p, hq, hp, hi, hk, ?_⟩
  rw [hk]
  exact cg.subVia_ker m.exactG

theorem rational_subCmp {X : A.Cut} (hX : A.Rational X) :
    A'.Rational (m.subCmp A A' i X) := by
  obtain ⟨_,_,_,_,_,_,_,hp⟩ := exists_quot_subCmp A A' i hX
  rw [hp]
  exact (Bundle.isSat_ker ..).rational

theorem sp_subCmp_of_rational {X : A.Cut} (hX : A.Rational X) :
    t.sp a' b' A' (m.subCmp A A' i X) =
      m.c.subVia ((e.app A.obj).trans ((w.reduce a' b').iso i)) (s.sp a b A X) := by
  obtain ⟨B, q, p, hq, hp, hi, hk, hu⟩ := exists_quot_subCmp A A' i hX
  have cw : m.c.Carries ((e.app A.obj).trans ((w.reduce a' b').iso i)) (e.app B.obj)
      ((v.reduce a b).map q) ((w.reduce a' b').map p) := by
    refine (e.natural q).trans ?_
    rw [IsoA.trans_hom, Mor.seq_assoc, AF.iso_hom, ← AF.map_seq, hi]
    rfl
  rw [hu, hk,
    s.sp_ker_of_epic a b A B q hq, t.sp_ker_of_epic a' b' A' (m.bundle B) p hp]
  exact (cw.subVia_ker m.exactC).symm

namespace Dilates

variable {r : ℝ}

theorem d_subCmp (h : m.Dilates r) {X : A.Cut} (hX : A.Rational X) :
    A'.d (m.subCmp A A' i X) = (r : EReal) * A.d X := by
  obtain ⟨B,q,p,_,_,hi,hk,hp⟩ := exists_quot_subCmp A A' i hX
  have cp : m.c.Carries i (.refl _) q p := (Mor.seq_aid _).trans hi.symm
  rw [hp, hk, (Bundle.isSat_ker ..).d_eq, (Bundle.isSat_ker ..).d_eq,
    ← cp.subVia_ker m.exactC, h.deg_sub, EReal.coe_mul]

def torsHom (h : m.Dilates r) {Y : R.C} {Z : S.C} [IsTorsion Y] [IsTorsion Z]
    (j : IsoA (m.c Y) Z) : RankHom (Sb Y) (Sb Z) where
  toFun := m.c.subVia j
  map_sup' := m.exactC.subVia_sup _
  map_inf' := m.exactC.subVia_inf _
  map_top' := m.c.subVia_top _
  map_bot' := m.c.subVia_bot _
  scale := r
  scale_nonneg := h.pos.le
  rk_apply' := h.deg_sub _

theorem sp_subCmp (h : m.Dilates r) {X : A.Cut} (hx : A.Visible X) :
    t.sp a' b' A' (m.subCmp A A' i X) =
      m.c.subVia ((e.app A.obj).trans ((w.reduce a' b').iso i)) (s.sp a b A X) := by
  let j := (e.app A.obj).trans ((w.reduce a' b').iso i)
  have cf : Continuous (fun Y => t.sp a' b' A' (m.subCmp A A' i Y)) :=
    (t.continuous_sp ..).comp (h.hom A A' i).continuous
  have cg : Continuous (fun Y => m.c.subVia j (s.sp a b A Y)) :=
    (h.torsHom j).continuous.comp (s.continuous_sp ..)
  exact closure_minimal (s := {Y | A.Rational Y})
    (fun _ hy => sp_subCmp_of_rational s t e A A' i hy) (isClosed_eq cf cg) hx

theorem sp_sub (h : m.Dilates r) {X : A.Cut} (hx : A.Visible X) :
    t.sp a' b' (m.bundle A) (m.g.sub X) =
      m.c.subVia (e.app A.obj) (s.sp a b A X) := by
  have k := sp_subCmp s t e A (m.bundle A) (.refl _) h hx
  have eq : (w.reduce a' b').iso (.refl (m.c A.obj)) = .refl _ :=
    IsoA.ext ((w.reduce a' b').map_aid _)
  erw [subCmp, m.cmp_refl, AF.subVia_refl, eq, IsoA.trans_refl] at k
  exact k

end Dilates
end AddMap

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

variable {R S : Arith} (m : Map R S) {v : R.Place} {w : S.Place}
variable (h : m.place v = w) (s : Specialization v) (t : Specialization w)
variable [s.Good] [t.Good]

theorem sp_sub (a b : ℝ) (A : R.Bundle) {X : A.Cut} (hx : A.Visible X) :
    t.sp a b (m.bundle A) (m.g.sub X) =
      m.c.subVia (m.reduceIso h a b A.obj) (s.sp a b A X) :=
  m.dilates.sp_sub s t (m.reduceAI h a b) A hx

include h in
theorem carriesSpec_of_dense [IsDense R] : m.CarriesSpec s t :=
  fun a b A X => m.sp_sub h s t a b A (IsDense.dense A X)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

variable {R S : Arith} (m : Map R S) (A : R.Bundle)

theorem subCmp_refl (X : A.Cut) :
    m.subCmp A (m.bundle A) (.refl _) X = m.g.sub X := by
  rw [AddMap.subCmp, AddMap.cmp_refl, AF.subVia_refl]

theorem dist_subCut (X Y : A.Cut) :
    dist (m.g.sub X) (m.g.sub Y) = dist X Y := by
  rw [← subCmp_refl, ← subCmp_refl]
  exact ((m.dilates.hom A (m.bundle A) (.refl _)).dist_apply X Y).trans (one_mul _)

theorem visible_subCut {X : A.Cut} (hx : A.Visible X) :
    (m.bundle A).Visible (m.g.sub X) := by
  have hc : Continuous (fun Y : A.Cut => m.g.sub Y) :=
    ((m.dilates.hom A (m.bundle A) (.refl _)).continuous).congr
      (fun Y => m.subCmp_refl A Y)
  change X ∈ closure {x | A.Rational x} at hx
  change m.g.sub X ∈ closure {x | (m.bundle A).Rational x}
  exact (show Set.MapsTo (fun Y => m.g.sub Y) {x | A.Rational x}
    {x | (m.bundle A).Rational x} from fun Y hy => by
      change (m.bundle A).Rational (m.g.sub Y)
      erw [← m.subCmp_refl A]
      exact AddMap.rational_subCmp _ _ _ hy).closure hc hx

theorem d_le_subCut (X : A.Cut) :
    A.d X ≤ (m.bundle A).d (m.g.sub X) := by
  by_cases h : A.Rational X
  · rw [← subCmp_refl, m.dilates.d_subCmp _ _ _ h, EReal.coe_one, one_mul]
  · exact (Bundle.d_eq_bot.mpr h).le.trans bot_le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
