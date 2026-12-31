module

public import OAI.NumberTheory.Langlands.TestCompare
import OAI.NumberTheory.Langlands.Sq.SqSquare
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.CategoryTheory.Langlands.QL.QLAbel
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Slot braids
-/

@[expose] public section
noncomputable section

/-!
## The braid is a monomorphism, range as image of the kernel

Working just with tape/label validity, Slots API, and regularity calculus.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open FundamentalCurve Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] {L : ℝ} {t : Tape P L}
  {l : t.Label G} {w : ℝ} {H A B : Profile G}

structure Mechanic (l : t.Label G) : Prop extends l.Gear where
  tape : t.Valid
  label : l.Valid

def stall (l : t.Label G) (w : ℝ) (A : Profile G) : Sb (t.T w).obj :=
  (t.T w).sat (l.kernel w A)

structure StageOK (l : t.Label G) (w : ℝ) (A : Profile G) : Prop
    extends l.RegularLsc A where
  broad : A.mass < w

abbrev BraidCost (l : t.Label G) (w : ℝ) (H A B : Profile G) : R.C :=
  (l.slots.braid w H A B).range.quot

namespace BraidOK

theorem sw (ok : l.BraidOK w H A B) : l.BraidOK w H B A :=
  ⟨ok.prior, ok.right, ok.left, (inf_comm ..).trans ok.apart, by
    rw [add_right_comm]; exact ok.broad⟩
theorem down {X Y} (ok : l.BraidOK w H A B)
    (hx : l.RegularLsc X) (hy : l.RegularLsc Y) (xa : X ≤ A) (yb : Y ≤ B) :
    l.BraidOK w H X Y :=
  ⟨ok.prior, hx, hy, le_antisymm ((inf_le_inf xa yb).trans_eq ok.apart)
      (X ⊓ Y).nonneg,
    (Profile.mass_le_mass (add_le_add (add_le_add_right yb _) xa)).trans_lt ok.broad⟩

theorem short (ok : l.BraidOK w H A B) : (H + A).mass < w :=
  (Profile.mass_le_mass (add_le_add_left le_self_add _)).trans_lt ok.broad

theorem start (ok : l.BraidOK w H A B) : l.StageOK w H :=
  ⟨ok.prior, (Profile.mass_le_mass le_self_add).trans_lt ok.short⟩
theorem single (ok : l.BraidOK w H A B) : l.StageOK w A :=
  ⟨ok.left, ok.left_lt⟩

theorem max (ok : l.BraidOK w H A B) : (H + A) ⊔ (H + B) = H + B + A := by
  have e : A ⊔ B = A + B := by
    simpa only [ok.apart, add_zero] using Profile.sup_add_inf A B
  rw [add_right_comm H, add_assoc, ← e]
  exact Profile.ext fun x => (add_sup _ _ _).symm

end BraidOK

theorem StageOK.w0 (x : l.StageOK w A) : 0 ≤ w :=
  A.mass_nonneg.trans x.broad.le

namespace Mechanic
variable (g : l.Mechanic)
include g

theorem regAdd (ha : l.RegularLsc A) (hb : l.RegularLsc B) : l.RegularLsc (A+B) :=
  ⟨g.add ha.regular hb.regular, ha.lsc.add hb.lsc⟩
theorem pre (ok : l.BraidOK w H A B) : l.StageOK w (H + A) :=
  ⟨g.regAdd ok.prior ok.left, ok.short⟩

theorem last (ok : l.BraidOK w H A B) : l.StageOK w (H + B + A) :=
  ⟨g.regAdd (g.regAdd ok.prior ok.right) ok.left, ok.broad⟩

theorem stage (x : l.StageOK w A) : l.slots.OK w A :=
  g.ok x.toRegularLsc x.broad

theorem ker (x : l.StageOK w A) : (l.eval w A).ker = l.stall w A :=
  g.slots.valid.eval_ker (g.stage x) x.w0

theorem epic (x : l.StageOK w A) : (l.eval w A).Epic :=
  g.slots.valid.eval_epic (g.stage x) x.broad
theorem ri (x : l.StageOK w A) : (t.T w).Rational (l.kernel w A) :=
  g.rational x.regular x.w0

theorem res (x : l.StageOK w A) (y : l.StageOK w B) (le : A ≤ B) :
    l.eval w B ≫ₐ l.slots.res w B A = l.eval w A :=
  g.slots.valid.eval_res ⟨g.stage x, g.stage y, le⟩ x.w0

theorem pull (x : l.StageOK w A) (y : l.StageOK w B) (le : A ≤ B) :
    (l.eval w B).pull (l.slots.res w B A).ker = l.stall w A := by
  rw [← Mor.ker_seq, g.res x y le, g.ker x]

theorem stall_anti (x : l.StageOK w A) (y : l.StageOK w B) (le : A ≤ B) :
    l.stall w B ≤ l.stall w A := by
  rw [← g.pull x y le, ← g.ker y, ← Mor.pull_bot]
  exact Mor.pull_mono _ bot_le

theorem push (x : l.StageOK w A) (y : l.StageOK w B) (le : A ≤ B) :
    (l.eval w B).push (l.stall w A) = (l.slots.inc w A B).range := by
  rw [← g.pull x y le, (g.epic y).push_pull, Slots.inc, Sb.range_incl]
theorem target (ok : l.BraidOK w H A B) : l.slots.GOK w H (H+A) :=
  ⟨g.stage ok.start, g.stage (g.pre ok), le_self_add⟩

theorem source (ok : l.BraidOK w H A B) : l.slots.GOK w (H+B) (H+B+A) :=
  ⟨g.stage (g.pre ok.sw), g.stage (g.last ok), le_self_add⟩

theorem comm (ok : l.BraidOK w H A B) :
    l.slots.braid w H A B ≫ₐ l.slots.inc w H (H+A) =
      l.slots.inc w (H+B) (H+B+A) ≫ₐ l.slots.res w (H+B+A) (H+A) :=
  g.slots.valid.gres_inc (g.source ok) (g.target ok)
    le_self_add (add_le_add_left le_self_add _)

theorem image (ok : l.BraidOK w H A B) :
    (l.slots.inc w H (H+A)).push (l.slots.braid w H A B).range =
      (l.eval w (H+A)).push (l.stall w (H+B)) := by
  rw [← Mor.range_seq, g.comm ok, Mor.range_seq,
    ← g.push (g.pre ok.sw) (g.last ok) le_self_add, ← Mor.seq_push,
    g.res (g.pre ok) (g.last ok) (add_le_add_left le_self_add _)]
theorem markMatch : l.MatchesMark := by
  intro w A C ok
  constructor
  · have r : (l.slots.res w (0+A) A).IsIso := by
      rw [zero_add, g.slots.valid.res_self (g.stage ok.single)]
      exact .aid _
    exact (g.slots.valid.inc_zero_isIso _ _).seq r
  · rw [Mor.seq_push, g.image ok, ← Mor.seq_push, g.res ok.single (g.pre ok) le_add_self,
      zero_add]
    rfl

theorem stall_eq [LengthComplete R.G] (x : l.StageOK w A) (y : l.StageOK w B) :
    l.stall w (A ⊔ B) = l.stall w A ⊓ l.stall w B := by
  unfold stall
  rw [(g.label.kernel_laws g.tape x.w0).sup, (g.ri x).sat_inf (g.ri y)]

theorem monic [LengthComplete R.G] (ok : l.BraidOK w H A B) : (l.slots.braid w H A B).Monic := by
  rw [Mor.monic_iff_ker, ← (l.slots.inc_monic w H (H+A)).ker_seq, g.comm ok, Mor.ker_seq]
  apply (l.slots.inc_monic w (H+B) (H+B+A)).push_injective
  rw [Mor.push_pull, Slots.inc, Sb.range_incl, Mor.push_bot]
  apply (g.epic (g.last ok)).pull_injective
  rw [Mor.pull_inf, g.pull (g.pre ok) (g.last ok) (add_le_add_left le_self_add _),
    g.pull (g.pre ok.sw) (g.last ok) le_self_add, Mor.pull_bot,
    ← g.stall_eq (g.pre ok) (g.pre ok.sw), ok.max, g.ker (g.last ok)]
theorem rank (ok : l.BraidOK w H A B) :
    (l.slots.grade w H (H+A)).rank = t.mult * A.mass := by
  rw [g.slots.valid.rank_grade (g.target ok), Profile.mass_add, add_sub_cancel_left,
    slots_mult]

variable [LengthComplete R.G]

theorem shortExact (ok : l.BraidOK w H A B) :
    ShortExactA (l.slots.braid w H A B) (l.slots.braid w H A B).range.proj :=
  ⟨g.monic ok, Mor.exact_range _, Sb.proj_epic _⟩

theorem torsion (ok : l.BraidOK w H A B) : IsTorsion (l.BraidCost w H A B) := by
  have h := R.rk_exact (g.shortExact ok)
  rw [g.slots.valid.rk_grade (g.target ok), g.slots.valid.rk_grade (g.source ok),
    Profile.mass_add, Profile.mass_add (H+B),
    add_sub_cancel_left, add_sub_cancel_left] at h
  exact R.rk_eq_zero.mp (add_left_cancel (h.symm.trans (add_zero _).symm))

omit [LengthComplete R.G] in
theorem slot_deg (x : l.StageOK w A) :
    (l.slots.slot w A).deg =
      (t.T w).deg - ((t.T w).d (l.kernel w A)).toReal := by
  rw [(g.ri x).d_eq, EReal.toReal_coe]
  let e := l.eval w A
  have short : ShortExactA e.ker.incl e :=
    ⟨Sb.incl_monic _, Mor.exact_ker _, g.epic x⟩
  have h := R.deg_exact short
  rw [g.ker x] at h
  exact eq_sub_of_add_eq' h.symm
theorem degree (ok : l.BraidOK w H A B) :
    let d (F) := ((t.T w).d (l.kernel w F)).toReal
    R.deg (l.BraidCost w H A B) = d H + d (H+B+A) - d (H+A) - d (H+B) := by
  have e : R.deg (l.BraidCost w H A B) =
      (l.slots.grade w H (H+A)).deg - (l.slots.grade w (H+B) (H+B+A)).deg :=
    eq_sub_of_add_eq' (R.deg_exact (g.shortExact ok)).symm
  dsimp only
  rw [e, g.slots.valid.deg_grade (g.target ok), g.slots.valid.deg_grade (g.source ok),
    g.slot_deg (g.pre ok), g.slot_deg ok.start, g.slot_deg (g.last ok),
    g.slot_deg (g.pre ok.sw)]
  ring

end Mechanic
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

/-!
## Additivity and monotonicity of braid cost
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open FundamentalCurve Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] {L : ℝ} {t : Tape P L}
  {l : t.Label G} {w : ℝ} {H A B : Profile G}

namespace Mechanic

open CategoryTheory.Langlands

variable (g : l.Mechanic) {C : Profile G}
include g

private theorem representation (ok : l.BraidOK w H A B) :
    ∃ q : Sq (t.T w).obj (l.BraidCost w H A B),
      q.hi = l.stall w H ∧ q.lo = l.stall w (H+A) ⊔ l.stall w (H+B) := by
  refine ⟨(Sq.epi _ (g.epic (g.pre ok))).seq
    ((Sq.mono _ (l.slots.inc_monic w H (H+A))).seq
      (Sq.epi _ (l.slots.braid w H A B).range.proj_epic)), ?_, ?_⟩
  · rw [Sq.seq_hi, Sq.seq_hi, Sq.epi_hi, Sq.pull_top, Sq.mono_hi,
      Sq.epi_pull, Slots.inc, Sb.range_incl, g.pull ok.start (g.pre ok) le_self_add]
  · rw [Sq.seq_lo, Sq.seq_lo, Sq.epi_lo, Sq.mono_pull,
      Sb.ker_proj, Sq.epi_pull, g.image ok, Mor.pull_push, g.ker (g.pre ok), sup_comm]
theorem onto (ok : l.BraidOK w H A B) {X Y} (ok' : l.BraidOK w H X Y)
    (hx : X ≤ A) (hy : Y ≤ B) :
    ∃ f : Mor (l.BraidCost w H A B) (l.BraidCost w H X Y), f.Epic := by
  obtain ⟨q,hq,lq⟩ := g.representation ok
  obtain ⟨r,hr,lr⟩ := g.representation ok'
  have hi : (aid _).push q.hi = r.hi := by rw [Mor.aid_push, hq, hr]
  have h : q.Carries r (aid _) := by
    refine ⟨?_, hi.le⟩
    rw [Mor.aid_push, lq, lr]
    exact sup_le_sup
      (g.stall_anti (g.pre ok') (g.pre ok) (add_le_add_right hx _))
      (g.stall_anti (g.pre ok'.sw) (g.pre ok.sw) (add_le_add_right hy _))
  exact ⟨_,h.square.epic hi⟩

theorem mirror (ok : l.BraidOK w H A B) :
    Nonempty (IsoA (l.BraidCost w H A B) (l.BraidCost w H B A)) := by
  obtain ⟨q,hq,lq⟩ := g.representation ok
  obtain ⟨r,hr,lr⟩ := g.representation ok.sw
  exact ⟨q.iso r (.refl _)
    ((Mor.aid_push _).trans (lq.trans ((sup_comm ..).trans lr.symm)))
    ((Mor.aid_push _).trans (hq.trans hr.symm))⟩
theorem compose (first : l.BraidOK w H A B) (second : l.BraidOK w (H+B) A C) :
    (l.slots.braid w (H+B) A C ≫ₐ l.slots.braid w H A B).range =
      (l.slots.braid w H A (B+C)).range := by
  unfold Slots.braid
  rw [g.slots.valid.gres_trans (g.source second) (g.source first) (g.target first)
    le_self_add (add_le_add_left le_self_add _)
    le_self_add (add_le_add_left le_self_add _), add_assoc H B C]

theorem exactCost [LengthComplete R.G]
    (first : l.BraidOK w H A B) (second : l.BraidOK w (H+B) A C) :
    ∃ (i : Mor (l.BraidCost w (H+B) A C) (l.BraidCost w H A (B+C)))
      (p : Mor (l.BraidCost w H A (B+C)) (l.BraidCost w H A B)), ShortExactA i p := by
  have h := QL.shortComposite (l.slots.braid w (H+B) A C)
    (l.slots.braid w H A B) ⊥ ⊥ (by rw [Mor.pull_bot, (g.monic first).ker])
  rw [sup_bot_eq, sup_bot_eq, sup_bot_eq, g.compose first second] at h
  exact h
theorem priorShift (ok : l.BraidOK w H A (B+C))
    (hb : l.RegularLsc B) (hc : l.RegularLsc C) : l.BraidOK w (H+B) A C :=
  ⟨g.regAdd ok.prior hb, ok.left, hc,
    (ok.down ok.left hc le_rfl le_add_self).apart,
    by rw [add_assoc H B C]; exact ok.broad⟩

variable [LengthComplete R.G] {r : R.C → ℝ}

theorem size_sw (hr : IsTorsionSize r) (ok : l.BraidOK w H A B) :
    r (l.BraidCost w H A B) = r (l.BraidCost w H B A) := by
  have := g.torsion ok
  exact hr.iso (g.mirror ok).some

theorem size_left (hr : IsTorsionSize r) (ok : l.BraidOK w H (A+C) B)
    (ha : l.RegularLsc A) (hc : l.RegularLsc C) :
    r (l.BraidCost w H (A+C) B) =
      r (l.BraidCost w H A B) + r (l.BraidCost w (H+A) C B) := by
  have h := ok.down ha ok.right le_self_add le_rfl
  have k := g.priorShift ok.sw ha hc
  rw [g.size_sw hr ok, g.size_sw hr h, g.size_sw hr k.sw, add_comm (r _)]
  obtain ⟨_, _, e⟩ := g.exactCost h.sw k
  have := g.torsion ok.sw
  exact hr.add e

end Mechanic
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
